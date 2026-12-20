import Goldman.LiftShear

namespace Goldman.Lift

variable {N : ℕ} {f : M N → ℝ} {K : M N}

private theorem sharp_shear_g (hf : Aff f) (K : M N) (u v : V N) (t : ℝ) :
    g f K (u + (t : ℂ) • v) = g f K u +
      t * (g f K (u + v) - g f K u - g f K v) + t ^ 2 * g f K v := by
  unfold g
  rw [shear_delta hf K u v t]
  ring

private theorem sharp_shear_ray (hf : Aff f) (hr : Ray f K) (u v : V N) (t : ℝ) :
    0 ≤ (g f K u + t * (g f K (u + v) - g f K u - g f K v) + t ^ 2 * g f K v) *
      g f K v - mix f K u v / f K := by
  have h := hr (u + (t : ℂ) • v) v
  change 0 ≤ g f K (u + (t : ℂ) • v) * g f K v -
    mix f K (u + (t : ℂ) • v) v / f K at h
  rw [sharp_shear_g hf K u v t, shear_mix hf K u v t] at h
  exact h

private theorem sharp_scalar (a b c d : ℝ) (hb : b ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ (a + t * c + t ^ 2 * b) * b - d) :
    (c / 2) ^ 2 ≤ a * b - d := by
  let t := -(c / 2) / b
  have ht : t * b = -(c / 2) := div_mul_cancel₀ _ hb
  have e : (a + t * c + t ^ 2 * b) * b - d =
      a * b - d + c * (t * b) + (t * b) ^ 2 := by ring
  have h' := h t
  rw [e, ht] at h'
  linarith only [h']

private theorem sharp_ne (hf : Aff f) (hr : Ray f K) (u v : V N) (hv : g f K v ≠ 0) :
    ((g f K (u + v) - g f K u - g f K v) / 2) ^ 2 ≤
      g f K u * g f K v - mix f K u v / f K :=
  sharp_scalar _ _ _ _ hv (sharp_shear_ray hf hr u v)

/-- The Rayleigh gap dominates the square of the real polarization of `g`. -/
theorem sharp (hf : Aff f) (hr : Ray f K) (u v : V N) :
    ((g f K (u + v) - g f K u - g f K v) / 2) ^ 2 ≤ lam f K u v := by
  change ((g f K (u + v) - g f K u - g f K v) / 2) ^ 2 ≤
    g f K u * g f K v - mix f K u v / f K
  by_cases hv : g f K v = 0
  · by_cases hu : g f K u = 0
    · -- Both diagonal entries vanish. Shear v by half the negative of u + v.
      have h := sharp_shear_ray hf hr v (u + v) (-1 / 2)
      have h₂ := sharp_shear_g hf K u v 2
      rw [Complex.ofReal_ofNat, two_smul, ← add_assoc, add_comm (u + v) v] at h₂
      have hm := shear_mix hf K u v 1
      rw [Complex.ofReal_one, one_smul] at hm
      rw [mix_comm f K v (u + v), hm, h₂, hu, hv] at h
      rw [hu, hv]
      linarith only [h]
    · rw [add_comm u v, sub_right_comm, mul_comm (g f K u), mix_comm f K u v]
      exact sharp_ne hf hr v u hu
  · exact sharp_ne hf hr u v hv

end Goldman.Lift
