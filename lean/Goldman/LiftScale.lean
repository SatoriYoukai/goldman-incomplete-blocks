import Goldman.LiftShear

noncomputable section
namespace Goldman.Lift

variable {N : ℕ} {f : M N → ℝ} {K : M N} {x : Fin N}

/-- A first difference is affine along every rank-one update. -/
theorem delta_upd (hf : Aff f) (K : M N) (u v : V N) (t : ℝ) :
    delta f (upd K u t) v = delta f K v + t * mix f K u v := by
  have hc : upd (upd K u t) v 1 = upd (upd K v 1) u t := by
    unfold upd
    exact add_right_comm _ _ _
  rw [mix_comm f K u v]
  change f (upd (upd K u t) v 1) - f (upd K u t) =
    (f (upd K v 1) - f K) + t * (delta f (upd K v 1) u - delta f K u)
  rw [hc, hf (upd K v 1) u t, hf K u t]
  ring

private theorem upd_scaled (K : M N) (u : V N) (a : ℂ) :
    upd K (fun i => a * u i) 1 = upd K u (Complex.normSq a) := by
  apply Matrix.ext
  intro i j
  change K i j + ((1 : ℝ) : ℂ) * (a * u i * star (a * u j)) =
    K i j + (Complex.normSq a : ℂ) * (u i * star (u j))
  rw [Complex.ofReal_one, star_mul, Complex.star_def, ← Complex.mul_conj]
  ring

private theorem delta_scaled (hf : Aff f) (K : M N) (u : V N) (a : ℂ) :
    delta f K (fun i => a * u i) = Complex.normSq a * delta f K u := by
  change f (upd K (fun i => a * u i) 1) - f K = _
  rw [upd_scaled, hf K u (Complex.normSq a)]
  ring

private theorem lam_scaled (hf : Aff f) (K : M N) (u v : V N) (a b : ℂ) :
    lam f K (fun i => a * u i) (fun i => b * v i) =
      (Complex.normSq a * Complex.normSq b) * lam f K u v := by
  unfold lam g
  rw [delta_scaled hf K u a, delta_scaled hf K v b, upd_scaled K u a,
    delta_scaled hf _ v b, delta_upd hf K u v (Complex.normSq a)]
  unfold mix
  simp only [div_eq_mul_inv]
  ring

private theorem real_coord (z : ℂ) :
    ∃ (a : ℂ) (r : ℝ), a ≠ 0 ∧ a * z = (r : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hz]⟩
  · exact ⟨z⁻¹, 1, inv_ne_zero hz, by rw [inv_mul_cancel₀ hz, Complex.ofReal_one]⟩

/-- Separate complex scalings make both designated coordinates real. -/
theorem ray_real (hf : Aff f)
    (h : ∀ (u v : V N) (r s : ℝ), u x = (r : ℂ) → v x = (s : ℂ) →
      0 ≤ lam f K u v) : Ray f K := by
  intro u v
  obtain ⟨a, r, ha, hu⟩ := real_coord (u x)
  obtain ⟨b, s, hb, hv⟩ := real_coord (v x)
  have hp := h (fun i => a * u i) (fun i => b * v i) r s hu hv
  rw [lam_scaled hf K u v a b] at hp
  exact nonneg_of_mul_nonneg_right hp
    (mul_pos (Complex.normSq_pos.mpr ha) (Complex.normSq_pos.mpr hb))

end Goldman.Lift
