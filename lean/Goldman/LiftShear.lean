import Goldman.Basic

/-! Real shears for functions affine along rank-one Hermitian updates. -/

noncomputable section

namespace Goldman.Lift

variable {N : ℕ} {f : M N → ℝ}

def Aff (f : M N → ℝ) : Prop :=
  ∀ (K : M N) (u : V N) (t : ℝ), f (upd K u t) = f K + t * delta f K u

def mix (f : M N → ℝ) (K : M N) (u v : V N) : ℝ :=
  delta f (upd K u 1) v - delta f K v

private theorem swap_upd (K : M N) (u v : V N) (s t : ℝ) :
    upd (upd K u s) v t = upd (upd K v t) u s := by
  unfold upd
  exact add_right_comm _ _ _

theorem mix_comm (f : M N → ℝ) (K : M N) (u v : V N) :
    mix f K u v = mix f K v u := by
  unfold mix delta
  rw [swap_upd K u v]
  ring

private theorem mix_self (hf : Aff f) (K : M N) (u : V N) :
    mix f K u u = 0 := by
  have h : upd (upd K u 1) u 1 = upd K u (1 + 1) := by
    simp only [upd, Complex.ofReal_add, add_smul, add_assoc]
  unfold mix delta
  rw [h, hf K u (1 + 1)]
  unfold delta
  ring

private theorem pair_value (hf : Aff f) (K : M N) (u v : V N) (s r : ℝ) :
    f (upd (upd K u s) v r) =
      f K + s * delta f K u + r * delta f K v + s * r * mix f K u v := by
  have h : delta f (upd K u s) v = delta f K v + s * mix f K u v := by
    rw [mix_comm f K u v]
    unfold delta
    rw [swap_upd K u v, hf (upd K v 1) u s, hf K u s]
    unfold mix delta
    ring
  rw [hf (upd K u s) v r, hf K u s, h]
  ring

/- For R(u) = uu*, the two decompositions are
   R(u + tv) + (t - 1)R(u) = tR(u + v) + t(t - 1)R(v).
   A common multiplier s separates the linear and quadratic terms. -/
private theorem shear_eval (hf : Aff f) (K : M N) (u v : V N) (t s : ℝ) :
    f K + s * delta f K (u + (t : ℂ) • v) + s * (t - 1) * delta f K u +
        s * (s * (t - 1)) * mix f K (u + (t : ℂ) • v) u =
      f K + s * t * delta f K (u + v) + s * t * (t - 1) * delta f K v +
        s * t * (s * t * (t - 1)) * mix f K (u + v) v := by
  have h : upd (upd K (u + (t : ℂ) • v) s) u (s * (t - 1)) =
      upd (upd K (u + v) (s * t)) v (s * t * (t - 1)) := by
    apply Matrix.ext
    intro i j
    simp only [upd, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have e := congrArg f h
  rw [pair_value hf, pair_value hf] at e
  exact e

theorem shear_delta (hf : Aff f) (K : M N) (u v : V N) (t : ℝ) :
    delta f K (u + (t : ℂ) • v) =
      delta f K u + t * (delta f K (u + v) - delta f K u - delta f K v) +
        t ^ 2 * delta f K v := by
  linear_combination (shear_eval hf K u v t 1 - shear_eval hf K u v t (-1)) / 2

private theorem mix_quad (hf : Aff f) (K : M N) (u v w : V N) (t : ℝ) :
    mix f K (u + (t : ℂ) • v) w =
      mix f K u w + t * (mix f K (u + v) w - mix f K u w - mix f K v w) +
        t ^ 2 * mix f K v w := by
  rw [mix_comm f K (u + (t : ℂ) • v) w, mix_comm f K u w,
    mix_comm f K (u + v) w, mix_comm f K v w]
  unfold mix
  rw [shear_delta hf (upd K w 1) u v t, shear_delta hf K u v t]
  ring

/- Comparing the quadratic coefficients at t = 2 gives a linear relation
   between the two unit shears. Exchanging u and v gives the other one. -/
private theorem unit_shear_rel (hf : Aff f) (K : M N) (u v : V N) :
    2 * mix f K (u + v) v = mix f K (u + v) u + mix f K u v := by
  have h : mix f K (u + ((2 : ℝ) : ℂ) • v) u = 4 * mix f K (u + v) v := by
    linear_combination (shear_eval hf K u v 2 1 + shear_eval hf K u v 2 (-1)) / 2
  rw [mix_quad hf K u v u 2, mix_self hf, mix_comm f K v u] at h
  linear_combination -h / 2

theorem shear_mix (hf : Aff f) (K : M N) (u v : V N) (t : ℝ) :
    mix f K (u + (t : ℂ) • v) v = mix f K u v := by
  have h := unit_shear_rel hf K u v
  have h' := unit_shear_rel hf K v u
  rw [add_comm v u, mix_comm f K v u] at h'
  have hu : mix f K (u + v) v = mix f K u v := by
    linear_combination (2 * h + h') / 3
  rw [mix_quad hf, hu, mix_self hf]
  ring

end Goldman.Lift
