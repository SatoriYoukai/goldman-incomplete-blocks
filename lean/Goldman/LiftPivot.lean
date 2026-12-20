import Goldman.Basic

noncomputable section

namespace Goldman.Lift

variable {N : ℕ} {K : M N} {u v : V N} {x : Fin N} {r s : ℝ}

/-- Remove the pivot coordinate along the corresponding column of the kernel. -/
def proj (K : M N) (x : Fin N) (u : V N) : V N :=
  u - (u x / K x x) • col K x

private theorem upd_entry (K : M N) (u : V N) (t : ℝ) (i j : Fin N) :
    upd K u t i j = K i j + (t : ℂ) * (u i * star (u j)) := rfl

private theorem star_real (a : ℝ) : star (a : ℂ) = (a : ℂ) :=
  Complex.conj_ofReal a

private theorem upd_xx (K : M N) (hu : u x = (r : ℂ)) (t : ℝ) :
    upd K u t x x = K x x + ((t * r ^ 2 : ℝ) : ℂ) := by
  rw [upd_entry, hu, star_real, Complex.ofReal_mul, Complex.ofReal_pow, pow_two]

theorem upd_diag (K : M N) (hu : u x = (r : ℂ)) (t : ℝ) :
    ((upd K u t) x x).re = (K x x).re + t * r ^ 2 := by
  rw [upd_xx K hu t, Complex.add_re, Complex.ofReal_re]

private theorem diag_real (hk : K.IsHermitian) (x : Fin N) :
    K x x = ((K x x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (hk.apply x x)).symm

private theorem proj_entry (hk : K.IsHermitian) (hu : u x = (r : ℂ)) (i : Fin N) :
    proj K x u i = u i - (r : ℂ) / ((K x x).re : ℂ) * K i x := by
  change u i - u x / K x x * K i x = _
  rw [hu, ← diag_real hk x]

private theorem pivot_entry (K : M N) (x i j : Fin N) :
    pivot K x i j = K i j + (-1 / ((K x x).re : ℂ)) * (K i x * star (K j x)) +
      unitVec x i * star (unitVec x j) := by
  simp only [pivot, upd_entry, col, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, one_mul]

private theorem new_ne (t : ℝ) (hA : (K x x).re + t * r ^ 2 ≠ 0) :
    ((K x x).re : ℂ) + (t : ℂ) * (r : ℂ) ^ 2 ≠ 0 := by
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using
    (Complex.ofReal_ne_zero.mpr hA)

set_option maxHeartbeats 800000 in
theorem pivot_upd (hk : K.IsHermitian) (ha : (K x x).re ≠ 0)
    (hu : u x = (r : ℂ)) (t : ℝ) (hA : (K x x).re + t * r ^ 2 ≠ 0) :
    pivot (upd K u t) x =
      upd (pivot K x) (proj K x u) ((K x x).re * t / ((K x x).re + t * r ^ 2)) := by
  have ha' := Complex.ofReal_ne_zero.mpr ha
  have hA' := new_ne t hA
  apply Matrix.ext
  intro i j
  rw [pivot_entry, upd_diag K hu t]
  simp only [upd_entry, pivot_entry, proj_entry hk hu, hu, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, star_add, star_sub,
    star_mul, star_div₀, star_real, star_star]
  field_simp [ha', hA']
  ring

theorem proj_upd (hk : K.IsHermitian) (ha : (K x x).re ≠ 0)
    (hu : u x = (r : ℂ)) (hv : v x = (s : ℂ)) (t : ℝ)
    (hA : (K x x).re + t * r ^ 2 ≠ 0) :
    proj (upd K u t) x v = proj K x v +
      ((↑(-t * r * s / ((K x x).re + t * r ^ 2)) : ℂ)) • proj K x u := by
  have ha' := Complex.ofReal_ne_zero.mpr ha
  have hA' := new_ne t hA
  have hd : upd K u t x x = (((K x x).re + t * r ^ 2 : ℝ) : ℂ) := by
    rw [upd_xx K hu t, Complex.ofReal_add, ← diag_real hk x]
  funext i
  change v i - v x / upd K u t x x * upd K u t i x = _
  rw [hd, hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, proj_entry hk hu,
    proj_entry hk hv, upd_entry, hu, star_real, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [ha', hA']
  ring

end Goldman.Lift
