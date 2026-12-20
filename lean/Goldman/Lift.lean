import Goldman.QPivot
import Goldman.Minor
import Goldman.LiftPivot
import Goldman.LiftScale
import Goldman.LiftSharp

/-! Transfer the Rayleigh inequality from the Schur complement to a forced
coordinate. No individual minor needs to be invertible. -/

noncomputable section
namespace Goldman

variable {N : ℕ} {K : M N} {T : Bl N} {x : Fin N} {J : Fam N}

namespace Lift

variable {u v : V N} {r s : ℝ}

private theorem q_aff (J : Fam N) (T : Bl N) : Aff (q J T) :=
  fun K u t => q_upd K J T u t

/-- Choosing the original pivot as the update parameter keeps the new pivot nonzero
even when the original one is negative. -/
private theorem safe {a : ℝ} (ha : a ≠ 0) (r : ℝ) : a + a * r ^ 2 ≠ 0 := by
  rw [← mul_one_add]
  exact mul_ne_zero ha (by positivity)

private theorem delta_algebra {a t r y d D : ℝ} (ht : t ≠ 0) (hA : a + t * r ^ 2 ≠ 0)
    (h : a * y + t * D = (a + t * r ^ 2) * (y + a * t / (a + t * r ^ 2) * d)) :
    D = r ^ 2 * y + a * d := by
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hA] at h
  apply mul_left_cancel₀ ht
  linear_combination h

private theorem delta_at (hk : K.IsHermitian) (ha : (K x x).re ≠ 0)
    (hx : x ∉ T) (hxJ : x ∉ supp J) (hu : u x = (r : ℂ)) :
    delta (q J (insert x T)) K u = r ^ 2 * q J T (pivot K x) +
      (K x x).re * delta (q J T) (pivot K x) (proj K x u) := by
  let a := (K x x).re
  have hA := safe ha r
  have ha' : ((upd K u a) x x).re ≠ 0 := by
    rw [upd_diag K hu a]
    exact hA
  have h := q_pivot (upd_herm hk u a) ha' hx hxJ
  rw [q_upd K J (insert x T) u a, q_pivot hk ha hx hxJ, upd_diag K hu a,
    pivot_upd hk ha hu a hA, q_upd] at h
  exact delta_algebra ha hA h

private theorem shear_right {f : M N → ℝ} (hf : Aff f)
    (L : M N) (p w : V N) (c : ℝ) :
    mix f L p (w + (c : ℂ) • p) = mix f L p w := by
  rw [mix_comm, shear_mix hf, mix_comm]

set_option maxHeartbeats 800000 in
private theorem mix_algebra {a t r s y d e c b B : ℝ} (ht : t ≠ 0)
    (hA : a + t * r ^ 2 ≠ 0)
    (h : s ^ 2 * y + a * e + t * B =
        s ^ 2 * (y + a * t / (a + t * r ^ 2) * d) +
        (a + t * r ^ 2) * (e + (-t * r * s / (a + t * r ^ 2)) * c +
          (-t * r * s / (a + t * r ^ 2)) ^ 2 * d + a * t / (a + t * r ^ 2) * b)) :
    B = s ^ 2 * d + r ^ 2 * e - r * s * c + a * b := by
  apply mul_left_cancel₀ ht
  have h' : s ^ 2 * y + a * e + t * B =
      s ^ 2 * y + a * e + t * (s ^ 2 * d + r ^ 2 * e - r * s * c + a * b) := by
    rw [h]
    field_simp [hA] <;> ring
  exact add_left_cancel h'

/-- Polarization of the Schur update. The second projected direction changes
by a real shear along the first one. -/
private theorem mix_at (hk : K.IsHermitian) (ha : (K x x).re ≠ 0)
    (hx : x ∉ T) (hxJ : x ∉ supp J) (hu : u x = (r : ℂ)) (hv : v x = (s : ℂ)) :
    mix (q J (insert x T)) K u v =
      s ^ 2 * delta (q J T) (pivot K x) (proj K x u) +
      r ^ 2 * delta (q J T) (pivot K x) (proj K x v) -
      r * s * (delta (q J T) (pivot K x) (proj K x u + proj K x v) -
        delta (q J T) (pivot K x) (proj K x u) - delta (q J T) (pivot K x) (proj K x v)) +
      (K x x).re * mix (q J T) (pivot K x) (proj K x u) (proj K x v) := by
  let a := (K x x).re
  have hA := safe ha r
  have ha' : ((upd K u a) x x).re ≠ 0 := by
    rw [upd_diag K hu a]
    exact hA
  have h := delta_at (upd_herm hk u a) ha' hx hxJ hv
  rw [delta_upd (q_aff J (insert x T)) K u v a, delta_at hk ha hx hxJ hv,
    upd_diag K hu a, pivot_upd hk ha hu a hA, proj_upd hk ha hu hv a hA,
    q_upd, delta_upd (q_aff J T), shear_delta (q_aff J T), shear_right (q_aff J T),
    add_comm (proj K x v) (proj K x u), sub_right_comm] at h
  exact mix_algebra ha hA h

set_option maxHeartbeats 800000 in
private theorem ray_algebra {a y r s d e c b : ℝ} (ha : a ≠ 0) (hy : y ≠ 0)
    (h : ((c / y - d / y - e / y) / 2) ^ 2 ≤ d / y * (e / y) - b / y) :
    0 ≤ (r ^ 2 * y + a * d) / (a * y) * ((s ^ 2 * y + a * e) / (a * y)) -
      (s ^ 2 * d + r ^ 2 * e - r * s * (c - d - e) + a * b) / (a * y) := by
  calc
    0 ≤ (d / y * (e / y) - b / y - ((c / y - d / y - e / y) / 2) ^ 2) +
          (r * s / a + (c / y - d / y - e / y) / 2) ^ 2 :=
        add_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
    _ = _ := by field_simp [ha, hy] <;> ring

end Lift

open Lift in
/-- The Rayleigh property at a Schur complement lifts to the forced singleton. -/
theorem lift_ray (hk : K.IsHermitian) (ha : (K x x).re ≠ 0) (hx : x ∉ T)
    (hxJ : x ∉ supp J) (hq : q J T (pivot K x) ≠ 0) (hr : Ray (q J T) (pivot K x)) :
    Ray (q J (insert x T)) K := by
  apply ray_real (x := x) (q_aff J (insert x T))
  intro u v r s hu hv
  change 0 ≤ delta (q J (insert x T)) K u / q J (insert x T) K *
    (delta (q J (insert x T)) K v / q J (insert x T) K) -
      mix (q J (insert x T)) K u v / q J (insert x T) K
  rw [delta_at hk ha hx hxJ hu, delta_at hk ha hx hxJ hv,
    mix_at hk ha hx hxJ hu hv, q_pivot hk ha hx hxJ]
  exact ray_algebra (r := r) (s := s) ha hq
    (sharp (q_aff J T) hr (proj K x u) (proj K x v))

end Goldman
