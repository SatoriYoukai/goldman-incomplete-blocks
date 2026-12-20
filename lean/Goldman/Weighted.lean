import Mathlib
import Goldman.Binet

open scoped Matrix

namespace Goldman

/-- Each row weight contributes exactly once to the corresponding maximal minor. -/
theorem weighted_binet {N p : ℕ} (Z : Matrix (Fin N) (Fin p) ℂ) (x : Fin N → ℂ) :
    (Zᴴ * Matrix.diagonal x * Z).det =
      ∑ S : {S : Finset (Fin N) // S.card = p},
        (↑(‖(Z.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2) : ℂ) *
          ∏ i ∈ S.val, x i := by
  rw [Matrix.mul_assoc, binet]
  refine Finset.sum_congr rfl ?_
  intro S _
  let e := S.val.orderEmbOfFin S.property
  have hrows : (Matrix.diagonal x * Z).submatrix e id =
      Matrix.diagonal (fun i => x (e i)) * Z.submatrix e id := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
  have hprod : (∏ i, x (e i)) = ∏ i ∈ S.val, x i := by
    have h := Finset.prod_map Finset.univ (S.val.orderEmbOfFin S.property).toEmbedding x
    rw [Finset.map_orderEmbOfFin_univ] at h
    exact h.symm
  rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, Complex.star_def,
    hrows, Matrix.det_mul, Matrix.det_diagonal, hprod, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  ac_rfl

end Goldman
