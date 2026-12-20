import Mathlib
import Goldman.Weighted

open scoped Matrix Topology

namespace Goldman

/- Row scaling by a common factor on T is a rank-at-most-|T| update to the
   Gram matrix. Move this update to the T by T principal submatrix. -/
private theorem det_row_weight {N p : ℕ} (Z : Matrix (Fin N) (Fin p) ℂ)
    (hZ : Zᴴ * Z = 1) (T : Finset (Fin N)) (a : ℂ) :
    (Zᴴ * Matrix.diagonal (fun i => if i ∈ T then a else 1) * Z).det =
      (1 + (a - 1) • (Z * Zᴴ).submatrix (fun i : T => i.val) (fun i : T => i.val)).det := by
  let U := Zᴴ.submatrix id (fun i : T => i.val)
  let V := Z.submatrix (fun i : T => i.val) id
  have hVU : V * U = (Z * Zᴴ).submatrix (fun i : T => i.val) (fun i : T => i.val) := by
    apply Matrix.ext
    intro i j
    rfl
  have hgram : Zᴴ * Matrix.diagonal (fun i => if i ∈ T then a else 1) * Z =
      1 + (a - 1) • (U * V) := by
    rw [← hZ]
    apply Matrix.ext
    intro i j
    have hsum : (U * V) i j =
        ∑ k : Fin N, if k ∈ T then Zᴴ i k * Z k j else 0 := by
      rw [Finset.sum_ite_mem Finset.univ T (fun k => Zᴴ i k * Z k j), Finset.univ_inter]
      exact Finset.sum_coe_sort T (fun k => Zᴴ i k * Z k j)
    rw [Matrix.add_apply, Matrix.smul_apply, hsum, smul_eq_mul,
      Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Matrix.mul_diagonal]
    by_cases hk : k ∈ T <;> simp only [hk, if_true, if_false] <;> ring
  rw [hgram, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hVU]

private theorem scaled_weight {N : ℕ} (T S : Finset (Fin N)) (z : ℂ) (hz : z ≠ 0) :
    z ^ T.card * (∏ i ∈ S, if i ∈ T then z⁻¹ else 1) = z ^ (T \ S).card := by
  rw [Finset.prod_ite_mem S T (fun _ => z⁻¹), Finset.prod_const,
    Finset.inter_comm S T, ← Finset.card_sdiff_add_card_inter T S,
    pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

/-- Inclusion probabilities of arbitrary sets, including the empty set and
sets larger than the rank. Multiplication by z^|T| clears all inverse powers
of z, and evaluation at zero leaves precisely the samples containing T. -/
theorem inclusion {N p : ℕ} (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    (T : Finset (Fin N)) :
    (∑ S : {S : Finset (Fin N) // S.card = p},
      if T ⊆ S.val then ‖(Z.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 else 0) =
      ((Z * Zᴴ).submatrix (fun i : T => i.val) (fun i : T => i.val)).det.re := by
  let K := (Z * Zᴴ).submatrix (fun i : T => i.val) (fun i : T => i.val)
  let w := fun S : {S : Finset (Fin N) // S.card = p} =>
    ‖(Z.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2
  let f := fun z : ℂ => ∑ S : {S : Finset (Fin N) // S.card = p},
    (w S : ℂ) * z ^ (T \ S.val).card
  let g := fun z : ℂ => (z • (1 : Matrix T T ℂ) + (1 - z) • K).det
  have hf : Continuous f := by
    exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_pow _))
  have hg : Continuous g := by
    exact (continuous_id.smul continuous_const |>.add
      ((continuous_const.sub continuous_id).smul continuous_const)).matrix_det
  have hfg : f 0 = g 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
      hf.continuousWithinAt hg.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have hscale : z • (1 : Matrix T T ℂ) + (1 - z) • K =
        z • (1 + (z⁻¹ - 1) • K) := by
      rw [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hz, mul_one]
    change f z = (z • (1 : Matrix T T ℂ) + (1 - z) • K).det
    unfold f
    rw [hscale, Matrix.det_smul, Fintype.card_coe, ← det_row_weight Z hZ T,
      weighted_binet, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [mul_left_comm (z ^ T.card), scaled_weight T S.val z hz]
  have hg0 : g 0 = K.det := by simp [g]
  change (∑ S : {S : Finset (Fin N) // S.card = p}, if T ⊆ S.val then w S else 0) = K.det.re
  rw [← hg0, ← hfg]
  unfold f
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases h : T ⊆ S.val
  · simp [h, Finset.sdiff_eq_empty_iff_subset.mpr h]
  · have hn : (T \ S.val).card ≠ 0 := by
      simpa only [Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] using h
    simp [h, zero_pow hn]

end Goldman
