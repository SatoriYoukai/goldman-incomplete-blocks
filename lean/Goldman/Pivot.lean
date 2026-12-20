import Goldman.Basic

noncomputable section
open Matrix
open scoped ComplexOrder

namespace Goldman

variable {N : ℕ} {K : M N} {T : Bl N} {x : Fin N}

/- Move the inserted index to a single last row and column, using the
same permutation on both sides of the minor. -/
private def pBorder (K : M N) (T : Bl N) (x : Fin N) :
    Matrix (↥T ⊕ PUnit.{1}) (↥T ⊕ PUnit.{1}) ℂ :=
  fromBlocks (K.submatrix (fun i : T => i.val) (fun j : T => j.val))
    (Matrix.of fun (i : T) _ => K i.val x)
    (Matrix.of fun _ (j : T) => K x j.val)
    (Matrix.of fun _ _ => K x x)

private theorem md_insert_border (K : M N) (hx : x ∉ T) :
    md (insert x T) K = (pBorder K T x).det.re := by
  let e : (↥T ⊕ PUnit.{1}) ≃ ↥(insert x T : Bl N) :=
    (Equiv.optionEquivSumPUnit ↥T).symm.trans (Finset.subtypeInsertEquivOption hx).symm
  let A := K.submatrix (fun i : ↥(insert x T : Bl N) => i.val)
    (fun j : ↥(insert x T : Bl N) => j.val)
  have h : A.submatrix e e = pBorder K T x := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  change A.det.re = _
  rw [← Matrix.det_submatrix_equiv_self e A, h]

private theorem pUnit_off (hx : x ∉ T) (i : T) : unitVec x i.val = 0 := by
  apply Pi.single_eq_of_ne
  exact fun h => hx (h ▸ i.property)

/-- Schur elimination in a principal minor with a nonzero Hermitian pivot. -/
theorem md_pivot (hk : K.IsHermitian) (ha : (K x x).re ≠ 0) (hx : x ∉ T) :
    md (insert x T) K = (K x x).re * md T (pivot K x) := by
  let a : ℂ := (K x x).re
  have hd : a = K x x := hk.coe_re_apply_self x
  have hn : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let A := K.submatrix (fun i : T => i.val) (fun j : T => j.val)
  let B : Matrix ↥T PUnit.{1} ℂ := Matrix.of fun i _ => K i.val x
  let C : Matrix PUnit.{1} ↥T ℂ := Matrix.of fun _ j => K x j.val
  let D : Matrix PUnit.{1} PUnit.{1} ℂ := Matrix.of fun _ _ => K x x
  let E : Matrix PUnit.{1} PUnit.{1} ℂ := Matrix.of fun _ _ => a⁻¹
  let _ : Invertible D := ⟨E, by
      apply Matrix.ext
      rintro ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Fintype.sum_unique, E, D, Matrix.of_apply,
        Matrix.one_apply_eq, ← hd, inv_mul_cancel₀ hn], by
      apply Matrix.ext
      rintro ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Fintype.sum_unique, E, D, Matrix.of_apply,
        Matrix.one_apply_eq, ← hd, mul_inv_cancel₀ hn]⟩
  have hE : ⅟D = E := rfl
  have hD : D.det = a := by rw [Matrix.det_unique]; exact hd.symm
  have hs : A - B * ⅟D * C =
      (pivot K x).submatrix (fun i : T => i.val) (fun j : T => j.val) := by
    apply Matrix.ext
    intro i j
    simp only [A, B, C, hE, E, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, pivot, upd, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
      Goldman.col, hk.apply, pUnit_off hx, zero_mul, mul_zero, add_zero,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv,
      a, div_eq_mul_inv]
    ring
  rw [md_insert_border K hx]
  change (fromBlocks A B C D).det.re = _
  rw [Matrix.det_fromBlocks₂₂, hD, hs]
  exact Complex.re_ofReal_mul _ _

/-- Changing one diagonal entry adds its complementary principal cofactor.
The remaining minor is allowed to be singular or empty. -/
theorem md_unit (K : M N) (t : ℝ) (hx : x ∉ T) :
    md (insert x T) (upd K (unitVec x) t) = md (insert x T) K + t * md T K := by
  let B := pBorder K T x
  let e : ↥T ⊕ PUnit.{1} := Sum.inr PUnit.unit
  let r : ↥T ⊕ PUnit.{1} → ℂ := Sum.elim (fun _ => 0) (fun _ => t)
  have h : pBorder (upd K (unitVec x) t) T x = B.updateRow e (B e + r) := by
    have hxx : unitVec x x = 1 := Pi.single_eq_same _ _
    apply Matrix.ext
    rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [Matrix.updateRow_apply, B, pBorder, e, r, upd, Matrix.vecMulVec_apply,
        pUnit_off hx, hxx]
  have hd : B.updateRow e r =
      fromBlocks (K.submatrix (fun i : T => i.val) (fun j : T => j.val))
        (Matrix.of fun (i : T) (_ : PUnit.{1}) => K i.val x) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => (t : ℂ)) := by
    apply Matrix.ext
    rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [Matrix.updateRow_apply, B, pBorder, e, r]
  rw [md_insert_border _ hx, md_insert_border K hx, h, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, hd, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => (t : ℂ)),
    Matrix.of_apply, Complex.add_re, Complex.re_mul_ofReal, mul_comm t]
  <;> rfl

private theorem pivot_upd_hermitian (h : K.IsHermitian) (u : V N) (t : ℝ) :
    (upd K u t).IsHermitian := by
  exact h.add ((posSemidef_vecMulVec_self_star u).isHermitian.smul
    (show IsSelfAdjoint (t : ℂ) by simp [IsSelfAdjoint]))

theorem pivot_pos (hk : K.PosDef) (x : Fin N) : (pivot K x).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
    (pivot_upd_hermitian (pivot_upd_hermitian hk.isHermitian _ _) _ _)
  intro v hv
  have hd : ((K x x).re : ℂ) = K x x := hk.isHermitian.coe_re_apply_self x
  have hn : K x x ≠ 0 := (hk.diag_pos (i := x)).ne'
  have hrow : star (Goldman.col K x) = K.row x :=
    funext fun i => hk.isHermitian.apply x i
  have hcol : K *ᵥ unitVec x = Goldman.col K x := mulVec_single_one K x
  let c := (K *ᵥ v) x / K x x
  let w := v - c • unitVec x
  have hwx : (K *ᵥ w) x = 0 := by
    dsimp only [w]
    rw [mulVec_sub, mulVec_smul, hcol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have hproject : upd K (Goldman.col K x) (-1 / (K x x).re) *ᵥ v = K *ᵥ w := by
    unfold upd
    dsimp only [w]
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
      mulVec_sub, mulVec_smul, hcol, hrow, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_one, hd]
    have hc : (-1 / K x x) * (K.row x ⬝ᵥ v) = -c := by
      dsimp only [c]
      rw [mulVec_apply]
      ring
    rw [hc, neg_smul, sub_eq_add_neg]
  have horth : star w ⬝ᵥ (K *ᵥ w) = star v ⬝ᵥ (K *ᵥ w) := by
    have he : star (unitVec x) ⬝ᵥ (K *ᵥ w) = 0 := by
      rw [unitVec, Pi.star_single, single_dotProduct, hwx, mul_zero]
    change star (v - c • unitVec x) ⬝ᵥ (K *ᵥ w) = _
    rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, he, smul_zero, sub_zero]
  have hquad : star v ⬝ᵥ (pivot K x *ᵥ v) =
      star w ⬝ᵥ (K *ᵥ w) + star (v x) * v x := by
    rw [pivot, upd, Complex.ofReal_one, one_smul, add_mulVec, hproject, dotProduct_add,
      horth, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul]
    simp only [unitVec, Pi.star_single, star_one, single_dotProduct, one_mul,
      dotProduct_single, mul_one, Pi.star_apply, smul_eq_mul, mul_comm]
  change 0 < star v ⬝ᵥ (pivot K x *ᵥ v)
  rw [hquad]
  by_cases hw : w = 0
  · have hvx : v x ≠ 0 := by
      intro hx
      have heq : v = c • unitVec x := sub_eq_zero.mp hw
      have hc : c = 0 := by
        simpa [unitVec, hx] using (congrFun heq x).symm
      exact hv (by rw [heq, hc, zero_smul])
    exact add_pos_of_nonneg_of_pos (hk.posSemidef.dotProduct_mulVec_nonneg w)
      (star_mul_self_pos (IsRegular.of_ne_zero hvx))
  · exact add_pos_of_pos_of_nonneg (hk.dotProduct_mulVec_pos hw) (star_mul_self_nonneg _)

end Goldman
