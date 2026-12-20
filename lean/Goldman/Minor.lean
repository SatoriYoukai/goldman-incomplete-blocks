import Goldman.Basic

noncomputable section
open Matrix
open scoped ComplexOrder

namespace Goldman

variable {N : ℕ} {K : M N}

/-- Border the matrix by a unit pivot. Only the added row depends on the scalar,
so the determinant is affine even when the original matrix is singular. -/
private theorem det_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) (t : ℂ) :
    (A + t • vecMulVec u v).det =
      A.det + t * ((A + (1 : ℂ) • vecMulVec u v).det - A.det) := by
  let B (s : ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    fromBlocks 1 (s • replicateRow Unit v) (-replicateCol Unit u) A
  let i : Unit ⊕ ι := Sum.inl ()
  let r : Unit ⊕ ι → ℂ := Sum.elim (fun _ => 0) v
  have hb (s : ℂ) : (B s).det = (A + s • vecMulVec u v).det := by
    unfold B
    rw [det_fromBlocks_one₁₁, Matrix.neg_mul, Matrix.mul_smul, sub_neg_eq_add,
      vecMulVec_eq Unit]
  have hr (s : ℂ) : B s = (B 0).updateRow i (B 0 i + s • r) := by
    apply Matrix.ext
    intro a b
    rcases a with ⟨⟩ | a <;> cases b <;> simp [B, i, r, updateRow_apply]
  have hd (s : ℂ) : (A + s • vecMulVec u v).det =
      (B 0).det + s * ((B 0).updateRow i r).det := by
    rw [← hb s, hr s, det_updateRow_add, det_updateRow_smul, updateRow_eq_self]
  have hz : (B 0).det = A.det := by simpa using hb 0
  rw [hd t, hd 1, hz]
  ring

theorem md_upd (K : M N) (T : Bl N) (u : V N) (t : ℝ) :
    md T (upd K u t) = md T K + t * delta (md T) K u := by
  let A := K.submatrix (fun i : T => i.val) (fun i : T => i.val)
  let v : T → ℂ := fun i => u i.val
  unfold delta md upd
  rw [Complex.ofReal_one]
  change (A + (t : ℂ) • vecMulVec v (star v)).det.re =
    A.det.re + t * ((A + (1 : ℂ) • vecMulVec v (star v)).det.re - A.det.re)
  rw [det_affine A v (star v) (t : ℂ)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, zero_mul, sub_zero]

theorem q_upd (K : M N) (J : Fam N) (T : Bl N) (u : V N) (t : ℝ) :
    q J T (upd K u t) = q J T K + t * delta (q J T) K u := by
  unfold delta q
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro I _
  rw [md_upd K (T ∪ supp I) u t]
  unfold delta
  ring

theorem upd_herm (hk : K.IsHermitian) (u : V N) (t : ℝ) :
    (upd K u t).IsHermitian := by
  have ht : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
  exact hk.add ((posSemidef_vecMulVec_self_star u).isHermitian.smul ht)

theorem upd_pos (hk : K.PosDef) (u : V N) {t : ℝ} (ht : 0 ≤ t) :
    (upd K u t).PosDef :=
  hk.add_posSemidef ((posSemidef_vecMulVec_self_star u).smul (show 0 ≤ (t : ℂ) from Complex.nonneg_iff.mpr ⟨ht, rfl⟩))

theorem diag_pos (hk : K.PosDef) (x : Fin N) : 0 < (K x x).re :=
  (Complex.pos_iff.mp (hk.diag_pos (i := x))).1

theorem md_pos (hk : K.PosDef) (T : Bl N) : 0 < md T K := by
  have h : Function.Injective (fun i : T => i.val) := Subtype.val_injective
  exact (Complex.pos_iff.mp (hk.submatrix h).det_pos).1

end Goldman
