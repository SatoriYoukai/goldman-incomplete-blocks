import Goldman.Main
import Goldman.Limit

noncomputable section
open scoped ComplexOrder

namespace Goldman

variable {N : ℕ} {K : M N} {I J : Fam N} {T : Bl N} {x : Fin N}

private theorem factor_scalar {a b c d e r : ℝ} (hc : c ≠ 0) (he : e ≠ 0)
    (ha : a = d * b) (hs : d * c = d * e - r) :
    a / e = b / c * (d - r / e) := by
  have h : d * c / e = d - r / e := by
    rw [hs, sub_div, mul_div_cancel_right₀ _ he]
  rw [ha, ← h, ← mul_div_assoc, mul_left_comm, div_mul_cancel₀ _ hc]

set_option maxHeartbeats 800000 in
/-- Factor off one selected point. The quotient for the remaining points uses
the Schur complement with a unit entry restored in the unused coordinate. -/
private theorem factor_ratio (hk : K.PosDef) (hd : Dom J K)
    (hp : Dom J (pivot K x)) (hx : x ∉ T) (hxJ : x ∉ supp J) :
    q J (insert x T) K / q J ∅ K =
      q J T (pivot K x) / q J ∅ (pivot K x) *
        ((K x x).re - g (q J ∅) K (col K x)) := by
  have ha := (diag_pos hk x).ne'
  have he := q_pivot hk.isHermitian ha (Finset.notMem_empty x) hxJ
  rw [Finset.insert_empty] at he
  unfold g
  exact factor_scalar (hp J (Finset.Subset.refl J)).ne' (hd J (Finset.Subset.refl J)).ne'
    (q_pivot hk.isHermitian ha hx hxJ) (he.symm.trans (q_single hk hxJ))

/-- On the positive definite domain the quotients are nonnegative and
increase when the family of conditioned blocks is enlarged. -/
private theorem ratio_mono (hk : K.PosDef) (hv : Valid J) (hd : Dom J K)
    (hi : I ⊆ J) (ht : Disjoint T (supp J)) :
    0 ≤ q J T K / q J ∅ K ∧ q I T K / q I ∅ K ≤ q J T K / q J ∅ K := by
  induction T using Finset.induction_on generalizing K with
  | empty =>
    rw [div_self (hd J (Finset.Subset.refl J)).ne', div_self (hd I hi).ne']
    exact ⟨zero_le_one, le_rfl⟩
  | @insert x T hx ih =>
    obtain ⟨hxJ, hT⟩ := Finset.disjoint_insert_left.mp ht
    have hxI : x ∉ supp I := fun h => hxJ (supp_mono hi h)
    have hp := dom_pivot hk hv hd hxJ
    obtain ⟨hpos, hle⟩ := @ih (pivot K x) (pivot_pos hk x) hp hT
    have hg := good hk hv hd
    have hgI := good hk (hv.mono hi) (hd.mono hi)
    have hJ := sub_nonneg.mpr ((hg.2.1 (col K x)).trans (diag_pos hk x).le)
    have hI := sub_nonneg.mpr ((hgI.2.1 (col K x)).trans (diag_pos hk x).le)
    rw [factor_ratio hk hd hp hx hxJ, factor_ratio hk (hd.mono hi) (hp.mono hi) hx hxI]
    exact ⟨mul_nonneg hpos hJ,
      mul_le_mul hle (sub_le_sub le_rfl (hg.2.2 I hi (col K x))) hI hpos⟩

/-- Cross-multiplied comparison, also valid for singular kernels. -/
theorem bound (hk : K.PosSemidef) (hv : Valid J) (hd : Dom J K)
    (hi : I ⊆ J) (ht : Disjoint T (supp J)) :
    q I T K * q J ∅ K ≤ q J T K * q I ∅ K := by
  refine bound_limit hk hd ?_
  intro L hl hL
  exact (div_le_div_iff₀ (hL I hi) (hL J (Finset.Subset.refl J))).mp
    (ratio_mono hl hv hL hi ht).2

end Goldman
