import Goldman.Main

open Matrix
open scoped ComplexOrder

namespace Goldman

variable {N : ℕ} {J : Fam N} {K L : M N}

/-- On a negative rank-one step each inclusion-exclusion sum can only increase. -/
private theorem dom_sub_one (hk : K.PosDef) (hv : Valid J) (hd : Dom J K) (u : V N) :
    Dom J (upd K u (-1)) := by
  intro I hI
  have hp := hd I hI
  have hg := (good hk (hv.mono hI) (hd.mono hI)).2.1 u
  have hδ : delta (q I ∅) K u ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hp).mp hg
  rw [q_upd, neg_one_mul]
  exact add_pos_of_pos_of_nonneg hp (neg_nonneg.mpr hδ)

/-- Keep the unremoved summands explicit so that every intermediate matrix
is a positive semidefinite perturbation of the positive definite endpoint. -/
private theorem dom_sub_sum (hv : Valid J) (hl : L.PosDef) {m : ℕ}
    (v : Fin m → V N) (s : Finset (Fin m)) (hk : K.PosDef) (hd : Dom J K)
    (he : K = L + ∑ i ∈ s, vecMulVec (v i) (star (v i))) : Dom J L := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    rw [Finset.sum_empty, add_zero] at he
    exact he ▸ hd
  | @insert i s hi ih =>
    have hstep : upd K (v i) (-1) = L + ∑ j ∈ s, vecMulVec (v j) (star (v j)) := by
      rw [upd, he, Finset.sum_insert hi, Complex.ofReal_neg, Complex.ofReal_one,
        neg_smul, one_smul]
      abel
    refine ih ?_ (dom_sub_one hk hv hd (v i)) hstep
    rw [hstep]
    exact hl.add_posSemidef (posSemidef_sum s fun j _ => posSemidef_vecMulVec_self_star (v j))

/-- The admissible domain is downward closed inside the positive definite cone. -/
theorem downward (hk : K.PosDef) (hv : Valid J) (hd : Dom J K) (hl : L.PosDef)
    (hdif : (K - L).PosSemidef) : Dom J L := by
  obtain ⟨m, v, he⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hdif
  apply dom_sub_sum hv hl v Finset.univ hk hd
  rw [← he, add_comm L, sub_add_cancel]

end Goldman
