import Goldman.Basic

noncomputable section

open Matrix

namespace Goldman

variable {N : ℕ} {K : M N} {T A : Bl N} {x : Fin N} {J I : Fam N}

theorem q_insert (ha : A ∉ J) (T : Bl N) (K : M N) :
    q (insert A J) T K = q J T K - q J (T ∪ A) K := by
  unfold q
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hAS : A ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
  have hsupp : supp (insert A S) = A ∪ supp S := by
    simp [supp, Finset.biUnion_insert]
  rw [Finset.card_insert_of_notMem hAS, pow_succ, hsupp, ← Finset.union_assoc]
  ring

@[simp] theorem md_empty (K : M N) : md ∅ K = 1 := by
  let : IsEmpty (↥(∅ : Bl N)) := ⟨fun i => Finset.notMem_empty i.val i.property⟩
  unfold md
  rw [Matrix.det_isEmpty]
  exact Complex.one_re

@[simp] theorem q_empty (T : Bl N) (K : M N) : q ∅ T K = md T K := by
  simp [q, supp]

theorem supp_mono (h : I ⊆ J) : supp I ⊆ supp J := by
  intro i hi
  obtain ⟨B, hBI, hiB⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨B, h hBI, hiB⟩

theorem Valid.mono (hv : Valid J) (h : I ⊆ J) : Valid I := by
  intro B hB C hC hBC
  exact hv (h hB) (h hC) hBC

theorem Dom.mono (hd : Dom J K) (h : I ⊆ J) : Dom I K := by
  intro S hSI
  exact hd S (hSI.trans h)

theorem valid_disjoint (hv : Valid (insert A J)) (ha : A ∉ J) : Disjoint A (supp J) := by
  rw [Finset.disjoint_left]
  intro i hiA hiJ
  obtain ⟨B, hBJ, hiB⟩ := Finset.mem_biUnion.mp hiJ
  have hAB : A ≠ B := fun h => ha (h.symm ▸ hBJ)
  have hd : Disjoint A B :=
    hv (Finset.mem_insert_self A J) (Finset.mem_insert_of_mem hBJ) hAB
  exact Finset.disjoint_left.mp hd hiA hiB

theorem q_congr {L : M N} (he : ∀ i ∈ T ∪ supp J, ∀ j ∈ T ∪ supp J, K i j = L i j) :
    q J T K = q J T L := by
  unfold q
  apply Finset.sum_congr rfl
  intro S hS
  have hsub : T ∪ supp S ⊆ T ∪ supp J :=
    Finset.union_subset_union_right (supp_mono (Finset.mem_powerset.mp hS))
  congr 1
  unfold md
  have hs :
      K.submatrix (fun i : ↥(T ∪ supp S) => i.val) (fun i : ↥(T ∪ supp S) => i.val) =
        L.submatrix (fun i : ↥(T ∪ supp S) => i.val) (fun i : ↥(T ∪ supp S) => i.val) := by
    ext i j
    exact he i.val (hsub i.property) j.val (hsub j.property)
  rw [hs]

theorem q_unit_out (hx : x ∉ T) (hxJ : x ∉ supp J) (K : M N) (t : ℝ) :
    q J T (upd K (unitVec x) t) = q J T K := by
  apply q_congr
  intro i hi j _
  have hix : i ≠ x := by
    rintro rfl
    exact (Finset.mem_union.mp hi).elim hx hxJ
  have hi0 : unitVec x i = 0 := Pi.single_eq_of_ne hix 1
  simp [upd, Matrix.vecMulVec_apply, hi0]

end Goldman
