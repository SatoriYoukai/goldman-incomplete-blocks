import Goldman.Projector
import Goldman.Family

noncomputable section
open scoped Matrix
namespace Goldman

variable {N p : ℕ}

/-- Sum over the p-element samples, using rows in strictly increasing order. -/
def prob (Z : Matrix (Fin N) (Fin p) ℂ) (E : Bl N → Prop) : ℝ := by
  classical
  exact ∑ S : {S : Bl N // S.card = p},
    if E S.val then ‖(Z.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 else 0

theorem prob_univ (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1) :
    prob Z (fun _ => True) = 1 := by
  let _ : IsEmpty (↥(∅ : Bl N)) := ⟨fun i => Finset.notMem_empty _ i.property⟩
  simpa [prob, Matrix.det_isEmpty] using inclusion Z hZ ∅

theorem prob_mono (Z : Matrix (Fin N) (Fin p) ℂ) {E F : Bl N → Prop}
    (h : ∀ S, E S → F S) : prob Z E ≤ prob Z F := by
  unfold prob
  refine Finset.sum_le_sum ?_
  intro S _
  by_cases he : E S.val
  · simp [he, h S.val he]
  · rw [if_neg he]
    split
    · exact sq_nonneg _
    · exact le_rfl

/-- An incomplete block has at least one element outside the sample. -/
def D (A S : Bl N) : Prop := ¬ A ⊆ S

def avoid (J : Fam N) (S : Bl N) : Prop := ∀ A ∈ J, D A S

/-- The inclusion-exclusion polynomial counts samples containing T for which
every block in J is incomplete. No disjointness is required for this identity. -/
theorem q_prob (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    (J : Fam N) (T : Bl N) :
    q J T (Z * Zᴴ) = prob Z (fun S => T ⊆ S ∧ avoid J S) := by
  induction J using Finset.induction_on generalizing T with
  | empty =>
    rw [q_empty, md, ← inclusion Z hZ T]
    unfold prob
    refine Finset.sum_congr rfl ?_
    intro S _
    by_cases h : T ⊆ S.val <;> simp [avoid, h]
  | @insert A J ha ih =>
    rw [q_insert ha, ih T, ih (T ∪ A)]
    unfold prob
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro S _
    have hins : avoid (insert A J) S.val ↔ ¬ A ⊆ S.val ∧ avoid J S.val :=
      Finset.forall_mem_insert A J (fun B => D B S.val)
    by_cases h : A ⊆ S.val <;> by_cases ht : T ⊆ S.val <;>
      by_cases hj : avoid J S.val <;> simp [hins, Finset.union_subset_iff, h, ht, hj]

theorem q_avoid (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1) (J : Fam N) :
    q J ∅ (Z * Zᴴ) = prob Z (avoid J) := by
  rw [q_prob Z hZ]
  simp

theorem prob_miss (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    (J : Fam N) (A : Bl N) :
    prob Z (fun S => D A S ∧ avoid J S) =
      q J ∅ (Z * Zᴴ) - q J A (Z * Zᴴ) := by
  rw [q_avoid Z hZ, q_prob Z hZ]
  unfold prob
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases h : A ⊆ S.val <;> by_cases hj : avoid J S.val <;> simp [D, h, hj]

/-- Positivity of the full conditioning event suffices for the entire
downward family in the algebraic inequality. -/
theorem dom_of_prob (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    {J : Fam N} (h : 0 < prob Z (avoid J)) : Dom J (Z * Zᴴ) := by
  intro I hi
  rw [q_avoid Z hZ]
  exact h.trans_le (prob_mono Z fun S hS A ha => hS A (hi ha))

end Goldman
