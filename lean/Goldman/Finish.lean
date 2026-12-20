import Goldman.Law
import Goldman.Bound

noncomputable section
open scoped Matrix ComplexOrder
namespace Goldman

variable {N p n : ℕ}

/-- Comparison for nested subfamilies, before indexing the blocks. -/
theorem goldman_family (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    {I J : Fam N} {A : Bl N} (hv : Valid J) (hi : I ⊆ J)
    (ha : Disjoint A (supp J)) (hc : 0 < prob Z (avoid J)) :
    0 < prob Z (avoid J) ∧ 0 < prob Z (avoid I) ∧
    prob Z (fun S => D A S ∧ avoid J S) / prob Z (avoid J) ≤
      prob Z (fun S => D A S ∧ avoid I S) / prob Z (avoid I) := by
  have hd := dom_of_prob Z hZ hc
  have hI := hd I hi
  have hJ := hd J (Finset.Subset.refl J)
  have hb := bound (Matrix.posSemidef_self_mul_conjTranspose Z) hv hd hi ha
  rw [prob_miss Z hZ J A, prob_miss Z hZ I A, ← q_avoid Z hZ J, ← q_avoid Z hZ I]
  refine ⟨hJ, hI, (div_le_div_iff₀ hJ hI).mpr ?_⟩
  linarith only [hb]

/-- C_k for the first k blocks. Index i in Fin n denotes the paper's i+1. -/
def C (B : Fin n → Bl N) (k : ℕ) (S : Bl N) : Prop :=
  ∀ i : Fin n, i.val < k → D (B i) S

private def initial (B : Fin n → Bl N) (k : ℕ) : Fam N :=
  (Finset.univ.filter (fun i : Fin n => i.val < k)).image B

private theorem mem_initial {B : Fin n → Bl N} {k : ℕ} {U : Bl N} :
    U ∈ initial B k ↔ ∃ i : Fin n, i.val < k ∧ B i = U := by
  simp [initial]

private theorem C_eq (B : Fin n → Bl N) (k : ℕ) : C B k = avoid (initial B k) := by
  funext S
  apply propext
  constructor
  · intro h U hu
    obtain ⟨i, hi, rfl⟩ := mem_initial.mp hu
    exact h i hi
  · intro h i hi
    exact h (B i) (mem_initial.mpr ⟨i, hi, rfl⟩)

/-- Goldman's Conjecture 1, equation (5). Fin N represents the ground set in
its natural order. No nonemptiness of blocks or covering condition is assumed.
The proof also works without the numerical restrictions on p and n. -/
theorem goldman (_hp : 1 < p) (_hpN : p < N)
    (Z : Matrix (Fin N) (Fin p) ℂ) (hZ : Zᴴ * Z = 1)
    (_hn : 2 ≤ n) (A : Bl N) (B : Fin n → Bl N)
    (ha : ∀ i, Disjoint A (B i)) (hb : Pairwise fun i j => Disjoint (B i) (B j))
    (hc : 0 < prob Z (C B n)) :
    0 < prob Z (C B n) ∧ 0 < prob Z (C B (n - 1)) ∧
    prob Z (fun S => D A S ∧ C B n S) / prob Z (C B n) ≤
      prob Z (fun S => D A S ∧ C B (n - 1) S) / prob Z (C B (n - 1)) := by
  have hv : Valid (initial B n) := by
    intro U hu V hv hne
    change U ∈ initial B n at hu
    change V ∈ initial B n at hv
    obtain ⟨i, _, rfl⟩ := mem_initial.mp hu
    obtain ⟨j, _, rfl⟩ := mem_initial.mp hv
    exact hb (fun e => hne (congrArg B e))
  have hi : initial B (n - 1) ⊆ initial B n := by
    intro U hu
    obtain ⟨i, _, rfl⟩ := mem_initial.mp hu
    exact mem_initial.mpr ⟨i, i.isLt, rfl⟩
  have hd : Disjoint A (supp (initial B n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨U, hu, hxu⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨i, _, rfl⟩ := mem_initial.mp hu
    exact Finset.disjoint_left.mp (ha i) hx hxu
  rw [C_eq B n] at hc
  rw [C_eq B n, C_eq B (n - 1)]
  exact goldman_family Z hZ hv hi hd hc

end Goldman
