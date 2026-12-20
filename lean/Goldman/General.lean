import Goldman.Finish

noncomputable section

open scoped ComplexOrder

namespace Goldman

variable {N n : ℕ} {P : (Bl N → Prop) → ℝ} {K : M N}

private theorem event_mono
    (hnonneg : ∀ E, 0 ≤ P E)
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    {E F : Bl N → Prop} (h : ∀ S, E S → F S) :
    P E ≤ P F := by
  have he : (fun S => F S ∧ E S) = E :=
    funext fun S => propext ⟨And.right, fun hE => ⟨h S hE, hE⟩⟩
  calc
    P E ≤ P E + P (fun S => F S ∧ ¬ E S) :=
      le_add_of_nonneg_right (hnonneg _)
    _ = P F := by rw [hsplit F E, he]

/-- Inclusion-exclusion for an arbitrary probability on the finite samples. -/
private theorem q_event
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    (hinc : ∀ T, P (fun S => T ⊆ S) = md T K) (J : Fam N) (T : Bl N) :
    q J T K = P (fun S => T ⊆ S ∧ avoid J S) := by
  induction J using Finset.induction_on generalizing T with
  | empty =>
    rw [q_empty, ← hinc T]
    simp [avoid]
  | @insert A J ha ih =>
    rw [q_insert ha, ih T, ih (T ∪ A)]
    have h := hsplit (fun S => T ⊆ S ∧ avoid J S) (fun S => A ⊆ S)
    have hyes : (fun S => (T ⊆ S ∧ avoid J S) ∧ A ⊆ S) =
        (fun S => T ∪ A ⊆ S ∧ avoid J S) := by
      funext S
      apply propext
      simp only [Finset.union_subset_iff]
      exact ⟨fun ⟨⟨ht, hj⟩, ha⟩ => ⟨⟨ht, ha⟩, hj⟩,
        fun ⟨⟨ht, ha⟩, hj⟩ => ⟨⟨ht, hj⟩, ha⟩⟩
    have hno : (fun S => (T ⊆ S ∧ avoid J S) ∧ ¬ A ⊆ S) =
        (fun S => T ⊆ S ∧ avoid (insert A J) S) := by
      funext S
      apply propext
      simp only [avoid, Finset.forall_mem_insert, D]
      exact ⟨fun ⟨⟨ht, hj⟩, ha⟩ => ⟨ht, ha, hj⟩,
        fun ⟨ht, ha, hj⟩ => ⟨⟨ht, hj⟩, ha⟩⟩
    rw [hyes, hno] at h
    linarith only [h]

private theorem q_event_avoid
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    (hinc : ∀ T, P (fun S => T ⊆ S) = md T K) (J : Fam N) :
    q J ∅ K = P (avoid J) := by
  rw [q_event hsplit hinc]
  simp

private theorem event_miss
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    (hinc : ∀ T, P (fun S => T ⊆ S) = md T K) (J : Fam N) (A : Bl N) :
    P (fun S => D A S ∧ avoid J S) = q J ∅ K - q J A K := by
  rw [q_event_avoid hsplit hinc, q_event hsplit hinc]
  have h := hsplit (avoid J) (fun S => A ⊆ S)
  have hyes : (fun S => avoid J S ∧ A ⊆ S) =
      (fun S => A ⊆ S ∧ avoid J S) :=
    funext fun S => propext and_comm
  have hno : (fun S => avoid J S ∧ ¬ A ⊆ S) =
      (fun S => D A S ∧ avoid J S) :=
    funext fun S => propext and_comm
  rw [hyes, hno] at h
  linarith only [h]

private theorem goldman_general_family (hk : K.PosSemidef)
    (hnonneg : ∀ E, 0 ≤ P E)
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    (hinc : ∀ T, P (fun S => T ⊆ S) = md T K)
    {I J : Fam N} {A : Bl N} (hv : Valid J) (hi : I ⊆ J)
    (ha : Disjoint A (supp J)) (hc : 0 < P (avoid J)) :
    0 < P (avoid J) ∧ 0 < P (avoid I) ∧
    P (fun S => D A S ∧ avoid J S) / P (avoid J) ≤
      P (fun S => D A S ∧ avoid I S) / P (avoid I) := by
  have hd : Dom J K := by
    intro S hSJ
    rw [q_event_avoid hsplit hinc]
    exact hc.trans_le (event_mono hnonneg hsplit fun _ hJ B hB => hJ B (hSJ hB))
  have hI := hd I hi
  have hJ := hd J (Finset.Subset.refl J)
  have hb := bound hk hv hd hi ha
  rw [event_miss hsplit hinc J A, event_miss hsplit hinc I A,
    ← q_event_avoid hsplit hinc J, ← q_event_avoid hsplit hinc I]
  refine ⟨hJ, hI, (div_le_div_iff₀ hJ hI).mpr ?_⟩
  linarith only [hb]

/-- Goldman's comparison for a law whose inclusion probabilities are the
principal minors of a positive semidefinite kernel. -/
theorem goldman_general (P : (Bl N → Prop) → ℝ) (K : M N) (hk : K.PosSemidef)
    (_hone : P (fun _ => True) = 1)
    (hnonneg : ∀ E, 0 ≤ P E)
    (hsplit : ∀ E F : Bl N → Prop, P E = P (fun S => E S ∧ F S) + P (fun S => E S ∧ ¬ F S))
    (hinc : ∀ T, P (fun S => T ⊆ S) = md T K)
    (_hn : 2 ≤ n) (A : Bl N) (B : Fin n → Bl N)
    (ha : ∀ i, Disjoint A (B i)) (hb : Pairwise fun i j => Disjoint (B i) (B j))
    (hc : 0 < P (C B n)) :
    0 < P (C B n) ∧ 0 < P (C B (n - 1)) ∧
    P (fun S => D A S ∧ C B n S) / P (C B n) ≤
      P (fun S => D A S ∧ C B (n - 1) S) / P (C B (n - 1)) := by
  let blocksBefore (k : ℕ) : Fam N :=
    (Finset.univ.filter (fun i : Fin n => i.val < k)).image B
  have mem_prefix {k : ℕ} {U : Bl N} :
      U ∈ blocksBefore k ↔ ∃ i : Fin n, i.val < k ∧ B i = U := by
    simp [blocksBefore]
  have hC (k : ℕ) : C B k = avoid (blocksBefore k) := by
    funext S
    apply propext
    constructor
    · intro h U hu
      obtain ⟨i, hi, rfl⟩ := mem_prefix.mp hu
      exact h i hi
    · intro h i hi
      exact h (B i) (mem_prefix.mpr ⟨i, hi, rfl⟩)
  have hv : Valid (blocksBefore n) := by
    intro U hu V hv hne
    change U ∈ blocksBefore n at hu
    change V ∈ blocksBefore n at hv
    obtain ⟨i, _, rfl⟩ := mem_prefix.mp hu
    obtain ⟨j, _, rfl⟩ := mem_prefix.mp hv
    exact hb (fun e => hne (congrArg B e))
  have hi : blocksBefore (n - 1) ⊆ blocksBefore n := by
    intro U hu
    obtain ⟨i, _, rfl⟩ := mem_prefix.mp hu
    exact mem_prefix.mpr ⟨i, i.isLt, rfl⟩
  have hd : Disjoint A (supp (blocksBefore n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨U, hu, hxu⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨i, _, rfl⟩ := mem_prefix.mp hu
    exact Finset.disjoint_left.mp (ha i) hx hxu
  rw [hC n] at hc
  rw [hC n, hC (n - 1)]
  exact goldman_general_family hk hnonneg hsplit hinc hv hi hd hc

end Goldman
