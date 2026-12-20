import Goldman.Pins

open scoped ComplexOrder

namespace Goldman

variable {N : ℕ} {J : Fam N} {K : M N} {x : Fin N}

/-- Strong induction allows the pinned comparison to be used at all admissible
matrices for every subfamily of a family obtained by deleting one block. -/
private theorem good_of_valid (J : Fam N) :
    Valid J → ∀ K : M N, K.PosDef → Dom J K → Good J K := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro hv K hk hd
    rcases Finset.eq_empty_or_nonempty J with he | ⟨A, hA⟩
    · subst J
      refine ⟨fun u v => ?_, fun u => ?_, ?_⟩
      · simp [lam, g, delta]
      · simp [g, delta]
      · intro I hI u
        have hi := Finset.subset_empty.mp hI
        subst I
        exact le_rfl
    have deletion (B : Bl N) (hB : B ∈ J) :
        Good (J.erase B) K ∧ Ray (q J ∅) K ∧
          ∀ u, g (q J ∅) K u ≤ g (q (J.erase B) ∅) K u := by
      have hs : Strong (J.erase B) := by
        intro I hi
        exact ih I (Finset.ssubset_iff_exists_subset_erase.mpr ⟨B, hB, hi⟩)
          (hv.mono (hi.trans (Finset.erase_subset B J)))
      have hdi := hd.mono (Finset.erase_subset B J)
      have hg := hs (J.erase B) (Finset.Subset.refl _) K hk hdi
      have hv' : Valid (insert B (J.erase B)) := by
        rw [Finset.insert_erase hB]
        exact hv
      have hb := Finset.notMem_erase B J
      obtain ⟨hp, -, hstep⟩ := pin_comparison hs hk hdi (valid_disjoint hv' hb)
      have heq : q J ∅ = (fun L => q (J.erase B) ∅ L - q (J.erase B) B L) := by
        funext L
        simpa only [Finset.insert_erase hB, Finset.empty_union] using q_insert hb ∅ L
      have hpos := hd J (Finset.Subset.refl _)
      rw [heq] at hpos
      refine ⟨hg, ?_⟩
      rw [heq]
      exact ray_sub hp (sub_pos.mp hpos) hg.1 hstep
    obtain ⟨hprev, hRay, hle⟩ := deletion A hA
    refine ⟨hRay, fun u => (hle u).trans (hprev.2.1 u), ?_⟩
    intro I hi u
    by_cases he : I = J
    · subst I
      exact le_rfl
    obtain ⟨B, hB, hiB⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hi, he⟩)
    obtain ⟨hg, -, hsub⟩ := deletion B hB
    exact (hsub u).trans (hg.2.2 I hiB u)

theorem good (hk : K.PosDef) (hv : Valid J) (hd : Dom J K) : Good J K :=
  good_of_valid J hv K hk hd

theorem dom_pivot (hk : K.PosDef) (hv : Valid J) (hd : Dom J K) (hx : x ∉ supp J) :
    Dom J (pivot K x) :=
  pivot_dom (fun I hi => good_of_valid I (hv.mono hi)) hk hd hx

end Goldman
