import Goldman.Negative
import Goldman.Lift
import Goldman.Mix

noncomputable section
open scoped ComplexOrder

namespace Goldman
variable {N : ℕ} {J : Fam N} {K : M N} {T : Bl N} {x : Fin N}

/-- Lift one pivot at a time on the positive branch. -/
private theorem pin_positive (hs : Strong J) (hk : K.PosDef) (hd : Dom J K)
    (ht : Disjoint T (supp J)) : 0 < q J T K ∧ Ray (q J T) K := by
  induction T using Finset.induction_on generalizing K with
  | empty =>
    exact ⟨hd J (Finset.Subset.refl J), (hs J (Finset.Subset.refl J) K hk hd).1⟩
  | @insert y T hy ih =>
    obtain ⟨hyJ, hT⟩ := Finset.disjoint_insert_left.mp ht
    obtain ⟨hp, hr⟩ := ih (pivot_pos hk y) (pivot_dom hs hk hd hyJ) hT
    have ha := diag_pos hk y
    refine ⟨?_, lift_ray hk.isHermitian ha.ne' hy hyJ hp.ne' hr⟩
    rw [q_pivot hk.isHermitian ha.ne' hy hyJ]
    exact mul_pos ha hp

/-- On the negative branch, eliminate every other forced point first.
Their positive pivots commute with the change in the marked diagonal. -/
private theorem pin_negative (hs : Strong J) (hk : K.PosDef) (hd : Dom J K)
    (ht : Disjoint T (supp J)) (hx : x ∉ T) (hxJ : x ∉ supp J)
    {t : ℝ} (hn : q J (insert x T) K + t * q J T K < 0) :
    Ray (q J (insert x T)) (upd K (unitVec x) t) := by
  induction T using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨ha, hq, hr⟩ := neg_base (hs J (Finset.Subset.refl J)) hk hd hxJ hn
    exact lift_ray (upd_herm hk.isHermitian _ _) ha (Finset.notMem_empty x) hxJ hq hr
  | @insert y T hy ih =>
    obtain ⟨hyJ, hT⟩ := Finset.disjoint_insert_left.mp ht
    have hxy : x ≠ y := fun e => hx (Finset.mem_insert.mpr (.inl e))
    have hxT : x ∉ T := fun h => hx (Finset.mem_insert_of_mem h)
    have hyx : y ∉ insert x T := by simp [Ne.symm hxy, hy]
    have ha := diag_pos hk y
    rw [Finset.insert_comm, q_pivot hk.isHermitian ha.ne' hyx hyJ,
      q_pivot hk.isHermitian ha.ne' hy hyJ, mul_left_comm t, ← mul_add] at hn
    have hn' := neg_of_mul_neg_right hn ha.le
    have hr := ih (pivot_pos hk y) (pivot_dom hs hk hd hyJ) hT hxT hn'
    have hq : q J (insert x T) (upd (pivot K y) (unitVec x) t) ≠ 0 := by
      rw [q_unit_in hxT hxJ]
      exact hn'.ne
    have hz : unitVec x y = 0 := Pi.single_eq_of_ne (Ne.symm hxy) 1
    have ha' : ((upd K (unitVec x) t) y y).re ≠ 0 := by
      simpa [upd, Matrix.vecMulVec_apply, hz] using ha.ne'
    rw [Finset.insert_comm]
    apply lift_ray (upd_herm hk.isHermitian _ _) ha' hyx hyJ
    · rw [pivot_unit_comm (Ne.symm hxy)]
      exact hq
    · rw [pivot_unit_comm (Ne.symm hxy)]
      exact hr

/-- Release all forced points outside the conditioned blocks. -/
theorem pin_comparison (hs : Strong J) (hk : K.PosDef) (hd : Dom J K)
    (ht : Disjoint T (supp J)) :
    0 < q J T K ∧ Ray (q J T) K ∧ step (q J T) (q J ∅) K := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨hp, hr⟩ := pin_positive hs hk hd ht
    exact ⟨hp, hr, fun _ => le_rfl, fun u v => by simp⟩
  | @insert x T hx ih =>
    obtain ⟨hp, hr⟩ := pin_positive hs hk hd ht
    obtain ⟨hxJ, hT⟩ := Finset.disjoint_insert_left.mp ht
    obtain ⟨hf, hs', hstep⟩ := ih hT
    refine ⟨hp, hr, step_trans ?_ hstep⟩
    apply step_of_ray hp hf hr hs' (pin_g_mono hx hxJ hp hf hr)
    intro t hn
    exact pin_ray_mix hx hxJ t (pin_negative hs hk hd hT hx hxJ hn)

end Goldman
