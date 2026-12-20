import Goldman.QPivot
import Goldman.Minor

noncomputable section
open scoped ComplexOrder

namespace Goldman
variable {N : ℕ} {J : Fam N} {K : M N} {T : Bl N} {x : Fin N}

/-- The induction hypothesis, including every subfamily of the current family. -/
def Strong (J : Fam N) : Prop :=
  ∀ I ⊆ J, ∀ K : M N, K.PosDef → Dom I K → Good I K

theorem q_single (hk : K.PosDef) (hxJ : x ∉ supp J) :
    q J {x} K = (K x x).re * q J ∅ K - delta (q J ∅) K (col K x) := by
  have ha := (diag_pos hk x).ne'
  rw [show ({x} : Bl N) = insert x ∅ from rfl,
    q_pivot hk.isHermitian ha (Finset.notMem_empty x) hxJ,
    pivot, q_unit_out (Finset.notMem_empty x) hxJ, q_upd]
  field_simp
  ring

/-- A principal pivot outside the blocks preserves the smaller domain. -/
theorem pivot_dom (hs : Strong J) (hk : K.PosDef) (hd : Dom J K)
    (hx : x ∉ supp J) : Dom J (pivot K x) := by
  intro I hI
  have hqi := hd I hI
  have hg := (hs I hI K hk (hd.mono hI)).2.1 (col K x)
  have hδ : delta (q I ∅) K (col K x) ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hqi).mp hg
  have hxi : x ∉ supp I := fun h => hx (supp_mono hI h)
  rw [pivot, q_unit_out (Finset.notMem_empty x) hxi, q_upd]
  exact add_pos_of_pos_of_nonneg hqi
    (mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (diag_pos hk x).le) hδ)

/-- The coefficient of a forced diagonal variable is the sum with that
coordinate removed from the forced set. -/
theorem q_unit_in (hx : x ∉ T) (hxJ : x ∉ supp J) (K : M N) (t : ℝ) :
    q J (insert x T) (upd K (unitVec x) t) =
      q J (insert x T) K + t * q J T K := by
  unfold q
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro I hI
  have hxi : x ∉ T ∪ supp I := fun he => (Finset.mem_union.mp he).elim hx
    (fun hi => hxJ (supp_mono (Finset.mem_powerset.mp hI) hi))
  rw [Finset.insert_union, md_unit K t hxi]
  ring

private theorem pin_comm (K : M N) (u v : V N) (s t : ℝ) :
    upd (upd K u s) v t = upd (upd K v t) u s := by
  exact add_right_comm K _ _

/-- Applying a pivot commutes with changing a different diagonal entry. -/
theorem pivot_unit_comm {y : Fin N} (hy : y ≠ x) (K : M N) (t : ℝ) :
    pivot (upd K (unitVec x) t) y = upd (pivot K y) (unitVec x) t := by
  have hz : unitVec x y = 0 := Pi.single_eq_of_ne hy 1
  have hyc : col (upd K (unitVec x) t) y = col K y := by
    funext i
    simp [col, upd, Matrix.vecMulVec_apply, hz]
  have hyy : (upd K (unitVec x) t) y y = K y y := congrFun hyc y
  rw [pivot, hyc, hyy, pin_comm K (unitVec x), pin_comm _ (unitVec x)]
  rfl

/-- The normalized first difference decreases upon deleting a forced point. -/
theorem pin_g_mono (hx : x ∉ T) (hxJ : x ∉ supp J)
    (hh : 0 < q J (insert x T) K) (hf : 0 < q J T K)
    (hr : Ray (q J (insert x T)) K) (u : V N) :
    g (q J T) K u ≤ g (q J (insert x T)) K u := by
  have h := hr u (unitVec x)
  unfold lam g delta at h
  rw [q_unit_in hx hxJ K, q_unit_in hx hxJ (upd K u 1)] at h
  unfold g delta
  field_simp at h ⊢
  nlinarith

/-- Shifting the marked diagonal is equivalent to mixing the two sums. -/
theorem pin_ray_mix (hx : x ∉ T) (hxJ : x ∉ supp J) (t : ℝ)
    (hr : Ray (q J (insert x T)) (upd K (unitVec x) t)) :
    Ray (fun L => q J (insert x T) L + t * q J T L) K := by
  intro u v
  have h := hr u v
  unfold lam g delta at h ⊢
  rw [pin_comm K (unitVec x) u, pin_comm K (unitVec x) v,
    pin_comm (upd K u 1) (unitVec x) v] at h
  simp only [q_unit_in hx hxJ] at h
  exact h

end Goldman
