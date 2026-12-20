import Goldman.Pivot
import Goldman.Family

noncomputable section
namespace Goldman

/-- A coordinate outside all the blocks is a common pivot for every term. -/
theorem q_pivot {N : ℕ} {J : Fam N} {K : M N} {T : Bl N} {x : Fin N}
    (hk : K.IsHermitian) (ha : (K x x).re ≠ 0) (hx : x ∉ T) (hxJ : x ∉ supp J) :
    q J (insert x T) K = (K x x).re * q J T (pivot K x) := by
  unfold q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro I hI
  have hxi : x ∉ T ∪ supp I := by
    intro he
    exact (Finset.mem_union.mp he).elim hx
      (fun hi => hxJ (supp_mono (Finset.mem_powerset.mp hI) hi))
  rw [Finset.insert_union, md_pivot hk ha hxi, mul_left_comm]

end Goldman
