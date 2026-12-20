import Goldman.PinBasic

noncomputable section
open scoped ComplexOrder
namespace Goldman

variable {N : ℕ} {J : Fam N} {K L : M N}

/-- Agreement on the support persists after either of the two rank-one
increments used in the Rayleigh difference. -/
private theorem neg_transfer (he : ∀ i ∈ supp J, ∀ j ∈ supp J, K i j = L i j)
    (hq : 0 < q J ∅ L) (hr : Ray (q J ∅) L) :
    q J ∅ K ≠ 0 ∧ Ray (q J ∅) K := by
  have h0 : q J ∅ K = q J ∅ L := by
    apply q_congr
    simpa only [Finset.empty_union] using he
  refine ⟨h0.trans_ne hq.ne', ?_⟩
  intro u v
  have h1 (w : V N) : q J ∅ (upd K w 1) = q J ∅ (upd L w 1) := by
    apply q_congr
    simp only [Finset.empty_union]
    intro i hi j hj
    simp only [upd, Matrix.add_apply, he i hi j hj]
  have h2 : q J ∅ (upd (upd K u 1) v 1) = q J ∅ (upd (upd L u 1) v 1) := by
    apply q_congr
    simp only [Finset.empty_union]
    intro i hi j hj
    simp only [upd, Matrix.add_apply, he i hi j hj]
  unfold lam g delta
  rw [h0, h1 u, h1 v, h2]
  exact hr u v

/-- For a positive update, positivity of the full family controls that
of every subfamily via the ordering of the logarithmic increments. -/
private theorem neg_dom (hd : Dom J K) (hg : Good J K) (u : V N)
    {s : ℝ} (hs : 0 ≤ s) (hq : 0 < q J ∅ (upd K u s)) : Dom J (upd K u s) := by
  have hfac (I : Fam N) (hI : I ⊆ J) :
      q I ∅ (upd K u s) = (1 + s * g (q I ∅) K u) * q I ∅ K := by
    rw [q_upd, g, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (hd I hI).ne']
  rw [hfac J (Finset.Subset.refl J)] at hq
  have hj := pos_of_mul_pos_left hq (hd J (Finset.Subset.refl J)).le
  intro I hI
  rw [hfac I hI]
  exact mul_pos (hj.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (hg.2.2 I hI u) hs) 1)) (hd I hI)

/-- The negative branch is represented on the untouched support by
a positive rank-one update along the pivot column. -/
theorem neg_base {x : Fin N} {t : ℝ}
    (hG : ∀ L : M N, L.PosDef → Dom J L → Good J L)
    (hk : K.PosDef) (hd : Dom J K) (hxJ : x ∉ supp J)
    (hn : q J {x} K + t * q J ∅ K < 0) :
    ((upd K (unitVec x) t) x x).re ≠ 0 ∧
      q J ∅ (pivot (upd K (unitVec x) t) x) ≠ 0 ∧
      Ray (q J ∅) (pivot (upd K (unitVec x) t) x) := by
  have hg := hG K hk hd
  have hj := hd J (Finset.Subset.refl J)
  have hdlt : delta (q J ∅) K (col K x) ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hj).mp (hg.2.1 (col K x))
  let a := (K x x).re + t
  have ha : a < 0 := by
    apply lt_of_not_ge
    intro h
    have hm := mul_nonneg h hj.le
    dsimp only [a] at hm
    rw [q_single hk hxJ] at hn
    linarith only [hn, hdlt, hm]
  have hxx : ((upd K (unitVec x) t) x x).re = a := by
    have hu : unitVec x x = 1 := Pi.single_eq_same _ _
    simp [upd, Matrix.vecMulVec_apply, hu, a]
  let s := -1 / a
  let P := upd K (col K x) s
  have hs : 0 < s := div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) ha
  have hp : P.PosDef := upd_pos hk (col K x) hs.le
  have hv : q J ∅ P = (q J {x} K + t * q J ∅ K) / a := by
    dsimp only [P, s]
    rw [q_upd, q_single hk hxJ, eq_div_iff ha.ne, add_mul,
      mul_right_comm (-1 / a), div_mul_cancel₀ _ ha.ne]
    dsimp only [a]
    ring
  have hq : 0 < q J ∅ P := hv.symm ▸ div_pos_of_neg_of_neg hn ha
  have hdom : Dom J P := neg_dom hd hg (col K x) hs.le hq
  refine ⟨hxx.trans_ne ha.ne, neg_transfer ?_ hq (hG P hp hdom).1⟩
  intro i hi j hj'
  have hu (z : Fin N) (hz : z ∈ supp J) : unitVec x z = 0 := by
    apply Pi.single_eq_of_ne
    exact fun h => hxJ (h ▸ hz)
  rw [pivot, hxx]
  simp [P, s, upd, Matrix.vecMulVec_apply, col, hu i hi, hu j hj']

end Goldman
