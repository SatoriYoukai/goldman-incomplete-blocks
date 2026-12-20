import Goldman.Basic

open Filter Matrix
open scoped Topology ComplexOrder

namespace Goldman

private theorem continuous_minor {N : ℕ} (T : Bl N) : Continuous (md T) := by
  have hc : Continuous (fun L : M N => L) := continuous_id
  exact Complex.continuous_re.comp
    (hc.matrix_submatrix (fun i : T => i.val) (fun i : T => i.val)).matrix_det

private theorem continuous_block_sum {N : ℕ} (J : Fam N) (T : Bl N) :
    Continuous (q J T) := by
  unfold q
  exact continuous_finsetSum _ fun I _ =>
    continuous_const.mul (continuous_minor (T ∪ supp I))

/-- Regularize the kernel by a positive scalar multiple of the identity.
All subfamily denominators remain positive near zero by finiteness. -/
theorem bound_limit {N : ℕ} {K : M N} {I J : Fam N} {T : Bl N}
    (hk : K.PosSemidef) (hd : Dom J K)
    (h : ∀ L : M N, L.PosDef → Dom J L →
      q I T L * q J ∅ L ≤ q J T L * q I ∅ L) :
    q I T K * q J ∅ K ≤ q J T K * q I ∅ K := by
  let L : ℝ → M N := fun t => K + t • (1 : M N)
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 K) := by
    have hzero : L 0 = K := by simp [L]
    exact hzero ▸ ((hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (L 0)))
  have hq (A : Fam N) (B : Bl N) :
      Tendsto (fun t => q A B (L t)) (𝓝[>] (0 : ℝ)) (𝓝 (q A B K)) :=
    ((continuous_block_sum A B).tendsto K).comp hL
  have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ A ∈ J.powerset, 0 < q A ∅ (L t) := by
    refine (eventually_all_finset J.powerset).2 ?_
    intro A hA
    exact (hq A ∅).eventually_const_lt (hd A (Finset.mem_powerset.mp hA))
  refine le_of_tendsto_of_tendsto ((hq I T).mul (hq J ∅)) ((hq J T).mul (hq I ∅)) ?_
  filter_upwards [self_mem_nhdsWithin, hdom] with t ht hdt
  have hone : (1 : M N).PosDef := PosDef.one
  exact h (L t) (PosDef.posSemidef_add hk (hone.smul (show 0 < t from ht)))
    (fun A hA => hdt A (Finset.mem_powerset.mpr hA))

end Goldman
