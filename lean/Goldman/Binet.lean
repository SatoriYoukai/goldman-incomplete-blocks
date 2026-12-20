import Mathlib

/-! The complex Cauchy–Binet formula with both minors indexed in increasing order. -/

namespace Goldman

open Finset Equiv

/-- A tuple of distinct indices is uniquely specified by its image and the
permutation of the increasing enumeration of that image. -/
private theorem binetSum {N p : ℕ} (w : (Fin p → Fin N) → ℂ)
    (hw : ∀ f, ¬ Function.Injective f → w f = 0) :
    (∑ f, w f) = ∑ S : {S : Finset (Fin N) // S.card = p},
      ∑ σ : Perm (Fin p), w (S.val.orderEmbOfFin S.property ∘ σ) := by
  classical
  rw [← Fintype.sum_prod_type']
  calc
    _ = ∑ f with Function.Injective f, w f := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      exact fun f hf h => hw f (fun hi => h (mem_filter.mpr ⟨hf, hi⟩))
    _ = _ := by
      symm
      refine sum_bij (fun x _ => x.1.val.orderEmbOfFin x.1.property ∘ x.2)
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _
        exact mem_filter.mpr ⟨mem_univ _,
          (x.1.val.orderEmbOfFin x.1.property).injective.comp x.2.injective⟩
      · rintro ⟨S, σ⟩ _ ⟨T, τ⟩ _ h
        change S.val.orderEmbOfFin S.property ∘ σ = T.val.orderEmbOfFin T.property ∘ τ at h
        have hST : S = T := by
          apply Subtype.ext
          have he := congrArg (fun f : Fin p → Fin N => univ.image f) h
          simpa only [← image_image, image_univ_equiv, image_orderEmbOfFin_univ] using he
        subst T
        have hστ : σ = τ :=
          Equiv.ext fun i => (S.val.orderEmbOfFin S.property).injective (congrFun h i)
        rw [hστ]
      · intro f hf
        have hinj : Function.Injective f := (mem_filter.mp hf).2
        let S : {S : Finset (Fin N) // S.card = p} :=
          ⟨univ.image f, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
        have hmem (i : Fin p) : f i ∈ Set.range (S.val.orderEmbOfFin S.property) := by
          rw [range_orderEmbOfFin]
          exact mem_image_of_mem f (mem_univ i)
        choose g hg using hmem
        have ginj : Function.Injective g := by
          intro i j hij
          apply hinj
          rw [← hg i, ← hg j, hij]
        let σ : Perm (Fin p) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
        exact ⟨(S, σ), mem_univ _, funext hg⟩

/-- Rectangular Cauchy–Binet. This includes the empty minor and the case p > N. -/
theorem binet {N p : ℕ} (A : Matrix (Fin p) (Fin N) ℂ) (B : Matrix (Fin N) (Fin p) ℂ) :
    (A * B).det = ∑ S : {S : Finset (Fin N) // S.card = p},
      (A.submatrix id (S.val.orderEmbOfFin S.property)).det *
        (B.submatrix (S.val.orderEmbOfFin S.property) id).det := by
  classical
  calc
    (A * B).det = ∑ f : Fin p → Fin N, (A.submatrix id f).det * ∏ i, B (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
        Fintype.piFinset_univ]
      rw [sum_comm]
      simp only [prod_mul_distrib, Matrix.submatrix_apply, id_eq, sum_mul, mul_assoc]
    _ = _ := by
      rw [binetSum]
      · refine sum_congr rfl ?_
        intro S _
        let e := S.val.orderEmbOfFin S.property
        rw [Matrix.det_apply' (B.submatrix e id), mul_sum]
        refine sum_congr rfl ?_
        intro σ _
        change ((A.submatrix id e).submatrix id σ).det * (∏ i, B (e (σ i)) i) =
          (A.submatrix id e).det * (((Perm.sign σ : ℤ) : ℂ) * ∏ i, B (e (σ i)) i)
        rw [Matrix.det_permute', mul_assoc, mul_left_comm]
      · intro f hf
        rw [Function.Injective] at hf
        push Not at hf
        obtain ⟨i, j, heq, hne⟩ := hf
        have hz : (A.submatrix id f).det = 0 :=
          Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) heq)
        rw [hz, zero_mul]

end Goldman
