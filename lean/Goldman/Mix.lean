import Goldman.Basic

noncomputable section
namespace Goldman

/- A normalized signed combination controls both first and second differences. -/
variable {N : ℕ} {h f : M N → ℝ} {K : M N}

private theorem value_mix {c : M N → ℝ} {a b p : ℝ}
    (hh : 0 < h K) (hf : 0 < f K) (hc : c K ≠ 0)
    (he : ∀ L, c L = a * h L + b * f L) (hp : b * f K = p * c K)
    (L : M N) :
    c L / c K = (1 - p) * (h L / h K) + p * (f L / f K) := by
  have ha : a * h K = (1 - p) * c K := by linarith only [he K, hp]
  calc
    c L / c K = (a * h L + b * f L) / c K := by rw [he L]
    _ = (a * h K / c K) * (h L / h K) + (b * f K / c K) * (f L / f K) := by
      field_simp <;> ring
    _ = _ := by rw [ha, hp, mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc]

private theorem g_mix {c : M N → ℝ} {p : ℝ}
    (hm : ∀ L, c L / c K = (1 - p) * (h L / h K) + p * (f L / f K))
    (u : V N) :
    g c K u = (1 - p) * g h K u + p * g f K u := by
  simp only [g, delta, sub_div, hm]
  ring

set_option maxHeartbeats 800000 in
private theorem lam_mix {c : M N → ℝ} {p : ℝ}
    (hm : ∀ L, c L / c K = (1 - p) * (h L / h K) + p * (f L / f K))
    (u v : V N) :
    lam c K u v = (1 - p) * lam h K u v + p * lam f K u v -
      p * (1 - p) * ((g h K u - g f K u) * (g h K v - g f K v)) := by
  unfold lam
  rw [g_mix hm u, g_mix hm v]
  simp only [delta, sub_div, hm]
  ring

private theorem geom_add {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*b) + Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by
  apply Real.le_sqrt_of_sq_le
  have he : Real.sqrt (a*d) * Real.sqrt (b*c) = Real.sqrt (a*b) * Real.sqrt (c*d) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hd), ← Real.sqrt_mul (mul_nonneg ha hb)]
    ring_nf
  linarith only [Real.sq_sqrt (mul_nonneg ha hb), Real.sq_sqrt (mul_nonneg hc hd),
    Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc),
    he, sq_nonneg (Real.sqrt (a*d) - Real.sqrt (b*c))]

theorem step_trans {j : M N → ℝ} (a : step h f K) (b : step f j K) : step h j K := by
  refine ⟨fun u => (b.1 u).trans (a.1 u), ?_⟩
  intro u v
  have hd := geom_add (sub_nonneg.mpr (a.1 u)) (sub_nonneg.mpr (a.1 v))
    (sub_nonneg.mpr (b.1 u)) (sub_nonneg.mpr (b.1 v))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at hd
  linarith only [a.2 u v, b.2 u v, hd]


private theorem scalar_forw {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hp : ∀ p : ℝ, 1 < p → 0 ≤ (1-p)*A + p*B - p*(1-p)*D) :
    Real.sqrt A ≤ Real.sqrt B + Real.sqrt D := by
  by_contra! h
  have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt ha, add_sq, Real.sq_sqrt hb, Real.sq_sqrt hd] at hsq
  let s := A - B - D
  have hs : 2 * Real.sqrt B * Real.sqrt D < s := by
    dsimp [s]
    linarith only [hsq]
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hq : ∀ t : ℝ, 0 < t → 0 ≤ B - t*s + t^2*D := by
    intro t ht
    dsimp [s]
    linarith only [hp (1+t) (by linarith only [ht])]
  rcases hd.eq_or_lt with hz | hd'
  · have hh := hq ((B+1)/s) (by positivity)
    rw [div_mul_cancel₀ _ hs0.ne', ← hz] at hh
    linarith only [hh]
  · have hdisc := pow_lt_pow_left₀ hs (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hd] at hdisc
    let t := s/(2*D)
    have ht : 0 < t := div_pos hs0 (by positivity)
    have he : t * (2*D) = s := div_mul_cancel₀ _ (by positivity)
    have hh := mul_nonneg (show 0 ≤ 4 * D by positivity) (hq t ht)
    have hid : 4 * D * (B - t*s + t^2*D) = 4*B*D - s^2 := by
      calc
        _ = 4*B*D - s^2 + (t * (2*D) - s)^2 := by ring
        _ = _ := by rw [he]; ring
    rw [hid] at hh
    linarith only [hdisc, hh]

private theorem scalar_back {A B D p : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hs : Real.sqrt A ≤ Real.sqrt B + Real.sqrt D) (hp : 1 < p) :
    0 ≤ (1-p)*A + p*B - p*(1-p)*D := by
  have hA := Real.sqrt_le_iff.mp hs
  calc
    0 ≤ (p-1) * ((Real.sqrt B + Real.sqrt D)^2 - A) +
        (Real.sqrt B - (p-1) * Real.sqrt D)^2 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hA.2)) (sq_nonneg _)
    _ = (1-p)*A + p*(Real.sqrt B)^2 - p*(1-p)*(Real.sqrt D)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hb, Real.sq_sqrt hd]

/-- Negative members of the pencil supply all mixing weights p > 1. -/
theorem step_of_ray (hh : 0 < h K) (hf : 0 < f K)
    (hhR : Ray h K) (hfR : Ray f K) (hg : ∀ u, g f K u ≤ g h K u)
    (hn : ∀ t : ℝ, h K + t * f K < 0 → Ray (fun L => h L + t * f L) K) :
    step h f K := by
  refine ⟨hg, ?_⟩
  intro u v
  apply scalar_forw (hhR u v) (hfR u v)
    (mul_nonneg (sub_nonneg.mpr (hg u)) (sub_nonneg.mpr (hg v)))
  intro p hp
  let w := h K / (p - 1)
  have hp' := sub_pos.mpr hp
  have hw : 0 < w := div_pos hh hp'
  have he : (p - 1) * w = h K := mul_div_cancel₀ _ hp'.ne'
  let t := -p * w / f K
  have ht : t * f K = -p * w := div_mul_cancel₀ _ hf.ne'
  have hk : h K + t * f K = -w := by linarith only [he, ht]
  have hk' : h K + t * f K < 0 := hk.trans_lt (neg_neg_of_pos hw)
  have ht' : t * f K = p * (h K + t * f K) := by rw [hk, ht]; ring
  have hm := value_mix (a := 1) (b := t) (p := p) (c := fun L => h L + t * f L)
    hh hf hk'.ne (fun L => by simp only [one_mul]) ht'
  rw [← lam_mix hm u v]
  exact hn t hk' u v

/-- When f dominates h strictly at K, the step bound certifies the difference. -/
theorem ray_sub (hh : 0 < h K) (hf : h K < f K) (hfR : Ray f K)
    (hs : step h f K) :
    Ray (fun L => f L - h L) K ∧ ∀ u, g (fun L => f L - h L) K u ≤ g f K u := by
  have hd := sub_pos.mpr hf
  let p := f K / (f K - h K)
  have hp : 1 < p := (one_lt_div hd).mpr (sub_lt_self _ hh)
  have he : 1 * f K = p * (f K - h K) := by
    rw [one_mul]
    exact (div_mul_cancel₀ _ hd.ne').symm
  have hm := value_mix (a := -1) (b := 1) (p := p) (c := fun L => f L - h L)
    hh (hh.trans hf) hd.ne' (fun L => by ring) he
  constructor
  · intro u v
    rw [lam_mix hm u v]
    exact scalar_back (hfR u v)
      (mul_nonneg (sub_nonneg.mpr (hs.1 u)) (sub_nonneg.mpr (hs.1 v))) (hs.2 u v) hp
  · intro u
    rw [g_mix hm u]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hp.le) (sub_nonneg.mpr (hs.1 u))]

end Goldman
