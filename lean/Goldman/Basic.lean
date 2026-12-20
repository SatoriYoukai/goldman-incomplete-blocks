import Mathlib

noncomputable section
open Matrix
namespace Goldman
abbrev V (N : ℕ) := Fin N → ℂ
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Bl (N : ℕ) := Finset (Fin N)
abbrev Fam (N : ℕ) := Finset (Bl N)
variable {N : ℕ}
def md (T : Bl N) (K : M N) : ℝ :=
  ((K.submatrix (fun i : T => i.val) (fun i : T => i.val)).det).re
def supp (J : Fam N) : Bl N := J.biUnion id
def q (J : Fam N) (T : Bl N) (K : M N) : ℝ :=
  ∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card * md (T ∪ supp I) K
def Valid (J : Fam N) : Prop := (J : Set (Bl N)).Pairwise Disjoint
def Dom (J : Fam N) (K : M N) : Prop := ∀ I ⊆ J, 0 < q I ∅ K
def upd (K : M N) (u : V N) (t : ℝ) : M N :=
  K + (t : ℂ) • vecMulVec u (star u)
def delta (h : M N → ℝ) (K : M N) (u : V N) : ℝ :=
  h (upd K u 1) - h K
def g (h : M N → ℝ) (K : M N) (u : V N) : ℝ :=
  delta h K u / h K
def lam (h : M N → ℝ) (K : M N) (u v : V N) : ℝ :=
  g h K u * g h K v - (delta h (upd K u 1) v - delta h K v) / h K
def Ray (h : M N → ℝ) (K : M N) : Prop :=
  ∀ u v, 0 ≤ lam h K u v
def step (h f : M N → ℝ) (K : M N) : Prop :=
  (∀ u, g f K u ≤ g h K u) ∧
  ∀ u v, Real.sqrt (lam h K u v) ≤ Real.sqrt (lam f K u v) +
    Real.sqrt ((g h K u - g f K u) * (g h K v - g f K v))
def Good (J : Fam N) (K : M N) : Prop :=
  Ray (q J ∅) K ∧ (∀ u, g (q J ∅) K u ≤ 0) ∧
    ∀ I ⊆ J, ∀ u, g (q J ∅) K u ≤ g (q I ∅) K u
def unitVec (x : Fin N) : V N := Pi.single x 1
def col (K : M N) (x : Fin N) : V N := fun i => K i x
def pivot (K : M N) (x : Fin N) : M N :=
  upd (upd K (col K x) (-1 / (K x x).re)) (unitVec x) 1
end Goldman
