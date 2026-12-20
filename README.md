# Conditional negative correlation for incomplete blocks in determinantal processes

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) answer
[Goldman's Conjecture 1, equation (5)](https://arxiv.org/pdf/1905.03579v5#page=3)
in the affirmative. A block is incomplete when at least one of its
points is absent from the sample. Given that all of a family of disjoint
blocks are incomplete, the events that two further blocks are incomplete
have nonpositive covariance. All blocks must be pairwise disjoint, and
the conditioning event must have positive probability.

## Proof

Theorem 2 compares the logarithmic derivatives of alternating sums of
principal minors. The proof allows the matrix to exceed the usual upper
bound for a determinantal kernel. Lemma 3 transfers a two-direction
inequality across a Schur complement. Lemma 4 uses a negative change of
one diagonal entry to obtain a bound that can be summed over the points
of a block. Section 5 applies the resulting derivative comparison to one
outside point at a time.

## Verification

The [Lean project](lean/README.md) addresses the finite complex
projection formulation of the conjecture. Its entry point is
[Goldman.goldman](lean/Goldman/Finish.lean). Theorem 1 of the paper
allows any finite process with Hermitian positive semidefinite inclusion
kernel. The projection theorem starts with a matrix with orthonormal
columns and weights the samples by squared moduli of maximal minors.
[Goldman.goldman_general](lean/Goldman/General.lean) gives the comparison
directly for finite laws satisfying the inclusion formula.

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and
hyperref, Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Goldman
lake env lean Audit.lean
~~~

A new PDF may have different metadata. The [audit](lean/Audit.lean)
prints the formal statement and its axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed all proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
