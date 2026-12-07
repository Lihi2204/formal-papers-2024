# Algebras and Varieties Where Sasaki Operations Form an Adjoint Pair

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *Algebras and varieties where Sasaki operations form an adjoint pair* (`arXiv:2408.03432v1`).

## Formalization Notes

The notes below record two minor statement/proof-step discrepancies in the compiled LaTeX source (`main.tex`, `arXiv:2408.03432v1`) of Ivan Chajda and Helmut Länger, *Algebras and varieties where Sasaki operations form an adjoint pair*, together with their compiling counterexamples and repaired formal statements.

### 1. Proposition 2.5(ii): Conclusion Condition `(A1)` vs. `(A2)`

- **Source location**: `main.tex`, lines 338 and 355 (`arXiv:2408.03432v1`).
- **Note**: The statement of Proposition 2.5(ii) reads:
  > if $\mathbf L$ is dually weakly orthomodular then $\mathbf L$ satisfies identity `(B2)` and hence $\odot$ and $\to$ satisfy condition `(A1)`,
  whereas the proof on line 355 proves identity `(B2)` and concludes condition `(A2)` via Theorem 2.2(ii). As stated, condition `(A1)` does not follow from dual weak orthomodularity.
- **Counterexample**: Equip the two-element Boolean lattice `Bool` with the constant unary operation `xᶜ := false`. For all `x, y : Bool`, `(x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ) = (x ⊔ y) ⊓ x = x`, so `(Bool, ⊔, ⊓, fun _ ↦ false)` is dually weakly orthomodular. However, `(false ⊙ false) = false ≤ false` while `false ≤ (false → false)` reduces to `false ≤ false` (true), whereas `(true ⊙ false) = false ≤ false` while `true ≤ (false → false) = false` is false, violating condition `(A1)`. Formalized in `Papers.arxiv_2408_03432.bool_constFalse_duallyWeaklyOrthomodular_not_condA1` (`Papers/arxiv_2408_03432/Lattices.lean`).
- **Formalization**: A dually weakly orthomodular lattice satisfies identity `(B2)` and therefore its Sasaki operations `(S1)` satisfy condition `(A2)`, formalized in `Papers.arxiv_2408_03432.prop8_ii` (`Papers/arxiv_2408_03432/Lattices.lean`).

### 2. Section 3 Figure 4 Non-Adjointness Proof Step (`a ⊔ b = a ⊔ (a' ⊓ b)`)

- **Source location**: `main.tex`, lines 573–574 (`arXiv:2408.03432v1`).
- **Note**: In the proof that no `λ`-lattice `(A, ⊔, ⊓)` inducing the 10-element bounded poset with involution of Figure 4 has adjoint Sasaki operations `(S2)`, line 573 writes `b ≤ a ⊔ b = a ⊔ (a' ⊓ b) = a' → b`. In Figure 4, `a` and `b` are incomparable (`a ∥ b`), so `a ⊔ b ∈ U(a, b) = {d', 1}` cannot equal `a ⊔ (a' ⊓ b) = a ⊔ 0 = a` (and indeed `b ≰ a`, as noted on line 575).
- **Formalization**: The conclusion itself holds unconditionally for every `λ`-lattice `(A, ⊔, ⊓)` whose induced order is Figure 4: pairing `b` and `c` against `d'` (using `U(b, d) = U(c, d) = {a', 1}`, `b ≤ d'`, and `c ≤ d'`) yields a contradiction with `(A1)` and `(A2)` in every case. Formalized in `Papers.arxiv_2408_03432.Fig4Elem.not_isAdjointPair_sasaki_of_order` (`Papers/arxiv_2408_03432/LambdaExamples.lean`).

## Source & Attribution

- **Title**: *Algebras and varieties where Sasaki operations form an adjoint pair*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2024 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03432 (`arXiv:2408.03432v1`); arXiv `math.RA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, examples, and counterexamples across Sections 1–4 of `arXiv:2408.03432v1` are formalized in Lean 4 inside `namespace Papers.arxiv_2408_03432` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement/proof-step discrepancies in the compiled preprint (Proposition 2.5(ii) and an intermediate equation in the Figure 4 proof) are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2408_03432.lean`: top-level module importing all submodules below.
- `Papers/arxiv_2408_03432/Defs.lean`: projections, dual maps, adjoint pairs `(A1)`–`(A2)`, monotonicity (Lemma 1.1), classical Heyting and Boolean examples, lattice Sasaki operations `(S1)` and equational conditions `(OM)`, `(B1)`, `(B2)`, `λ`-lattices with Sasaki operations `(S2)` and conditions `(C1)`–`(F2)`, ordered commutative semirings with unary operation `(S3)` and conditions `(3)`–`(6)`, and orthomodular pseudorings (Definition 4.3, `(S4)`).
- `Papers/arxiv_2408_03432/FiniteCarriers.lean`: finite inductive carrier types for Figures 1–7 (`Fig1Elem`, `PentagonN5`, `Fig3Elem`, `Fig4Elem`, `Fig5Elem`, `FanoPoint`, `Fig6Elem`, `Fig7Elem`) and the 6-element non-associative orthomodular pseudoring `Ex45Elem` of Example 4.5.
- `Papers/arxiv_2408_03432/Lattices.lean`: Section 1 Sasaki projection/dual-map range and idempotence results, Lemma 1.2, the 12-element complemented modular lattice of Figure 1, independence of `(B1)` and `(B2)` (Proposition 2.1), Theorem 2.2, Proposition 2.3, Remark 2.4 on finite distributive lattices, Proposition 2.5 with counterexample to `(A1)` under dual weak orthomodularity, and the non-modular pentagon `N_5` (Example 2.6).
- `Papers/arxiv_2408_03432/LambdaLattices.lean`: implications among `(C1)`–`(F2)`, Lemma 3.1, order compatibility and lattice characterization of `λ`-lattices, Proposition 3.2, Theorem 3.6, Theorem 3.7, and closure of Sasaki adjointness under binary products, arbitrary indexed products, and subalgebras.
- `Papers/arxiv_2408_03432/LambdaExamples.lean`: concrete `λ`-lattice models and counterexamples of Figure 3 and Example 3.3 (including impossibility of `(D2) ∧ (E2)` on Figure 3), Figure 4 (failure of Sasaki adjointness for every compatible `λ`-lattice structure), Figure 5 and Example 3.4 (and Remark 3.5), Figure 6 and Example 3.8 (16-element Fano-plane `λ`-lattice satisfying `(C1)` and `(C2)` while failing `(A1)` and `(A2)`), and Figure 7 / Example 3.9 with non-lattice finite direct powers `Fin (n + 1) → Fig7Elem`.
- `Papers/arxiv_2408_03432/SemiringsAndPseudorings.lean`: Theorem 4.1, Boolean rings as ordered unary semirings (Example 4.2, instantiated on `AsBoolRing (Bool × Bool)` and `AsBoolRing (Set ℕ)`), Theorem 4.4 constructing the explicit bijection `OrthomodularPseudoring.equivComplOrthomodularLattice` between orthomodular lattices and orthomodular pseudorings, the 6-element `Ex45Elem` Sasaki tables `(S4)` (Example 4.5), and Theorem 4.6 establishing adjointness of `(S4)` on every orthomodular pseudoring (with finite and real Hilbert-plane closed subspace instantiations).
- `## Formalization Notes`: statement and proof-step notes for `arXiv:2408.03432v1`.
