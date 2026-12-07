# A Note on Deligne's Formula (`arXiv:2406.18185`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Schenzel, *A note on Deligne's formula* (`arXiv:2406.18185`,
published in *Journal of Pure and Applied Algebra*, DOI: `10.1016/j.jpaa.2024.107754`).

## Scope

Every compiled definition, construction, lemma, proposition, theorem, corollary, and example in
`arx-del.tex` is formalized in `Papers.arxiv_2406_18185` and
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no extra axioms, no `sorry`, and no unproved hypotheses.

Reusable background theorems promoted to `PaperLib` under standard Lean axioms:

- `PaperLib.Algebra.ModuleTower.Emmanouil`: Emmanouil's theorem characterizing Mittag-Leffler
  and pro-zero inverse towers via vanishing of `lim` and `lim¹` after tensoring with `R[T]`.
- `PaperLib.RingTheory.LocalCohomology.IdealTransform`: the ideal transform functor
  `Ideal.idealTransform` (`D_J(M) = \varinjlim \mathrm{Hom}_R(J^n, M)`), the canonical exact
  sequence `0 → Γ_J(M) → M → D_J(M) → H¹_J(M) → 0`, and localization isomorphism
  `M_x ≃ₗ[R] (D_J(M))_x` for `x ∈ J`.

See [Formalization Notes](#formalization-notes) for verified counterexamples and repairs to the literal sheaf-axiom
conditions `(1)` and `(2)` stated in Definition-Observation  (Section 5); Corollary
 and all main results hold unconditionally as proved on Mathlib's canonical
associated sheaf `AlgebraicGeometry.tilde`.

## Module Map

| Module | Paper Section / Labels | Main Contents |
| --- | --- | --- |
| `Papers.arxiv_2406_18185.KoszulSystem` | Section 2, (A)–(B) | Power sequences `x^(n)`, Koszul homology inverse systems `{H_i(x^(n); M)}`, Koszul co-complex direct systems `{K^•(x^(n); M)}` |
| `Papers.arxiv_2406_18185.CechComplex` | Section 2, (B) | Algebraic Čech complex `\check{C}_x(M)`, colimit isomorphisms `\varinjlim K^•(x^(n); M) ≅ \check{C}_x(M)` and `\varinjlim H^i(x^(n); M) ≃ \check{H}^i_x(M)` |
| `Papers.arxiv_2406_18185.GlobalCech` | Section 2, (B) | Global Čech complex `\check{D}_x(M)`, short exact sequence `0 → \check{D}_x(M)[-1] → \check{C}_x(M) → M → 0`, four-term exact sequence `0 → \check{H}^0_x(M) → M → \check{D}^0_x(M) → \check{H}^1_x(M) → 0` |
| `Papers.arxiv_2406_18185.WeaklySecant` | Section 2, ,  | Weakly pro-regular and weakly secant sequences, five-way TFAE ((i)–(v)), weak pro-regularity for Noetherian modules and rings |
| `Papers.arxiv_2406_18185.WeaklySecantCounterexample` | Section 2, (B) | Explicit counterexample of a weakly secant sequence that is not weakly pro-regular |
| `Papers.arxiv_2406_18185.NagataHull` | Section 4,  | Injective hull `E_R(K)` of the residue field of `R = K⟦X⟧` and its torsion structure |
| `Papers.arxiv_2406_18185.NagataExample` | Section 4,  | Nagata idealization `S = R ⋉ E`, self-injectivity `Hom_R(S, E) ≃ S`, non-injectivity of `Γ_J(S) = 0 ⋉ E`, `D_J(S) ≃ R ⊊ S_{(X,0)} ≃ R_X` |
| `Papers.arxiv_2406_18185.Homomorphisms` | Section 3, , , ,  | Maps `\rho_M`, `\theta_M`, `\sigma_M`, inverse system `{M_x}_{x ∈ J}`, injectivity of `\rho_M` and `\theta_M`, isomorphism `\sigma_M`, triangle `\rho_M = \sigma_M ∘ \theta_M` |
| `Papers.arxiv_2406_18185.MainTheorem` | Section 1 & 4, , , ,  | Four-term comparison diagram, short exact sequence `0 → D_J(M) → \check{D}^0_x(M) → \check{H}^1_x(D_J(M)) → 0`, Theorem (1)–(3), non-surjectivity of `\rho_S` and failure of weak secantness in  |
| `Papers.arxiv_2406_18185.AssociatedSheaf` | Section 5, ,  | Repaired basis sheaf axioms and `ℚ[X, Y]` counterexamples for , `\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)`, Deligne's formula `D_J(M) ≃ₗ[R] \tilde{M}(U)` |
| `Papers.arxiv_2406_18185` | All sections | Umbrella module re-exporting the full formalization |

## Source & Attribution

- **Title**: *A note on Deligne's formula*
- **Author(s)**: Peter Schenzel
- **Copyright**: Copyright © 2024 Peter Schenzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18185 (`arXiv:2406.18185v1`); DOI: https://doi.org/10.1016/j.jpaa.2024.107754; Journal of Pure and Applied Algebra (Rank #78)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Peter Schenzel, *A note on Deligne's formula*, `arXiv:2406.18185`
(`arx-del.tex`).

### 1. Section 5, Definition-Observation , Conditions `(1)` and `(2)` (`arx-del.tex`, lines 570–588)

### Issue

In the proof of the sheaf claim in Definition-Observation  (`arx-del.tex`,
lines 570–588), the author formulates the locality and gluing axioms for the basis presheaf
`D(x) ↦ M_x` (`x ∈ J`) on `U = Spec R \ V(J) = ⋃_{i=1}^k D(x_i)` as:

1. If `m / x^n ∈ M_x` (`x ∈ J`) maps to zero in `R_{x_i}` (intended: `M_{x_i}`) for all
   `i = 1, …, k`, then `m = 0`.
2. If `m_j / x_j^n ∈ M_{x_j}` (`j = 1, …, k`) satisfy `m_i / x_i^n = m_j / x_j^n` in
   `M_{x_i x_j}` for all `i, j`, then there exists `n / y ∈ M_y` (`y ∈ J`) that maps to
   `m_i / x_i^n` for all `i = 1, …, k`.

Both literal statements fail for non-principal open complements `U = Spec R \ V(J)`:

- **Condition `(1)`**: For an arbitrary `x ∈ J`, the basic open `D(x_i)` need not be contained in
  `D(x)`, so there is in general no restriction map `α_{x_i, x} : M_x → M_{x_i}`. Moreover,
  without passing from `M` to `M / Γ_J(M)`, a nonzero `J`-torsion element `m ∈ M` maps to `0` in
  every `M_{x_i}`.
- **Condition `(2)`**: Having a single `y ∈ J` with restriction maps `α_{x_i, y} : M_y → M_{x_i}`
  for all `i = 1, …, k` requires `D(x_i) ⊆ D(y)` (equivalently `x_i ∈ Rad(yR)`) for every `i`,
  which forces `U = D(y)` to be a principal open set. In the argument on lines 581–587, choosing
  `y = ∑_{i=1}^k r_i x_i^{c+n}` yields `m / y ∈ M_y` agreeing with `m_i / x_i^n` on the overlap
  `D(x_i y)` (for arbitrary `y ∈ J` via `y^d = ∑_i r_i x_i^{c+n}` as in Proposition ),
  constructing a compatible family in `\varprojlim_{y ∈ J} M_y = \tilde{M}(U)` rather than a
  single element of one localization `M_y` restricting to every `M_{x_i}`.

### Formalized Counterexamples

In `Papers/arxiv_2406_18185/AssociatedSheaf.lean`, over the polynomial ring
`R = MvPolynomial (Fin 2) ℚ` with generators `X, Y` and `J = (X, Y)R`:

- `Papers.arxiv_2406_18185.app1_literal_condition1_counterexample` proves that `X ∈ J` yet
  `¬ (PrimeSpectrum.basicOpen Y ≤ PrimeSpectrum.basicOpen X)`, and that `R ⧸ J` has a nonzero
  element mapping to `0` in both `(R ⧸ J)_X` and `(R ⧸ J)_Y`.
- `Papers.arxiv_2406_18185.app1_literal_condition2_counterexample` proves that there is no
  `y ∈ J` satisfying both `PrimeSpectrum.basicOpen X ≤ PrimeSpectrum.basicOpen y` and
  `PrimeSpectrum.basicOpen Y ≤ PrimeSpectrum.basicOpen y`.

### Repair

On the basis `{D(y) : y ∈ J}` of `U`, the sheaf locality and unique gluing axioms hold for every
basic open `D(y)` covered by basic opens `D(y_1), …, D(y_m) ⊆ D(y)` (i.e., `D(y) = ⋃_i D(y_i)`,
equivalently `y ∈ Rad(y_1, …, y_m)` and `y_i ∈ Rad(yR)` for all `i`). These repaired axioms are
proved in `Papers/arxiv_2406_18185/AssociatedSheaf.lean` as
`Papers.arxiv_2406_18185.app1_basis_locality` and `Papers.arxiv_2406_18185.app1_basis_gluing`.
Corollary  (`\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)`) and Deligne's formula hold
unconditionally and are proved directly on Mathlib's canonical associated sheaf
`AlgebraicGeometry.tilde` (`Papers.arxiv_2406_18185.globalCechZeroEquivTilde` and
`Papers.arxiv_2406_18185.deligneFormulaEquiv`).
