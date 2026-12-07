# Formalization of *Landscape of Modular Cosmology* (`arXiv:2411.07552v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Landscape of Modular Cosmology*
- **Author(s)**: Renata Kallosh, Andrei Linde
- **Copyright**: Copyright © 2024 Renata Kallosh, Andrei Linde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07552 (`arXiv:2411.07552v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical claims, constructions, and proofs of Renata Kallosh
and Andrei Linde, *Landscape of Modular Cosmology* (`arXiv:2411.07552v1`,
`MM01111.tex`), compiled under the **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations confined to
`namespace Papers.arxiv_2411_07552`.

The formalization covers Sections 1–8 and Appendix A of the compiled TeX source on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`UpperHalfPlane`, `SL(2, ℤ)`, `ModularGroup.fd`,
`TauCeti.ModularGroup.R`, `TauCeti.UpperHalfPlane.poincareRiemannianMetric`,
`TauCeti.ModularForm.j`, `ModularForm.eta`, `TauCeti.UpperHalfPlane.geodesicLine`, and
`GenContFract ℂ`). Three minor source discrepancies (most notably the matrix relation
`I = Ω · II` and Choice I/II constraints in Section 7.1, repaired sharply via conjugation
`conjOmega g = g * Ω * g⁻¹ ∈ SL(2, ℤ)`) are proved false as written and repaired in full; see
[Formalization Notes](#formalization-notes). Visual 3D surface and contour figures illustrating numerical evaluations of
the potential (`MM01111.tex` Figs. 3–19) are formalized through the underlying analytic, geometric,
level-curve, symmetry, saddle-point, and plateau-separation theorems; Figure 1 (`Tessellation.pdf`),
Figure 2 (`RankinFundDomain.pdf`), and Figure 20 (`Geodesics.pdf`) are additionally captured via
fundamental-domain tessellation, inverted boundary asymptotics, and geodesic geometry theorems.

## Module Inventory

- [`Papers/arxiv_2411_07552.lean`](Papers/arxiv_2411_07552/) — top-level export module importing
  all nine submodules.
- [`ModularWords.lean`](Papers/arxiv_2411_07552/ModularWords.lean) — **Section 2**: fundamental domain tessellation of `ℍ`,
  modular generators `U = T`, `V = S`, `P = V U = S T`, Rankin's unique normal form
  `T[r, p₀, ..., pₙ]`, and the non-unique generating words `T[q₀; q₁, ..., qₙ]`.
- [`HyperbolicCoordinates.lean`](Papers/arxiv_2411_07552/HyperbolicCoordinates.lean) — **Sections 3 & 4.3**:
  cosmological Kähler metric `(3α / 4) |dτ|² / (Im τ)²` (`R_K = -2/n`), `SL(2, ℝ)` and `J`
  Riemannian isometries, axion-inflaton `(θ, φ)` and Killing `(φ̃, ϑ)` diffeomorphisms, metric
  pullbacks, independent Killing reflections (`φ̃ ↦ -φ̃`, `ϑ ↦ -ϑ`), and level curves
  (`y = √3/2`, `y = 1`, `y = 2`).
- [`HyperbolicGeodesics.lean`](Papers/arxiv_2411_07552/HyperbolicGeodesics.lean) — **Section 1 & Appendix A**: geodesic
  completeness of `ℍ` vs. incompleteness of `ModularGroup.fd` (exit across the lower unit arc),
  vertical/semicircle geodesic classification, orthogonality to the real boundary, Möbius and
  inversion invariance, and intersection angle invariance.
- [`ModularPotentials.lean`](Papers/arxiv_2411_07552/ModularPotentials.lean) — **Sections 3.1, 4, & 5**: reflection
  symmetries of `j` and `η` under `τ ↦ -τ̄`, the Kallosh–Linde `j`-attractor potential `V`,
  bounds `0 ≤ V < V₀`, global minima at `T^n • ρ`, inflationary plateau limits (`φ̃ → ±∞`),
  strict saddle-point proof at `i` and all `γ • i` via `j''(i) < 0`, and iterated ridge-to-plateau
  isometric replication.
- [`ContinuedFractions.lean`](Papers/arxiv_2411_07552/ContinuedFractions.lean) — **Section 6**: generalized minus
  continued fractions (`minusContFract` and Mathlib `GenContFract ℂ`), general rational
  saddle-point formula `(bd + ac)/(c² + d²) + i/(c² + d²)`, and explicit singleton/pair/triple
  families.
- [`KillingFamilies.lean`](Papers/arxiv_2411_07552/KillingFamilies.lean) — **Section 7.1**: restricted `SL(2, ℝ)`
  transformations, coordinate charts `killingFamilyPos` (`τ⁺`) and `killingFamilyNeg` (`τ⁻`),
  disproof of `I = Ω · II` and Choice I/II constraints (`matrix_relation_I_eq_Omega_II_false`,
  `constraints_I_II_inconsistent`), and sharp `conjOmega g = g * Ω * g⁻¹` conjugation repair.
- [`KillingProperties.lean`](Papers/arxiv_2411_07552/KillingProperties.lean) — **Sections 2, 4.3, & 7.1**: inverted
  fundamental-domain boundary limits (`y → 0`), Killing boundary asymptotics, metric invariance of
  `τ⁺`/`τ⁻`, non-`SL(2, ℤ)`-equivalence and distinctness of potentials for `1 < c² + d²`
  (via `|j(x + i)| ≤ 1728 < |j(i m)|` for `m ≥ 2`), `Φ ↦ -Φ` potential invariance, plateau limits,
  and the half-integer criterion for separate reflections.
- [`KillingSaddle.lean`](Papers/arxiv_2411_07552/KillingSaddle.lean) — **Section 7.1 Summary Bullet 3**: centering at
  `g • i`, vanishing gradient at `(0, 0)`, orthonormal principal directions `saddleMinDir` and
  `saddleMaxDir`, and the strict non-degenerate saddle theorem
  `strictSaddle_alphaAttractorPotential_killingFamilyPos_origin`.
- [`KillingExamples.lean`](Papers/arxiv_2411_07552/KillingExamples.lean) — **Section 7.2**: separate reflection symmetry at
  `n = 1` vs. explicit counterexample at `n = 2`, explicit `n`-family (`n = 0..3`) and `k`-family
  (`k = 0..4`) formulas (including `T^{±1}` shift invariance at `k = 0`), and strict growth of
  plateau separation `2 κ(α)⁻¹ log (M (c² + d²))` with `c² + d²`.
- [Formalization Notes](#formalization-notes) — detailed statement discrepancies, Lean 4 disproofs, and sharp repairs.

## Formalization Notes

All entries below concern compiled claims in Renata Kallosh and Andrei Linde,
*Landscape of Modular Cosmology* (`arXiv:2411.07552v1`, `MM01111.tex`).
Each discrepancy is repairable while preserving all downstream results of the paper, and each is
explicitly formalized with both a disproof/witness and the repaired theorem in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Inversion Relation `I = Ω · II` and Choice I/II Constraints (Section 7.1, `MM01111.tex:844–873`)

### Statement in source text

In Section 7.1 (`MM01111.tex:815–873`; specifically `MM01111.tex:861–868`), the paper introduces two
upper-triangular matrices representing the first and second parameter choices:
```
I = [[α, β], [0, δ]],     II = [[-β, α], [0, γ]],
```
along with the combined scalar constraints:
- `α δ = 1`, `δ² = c² + d²`, `β δ = bd + ac` (`MM01111.tex:818`),
- `γ β = -1`, `γ² = c² + d²`, `α γ = bd + ac` (`MM01111.tex:852–854`),
- `γ = δ` and `I = Ω · II` with `Ω = [[0, 1], [-1, 0]]` (`MM01111.tex:862–864`), and
- `δ² = γ² = c² + d²`, `β δ = α γ = bd + ac` (`MM01111.tex:868`).

### Discrepancy

1. **Matrix relation `I = Ω · II`**: Multiplying out `Ω · II` gives `[[0, γ], [β, -α]]`, whose
   `(0, 0)` entry is `0`, whereas the `(0, 0)` entry of `I` is `α`, contradicting `α δ = 1`.
2. **Inconsistent scalar constraints**: No real tuple `(α, β, γ, δ)` satisfies `α δ = 1`,
   `γ β = -1`, and `β δ = α γ` (even without assuming `γ = δ`), because multiplying the first two
   equations gives `(α δ)(γ β) = -1`, whereas `(β δ)(α γ) = (α γ)² ≥ 0`.
3. **Choice II action**: For the matrix representation of the `δ = 0` branch (`MM01111.tex:845`),
   substituting `δ = 0, γ β = -1` into `(i α e^Φ + β) / (i γ e^Φ + δ)` corresponds to the
   lower-entry matrix `[[α, β], [γ, 0]]` (`restrictedLowerMatrix`), which satisfies
   `restrictedUpperMatrix g * Ω = !![-β, α; -δ, 0]` (`det = α δ = 1`), rather than an
   upper-triangular matrix `II` with `(1, 0)` entry `0`.

### Lean 4 disproofs and sharp repair

In `Papers/arxiv_2411_07552/KillingFamilies.lean`:
- `Papers.arxiv_2411_07552.matrix_relation_I_eq_Omega_II_false` proves that
  `!![α, β; 0, δ] ≠ (omegaMatrix : Matrix (Fin 2) (Fin 2) ℝ) * !![-β, α; 0, γ]` for all real
  `α, β, γ, δ` with `α * δ = 1`.
- `Papers.arxiv_2411_07552.constraints_I_II_inconsistent_strong` (without `γ = δ`) and
  `Papers.arxiv_2411_07552.constraints_I_II_inconsistent` (with `γ = δ`) prove that no real tuple
  satisfies the combined Choice I / Choice II equations.
- **Sharp repair**: When transforming from `τ⁺` to `τ⁻` (`Φ ↦ -Φ`), the `SL(2, ℤ)` transformation
  acting on the upper half-plane coordinate `τ⁺` is not `Ω` itself, but the conjugate
  `conjOmega g := g * omegaMatrix * g⁻¹ ∈ SL(2, ℤ)`:
  - `Papers.arxiv_2411_07552.restrictedUpperMatrix_conj_omega` proves
    `restrictedUpperMatrix g * Ω * (restrictedUpperMatrix g)⁻¹ = (conjOmega g : SL(2, ℝ))`.
  - `Papers.arxiv_2411_07552.killingFamilyPos_neg_eq_smul` proves
    `τ⁺(g, -Φ) = conjOmega g • τ⁺(g, Φ)`.
  - `Papers.arxiv_2411_07552.killingFamilyNeg_eq_smul` proves
    `τ⁻(g, Φ) = conjOmega g • τ⁺(g, Φ)`.
  Hence every `SL(2, ℤ)`-invariant potential retains exact `Φ ↦ -Φ` symmetry in every new
  Killing coordinate system (`potential_killingFamilyPos_neg`), and all downstream Section 7.1
  and Section 7.2 conclusions hold as stated.

### 2. Specialization of the `k`-Family Formula at `k = 0` (Section 7.2, `MM01111.tex:917–919`)

### Statement in source text

The `k`-family formula (`MM01111.tex:917`) defines
`τ^k = i e^Φ / (2k² + 2k + 1) ± (2k + 1) / (2k² + 2k + 1)`, and `MM01111.tex:919` states *"At `k = 0`,
it is the original one in [the original Killing chart (`MM01111.tex:786`)]"* (`τ = i e^Φ`).

### Discrepancy and repair

At `k = 0`, the `k`-family formula (`MM01111.tex:917`) evaluates to
`i e^Φ ± 1 = ModularGroup.T^{±1} • (i e^Φ)`, which is shifted by `±1` relative to `τ = i e^Φ`
rather than equal to `i e^Φ` as a coordinate chart.
Because every `SL(2, ℤ)`-invariant potential satisfies `V(T^{±1} • τ) = V(τ)`, the potential in
both `k = 0` charts coincides identically with the potential in the original Killing chart
(`Papers.arxiv_2411_07552.killingFamilyPos_triple_examples` in
`Papers/arxiv_2411_07552/KillingExamples.lean`).

### 3. Sign Pairing in `U^{q₀} V U^{q₁} V U^{q₂}` Examples (Section 6, `MM01111.tex:737–754`)

### Statement in source text

In Section 6 Example 2 (`MM01111.tex:737–741`) and Example 3 (`MM01111.tex:750–754`), the words
`U^0 V U^{±n}` and `U^0 V U^{±k} V U^{∓1}` are stated to produce saddle points with real-part signs
`±n / (n² + 1)` and `±(2k + 1) / (2k² + 2k + 1)`.

### Discrepancy and repair

Evaluating the matrix products directly yields the opposite real-part signs:
- `wordSL2Z [0, -n] • I = n / (n² + 1) + i / (n² + 1)` and
  `wordSL2Z [0, n] • I = -n / (n² + 1) + i / (n² + 1)`;
- `wordSL2Z [0, -k, 1] • I = (2k + 1) / (2k² + 2k + 1) + i / (2k² + 2k + 1)` and
  `wordSL2Z [0, k, -1] • I = -(2k + 1) / (2k² + 2k + 1) + i / (2k² + 2k + 1)`.

Both branches with their exact word exponents are formalized in
`Papers/arxiv_2411_07552/ContinuedFractions.lean` (`wordSL2Z_pair_zero_smul_I`,
`wordSL2Z_triple_neg_pos_smul_I`, `wordSL2Z_triple_pos_neg_smul_I`, and
`saddlePointWord_example_*_cases`) and carried consistently into Section 7.2
(`Papers/arxiv_2411_07552/KillingExamples.lean`).
