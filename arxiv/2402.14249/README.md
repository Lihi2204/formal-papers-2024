# Formalization of *On the Cohomology of Restricted Heisenberg Lie Algebras* (`arXiv:2402.14249`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Tyler J. Evans, Alice Fialowski,
and Yong Yang, *On the Cohomology of Restricted Heisenberg Lie Algebras* (`arXiv:2402.14249`,
Linear Algebra and its Applications, DOI `10.1016/j.laa.2024.06.027`), proved entirely under
standard Lean axioms.

## Mathematical Scope

Every compiled definition, lemma, theorem, remark, and explicit central-extension construction
in `main.tex` is formalized on canonical shared carriers
(`LieAlgebra.SymplecticHeisenbergLie`, `LieAlgebra.Restricted`, Chevalley--Eilenberg
cohomology, and restricted Lie algebra cohomology):

- **Section 1 & Section 3 (Restricted structures & classification)**:
  - Canonical Heisenberg basis, `p`-map formulas for `p > 2` and `p = 2`, and uniqueness of
    the defining linear form `λ` (`Papers/arxiv_2402_14249/Defs.lean`).
  - Lie algebra automorphism parameterization, isomorphism classifications for `p > 2`
    (Theorem `pgreater2`) and `p = 2` (Theorem `pis2`) — repaired with explicit `μ ≠ 0` at
    `m = 0` — and the 3-dimensional classifications over algebraically closed fields
    (`Papers/arxiv_2402_14249/Classification.lean`).
- **Section 2.3 (Restricted cohomology complex & swap lemma)**:
  - Evans--Fuchs restricted cochain complex, Hochschild six-term exact sequence, independence
    of `ind^2`, the swap lemma (Lemma `swap`), connecting-homomorphism formula `Δ = ind^2`,
    and the Frobenius dual basis `{ē^i}` (`Papers/arxiv_2402_14249/Swap.lean`, backed by
    `PaperLib.RepresentationTheory.Lie.{RestrictedCochain,RestrictedDifferential,RestrictedCohomology}`).
- **Section 4 (Cohomology `H^q_*(h_m^λ)` for `q = 1, 2`)**:
  - Santharoubane and Cairns--Jambor ordinary cohomology of Heisenberg Lie algebras (Lemma `H`
    for all `0 ≤ q ≤ m` and Betti-number formulas, proved directly via
    `PaperLib.LinearAlgebra.ExteriorAlgebra.SymplecticLefschetz` and
    `PaperLib.Algebra.Lie.SchurMultiplier.{HeisenbergCochain,HeisenbergCohomology}`;
    `Papers/arxiv_2402_14249/OrdinaryCohomology.lean`) and transport to `RestrictedHeisenberg`
    (`Papers/arxiv_2402_14249/Transport.lean`).
  - Derived subalgebra and `[p]`-span inclusion, `H^1_*(h_m^λ) ≃ H^1(h_m^λ)`, decoupled exact
    sequence, explicit odd-characteristic and characteristic-`2` formulas for `Δ`, vanishing
    of `Δ` and short exact sequence `(ses)` for `m ≥ 2`, and the repaired Main Theorem
    (`dim H^2_*(h_m^λ) = 2m^2 + m` and explicit basis for `m ≥ 2`)
    (`Papers/arxiv_2402_14249/Cohomology.lean`).
- **Section 5 (Restricted one-dimensional central extensions of `h_m^λ`)**:
  - Hochschild's Theorem 3.3 classification and realization of restricted one-dimensional
    central extensions (`PaperLib.RepresentationTheory.Lie.RestrictedCentralExt`),
    explicit bracket and `[p]`-operator formulas for the `(2m + 1)` ordinary-split basis
    extensions `H_i` and the `(2m^2 - m - 1)` non-split basis extensions `H_{s,t}` in both
    characteristics `p > 2` and `p = 2`, and the direct-sum decomposition of `H^2_*(h_m^λ)`
    for `m ≥ 2` (`Papers/arxiv_2402_14249/CentralExtensions.lean`).
- **Compiled-source discrepancies and formal counterexamples**:
  - Five minor compiled-source omissions/discrepancies (existence of `φ̃` for non-cocycles,
    truncated `ζ`-compatibility at `p ≥ 3`, `μ ≠ 0` at `m = 0`, algebraic closure in the
    3-dimensional remarks, and `m ≥ 2` in Section 4/5) are formally refuted by concrete
    counterexamples and amended; see `## Formalization Notes` and
    `Papers/arxiv_2402_14249/ErrataCounterexamples.lean`.

## Module Map

- `Papers/arxiv_2402_14249.lean` — root export module.
- `Papers/arxiv_2402_14249/Defs.lean` — Heisenberg basis, `RestrictedHeisenberg`, `p`-map
  formulas, symplectic matrix identities, and `RestrictedIso`.
- `Papers/arxiv_2402_14249/Classification.lean` — automorphisms and isomorphism classification
  theorems for `p > 2` and `p = 2`, plus 3-dimensional classifications.
- `Papers/arxiv_2402_14249/Swap.lean` — Lemma `swap`, Hochschild six-term exact sequence,
  `Δ = ind^2`, and Frobenius dual basis.
- `Papers/arxiv_2402_14249/OrdinaryCohomology.lean` — Lemma `H` (`0 ≤ q ≤ m` isomorphisms and
  Betti-number formulas, including Cairns--Jambor's formula in prime characteristic).
- `Papers/arxiv_2402_14249/Transport.lean` — transport of ordinary first and second scalar
  cohomology to `RestrictedHeisenberg` and low-degree dimensions.
- `Papers/arxiv_2402_14249/Cohomology.lean` — `H^1_* = H^1`, `Δ` formulas,
  vanishing of `Δ` for `m ≥ 2`, `maintheorem_basis`, `maintheorem_finrank`, and `m = 1`
  dimension counterexample.
- `Papers/arxiv_2402_14249/CentralExtensions.lean` — Section 5 restricted one-dimensional
  central extensions `H_i` and `H_{s,t}` and Hochschild Theorem 3.3 specialization.
- `Papers/arxiv_2402_14249/ErrataCounterexamples.lean` — concrete standard-Lean-axioms
  counterexamples for Formalization notes 1–5.
- `## Formalization Notes` — detailed record of compiled-source discrepancies and
  adjusted formulations.

## Formalization Notes

This section records compiled-source mathematical discrepancies found in Tyler J. Evans,
Alice Fialowski, and Yong Yang, *On the Cohomology of Restricted Heisenberg Lie Algebras*
(`main.tex`, `arXiv:2402.14249`, DOI
`10.1016/j.laa.2024.06.027`), together with formal counterexamples and adjusted formulations proved
under standard Lean axioms.

### 1. Existence of `φ`-compatible maps and dimension of `C^2_*(g)` for non-cocycles

- **Source location**: `main.tex:268-283, 308-315` (`arXiv:2402.14249`).
- **Note**: Section 2.3 states that for an arbitrary ordinary `2`-cochain `φ ∈ C^2(g)`
  there exists a `φ`-compatible map `φ̃ : g → F` vanishing on a basis, and deduces that
  `dim C^2_*(g) = binom(n + 1, 2)` when `dim g = n`. However, for `p ≥ 3`, the additivity
  defect `φ*(g, h)` in the `φ`-compatibility condition need not be symmetric in `(g, h)` or
  satisfy the associativity cocycle identity when `d^2(φ) ≠ 0`, so a `φ`-compatible map need
  not exist unless `φ ∈ Z^2(g)` is a `2`-cocycle.
- **Formal counterexample**: Over `ZMod 3`, on the `5`-dimensional restricted Heisenberg Lie
  algebra `h_2^0(3)`, the basis `2`-cochain `e^{2,5}` (`0`-indexed `e^{1,4}`) is not a
  `2`-cocycle (`Papers.arxiv_2402_14249.erratum1_not_cocycle`), admits no `φ`-compatible map
  (`Papers.arxiv_2402_14249.erratum1_no_phiCompatible`), and satisfies
  `dim C^2_*(h_2^0(3)) < dim C^2(h_2^0(3)) + dim Hom_Fr(h_2^0(3), ZMod 3)`
  (`Papers.arxiv_2402_14249.erratum1_finrank_twoCochain_lt`).
- **Formalization**: Restrict the existence and uniqueness of `φ̃` (and the splitting of the
  restricted cochain space) to `2`-cocycles `φ ∈ Z^2(g)` (implemented via
  `LieAlgebra.RestrictedCohomology.tildeMap` and `tildeMap_unique` in
  `PaperLib.RepresentationTheory.Lie.RestrictedCochain`). This suffices for every
  cohomological argument in the paper, including Hochschild's six-term exact sequence and the
  calculation of `H^2_*(h_m^λ)`.

### 2. Truncated `ζ`-compatibility formula for `3`-cochains in odd characteristic

- **Source location**: `main.tex:286-296, 328` (`arXiv:2402.14249`).
- **Note**: The displayed definition of `ζ`-compatibility for a map
  `η : g × g → F` with `ζ ∈ C^3(g)` sums only the `m = 0` term (`g_1 = g`,
  `g_2 = ... = g_p ∈ {h_1, h_2}`), omitting the intermediate telescoping terms
  `1 ≤ m ≤ p - 2` coming from the Jacobson polynomial identity. For `p ≥ 3`, the induced map
  `ind^2(φ, ω)` need not satisfy this truncated `d^2(φ)`-compatibility condition when
  `d^2(φ) ≠ 0`.
- **Formal counterexample**: On `Matrix (Fin 3) (Fin 3) (ZMod 3)` (containing
  `aff_1(ZMod 3) ⊕ ZMod 3`) with `φ = E_{0,1}^* ∧ E_{2,2}^*`, the induced map `ind^2(φ)` fails
  the paper's truncated `d^2(φ)`-compatibility relation
  (`Papers.arxiv_2402_14249.erratum2_not_isPaperZetaCompatible_ind₂`), whereas it satisfies
  the full telescoping `ζ`-compatibility identity
  (`Papers.arxiv_2402_14249.erratum2_isZetaCompatible_ind₂`).
- **Formalization**: Include the full sum over `0 ≤ m ≤ p - 2` in `ζ`-compatibility
  (`LieAlgebra.RestrictedCohomology.IsZetaCompatible` in
  `PaperLib.RepresentationTheory.Lie.RestrictedDifferential`). The amended formula agrees
  with the paper's formula whenever `p = 2`, whenever `ζ = 0` (in particular for all
  `2`-cocycles), and whenever `ζ = d^2(φ)` on `h_m` (since `dim [h_m, h_m] ≤ 1`; at
  `p ≥ 3`, they can still disagree on `h_m` for general `3`-cochains `ζ`, or for
  `ζ = d^2(φ)` on `2`-step nilpotent Lie algebras with `dim [g, g] ≥ 2`).

### 3. Missing `μ ≠ 0` hypothesis in the isomorphism classification at `m = 0`

- **Source location**: `main.tex:419-463, 623, 659-683, 733`
  (`arXiv:2402.14249`).
- **Note**: Theorems `pgreater2` (for `p > 2`) and `pis2` (for `p = 2`) assert that
  `h_m^λ(p) ≅ h_m^{λ'}(p)` iff there exist an invertible `2m × 2m` matrix `A`, a vector `k`,
  and a scalar `μ ∈ F` satisfying `(det A)^2 = μ^{2m}` and the compatibility equations, without
  explicitly requiring `μ ≠ 0`. While `(det A)^2 = μ^{2m}` forces `μ ≠ 0` whenever `m ≥ 1`,
  for `m = 0` (which Definition 1 explicitly permits, "For a non-negative integer `m`",
  `main.tex:100`) the equation reduces to `1 = μ^0 = 1`, allowing `μ = 0`.
- **Formal counterexample**: At `m = 0`, over any field `F` of prime characteristic `p`,
  `h_0^0(p)` and `h_0^{e_1^*}(p)` are not isomorphic as restricted Lie algebras
  (`Papers.arxiv_2402_14249.erratum3_not_restrictedIso_zero_eDual_zero`), yet
  `(A, k, μ) = (1, 0, 0)` satisfies every stated matrix and scalar condition of Theorem
  `pgreater2` (`Papers.arxiv_2402_14249.erratum3_counterexample_pgreater2`) and Theorem
  `pis2` (`Papers.arxiv_2402_14249.erratum3_counterexample_pis2`).
- **Formalization**: Explicitly require `μ ≠ 0` (`Papers.arxiv_2402_14249.restrictedIso_iff_of_two_lt`
  and `Papers.arxiv_2402_14249.restrictedIso_iff_char_two`, valid for all `m ≥ 0`), or
  equivalently state the original condition without explicit `μ ≠ 0` for `m ≥ 1`
  (`Papers.arxiv_2402_14249.restrictedIso_iff_of_two_lt_pos` and
  `Papers.arxiv_2402_14249.restrictedIso_iff_char_two_pos`).

### 4. Algebraic closure hypothesis in the 3-dimensional classification remarks

- **Source location**: `main.tex:628-632, 738-742`
  (`arXiv:2402.14249`).
- **Note**: The remarks following Theorems `pgreater2` and `pis2` state without a field
  assumption (the paper assumes only that `F` is a field of characteristic `p > 0`,
  `main.tex:97`) that there are exactly `3` isomorphism classes of 3-dimensional restricted
  Heisenberg Lie algebras for `p > 2` (`λ ∈ {0, e_1^*, e_3^*}`) and exactly `2` classes for
  `p = 2` (`λ ∈ {0, e_3^*}`). Both counts fail over non-algebraically-closed fields.
- **Formal counterexample**: Over `ZMod 3`, `h_1^{2 e_3^*}(3)` is not isomorphic to any of
  `h_1^0(3), h_1^{e_1^*}(3), h_1^{e_3^*}(3)`, yielding at least `4` distinct isomorphism
  classes (`Papers.arxiv_2402_14249.erratum4_zmod3_four_classes`). Over `ZMod 2`,
  `h_1^{e_1^* + e_2^*}(2)` (corresponding to an anisotropic quadratic form) is not isomorphic
  to `h_1^0(2)` or `h_1^{e_3^*}(2)`, yielding at least `3` distinct isomorphism classes
  (`Papers.arxiv_2402_14249.erratum4_zmod2_three_classes`).
- **Formalization**: Add `[IsAlgClosed F]`, under which the exact 3-class classification for
  `p > 2` (`Papers.arxiv_2402_14249.classification_dim3_of_two_lt` and
  `pairwise_not_restrictedIso_dim3_of_two_lt`) and exact 2-class classification for `p = 2`
  (`Papers.arxiv_2402_14249.classification_dim3_char_two` and
  `not_restrictedIso_zero_eDual_two_char_two`) hold.

### 5. Missing `m ≥ 2` hypothesis in the vanishing of `Δ`, short exact sequence, `H^2_*(h_m^λ)` dimension/basis, and Section 5 basis

- **Source location**: `main.tex:774-777, 826-845, 894-955`
  (`arXiv:2402.14249`).
- **Note**: Section 4 applies Lemma `H` (which requires `q ≤ m`) at `q = 2` without
  restricting to `m ≥ 2`, and states Theorem `maintheorem` for all `m ≥ 1`:
  `dim H^2_*(h_m^λ) = 2m^2 + m` with a basis of `2m^2 - m - 1` classes `(e^{s,t}, \widetilde{e^{s,t}})`
  and `2m + 1` classes `(0, ē^i)`, deriving the short exact sequence `(ses)` from the claim
  that every `2`-cocycle `φ` satisfies `σ_{i, 2m+1} = 0` so `Δ = 0`. At `m = 1` (the
  3-dimensional Heisenberg algebra `h_1`), `e^{1,3}` and `e^{2,3}` are `2`-cocycles
  (`dim H^2(h_1) = 2 ≠ 0`), so `σ_{i,3}` need not vanish, `Δ` can be nonzero, the short
  exact sequence `(ses)` fails, and the dimension formula `2m^2 + m = 3` fails even when
  `Δ = 0`.
- **Formal counterexamples**:
  - `e^{1,3}` is a scalar `2`-cocycle on `h_1^λ(p)`
    (`Papers.arxiv_2402_14249.heisenberg_dim3_e02_mem_twoCocycle`).
  - `Δ ≠ 0` on `h_1^{e_1^*}(3)` over `ZMod 3`
    (`Papers.arxiv_2402_14249.erratum5_connectingDelta_ne_zero_zmod3`, and generally for any
    prime `p > 2` in `erratum5_connectingDelta_ne_zero_of_eDual_zero`) and on `h_1^λ(2)` for
    every `λ` over any field of characteristic `2`, in particular `h_1^0(2)` over `ZMod 2`
    (`Papers.arxiv_2402_14249.erratum5_connectingDelta_ne_zero_char_two_all` and
    `erratum5_connectingDelta_ne_zero_zmod2`).
  - Over `ZMod 3` with `λ = 0`, `Δ = 0`
    (`Papers.arxiv_2402_14249.erratum5_connectingDelta_eq_zero_h1_zero_zmod3`), yet
    `dim H^2_*(h_1^0(3)) = 5 ≠ 2 * 1^2 + 1`
    (`Papers.arxiv_2402_14249.erratum5_finrank_h1_zero_zmod3`,
    `Papers.arxiv_2402_14249.erratum5_finrank_h1_zero_zmod3_ne`), because
    `dim H^2(h_1) = 2` (`Papers.arxiv_2402_14249.finrank_scalarSecondCohomology_heisenberg_one`).
- **Formalization**: Require `m ≥ 2` in `twoCocycle_apply_eCenter_eq_zero`,
  `connectingDelta_eq_zero_heisenberg`, `short_exact_heisenberg`, `maintheorem_basis`,
  `maintheorem_finrank`, and the Section 5 non-split central-extension basis
  (`rangeHeisenbergH2SectionBasis`, `finrank_range_heisenbergH2Section`,
  `nonSplitHeisenbergExt_not_exists_lieSection`). Under `m ≥ 2`, every claim of Sections 4
  and 5 holds with full generality.

## Source & Attribution

- **Title**: *On the cohomology of restricted Heisenberg Lie algebras*
- **Author(s)**: Tyler J. Evans, Alice Fialowski, Yong Yang
- **Copyright**: Copyright © 2024 Tyler J. Evans, Alice Fialowski, Yong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14249 (`arXiv:2402.14249v2`); DOI: https://doi.org/10.1016/j.laa.2024.06.027; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
