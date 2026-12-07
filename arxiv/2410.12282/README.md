# A Frobenius-Type Formula for Compact Lie Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shripad M. Garge and Uday Bhaskar Sharma, *A Frobenius-type formula for
compact Lie groups* (`arXiv:2410.12282v1`, `main.tex`).

## Formalization Notes

Factual notes on statement discrepancies and convention clarifications observed between `main.tex`
(`arXiv:2410.12282v1`) and the verified formalization, each paired with a compiling witness or
counterexample on canonical carriers under all standing paper assumptions.

1. **Section 5, Lemma 5.1 (`main.tex`, lines 484–500) — omitted nonemptiness
   hypothesis on the commutator slice `Z_G^g(x)`**:
   - **Compiled claim**: For a compact Lie group `G` with open FC-centre `F`, `g ∈ F`, and
     `x ∈ G`, Lemma 5.1 states `μ(Z_G^g(x)) = μ(Z_G(x))`. Line 488 also writes `xh_0x^{-1}h_0 = g`
     (missing the inverse on the trailing `h_0` in `[x, h_0] = g`).
   - **Note**: When `Z_G^g(x) = {y ∈ G | [x, y] = g}` is empty (for instance when `x = 1` and
     `g ∈ F ∩ G' \ {1}`), `μ(Z_G^g(1)) = 0` whereas `Z_G(1) = G` has `μ(Z_G(1)) = 1`.
   - **Compiling counterexamples and adjusted formulation** (`Papers/arxiv_2410_12282/OpenFCCentreAndProb.lean`):
     - `Papers.arxiv_2410_12282.exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_perm_three`
       on `Equiv.Perm (Fin 3)` with `g = ⁅Equiv.swap 0 1, Equiv.swap 1 2⁆ ∈ fcCenter G` and `x = 1`.
     - `Papers.arxiv_2410_12282.exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_circle_prod_perm_three`
       on the positive-dimensional compact Lie group `Circle × Equiv.Perm (Fin 3)`.
     - Adjusted formulation: `Papers.arxiv_2410_12282.commutatorSlice_eq_smul_centralizer` and
       `Papers.arxiv_2410_12282.haarProb_commutatorSlice_eq_of_nonempty` under the explicit
       hypothesis `(commutatorSlice G g x).Nonempty`, together with the unconditional inequality
       `Papers.arxiv_2410_12282.haarProb_commutatorSlice_le`, which suffices unconditionally for
       Theorem 5.2 (`Papers.arxiv_2410_12282.commutatorProb_eq_inter_fcCenter`).

2. **Section 3, Proposition 3.4 (`main.tex`, lines 234–253) — implicit `2 ≤ n` boundary on
   `SU(n)` and proof arguments for both `ζ = 1` and `ζ ≠ 1`**:
   - **Compiled claim**: States `μ(α⁻¹(g)) = 0` for any central element `g ∈ SU(n)` without an
     explicit lower bound on `n` (compare line 371, which states `n > 1` explicitly). In the
     proof (`lines 246–252`), lines 247–250 claim that if `g = ζI` with `ζ ≠ 1` and `[a, b] = g`
     with `a` diagonal, then after permuting `{1, ..., n}` one has `a_{i+1} = ζ a_i`, forcing
     finitely many choices for the eigenvalues of `a`; and line 252 claims that if `ζ = 1` then
     `a` is a scalar matrix whose eigenvalues are `n`-th roots of unity.
   - **Note**:
     1. For `n = 1`, `SU(1)` is a trivial compact connected Lie group, so `1 ∈ SU(1)` is central
        and `μ(α⁻¹(1)) = 1 ≠ 0`. In addition, for `2 ≤ n` (as well as in Proposition 3.5), the
        vanishing `μ(α⁻¹(g)) = 0` holds for every `g ∈ SU(n)` rather than only central elements.
     2. For `ζ ≠ 1` (`lines 247–250`), `b_{ij} ≠ 0 ⇒ a_i = ζ a_j` only decomposes the support
        of `b` into cycles whose lengths are multiples of the order of `ζ`, not a single cycle of
        length `n`. When `n = 4` and `g = -I ∈ Z(SU(4))` (`ζ = -1`), two independent `2`-cycles
        yield `a(θ) = diag(e^{iθ}, -e^{iθ}, e^{-iθ}, -e^{-iθ}) ∈ SU(4)` and a block `b ∈ SU(4)`
        with `[a(θ), b] = -I` for all `θ ∈ ℝ`, whose squared traces `tr(a(θ)²) = 4 cos(2θ)` are
        injective on `(0, π/2)`, giving infinitely many distinct eigenvalue multisets.
     3. For `ζ = 1` (`line 252`), `[a, b] = 1` merely means `a` and `b` commute; for every
        `2 ≤ n`, `a = b = diag(i, -i, 1, ..., 1) ∈ SU(n)` satisfies `[a, b] = 1` while `a` is not
        a scalar matrix.
   - **Compiling boundary witnesses, counterexamples, and repair**
     (`Papers/arxiv_2410_12282/CompactVanishing.lean`):
     - `Papers.arxiv_2410_12282.commutatorProb_specialUnitaryGroup_one` proves
       `commutatorProb (Matrix.specialUnitaryGroup (Fin 1) ℂ) 1 = 1`.
     - `Papers.arxiv_2410_12282.exists_infinite_spectrum_commutator_eq_neg_one_su4` exhibits
       `g = -1 ∈ Subgroup.center (Matrix.specialUnitaryGroup (Fin 4) ℂ)` (`g ≠ 1`), `b`, and
       `a : ℝ → Matrix.specialUnitaryGroup (Fin 4) ℂ` with `⁅a θ, b⁆ = g` and
       `Set.InjOn (fun θ ↦ Matrix.trace ((a θ : Matrix (Fin 4) (Fin 4) ℂ) ^ 2)) (Set.Ioo 0 (Real.pi / 2))`.
     - `Papers.arxiv_2410_12282.exists_commutator_eq_one_not_scalar_specialUnitaryGroup` exhibits
       `a, b : Matrix.specialUnitaryGroup (Fin n) ℂ` for every `2 ≤ n` with `⁅a, b⁆ = 1` and
       `a` non-scalar.
     - `Papers.arxiv_2410_12282.commutatorProb_specialUnitaryGroup_eq_zero` proves vanishing for all
       `2 ≤ n` and every `g : Matrix.specialUnitaryGroup (Fin n) ℂ` directly via Tonelli's theorem
       (`Papers.arxiv_2410_12282.commutatorProb_eq_zero_of_connected_nonabelian`).

3. **Section 4, proof of Theorem 1.2 (`main.tex`, lines 439, 460, 463–464) — non-split central
   extension character count**:
   - **Compiled proof step**: Writing `H = G⁰ × Δ` with `G ≅ H / N`, lines 463–464 state that every
     irreducible character of `H` has the form `χ₀ × η` (`χ₀ ∈ Irr(G)`, `η ∈ N̂`), concluding
     `Irr(H)_t = Irr(G)_t × N̂` and `|Irr(H)_t| = |N||Irr(G)_t|` (additionally, line 439 restricts
     to `g₀ ∈ G'`, whereas Theorem 1.2 holds for all `g₀ : G`, and line 460 writes upper index
     `k_χ` in the root-of-unity sum instead of `k_χ - 1`).
   - **Note**: On a non-split central extension `H → G` with `N ≠ 1`, irreducible
     representations of `H` transforming by nontrivial characters of `N` correspond to projective
     representations of `G` rather than ordinary characters in `Irr(G)`, so `|Irr(H)_t|` need not
     equal `|N||Irr(G)_t|` (nor even be divisible by `|N|`).
   - **Compiling counterexample and direct proof** (`Papers/arxiv_2410_12282/OpenFCCentreAndProb.lean`,
     `Papers/arxiv_2410_12282/FCCompactGroups.lean`):
     - `Papers.arxiv_2410_12282.exists_fc_structure_irrepBall_card_ne_mul` exhibits the compact
       finite-dimensional smooth real Lie FC group
       `G = (CompactTorus 1 × QuaternionGroup 2) ⧸ {1, (t₀, a 2)}`, verifying `Nat.card N = 2`,
       `(connectedTorusProdIrrepBall eT 0).card = 5`, and
       `(connectedTorusProdIrrepBall eT 0).card ≠ Nat.card N * (fcQuotientIrrepBall e eT 0).card`.
     - `Papers.arxiv_2410_12282.frobenius_formula_fc_quotient` proves Theorem 1.2 for every
       `g₀ : G` directly from the descending locus `{ψ ∈ Irr(H)_t | N ≤ ker ψ} ≃ Irr(G)_t`
       (`main.tex`, line 462) without using lines 463–464.

4. **Section 4 (`main.tex`, line 371) — normalizer of a maximal torus in `SU(n)` for `n > 1`
   is not an FC group**:
   - **Compiled claim**: Line 371 states that the normalizer `N_{SU(n)}(T)` of a maximal torus
     `T` in `SU(n)` for `n > 1` is an example of a non-abelian FC group.
   - **Note**: For every `2 ≤ n`, taking `T = Matrix.specialUnitaryMaximalTorus n` (to
     which every maximal torus of `SU(n)` is conjugate), the Weyl swap element `w₀ ∈ N_{SU(n)}(T)`
     exchanging coordinates `0` and `1` (with a sign to lie in `SU(n)`) has conjugates
     `t(θ) * w₀ * t(θ)⁻¹` by `t(θ) = diag(e^{iθ}, e^{-iθ}, 1, ..., 1) ∈ T` whose `(0, 1)`-entry
     is `-e^{2iθ}`, producing infinitely many conjugates of `w₀` in `N_{SU(n)}(T)` for
     `θ ∈ (0, π/2)`. Thus `N_{SU(n)}(T)` is not an FC group (and for `n = 2`, `N_{SU(2)}(T₂)` is a
     compact Hausdorff finite-dimensional smooth real Lie group containing `T₂ ≃ₜ* Circle` as an
     open finite-index commutative subgroup).
   - **Compiling counterexamples** (`Papers/arxiv_2410_12282/FCGroupStructure.lean`):
     - `Papers.arxiv_2410_12282.not_isFCGroup_normalizer_specialUnitaryMaximalTorus` proves
       `¬ Group.IsFCGroup (Subgroup.normalizer (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)))`
       for all `2 ≤ n`.
     - `Papers.arxiv_2410_12282.isClosed_normalizer_specialUnitaryMaximalTorus` and
       `Papers.arxiv_2410_12282.isFiniteDimRealLieGroup_normalizer_specialUnitaryMaximalTorus_two`
       verify that `N_{SU(n)}(T)` is closed and that for `n = 2` it is a compact Hausdorff
       finite-dimensional smooth real Lie group with open finite-index commutative subgroup `T₂`.

5. **Sections 1, 3, and 6 (`main.tex`, Sections 1, 3, and 6) — maximal-torus weight-sum (`ℓ¹`)
   vs. box (`ℓ^∞`) conventions for `Irr(G)_n` and `Irr(T)_n`**:
   - **Prose vs. computation in `main.tex`**: The prose statements of Theorem 1.1, Theorem 3.6,
     Proposition 3.7, and Theorem 6.1 in `main.tex` describe `Irr(G)_n` and `Irr(T)_n` using a
     weight-sum bound (`≤ n`), whereas the proofs of Proposition 3.7 (`lines 319–320`) and
     Lemma 4.1 (`lines 393–394`) explicitly compute with the `ℓ^∞` torus-weight box `|m_j| ≤ n`
     (`|(2n + 1)^k|`). On any positive-dimensional torus `CompactTorus k` (`0 < k`), whose
     characters are indexed by `m ∈ ℤ^k`, the literal signed sum `∑ j, m_j ≤ n` is infinite
     (`Papers.arxiv_2410_12282.infinite_setOf_sum_le_compactTorus`).
   - **Conventions in the formalization**: Both finite maximal-torus weight filtrations are
     formalized and proved across Theorems 1.1, 3.6, 6.1, and Proposition 3.7:
     1. the `ℓ^∞` maximal-torus weight box `|m_j| ≤ n` (`irrepTorusBall`, `torusIrrepBall`,
        `torusIrrepBallOn`, `fcQuotientIrrepBall`), matching the explicit computations of
        Proposition 3.7 and Lemma 4.1 (`irrepTorusBall_eq_torusIrrepBallOn_of_top`); and
     2. the `ℓ¹` maximal-torus weight-sum ball `∑ j, |m_j| ≤ n` (`irrepTorusL1Ball`,
        `torusIrrepL1Ball`, `torusIrrepL1BallOn`), matching the weight-sum description in
        Theorems 1.1 (`frobenius_formula_connected_compact_lie_l1`,
        `exists_frobenius_formula_connected_compact_lie_l1`), 3.6
        (`tendsto_frobeniusCharSum_connected_nonabelian_lie_l1`), Proposition 3.7
        (`prop37_connected_compact_abelian_lie_l1`), and 6.1
        (`commutatorProb_connected_compact_lie_eq_l1`, `commutingProb_connected_compact_lie_eq_l1`),
        together with the general exhaustion Theorem 3.6
        (`tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card`) and the `{0, ..., n}`
        highest-weight filtration `su2IrrepBall` on `SU(2)` (`frobenius_formula_su2`).

## Source & Attribution

- **Title**: *A Frobenius-Type Formula for Compact Lie Groups*
- **Author(s)**: Shripad M. Garge, Uday Bhaskar Sharma
- **Copyright**: Copyright © 2024 Shripad M. Garge, Uday Bhaskar Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12282 (`arXiv:2410.12282v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, and main theorems of `arXiv:2410.12282v1` (Sections 1–6)
are formalized inside `namespace Papers.arxiv_2410_12282` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Notes on exact formal statements:
- **Section 3, Proposition 3.4**: the formalization makes explicit the standing condition `2 ≤ n`
  for vanishing on `SU(n)` (`commutatorProb_specialUnitaryGroup_eq_zero`), proves sharpness at
  `n = 1` (`commutatorProb_specialUnitaryGroup_one`), and constructs compiling counterexamples
  refuting both branches of the original proof (`exists_commutator_eq_one_not_scalar_specialUnitaryGroup`
  and `exists_infinite_spectrum_commutator_eq_neg_one_su4`, see `## Formalization Notes`).
- **Section 4, normalizer of a maximal torus in `SU(n)`**: refutes the claim (`main.tex`,
  line 371) that `N_{SU(n)}(T)` is an FC group for all `2 ≤ n`
  (`not_isFCGroup_normalizer_specialUnitaryMaximalTorus`), while verifying for `n = 2` that it is
  a compact Lie group with an open finite-index commutative subgroup
  (`isFiniteDimRealLieGroup_normalizer_specialUnitaryMaximalTorus_two`, see `## Formalization Notes`).
- **Section 4, Theorem 1.2**: proved for all `g₀ : G` (not only `g₀ ∈ G'`) and without assuming a
  global character factorization `Irr(H) = Irr(G) × N̂` on non-split central extensions.
- **Section 5, Lemma 5.1**: formalized with the required nonemptiness hypothesis
  `(commutatorSlice G g x).Nonempty` (`haarProb_commutatorSlice_eq_of_nonempty`), together with
  unconditional upper bound `haarProb_commutatorSlice_le` and explicit FC-centre counterexamples
  when the slice is empty (`## Formalization Notes`).
- **Sections 1, 3, and 6, `Irr(G)_n` and `Irr(T)_n`**: formalized under both the `ℓ^∞` torus-weight
  box `|m_j| ≤ n` (`irrepTorusBall` and `torusIrrepBall`, matching Proposition 3.7 and Lemma 4.1)
  and the `ℓ¹` torus-weight sum `∑ j, |m_j| ≤ n` (`irrepTorusL1Ball` and `torusIrrepL1Ball`,
  matching the prose weight-sum convention of Theorems 1.1, 3.6, and 6.1), together with
  `su2IrrepBall` on `SU(2)` (`## Formalization Notes`).
- **Section 5, Hofmann–Russo criterion**: both directions `0 < commutingProb G ↔ IsOpen (fcCenter G)`
  are proved directly under standard Lean axioms (`pos_commutingProb_iff_isOpen_fcCenter`).

## Module Map

- `Papers/arxiv_2410_12282/Defs.lean` — commutator map/fibers/slices, finite commutator counts,
  compact `commutatorProb` and `commutingProb` via `TauCeti.haarProb`, `frobeniusCharSum`,
  compact torus Fourier characters, canonical `torusIrrepBall` (`ℓ^∞`), `torusIrrepL1Ball` (`ℓ¹`),
  and `su2IrrepBall`.
- `Papers/arxiv_2410_12282/FiniteGroups.lean` — Section 2 Lemma 2.1, class-function invariance of
  `commutatorCount`, Frobenius's Theorem 2.2, and Section 6 finite character formula.
- `Papers/arxiv_2410_12282/CompactVanishing.lean` — Section 3 Lemma 3.1, Proposition 3.2 (without
  second-countability), Remark 3.3 counterexample `Circle × Equiv.Perm (Fin 3)`,
  path-connectedness of `SU(n)`, Proposition 3.4 (`2 ≤ n`, `n = 1`, and both proof
  counterexamples), and Proposition 3.5.
- `Papers/arxiv_2410_12282/TorusCharacters.lean` — `(Fin k → Circle) ≃ₜ* CompactTorus k`, Pontryagin
  bijection `(Fin k → ℤ) ≃ IrrepClass ℂ (CompactTorus k)`, infinite dual of infinite compact groups,
  Proposition 3.7 (`ℓ^∞` and `ℓ¹`), rank gap `2 ≤ d - r`, and box `L²` lower bound for
  trigonometric polynomials.
- `Papers/arxiv_2410_12282/FCGroupStructure.lean` — Section 4 Theorem 4.2 structure theorem
  `((G⁰ × Δ) ⧸ N) ≃ₜ* G` proved via central 2-cocycle averaging and torus divisibility, plus
  disproof that `N_{SU(n)}(T)` (`2 ≤ n`) is FC and compact Lie verification at `n = 2`.
- `Papers/arxiv_2410_12282/FCCompactGroups.lean` — Section 4 Lemma 4.1 (`A × T`), quotient
  pullback on `IrrepClass`, Haar fiber decomposition, central-character orthogonality, and Theorem
  1.2 for compact Lie FC groups (`Circle × Equiv.Perm (Fin 3)` witness).
- `Papers/arxiv_2410_12282/TorusWeights.lean` — maximal-torus weight multiplicities, finite weight
  sets, `hasBoundedTorusWeights` (`ℓ^∞`) and `hasBoundedTorusWeightSum` (`ℓ¹`), coordinate
  transport across `T ≃ₜ* CompactTorus r`, and rank invariance.
- `Papers/arxiv_2410_12282/TorusConjugationBounds.lean` — local conjugation Jacobian and uniform
  `L²` box bound across `IrrepClass ℂ G` via Riemannian volume density.
- `Papers/arxiv_2410_12282/IrrepWeights.lean` — finiteness and exhaustion of `irrepTorusBall` and
  `irrepTorusL1Ball`, compatibility with `torusIrrepBallOn` / `torusIrrepL1BallOn`, divergence
  `|Irr(G)_n| → ∞`, Theorem 3.6 (`ℓ^∞`, `ℓ¹`, and general exhaustions), and `SU(2)` character-sum
  vanishing.
- `Papers/arxiv_2410_12282/OpenFCCentreAndProb.lean` — Theorem 1.1 (`ℓ^∞`, `ℓ¹`, `Circle`, and
  `SU(2)` witnesses), off-FC vanishing, amended Lemma 5.1 + counterexamples, Theorem 5.2 +
  Section 4/5 Frobenius formula, Hofmann–Russo criterion, and Section 6 Theorem 6.1 (`ℓ^∞` and
  `ℓ¹`).
