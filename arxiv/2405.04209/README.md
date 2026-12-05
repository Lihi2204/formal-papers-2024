# Local derivations and automorphisms of nilpotent Lie algebras (`arXiv:2405.04209v1`)

Formalization in Lean 4 of Abror Khudoyberdiyev and Doston Jumaniyozov, *"Local derivations and
automorphisms of nilpotent Lie algebras"* (`arXiv:2405.04209v1`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies in Abror Khudoyberdiyev and Doston
Jumaniyozov, *"Local derivations and automorphisms of nilpotent Lie algebras"*
(`arXiv:2405.04209v1`, compiled source
`On_Local_Derivations_of_Nilpotent_Li_2024.tex`), together with
formal counterexamples in
[Papers/arxiv_2405_04209/ErrataCounterexamples.lean](Papers/arxiv_2405_04209/ErrataCounterexamples.lean) and the exact
repairs proved in [Papers/arxiv_2405_04209/TwoStep.lean](Papers/arxiv_2405_04209/TwoStep.lean),
[Papers/arxiv_2405_04209/CentralRange.lean](Papers/arxiv_2405_04209/CentralRange.lean), and
[Papers/arxiv_2405_04209/TwoGenAndAutomorphisms.lean](Papers/arxiv_2405_04209/TwoGenAndAutomorphisms.lean).

1. **Missing non-vanishing hypothesis `D(n²) ≠ {0}` in Theorem 3.5 (TeX label `mainthm2`, line 720) and Theorem 4.3 (TeX label `mainthm4`, line 1050)**:
   - *Paper claim*: Theorem 3.5 and Theorem 4.3 state that if a nilpotent Lie algebra `n` of
     nilindex `p ≥ 4` admits a derivation `D ∈ Der(n)` (understood in the Section 2 convention at
     line 452 only as `D ≠ 0`) satisfying `D(n²) ⊆ Z(n)`, then `n` admits a proper local derivation
     / proper local automorphism, defining `Δ = D|_{n²}` (line 733) and `∇|_{n²} = exp(D)|_{n²}`,
     `∇|_V = Id` (lines 1058–1061). Lines 729–732 claim that `D(eᵢ) = 0` for all `eᵢ ∈ n² \ n³`
     would make `D` trivial (`D = 0`).
   - *Counterexample*: On the `4`-dimensional filiform nilpotent Lie algebra `FiliformFourLieAlg`
     over `ℚ` (`nilindex = 4`, `nilindex_filiformFourLieAlg`), the central derivation
     `filiformFourCentralDeriv` (`e₁ ↦ e₄`, `e₂, e₃, e₄ ↦ 0`) is nontrivial (`D ≠ 0`,
     `filiformFourCentralDeriv_ne_zero`) and satisfies `D(x) ∈ Z(n)` for all `x`
     (`filiformFourCentralDeriv_mem_center`), yet `D(n²) = {0}`
     (`filiformFourCentralDeriv_apply_of_mem_lowerCentralSeries_one`). Consequently, `D|_{n²}` is
     the zero map (`not_isProperLocalDerivation_filiformFourTrunc`) and `∇` is the identity map
     (`not_isProperLocalAutomorphism_filiformFourId`), neither of which is proper.
   - *Repair*: Requiring `D(n²) ≠ {0}` (`∃ y ∈ [L, L], D y ≠ 0`) instead of `D ≠ 0` makes both
     `exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center` (Theorem 3.5) and
     `exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center` (Theorem 4.3)
     hold unconditionally.

2. **Failure of `D² = 0` on `n²` in the proof of Theorem 4.3 (TeX label `mainthm4`, lines 1068 and 1094–1095), and missing nilpotency hypothesis on `D` for `exp(D)`**:
   - *Paper claim*: The proof of Theorem 4.3 asserts `D² = 0` at line 1068 (`exp(D)(e_k) = e_k + D(e_k)`)
     and lines 1094–1095 (`exp(D)(x) = x + D(x)` for `x ∈ n²`), and forms `Φ = exp(D)` without
     stating `char F = 0` or nilpotency of `D`. In fact `D(n²) ⊆ Z(n)` does not imply `D² = 0` on
     `n²`: `D(n²)` lies in `Z(n)` rather than `n²`, and `D` need not vanish on `Z(n)`.
   - *Counterexamples*:
     - On `SevenDimDerivSqCounterexample` (`nilindex = 4`,
       `nilindex_sevenDimDerivSqCounterexample`), `sevenDimDerivation` satisfies `D⁴ = 0`
       (`sevenDimDerivation_pow_four`) and `D(n²) ⊆ Z(n)`
       (`sevenDimDerivation_mem_center_of_mem_lowerCentralSeries_one`), yet for `e₃ = [e₁, e₂] ∈ n²`
       we have `D(e₃) = e₆ ≠ 0`, `D²(e₃) = e₄ ≠ 0`, and
       `exp(D)(e₃) = e₃ + e₆ + (1 / 2) e₄ ≠ e₃ + D(e₃)`
       (`sevenDimDerivation_sq_and_exp_on_basisVec_two`).
     - On `FiliformFourLieAlg`, `filiformFourNonNilpDeriv` (`e₁ ↦ e₁`, `e₂ ↦ -e₂ + e₃`,
       `e₃ ↦ e₄`, `e₄ ↦ e₄`) satisfies `D(n²) ⊆ Z(n)` and `D(e₃) = e₄ ≠ 0`
       (`filiformFourNonNilpDeriv_central_on_lcs1`), yet `(D ^ q)(e₄) = e₄ ≠ 0` for all `q : ℕ`
       (`filiformFourNonNilpDeriv_pow_ne_zero`), so `exp(D)` does not terminate.
   - *Repair*: Theorem 4.3 (`exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center`)
     explicitly assumes `[CharZero K]` and nilpotency `(hnilp : ∃ q : ℕ, (D : Module.End K L) ^ q = 0)`.
     Write `Φ(x) - x = S(D(x))` with `S = ∑_{m=0}^{q-2} ((m+1)!)⁻¹ D^m = 1 + D ∘ T`, which is
     invertible since `D ∘ T` is nilpotent (`hS_inj`), so `Φ(x) = x` implies `D(x) = 0`, while
     `Φ(w) - w ∈ Z(n) ∩ n²` for `w ∈ n²`. For Corollaries 4.4–4.6, replacing `exp(D)` with the
     abelian-image nilpotent automorphism `Id + D` (`LieDerivation.oneAddAut`) removes `[CharZero K]`
     altogether.

3. **Characteristic `3` obstruction in the grading-automorphism proof of Theorem 4.1 (TeX label `mainthm3`, lines 931–1000)**:
   - *Paper proof claim*: Section 4 introduces `ψ(eᵢ) = ε eᵢ` on `n \ n²` and `ψ(eᵢ) = ε² eᵢ` on `n²`
     (lines 933–934) for a unit `ε` with `ε² ≠ 1`, and the proof of Theorem 4.1 (lines 960–1000)
     constructs `Φ = exp(D₁)` with eigenvalues `e` and `e²` (which assumes characteristic zero so
     that `e² ≠ 1` and `exp(D₁)` is defined).
   - *Counterexample to the proof mechanism*: Over `ZMod 3` (`char = 3 ≠ 2`), `(ZMod 3)ˣ = {1, -1}`,
     so every unit `ε : (ZMod 3)ˣ` satisfies `ε² = 1` (`zmod3_unit_sq_eq_one`). Thus the Section 4
     grading automorphism `twoStepGradingAut ε V hV h2` acts trivially on `[L, L]`
     (`twoStepGradingAut_zmod3_apply_of_mem_lowerCentralSeries`) and cannot separate `[L, L]` from
     `V`. (Note that individual algebras over `ZMod 3` such as `HeisenbergAlg (ZMod 3) 1` still admit
     proper local automorphisms via `heisenbergNabla`.)
   - *Repair*: `exists_isProperLocalAutomorphism_of_nilindex_eq_three` states the exact hypothesis
     `(hε : ∃ ε : Kˣ, ε ^ 2 ≠ 1)` needed by the grading-automorphism proof (which holds for every
     field with `|K| ≥ 4`, and in particular every field of characteristic zero via
     `exists_isProperLocalAutomorphism_of_nilindex_eq_three_charZero` using `ε = 2`).

4. **Failure of `[w^{n-3}, w^2] = 0` at `n = 4` in Example 3.8 (TeX label `exam2`, line 793)**:
   - *Paper claim*: In Example 3.8 (TeX label `exam2`), for the `n`-dimensional filiform Witt algebra
     `w` (`n ≥ 4`), line 793 states `[w^{n-3}, w^2] = 0` so that no inner derivation satisfies
     Theorem 3.5.
   - *Counterexample*: When `n = 4`, `w^{n-3} = w^1 = w` and `[w^1, w^2] = w^3 = ℂ e₄ ≠ {0}`
     (`bracket_lowerCentralSeries_filiformWittAlg_four_ne_bot`, since `[e₁, e₃] = 2 e₄ ≠ 0`), so
     inner derivations `ad(x)` (`x ∉ w^2`) do satisfy Theorem 3.5 at `n = 4` (which is also
     Proposition 3.6).
   - *Repair*: `bracket_lowerCentralSeries_filiformWittAlg_eq_bot` is proved for `5 ≤ n`, while
     `nilindex_filiformWittAlg` and `isProperLocalDerivation_filiformWittLocalDeriv` hold for all
     `3 ≤ n`.

5. **Missing non-abelian hypothesis in Proposition 3.9 (TeX label `prop2gen`, line 830) and Corollary 4.6 (line 1152), and characteristic `2` obstruction in Corollary 4.6**:
   - *Paper claim*: Proposition 3.9 states that every two-generated nilpotent Lie algebra admits a
     proper local derivation, and Corollary 4.6 states that every two-generated nilpotent Lie algebra
     over a field of characteristic `≠ 2` admits a proper local automorphism.
   - *Counterexamples*:
     - The `2`-dimensional abelian Lie algebra `AbelianTwoGenAlg` over `ℚ` is nilpotent
       (`nilindex = 2`) and two-generated by `{e₁, e₂}`, yet admits neither a proper local
       derivation nor a proper local automorphism (`abelianTwoGenAlg_counterexample`).
     - Over `ZMod 2` (`char = 2`), `HeisenbergAlg (ZMod 2) 1` is non-abelian, nilpotent of index
       `3`, and two-generated by `{e₁, e₂}`, yet every local Lie automorphism is a global Lie
       automorphism (`heisenbergZMod2_two_gen_and_no_proper_local_automorphism`), showing that
       `char ≠ 2` is essential in Corollary 4.6.
   - *Repair*: Both `exists_isProperLocalDerivation_of_two_generated` (Proposition 3.9) and
     `exists_isProperLocalAutomorphism_of_two_generated` (Corollary 4.6) include
     `(hnonab : ¬ IsLieAbelian L)`, and Corollary 4.6 requires `(h2 : (2 : K) ≠ 0)` over an
     arbitrary field `K`.

## Source & Attribution

- **Title**: *Local derivations and automorphisms of nilpotent Lie algebras*
- **Author(s)**: Abror Khudoyberdiyev, Doston Jumaniyozov
- **Copyright**: Copyright © 2024 Abror Khudoyberdiyev, Doston Jumaniyozov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04209 (`arXiv:2405.04209v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2405_04209.lean](Papers/arxiv_2405_04209/) — root export re-exporting all submodules
- [Papers/arxiv_2405_04209/TwoStep.lean](Papers/arxiv_2405_04209/TwoStep.lean) — Section 3 (Theorem 3.1 [TeX label `mainthm1`], Example 3.2 [defining bracket eq. (3.2), TeX label `heisenberg`], Remark 3.3, Example 3.4 [derivation form eq. (3.3), TeX label `der=lder2`]) and Section 4 (Theorem 4.1 [TeX label `mainthm3`], Example 4.2) for `2`-step nilpotent Lie algebras
- [Papers/arxiv_2405_04209/CentralRange.lean](Papers/arxiv_2405_04209/CentralRange.lean) — Section 3 Theorem 3.5 (TeX label `mainthm2`), Proposition 3.6, Corollary 3.7 (TeX label `cor0`), and Example 3.8 (TeX label `exam2`, generalized Witt algebra `FiliformWittAlg` for `3 ≤ n`, with `[w^{n-3}, w^2] = 0` for `5 ≤ n`)
- [Papers/arxiv_2405_04209/TwoGenAndAutomorphisms.lean](Papers/arxiv_2405_04209/TwoGenAndAutomorphisms.lean) — Section 3 Proposition 3.9 (TeX label `prop2gen`) and Section 4 Theorem 4.3 (TeX label `mainthm4`) and Corollaries 4.4 (TeX label `cor1`), 4.5, and 4.6
- [Papers/arxiv_2405_04209/NonAssocExamples.lean](Papers/arxiv_2405_04209/NonAssocExamples.lean) — nonassociative local-rigidity Examples 3.10 (defining relation eq. (3.4), TeX label `1gen`), 3.11, and 4.7
- [Papers/arxiv_2405_04209/ErrataCounterexamples.lean](Papers/arxiv_2405_04209/ErrataCounterexamples.lean) — compiling counterexamples for the mathematical discrepancies documented in `## Formalization Notes`

### Shared Upstream Prerequisites (`PaperLib/`)

- `PaperLib.Algebra.Lie.LocalMaps` — `LieDerivation.IsLocalDerivation`, `LieDerivation.IsProperLocalDerivation`, `LieEquiv.IsLocalAutomorphism`, `LieEquiv.IsProperLocalAutomorphism`, `LieDerivation.rankOne`, `LieEquiv.rankOneShear`, `LieDerivation.oneAddAut`
- `PaperLib.Algebra.Lie.NilpotentGeneration` — `LieAlgebra.nilindex`, `LieAlgebra.twoStepGradingDeriv`, `LieAlgebra.twoStepGradingAut`, `LieDerivation.expNilpotent`, lower central series generation lemmas for `2`-generated nilpotent Lie algebras
- `PaperLib.Algebra.NonAssociative.LocalMaps` — `TauCeti.derivationLieAlgebra`, `NonUnitalAlgEquiv`, `NonAssocAlg.IsLocalDerivation`, `NonAssocAlg.IsProperLocalDerivation`, `NonAssocAlg.IsLocalAutomorphism`, `NonAssocAlg.IsProperLocalAutomorphism`

## Statement Correspondence

| Paper Item (`On_Local_Derivations_of_Nilpotent_Li_2024.tex`) | Lean Declaration (`namespace Papers.arxiv_2405_04209`) | Module |
|---|---|---|
| Section 2 (local derivations & automorphisms), eq. (3.1) (`der1`), eq. (4.1) (`aut1`) | `LieAlgebra.twoStepGradingDeriv`, `LieAlgebra.twoStepGradingAut`, `LieDerivation.IsLocalDerivation`, `LieEquiv.IsLocalAutomorphism` | `PaperLib` |
| Theorem 3.1 (TeX label `mainthm1`) | `exists_isProperLocalDerivation_of_nilindex_eq_three` | `TwoStep.lean` |
| Example 3.2 (defining bracket eq. (3.2), TeX label `heisenberg`) | `HeisenbergAlg`, `nilindex_heisenbergAlg`, `isProperLocalDerivation_heisenbergDelta`, `isProperLocalDerivation_heisenbergDelta_complex` | `TwoStep.lean` |
| Remark 3.3 & Example 3.4 (derivation form eq. (3.3), TeX label `der=lder2`, in Example 3.4) | `CharTwoTwelveAlg`, `nilindex_charTwoTwelveAlg`, `charTwoTwelveAlg_derivation_spec`, `not_isProperLocalDerivation_charTwoTwelveAlg` | `TwoStep.lean` |
| Theorem 3.5 (TeX label `mainthm2`) | `exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center` | `CentralRange.lean` |
| Proposition 3.6 | `exists_isProperLocalDerivation_of_nilindex_eq_four` | `CentralRange.lean` |
| Corollary 3.7 (TeX label `cor0`) | `exists_isProperLocalDerivation_of_bracket_lowerCentralSeries_ne_bot` | `CentralRange.lean` |
| Example 3.8 (TeX label `exam2`) | `FiliformWittAlg`, `nilindex_filiformWittAlg`, `bracket_lowerCentralSeries_filiformWittAlg_eq_bot`, `filiformWittOuterDeriv`, `filiformWittLocalDeriv`, `isProperLocalDerivation_filiformWittLocalDeriv(_complex)` | `CentralRange.lean` |
| Proposition 3.9 (TeX label `prop2gen`) | `exists_isProperLocalDerivation_of_two_generated` | `TwoGenAndAutomorphisms.lean` |
| Example 3.10 (multiplication table eq. (3.4), TeX label `1gen`) | `OneGenNilpotentAlg`, `oneGenDeriv`, `eq_oneGenDeriv_of_mem_derivationLieAlgebra`, `not_isProperLocalDerivation_oneGenNilpotentAlg(_complex)` | `NonAssocExamples.lean` |
| Example 3.11 | `TwoGenCommSixAlg`, `twoGenCommSixDeriv`, `eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra`, `not_isProperLocalDerivation_twoGenCommSixAlg(_complex)` | `NonAssocExamples.lean` |
| Theorem 4.1 (TeX label `mainthm3`) | `exists_isProperLocalAutomorphism_of_nilindex_eq_three`, `exists_isProperLocalAutomorphism_of_nilindex_eq_three_charZero` | `TwoStep.lean` |
| Example 4.2 | `isProperLocalAutomorphism_heisenbergNabla(_charZero/_complex)` | `TwoStep.lean` |
| Theorem 4.3 (TeX label `mainthm4`) | `exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center` | `TwoGenAndAutomorphisms.lean` |
| Corollary 4.4 (TeX label `cor1`) | `exists_isProperLocalAutomorphism_of_bracket_lowerCentralSeries_ne_bot` | `TwoGenAndAutomorphisms.lean` |
| Corollary 4.5 | `exists_isProperLocalAutomorphism_of_nilindex_eq_four` | `TwoGenAndAutomorphisms.lean` |
| Corollary 4.6 | `exists_isProperLocalAutomorphism_of_two_generated` | `TwoGenAndAutomorphisms.lean` |
| Example 4.7 | `oneGenAut`, `eq_oneGenAut_of_nonUnitalAlgEquiv`, `not_isProperLocalAutomorphism_oneGenNilpotentAlg(_complex)` | `NonAssocExamples.lean` |

## Scope, Field & Nilpotency Hypotheses

All formalizations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without finite-dimensionality assumptions in the abstract
Lie-algebraic theorems of Sections 3–4 (`TwoStep.lean`, `CentralRange.lean`,
`TwoGenAndAutomorphisms.lean`). Specific hypotheses beyond the bare prose statements reflect the
precise mathematical content verified in Lean and documented in `## Formalization Notes`:

- **Non-vanishing on `[L, L]` (`D(n²) ≠ {0}`)**: Theorem 3.5 (TeX label `mainthm2`) and Theorem 4.3
  (TeX label `mainthm4`) explicitly include `(hDne : ∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0)`
  rather than the paper's weaker convention `D ≠ 0`.
- **Non-abelian hypothesis in two-generated results**: Proposition 3.9 (TeX label `prop2gen`) and
  Corollary 4.6 explicitly assume `(hnonab : ¬ IsLieAbelian L)` (excluding abelian `2`-generated
  Lie algebras).
- **Characteristic zero & nilpotency of `D` in Theorem 4.3 (TeX label `mainthm4`)**: Since Theorem 4.3
  constructs `exp(D)` as a Lie automorphism,
  `exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center` takes `[CharZero K]`
  and `(hnilp : ∃ q : ℕ, (D : Module.End K L) ^ q = 0)`. In Corollaries 4.4–4.6, replacing
  `exp(D)` with `Id + D` (`LieDerivation.oneAddAut`) removes `[CharZero K]`: Corollaries 4.4 and
  4.5 hold over an arbitrary field `K`, and Corollary 4.6 holds over any field `K` with
  `(h2 : (2 : K) ≠ 0)`.
- **Unit condition in Theorem 4.1 (TeX label `mainthm3`)**:
  `exists_isProperLocalAutomorphism_of_nilindex_eq_three` takes `(hε : ∃ ε : Kˣ, ε ^ 2 ≠ 1)`
  (which excludes `GF(2)` and `GF(3)`) and `exists_isProperLocalAutomorphism_of_nilindex_eq_three_charZero`
  proves this unconditionally over every field of characteristic zero using `ε = 2`.
- **Explicit characteristic and dimension hypotheses in concrete algebras**: `TwoGenCommSixAlg` takes
  `(h2 : (2 : K) ≠ 0)` (satisfied by `ℂ`), and `FiliformWittAlg` proves `nilindex_filiformWittAlg`
  and `isProperLocalDerivation_filiformWittLocalDeriv` for all `3 ≤ n` (with
  `bracket_lowerCentralSeries_filiformWittAlg_eq_bot` for `5 ≤ n`) over any `[CharZero K]` field
  (specialized to `ℂ` in `_complex`).
