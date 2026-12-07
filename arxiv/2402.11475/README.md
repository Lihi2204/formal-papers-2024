# On the Isomorphism Problem for Power Semigroups (`arXiv:2402.11475`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Salvatore Tringali, *On the
isomorphism problem for power semigroups* (`arXiv:2402.11475`, `math.RA`, `2024-02-18`; staged at
`tringali.tex`).
Because `arxiv_metadata.json` is not present in the staged source directory, no `vN` revision suffix
is recorded locally.

## Formalization Notes

Compiled source audited: `tringali.tex` (Salvatore Tringali, *On the
isomorphism problem for power semigroups*, `arXiv:2402.11475`, `2024-02-18`; note that
`arxiv_metadata.json` is not present in the staged source directory, so no `vN` revision suffix is
recorded locally).

None.

## Source & Attribution

- **Title**: On the isomorphism problem for power semigroups
- **Author(s)**: Salvatore Tringali
- **Copyright**: Copyright © 2024 Salvatore Tringali (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2402.11475> (`arXiv:2402.11475v2`, `math.RA`, `2024-02-18`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2402_11475/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2402_11475.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the definitions, examples, remarks, characterization of
  cancellative elements, isomorphism restriction theorem, and numerical-monoid corollaries into
  Lean 4. No endorsement by or affiliation with the original author or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2402_11475.lean`](Papers/arxiv_2402_11475/)
  (`'Papers.arxiv_2402_11475'`).
- All declarations live strictly inside `namespace Papers.arxiv_2402_11475` (with typeclass
  instances on upstream carriers declared `scoped` to avoid global environment pollution).
- Every formalizable mathematical definition, example, remark, proposition, theorem, and corollary
  in the compiled source (`tringali.tex`, lines 29–349 up to `\end{document}`) is formalized
  completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  extra axioms and zero `sorry`s. The introductory open problems (Question 1 in general and
  Question 2 for arbitrary classes $\mathcal{C}$ of semigroups) are background motivation rather than
  claimed theorems and are not asserted as axioms.

| Module | Source correspondence (`tringali.tex`) | Key Lean declarations (`Papers.arxiv_2402_11475.*`) |
|:--- |:--- |:--- |
| [`DownwardComplete.lean`](Papers/arxiv_2402_11475/DownwardComplete.lean) | Abstract & Section 1 (lines 53, 92–132), Examples `exa:1.1`, `exa:1.2`, `exa:1.3` | `IsDownwardComplete`, `isDownwardComplete_iff_singleton_mem`, `isDownwardComplete_top`, `finSubsemigroup`, `finMulEquivFinSubsemigroup`, `singletonSubsemigroup`, `singletonMulEquiv`, `ltCardSubsemigroup`, `leCardSubsemigroup`, `ltCardSubsemigroup_aleph0_eq_finSubsemigroup`, `leCardSubsemigroup_max_eq_top`, `conSubsemigroup`, `isDownwardComplete_conSubsemigroup`, `isDownwardComplete_iInf`, `isDownwardComplete_inf`, `not_isAddDownwardComplete_posNat` |
| [`PowerMorphisms.lean`](Papers/arxiv_2402_11475/PowerMorphisms.lean) | Remarks `rem:2.1(1)`, `rem:2.1(3)`, `rem:2.1(4)` (lines 85–89, 197–238) | `mulEquiv_isLeftRegular_iff`, `mulEquiv_isRightRegular_iff`, `mulEquiv_isRegular_iff`, `instPowerSemigroupIsMulCommutative`, `isMulCommutative_of_mulEquiv_left`, `isMulCommutative_of_mulEquiv_right`, `powerSemigroupMap`, `powerSemigroupCongr`, `finPowerSemigroupMap`, `finPowerSemigroupCongr` |
| [`CardinalRestrictions.lean`](Papers/arxiv_2402_11475/CardinalRestrictions.lean) | Remark `rem:2.1(4)` cardinal restrictions (lines 238–241) | `congr_mem_ltCardSubsemigroup_iff`, `congr_mem_leCardSubsemigroup_iff`, `ltCardSubsemigroupCongr`, `ltCardSubsemigroupCongr'`, `leCardSubsemigroupCongr`, `leCardSubsemigroupCongr'` |
| [`CancellativeElements.lean`](Papers/arxiv_2402_11475/CancellativeElements.lean) | Remark `rem:singletons`, Proposition `prop:01`, Example 2 (lines 141–193) | `isLeftRegular_powerSingleton`, `isRightRegular_powerSingleton`, `isRegular_powerSingleton`, `isLeftRegular_iff_exists_singleton_of_isDownwardComplete`, `isRegular_iff_exists_singleton_of_isDownwardComplete`, `isRegular_iff_exists_singleton_of_isCancelMul`, `freeSemigroup_isCancelMul`, `freeSemigroupPowerOfSet`, `isRegular_freeSemigroupPowerOfSet`, `exists_not_singleton_isRegular_freeSemigroup_bool`, `nat_regular_examples` |
| [`IsomorphismTheorem.lean`](Papers/arxiv_2402_11475/IsomorphismTheorem.lean) | Theorem `thm:2.4`, Corollary `cor:2.4` (lines 134–137, 246–265) | `IsDownwardComplete.singletonSubsemigroup_le`, `restrictEquivOfDownwardComplete`, `singletonMulEquiv_restrictEquivOfDownwardComplete`, `exists_mulEquiv_restrict_of_isDownwardComplete`, `globalIso_tfae`, `nonempty_powerSemigroup_mulEquiv_iff`, `nonempty_finPowerSemigroup_mulEquiv_iff`, `multiplicative_powerSemigroup_witness` |
| [`NumericalMonoids.lean`](Papers/arxiv_2402_11475/NumericalMonoids.lean) | Concluding monoid & numerical-monoid remarks (lines 137–138, 267–273) | `instPowerSemigroupMonoid`, `instFinPowerSemigroupMonoid`, `mulHom_map_one_of_surjective`, `mulHom_toMonoidHomOfSurjective`, `nonempty_mulEquiv_iff_exists_bijective_monoidHom`, `addEquiv_apply_eq_of_isNumericalSemigroup`, `nonempty_addEquiv_iff_eq_of_isNumericalSemigroup`, `finAddPowerSemigroup_nonempty_addEquiv_iff_eq`, `finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq`, `numericalSemigroup_closure_three_five_four_five_witnesses`, `numericalSemigroup_closure_three_five_eight_witnesses` |

## Scope Notes

- **Remark 2.1(3) strengthening**: In [`PowerMorphisms.lean`](Papers/arxiv_2402_11475/PowerMorphisms.lean),
  `isMulCommutative_of_mulEquiv_left` only requires $Q$ to be downward complete (and drops
  associativity), strictly generalizing Remark 2.1(3) without introducing unused hypotheses.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_11475'
lake exe axioms --module 'Papers.arxiv_2402_11475'
```
