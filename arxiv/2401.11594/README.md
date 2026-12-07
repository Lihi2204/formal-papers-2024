# Formalization of `arXiv:2401.11594v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Damian Głodkowski** and **Jacek Miękisz**,
*On non-stability of one-dimensional non-periodic ground states* (`arXiv:2401.11594v1`;
J. Stat. Phys. 192, 4 (2025)).

## Scope

This formalization covers every compiled definition, lemma, proposition, and theorem in Sections
2–5 of `main.tex` (`arXiv:2401.11594v1`):

- **Section 2**: Definition 2.1 (word frequency and strict boundary condition), power-law boundary
  energy bounds (2.1)–(2.2), and Theorem 2.2 (instability for $\alpha > 2$ when the strict boundary
  condition fails).
- **Section 3**: Toeplitz period-doubling sublattice configuration, non-periodicity, particle
  density $1/3$, logarithmic particle fluctuations, failure of the strict boundary condition,
  energy estimates (3.1)–(3.4), and Theorem 3.1 (instability for all $\alpha > 1$ and $\mu > 0$).
- **Section 4**: Two-sided symmetric Thue-Morse configuration, adjacent-spin molecule sequence and
  period-doubling equivalence on $\mathbb{N}$, dyadic block self-similarity, four-spin Hamiltonian
  (4.1)–(4.2), aligned dyadic patch molecule excess, four-spin energy bounds (4.3)–(4.5), and
  Theorem 4.1 (instability for all $\alpha > 1$ and $\mu > 0$).
- **Section 5**: Definitions 5.1–5.2 (Sturmian configurations and badly approximable numbers),
  Theorem 5.3 (forward forbidden-pattern avoidance plus counterexample to the literal converse),
  Proposition 5.4 (rotational description of forbidden distances), Lemma 5.5 (arbitrarily long
  doubled Sturmian subwords), energy density bounds (5.1)–(5.2), and Theorem 5.6 (instability for
  badly approximable $\varphi \in (0, 1)$ and $\alpha > 3$).

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
Three local literal discrepancies in `arXiv:2401.11594v1`—which do not affect the main instability
theorems—are documented with formal counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes). Section 6 (Discussion) contains prose commentary and an open conjecture
with no formal theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_11594.lean` | Root export module re-exporting all submodules below. |
| `Papers/arxiv_2401_11594/Defs.lean` | Section 2 definitions: `boolToSpin`, `symmWordCount`, `HasWordFrequency`, `segmentWordCount`, `segmentParticleCount`, `HasWordStrictBoundaryCondition`, `HasStrictBoundaryCondition`, `HasParticleStrictBoundaryCondition`, `IsFiniteExcitation`, `patchExcitation`, `patchWordCountDiff`, `powerLawDecay`, `shortRangeBoundaryEnergy`, `longRangeBoundaryEnergy`, `relativeBoundaryHamiltonian`. |
| `Papers/arxiv_2401_11594/StrictBoundary.lean` | Section 2 frequency equivalence, fluctuation characterization, equations (2.1)–(2.2), explicit two-body patch energy bound `twoBodyPatchEnergyDiff_le`, exact $\mathbb{Z}$-wide word-count difference bounds, and Theorem 2.2 (`instability_of_not_hasParticleStrictBoundaryCondition`, `instability_of_not_hasStrictBoundaryCondition`, `twoBody_instability_of_not_hasParticleStrictBoundaryCondition`, `twoBody_instability_of_not_hasStrictBoundaryCondition`). |
| `Papers/arxiv_2401_11594/Toeplitz.lean` | Section 3 Toeplitz period-doubling sublattices (`toeplitzLevel`, `toeplitzSublattice`, `toeplitzConfig`, `toeplitzSpinSeq`), `isToeplitzPoint_toeplitzConfig`, non-periodicity, particle frequency $1/3$, segment counts, logarithmic fluctuations, and `not_hasStrictBoundaryCondition_toeplitzConfig`. |
| `Papers/arxiv_2401_11594/ToeplitzInstability.lean` | Section 3 tail energy bounds (3.1)–(3.2), scale-cancellation lemma, two-body interaction bound `twoBodyPatchEnergyDiff_toeplitzConfig_lt`, threshold selection (3.3)–(3.4), and Theorem 3.1 (`toeplitz_instability`, `toeplitz_instability_relativeHamiltonian`). |
| `Papers/arxiv_2401_11594/ThueMorse.lean` | Section 4 two-sided Thue-Morse configuration (`thueMorseConfig`, `thueMorseSpin`), molecule sequence (`moleculeConfig`, `moleculeConfig_thueMorseConfig_nat`, `moleculeConfig_thueMorseConfig_periodic_of_ne_neg_one`, `not_isToeplitzPoint_moleculeConfig_thueMorseConfig`), dyadic block self-similarity (`HasThueMorseBlocks`), four-spin factor vanishing (`thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks`), and aligned patch molecule excess (`sub_two_le_thueMorseMoleculeDiff`). |
| `Papers/arxiv_2401_11594/ThueMorseInstability.lean` | Section 4 four-spin relative energy sums (`thueMorseHrp`, `thueMorseHr`, `thueMorseTotalEnergy`), power-law bounds (4.3)–(4.5) (`thueMorseHr_le`, `thueMorseTotalEnergy_le`), and Theorem 4.1 (`thueMorse_instability`). |
| `Papers/arxiv_2401_11594/Sturmian.lean` | Section 5 Sturmian configurations (`sturmianConfig`, `sturmianUpperConfig`, `IsSturmianGeneratedBy`, `IsInSturmianHull`), badly approximable characterization (`badlyApproximable_iff_forall_int_nat`), Proposition 5.4 (`sturmianForbiddenDistances`, `notMem_sturmianForbiddenDistances_iff_exists_Ico`), Theorem 5.3 forward avoidance (`IsInSturmianHull.avoids_maxZeroRun_and_forbiddenDistances`), and Lemma 5.5 (`exists_sturmian_doubling_subword`). |
| `Papers/arxiv_2401_11594/SturmianInstability.lean` | Section 5 unified Sturmian forbidden-pair interaction on $(0, 1)$ (`sturmianActiveSymbol`, `sturmianForbiddenPairDistances`, `sturmianSitePairEnergy`, `sturmianWindowPairEnergy`), exact particle frequencies (`hasWordFrequency_sturmianConfig_singleton_true`, `hasParticleStrictBoundaryCondition_sturmianConfig`, `hasWordFrequency_periodicWord_singleton_true`), finite-window energy bounds (5.1)–(5.2) (`sturmianWindowPairEnergy_periodicWord_le`, `eventually_sturmianWindowChemEnergy_sub_le`), $l \to \infty$ energy-density convergence (`tendsto_sturmianWindowTotalEnergy_sturmian_div`, `tendsto_sturmianWindowTotalEnergy_periodicWord_div`), and Theorem 5.6 (`sturmian_ground_state_unstable`). |
| `Papers/arxiv_2401_11594/ErrataCounterexamples.lean` | Standard-Lean-axioms counterexamples for [Formalization Notes](#formalization-notes): `pairedToeplitzConfig` (`hasParticleStrictBoundaryCondition_pairedToeplitzConfig`, `not_hasStrictBoundaryCondition_pairedToeplitzConfig`) and the three-interval exchange configuration `sturmianForbiddenCex` (`exists_irrational_mem_Ioo_half_five_ninths`, `sturmianForbidden_converse_counterexample`). |

## Main Results Correspondence

All declarations live in `namespace Papers.arxiv_2401_11594`.

| Source Item (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Definition 2.1 (`main.tex:124–136`) | `HasWordFrequency`, `HasWordStrictBoundaryCondition`, `HasStrictBoundaryCondition`, `HasParticleStrictBoundaryCondition` |
| Equations (2.1)–(2.2) (`main.tex:162–168`) | `shortRangeBoundaryEnergy_lt`, `longRangeBoundaryEnergy_lt`, `twoBodyPatchEnergyDiff_le` |
| Theorem 2.2 (`main.tex:142–171`) | `instability_of_not_hasParticleStrictBoundaryCondition`, `instability_of_not_hasStrictBoundaryCondition`, `twoBody_instability_of_not_hasParticleStrictBoundaryCondition`, `twoBody_instability_of_not_hasStrictBoundaryCondition` |
| Section 3 Toeplitz properties (`main.tex:175–200`) | `isToeplitzPoint_toeplitzConfig`, `not_isPeriodicBiInfinite_toeplitzConfig`, `hasWordFrequency_toeplitzConfig_singleton_true`, `not_hasStrictBoundaryCondition_toeplitzConfig` |
| Equations (3.1)–(3.4) & Theorem 3.1 (`main.tex:204–246`) | `toeplitzTailEnergy_four_pow_lt`, `twoBodyPatchEnergyDiff_toeplitzConfig_lt`, `toeplitz_instability_relativeHamiltonian`, `toeplitz_instability` |
| Section 4 Thue-Morse structure (`main.tex:252–295`) | `thueMorseConfig_reflect`, `not_isPeriodicBiInfinite_thueMorseConfig`, `moleculeConfig_thueMorseConfig_nat`, `hasThueMorseBlocks_thueMorseConfig`, `thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks` |
| Equations (4.3)–(4.5) & Theorem 4.1 (`main.tex:274–323`) | `thueMorseHr_le`, `thueMorseTotalEnergy_le`, `thueMorse_instability` |
| Definition 5.1 (`main.tex:330–339`) | `sturmianConfig`, `IsSturmianGeneratedBy`, `IsInSturmianHull` |
| Definition 5.2 (`main.tex:347–351`) | `TauCeti.BadlyApproximable`, `badlyApproximable_iff_forall_int_nat` |
| Theorem 5.3 (`main.tex:355–357`) | `IsInSturmianHull.avoids_maxZeroRun_and_forbiddenDistances`, `IsSturmianGeneratedBy.avoids_maxZeroRun_and_forbiddenDistances`, `sturmianForbidden_converse_counterexample` |
| Proposition 5.4 (`main.tex:361–373`) | `sturmianForbiddenDistances`, `notMem_sturmianForbiddenDistances_iff_exists_Ico`, `notMem_sturmianForbiddenDistances_of_true_pair`, `exists_sturmianGeneratedBy_true_pair_of_notMem` |
| Lemma 5.5 (`main.tex:378–391`) | `exists_sturmian_doubling_subword` |
| Equations (5.1)–(5.2) & Theorem 5.6 (`main.tex:393–430`) | `sturmianWindowPairEnergy_periodicWord_le`, `eventually_sturmianWindowChemEnergy_sub_le`, `tendsto_sturmianWindowTotalEnergy_sturmian_div`, `tendsto_sturmianWindowTotalEnergy_periodicWord_div`, `sturmian_ground_state_unstable` |

## Formalization Notes

This section documents local literal discrepancies identified in the compiled source
`main.tex` of Damian Głodkowski and Jacek Miękisz,
*On non-stability of one-dimensional non-periodic ground states* (`arXiv:2401.11594v1`), together
with standard-Lean-axioms counterexamples and adjusted formulations formalized in `Papers/arxiv_2401_11594/`.

### 1. Strict Boundary Condition vs. Single-Site Particle Fluctuations (`main.tex:124–150`, Section 2)

- **Compiled statement**: Definition 2.1 (`main.tex:124–136`) defines the strict boundary condition
  for every finite word $w$. In the proof of Theorem 2.2 (`main.tex:148–150`), the text states that
  violating the strict boundary condition implies that for every $C > 0$ there exist two segments
  $S_1, S_2 \subset \mathbb{Z}$ of equal length $L$ such that $n(X(S_2)) - n(X(S_1)) > C$, where
  $n(X(S_i))$ is the count of single $1$'s (the length-$1$ word $w = [1]$).
- **Note**: Failing the strict boundary condition for all finite words does not imply
  unbounded fluctuations of the single-site particle count $n(X(S_i))$. To separate these two
  notions cleanly, `Papers/arxiv_2401_11594/Defs.lean` defines both `HasStrictBoundaryCondition`
  (quantifying over all nonempty finite words $w$) and `HasParticleStrictBoundaryCondition`
  (specialized to the single-particle word $w = [\mathrm{true}]$).
- **Formalized counterexample**: `Papers.arxiv_2401_11594.pairedToeplitzConfig`
  (`Papers/arxiv_2401_11594/ErrataCounterexamples.lean`) expands the Toeplitz period-doubling
  configuration via $1 \mapsto 10$, $0 \mapsto 01$. It is non-periodic
  (`Papers.arxiv_2401_11594.not_isPeriodicBiInfinite_pairedToeplitzConfig`), satisfies the
  single-site particle strict boundary condition with density $1/2$ and fluctuation bound $2$
  (`Papers.arxiv_2401_11594.hasParticleStrictBoundaryCondition_pairedToeplitzConfig`), and fails
  the full strict boundary condition on the length-$2$ word `[true, true]`
  (`Papers.arxiv_2401_11594.not_hasStrictBoundaryCondition_pairedToeplitzConfig`).
- **Formalization**: Theorem 2.2 holds in two sharp forms in
  `Papers/arxiv_2401_11594/StrictBoundary.lean`:
  1. `Papers.arxiv_2401_11594.instability_of_not_hasParticleStrictBoundaryCondition`: under failure
     of `HasParticleStrictBoundaryCondition X` (the length-$1$ word $w = [1]$), $X$ is unstable
     against an arbitrarily small one-body chemical potential $\mu > 0$ for every $\alpha > 2$.
  2. `Papers.arxiv_2401_11594.instability_of_not_hasStrictBoundaryCondition`: under failure of the
     full `HasStrictBoundaryCondition X`, there exists a nonempty finite word $w$ against whose
     finite-range chemical potential $\mu > 0$ the configuration $X$ is unstable for every
     $\alpha > 2$.

### 2. Reflection Site in the Thue-Morse Molecule Sequence (`main.tex:253–254, 280`, Section 4)

- **Compiled statement**: Lines 253–254 construct the two-sided Thue-Morse sequence
  $X_{TM} \in \{0, 1\}^{\mathbb{Z}}$ by reflection $X_{TM}(i) = X_{TM}(-i - 1)$ for $i < 0$. Line
  280 then states that for any Thue-Morse sequence $X \in \{+1, -1\}^{\mathbb{Z}}$, the molecule
  sequence $Y(i) = X(i) X(i + 1)$ is a Toeplitz sequence.
- **Note**: For the specific reflected sequence $X_{TM}$, the coordinate $i = -1$ satisfies
  $Y(-1) = 1$ while $Y(-1 + p)$ and $Y(-1 + 2p)$ have opposite values for every $p > 0$, because
  $v_2(2p) = v_2(p) + 1$. Thus $Y$ has a single non-periodic coordinate at $i = -1$ and is not
  literally a Toeplitz point (`IsToeplitzPoint`).
- **Formalized counterexample**: `Papers.arxiv_2401_11594.not_isToeplitzPoint_moleculeConfig_thueMorseConfig`
  (`Papers/arxiv_2401_11594/ThueMorse.lean`).
- **Formalization**: Every coordinate $i \neq -1$ of `moleculeConfig thueMorseConfig` is periodic
  with period $2^{v_2(|i + 1|) + 1}$
  (`Papers.arxiv_2401_11594.moleculeConfig_thueMorseConfig_periodic_of_ne_neg_one`), and on
  $\mathbb{N}$ it coincides identically with the period-doubling sequence `TauCeti.periodDoubling`
  (`Papers.arxiv_2401_11594.moleculeConfig_thueMorseConfig_nat`). Because the aligned dyadic
  patches in Section 4 lie in $\mathbb{N}$, Theorem 4.1 (`Papers.arxiv_2401_11594.thueMorse_instability`)
  holds unconditionally for all $\alpha > 1$ and $\mu > 0$.

### 3. Literal Converse of the Sturmian Forbidden-Distance Characterization (`main.tex:355–357`, Theorem 5.3)

- **Compiled statement**: Theorem 5.3 (`main.tex:355–357`, restating [ahj, Theorem 4.1]) states
  that for irrational $\varphi \in (1/2, 1)$, there exist $m \in \mathbb{N}$ and a set
  $F \subseteq \mathbb{N}$ of forbidden distances such that Sturmian words generated by $\varphi$
  are *uniquely determined* by the absence of $m$ consecutive $0$'s and two $1$'s separated by a
  distance in $F$.
- **Note**: The forward implication (every Sturmian configuration in the hull avoids
  `sturmianMaxZeroRun φ` consecutive $0$'s and all distances in `sturmianForbiddenDistances φ`)
  holds, but the literal converse fails in two ways:
  1. For every irrational $\varphi \in (0, 1)$, the upper-boundary sequence
     `Papers.arxiv_2401_11594.sturmianUpperConfig φ 0` belongs to the Sturmian orbit closure
     `IsInSturmianHull φ` (hence avoids all forbidden patterns), yet is not of the half-open form
     `IsSturmianGeneratedBy φ` (`Papers.arxiv_2401_11594.not_isSturmianGeneratedBy_sturmianUpperConfig_zero`
     in `Papers/arxiv_2401_11594/Sturmian.lean`).
  2. Even for the full Sturmian subshift hull `IsInSturmianHull φ`, for every irrational
     $\varphi \in (1/2, 5/9)$ (non-vacuously inhabited by $\varphi = 1/2 + \sqrt{2}/40$,
     `Papers.arxiv_2401_11594.exists_irrational_mem_Ioo_half_five_ninths`) and every pair
     $(m, F')$ avoided by all Sturmian sequences generated by $\varphi$, the three-interval
     exchange configuration `Papers.arxiv_2401_11594.sturmianForbiddenCex φ` also avoids $m$
     consecutive $0$'s and two $1$'s at every distance in $F'$, yet does not lie in
     `IsInSturmianHull φ` or `IsSturmianGeneratedBy φ`
     (`Papers.arxiv_2401_11594.sturmianForbidden_converse_counterexample` in
     `Papers/arxiv_2401_11594/ErrataCounterexamples.lean`). (In [ahj, Theorem 4.1], additional
     short-range forbidden patterns beyond pairs of $1$'s and a single $0$-run length are needed
     for the converse.)
- **Impact on downstream results**: None. Proposition 5.4 (`main.tex:361–373`), Lemma 5.5
  (`main.tex:378–391`), and Theorem 5.6 (`main.tex:393–430`) rely only on the forward pattern
  avoidance direction (`IsInSturmianHull.avoids_maxZeroRun_and_forbiddenDistances` and
  `IsSturmianGeneratedBy.avoids_maxZeroRun_and_forbiddenDistances`) and the rotational
  characterization of `sturmianForbiddenDistances φ`, all of which are proved unconditionally in
  `Papers/arxiv_2401_11594/Sturmian.lean`.

## Source & Attribution

- **Title**: *On non-stability of one-dimensional non-periodic ground states*
- **Author(s)**: Damian Głodkowski, Jacek Miękisz
- **Copyright**: Copyright © 2024 Damian Głodkowski, Jacek Miękisz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11594 (`arXiv:2401.11594v1`); J. Stat. Phys. 192, 4 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
