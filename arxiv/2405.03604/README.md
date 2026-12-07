# Formalization of *MV-frames* (`arXiv:2405.03604`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Jean B. Nganou, *"MV-frames"* (`arXiv:2405.03604`, submitted `2024-05-06`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2405_03604`.

## Formalization Notes

The notes below record factual discrepancies, edge-case conditions on infinite products, and proof-step gaps observed while formalizing Jean B. Nganou, *"MV-frames"* (`arXiv:2405.03604`, submitted `2024-05-06`, compiled source `main.tex`, lines 1–424 up to `\end{document}`, excluding `%`-commented blocks). Every discrepancy below is accompanied by a compiling Lean 4 counterexample or proof in `Papers.arxiv_2405_03604`.

---

### 1. Maximal Compact Elements vs. Compact Boolean Elements (Remark 2.11 & Proposition 2.12)

- **Compiled source**:
  - Definition 2.7 (`main.tex`, lines 127–129) defines an element $a \in \mathfrak{k}(L)$ of an algebraic frame $L$ to be *maximal compact* if it is maximal in $(\mathfrak{k}(L), \le)$.
  - Remark 2.11 (lines 172–174) states that the maximal compact elements of $A = \prod_{x \in X} \text{Ł}_{n_x}$ are the characteristic functions $\chi_F$ of finite subsets $F \subseteq X$ (with a typographical slip writing "maximal elements of $\prod_{x \in X} \text{Ł}_{n_x}$").
  - Proposition 2.12 (lines 175–187) characterizes coherent MV-homomorphisms between algebraic MV-frames as complete (or continuous) MV-homomorphisms preserving maximal compact elements. (In addition, two list items on lines 179–180 are both numbered `(ii).`, and line 186 writes `y \in y` in place of `y \in Y`.)
- **Note**:
  When $X$ is infinite, $\mathfrak{k}(\prod_{x \in X} \text{Ł}_{n_x}) = \bigoplus_{x \in X} \text{Ł}_{n_x}$ has **no** maximal elements at all: for any finitely supported element $\alpha$, one can choose $x_0 \in X$ outside its finite support and modify $\alpha(x_0) = 0$ to $1$, yielding a strictly larger compact element. Consequently, preservation of literal maximal compact elements holds vacuously for every morphism out of an infinite product and does not imply coherence. When $X$ is finite, there is a unique maximal compact element, namely $\chi_X = 1$.
- **Lean formalization and counterexamples**:
  - Literal maximal compact non-existence for infinite $X$: `not_exists_isMaximalCompact_of_infinite` and `not_exists_isMaximalCompact_nat_bool` (`Papers/arxiv_2405_03604/Coherent.lean`).
  - Finite-index unique maximal compact element: `isMaximalCompact_pi_finLukChain_iff_of_finite`.
  - Separation witness on $\text{Ł}_3^\mathbb{N}$: `vacuousMaxCompactHom` (sending $f \mapsto (\_ \mapsto f(0))$) is a complete and continuous MV-homomorphism that vacuously preserves `IsMaximalCompact`, yet maps the compact single-coordinate element $\chi_{\{0\}}$ to the constant top element (which is not compact), so it is not coherent (`not_isCoherentMVHom_of_vacuous_isMaximalCompact_witness`).
  - Intended class and characterization: replacing "maximal compact" with **compact Boolean elements** $\mathfrak{k}(A) \cap B(A)$ (`IsBooleanCompact`) recovers $\{\chi_F \mid F \subseteq X \text{ finite}\}$ (`isBooleanCompact_pi_finLukChain_iff`) and yields the exact equivalence of Proposition 2.12 (`isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact` and `isCoherentMVHom_tfae_pi_finLukChain`).

---

### 2. Radical Formula Typo and Ring-Unit Scope (Section 3, Proposition 3.6)

- **Compiled source**:
  - Introductory prose (`main.tex`, line 238) opens with "the ideals of a commutative unitary ring form a frame" before recalling Belluce and Di Nola's `[BD, Thm. 7.7]` theorem that Łukasiewicz rings are isomorphic to direct sums of commutative unitary Artinian chain rings.
  - Proposition 3.6(iii) (lines 254–285) defines $\sqrt{I} := \bigcap \{P \in \operatorname{Spec}(R) : I \subseteq P\}$, and its proof writes on line 262:
    $$\sqrt{f} = \bigvee\{\alpha \in A : \alpha \text{ co-atom and } f \le \alpha\}$$
    while Case 2 (line 275) writes $\alpha_t \in \mathfrak{k}(A)$ and $\alpha_t \le f$ for all $t \in X$ immediately after defining $\alpha_s$ for $s \in S = \{x \in X : f(x) = 1\}$.
- **Formalization notes**:
  - On line 262, $\bigvee$ is a typographical slip for $\bigwedge$; both the statement (line 255) and the coordinatewise formula (lines 266–270) use the infimum/meet over coatoms above $f$. Our formalization proves the exact infimum identity `piRadicalFormula_eq_sInf_coatom`, handles Case 2 using $s \in S$, and establishes `isInductiveNucleus_radicalNucleus` cleanly.
  - Because an arbitrary direct sum $\bigoplus_{x \in X} R_x$ of unitary Artinian chain rings is locally unital by idempotents rather than globally unital when $X$ is infinite (by Corollary 2.10, a unital Łukasiewicz ring has compact top ideal and thus finite $X$), `IsLukasiewiczRing` is formalized over `[NonUnitalCommRing R]` with local idempotent units (`exists_idempotent_mul`).

---

### 3. Non-Divisible $\ell u$-Groups in the Proofs of Propositions 4.1(2) and 4.2(2)

- **Compiled source**:
  - In the proof of Proposition 4.1(2) (`main.tex`, line 350), for a bounded subset $(g_x)_{x \in X} \subseteq G^+$ with least integer $N \ge 1$ satisfying $g_x \le Nu$, the text sets $b_x := \bigvee \{a \in [0, u] : Na \le g_x\}$ and $b := \bigvee_{x \in X} b_x$, citing `[Wright, Lem. 2]` to conclude that $Nb$ is the least upper bound of $(g_x)_{x \in X}$. Proposition 4.2(2) (lines 362–370) relies on the same identity $\bigvee_x g_x = N \bigvee_x b_x$.
  - Separately, lines 336 and 355 refer to morphisms in $\mathbf{MV}\text{-}\mathbf{Frm}$ as "frame homomorphisms", whereas line 63, Proposition 4.2(1), and Theorem 4.3 use MV-homomorphisms preserving arbitrary joins (`MVFrameHom`).
- **Discrepancy and counterexample**:
  In a general (non-divisible) conditionally complete abelian $\ell u$-group, the intermediate formula $N \bigvee_x b_x = \bigvee_x g_x$ does not hold. In $\langle \mathbb{Z}, 2 \rangle$ with $S = \{1, 3\}$, the least integer $N \ge 1$ with $S \subseteq [0, N u]$ is $N = 2$, and
  $$b_1 = \bigvee\{a \in [0, 2] : 2a \le 1\} = 0, \qquad b_3 = \bigvee\{a \in [0, 2] : 2a \le 3\} = 1,$$
  so $N(b_1 \vee b_3) = 2 \cdot 1 = 2 \ne 3 = \bigvee S$ (`wright_divisibility_step_counterexample_int` in `Papers/arxiv_2405_03604/LUFrameEquiv.lean`).
- **Lean formalization**:
  Both Proposition 4.1(2) (`exists_isLUB_of_completeLattice_icc`, `conditionallyCompleteLattice_of_completeLattice_icc`, `phiObj`) and Proposition 4.2(2) (`map_sSup_of_map_sSup_icc`, `phiMap`) are true unconditionally for all abelian $\ell u$-groups and are proved directly without divisibility by decomposing elements of $[0, (N + 1)u]$ via $x = (x \wedge u) + (x - u)^+$ into $[0, u]$ and $[0, Nu]$ and translating arbitrary bounded nonempty sets by a member $s_0 \in S$. Morphisms in $\mathbf{MV}\text{-}\mathbf{Frm}$ are formalized as `MVFrameHom` (complete MV-homomorphisms).

---

### 4. Algebraic $\ell u$-Frames on Infinite Index Sets (Definition 4.4 & Theorem 4.5)

- **Compiled source**:
  - Definition 4.4 (`main.tex`, lines 379–385) defines $g \in G$ to be compact if $|g| \wedge u \in \mathfrak{k}(\Gamma(G, u))$ and defines $\langle G, u \rangle$ to be algebraic if every $g \in G$ satisfies $g = \bigvee \{a \in \mathfrak{k}(G, u) : a \le g\}$.
  - Theorem 4.5 (lines 393–398) asserts that algebraic $\ell u$-frames are up to isomorphism of the form $\langle \mathbb{Z}^X, \mathbf{n} \rangle$ for some set $X$ and sequence $\mathbf{n}$ of positive integers. Its proof first shows that $\Gamma(G, u)$ is algebraic by claiming $a \le |a| \wedge u$ with $|a| \wedge u \in \mathfrak{k}(\Gamma(G, u))$ and $|a| \wedge u \le x$ for any $x \in [0, u]$ and $a \in \mathfrak{k}(G, u)$ with $a \le x$.
- **Discrepancies**:
  1. **Strong unit on infinite products**: When $X$ is infinite, a family $\mathbf{n} \in (\mathbb{Z}_{>0})^X$ is not a strong order unit of the full Cartesian product $\mathbb{Z}^X$ (`not_isStrongOrderUnit_intPi_nat`, `not_isStrongOrderUnit_intPi_of_infinite` in `Papers/arxiv_2405_03604/LUFrameAlgebraic.lean`). The Chang–Mundici functor $\Phi$ maps $\prod_{x \in X} \text{Ł}_{n_x}$ to the bounded-multiple subgroup `boundedIntPiLUFrame n` ($\{g \in \mathbb{Z}^X \mid \exists m \in \mathbb{N}, |g| \le m \mathbf{n}\}$).
  2. **Failure of literal `IsAlgebraicLU` below $-u$ on infinite bounded products**: When $X$ is infinite, `isCompactLU_boundedIntPiLUFrame_iff` shows that $\mathfrak{k}(\text{boundedIntPiLUFrame } n)$ consists of the finite-support elements $\bigoplus_{x \in X} \mathbb{Z}$. For $g = -u$, any finite-support $a$ vanishes at some $x_0 \in X$, forcing $a(x_0) = 0 > -u(x_0)$, so $\{a \in \mathfrak{k}(G, u) \mid a \le -u\} = \emptyset$ (`not_isAlgebraicLU_boundedIntPiLUFrame_nat`, `not_isAlgebraicLU_boundedIntPiLUFrame_of_infinite`). Thus literal `IsAlgebraicLU` characterizes precisely the **finite** products $\langle \mathbb{Z}^X, \mathbf{n}\rangle$ (`isAlgebraicLU_iff_exists_finite_intPiIso`), whereas restricting the join-generation condition to $G^+$ (`IsPosAlgebraicLU`, matching the algebraicity of $\Gamma(G, u)$) characterizes `boundedIntPiLUFrame n` for arbitrary sets $X$ (`isPosAlgebraicLU_iff_exists_boundedIntPiIso`, `isPosAlgebraicLU_iff_isCompactlyGenerated_gammaObj`).
  3. **Truncation step in the proof**: In the proof of Theorem 4.5, $a \le x \in [0, u]$ does not imply $|a| \wedge u \le x$ when $a$ has negative coordinates: in $(\mathbb{Z}, 1)$, $a = -1 \le 0$ is compact, yet $|-1| \wedge 1 = 1 \not\le 0$ (`algebraic_luFrame_separation_witnesses`). Replacing $|a| \wedge u$ by the positive-part truncation $a^+ \wedge u = (a \vee 0) \wedge u$ preserves compactness in $[0, u]$ (`isCompactElement_posPart_inf_unit`) and satisfies $a \le a^+ \wedge u \le x$ whenever $a \le x$ and $0 \le x$, proving `isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU`.

## Source & Attribution

- **Title**: *MV-frames*
- **Author(s)**: Jean B. Nganou
- **Copyright**: Copyright © 2024 Jean B. Nganou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03604 (`arXiv:2405.03604v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source version**: Formalized from `main.tex` (`arXiv:2405.03604`, `2024-05-06`, lines 1–424 up to `\end{document}`, excluding `%`-commented blocks).
- **Refinements in infinite-product statements**: Where compiled statements in Remark 2.11 / Proposition 2.12 (maximal compact elements) and Definition 4.4(2) / Theorem 4.5 (full Cartesian products and negative elements in algebraic $\ell u$-frames) fail literally on infinite index sets, both the exact counterexamples to the literal statements and the refined formulations (`IsBooleanCompact`, `boundedIntPiLUFrame`, `IsPosAlgebraicLU`, and finite-index `IsAlgebraicLU`) are proved; see `## Formalization Notes`.

## Module Architecture

| Module | Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2405_03604`](Papers/arxiv_2405_03604/) | Public re-export | Re-exports all paper modules below |
| [`Defs.lean`](Papers/arxiv_2405_03604/Defs.lean) | Sections 1–4 definitions | `FinLukChain`, `FinSupportPi`, `piCharFun`, `HasFIP`, `IsMaximalCompact`, `IsBooleanCompact`, `IsCompleteMVHom`, `IsCoherentMVHom`, `IsInductiveClosure`, `IsMVTypeNucleus`, `IsInductiveNucleus`, `IsLukasiewiczRing`, `MVFrameObj`, `MVFrameHom`, `LUFrame`, `LUFrameHom`, `IsCompactLU`, `IsAlgebraicLU`, `IsPosAlgebraicLU` |
| [`Coherent.lean`](Papers/arxiv_2405_03604/Coherent.lean) | Section 2 | Algebraic, regular, and coherent MV-frames; Boolean-compact characterization of coherent morphisms; Examples 2.13–2.14 |
| [`Nucleus.lean`](Papers/arxiv_2405_03604/Nucleus.lean) | Section 3 | Closure operators and nuclei; `oddTopNucleus`, `ceilNucleus`, `ex35Nucleus`; Łukasiewicz ring ideal MV-frames and `radicalNucleus`; algebraic sub-MV-frames |
| [`LUFrameEquiv.lean`](Papers/arxiv_2405_03604/LUFrameEquiv.lean) | Section 4.1–4.3 | Infinite distributivity and interval topology in abelian $\ell$-groups; $\Gamma$ and $\Phi$ on frames and morphisms; `equivalenceLUFrameMVFrame` |
| [`LUFrameAlgebraic.lean`](Papers/arxiv_2405_03604/LUFrameAlgebraic.lean) | Section 4.4 | Compactness in `boundedIntPiLUFrame` and `intPiLUFrame`; unit-interval algebraicity; sharp characterizations `IsPosAlgebraicLU` and `IsAlgebraicLU` |

Supporting paper-independent library modules built or reused include `PaperLib.Algebra.MVAlgebra.Complete` (complete MV-algebras, infinite distributivity, Boolean skeleton, atomistic decomposition, and complete MV-chain dichotomy), `PaperLib.Order.Frame.{Regular,Nucleus}`, `PaperLib.Algebra.Order.LatticeGroup.Product`, `PaperLib.Algebra.PseudoMVAlgebra.Representation.{UniversalGroup,Equivalence,Reflection}`, and `PaperLib.Topology.Order.IntervalTopology`.

## Theorem Mapping

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Sec. 1, `[CDM, Lem. 6.6.4]` | `MVAlgebra.IsMVFrame.inf_sSup_eq`, `MVAlgebra.IsMVFrame.sup_sInf_eq` |
| Sec. 1, Frame / FIP / Coherent / Regular | `canonicalMVFrame`, `HasFIP`, `Order.IsCoherentFrame`, `Order.IsRegularFrame`, `IsCompleteMVHom`, `IsCoherentMVHom` |
| Sec. 2, (P.1)–(P.4) | `MVAlgebra.IsMVFrame.isBoolean_pseudocompl`, `le_pseudocompl_pseudocompl`, `pseudocompl_pseudocompl_mono`, `pseudocompl_pseudocompl_of_isBoolean` |
| Lemma 2.1 | `isCompactElement_pseudocompl_pseudocompl_booleanSkeleton` |
| Proposition 2.2 | `isCompactlyGenerated_booleanSkeleton` |
| Corollary 2.3 | `isAtomistic_booleanSkeleton_of_isCompactlyGenerated`, `exists_mvEquiv_pi_finLukChain_or_unitInterval_of_isCompactlyGenerated` |
| Proposition 2.4 | `isCompactElement_prod_pi_finLukChain_unitInterval_iff`, `isCompactElement_pi_finLukChain_iff`, `isCompactElement_pi_unitInterval_iff` |
| Corollary 2.5 | `setOf_isCompactElement_pi_unitInterval`, `setOf_isCompactElement_pi_finLukChain` |
| Corollary 2.6 | `hasFIP_pi_finLukChain`, `hasFIP_prod_pi_finLukChain_unitInterval` |
| Definition 2.7 | `IsMaximalCompact` |
| Theorem 2.8 | `isCompactlyGenerated_pi_finLukChain`, `exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated`, `isCompactlyGenerated_iff_exists_mvEquiv_pi_finLukChain` |
| Corollary 2.9 | `isRegularFrame_pi_finLukChain_iff`, `isRegularFrame_iff_exists_mvEquiv_powerset` |
| Corollary 2.10 | `finite_of_isCoherentFrame`, `isCoherentFrame_of_finite`, `isCoherentFrame_of_finite_mvFrame`, `isCoherentFrame_iff_finite` |
| Remark 2.11 | `isBooleanCompact_pi_finLukChain_iff`, `isMaximalCompact_pi_finLukChain_iff_of_finite`, `not_exists_isMaximalCompact_of_infinite` (see `## Formalization Notes`) |
| Proposition 2.12 | `isCompleteMVHom_iff_map_sSup`, `isCompleteMVHom_iff_continuous_discretePi`, `isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact`, `isCoherentMVHom_tfae_pi_finLukChain`, `not_isCoherentMVHom_of_vacuous_isMaximalCompact_witness` |
| Example 2.13 | `ex213_diagHom`, `isCompleteMVHom_ex213_diagHom`, `not_isCompactElement_ex213_diagHom_half`, `not_isCoherentMVHom_ex213_diagHom` |
| Example 2.14 | `ex214_embedHom`, `continuous_ex214_embedHom`, `isCompleteMVHom_ex214_embedHom`, `isCoherentMVHom_ex214_embedHom` |
| Definition 3.1 (d1–d4) | `fixedSet`, `Nucleus`, `Nucleus.IsDense`, `IsInductiveClosure`, `IsInductiveNucleus`, `range_eq_fixedSet`, `isDense_iff_bot_mem_fixedSet` |
| Example 3.2 (1)–(4) | `idClosureOperator`, `topClosureOperator`, `doublePseudocomplNucleus`, `isDense_doublePseudocomplNucleus`, `fixedSet_doublePseudocomplNucleus`, `maxConstNucleus`, `fixedSet_maxConstNucleus`, `oddTopNucleus`, `fixedSet_oddTopNucleus`, `isInductiveNucleus_oddTopNucleus`, `not_isMVTypeNucleus_oddTopNucleus` |
| Definition 3.3 & Remark | `IsMVTypeNucleus`, `isDense_of_isMVTypeNucleus`, `mvSubalgebraOfIsMVType`, `isMVTypeNucleus_iff_exists_mvSubalgebra` |
| Example 3.4 | `ceilNucleus`, `isDense_ceilNucleus`, `fixedSet_ceilNucleus`, `isMVTypeNucleus_ceilNucleus`, `not_isInductiveNucleus_ceilNucleus`, `exists_ceilNucleus_mvNeg_ne` |
| Example 3.5 | `ex35ChainNucleus`, `ex35Nucleus`, `isInductiveNucleus_ex35Nucleus`, `isMVTypeNucleus_ex35Nucleus`, `ex35FixedMVEquiv` |
| Sec. 3, Łukasiewicz rings & `Id(R)` | `IsLukasiewiczRing`, `instMVAlgebraTwoSidedIdeal`, `instIsMVFrameTwoSidedIdeal`, `twoSidedIdeal_mvMul_eq_idealMul`, `isCompactlyGenerated_twoSidedIdeal`, `exists_mvEquiv_pi_finLukChain_twoSidedIdeal` |
| Proposition 3.6 | `idealRadical`, `radicalClosureOperator`, `radicalNucleus`, `isInductiveNucleus_radicalNucleus`, `isDense_radicalNucleus_iff`, `image_fixedSet_radicalNucleus_eq`, `isMVTypeNucleus_radicalNucleus_iff`, `instIsLukasiewiczRingZMod2`, `isDense_radicalNucleus_zmod2`, `instIsLukasiewiczRingZMod4`, `not_isDense_radicalNucleus_zmod4` |
| Proposition 3.7 & Remark | `isCompleteSubalgebra_mvSubalgebraOfIsMVType`, `coe_sSup_mvSubalgebraOfIsMVType`, `image_isCompactElement_mvSubalgebraOfIsMVType`, `isCompactlyGenerated_mvSubalgebraOfIsMVType` |
| Sec. 4, `[LJMW, F.3]` & Interval topology | `inf_sSup_eq_of_conditionallyComplete`, `sup_sInf_eq_of_conditionallyComplete`, `LUFrame.inf_sSup_eq`, `LUFrame.sup_sInf_eq`, `interval_eq_generateFrom_rays`, `addRightHomeomorphWithInterval` |
| Proposition 4.1 | `gammaObj`, `coe_sSup_icc_of_nonempty`, `coe_sInf_icc_of_nonempty`, `conditionallyCompleteLattice_of_completeLattice_icc`, `phiObj`, `mvEquivGammaPhi`, `wright_divisibility_step_counterexample_int` |
| Proposition 4.2 | `gammaMap`, `map_sSup_of_map_sSup_icc`, `phiMap` |
| Theorem 4.3 | `instCategoryMVFrameObj`, `instCategoryLUFrame`, `gammaFunctor`, `phiFunctor`, `unitIso`, `counitIso`, `equivalenceLUFrameMVFrame`, `equivalenceMVFrameLUFrame`, `nonempty_luFrame_and_mvFrameObj` |
| Definition 4.4 (1)–(2) | `IsCompactLU`, `IsAlgebraicLU`, `IsPosAlgebraicLU` |
| Theorem 4.5 | `boundedIntPiLUFrame`, `intPiLUFrame`, `isCompactLU_boundedIntPiLUFrame_iff`, `isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU`, `isPosAlgebraicLU_iff_exists_boundedIntPiIso`, `isPosAlgebraicLU_iff_isCompactlyGenerated_gammaObj`, `isAlgebraicLU_iff_exists_finite_intPiIso`, `not_isStrongOrderUnit_intPi_of_infinite`, `not_isAlgebraicLU_boundedIntPiLUFrame_of_infinite`, `algebraic_luFrame_separation_witnesses` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2405_03604
```
