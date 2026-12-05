# Characterization of Vector-Valued $L^1$-$L^p$ Multipliers for Weyl Transform

Lean 4 formalization of *Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl
transform* by Ritika Singhal and N. Shravan Kumar (`arXiv:2410.09462v1`).

## Overview & Scope

Let $G$ be a second-countable locally compact Hausdorff abelian group with Haar measure $\mu_G$,
Pontryagin dual $\widehat{G}$ endowed with its Plancherel dual Haar measure, and phase-space
measure $\mu_G \otimes \widehat{\mu}_G$ on $G \times \widehat{G}$. Let $A$ be a complex Banach
algebra (assumed commutative in Section 4).

This package formalizes all compiled definitions, lemmas, propositions, remarks, and theorems of
`CWM.tex` inside `namespace Papers.arxiv_2410_09462` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including:

- **Section 1**: Classical $L^1(G)$ Fourier multiplier theorem (Theorem 1.1).
- **Section 2**: Twisted translations $T^t$ and $L^t$, twisted convolution, Weyl transform
  properties (Theorem 2.1: Banach algebra structure on $L^1$ and $L^2$, Plancherel theorem,
  Riemann–Lebesgue lemma, Hausdorff–Young inequality), Lemma 2.2 (with sharp exponent range
  $1 \le p \le 2$ and a formalized counterexample for $p > 2$ logged in
  [Formalization Notes](#formalization-notes)), Lemma 2.3 (Arens product on $A^{**}$), Theorem 2.4
  (scalar $L^1$-$L^p$ Weyl multiplier characterization for $p = 1$, $1 < p < \infty$, and
  $1 < p \le 2$), Definition 2.5 (vector-valued Weyl multipliers), and Proposition 2.6.
- **Section 3**: The Banach algebra $M(G \times \widehat{G}; A)$ under twisted convolution and
  $L^1(G \times \widehat{G}; A)$ as a two-sided ideal (Lemma 3.1), Singer's isometric
  representation $M(G \times \widehat{G}; E^*) \simeq C_0(G \times \widehat{G}, E)^*$, and the
  characterization of $L^1(G \times \widehat{G}; A)$ Weyl multipliers (Theorem 3.2, both the
  general 4-way equivalence and the reflexive 6-way equivalence, with a concrete noncommutative
  reflexive non-vacuity witness on $G = \mathrm{Multiplicative}\,\mathbb{Z}$ and
  $A = \mathcal{B}(\mathbb{C}^2)$).
- **Section 4**: The isometric norming embedding
  $L^{p'}(G \times \widehat{G}; A^*) \hookrightarrow (L^p(G \times \widehat{G}; A))^*$
  (Proposition 4.1), the pairing $f \oplus g$ (Lemma 4.2), the action $\nu \divideontimes f$
  (Definition 4.3 and Remark 4.4), commutation with $\Lambda_a T^t_{(x, \chi)}$ (Proposition 4.5),
  and the characterization of $L^1(G \times \widehat{G}; A)$-$L^p(G \times \widehat{G}; A)$ Weyl
  multipliers for $1 < p < \infty$ (Theorem 4.6, with a concrete non-vacuity witness on
  $G = \mathbb{T}$ and $A = \mathbb{C}^2$).

## Formalization Notes

Source: Ritika Singhal and N. Shravan Kumar, *Characterization of vector-valued $L^1$-$L^p$
multipliers for Weyl transform*, `arXiv:2410.09462v1` (`CWM.tex`).

### 1. Domain of the $L^p$ Weyl Transform and Exponent Range in Lemma 2.2

- **Location in compiled source**: `CWM.tex`, lines 101 and 141–149
  (`arXiv:2410.09462v1`).
- **Stated claim**: Section 2 (`CWM.tex:101`) states that by density of compactly supported
  functions, the Weyl transform $W$ extends to a bounded operator from $L^p(G \times \widehat{G})$
  into $\mathcal{B}(L^2(G))$ for all $1 \le p < \infty$, and Lemma 2.2 (`CWM.tex:141–149`) states
  the intertwining identities $W(T^t_{(x, \chi)} f) = W(f)\rho(x, \chi)$ and
  $W(L^t_{(x, \chi)} f) = \rho(x, \chi) W(f)$ for $f \in L^p(G \times \widehat{G})$ with
  $1 \le p < \infty$.
- **Note**: On a non-compact locally compact abelian group $G$, the Weyl transform $W$ is
  not bounded from $L^p(G \times \widehat{G})$ to $\mathcal{B}(L^2(G))$ when $p > 2$, so it does
  not extend continuously from $C_c(G \times \widehat{G})$ (or $L^1 \cap L^p$) to
  $L^p(G \times \widehat{G})$ for $p > 2$. In particular, on $G = \mathbb{Z}$ (written
  multiplicatively as `Multiplicative ℤ`) with counting Haar measure and dual group
  $\widehat{G} \cong \mathbb{T}$ of finite dual Haar measure $c > 0$, the indicator function
  $f_N = \mathbf{1}_{\{1, \dots, N\} \times \widehat{G}}$ lies in $L^1 \cap L^p$ with
  $\|f_N\|_p = (N c)^{1/p}$, whereas $\|W(f_N)\|_{\mathcal{B}(L^2(G))} \ge c N^{1/2}$; for every
  $p > 2$ the ratio $\|W(f_N)\|_{\mathrm{op}} / \|f_N\|_p \ge c^{1 - 1/p} N^{1/2 - 1/p} \to \infty$
  as $N \to \infty$.
- **Formalized counterexample (standard Lean axioms)**:
  `Papers.arxiv_2410_09462.erratum_lemma_2_2_p_gt_two_counterexample` in
  `Papers/arxiv_2410_09462/WeylTransform.lean` proves that on $G = \mathrm{Multiplicative}\,\mathbb{Z}$
  with counting Haar measure, for every $p > 2$ and every $C \in \mathbb{R}$, there exists
  $f \in L^1(G \times \widehat{G}) \cap L^p(G \times \widehat{G})$ such that
  $C \|f\|_p < \|W(f)\|_{\mathcal{B}(L^2(G))}$.
- **Adjusted formulation and downstream impact**: Restricting the exponent range in the $L^p$ extension
  and Lemma 2.2 to $1 \le p \le 2$ (matching the range $1 \le p \le 2$ already used by the paper
  itself in Section 2, `CWM.tex:170`, and Theorem 2.4, `CWM.tex:191`) resolves the discrepancy
  completely. The amended Lemma 2.2 is proved in full for $p = 1$
  (`Papers.arxiv_2410_09462.lemma_2_2_twistedRightTranslate_L1`,
  `Papers.arxiv_2410_09462.lemma_2_2_twistedLeftTranslate_L1`) and for $1 < p \le 2$
  (`Papers.arxiv_2410_09462.lemma_2_2_twistedRightTranslate_Lp`,
  `Papers.arxiv_2410_09462.lemma_2_2_twistedLeftTranslate_Lp`). All downstream theorems
  (Theorem 2.4, Theorem 3.2, and Theorem 4.6) hold verbatim with no additional assumptions.

### 2. Second-Countability Hypothesis on the Locally Compact Abelian Group $G$

- **Location in compiled source**: `CWM.tex`, Sections 1–4 (all statements involving $G$:
  Theorems 1.1, 2.1, 2.4, 3.2, and 4.6; Lemmas 2.2, 3.1, and 4.2; Propositions 2.6, 4.1, and 4.5;
  Definition 2.5 and Remark 4.4).
- **Stated hypothesis vs. formalized hypothesis**: `CWM.tex` states these results for an arbitrary
  locally compact Hausdorff abelian group $G$. In this formalization, every declaration involving
  $G$ assumes `[SecondCountableTopology G]` in addition to local compactness and the Hausdorff
  property. (Lemma 2.3 concerns only the Banach algebra $A$ and requires no topological group
  hypothesis.)
- **Rationale and scope**: Assuming `[SecondCountableTopology G]` guarantees that $G$, its
  Pontryagin dual $\widehat{G}$, and the phase space $G \times \widehat{G}$ are second-countable
  locally compact Hausdorff spaces, ensuring $\sigma$-finiteness and regularity of Haar and product
  Haar measures, Borel measurability of products, Bochner Fubini–Tonelli arguments on
  $L^p(G \times \widehat{G}; A)$, and Singer's representation of $M(G \times \widehat{G}; E^*)$
  within Mathlib's measure-theory framework. This covers all standard separable locally compact
  abelian groups (such as $\mathbb{R}^n$, $\mathbb{Z}$, $\mathbb{T}$, and finite abelian groups),
  while narrowing the formalization from arbitrary (possibly non-second-countable) locally compact
  Hausdorff abelian groups to second-countable ones.

## Source & Attribution

- **Title**: *Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform*
- **Author(s)**: Ritika Singhal, N. Shravan Kumar
- **Copyright**: Copyright © 2024 Ritika Singhal, N. Shravan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09462 (`arXiv:2410.09462v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_09462.lean` | Umbrella module re-exporting all 12 submodules |
| `Papers/arxiv_2410_09462/Defs.lean` | Phase-space measure, approximate identities, reflexivity, twisted translations $T^t$/$L^t$, multiplication operators $M_a$/$\Lambda_a$, elementary tensors, Definition 2.5 (`IsWeylMultiplier`) |
| `Papers/arxiv_2410_09462/TwistedConvolution.lean` | Twisted convolution on $L^1$ and $L^p$, Young's inequality, associativity, Proposition 2.6, multiplier commutation |
| `Papers/arxiv_2410_09462/ApproxIdentity.lean` | Bounded approximate identity for $L^1(G \times \widehat{G}; A)$ under twisted convolution |
| `Papers/arxiv_2410_09462/VectorMeasuresBase.lean` | Lemma 2.3 (Arens product on $A^{**}$), `PhaseVectorMeasure`, Singer representation $M(G \times \widehat{G}; E^*) \simeq C_0(G \times \widehat{G}, E)^*$ |
| `Papers/arxiv_2410_09462/VectorMeasuresAlgebra.lean` | Twisted convolution Banach algebra structure on $M(G \times \widehat{G}; A)$ (Lemma 3.1) |
| `Papers/arxiv_2410_09462/VectorMeasures.lean` | $L^1(G \times \widehat{G}; A)$ as a two-sided ideal in $M(G \times \widehat{G}; A)$ (Lemma 3.1), bidual measure embedding and $C_0$ pairing |
| `Papers/arxiv_2410_09462/WeylTransformModels.lean` | Schrödinger projective representation $\rho$, Heisenberg multiplier / irreducibility / square-integrability, scalar $L^1$ Weyl transform, Lemma 2.2 for $p = 1$, vector Schrödinger action |
| `Papers/arxiv_2410_09462/WeylTransform.lean` | Theorem 2.1 (Banach algebra, Plancherel, Riemann–Lebesgue, Hausdorff–Young), Lemma 2.2 for $1 < p \le 2$, $p > 2$ counterexample (see [Formalization Notes](#formalization-notes)), vector-valued and measure Weyl transforms |
| `Papers/arxiv_2410_09462/L1Multipliers.lean` | Theorem 3.2 (Main Theorem 1: general and reflexive cases) and noncommutative reflexive non-vacuity witness |
| `Papers/arxiv_2410_09462/ScalarFourierMultipliers.lean` | Classical $L^1(G)$ Fourier transform, Fourier–Stieltjes transform, and Theorem 1.1 |
| `Papers/arxiv_2410_09462/ScalarWeylMultipliers.lean` | Theorem 2.4 for $p = 1$, $1 < p < \infty$, and $1 < p \le 2$ |
| `Papers/arxiv_2410_09462/LpMultipliers.lean` | Proposition 4.1, Lemma 4.2 (`oplusOp`), Definition 4.3 (`divideontimesOp`), Remark 4.4, Proposition 4.5, Theorem 4.6 (Main Theorem 2), and non-vacuity witness |

## Results Inventory

| Paper item (`CWM.tex`) | Lean declaration(s) in `Papers.arxiv_2410_09462` |
|:--- |:--- |
| Theorem 1.1 (L69–77) | `theorem_1_1_FMT` |
| Theorem 2.1 (L119–125) | `theorem_2_1_banachAlgebra_L1`, `theorem_2_1_banachAlgebra_L2`, `theorem_2_1_plancherel`, `theorem_2_1_riemannLebesgue`, `theorem_2_1_hausdorffYoung` |
| Lemma 2.2 (L141–162; see [Formalization Notes](#formalization-notes)) | `lemma_2_2_twistedRightTranslate_L1`, `lemma_2_2_twistedLeftTranslate_L1`, `lemma_2_2_twistedRightTranslate_Lp`, `lemma_2_2_twistedLeftTranslate_Lp`, `erratum_lemma_2_2_p_gt_two_counterexample` |
| Lemma 2.3 (Arens, L174–182) | `arensDualAction_apply`, `arensBidualAction_apply`, `lemma_2_3_arens_mul_apply` |
| Theorem 2.4 (L186–197) | `theorem_2_4_Weyl_m_L1`, `theorem_2_4_Weyl_m_Lp`, `theorem_2_4_Weyl_m_Lp_le_two` |
| Definition 2.5 (L199–206) | `IsWeylMultiplier`, `isWeylMultiplier_iff` |
| Proposition 2.6 (L208–223) | `prop_2_6_twistedRightTranslate_twistedConv` |
| Lemma 3.1 (L235–241) | `PhaseVectorMeasure` (`NonUnitalNormedRing`, `CompleteSpace`), `integral_measureTwistedConv_scalar`, `lemma_3_1_L1_is_ideal` |
| Theorem 3.2 (L248–336) | `theorem_3_2_main`, `theorem_3_2_main_reflexive`, `theorem_3_2_nonvacuous_witness` |
| Proposition 4.1 (L347–349) | `lpDualPairing`, `prop_4_1_dual` |
| Lemma 4.2 (L363–377) | `oplusOp`, `norm_oplusOp_le`, `coeFn_oplusOp` |
| Definition 4.3 (L378–381) | `divideontimesOp`, `divideontimesOp_apply` |
| Remark 4.4 (L382–384) | `remark_4_4_reason` |
| Proposition 4.5 (L387–426) | `prop_4_5_weylMultiplier_iff` |
| Theorem 4.6 (L428–510) | `theorem_4_6_main`, `theorem_4_6_nonvacuous_witness` |
