# Remarks Regarding Some Special Matrices (`arXiv:2411.03856v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Cristina Flaut and Andreea Baias
- **Title**: *Remarks regarding some special matrices*
- **Source version**: `arXiv:2411.03856v1` (https://arxiv.org/abs/2411.03856)
- **Namespace**: `Papers.arxiv_2411_03856`

## Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2411.03856v1` under
standard Lean axioms. Every definition, multiplication table, algebraic identity, matrix
representation, numbered proposition, remark, and worked example in the paper is formalized on
canonical shared algebraic carriers:

- Generalized quaternion algebras $\mathbb{H}(a,b) = (\frac{a,b}{K})$ are represented on Mathlib's
  `ℍ[K,a,0,b]` (`QuaternionAlgebra K a 0 b`), with reduced trace
  `QuaternionAlgebra.reducedTrace a 0 b`, norm form `QuaternionAlgebra.normForm a 0 b`, and
  canonical basis `QuaternionAlgebra.basisOneIJK a 0 b`.
- Generalized octonion algebras $\mathbb{O}(a,b,c)$ are represented on the parameterized
  Cayley–Dickson double `GenOctonion K a b c` (`TauCeti.CayleyDickson.Double K ℍ[K,a,0,b] c`),
  canonically isomorphic to the 3-step Cayley–Dickson tower
  `TauCeti.CayleyDickson.Tower K 3 ![a, b, c]` via `genOctonionEquivTower`.
- Nonassociative powers in $\mathbb{O}(a,b,c)$ use the canonical power `unitalMulPow` from
  `PaperLib.Algebra.NonAssoc.PowerAssociative.Basic`.

## Module Map

| File | Paper Coverage | Main Declarations (`namespace Papers.arxiv_2411_03856`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2411_03856/Defs.lean) | Section 2 (`main.tex:79-330`, `main.tex:403-412`): Generalized quaternion and octonion algebras, multiplication tables, Equations (1)–(4), Definition 4 | `quatF1`, `quatF2`, `quatF3`, `quat_eq_coords`, `quat_basis_mul_table`, `quatTrace`, `quatNorm`, `quat_add_and_mul_star`, `quat_sq_sub_trace_smul_add_norm`, `IsQuatDivisionAlgebra`, `IsQuatSplitAlgebra`, `isQuatDivisionAlgebra_real_neg_one`, `isQuatSplitAlgebra_real_neg_one_one`, `GenOctonion`, `genOctonionEquivTower`, `octCoordEquiv`, `octBasisVec`, `oct_basis_mul_table`, `oct_not_comm_real_neg_one`, `oct_not_assoc_real_neg_one`, `octTrace`, `octNorm`, `octNorm_eq_coords`, `oct_add_and_mul_star`, `oct_sq_sub_trace_smul_add_norm`, `oct_isAlternative_flexible_powerAssociative`, `octNorm_mul`, `octNorm_unitalMulPow`, `IsOctDivisionAlgebra`, `IsOctSplitAlgebra`, `isOctDivisionAlgebra_real_neg_one`, `isOctSplitAlgebra_real_neg_one_neg_one_one`, `diagE4`, `quatLeftRepr`, `quatRightRepr`, `octLeftRepr`, `octRightRepr`, `quatLeftRepr_eq_leftMulMatrix`, `quatCoordEquiv`, `quatCoordEquiv_mul_eq_quatRightRepr_mulVec`, `octCoordEquiv_mul_eq_octLeftRepr_mulVec`, `octCoordEquiv_mul_eq_octRightRepr_mulVec`, `IsNilpotentWithIndex`, `IsWeakKPotent`, `IsKPotent`, `IsKPotent.unique`, `IsNilpotentWithIndex.unique`, `isKPotent_two_iff`, `isKPotent_three_iff` |
| [`MatrixRepresentations.lean`](Papers/arxiv_2411_03856/MatrixRepresentations.lean) | Section 2 (`main.tex:255-356`): Block decompositions of $\Phi$ and $\Psi$, Proposition 1 (parts i–vi) | `octLeftRepr_def`, `octRightRepr_def`, `octLeftRepr_block`, `octLeftRepr_block_neg_one`, `octLeftRepr_block_neg_one_counterexample`, `octRightRepr_block`, `octRightRepr_block_neg_one`, `octRightRepr_block_literal_counterexample`, `quatLeftRepr_add`, `quatRightRepr_add`, `quatLeftRepr_mul`, `quatRightRepr_mul`, `quatRightRepr_mul_eq_mul_of_comm`, `quatLeftRepr_pow`, `quatRightRepr_pow`, `prop1_ii_rho_not_mul_hom`, `quatLeftRepr_smul`, `quatRightRepr_smul`, `quatLeftRepr_one`, `quatRightRepr_one`, `quatLeftRepr_star_neg_one`, `quatRightRepr_star_neg_one`, `quatMetricDiag`, `quatMetricDiag_mul_quatLeftRepr_star`, `quatMetricDiag_mul_quatRightRepr_star`, `prop1_iv_transpose_counterexample_split`, `prop1_iv_transpose_counterexample_division`, `quatLeftRepr_mul_star`, `quatRightRepr_mul_star`, `quatLeftRepr_mul_inv_norm_smul_star`, `quatRightRepr_mul_inv_norm_smul_star`, `quatLeftRepr_inv`, `quatRightRepr_inv`, `quatLeftRepr_inv_real`, `quatRightRepr_inv_real`, `quatLeftRepr_inj`, `quatRightRepr_inj` |
| [`OctonionRepresentations.lean`](Papers/arxiv_2411_03856/OctonionRepresentations.lean) | Section 2 (`main.tex:353-399`, `main.tex:414-418`): Proposition 2, Proposition 1 v) for $\Phi,\Psi$, Proposition 3, Remark 5 | `octLeftRepr_add`, `octRightRepr_add`, `octLeftRepr_sq`, `octRightRepr_sq`, `octLeftRepr_mul_self_right`, `octRightRepr_mul_self_right`, `octLeftRepr_smul`, `octRightRepr_smul`, `octLeftRepr_one`, `octRightRepr_one`, `octLeftRepr_star_neg_one`, `octRightRepr_star_neg_one`, `octMetricDiag`, `octMetricDiag_mul_octLeftRepr_star`, `octMetricDiag_mul_octRightRepr_star`, `octLeftRepr_mul_star`, `octLeftRepr_star_mul`, `octRightRepr_mul_star`, `octRightRepr_star_mul`, `octLeftRepr_mul_inv_norm_smul_star`, `octRightRepr_mul_inv_norm_smul_star`, `octLeftRepr_inv`, `octRightRepr_inv`, `octLeftRepr_inj`, `octRightRepr_inj`, `octLeftRepr_unitalMulPow`, `octRightRepr_unitalMulPow`, `isKPotent_quatLeftRepr_iff`, `isKPotent_quatRightRepr_iff`, `isKPotent_octLeftRepr_iff`, `isKPotent_octRightRepr_iff`, `isNilpotentWithIndex_quatLeftRepr_iff`, `isNilpotentWithIndex_quatRightRepr_iff`, `isNilpotentWithIndex_octLeftRepr_iff`, `isNilpotentWithIndex_octRightRepr_iff` |
| [`FiniteFieldExamples.lean`](Papers/arxiv_2411_03856/FiniteFieldExamples.lean) | Section 2 (`main.tex:420-480`): Example 6 over $\mathbb{Z}_5$ and $\mathbb{Z}_{13}$ | `example6_i_gamma`, `example6_i_x`, `example6_i_norm_x_eq_three`, `example6_i_claims`, `example6_ii_x`, `example6_ii_claims` |
| [`RealKPotent.lean`](Papers/arxiv_2411_03856/RealKPotent.lean) | Section 3 (`main.tex:482-525`, `main.tex:596-604`): Division reduction (Equation (5)), polar decomposition, De Moivre's formula, polar classification, Remark 8 | `quatNorm_mul`, `quatNorm_pow`, `real_quatNorm_neg_one_pos`, `real_octNorm_neg_one_pos`, `real_quat_kPotent_pow_pred_eq_one_and_norm_eq_one`, `real_oct_kPotent_pow_pred_eq_one_and_norm_eq_one`, `quatPurePart`, `octPurePart`, `quat_pureUnit_sq_eq_neg_one`, `quat_polar_decomp`, `oct_polar_decomp`, `quat_deMoivre`, `oct_deMoivre`, `quat_cos_sin_two_pi_mul_div_pow_pred`, `quat_cos_sin_two_pi_div_pow_pred`, `quat_cos_sin_two_pi_div_isKPotent`, `oct_cos_sin_two_pi_div_pow_pred`, `oct_cos_sin_two_pi_div_isKPotent`, `real_quat_pow_eq_one_polar_classification`, `sec3_pow_pred_form_counterexample`, `quat_pow_of_norm_eq_zero`, `oct_pow_of_norm_eq_zero`, `quat_isKPotent_two_of_norm_zero_trace_one`, `quat_isKPotent_three_of_norm_zero_trace_neg_one`, `remark8_real_quat_kPotent_of_norm_zero`, `remark8_real_oct_kPotent_of_norm_zero`, `remark8_real_oct_split_witness`, `quat_nilpotent_two_of_norm_zero_trace_zero`, `oct_nilpotent_two_of_norm_zero_trace_zero` |
| [`RealExamples.lean`](Papers/arxiv_2411_03856/RealExamples.lean) | Section 3 (`main.tex:526-594`, `main.tex:606-755`): Examples 7 and 9 over $\mathbb{R}$ | `example7_i_theta`, `example7_i_x`, `example7_i_claims`, `example7_ii_theta`, `example7_ii_x`, `example7_ii_claims`, `example7_iii_theta`, `example7_iii_x`, `example7_iii_claims`, `example9_i_q`, `example9_i_w`, `example9_i_z`, `example9_i_claims`, `example9_ii_q1`, `example9_ii_q2`, `example9_ii_q3`, `example9_ii_q4`, `example9_ii_claims` |
| [`../arxiv-2411.03856.lean`](Papers/arxiv_2411_03856/) | Top-level paper export umbrella | Re-exports all six leaf modules above |

## Formalization Notes

During formalization of `arXiv:2411.03856v1` (`main.tex`), five
minor mathematical statements required sharp repairs alongside their verified counterexamples
(all proved under standard Lean axioms):

1. **Block decompositions of $\Phi(x)$ and $\Psi(x)$ for general $\mathbb{O}(a,b,c)$
   (`main.tex:266-272`, `main.tex:283-289`, `arXiv:2411.03856v1`)**: The inline block formulas
   state upper-right blocks $-\rho(x'') E_4$ and $-\varphi(\overline{x''})$ for general
   $\mathbb{O}(a,b,c)$ (which match Equation (3)–(4) only when $c = -1$; for general $c$ the factor
   is $c$), and the lower-left block of $\Psi(x)$ is printed as $\varphi(x')$ instead of
   $\varphi(x'')$. Counterexamples:
   `Papers.arxiv_2411_03856.octLeftRepr_block_neg_one_counterexample` (on $\mathbb{O}(-1,-1,1)$
   over $\mathbb{R}$) and `Papers.arxiv_2411_03856.octRightRepr_block_literal_counterexample`
   (on $\mathbb{O}(-1,-1,-1)$ over $\mathbb{R}$). Sharp general decompositions:
   `Papers.arxiv_2411_03856.octLeftRepr_block` and
   `Papers.arxiv_2411_03856.octRightRepr_block` (with $c = -1$ specializations
   `octLeftRepr_block_neg_one` and `octRightRepr_block_neg_one`).

2. **Proposition 1 ii): Right representation multiplication law (`main.tex:337-338`,
   `arXiv:2411.03856v1`)**: Proposition 1 ii) states $\varepsilon(x y) = \varepsilon(x)\varepsilon(y)$
   for both $\varphi$ and $\rho$. Because $\rho(q)$ represents right multiplication $p \mapsto p q$
   on column vectors, it is an algebra anti-homomorphism: $\rho(x y) = \rho(y)\rho(x)$.
   Counterexample on real division $\mathbb{H}(-1,-1)$:
   `Papers.arxiv_2411_03856.prop1_ii_rho_not_mul_hom`. Sharp repairs:
   `Papers.arxiv_2411_03856.quatLeftRepr_mul`, `Papers.arxiv_2411_03856.quatRightRepr_mul`,
   `Papers.arxiv_2411_03856.quatRightRepr_mul_eq_mul_of_comm`, and the power law
   `Papers.arxiv_2411_03856.quatRightRepr_pow` ($\rho(x^n) = \rho(x)^n$, which all downstream
   results use).

3. **Proposition 1 iv) and general-parameter remark (`main.tex:343`, `main.tex:351-353`,
   `arXiv:2411.03856v1`)**: The unweighted transpose identity $\varepsilon(\overline{x}) =
   \varepsilon(x)^T$ holds on $\mathbb{H}_K = \mathbb{H}(-1,-1)$
   (`Papers.arxiv_2411_03856.quatLeftRepr_star_neg_one`,
   `Papers.arxiv_2411_03856.quatRightRepr_star_neg_one`), but fails for general $(a,b) \neq
   (-1,-1)$ even on real division quaternion algebras. Counterexamples:
   `Papers.arxiv_2411_03856.prop1_iv_transpose_counterexample_split` (on $\mathbb{H}(1,1)$) and
   `Papers.arxiv_2411_03856.prop1_iv_transpose_counterexample_division` (on the division algebra
   $\mathbb{H}(-2,-1)$). Sharp general repair: the metric-weighted adjoint identity
   $G_4 \varepsilon(\overline{x}) = \varepsilon(x)^T G_4$ with $G_4 = \mathrm{diag}(1,-a,-b,ab)$
   (`Papers.arxiv_2411_03856.quatMetricDiag_mul_quatLeftRepr_star`,
   `Papers.arxiv_2411_03856.quatMetricDiag_mul_quatRightRepr_star`), with the analogous $G_8$
   identity for $\Phi$ and $\Psi$ in `OctonionRepresentations.lean`.

4. **Example 6 i): Norm of $x$ over $\mathbb{Z}_5$ (`main.tex:423-424`, `arXiv:2411.03856v1`)**:
   For $x = 2 + 3\gamma = 2 + 3i + j + 3k \in \mathbb{H}_{\mathbb{Z}_5}$ with
   $\gamma = i + 2j + k$, the text writes $\mathbf{n}_x = 1$. Over $\mathbb{Z}_5$,
   $\mathbf{n}(x) = 2^2 + 3^2 + 1^2 + 3^2 = 3 \neq 1$, while $\mathbf{n}(\gamma) = 1$ and
   $\mathbf{n}(x)^4 = 1$. Verified in `Papers.arxiv_2411_03856.example6_i_norm_x_eq_three`; all
   remaining claims of Example 6 i) ($x^2 = 2\gamma$, $x^4 = 1$, $5$-potency of $x, \varphi(x),
   \rho(x)$) hold verbatim in `Papers.arxiv_2411_03856.example6_i_claims`.

5. **Section 3 polar form of solutions to $x^{k-1} = 1$ (`main.tex:520-524`,
   `arXiv:2411.03856v1`)**: The text states that a solution $x \in \mathbb{H}$ of $x^{k-1} = 1$
   has the form $\cos\frac{2\pi}{k-1} + \theta\sin\frac{2\pi}{k-1}$, omitting the integer multiple
   $m$ in $\cos\frac{2 m \pi}{k-1} + \theta\sin\frac{2 m \pi}{k-1}$. Counterexample (even for
   strictly $6$-potent $x$ with $x_0 \in (-1,1)$):
   `Papers.arxiv_2411_03856.sec3_pow_pred_form_counterexample` ($k = 6$,
   $x = \cos\frac{4\pi}{5} + f_1\sin\frac{4\pi}{5}$). Sharp classification:
   `Papers.arxiv_2411_03856.real_quat_pow_eq_one_polar_classification` and
   `Papers.arxiv_2411_03856.quat_cos_sin_two_pi_mul_div_pow_pred`, together with strict
   $k$-potency for $m = 1$ (`Papers.arxiv_2411_03856.quat_cos_sin_two_pi_div_isKPotent`,
   `Papers.arxiv_2411_03856.oct_cos_sin_two_pi_div_isKPotent`).

## Source & Attribution

- **Title**: *Remarks regarding some special matrices*
- **Author(s)**: Cristina Flaut, Andreea Baias
- **Copyright**: Copyright © 2024 Cristina Flaut, Andreea Baias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03856 (`arXiv:2411.03856v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2411.03856v1`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
