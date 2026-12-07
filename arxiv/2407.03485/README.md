# Formalization of `arXiv:2407.03485`: Strongly Convergent Inertial Inexact Proximal-Point Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `ACM24.tex` (`arXiv:2407.03485`, 2025).

None.

## Source & Attribution

- **Title**: *A strongly convergent inertial inexact proximal-point algorithm for monotone inclusions with applications to variational inequalities*
- **Author(s)**: M. Marques Alves, J. E. Navarro Caballero, M. Geremia, R. T. Marcavillaca
- **Copyright**: Copyright © 2025 M. Marques Alves, J. E. Navarro Caballero, M. Geremia, R. T. Marcavillaca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03485 (`arXiv:2407.03485v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical theory in Marques Alves, Navarro Caballero, Geremia, and Marcavillaca (`arXiv:2407.03485`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and appendices in the source paper:

- **Section 2 & Appendix B** (`Preliminaries.lean`): $\varepsilon$-enlargement calculus (`pr_teps_a`–`pr_teps_g`, Proposition 2.1), subdifferential–normal-cone identities $N_C = \partial \delta_C$ and $N_C^\varepsilon = \partial_\varepsilon \delta_C$, relative-error $\sigma$-approximate proximal solutions (`IsApproxProxSol`, Definition 2.2), equivalent inner-product and zero-point characterizations (`lm_equiv_iff`, `lm_equiv_tfae`, Lemma 2.3), half-space separator `proxSeparator` and projection residual bound (`lm_olimp`, Lemma 2.4), orthogonal projection firm nonexpansiveness and variational characterization, and Hilbert / constrained quadratic auxiliary lemmas (`lm_imp01_a`–`lm_imp01_c`, `lm_min`, Lemmas B.1–B.2).
- **Section 3 & Appendix A** (`InertialPPA.lean`): double-inertial Haugazeau proximal-point algorithm (`IsInertialPPASeq`, Algorithm 1), inductive well-definedness and infinite-sequence existence (`pr_well_defined`, `cor_2_invariants`, `cor_2_exists_infinite_seq`, Proposition A.1 & Corollary A.2), Fejér-type / Haugazeau descent estimates (`pr_main02_a`–`pr_main02_c`, Proposition 3.1), bounded and $\ell_2$ inertial parameter conditions (`IsBoundedAndL2Inertial`, Assumption 3.2; `rm_ab_zero_beta`, Remark 3.3), summability and asymptotic regularity (`pr_main_a`–`pr_main_c`, Proposition 3.4), weak cluster-point inclusion (`cor_pacum`, Corollary 3.5), strong convergence of both $\{x_k\}$ and $\{y_k\}$ to $P_{T^{-1}(0)}(x_0)$ (`th_sconv`, Theorem 3.6), and pointwise $O(1/\sqrt{k+1})$ / $O(1/(k+1))$ iteration-complexity bounds (`th_pcom`, Theorem 3.7; `eq_veloso`, `eq_veloso_complexity`).
- **Section 4** (`Korpelevich.lean`): monotone-inclusion reformulation $0 \in (F|_D + N_C)(x)$ of Stampacchia variational inequalities and maximal monotonicity (`mem_zeroSet_vipOp_iff_isVariationalInequalitySol`, `isMaximalMonotone_vipOp`), inertial Korpelevich extragradient method (`IsKorpSeq`, `exists_korpSeq`, Algorithm 2), reduction to Algorithm 1 (`pr_korp_sp`, Proposition 4.1), strong convergence and pointwise complexity (`th_korp`, Theorem 4.2), and $\beta_k \equiv 0$ complexity reduction (`rm_chris`, Remark 4.3).
- **Section 5** (`ForwardBackward.lean`): structured monotone inclusions $0 \in (F|_D + B)(x)$ (`isMaximalMonotone_add_ofFunOn`), inertial Tseng modified forward-backward method (`IsTsengSeq`, `exists_tsengSeq`, Algorithm 3), reduction to Algorithm 1 (`pr_temain`, Proposition 5.1), strong convergence and exact-graph complexity (`th_tseng`, Theorem 5.2; `rm_tseng_normalCone`; `rm_vega`, Remark 5.3), inertial forward-backward method (`IsFBSeq`, `exists_fbSeq`, Algorithm 4), cocoercive reduction to Algorithm 1 (`pr_fb_e_hpp`, Proposition 5.4), and strong convergence and complexity (`th_fb_main`, `th_fb_main_univ`, Theorem 5.5).
- **Section 6** (`MatrixGame.lean`): reduction of the bilinear matrix game $\min_{x \in \Delta_n} \max_{y \in \Delta_m} \langle x, A y \rangle$ to the monotone inclusion $0 \in F(x, y) + N_{\Delta_n \times \Delta_m}(x, y)$ with $F(x, y) = (Ay, -A^\top x)$ and Lipschitz constant $L = \|A\|_2$ (`simplexSet`, `matrixGameSet`, `matrixGameOp`, `norm_matrixGameOp_sub_le`, `mem_zeroSet_matrixGame_iff_exists_saddlePoint`, `nonempty_zeroSet_matrixGame`, `th_tseng_matrixGame`), together with joint non-vacuity witnesses for Algorithms 1–4.

Empirical benchmark tables and plots in Section 6 (Tables 1–3 and Figure 1) are numerical experiments outside the formal mathematical statements.

## Module Map

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_03485.lean` | Root | Re-exports all five formalization modules |
| `Papers/arxiv_2407_03485/Preliminaries.lean` | §2, App. B | `pr_teps_a`–`pr_teps_g`, `IsApproxProxSol`, `lm_equiv_tfae`, `proxSeparator`, `lm_olimp`, `lm_imp01_a`–`lm_imp01_c`, `lm_min` |
| `Papers/arxiv_2407_03485/InertialPPA.lean` | §3, App. A | `IsInertialPPASeq`, `IsBoundedAndL2Inertial`, `pr_well_defined`, `cor_2_exists_infinite_seq`, `pr_main02_a`–`pr_main02_c`, `pr_main_a`–`pr_main_c`, `cor_pacum`, `th_sconv`, `th_pcom`, `eq_veloso` |
| `Papers/arxiv_2407_03485/Korpelevich.lean` | §4 | `mem_zeroSet_vipOp_iff_isVariationalInequalitySol`, `isMaximalMonotone_vipOp`, `IsKorpSeq`, `pr_korp_sp`, `th_korp`, `rm_chris` |
| `Papers/arxiv_2407_03485/ForwardBackward.lean` | §5 | `IsTsengSeq`, `pr_temain`, `th_tseng`, `rm_vega`, `IsFBSeq`, `pr_fb_e_hpp`, `th_fb_main`, `th_fb_main_univ` |
| `Papers/arxiv_2407_03485/MatrixGame.lean` | §6 | `simplexSet`, `matrixGameSet`, `matrixGameOp`, `norm_matrixGameOp_sub_le`, `mem_zeroSet_matrixGame_iff_exists_saddlePoint`, `nonempty_zeroSet_matrixGame`, `th_tseng_matrixGame` |
