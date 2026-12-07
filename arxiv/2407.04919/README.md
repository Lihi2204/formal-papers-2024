# An Anick type wild automorphism of free Poisson algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Shestakov and Zerui Zhang, *An Anick type wild automorphism of free Poisson algebras* (`arXiv:2407.04919v1`).

## Formalization Notes

### 1. Commutative-Diagram Step in the Proof of Theorem 4.2

- **Compiled Location (`arXiv:2407.04919v1`)**: Section 4, proof of Theorem 4.2 (`main.tex` lines 562–573).
- **Statement in Source**: Given a left factor $\psi_1$ of the form $\sigma(1, \alpha, g)$ or $\sigma(j, 1, -x_1)$ ($j \in \{2, 3\}$), the proof defines $\widetilde{\psi_1}$ to be the automorphism of $P\{x_3\}$ induced by $\overline{\psi_1} \in \mathrm{Aut}(C_3)$, asserts that the square $\eta \circ \overline{\psi_1} = \widetilde{\psi_1} \circ \eta$ commutes, and deduces $\eta^e \circ \overline{\psi_1}^e = \widetilde{\psi_1}^e \circ \eta^e$ (leading to Equation (4.3)).
- **Note**: Since $\eta : C_3 \to P\{x_3\}$ maps $x_1 \mapsto 0$, $x_2 \mapsto 0$, and $x_3 \mapsto x_3$, for $\psi_1 = \sigma(1, \alpha, g)$ we have
  $$\eta(\overline{\psi_1}(x_1)) = \eta(\alpha x_1 + \pi_3(g)) = \eta(\pi_3(g)), \qquad \widetilde{\psi_1}(\eta(x_1)) = \widetilde{\psi_1}(0) = 0.$$
  Whenever $\eta(\pi_3(g)) \neq 0$ (for example $\psi_1 = \sigma(1, 1, x_3)$), no algebra endomorphism $\widetilde{\psi_1}$ of $P\{x_3\}$ makes $\eta \circ \overline{\psi_1} = \widetilde{\psi_1} \circ \eta$ commute.
- **Counterexample (Formalized in `Papers/arxiv_2407_04919/TameJacobian.lean`)**: Over every field $k$, taking $\psi_1 = \sigma(1, 1, x_3)$ (`elemPoissonAut 0 1 (freePoissonVar k 2)`), theorem `not_exists_eta_comm_elemZero_varTwo` proves that no $k$-algebra endomorphism $\tau : P\{x_3\} \to_k P\{x_3\}$ satisfies $\tau \circ \eta = \eta \circ \overline{\psi_1}$.
- **Alternative Proof of Theorem 4.2, Corollary 4.3, and Theorem 4.4**: The statements of Theorem 4.2, Corollary 4.3, and Theorem 4.4 all hold unconditionally as stated. In `Papers/arxiv_2407_04919/TameJacobian.lean`, Theorem 4.2 (`isElemMatrix2_etaEnv_jacobianMatrix2_conj`) is proved directly by factoring $\eta^e(J(\psi)) = A_0(\psi) Q(\psi)$ with $A_0(\psi) \in \mathrm{GL}_3(k[M_{x_3}])$ (obtained by specializing $H_{x_3} = 0$) and top-left $2 \times 2$ block of $Q(\psi)$ in $E_2(P\{x_3\}^e)$, using Euclidean row reduction over $k[M_{x_3}]$ (`isElemMatrix2_one_add_vec_mul_row_of_range_polyToEnvM`) without requiring $\overline{\psi_1}$ to descend to $P\{x_3\}$.

## Source & Attribution

- **Title**: *An Anick type wild automorphism of free Poisson algebras*
- **Author(s)**: Ivan Shestakov, Zerui Zhang
- **Copyright**: Copyright © 2024 Ivan Shestakov, Zerui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04919 (`arXiv:2407.04919`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Over any field $k$, let $P_n$ be the unital $n$-generated free Poisson algebra on $x_1, \dots, x_n$, let $C_n = k[x_1, \dots, x_n]$ be the polynomial algebra with trivial Poisson bracket, and let $\pi_n : P_n \to C_n$ be the canonical abelianization sending Poisson brackets to zero. Shestakov and Zhang construct the Anick-type endomorphism

$$\delta = \bigl(x_1 + [x_3, x_1 x_3 - [x_3, x_2]],\; x_2 + (x_1 x_3 - [x_3, x_2]) x_3,\; x_3\bigr)$$

of $P_3$, prove that $\delta$ is a Poisson automorphism whose induced polynomial automorphism $\overline{\delta} \in \mathrm{Aut}(C_3)$ is tame, show via Fox derivatives and Cohn's non-elementary $2 \times 2$ matrix that $\delta \notin \mathrm{TA}(P_3)$ is wild, and prove that the four-variable extension of $\delta$ decomposes into eight elementary automorphisms and is therefore tame in $\mathrm{Aut}(P_4)$.

## Module Map

- [`Papers/arxiv_2407_04919/CohnMatrix.lean`](Papers/arxiv_2407_04919/CohnMatrix.lean): characterizes elementary $2 \times 2$ matrices `IsElemMatrix2` via the canonical subgroup `TauCeti.elementarySubgroup (Fin 2) A` in $\mathrm{GL}_2(A)$ over an associative unital ring $A$, diagonal conjugation closure (`TauCeti.diagGL`), ring-homomorphism functoriality, and Cohn's theorem (`Lemma 4.1`) that $\bigl(\begin{smallmatrix} 1 + xy & y^2 \\ -x^2 & 1 - xy \end{smallmatrix}\bigr)$ and its transpose do not lie in $E_2(k[x, y])$ over any field $k$.
- [`Papers/arxiv_2407_04919/TameAutomorphisms.lean`](Papers/arxiv_2407_04919/TameAutomorphisms.lean): formalizes Section 2 on top of `FreePoissonAlgebra` (`PaperLib.RingTheory.Poisson.Free` and `PaperLib.RingTheory.Poisson.FreeAbelianization`), including `FreePoissonN k n`, `PoissonEnd k n`, `PoissonAut k n`, `inducedPolyAut`, `liftPolyAut`, elementary automorphisms `elemPoissonAut`, tame subgroups `tamePoissonSubgroup` and `tamePolySubgroup`, transposition decompositions, elementary relations `(2.2)`–`(2.6)`, the normal form for `TA(P_3)`, and `Lemma 2.1` (`ker_tameAbelianizeHom` and `exists_prod_conj_of_mem_tame_of_inducedPolyAut_eq_one`).
- [`Papers/arxiv_2407_04919/JacobianChainRule.lean`](Papers/arxiv_2407_04919/JacobianChainRule.lean): formalizes Section 3, proving `Corollary 3.2` (`freePoissonEnvOneEquiv` and `polyEnvOneEquiv`) directly for $n = 1$ via PaperLib's `freePoissonOneEquiv` (rather than invoking the general-$n$ PBW basis `Lemma 3.1`, which is omitted), together with Fox derivatives `foxDeriv`, the iterated-bracket formula (`Lemma 3.3`), Jacobian matrices and the chain rule (`Lemma 3.4` and `Lemma 3.5`), the reduction homomorphism `etaHom : C_3 →ₐ[k] P{x_3}`, vanishing of $\eta^e(\pi_3^e(\partial f/\partial x_3))$ on $\mathrm{Ker}(\pi_3)$ (`Lemma 3.6`), and the block/determinant structure of $\eta^e(J(\psi \varphi \psi^{-1}))$ (`Lemma 3.7`).
- [`Papers/arxiv_2407_04919/TameJacobian.lean`](Papers/arxiv_2407_04919/TameJacobian.lean): proves unconditional `Theorem 4.2` (`isElemMatrix2_etaEnv_jacobianMatrix2_conj`) and `Corollary 4.3` (`isElemMatrix2_etaEnv_jacobianMatrix2`) via $k[M]$-splitting and Euclidean `E₂` reduction, bypassing the non-commutative diagram step in the source proof (`not_exists_eta_comm_elemZero_varTwo`).
- [`Papers/arxiv_2407_04919/WildAutomorphism.lean`](Papers/arxiv_2407_04919/WildAutomorphism.lean): constructs the Anick-type automorphism `anickAut k : PoissonAut k 3` (`Equation (1.1)`), proves that `inducedPolyAut (anickAut k)` is tame in `TA(C_3)`, proves unconditional `Theorem 4.4` (`anickAut_not_mem_tamePoissonSubgroup` and `isWildPoissonAut_anickAut`), and proves stable tameness in four variables via the explicit 8-factor elementary decomposition `anickAutExt4_eq_prod`.
- [`Papers/arxiv_2407_04919.lean`](Papers/arxiv_2407_04919/): top-level module re-exporting all five files.

## Scope

- All theorems and lemmas in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` placeholders and no custom axioms.
- All results of `arXiv:2407.04919v1` hold unconditionally as stated. As recorded in `## Formalization Notes`, the formalization replaces one intermediate commutative-diagram claim in the source proof of `Theorem 4.2` (`main.tex` lines 562–573, refuted in `not_exists_eta_comm_elemZero_varTwo`) with a direct $k[M]$-splitting factorization of $\eta^e(J(\psi))$.
