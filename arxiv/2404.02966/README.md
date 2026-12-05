# Hamiltonian Simulation in the Interaction Picture Using the Magnus Expansion (`arXiv:2404.02966`)

Lean 4 formalization of Kunal Sharma and Minh C. Tran, *"Hamiltonian Simulation in the Interaction Picture Using the Magnus Expansion"* (`arXiv:2404.02966v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Hamiltonian Simulation in the Interaction Picture Using the Magnus Expansion*
- **Author(s)**: Kunal Sharma, Minh C. Tran
- **Copyright**: Copyright © 2024 Kunal Sharma, Minh C. Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02966 (`arXiv:2404.02966v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

We formalize the complete mathematical theory of `arXiv:2404.02966v1` for simulating a perturbed 1D spin-lattice Hamiltonian $H = A + \alpha B$ in the interaction picture of a geometrically local Hamiltonian $A$ (interaction range $\chi \ge 1$) and a $k$-local (or geometrically local) perturbation $B$ with effective interaction degree $d$:

- **Theorem 1** (`thm:magnus-truncation-error`, `eq:magnus-truncation-error`, `main.tex:239-249`): tight Magnus truncation error bound
  $$\|U_{BI}(t) - \exp(\overline{\Omega}_q(t))\| \le C(\chi, k, q, T)\, n\, (\alpha d t)^{q + 1}$$
  uniformly for $t \in [0, T]$ and $\alpha d t \le 1$, reducing the system-size dependence from $\mathcal{O}(n^{q + 1})$ to $\mathcal{O}(n)$.
- **Appendices A–E**: full formal proofs of the interaction-picture factorization, Duhamel's principle, first- and second-order commutator-scaling Trotter error bounds, the 1D Lieb–Robinson bound and light-cone truncation bound, the Strichartz / Arnal–Casas–Chiralt permutation formula (Lemma 1) via the squarefree shuffle/deconcatenation Hopf algebra, the recursive Magnus differential equation and convergence (Lemma 2), the naive Appendix B bound, the exact finite-order Appendix C remainder bound without series convergence, the Appendix D concentrated $k$-local Hamiltonian calculus (including compactness, integral closure, commutator closure with verbatim constant $c(8(4\kappa+1)k_1 k_2)^{1/(k_1+k_2)}$, and nested-commutator local approximation), and the Appendix E Lieb–Robinson concentration and local-Magnus structure theorems.
- **Section 3 simulation analysis**: $q = 1$ light-cone Magnus error, general-$q$ skew-Hermitian local truncated Magnus approximation $\overline{\Omega}_{\mathrm{loc}}(t) = \sum_{i \in \Lambda} \Omega_{\mathrm{loc}, i}$ supported on at most $q + R$ qubits per site, multi-step $r$-step and $(r, r')$-step interaction-picture simulation error bounds, Pauli expansion count $\le n \cdot 4^{q + R}$ with polynomial scaling exponent $\gamma = 8 \chi \log 4$, and a concrete non-commuting 2-qubit joint non-vacuity witness ($A = Z_0 + \tfrac{1}{2} Z_1$, $B = X_0 X_1$).

## Main Results

All declarations live in `namespace Papers.arxiv_2404_02966` and are re-exported by `Papers/arxiv_2404_02966.lean`. Line references (`L...`) refer to `main.tex`.

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2404_02966.*`) | Module |
| :--- | :--- | :--- |
| Interaction-picture factorization (Sec. 3 L211–215, App. A L489) | `timeEvol_add_eq_mul_interactionUnitary` | `Preliminaries.lean` |
| Interaction generator norm bound `‖B_I(τ)‖ ≤ α n d` (`eq:time-evolved-B`, L492–495) | `norm_interactionHam_le` | `Preliminaries.lean` |
| **Theorem 1** (`thm:magnus-truncation-error`, `eq:magnus-truncation-error`, L239–249) | `thm_magnus_truncation_error`, `thm_magnus_truncation_error_exp_magnusSum` | `MainResults.lean` |
| Linear-in-`n` bound on `‖Ω_2(t)‖` (`eq:example-omega-2`, L254–260) | `norm_magnusTerm_two_le_linear_n` | `MainResults.lean` |
| Light-cone Heisenberg truncation error (Sec. 3 L275–278) | `norm_heisenbergEvol_sub_lightConeHam` | `LiebRobinson.lean` |
| `q = 1` light-cone Magnus error (`eq:LR-error`, L281–288) | `lightConeMagnusOne`, `norm_magnusTerm_one_sub_lightCone` | `MainResults.lean` |
| General-`q` local truncated Magnus approximation (`eq:LR-error-general`, L292–301) | `approx_truncatedMagnus_geometrically_local` | `MainResults.lean` |
| Concrete `p = 1, 2` Trotter error on skew-Hermitian site sum (`eq:trotter-error`, L304–307) | `norm_exp_skew_sum_sub_trotterFirst`, `norm_exp_skew_sum_sub_trotterSecond` | `MainResults.lean` |
| Multi-step `r`-step & `(r, r')`-step simulation error (`eq:moving_into_int_picture`, L223, L311–319, L345–360) | `norm_timeEvol_sub_interaction_step_pow`, `norm_timeEvol_sub_interaction_double_step_pow` | `MainResults.lean` |
| Pauli term count & polynomial scaling `γ = 8 χ log 4` (Sec. 3 L321–333) | `pauli_expansion_local_magnus`, `pauli_count_poly_of_log_R`, `lightCone_error_le_of_radius`, `step_error_le_of_step_count` | `MainResults.lean` |
| Appendix A, Lemma 1 (`lemma:magnus-expansion`, L500–519) | `magnusTerm_eq_magnusPermTerm`, `dysonSeriesLeft_eq_exp_magnusPermSum` | `MagnusPerm.lean` |
| Appendix A, Lemma 2 (Magnus ODE & recursion, L525–550) | `magnusDeriv_one`..`magnusDeriv_four`, `dysonSeriesLeft_eq_exp_magnusSum` | `MagnusBase.lean`, `MagnusConvergence.lean` |
| Appendix A, Duhamel's principle (`eq:duhamel`, L555–568) | `duhamel_formula`, `duhamel_norm_bound` | `Preliminaries.lean` |
| Appendix A, 1st/2nd-order Trotter bounds (L586–594) | `norm_timeEvol_sub_trotterFirst`, `norm_timeEvol_sub_trotterSecond`, `norm_timeEvol_perturbed_sub_trotterFirst`, `norm_timeEvol_perturbed_sub_trotterSecond` | `Trotter.lean` |
| Appendix A, Lieb–Robinson bound (`eq:lb-bound`, L598–602) | `lieb_robinson_bound`, `lieb_robinson_bound_zero`, `lieb_robinson_non_disjoint_counterexample` | `LiebRobinson.lean` |
| Appendix B, naive truncation bound (`eq:naive-bound-on-Magnus-error`, `eq:duhamel-app2`, L606–628) | `norm_exp_sub_exp_le_of_skew`, `norm_interactionUnitary_sub_exp_truncatedMagnus_naive` | `Preliminaries.lean`, `MagnusConvergence.lean` |
| Appendix C, finite-order remainder & `eq:after-P-vanish` witness (L656–748) | `hasDerivAt_exp_neg_comp_eq_integral`, `truncatedMagnus_poly_cancellation`, `hasDerivAt_exp_neg_truncatedMagnus_mul_dyson`, `norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le`, `appendixC_after_P_vanish_counterexample` | `MagnusBase.lean`, `MagnusError.lean` |
| Appendix D, Def. `def:concentrated-operator` & norm bound (L757–767) | `IsConcentrated`, `IsConcentrated.norm_le` | `Concentrated.lean` |
| Appendix D, Lemma `lem:comm-decomposition` (L771–800) | `lem_comm_decomposition` | `Concentrated.lean` |
| Appendix D, Def. `def:concentrated-k-local-H` & Lemma `lem:geometrically-local-is-also-concentrated` (L803–831) | `IsConcentratedString`, `IsConcentratedHam`, `isConcentratedHam_of_isGeometricallyLocal` | `ConcentratedHam.lean` |
| Appendix D, Lemma `lem:norm-of-concentrated-H` (L835–847) | `norm_le_of_isConcentratedHam` | `ConcentratedHam.lean` |
| Appendix D, Lemma `lem:commutator-between-H-K` (L849–912) | `isConcentratedHam_lie` | `ConcentratedHam.lean` |
| Appendix D, Lemma `lem:commutators-between-1-local-Ham` (L916–977) | `approx_iterated_lie_concentrated_one_local` | `ConcentratedComm.lean` |
| Appendix E, local projector `ℙ_{i,r}` (`eq:projector`) & Lemma `lem:decomposing-using-LR` (L985–1025) | `localProjector`, `pauli_average_eq_conditionalExpectation`, `norm_sub_localProjector_le`, `isConcentrated_heisenbergEvol_single` | `Pauli.lean`, `AppendixE.lean` |
| Appendix E, Lemma `lem:evolved-concentrated-1-local` (L1028–1071) | `isConcentratedHam_heisenbergEvol_one_local` | `AppendixE.lean` |
| Appendix E, Corollary `cor:BI` (L1075–1082) | `isConcentratedHam_heisenbergEvol_k_local`, `isConcentratedHam_interactionHam` | `AppendixE.lean` |
| Appendix E, Corollary `cor:Omega-structure` (`eq:bound-on-Omega-q`, L1085–1099) | `isConcentratedHam_magnusTerm`, `isConcentratedHam_magnusDeriv`, `isConcentratedHam_truncatedMagnus` | `MagnusStructure.lean` |
| Appendix E, Corollary `cor:Omega-structure-geometrically-local` (L1102–1111) | `approx_magnusTerm_geometrically_local` | `MagnusStructure.lean` |
| Joint non-vacuity witness on non-commuting 2-qubit XY model (L396) | `xyTwoQubit_noncomm`, `xyTwoQubit_thm1_witness`, `xyTwoQubit_localMagnus_witness` | `MainResults.lean` |

## Module Structure

- `Papers/arxiv_2404_02966.lean`: umbrella module re-exporting all 17 submodules.
- `Papers/arxiv_2404_02966/Preliminaries.lean`: 1D qubit lattice (`Lattice n`), support (`SupportedOn`), geometrically local and `k`-local Hamiltonians, interaction picture, Duhamel's principle, and skew-adjoint exponential perturbation bound.
- `Papers/arxiv_2404_02966/Trotter.lean`: first- and second-order Trotter product formulas and commutator-scaling error bounds.
- `Papers/arxiv_2404_02966/Pauli.lean`: multi-qubit Pauli basis, Pauli expansion, Pauli 1-design twirling identity, and local projector `localProjector`.
- `Papers/arxiv_2404_02966/LiebRobinson.lean`: 1D Lieb–Robinson bound, non-disjoint counterexample, and light-cone truncation bound.
- `Papers/arxiv_2404_02966/MagnusBase.lean`: iterated adjoint `adPow`, Hadamard/Duhamel derivative identity, `nestedCommSum`, recursive Magnus expansion, and algebraic degree cancellation.
- `Papers/arxiv_2404_02966/MagnusError.lean`: Appendix C finite-order truncation error bound without series convergence and counterexample to literal `eq:after-P-vanish`.
- `Papers/arxiv_2404_02966/MagnusConvergence.lean`: Appendix A Lemma 2 convergence proof (`dysonSeriesLeft = exp (magnusSum)`) and Appendix B naive bound.
- `Papers/arxiv_2404_02966/MagnusLog.lean`, `MagnusShuffle.lean`, `MagnusSFAlg.lean`, `MagnusPerm.lean`: squarefree shuffle/deconcatenation Hopf algebra proof of the Strichartz / Arnal–Casas–Chiralt permutation formula (Appendix A, Lemma 1).
- `Papers/arxiv_2404_02966/Concentrated.lean`, `ConcentratedHam.lean`, `ConcentratedComm.lean`: Appendix D concentrated operators, strings, Hamiltonians, compactness, integral/commutator closure, and nested-commutator local approximation.
- `Papers/arxiv_2404_02966/AppendixE.lean`, `MagnusStructure.lean`: Appendix E Lieb–Robinson concentration of evolved Hamiltonians, `cor:Omega-structure`, and `cor:Omega-structure-geometrically-local`.
- `Papers/arxiv_2404_02966/MainResults.lean`: Theorem 1, Section 3 light-cone/local-Magnus/multi-step simulation bounds, Pauli complexity scaling (`γ = 8 χ log 4`), and 2-qubit non-commuting joint non-vacuity witnesses.

## Formalization Notes

During formalization of `arXiv:2404.02966v1`, two intermediate statements in the appendices required explicit repairs to hold as written, and the convergence hypothesis in Appendix A Lemmas 1–2 was made explicit; the two appendix repairs are accompanied by compiling counterexamples under standard Lean axioms together with sharp repairs and complete proofs of all downstream results including Theorem 1:

1. **Support disjointness in the Lieb–Robinson bound (`eq:lb-bound`, `main.tex:598-602`, `arXiv:2404.02966v1`)**:
   The displayed inequality `eq:lb-bound` omits the hypothesis that the supports $X$ and $Y$ are disjoint. When $X$ and $Y$ overlap (for example on $n = 1$ qubit with $X = Y = \{0\}$, $H = 0$, $O_X = Z_0$, $O_Y = X_0$, and $t = 0$), the left-hand side satisfies $\|[e^{i H t} O_Y e^{-i H t}, O_X]\| = 2$, whereas the right-hand side vanishes because $e^{v |t|} - 1 = 0$. This is formalized in `Papers.arxiv_2404_02966.lieb_robinson_non_disjoint_counterexample` (`LiebRobinson.lean`). Restoring `Disjoint X Y` yields the sharp bound `Papers.arxiv_2404_02966.lieb_robinson_bound` (and `lieb_robinson_bound_zero` for $\chi = 0$), which suffices for all downstream light-cone and concentration theorems in Section 3 and Appendix E.

2. **Surviving higher-degree cross terms in Appendix C (`eq:C17`, `eq:C18`, `eq:after-P-vanish`, `main.tex:698-725`, `arXiv:2404.02966v1`)**:
   In Appendix C, `eq:C17` and `eq:C18` (`main.tex:698-708`) collect the finite Taylor terms $\sum_{r=0}^{q-j} \frac{1}{(r+1)!} \mathrm{ad}_{\overline{\Omega}}^r(\Omega_j')$ into a polynomial $\mathcal{P}_q(\alpha)$ stated to have degree at most $q$ in $\alpha$, and `eq:after-P-vanish` (`main.tex:720-725`) drops that entire sum from $\partial_t (e^{-\overline{\Omega}} e^{\Omega})$. Because $\overline{\Omega} = \sum_{i=1}^q \Omega_i$ contains terms of degree up to $q$ in $\alpha$, the nested commutators $\mathrm{ad}_{\overline{\Omega}}^r(\Omega_j')$ also generate cross terms of total degree $m + j \in [q + 1, r q + j]$ in $\alpha$ (for $q = 2$, the term $\frac{1}{2}[\Omega_2, B_I]$ of degree $3 = q + 1$ survives). The theorem `Papers.arxiv_2404_02966.appendixC_after_P_vanish_counterexample` (`MagnusError.lean`) constructs a concrete $1$-qubit instance ($A = Z_0$, $B = X_0$, $\alpha = 1/4$, $q = 2$, $t = \pi/2$) satisfying all standing and local hypotheses of the paper where the degree-$3$ cross term is nonzero and the literal right-hand side of `eq:after-P-vanish` disagrees with $\partial_t (e^{-\overline{\Omega}_2(t)} U(t))$. The repaired identities `Papers.arxiv_2404_02966.truncatedMagnus_poly_cancellation`, `hasDerivAt_exp_neg_truncatedMagnus_mul_dyson`, and `norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le` cancel all degree-$\le q$ terms algebraically (without assuming convergence of the infinite Magnus series) while retaining the degree-$\ge q + 1$ nested-commutator sums, which are bounded via `isConcentratedHam_nestedCommSum` and absorbed under $\alpha d t \le 1$ to prove Theorem 1 (`Papers.arxiv_2404_02966.thm_magnus_truncation_error`) in full generality.

3. **Catalan convergence condition in Appendix A, Lemmas 1–2 (`lemma:magnus-expansion`, `main.tex:500-550`, `arXiv:2404.02966v1`)**:
   In Appendix A, Lemma 1 (`lemma:magnus-expansion`) states the infinite-series identity $\mathcal{T}\exp(\int_0^t \mathcal{A}(\tau)\,d\tau) = \exp(\sum_{j=1}^{\infty} \Omega_j(t))$ under the bound $\|\mathcal{A}(\tau)\| \le 1$, and Lemma 2 states the corresponding Magnus differential equation. In the formalization, the term-by-term Strichartz / Arnal–Casas–Chiralt permutation formula `Papers.arxiv_2404_02966.magnusTerm_eq_magnusPermTerm` (`MagnusPerm.lean`) and the finite-order truncation bound of Theorem 1 (`Papers.arxiv_2404_02966.thm_magnus_truncation_error`, `MainResults.lean`) hold unconditionally without requiring convergence of the infinite Magnus series. The infinite-series identities `Papers.arxiv_2404_02966.dysonSeriesLeft_eq_exp_magnusPermSum` (Lemma 1, `MagnusPerm.lean`) and `Papers.arxiv_2404_02966.dysonSeriesLeft_eq_exp_magnusSum` (Lemma 2, `MagnusConvergence.lean`) impose the explicit Catalan convergence condition `2 * M * t < 1` (where $M$ bounds $\|\mathcal{A}(\tau)\|$ on $[0, t]$), which suffices for all downstream uses in the paper.
