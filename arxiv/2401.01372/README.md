# Hopf Algebras for the Shuffle Algebra and Fractions from Multiple Zeta Values (`arXiv:2401.01372`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle algebra and fractions from multiple zeta values*, verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `Shuffle_Hopf_AlgebraMZV.tex` (`arXiv:2401.01372`, dated 2025-06-04), together with compiling Lean 4 counterexamples and proved repairs.

### 1. Extended Commutative Diagram `eq:sthhom2` (Section 1.1, lines 466–474)

- **Compiled source statement**: Section 1.1 displays Diagram `eq:sthhom2` as an extension of Diagram `eq:sthhom` from $\mathcal{H}^0$ to $\mathcal{H}_{\mathbb{Z}_{\ge 1}}$, depicting algebra homomorphisms $\zeta_\ast : (\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \ast) \to \mathbf{MZV}[T]$ and $\zeta_{\sha} : (\mathbb{Q}\langle x_0, x_1\rangle x_1, \sha) \to \mathbf{MZV}[T]$ commuting simultaneously with the linear isomorphism $\rho : (\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \overline{\sha}) \xrightarrow{\sim} (\mathbb{Q} \mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha)$:
  $$\zeta_\ast = \zeta_{\sha} \circ \rho.$$
- **Note**: In `MzvStuffleAlgebra` vs `MzvShuffleAlgebra`, $[1] \ast [1] = 2[1, 1] + [2]$ whereas $[1] \overline{\sha} [1] = 2[1, 1]$. Any pair of $\mathbb{Q}$-algebra homomorphisms $(f, g)$ extending $\zeta$ on $\mathcal{H}^0$ and satisfying $f = g \circ \rho$ would force
  $$2 f([1, 1]) + f([2]) = f([1] \ast [1]) = f([1])^2 = g(\rho([1]))^2 = g(\rho([1] \overline{\sha} [1])) = 2 f([1, 1]),$$
  hence $\zeta(2) = f([2]) = 0$, contradicting $\zeta(2) = \pi^2 / 6 > 0$. (In Ihara–Kaneko–Zagier regularization, $\zeta_\ast$ and $\zeta_{\sha}$ only intertwine through the nontrivial comparison map $\rho_{\mathrm{IKZ}}$ rather than directly commuting as algebra homomorphisms.)
- **Compiling counterexample**: `Papers.arxiv_2401_01372.not_exists_commuting_reg_algHoms` in [`StuffleRelations.lean`](Papers/arxiv_2401_01372/StuffleRelations.lean).
- **Formalization repair**: Theorem 1.1 (`thm:eds`, `edsIdeal_le_ker_zetaStuffleReg`) is proved faithfully using the regularized stuffle homomorphism `zetaStuffleReg : MzvStuffleAlgebra →ₐ[ℚ] Polynomial mzvSubalgebra` together with the IKZ regularization comparison identity linking `zetaStuffleReg` on $[1] \ast y - [1] \overline{\sha} y$ to the shuffle regularization polynomial.

### 2. Depth-1 Euler Decomposition Formula (Section 1.3, lines 532–534)

- **Compiled source statement**: Section 1.3 displays the shuffle product of two depth-1 elements $[s], [t] \in \mathcal{H}_{\mathbb{Z}_{\ge 1}}$ as
  $$[s] \overline{\sha} [t] = \sum_{i=0}^{s-1} \binom{s+i-1}{i} [s+i, t-i] + \sum_{j=0}^{t-1} \binom{t+j-1}{j} [t+j, s-j].$$
- **Note**: The upper summation bounds $s - 1$ and $t - 1$ are transposed. For $s \neq t$, the first sum requires $t - i \ge 1$ ($0 \le i \le t - 1$) and the second sum requires $s - j \ge 1$ ($0 \le j \le s - 1$). Taking $s = 2, t = 1$ at $i = 1 \le s - 1$ gives $t - i = 0 \notin \mathbb{Z}_{\ge 1}$; even if non-positive index terms are dropped, the literal sums evaluate to $[2, 1] + [1, 2] \neq 2[2, 1] + [1, 2] = [2] \overline{\sha} [1]$.
- **Compiling counterexamples**: `Papers.arxiv_2401_01372.euler_decomp_literal_bound_nonpos_witness` and `Papers.arxiv_2401_01372.euler_decomp_swapped_bounds_ne_two_one` in [`ShuffleAlgebra.lean`](Papers/arxiv_2401_01372/ShuffleAlgebra.lean).
- **Formalization repair**: Swapping the upper limits to $t - 1$ and $s - 1$ yields the valid identity for all $s, t \in \mathbb{N}_+$, proved in `Papers.arxiv_2401_01372.mzvVec_singleton_mul_singleton` in [`ShuffleAlgebra.lean`](Papers/arxiv_2401_01372/ShuffleAlgebra.lean):
  $$[s] \overline{\sha} [t] = \sum_{i=0}^{t-1} \binom{s+i-1}{i} [s+i, t-i] + \sum_{j=0}^{s-1} \binom{t+j-1}{j} [t+j, s-j].$$

### 3. Right-Factor Variable Indexing in Lemma 4.10 (`\label{lem:tensorpartialanddelta}`, Section 4.3, lines 1378–1379)

- **Compiled source statement**: The first displayed equality of Lemma 4.10 writes
  $$(\pi \otimes \pi)(B \otimes \partial_{\ell_i})\!\left(1 \otimes \binom{t_1, \dots, t_m}{x_{\ell_{k+1}}, \dots, x_{\ell_{k+m}}}\right) = (A \mathbin{\text{\textcircled{s}}} \delta_i)(\pi \otimes \pi)\!\left(1 \otimes \binom{t_1, \dots, t_m}{x_{\ell_{k+1}}, \dots, x_{\ell_{k+m}}}\right)$$
  for $i, j \ge 1$ and $(B, A) = (\mathrm{id}, \mathrm{id})$ or $(B, A) = (\partial_{\ell_j}, \delta_j)$, indexing the right Chen fraction with $x_{\ell_{k+1}}, \dots, x_{\ell_{k+m}}$ rather than $x_{\ell_1}, \dots, x_{\ell_m}$.
- **Note**: In the first equality, the left factor is $1$ (depth $0$), so the shifted tensor $A \mathbin{\text{\textcircled{s}}} \delta_i$ applies $\delta_i$ without shifting $i$ by $k$, whereas $\partial_{\ell_i}$ acts on variable $x_{\ell_i}$. With $B = A = \mathrm{id}$, $k = m = 1$, $s = [1]$, $t = [1]$, $\ell_1 = 1$, $\ell_2 = 2$, and $i = 1$, the left-hand side applies $\partial_{x_1}$ to $\binom{1}{x_2}$ and yields $0$, while the right-hand side applies $\delta_1$ to $[1]$ and yields $\mathbf{1} \otimes [2] \neq 0$. (Note that the source proof on lines 1390–1392 already uses Lemma 4.9 with $\pi \partial_{\ell_i}(\cdot) = \delta_i \pi(\cdot)$, which requires variables $x_{\ell_1}, \dots, x_{\ell_m}$.)
- **Compiling counterexample**: `Papers.arxiv_2401_01372.lem_tensorpartialanddelta_literal_first_eq_ne` in [`DescentHopf.lean`](Papers/arxiv_2401_01372/DescentHopf.lean).
- **Formalization repair**: Replacing the right-factor variables in the first equality by $x_{\ell_1}, \dots, x_{\ell_m}$ makes all three tensor-derivation identities hold unconditionally for every embedding $\ell : \mathbb{N}_+ \hookrightarrow \mathbb{N}_+$ and all $s, t, i$, proved in `Papers.arxiv_2401_01372.lem_tensorpartialanddelta` in [`DescentHopf.lean`](Papers/arxiv_2401_01372/DescentHopf.lean) and used to establish Lemma 4.11 (`descCoprod_comp_mzvDelta`) and Proposition 4.12 (`descCoprod_eq_recCoprod`).

## Source & Attribution

- **Title**: *Hopf algebras for the shuffle algebra and fractions from multiple zeta values*
- **Author(s)**: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.01372 (`arXiv:2401.01372v3`, 2025-06-04); arXiv math.NT (2025); compiled source `Shuffle_Hopf_AlgebraMZV.tex` (1,563 lines).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness & Formalization notes**: All compiled mathematical definitions, propositions, lemmas, theorems, corollaries, remarks, and explicit calculations from Sections 1–4 of `Shuffle_Hopf_AlgebraMZV.tex` are formalized. Three minor source statement discrepancies identified during verification (the commutativity of diagram `eq:sthhom2`, transposed summation bounds in the Section 1.3 Euler decomposition formula, and right-factor variable indexing in the first equation of Lemma 4.10) have compiling counterexamples and proved repairs documented in `## Formalization Notes`.

## Module Map

### Supporting Reusable Infrastructure (`PaperLib`)

- [`PaperLib/Algebra/HopfAlgebra/LocalityAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/HopfAlgebra/LocalityAlgebra.lean): Universe-polymorphic locality sets, polars, locality modules, locality tensor submodules, locality algebras, homomorphisms/equivalences, locality derivations, multi-differential/graded locality algebras, and genuinely non-full locality witnesses (`finThreeRat_nonFull_localityModule_witness`, `disjointCoord_nonFull_localityCommAlgebra_witness`).
- [`PaperLib/Algebra/HopfAlgebra/LocalityHopf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/HopfAlgebra/LocalityHopf.lean): Locality coalgebras, graded and connected locality coalgebras/bialgebras, locality Hopf algebras with Takeuchi alternating-convolution antipode (`takeuchiLocalityAntipode`), and locality multi-differential Hopf algebras.
- [`PaperLib/Algebra/HopfAlgebra/Antipode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/HopfAlgebra/Antipode.lean): Connected graded bialgebras, Takeuchi conilpotency, and connected graded Hopf algebra construction.

### Paper Formalization (`Papers/arxiv_2401_01372/`)

| Module | Coverage in `Shuffle_Hopf_AlgebraMZV.tex` | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv-2401.01372.lean`](Papers/arxiv_2401_01372/) | Umbrella export | Imports all 10 paper modules |
| [`ChenRational.lean`](Papers/arxiv_2401_01372/ChenRational.lean) | §3.1 (Chen fractions, MZV series, basis, Ex. 3.2, non-closure) | `ChenRatFunc`, `ChenIdx`, `chenEval`, `summable_chenSeries`, `chenSeries_eq_multipleZeta`, `linearIndependent_chenEval`, `ChenFractionSpace`, `chenBasis`, `chenEval_singleton_mul_singleton`, `chenEval_mul_not_mem_chenFractionSpace` |
| [`ChenWords.lean`](Papers/arxiv_2401_01372/ChenWords.lean) | §3.1, §3.3, §4.1 (`Q W`, `Q W_1`, `phi`, disjoint product, deconcatenation) | `InfWordShuffleAlgebra`, `DistinctWordSpace`, `phiLinearEquiv`, `chenEval_mul_eq_shuffle`, `phiLinearEquiv_mul_self_ne_shuffle`, `infWordDeconcat`, `infWordDeconcat_mul` |
| [`ChenDerivations.lean`](Papers/arxiv_2401_01372/ChenDerivations.lean) | §3.1, §3.3 (`\partial_i`, grading, `d_{i,j}`, differential generation) | `ratFuncNegPDeriv`, `chenPartial`, `chenWeightSubmodule`, `directSum_isInternal_chenWeightSubmodule`, `chenDiffDeriv`, `chenPartial_eq_sum_chenDiffDeriv`, `chenFrac_eq_prod_chenDiffDeriv_replicate_one` |
| [`ShuffleAlgebra.lean`](Papers/arxiv_2401_01372/ShuffleAlgebra.lean) | §1.1, §1.3 (`Q<x_0,x_1>x_1`, `rho`, Euler decomposition, weight grading) | `TwoLetterShuffleAlg`, `TwoLetterShuffleSubalg`, `twoLetterShuffleRetract`, `MzvShuffleAlgebra`, `rhoAlgEquiv`, `mzvVec_singleton_mul_singleton`, `euler_decomp_swapped_bounds_ne_two_one`, `mzvWeightSubmodule`, `mzvWeight_gradedAlgebra` |
| [`StuffleRelations.lean`](Papers/arxiv_2401_01372/StuffleRelations.lean) | §1.1, §1.2 (Stuffle algebra, `eq:sthhom`, Thm 1.1, `eq:sthhom2`, deconcatenation) | `MzvStuffleAlgebra`, `zetaStuffleHom`, `zetaShuffleHom`, `double_shuffle_relation`, `edsIdeal_le_ker_zetaStuffleReg`, `not_exists_commuting_reg_algHoms`, `indexDeconcat_not_mul_compat`, `twoLetterDeconcat_rho_three_not_mem` |
| [`RecursiveCoproduct.lean`](Papers/arxiv_2401_01372/RecursiveCoproduct.lean) | §2 (`\delta_i`, Remark 2.1, Lemma 2.2, `d:reccop`, Remark 2.4, Thm 2.5(i), Prop 2.6) | `mzvDelta`, `mzvDelta_one_not_derivation`, `mzvP`, `mzvShiftTensor`, `mzvCoprodStep`, `mzvCoprodStep_koszul_zero`, `recCoprod`, `recCoprod_comp_mzvDelta`, `recCoprod_unique` |
| [`ChenLocalityAlgebra.lean`](Papers/arxiv_2401_01372/ChenLocalityAlgebra.lean) | §3.1, §4.1 (Props 3.1, 3.3, Ex. 3.2, `eq:wordloc`, Prop 4.2) | `chenLocalityModule`, `instLocalityCommAlgebraChenFractionSpace`, `instLocalityMultiDiffAlgebraChenFractionSpace`, `instLocalityGradedAlgebraChenFractionSpace`, `distinctWordLocalityModule`, `phiLocalityAlgEquiv` |
| [`DescentMap.lean`](Papers/arxiv_2401_01372/DescentMap.lean) | §2 (9 examples, `\varepsilon_{\ge 1}`), §4.1 (Prop 4.1, Cor 4.4, Remark 4.5) | `recCoprod_one_two`, `recCoprod_one_one_two`, `mzvCounit`, `psiLocalityHom`, `piHom`, `piHom_eq_comp`, `piHom_surjective`, `piTensor`, `piTensor_listTensorLmul` |
| [`ChenLocalityHopf.lean`](Papers/arxiv_2401_01372/ChenLocalityHopf.lean) | §3.3 (Def 3.5, Prop 3.6, Prop 3.7, Thm 3.8) | `chenCoprod`, `chenCounit`, `chenCoprod_coassoc`, `chenCoprod_lmul`, `instLocalityBialgebraChenFractionSpace`, `instLocalityHopfAlgebraChenFractionSpace`, `instLocalityMultiDiffHopfAlgebraChenFractionSpace`, `chenFractionSpace_localityMultiDiffHopfAlgebra` |
| [`DescentHopf.lean`](Papers/arxiv_2401_01372/DescentHopf.lean) | §4.2, §4.3, §2 (Lemmas 4.6–4.7, Thm 4.8, Lemmas 4.9–4.11, Prop 4.12, Thm 2.5(ii)) | `chenCoprod_comp_chenRelabel`, `piTensor_chenCoprod_indep_vars`, `descCoprod`, `descCoprod_comp_pi`, `piHom_lmulTensor`, `desc_hopf_algebra_theorem`, `piHom_chenPartial_emb`, `lem_tensorpartialanddelta`, `descCoprod_comp_mzvDelta`, `descCoprod_eq_recCoprod`, `mzvShuffle_recCoprod_hopf_theorem` |

## Source-to-Lean Correspondence

| Paper Reference (`Shuffle_Hopf_AlgebraMZV.tex`) | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1.1, `eq:sthhom` (L448–453) | Admissible MZV double-shuffle diagram | `zetaStuffleHom`, `zetaShuffleHom`, `zetaShuffleHom_comp_rho`, `double_shuffle_relation` |
| §1.1, `eq:sthhom2` (L468–474) | Extended diagram over `MZV[T]` (formalization note) | `not_exists_commuting_reg_algHoms` |
| §1.1, Theorem 1.1 (`thm:eds`, L482–491) | Extended double shuffle ideal in `ker \zeta_\ast` | `zetaStuffleReg`, `edsIdeal`, `edsIdeal_le_ker_zetaStuffleReg` |
| §1.2 (L504–518) | Deconcatenation non-compatibility & non-pullback | `indexDeconcat_not_mul_compat`, `twoLetterDeconcat_rho_three`, `wordDeconcat_x0_sq_x1_terms_not_mem`, `twoLetterDeconcat_rho_three_not_mem` |
| §1.3 (L532–534) | Depth-1 Euler decomposition formula (repaired) | `mzvVec_singleton_mul_singleton`, `euler_decomp_literal_bound_nonpos_witness`, `euler_decomp_swapped_bounds_ne_two_one` |
| §2, `eq:deltadef` & Remark 2.1 (L571–596) | Operators `\delta_i`, `[2, 1]` examples, non-derivation witness | `mzvDelta`, `mzvDelta_one_two_one`, `mzvDelta_two_two_one`, `mzvDelta_three_two_one`, `mzvDelta_one_not_derivation` |
| §2, Lemma 2.2 (`l:comm`, L604–620) | Properties of `p_i = \delta_i - \delta_{i-1}` and `\delta_i` | `mzvP_mzvVec_of_le`, `mzvP_mzvVec_succ_length`, `mzvP_mzvVec_eq_zero`, `mzvP_comm`, `mzvDelta_eq_sum_mzvP`, `mzvDelta_comm`, `mzvVec_eq_prod_mzvP_replicate_one` |
| §2, Definition 2.3 (`d:reccop`, L643–664) | Shifted tensor & recursive coproduct `\Delta_{\ge 1}` | `mzvShiftTensor`, `mzvCoprodStep`, `recCoprod`, `recCoprod_one`, `recCoprod_replicate_one`, `recCoprod_set_succ` |
| §2, Remark 2.4 (`rk:twist`, L678–690) | Koszul twist specialization `f_i = (-1)^i d` | `mzvShiftTensor_koszul_zero`, `mzvCoprodStep_koszul_zero` |
| §2 (L694–729) | Explicit coproduct examples & counit `\varepsilon_{\ge 1}` | `recCoprod_one_one`, `recCoprod_one_two`, `recCoprod_one_two_step`, `recCoprod_one_one_two`, `mzvCounit` |
| §2, Theorem 2.5(i) & Proposition 2.6 (`thm:shuhopf`, `p:uniquecoproduct`, L731–778) | Well-definedness & uniqueness of `recCoprod` | `recCoprod_comp_mzvP`, `recCoprod_comp_mzvDelta`, `recCoprod_unique`, `recCoprod_eq_of_coderiv_delta` |
| §2, Theorem 2.5(ii) (`thm:shuhopf`, L735–736) | Connected graded Hopf algebra structure on `(\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \overline{\sha}, \Delta_{\ge 1}, 1, \varepsilon_{\ge 1})` | `recCoalgebraMzvShuffleAlgebra`, `recBialgebraMzvShuffleAlgebra`, `recIsConnectedGradedMzvShuffleAlgebra`, `recHopfAlgebraMzvShuffleAlgebra`, `mzvShuffle_recCoprod_hopf_theorem` |
| §3.1 (L797–858) | Chen fractions, MZV series, basis, Ex. 3.2, non-closure | `chenEval`, `summable_chenSeries`, `chenSeries_eq_multipleZeta`, `linearIndependent_chenEval`, `chenBasis`, `chenEval_singleton_mul_singleton`, `chenEval_mul_not_mem_chenFractionSpace` |
| §3.1, Proposition 3.1 (`prop:localchen`, L847–850) & Ex. 3.2 | Locality commutative algebra on `\mathbb{Q} F^{\mathrm{Ch}}` | `instLocalityCommAlgebraChenFractionSpace`, `chenFrac_singleton_lmul_singleton` |
| §3.1, Proposition 3.3 (`p:chenlocda`, L881–884) | Locality multi-differential graded algebra on `\mathbb{Q} F^{\mathrm{Ch}}` | `chenPartial_isLocalityDerivation`, `instLocalityMultiDiffAlgebraChenFractionSpace`, `instLocalityGradedAlgebraChenFractionSpace` |
| §3.2, Definition 3.4 (`de:ldha`, L897–957) | Locality coalgebras, bialgebras, Hopf algebras, multi-diff Hopf algebras | `Locality.LocalityCoalgebra`, `Locality.LocalityBialgebra`, `Locality.LocalityHopfAlgebra`, `Locality.LocalityMultiDiffHopfAlgebra` |
| §3.3, `eq:chenfractionpartial` (L962–971) | Differential generation of Chen fractions | `chenDiffDeriv`, `chenPartial_eq_sum_chenDiffDeriv`, `chenFrac_eq_prod_chenDiffDeriv_replicate_one` |
| §3.3, Definition 3.5 (`d:chencop`, L973–999) | Recursive coproduct `\Delta^{\mathrm{Ch}}` and `\Delta^{\mathrm{Ch}} \circ \partial_i` | `chenCoprod`, `chenCoprod_one`, `chenCoprod_chenFrac_unit`, `chenCoprod_chenFrac_incExp`, `chenCoprod_comp_chenPartial` |
| §3.3, Proposition 3.6 (`prop:Deltacoasso`, L1007–1066) | Locality multi-differential coalgebra structure | `chenCoprod_coassoc`, `chenCoprod_mem_polarLocalTensor`, `rTensor_chenCounit_comp_chenCoprod`, `lTensor_chenCounit_comp_chenCoprod` |
| §3.3, Proposition 3.7 (`lem:Deltahomomorphism`, L1068–1098) | Locality multiplicativity of `\Delta^{\mathrm{Ch}}` | `coeChenTensor_chenCoprod_lmul`, `chenCoprod_lmul`, `chenCoprod_listTensorLmul` |
| §3.3, Theorem 3.8 (`t:fchDeltalocalhopf`, L1100–1164) | Connected graded locality multi-differential Hopf algebra | `instLocalityBialgebraChenFractionSpace`, `instIsConnectedLocalityGradedBialgebraChenFractionSpace`, `instLocalityHopfAlgebraChenFractionSpace`, `instLocalityMultiDiffHopfAlgebraChenFractionSpace`, `chenFractionSpace_localityMultiDiffHopfAlgebra` |
| §4.1, Proposition 4.1 (`prop:psimorphism`, L1187–1199) | Locality homomorphism `\psi : \mathbb{Q} W_1 \to \mathbb{Q} 1 \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1` | `psiAlgHom`, `psiLocalityHom` |
| §4.1, Proposition 4.2 (`prop:phiisomorphism`, L1202–1213) & Remark 4.3 | Locality algebra isomorphism `\phi` & non-multiplicativity | `phiLinearEquiv`, `phiLocalityAlgEquiv`, `phiLinearEquiv_mul_self_ne_shuffle` |
| §4.1, Corollary 4.4 (`coro:pi`, L1225–1237) & Remark 4.5 | Descent morphism `\pi = \rho^{-1} \circ \psi \circ \phi` and `\pi \otimes \pi` | `piHom`, `piHom_eq_comp`, `piHom_surjective`, `piTensor`, `piTensor_listTensorLmul` |
| §4.2, Lemma 4.6 (`lem:nodependchoice`, L1241–1248) | Relabelling equivariance & variable independence | `chenCoprod_comp_chenRelabel`, `piTensor_chenCoprod_indep_vars` |
| §4.2, `eq:descop`, `eq:pidelta`, Lemma 4.7 (`lem:only 1`, L1250–1279) | Descended coproduct `\Delta'` and compatibility diagram | `descCoprod`, `descCoprod_comp_pi`, `piHom_lmulTensor`, `piTensor_chenCoprod_lmul_eq_descCoprod_mul` |
| §4.2, Theorem 4.8 (`t:deschopf`, L1281–1335) | Connected graded Hopf algebra structure for `\Delta'` | `instCoalgebraMzvShuffleAlgebra`, `instBialgebraMzvShuffleAlgebra`, `instIsConnectedGradedMzvWeight`, `instHopfAlgebraMzvShuffleAlgebra`, `desc_hopf_algebra_theorem` |
| §4.3, Lemma 4.9 (`lem:partialanddelta`, L1341–1373) | Commutation of `\pi` with `\partial_{\ell_i}` and `\delta_i` | `piHom_chenPartial_one`, `piHom_chenPartial_ofLists_le`, `piHom_chenPartial_ofLists_gt`, `piHom_chenPartial_emb` |
| §4.3, Lemma 4.10 (`lem:tensorpartialanddelta`, L1375–1426) | Tensor-derivation identities (repaired) | `lem_tensorpartialanddelta_literal_first_eq_ne`, `lem_tensorpartialanddelta` |
| §4.3, Lemma 4.11 (`lem:deltacommuteDeltage1`, L1428–1456) | Shifted coderivation property of `\delta_i` for `\Delta'` | `descCoprod_comp_mzvDelta`, `descCoprod_mzvDelta_apply` |
| §4.3, Proposition 4.12 (`p:copcompatible`, L1459–1466) | Identification `\Delta' = \Delta_{\ge 1}` | `descCoprod_replicate_one`, `descCoprod_eq_recCoprod`, `mzvShuffle_recCoprod_hopf_theorem` |

## Build & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2401_01372'
```
