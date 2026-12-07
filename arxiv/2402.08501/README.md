# On Verbal Subgroups of the Group of Automorphisms of Regular Rooted Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Costantino Delizia, Mikel E. Garciarena, and Marialaura Noce, *On verbal subgroups of the group of automorphisms of regular rooted trees* (`arXiv:2402.08501v1`, compiled source `survey.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of Costantino Delizia, Mikel E. Garciarena, and Marialaura Noce, *On verbal subgroups of the group of automorphisms of regular rooted trees* (`arXiv:2402.08501v1`, compiled source `survey.tex`), together with Lean 4 counterexample witnesses and the exact repairs formalized in `Papers/arxiv_2402_08501/`.

### 1. Theorem 20 (`survey.tex`, Section 4, lines 712–725): Missing Nontriviality Hypothesis

- **Compiled source claim**:
  > *"Let $\mathcal{T}$ be the $d$-adic tree, with $d\geq 3$ and odd. Then all fully invariant subgroups of $\mathrm{Aut}\,\mathcal{T}$ belong to the series $M_0 > M_1 > M_2 >\dots$, and they are verbal."*
- **Statement and proof discrepancy**:
  As stated, the theorem does not exclude the trivial subgroup $\{1\} \le \mathrm{Aut}\,\mathcal{T}_d$. For every $d \ge 3$, $\{1\}$ is fully invariant (preserved by every endomorphism) and verbal (defined by the identity word $w = 1$), yet $\{1\} \neq M_k$ for all $k \ge 0$ because the series $M_0 > M_1 > M_2 > \dots$ is strictly descending (`strictAnti_verbalSeries` gives $M_{k+1} < M_k$, so every $M_k$ is nontrivial). Correspondingly, the first step of the proof (`survey.tex`, lines 716–718) — asserting that for every $g \in G$ there exists $k_g \ge 0$ with $g \in M_{k_g} \setminus M_{k_g+1}$ — fails at $g = 1$ since $1 \in \bigcap_{k \ge 0} M_k$, leaving the index set $\{k_g : g \in G \setminus \{1\}\}$ empty when $G = \{1\}$.
- **Lean witness**:
  `Papers.arxiv_2402_08501.counterexample_theorem20_bot` (`Papers/arxiv_2402_08501/VerbalSubgroups.lean`) proves `IsFullyInvariant (⊥ : Subgroup (TreeAut (Fin 3)))`, verbality via a single finite-variable word, and `(⊥ : Subgroup (TreeAut (Fin 3))) ≠ verbalSeries 3 k` for every `k : ℕ`.
- **Formalization**:
  - `exists_unique_verbalSeries_eq_of_isFullyInvariant` adds the missing hypothesis `H ≠ ⊥` (`∃! k, H = verbalSeries d k`).
  - `isFullyInvariant_eq_bot_or_exists_unique_verbalSeries` gives the complete dichotomy `H = ⊥ ∨ ∃! k, H = verbalSeries d k`.
  - `exists_singleWord_of_isFullyInvariant` proves single-word verbality for every fully invariant subgroup `H` including `⊥`.

### 2. Composition Convention in $\mathrm{Aut}\,\mathcal{T}$ (`survey.tex`, Section 2, line 204 vs lines 238–251)

- **Compiled source claims**:
  Line 204 defines multiplication on $\mathrm{Aut}\,\mathcal{T}$ left-to-right via $(fg)(u) = g(f(u))$, while formulas `(f1)`–`(f4)` and `(power)` (lines 238–251) state:
  $$gh = (g_1 h_{\sigma^{-1}(1)}, \dots, g_d h_{\sigma^{-1}(d)})\sigma\tau, \qquad g^{-1} = (g_{\sigma(1)}^{-1}, \dots, g_{\sigma(d)}^{-1})\sigma^{-1}, \quad \text{etc.}$$
- **Internal contradiction**:
  Left-to-right composition $(fg)(u) = g(f(u))$ contradicts `(f1)` (and `(f2)`–`(f4)`, `(power)`), which require right-to-left function composition $(fg)(u) = f(g(u))$. Specifically, for $d = 3$, $g = (1, 1, 1)\sigma$ with $\sigma = (0\;1\;2)$, and $h = (h_0, 1, 1)$ with $h_0 = \mathrm{rootedPermHom}(\mathrm{swap}\;0\;1)$ (so $\tau = 1$ and $g, h$ are independent of multiplication convention), left-to-right composition maps $u = [2, 0]$ to $h(g([2, 0])) = h([0, 0]) = [0, 1]$, whereas `(f1)` evaluates to $(1, h_0, 1)\sigma$, which maps $[2, 0]$ to $[0, 0]$.
- **Lean witness**:
  `Papers.arxiv_2402_08501.counterexample_leftToRight_ne_f1` (`Papers/arxiv_2402_08501/WreathCalculus.lean`).
- **Formalized convention**:
  `TreeAut` uses right-to-left composition `(g * h) u = g (h u)`, making `(f1)`–`(f4)` and `(power)` hold identically (`wreathPair_mul`, `wreathPair_inv`, `wreathPair_conj_rootedPermHom`, `wreathPair_conj`, `wreathPair_comm`, `wreathPair_pow`).

### 3. Proof of Theorem 5 (`survey.tex`, Section 3, lines 350–358, 365–392)

- **Compiled source proof claims**:
  Line 350 sets $k_i = (\beta \alpha^{-1})(i)$ and line 351 asserts:
  $$(\alpha^{-1} \beta \alpha^{-1})(i) = (\beta \alpha^{-1})(\alpha^{-1}(i)) = k_{\alpha^{-1}(i)}.$$
  Line 358 then displays
  $$u u^y = \big(x_{k_1}^{-1} u_1^{\delta(k_1)} x_{k_{\alpha^{-1}(1)}}, \dots, u_1 x_{k_d}^{-1} u_1^{\delta(k_d)} x_{k_{\alpha^{-1}(d)}}\big),$$
  and lines 365–392 solve the resulting system recursively with $y_1 = x_{k_d}$.
- **Note**:
  1. In $\mathrm{Sym}(d)$, $(\alpha^{-1} \beta \alpha^{-1})(i) = \alpha^{-1}((\beta \alpha^{-1})(i)) = \alpha^{-1}(k_i)$, which differs from $k_{\alpha^{-1}(i)} = (\beta \alpha^{-1})(\alpha^{-1}(i))$ whenever $\alpha$ and $\beta$ do not commute. Inside Theorem 5's own construction for $d = 3, \sigma = 1$ ($\alpha = \mathrm{finRotate}\;3$, $\beta = \mathrm{swap}\;0\;1$), $\alpha \alpha^\beta = 1$ yet $(\alpha^{-1}\beta\alpha^{-1})(0) = 1 \neq 0 = (\beta\alpha^{-1})(\alpha^{-1}(0))$.
  2. Line 358 omits the first-level permutation $\alpha \alpha^\beta = \sigma$ on the RHS of $u u^y$ (violating membership in $\mathrm{St}(1)$ whenever $\sigma \neq 1$, e.g. when $\beta = 1$) and writes the wrong conjugator index $k_{\alpha^{-1}(i)}$ in place of $(\alpha^{-1} \beta \alpha^{-1})(i)$, which breaks the recursive coordinate equations (lines 365–392) and leaves the $y$-coordinate shift misaligned ($y_1 = x_{k_d}$ in line 392 corresponds to the $s$-th step along the inverse cycle $\alpha^{-1}$ rather than position $k_d$ directly unless indexed by `sIdx`).
- **Lean witness**:
  `Papers.arxiv_2402_08501.counterexample_theorem5_proof` (`Papers/arxiv_2402_08501/DerivedSubgroup.lean`), witnessing all three failures on `TreeAut (Fin 3)`.
- **Formalization**:
  The statement of Theorem 5 itself holds. `Papers/arxiv_2402_08501/DerivedSubgroup.lean` carries out the recursive construction using the exact conjugator index $(\alpha^{-1} * \beta * \alpha^{-1})\, i$ (`qEquiv`, `sIdx`, `nextH`, `stepX`), proving `commutator_eq_ker_parityHom` and `exists_mul_isSphericallyTransitive_of_mem_commutator` completely.

### 4. Proof of Lemma 9 (`survey.tex`, Section 3, lines 447–453): Cyclic Shift Map $\theta$ Is Not an Endomorphism

- **Compiled source proof claim**:
  Defines $\theta((x_1, x_2, \dots, x_d)\sigma) = (x_2, x_3, \dots, x_d, x_1)\sigma$ and writes *"Then $\theta \in \mathrm{End}(\mathrm{Aut}\,\mathcal{T})$ by (1), and the result follows."*
- **Note**:
  For $d \ge 3$, the coordinate-shift map $\theta$ fails to preserve multiplication whenever root permutations do not commute with the cyclic index shift $i \mapsto i + 1 \pmod d$. In `TreeAut (Fin 3)`, taking $g = (1, 1, 1)(0\;1)$ and $h = (y, 1, 1)$ with $y = (1, 1, 1)(0\;1)$ gives $\theta(g h) \neq \theta(g) \theta(h)$ in the first coordinate.
- **Lean witness**:
  `Papers.arxiv_2402_08501.counterexample_lemma9_theta_not_mulHom` (`Papers/arxiv_2402_08501/VerbalSubgroups.lean`).
- **Formalization**:
  The statement of Lemma 9 itself holds. `mem_endomorphicClosure_const_of_single` (`Papers/arxiv_2402_08501/EndomorphicClosure.lean`) proves it using inner automorphisms `rootedPermHom (Equiv.swap 0 k)`, which preserve the endomorphic closure directly.

### 5. Proof of Lemma 14 (`survey.tex`, Section 3, lines 576–577): Conjugation Product Calculation

- **Compiled source proof claim**:
  For $h = (1, \dots, 1)(1\;2\;3)$ and arbitrary $a \in \mathrm{Aut}\,\mathcal{T}$, sets $x = (a^{-1}, a, 1, \dots, 1)$ and asserts $h^x h^{-1} = (a, a^{-1}, 1, \dots, 1)$.
- **Note**:
  By formula `(f3)` (`wreathPair_conj`), conjugating $h = (1, \dots, 1)\sigma$ with $\sigma = (0\;1\;2)$ (in $0$-based indexing) by $x = (x_0, x_1, x_2, \dots, x_{d-1}) \in \mathrm{St}(1)$ gives
  $$h^x h^{-1} = (x_0^{-1} x_2,\, x_1^{-1} x_0,\, x_2^{-1} x_1,\, 1, \dots, 1) = (a,\, a^{-2},\, a,\, 1, \dots, 1),$$
  whose second and third coordinates disagree with $(a, a^{-1}, 1, \dots, 1)$ whenever $a \neq 1$.
- **Lean witness**:
  `Papers.arxiv_2402_08501.counterexample_lemma14_conj_ne` (`Papers/arxiv_2402_08501/VerbalSubgroups.lean`, for $d = 3$ and $a = \mathrm{rootedPermHom}(\mathrm{swap}\;0\;1)$).
- **Formalization**:
  The statement of Lemma 14 itself holds. `endomorphicClosure_eq_commutator_of_mem_commutator_not_mem_st1` (`Papers/arxiv_2402_08501/EndomorphicClosure.lean`) uses $x = (a^{-1}, 1, \dots, 1)$, for which $h^x h^{-1} = (a, a^{-1}, 1, \dots, 1)$ holds verbatim.

### 6. Full Invariance of $M_k$ (`survey.tex`, Section 4, line 601)

- **Compiled source claim**:
  > *"It is an immediate consequence of Lemma 12 and Lemma 14 that $M_k$ is a fully invariant subgroup of $\mathrm{Aut}\,\mathcal{T}$, for all $k\geq 0$."*
- **Justification and scope discrepancy**:
  Lemmas 12 and 14 only determine the endomorphic closures $\langle\langle g \rangle\rangle$ of elements $g \in M_0 \setminus M_1$ and $g \in M_1 \setminus M_2$ (and Lemma 14 excludes $d = 2, 4$); they do not prove that $M_k$ is closed under arbitrary endomorphisms of $\mathrm{Aut}\,\mathcal{T}$ for $k \ge 2$ (nor is full invariance claimed under the needed $d \ge 3$ odd hypothesis in line 601).
- **Formalization**:
  `isFullyInvariant_verbalSeries` (`Papers/arxiv_2402_08501/VerbalSubgroups.lean`) proves `IsFullyInvariant (verbalSeries d k)` for odd $d \ge 3$ and all $k \ge 0$ by induction on $k$ from Lemma 19 ($M_{2k+1} = M_{2k}^2$, $M_{2k+2} = M_{2k+1}^{e_d}$) and `isFullyInvariant_powerSubgroup` (since power subgroups of fully invariant subgroups are fully invariant, and $M_0 = \mathrm{Aut}\,\mathcal{T}_d$ is trivially fully invariant).

### 7. Proposition 15 (`survey.tex`, Section 4, lines 602–626): Uniform Tuple Notation and Level-$k$ Induction Gap

- **Compiled source statement and proof**:
  Line 603 writes $g = (g_1, \dots, g_{d^k}) \in M_k \setminus M_{k+1}$ across all $k \ge 0$, even though for $k = 1$ the element $g \in M_1 \setminus M_2$ does not lie in $\mathrm{St}(1)$. In the $M_{2k} \setminus M_{2k+1}$ case ($k \ge 1$, lines 608–617), the proof assumes $g_1 \cdots g_{d^k} \in \ker P$ across all $d^k$ coordinates at once and invokes level-$1$ Lemma 13 directly on $(g_1 g_2, g_1 g_2, 1, \dots, 1)$ to deduce $((\mathrm{Aut}\,\mathcal{T})' \times \stackrel{d^{k-1}}{\dots} \times (\mathrm{Aut}\,\mathcal{T})') \cap \mathrm{St}(k) = M_{2k}$ (for $k \ge 2$, $M_{2k}$ consists of $d^{k-1}$ independent blocks of $M_2$ at level $k - 1$, so level-$1$ Lemma 13 only yields $M_2$ in a single level-$1$ block without inductive descent).
- **Formalization**:
  `verbalSeries_le_endomorphicClosure_of_mem_sdiff` (`Papers/arxiv_2402_08501/VerbalSeries.lean`) separates the base cases $k = 0, 1, 2$ (Lemmas 12, 14, and 13 at level $1$) and handles all $k \ge 3$ cleanly by strong induction on $k$ via Lemma 10(iv) (`branchingProduct_endomorphicClosure_le_of_single`).

### 8. Proof of Lemma 8 (`survey.tex`, Section 3, lines 430–438): Omitted Trivial Coset

- **Compiled source proof**:
  Considers parity sequences $(\varepsilon_0, \varepsilon_1, \varepsilon_2, \dots) \in \prod_{i=0}^\infty \mathbb{Z}_2$ with at least one nonzero entry $\varepsilon_i \neq 0$, constructing an order-$2$ element $a$ via $(1\;2)^{\varepsilon_i}$, which omits the trivial coset $(\mathrm{Aut}\,\mathcal{T})' = \ker P$ corresponding to $(0, 0, 0, \dots)$ (for which the formula yields $a = 1$, of order $1$ rather than $2$).
- **Formalization**:
  `tauPair d` (`Papers/arxiv_2402_08501/ParityHom.lean`, defined as `((1\;2), (1\;2), 1, \dots, 1) \in \mathrm{St}(1)`) provides an explicit element of order $2$ in $\ker P$ (`orderOf_tauPair`, `tauPair_mem_ker_parityHom`), completing `exists_orderOf_two_in_coset_ker_parityHom` and `exists_orderOf_two_in_coset_commutator` across all cosets.

### 9. Minor Source Typographical Notes

- **Proof of Lemma 10(ii) (`survey.tex`, line 480)**: writes $x_{\sigma(1)}$ in the last coordinate of $g^x = (g_{\sigma(1)}^{x_{\sigma(1)}}, \dots, g_{\sigma(d)}^{x_{\sigma(1)}})$ instead of $x_{\sigma(d)}$ (`wreathPair_conj_mem_normalClosure` in `EndomorphicClosure.lean` proves the intended formula).
- **Proof of Lemma 17 (`survey.tex`, line 656)**: cites Lemma 10(iii) rather than Lemma 10(ii) when permuting coordinates of $(\tau, \dots, \tau, 1)$ to obtain $(\tau, 1, \tau, \dots, \tau)$ and $(1, \tau, \tau, \dots, \tau)$ (`VerbalPower.lean` uses `wreathPair_conj_mem_normalClosure`).
- **Proof of Lemma 19 (`survey.tex`, line 695)**: writes $\stackrel{d^k}{\dots}$ inside each of the $d^{k-1}$ inner blocks of $M_{2k+1}$ instead of $\stackrel{d}{\dots}$ (`VerbalSubgroups.lean` matches the exact $d^{k-1}$ blocks of size $d$).

## Source & Attribution

- **Title**: *On verbal subgroups of the group of automorphisms of regular rooted trees*
- **Author(s)**: Costantino Delizia, Mikel E. Garciarena, Marialaura Noce
- **Copyright**: Copyright © 2024 Costantino Delizia, Mikel E. Garciarena, Marialaura Noce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08501 (`arXiv:2402.08501`); arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This formalization proves every definition, lemma, proposition, corollary, and theorem in Sections 1–4 of `arXiv:2402.08501v1` (`2024-02-13`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. All formalizations live inside `namespace Papers.arxiv_2402_08501` and build directly on canonical regular rooted tree, branch-group, and verbal-subgroup carriers (`TreeAut`, `TreeAut.MealyAutomaton`, `TreeAut.wreathMulEquiv`, `TreeAut.levelStabilizer`, `TreeAut.branchingProduct`, `TreeAut.IsSphericallyTransitive`, `FreeGroup.evalWord`, `Group.verbalSubgroup`).

The headline classification result (Theorem 20) establishes that for odd $d \ge 3$, every **nontrivial** fully invariant subgroup $H \le \mathrm{Aut}\,\mathcal{T}_d$ equals $M_k$ (`verbalSeries d k`) for a unique $k \in \mathbb{N}$, and every fully invariant subgroup of $\mathrm{Aut}\,\mathcal{T}_d$ (including the trivial subgroup $\bot$, omitted in the paper's statement; see `## Formalization Notes`) is verbal and defined by a single finite-variable group word.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2402_08501.lean` | Public module root importing all submodules below |
| `Papers/arxiv_2402_08501/WreathCalculus.lean` | Wreath pairs, rooted permutations, formulas `(f1)`–`(f4)` & `(power)`, vertex portrait labels, level-stabilizer section isomorphisms $\psi_n$, depth-truncation limits, and composition-convention formalization note witness |
| `Papers/arxiv_2402_08501/AddingMachine.lean` | Conjugacy to inverses, adding machine $t$, cyclic renormalization of spherically transitive automorphisms, spinal full-cycle sequences, and commutator representations |
| `Papers/arxiv_2402_08501/PermPrelims.lean` | Trivial center of $\mathrm{Sym}(d)$ ($d \ge 3$), normal closure in $\mathrm{Alt}(d)$ ($d \neq 4$), and exact $2$-part of $\exp(\mathrm{Alt}(d))$ for odd $d \ge 3$ |
| `Papers/arxiv_2402_08501/PermCycleModel.lean` | Constructive cycle merging and explicit two-even-cycle sum-model factorizations |
| `Papers/arxiv_2402_08501/PermFullCycles.lean` | Factorization of any $\sigma \in \mathrm{Alt}(d)$ ($d \ge 2$) as a product of two $d$-cycles and as $\alpha \cdot \alpha^\beta$ |
| `Papers/arxiv_2402_08501/ParityHom.lean` | Level-parity epimorphism $P$, kernel description, surjectivity, and order-$2$ coset representatives |
| `Papers/arxiv_2402_08501/DerivedSubgroup.lean` | Proof of $(\mathrm{Aut}\,\mathcal{T}_d)' = \ker P$, binary-tree single-commutator corollary, wreath/coset descriptions, and Theorem 5 formalization note witness |
| `Papers/arxiv_2402_08501/EndomorphicClosure.lean` | Endomorphic closure, full invariance, lifting endomorphism $\overline{\varphi}$, and Lemmas 9–14 |
| `Papers/arxiv_2402_08501/VerbalSeries.lean` | Descending series $M_k$, strict monotonicity ($d \ge 3$), level characterizations, $\bigcap_k M_k = \{1\}$, and Proposition 15 |
| `Papers/arxiv_2402_08501/VerbalPower.lean` | Power subgroups, commutation with `TreeAut.branchingProduct`, and Lemmas 16–17 ($M_1 = M_0^2$, $M_2 = M_1^{e_d}$) |
| `Papers/arxiv_2402_08501/VerbalSubgroups.lean` | Lemmas 18–19 ($M_3 = M_2^2$, $M_{2k+1} = M_{2k}^2$, $M_{2k+2} = M_{2k+1}^{e_d}$), single-word verbality, Theorem 20, and formalization notes counterexamples |

## Source-to-Lean Result Correspondence

| Source Reference (`survey.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, line 164 (verbal $\implies$ fully invariant) | `isFullyInvariant_verbalSubgroup` |
| Section 2, portrait action, wreath formulas `(f1)`–`(f4)` & `(power)`, $\psi_n$ | `wreathPair`, `getElem_apply_eq_vertexLabel`, `eq_of_forall_vertexLabel_eq`, `levelSectionEquiv`, `wreathPair_mul`, `wreathPair_inv`, `wreathPair_conj`, `wreathPair_comm`, `wreathPair_pow` |
| Section 3, Lemma 1 (conjugacy to inverse) | `exists_paperConj_eq_inv`, `isConj_inv` |
| Section 3, adding machine & Lemma 2 (cyclic renormalization) | `addingMachine`, `addingMachine_eq_wreathPair`, `isSphericallyTransitive_iff_exists_paperConj_addingMachine`, `isSphericallyTransitive_iff_isConj_addingMachine` |
| Section 3, Lemma 3 (product of two spherically transitive elements) | `exists_paperComm_addingMachine_of_mul_isSphericallyTransitive`, `mem_commutator_of_mul_isSphericallyTransitive` |
| Section 3, Lemma 4 (spinal full-cycle criterion for spherical transitivity) | `isSphericallyTransitive_of_spinal_fullCycle_seq` |
| Section 3, parity epimorphism $P$ | `parityHom`, `parityHom_surjective`, `mem_ker_parityHom_wreathPair_iff`, `commutator_le_ker_parityHom` |
| Section 3, Theorem 5 ($(\mathrm{Aut}\,\mathcal{T})' = \ker P$) & line 401 | `commutator_eq_ker_parityHom`, `exists_mul_isSphericallyTransitive_of_mem_commutator`, `exists_paperComm_of_mem_commutator`, `mem_commutator_iff_exists_mul_isSphericallyTransitive`, `mem_commutator_iff_exists_paperComm_addingMachine` |
| Section 3, Corollary 6 (binary tree commutator representation $[t^{-1}, h]$) | `exists_paperComm_addingMachine_inv_of_mem_commutator` |
| Section 3, Remark 7 (recursive description of $(\mathrm{Aut}\,\mathcal{T})'$) | `mem_commutator_wreathPair_iff`, `commutator_eq_inter_st1_mul_alt` |
| Section 3, Lemma 8 (every coset of $(\mathrm{Aut}\,\mathcal{T})'$ contains an order-$2$ element) | `exists_orderOf_two_in_coset_commutator`, `exists_sq_eq_one_ne_one_in_coset_commutator` |
| Section 3, Lemma 9 (diagonal lift from single-coordinate element) | `mem_endomorphicClosure_const_of_single` |
| Section 3, Lemma 10 (properties of endomorphic and normal closures) | `endomorphicClosure_le_of_mem`, `wreathPair_conj_mem_normalClosure`, `wreathPair_zpow_pm_one_mem_normalClosure`, `branchingProduct_endomorphicClosure_le_of_single` |
| Section 3, Lemma 11 (generation of $(\mathrm{Aut}\,\mathcal{T})' \cap \mathrm{St}(1)$ from equal-pair tuples) | `commutator_inf_st1_le_endomorphicClosure_of_pair` |
| Section 3, Lemma 12 (endomorphic closure outside $(\mathrm{Aut}\,\mathcal{T})'$) | `endomorphicClosure_eq_top_of_not_mem_commutator` |
| Section 3, Lemma 13 (equal first two coordinates outside $(\mathrm{Aut}\,\mathcal{T})'$) | `commutator_inf_st1_le_endomorphicClosure_pair` |
| Section 3, Lemma 14 (endomorphic closure in $(\mathrm{Aut}\,\mathcal{T})' \setminus \mathrm{St}(1)$) | `endomorphicClosure_eq_commutator_of_mem_commutator_not_mem_st1` |
| Section 4, series $M_k$ and Proposition 15 ($M_k \le \langle\langle g \rangle\rangle$ for $g \in M_k \setminus M_{k+1}$) | `verbalSeries`, `strictAnti_verbalSeries`, `verbalSeries_two_mul_add_two_eq_inf`, `iInf_verbalSeries_eq_bot`, `verbalSeries_le_endomorphicClosure_of_mem_sdiff` |
| Section 4, Lemma 16 ($M_1 = M_0^2$) | `verbalSeries_one_eq_powerSubgroup_zero` |
| Section 4, Lemma 17 ($M_2 = M_1^{e_d}$) | `verbalSeries_two_eq_powerSubgroup_one` |
| Section 4, Lemma 18 ($M_3 = M_2^2$) | `verbalSeries_three_eq_powerSubgroup_two` |
| Section 4, Lemma 19 ($M_{2k+1} = M_{2k}^2$ and $M_{2k+2} = M_{2k+1}^{e_d}$) | `verbalSeries_two_mul_add_one_eq_powerSubgroup`, `verbalSeries_two_mul_add_two_eq_powerSubgroup` |
| Section 4, Theorem 20 (repaired for nontrivial subgroups) | `isFullyInvariant_verbalSeries`, `powerSubgroup_verbalSubgroup`, `exists_singleWord_verbalSeries`, `exists_unique_verbalSeries_eq_of_isFullyInvariant`, `isFullyInvariant_eq_bot_or_exists_unique_verbalSeries`, `exists_singleWord_of_isFullyInvariant`, `fullyInvariant_classification_theorem` |
