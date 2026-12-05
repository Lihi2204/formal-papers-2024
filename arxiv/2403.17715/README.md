# A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$ (`arXiv:2403.17715v1`)

Lean 4 formalization of Sarula Chang, Jianxi Li, and Yirong Zheng, *"A characterization on trees
$T$ with $m(T, \lambda)=p(T)-2$"*, `arXiv:2403.17715v1`
(`p-2-0325.tex`).

All declarations live in `namespace Papers.arxiv_2403_17715` and compile with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Upfront Scope & Refuted Claims**:
In `arXiv:2403.17715v1`, all definitions, Section 1–2 preliminary bounds and structural results
(**Theorem 1.1** (`\label{1.1}`, general connected non-cycle graphs `theorem1_1` as well as trees
`theorem1_1_tree_eigenvalueMultiplicity_le`), **Problem 1.2** (`\label{p1-2}`), the full
bidirectional **Theorem 1.3** (`\label{1.3}`, `theorem1_3`), and **Lemmas 2.1–2.4**
(`\label{2.1}`–`\label{2.4}`)), **Claim 1**, unconditional **Claim 2** (`claim2`), the
Parter-vertex repair of **Claim 3**, the **"If" ($\Longleftarrow$) direction of Theorem 1.4
(`\label{1.40}`)** (`theorem1_4_if`), the **repaired "If" direction of Theorem 1.5 (`\label{1.4}`)**
on `InGammaTwoRepaired` across all $\lambda \in \mathbb{R}$ and $k \ge 0$ (`theorem1_5_if`), and
the **unmodified literal "If" direction of Theorem 1.5 at $\lambda = 0$** (`theorem1_5_if_at_zero`)
are formalized and proved in full. However, the **"Only if" ($\implies$) necessity directions (and
`↔` equivalences) of Theorem 1.4 (`\label{1.40}`, `p-2-0325.tex:202-207`) and Theorem 1.5
(`\label{1.4}`, `p-2-0325.tex:209-215`)**, the **literal "If" ($\Longleftarrow$) direction of
Theorem 1.5 (`\label{1.4}`)** on unmodified `InGammaTwo` at $\lambda \neq 0$, and the unquantified
statement of **Claim 3 (`p-2-0325.tex:571-572`)** do not hold as stated in `arXiv:2403.17715v1`.
We formalize explicit counterexamples, machine-checked disproofs
(`Papers.arxiv_2403_17715.not_theorem1_4`, `Papers.arxiv_2403_17715.not_theorem1_4_only_if`,
`Papers.arxiv_2403_17715.not_theorem1_5`, `Papers.arxiv_2403_17715.not_theorem1_5_only_if`,
`Papers.arxiv_2403_17715.not_theorem1_5_if`, `Papers.arxiv_2403_17715.not_claim3`,
`Papers.arxiv_2403_17715.not_claim3_witness`), and standing-hypothesis non-vacuity theorems in
`Papers/arxiv-2403.17715/Counterexamples.lean`, omit the refuted "Only if" directions of
Theorem 1.4 (`\label{1.40}`) and Theorem 1.5 (`\label{1.4}`), and prove all sound results and
repaired sufficiency theorems in `Papers/arxiv-2403.17715/Section3Claims.lean` and
`Papers/arxiv-2403.17715/MainProofs.lean`.

---

## Refuted Key Results

All disproof and non-vacuity theorems are proved in
`Papers/arxiv-2403.17715/Counterexamples.lean` under standard Lean axioms on canonical
`SimpleGraph` carriers:

- **Theorem 1.4 (`\label{1.40}`, `p-2-0325.tex:202-207`, `arXiv:2403.17715v1`, "Only if" proof at `p-2-0325.tex:427-454`)** — disproved by `Papers.arxiv_2403_17715.not_theorem1_4` and `Papers.arxiv_2403_17715.not_theorem1_4_only_if` with standing-hypothesis non-vacuity `Papers.arxiv_2403_17715.theorem1_4_standing_nonvacuous` (see `## Formalization Notes` §1). The star graph $K_{1,3}$ (`balancedTree 1 ![3]`) is a tree on $4$ vertices with $p(K_{1,3}) = 3$, $\gamma(K_{1,3}) = 1$, and characteristic polynomial $\chi(K_{1,3}, x) = x^2 (x^2 - 3)$, so $\lambda = \sqrt{3}$ is an eigenvalue of multiplicity $m(K_{1,3}, \sqrt{3}) = 1 = p(K_{1,3}) - 2$. Deleting its unique major vertex leaves three $1$-vertex components $P_1$; belonging to $\Gamma^2_0(\lambda)$ would require $P_1$ to arise from $P_2 \in \Gamma_0(\lambda)$ with $(m + 1) \mid (2 + 1) = 3$, giving $m = 2$ and $\lambda \in \{1, -1\}$, whereas $\sqrt{3} = 2\cos(\pi/6)$ has $m = 5$. Thus $K_{1,3} \notin \Gamma^2_1(\sqrt{3})$. Downstream results not formalized (depend on refuted Theorem 1.4 `\label{1.40}` "Only if"): Theorem 1.4 (`\label{1.40}`) "Only if" ($\implies$) direction and `↔` equivalence (`Papers.arxiv_2403_17715.theorem1_4_if` proves the valid "If" direction).
- **Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215`, `arXiv:2403.17715v1`, literal "If" direction at $\lambda \neq 0$)** — disproved on unmodified `InGammaTwo` by `Papers.arxiv_2403_17715.not_theorem1_5_if` and `Papers.arxiv_2403_17715.not_theorem1_5_if_witness` with standing-hypothesis non-vacuity `Papers.arxiv_2403_17715.theorem1_5_if_standing_nonvacuous` (see `## Formalization Notes` §2). The $9$-vertex tree $T_9$ (`theorem1_5IfCounterexample := bridgeJoin (balancedTree 1 ![3]) (pathGraph 5) k13Leaf0 2`) has $p(T_9) = 4 \ge 4$, $\gamma(T_9) = 2$, $\lambda = 1 = 2\cos(\pi/3)$ as a simple eigenvalue ($m(T_9, 1) = 1$), and $T_9 \in \Gamma^2_2(1)$ (deleting $w_2 = \mathrm{inr}\ 2$ yields $K_{1,3} \in \Gamma^2_1(1)$ in Branch (1) and two copies of $P_2 \in \Gamma_0(1)$), yet $m(T_9, 1) = 1 \neq 2 = p(T_9) - 2$. Repaired across all $\lambda \in \mathbb{R}$ and $k \ge 0$ by `Papers.arxiv_2403_17715.InGammaTwoRepaired` (`Papers.arxiv_2403_17715.theorem1_5_if`), and proved unconditionally on unmodified `InGammaTwo` at $\lambda = 0$ (`Papers.arxiv_2403_17715.theorem1_5_if_at_zero`).
- **Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215`, `arXiv:2403.17715v1`, "Only if" proof at `p-2-0325.tex:540-650`)** — disproved by `Papers.arxiv_2403_17715.not_theorem1_5` and `Papers.arxiv_2403_17715.not_theorem1_5_only_if` with standing-hypothesis non-vacuity `Papers.arxiv_2403_17715.theorem1_5_standing_nonvacuous` (see `## Formalization Notes` §3). The $6$-vertex double-star tree $T_6$ (`doubleStarSix := bridgeJoin (pathGraph 3) (pathGraph 3) 1 1`) is a tree with $p(T_6) = 4 \ge 4$, $\gamma(T_6) = 2$, and characteristic polynomial $\chi(T_6, x) = x^2 (x^4 - 5x^2 + 4)$, so $m(T_6, 0) = 2 = p(T_6) - 2$. At either major vertex $w$ of $T_6$, the components of $T_6 - w$ are two copies of $P_1$ and one copy of $P_3$ attached at its center; every component of $T_6 - w$ has major count $\gamma = 0$, whereas every branch of $\Gamma^2_2(0)$ and of `InGammaTwoRepaired 2 0` requires a component $C_1$ with $\gamma(C_1) = 1$, contradicting `p-2-0325.tex:606-608`. Hence $T_6 \notin \Gamma^2_2(0)$ (`not_inGammaTwo_two_zero_doubleStarSix`) and $T_6 \notin \mathrm{InGammaTwoRepaired}\ 2\ 0$ (`not_inGammaTwoRepaired_two_zero_doubleStarSix`). Downstream results not formalized (depend on refuted Theorem 1.5 `\label{1.4}` "Only if"): Theorem 1.5 (`\label{1.4}`) "Only if" ($\implies$) direction and `↔` equivalence.
- **Claim 3 (`p-2-0325.tex:571-583`, `arXiv:2403.17715v1`)** — disproved by `Papers.arxiv_2403_17715.not_claim3` and `Papers.arxiv_2403_17715.not_claim3_witness` with standing-hypothesis non-vacuity `Papers.arxiv_2403_17715.claim3_standing_nonvacuous` (see `## Formalization Notes` §4). The $8$-vertex tree $T_8$ (`claim3CounterexampleTree := bridgeJoin (pathGraph 3) (pathGraph 5) 1 2`) is a tree with $p(T_8) = 4 \ge 4$, $\gamma(T_8) = 2$, and characteristic polynomial $\chi(T_8, x) = x^2 (x^6 - 7x^4 + 13x^2 - 7)$, so $m(T_8, 0) = 2 = p(T_8) - 2$. At the peripheral major vertex $w = \mathrm{inr}\ 2$ (center of $P_5$, degree $3$), $T_8 - w$ consists of two path-components isomorphic to $P_2$ and one path-component isomorphic to $P_3$ (giving $m(T_8 - w, 0) = 1 = m(T_8, 0) - 1$), and both $P_2$ components satisfy $m(P_2, 0) = 0 = p(P_2) - 2 \ne p(P_2) - 1$. Adding the Parter-vertex hypothesis $m(T - w, \lambda) = m(T, \lambda) + 1$ repairs Claim 3 (`Papers.arxiv_2403_17715.claim3_repaired_of_parter_vertex`). Downstream results not formalized (depend on refuted Claim 3): Theorem 1.5 (`\label{1.4}`) "Only if" Case 2 (`p-2-0325.tex:621-650`).

---

## Module Map

| Module | Lines | Description |
|:--- |:---: |:--- |
| `Papers/arxiv-2403.17715.lean` | 67 | Umbrella module re-exporting all 9 modules in `Papers.arxiv_2403_17715` |
| `Papers/arxiv-2403.17715/Defs.lean` | 672 | Graph invariants (`IsEigenvalue`, `numComponents`, `SimpleGraph.cyclomaticNumber`, `IsPendantVertex`, `IsQuasiPendantVertex`, `IsMajorVertex`, `pendantCount`, `majorCount`, `IsExtremalMultiplicity`, `SimpleGraph.deleteVertex` from `PaperLib.Combinatorics.Domination.Contraction`, `deleteVertices`) and inductive tree families (`IsCosineParam`, `InGammaZero`, `InGammaTwoZero`, `InGamma`, `InGammaTwo`, `InGammaTwoRepaired`) |
| `Papers/arxiv-2403.17715/Counterexamples.lean` | 1229 | Concrete counterexamples ($K_{1,3}$, $T_6$, $T_8$, $T_9$), non-vacuity witnesses, and disproofs of Theorem 1.4 ("Only if"), Theorem 1.5 ("Only if" and literal "If" at $\lambda = 1$), and Claim 3 |
| `Papers/arxiv-2403.17715/IntroBounds.lean` | 728 | Path graph degree invariants, Lemma 2.4 (`\label{2.4}`), $\Gamma_0(\lambda)$ and $\Gamma^2_0(\lambda)$ eigenvalue multiplicities, and the tree case of Theorem 1.1 (`\label{1.1}`) |
| `Papers/arxiv-2403.17715/WangBound.lean` | 895 | General Theorem 1.1 (`\label{1.1}`, `theorem1_1`) for connected non-cycle graphs with at least two vertices and cycle multiplicity bounds |
| `Papers/arxiv-2403.17715/Preliminaries.lean` | 701 | Connected-component eigenspace decomposition, vertex-deletion rank-nullity and Cauchy interlacing, and Lemma 2.2 (`\label{2.2}`) |
| `Papers/arxiv-2403.17715/Section3Claims.lean` | 1017 | Neighbor–component bijection, pendant-count branch decomposition, tree leaf-degree-excess identity, `isPathGraph_of_isTree_of_majorCount_eq_zero`, `exists_peripheral_isMajorVertex`, Claim 1, unconditional Claim 2 (`claim2`), and Parter-vertex amended Claim 3 |
| `Papers/arxiv-2403.17715/GammaTrees.lean` | 747 | Lemma 2.1 (`\label{2.1}`, Parter–Wiener theorem parts (i), (ii), (iii)), Lemma 2.3 (`\label{2.3}`), and the "If" direction of Theorem 1.3 (`\label{1.3}`) for $\Gamma_k(\lambda)$ |
| `Papers/arxiv-2403.17715/WongCharacterization.lean` | 389 | Necessity ("Only if") direction and full bidirectional Theorem 1.3 (`\label{1.3}`, `theorem1_3_only_if`, `theorem1_3`) |
| `Papers/arxiv-2403.17715/MainProofs.lean` | 902 | Structural properties of $\Gamma^2_k(\lambda)$ / `InGammaTwoRepaired`, sufficiency proofs of Theorem 1.4 (`\label{1.40}`) and Theorem 1.5 (`\label{1.4}`) via `InGammaTwoRepaired` and unconditionally on `InGammaTwo` at $\lambda = 0$, and concrete non-vacuity witnesses |

---

## Fidelity Table

| Paper Item | Source Location | Lean Declaration | Module | Carrier / Signature | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eigenvalue & multiplicity $m(G, \lambda)$ | `p-2-0325.tex:99-101` | `SimpleGraph.eigenvalueMultiplicity`, `Papers.arxiv_2403_17715.IsEigenvalue` | `Defs.lean` | `SimpleGraph V → ℝ → ℕ`, `SimpleGraph V → ℝ → Prop` | Formalized | Built on `PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum` |
| Cyclomatic number $c(G) = \|E(G)\| - \|V(G)\| + \omega(G)$ | `p-2-0325.tex:103-105` | `Papers.arxiv_2403_17715.numComponents`, `SimpleGraph.cyclomaticNumber` | `Defs.lean` | `SimpleGraph V → ℕ` | Formalized | Uses canonical `PaperLib.Combinatorics.SimpleGraph.CycleSpace` |
| Pendant, quasi-pendant, and major vertices; $p(G)$, $\gamma(G)$ | `p-2-0325.tex:333-342` | `IsPendantVertex`, `IsQuasiPendantVertex`, `IsMajorVertex`, `strictPendantCount`, `pendantCount`, `majorCount` | `Defs.lean` | `SimpleGraph V → V → Prop`, `SimpleGraph V → ℕ` | Formalized | Bridges to `SimpleGraph.IsPendant` and models $p(K_1) = 2$ (`p-2-0325.tex:338-341`) |
| Induced vertex deletion $G - x$, $G - S$ | `p-2-0325.tex:345-348` | `SimpleGraph.deleteVertex`, `SimpleGraph.Iso.deleteVertex`, `Papers.arxiv_2403_17715.deleteVertices` | `Defs.lean` | `SimpleGraph {u : V // u ≠ v}`, `SimpleGraph {u : V // u ∉ S}` | Formalized | Reuses canonical `PaperLib.Combinatorics.Domination.Contraction` (`SimpleGraph.deleteVertex`) |
| Theorem 1.1 (`\label{1.1}`, general connected non-cycle bound) | `p-2-0325.tex:112-115, 139-141` | `theorem1_1`, `theorem1_1_recovers_tree`, `tree_eigenvalueMultiplicity_le_pendantCount_sub_one`, `theorem1_1_tree_eigenvalueMultiplicity_le` | `WangBound.lean`, `IntroBounds.lean` | `G.Connected → 2 ≤ Fintype.card V → ¬ IsCycleGraph G → G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1` | Proved | General connected non-cycle bound proved via cycle-deletion induction; tree case proved directly and recovered |
| Problem 1.2 (`\label{p1-2}`) | `p-2-0325.tex:120-124` | `Papers.arxiv_2403_17715.IsExtremalMultiplicity`, `Papers.arxiv_2403_17715.InGamma.isExtremalMultiplicity`, `inGamma_one_zero_k13` | `Defs.lean`, `GammaTrees.lean`, `MainProofs.lean` | `SimpleGraph V → ℝ → Prop` | Proved | Extremal tree family $\Gamma_k(\lambda)$ satisfies $m(T, \lambda) = 2c(T) + p(T) - 1$; witnessed on $K_{1,3}$ |
| Theorem 1.3 (`\label{1.3}`) & $\Gamma_k(\lambda)$ | `p-2-0325.tex:161-185` | `IsCosineParam`, `InGammaZero`, `InGamma`, `theorem1_3_if_inGamma`, `theorem1_3_only_if`, `theorem1_3`, `InGamma.exists_isCosineParam`, `InGamma.majorCount_eq` | `Defs.lean`, `GammaTrees.lean`, `WongCharacterization.lean` | `T.eigenvalueMultiplicity lam = pendantCount T - 1 ↔ (∃ i m, IsCosineParam i m lam) ∧ InGamma (majorCount T) lam T` | Proved | Full bidirectional characterization proved under standard Lean axioms |
| Theorem 1.4 (`\label{1.40}`, "If" direction) | `p-2-0325.tex:202-207, 403-425` | `Papers.arxiv_2403_17715.theorem1_4_if`, `theorem1_4_if_of_zero`, `inGammaTwoRepaired_one_zero_witness` | `MainProofs.lean` | `InGammaTwo 1 lam T → IsEigenvalue T lam → T.eigenvalueMultiplicity lam = pendantCount T - 2` | Proved | Covers both 3-component $\Gamma^2_0(\lambda)$ and mixed $\Gamma^2_0(\lambda)/\Gamma_0(\lambda)$ cases; unconditional at $\lambda = 0$ |
| Theorem 1.4 (`\label{1.40}`, "Only if" direction) | `p-2-0325.tex:202-207, 427-454` | `Papers.arxiv_2403_17715.not_theorem1_4_only_if`, `Papers.arxiv_2403_17715.not_theorem1_4`, `Papers.arxiv_2403_17715.theorem1_4_standing_nonvacuous` | `Counterexamples.lean` | Disproof theorem + non-vacuity witness on $K_{1,3}$ at $\lambda = \sqrt{3}$ | Refuted | Refuted under all standing hypotheses; see `## Formalization Notes` |
| Theorem 1.5 (`\label{1.4}`, literal "If" direction) & $\Gamma^2_k(\lambda)$ | `p-2-0325.tex:209-291, 456-539` | `InGammaTwoZero`, `InGammaTwo`, `InGammaTwoRepaired`, `not_theorem1_5_if`, `theorem1_5_if_at_zero`, `theorem1_5_if`, `theorem1_4_if_of_four_le_pendantCount`, `inGammaTwoRepaired_one_zero_witness`, `inGammaTwoRepaired_two_zero_witness` | `Defs.lean`, `Counterexamples.lean`, `MainProofs.lean` | Disproof of literal `InGammaTwo` at $\lambda = 1$ ($T_9$) + proved on `InGammaTwoRepaired` (all $\lambda, k$) and `InGammaTwo k 0` | Refuted & Repaired | Literal `InGammaTwo` fails at $\lambda = 1$ ($T_9$); repaired by `InGammaTwoRepaired` across all $\lambda, k$ and proved on unmodified `InGammaTwo` at $\lambda = 0$ |
| Theorem 1.5 (`\label{1.4}`, "Only if" direction) | `p-2-0325.tex:209-215, 540-650` | `Papers.arxiv_2403_17715.not_theorem1_5_only_if`, `Papers.arxiv_2403_17715.not_theorem1_5`, `not_inGammaTwoRepaired_two_zero_doubleStarSix`, `Papers.arxiv_2403_17715.theorem1_5_standing_nonvacuous` | `Counterexamples.lean` | Disproof theorem + non-vacuity witness on $T_6$ at $\lambda = 0$ | Refuted | Refuted under all standing hypotheses even for `InGammaTwoRepaired`; see `## Formalization Notes` |
| Lemma 2.1 (`\label{2.1}`, Parter–Wiener theorem) | `p-2-0325.tex:357-364` | `lemma2_1_exists_parter_vertex_two_components`, `lemma2_1_part1`, `lemma2_1_part2`, `lemma2_1_part3`, `lemma2_1_part2_of_inGamma` | `GammaTrees.lean` | Parter vertex $m(T - w, \lambda) = m(T, \lambda) + 1$ and active component bounds for parts (i), (ii), (iii) | Proved | Proved via minimal root-distance support of kernel eigenvectors |
| Lemma 2.2 (`\label{2.2}`) | `p-2-0325.tex:366-368` | `Papers.arxiv_2403_17715.lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff`, `Papers.arxiv_2403_17715.lemma2_2` | `Preliminaries.lean` | `(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ↔ ...` | Proved | Full `↔` characterization via rank-nullity and neighbor-sum orthogonality |
| Lemma 2.3 (`\label{2.3}`) | `p-2-0325.tex:374-383` | `Papers.arxiv_2403_17715.eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one`, `Papers.arxiv_2403_17715.lemma2_3_deleteVertex_pendant`, `Papers.arxiv_2403_17715.lemma2_3` | `GammaTrees.lean` | `InGamma k lam T → IsEigenvalue T lam ∧ ∀ v, IsPendantVertex T v → ...` | Proved | Proved both for all $T \in \Gamma_k(\lambda)$ and for all trees with $m(T, \lambda) = p(T) - 1$ |
| Lemma 2.4 (`\label{2.4}`) | `p-2-0325.tex:385-388` | `Papers.arxiv_2403_17715.lemma2_4_eigenvalueMultiplicity_pathGraph_le_one`, `Papers.arxiv_2403_17715.lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_iff` | `IntroBounds.lean` | `(pathGraph n).eigenvalueMultiplicity lam = 1 ↔ IsEigenvalue (pathGraph n) lam` | Proved | Proved via strict monotonicity of `pathAdjEigenvalue` |
| Claim 1 (`p-2-0325.tex:543-546`) | `p-2-0325.tex:543-546` | `Papers.arxiv_2403_17715.claim1_deleteVertex_eigenvalueMultiplicity_pos`, `Papers.arxiv_2403_17715.claim1_isEigenvalue_deleteVertex` | `Section3Claims.lean` | `1 ≤ (deleteVertex T v).eigenvalueMultiplicity lam` | Proved | Direct corollary of Cauchy interlacing for $p(T) \ge 4$ |
| Claim 2 (`p-2-0325.tex:549-569`) | `p-2-0325.tex:549-569` | `Papers.arxiv_2403_17715.claim2`, `Papers.arxiv_2403_17715.claim2_of_deleteVertex_multiplicity_ge`, `Papers.arxiv_2403_17715.claim2_component_eigenvalueMultiplicity_bounds` | `Section3Claims.lean` | `pendantCount C - 2 ≤ m(C, lam) ≤ pendantCount C - 1` | Proved | Proved unconditionally (`claim2`) under Section 3 hypotheses and in Parter-vertex forms |
| Claim 3 (`p-2-0325.tex:571-583`) | `p-2-0325.tex:571-583` | `not_claim3`, `not_claim3_witness`, `claim3_standing_nonvacuous`, `claim3_repaired_of_parter_vertex`, `claim3_repaired_of_parter_vertex_of_eq` | `Counterexamples.lean`, `Section3Claims.lean` | Disproof for unquantified peripheral $w$ + proved repair for Parter vertex $w$ | Refuted & Repaired | Both the counterexample on $T_8$ and the Parter-vertex repair are proved |

---

## Formalization Notes

This document records mathematical issues identified during the Lean 4 formalization of Sarula
Chang, Jianxi Li, and Yirong Zheng, *"A characterization on trees $T$ with
$m(T, \lambda)=p(T)-2$"*, `arXiv:2403.17715v1` (`p-2-0325.tex`).
All counterexamples, standing-hypothesis non-vacuity witnesses, disproof theorems, and repaired
statements are formalized under standard Lean axioms in `Papers/arxiv-2403.17715/`.

---

### 1. Theorem 1.4 (`\label{1.40}`, `p-2-0325.tex:202-207`, "Only if" proof at `p-2-0325.tex:427-454`)

- **Compiled claim in `arXiv:2403.17715v1`**:
  Let $T$ be a tree with $p(T) = 3$ and $\lambda$ be an eigenvalue of $T$. Then
  $m(T, \lambda) = p(T) - 2 = 1$ if and only if $T \in \Gamma^2_1(\lambda)$, where
  $\Gamma^2_1(\lambda)$ is defined with respect to $\lambda = 2\cos\frac{i\pi}{m+1}$ for coprime
  positive integers $1 \le i \le m$ (`p-2-0325.tex:219-241`).
- **Source of the discrepancy**:
  In Case 2 of the "Only if" proof (`p-2-0325.tex:449-453`), when $m(T - w_1, \lambda) = 0$ for the
  unique major vertex $w_1$ of $T$, the proof concludes from $m(T_r, \lambda) = 0$ ($r = 1, 2, 3$)
  that each path-component $T_r$ of $T - w_1$ belongs to $\Gamma^2_0(\lambda)$. However,
  $\Gamma^2_0(\lambda)$ consists only of paths obtained by deleting a pendant vertex from a path
  $P_n \in \Gamma_0(\lambda)$, i.e., $(m + 1) \mid (n + 1)$ where
  $\lambda = 2\cos\frac{i\pi}{m+1}$ (`p-2-0325.tex:172, 226-227`). In general, an eigenvalue
  $\lambda$ of $T$ with $m(T - w_1, \lambda) = 0$ need not have a denominator $m + 1$ matching the
  lengths of the components $T_r$.
- **Counterexample and machine-checked disproof**:
  Let $T = K_{1,3}$ (`balancedTree 1 ![3]`) and $\lambda = \sqrt{3}$. Then $T$ is a tree on $4$
  vertices with $p(T) = 3$, $\gamma(T) = 1$, and characteristic polynomial
  $\chi(K_{1,3}, x) = x^2 (x^2 - 3)$, so $\lambda = \sqrt{3}$ is a simple eigenvalue
  ($m(K_{1,3}, \sqrt{3}) = 1 = p(K_{1,3}) - 2$). However, deleting the unique major vertex of
  $K_{1,3}$ leaves three $1$-vertex components $P_1$. For $P_1$ to belong to $\Gamma^2_0(\lambda)$,
  it would have to come from deleting a pendant vertex of $P_2 \in \Gamma_0(\lambda)$, requiring
  $2 \equiv m \pmod{m+1}$ (so $m + 1 = 3$, $m = 2$), which only permits
  $\lambda \in \{2\cos(\pi/3), 2\cos(2\pi/3)\} = \{1, -1\}$, whereas $\sqrt{3} = 2\cos(\pi/6)$ has
  $m = 5$. Thus $K_{1,3} \notin \Gamma^2_1(\sqrt{3})$.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2403_17715.theorem1_4_standing_nonvacuous`
  - Disproof of the "Only if" direction and `↔` equivalence:
    `Papers.arxiv_2403_17715.not_theorem1_4_only_if`,
    `Papers.arxiv_2403_17715.not_theorem1_4`
  - Verified "If" direction (which holds because Theorem 1.4 explicitly assumes `IsEigenvalue T lam`,
    and holds unconditionally without extra assumptions at $\lambda = 0$):
    `Papers.arxiv_2403_17715.theorem1_4_if`,
    `Papers.arxiv_2403_17715.theorem1_4_if_of_zero`

---

### 2. Branch (1) of $\Gamma^2_1(\lambda)$ and Literal Theorem 1.5 "If" Direction (`p-2-0325.tex:209-215, 230-252, 487-501`)

- **Compiled definition and claim in `arXiv:2403.17715v1`**:
  Branch (1) of the definition of $\Gamma^2_1(\lambda)$ (`p-2-0325.tex:234-237`) places any tree
  $T$ with a unique major vertex $w_1$ such that $T - w_1$ has three components
  $T_1, T_2, T_3 \in \Gamma^2_0(\lambda)$ (each attaching at a pendant vertex) into
  $\Gamma^2_1(\lambda)$. Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215`) asserts in its
  "If" direction that every tree $T \in \Gamma^2_k(\lambda)$ ($k = \gamma(T)$) with $p(T) \ge 4$
  and eigenvalue $\lambda$ satisfies $m(T, \lambda) = p(T) - 2$.
- **Source of the discrepancy**:
  1. When $T_1, T_2, T_3 \in \Gamma^2_0(\lambda)$ are paths attaching to $w_1$ at pendant vertices,
     each $T_r$ is obtained by deleting a pendant vertex from a path
     $\widehat{T}_r \in \Gamma_0(\lambda)$, and the vertex-deletion characteristic polynomial
     identity gives $\chi(T, \lambda) = -2\lambda \prod_{r=1}^3 \chi(T_r, \lambda)$ with
     $\chi(T_r, \lambda) \ne 0$. Hence $\lambda$ is an eigenvalue of such a Branch (1) tree if and
     only if $\lambda = 0$. For example, at $\lambda = 1 = 2\cos(\pi/3)$ ($i = 1, m = 2$),
     $P_1 \in \Gamma^2_0(1)$ and $K_{1,3} \in \Gamma^2_1(1)$, but $\chi(K_{1,3}, 1) = -2 \ne 0$,
     so $m(K_{1,3}, 1) = 0 \ne p(K_{1,3}) - 2 = 1$.
  2. While Theorem 1.4 (`\label{1.40}`) explicitly assumes `IsEigenvalue T lam` at level $k = 1$,
     the inductive step at $k \ge 2$ of Theorem 1.5 (`p-2-0325.tex:490-491`) invokes Theorem 1.4
     on a subcomponent $T_1 \in \Gamma^2_{k-1}(\lambda)$ without verifying that $\lambda$ is an
     eigenvalue of $T_1$ when $k = 2$ and $\lambda \ne 0$. As a result, a tree $T \in \Gamma^2_2(\lambda)$
     with $p(T) \ge 4$ and eigenvalue $\lambda$ can inherit a Branch (1) component
     $T_1 \in \Gamma^2_1(\lambda)$ whose multiplicity is $m(T_1, \lambda) = 0 \ne p(T_1) - 2$,
     causing $m(T, \lambda) < p(T) - 2$.
  3. Separately, the definition of $\Gamma^2_2(\lambda)$ (`p-2-0325.tex:243-252`) gives only
     Branches (1) and (2), starting Branch (3) at $\Gamma^2_3(\lambda)$ (`p-2-0325.tex:254-268`).
- **Counterexample and machine-checked disproof of the literal "If" direction**:
  Let $T_9 = \mathrm{bridgeJoin}\ K_{1,3}\ P_5\ \mathrm{k13Leaf0}\ 2$
  (`theorem1_5IfCounterexample`) be the $9$-vertex tree formed by joining one pendant leaf of
  $K_{1,3}$ to the center vertex of $P_5$, and let $\lambda = 1 = 2\cos(\pi/3)$. Then $T_9$ is a
  tree with $p(T_9) = 4 \ge 4$, $\gamma(T_9) = 2$, and characteristic polynomial
  $\chi(T_9, x) = (x - 1)(x + 1)\bigl(x^3 (x^2 - 3)^2 - (x^3 - 2x)(x^2 - 1)\bigr)$, so
  $\lambda = 1$ is an eigenvalue of $T_9$ with $m(T_9, 1) = 1$. Moreover, deleting the major vertex
  $w_2 = \mathrm{inr}\ 2$ decomposes $T_9 - w_2$ into one component $K_{1,3} \in \Gamma^2_1(1)$
  (Branch (1)) and two components isomorphic to $P_2 \in \Gamma_0(1)$, each attaching at a pendant
  vertex, so $T_9 \in \Gamma^2_{\gamma(T_9)}(1)$. Yet $m(T_9, 1) = 1 \ne 2 = p(T_9) - 2$.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2403_17715.theorem1_5_if_standing_nonvacuous`
  - Disproof of the literal "If" direction on unmodified `InGammaTwo`:
    `Papers.arxiv_2403_17715.not_theorem1_5_if_witness`,
    `Papers.arxiv_2403_17715.not_theorem1_5_if`
- **Resolution and repairs in the formalization**:
  1. For $p(T) = 3$, Theorem 1.4 (`\label{1.40}`) explicitly includes `IsEigenvalue T lam`, so
     `Papers.arxiv_2403_17715.theorem1_4_if` holds as stated. For $k = 1$ with $p(T) \ge 4$, any
     $T \in \Gamma^2_1(\lambda)$ lies in Branch (2) (since Branch (1) trees have $p(T) = 3$), so
     `Papers.arxiv_2403_17715.theorem1_4_if_of_four_le_pendantCount` holds unconditionally.
  2. Across all $k \ge 0$ and $\lambda \in \mathbb{R}$, the repaired inductive family
     `Papers.arxiv_2403_17715.InGammaTwoRepaired` adds the eigenvalue guard `IsEigenvalue T lam`
     at base level $k = 1$ (and includes Branch (3) at $k = 2$), yielding the unconditional
     sufficiency theorem `Papers.arxiv_2403_17715.theorem1_5_if` with non-degenerate witnesses
     `inGammaTwoRepaired_one_zero_witness` and `inGammaTwoRepaired_two_zero_witness`.
  3. At $\lambda = 0$, every Branch (1) tree in unmodified `InGammaTwo 1 0` has three $\Gamma^2_0(0)$
     components of even vertex cardinality and hence odd total order, forcing $0$ to be an
     eigenvalue by bipartite spectral symmetry; hence `InGammaTwo k 0 T → InGammaTwoRepaired k 0 T`
     for all $k \ge 0$ (`Papers.arxiv_2403_17715.InGammaTwo.isEigenvalue_zero`,
     `Papers.arxiv_2403_17715.InGammaTwo.inGammaTwoRepaired_of_zero`), and the literal
     Theorem 1.5 "If" statement holds unconditionally at $\lambda = 0$
     (`Papers.arxiv_2403_17715.theorem1_5_if_at_zero`).

---

### 3. Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215`, "Only if" proof at `p-2-0325.tex:540-650`)

- **Compiled claim in `arXiv:2403.17715v1`**:
  Let $T$ be a tree with $p(T) \ge 4$ and $\lambda$ be an eigenvalue of $T$. Then
  $m(T, \lambda) = p(T) - 2$ if and only if $T \in \Gamma^2_k(\lambda)$, where $k = \gamma(T)$ is
  the number of major vertices of $T$.
- **Source of the discrepancy**:
  In addition to omitting Branch (3) from $\Gamma^2_2(\lambda)$, the "Only if" proof
  (`p-2-0325.tex:540-650`) contains two structural gaps:
  1. In Case 1 (`p-2-0325.tex:596-608`), when the attachment vertex $u_1$ is not a pendant vertex
     of $T_1$ and has degree $d_{T_1}(u_1) = 2$, deleting $w$ reduces the degree of $u_1$ from
     $d_T(u_1) = 3$ to $d_{T_1}(u_1) = 2$, so $u_1$ is a major vertex of $T$ but not of $T_1$.
     Consequently $\gamma(T_1) = k - 2$ rather than $k - 1$, contradicting the step at
     `p-2-0325.tex:606-608` that claims $T_1 \in \Gamma_{k-1}(\lambda)$ because $\gamma(T_1) = k - 1$.
  2. At `p-2-0325.tex:557-558, 590-591`, the proof chooses a peripheral major vertex $w$ of degree
     $s \ge 3$ such that $T - w$ has at least $s - 1$ path-components $T_2, \dots, T_s$, and
     asserts from Lemma 2.1 that at least one of those path-components has $\lambda$ as an
     eigenvalue, deducing $m(T - w, \lambda) = m(T, \lambda) + 1$. Lemma 2.1 only guarantees *some*
     Parter vertex in $T$, not that the chosen peripheral major vertex $w$ is a Parter vertex.
- **Counterexample and machine-checked disproof**:
  Let $T_6$ (`doubleStarSix := bridgeJoin (pathGraph 3) (pathGraph 3) 1 1`) be the $6$-vertex
  double-star tree obtained by joining the centers of two copies of $P_3$ by a bridge. Then $T_6$
  is a tree with $p(T_6) = 4 \ge 4$, $\gamma(T_6) = 2$, and characteristic polynomial
  $\chi(T_6, x) = x^2 (x^4 - 5x^2 + 4)$, so $\lambda = 0$ is an eigenvalue of $T_6$ with
  multiplicity $m(T_6, 0) = 2 = p(T_6) - 2$. At either major vertex $w \in \{\mathrm{inl}\ 1,
  \mathrm{inr}\ 1\}$ of $T_6$, the components of $T_6 - w$ are two copies of $P_1$ (each with
  $m(P_1, 0) = 1$) and one copy of $P_3$ (attaching at its center vertex $1$, which has degree $2$
  in $P_3$, with $m(P_3, 0) = 1$). Every component of $T_6 - w$ has major count $\gamma = 0$ (all
  vertices have degree at most $2$), whereas every branch of $\Gamma^2_2(0)$ and of
  `InGammaTwoRepaired 2 0` requires a component $C_1$ with $\gamma(C_1) = 1$. Hence
  $T_6 \notin \Gamma^2_2(0)$ and $T_6$ also fails `InGammaTwoRepaired 2 0`
  (`not_inGammaTwoRepaired_two_zero_doubleStarSix`).
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2403_17715.theorem1_5_standing_nonvacuous`
  - Disproof of the "Only if" direction and `↔` equivalence:
    `Papers.arxiv_2403_17715.not_theorem1_5_only_if`,
    `Papers.arxiv_2403_17715.not_theorem1_5`
  - Verified "If" direction (repaired `InGammaTwoRepaired`, and literal `InGammaTwo` at $\lambda = 0$):
    `Papers.arxiv_2403_17715.theorem1_5_if_case1`,
    `Papers.arxiv_2403_17715.theorem1_5_if_case2`,
    `Papers.arxiv_2403_17715.theorem1_5_if_case3`,
    `Papers.arxiv_2403_17715.theorem1_5_if_add_two`,
    `Papers.arxiv_2403_17715.theorem1_5_if`,
    `Papers.arxiv_2403_17715.theorem1_5_if_at_zero`

---

### 4. Claim 3 (`p-2-0325.tex:571-583`)

- **Compiled claim in `arXiv:2403.17715v1`**:
  In the setting of Section 3 (`p-2-0325.tex:540-553`), let $T$ be a tree with $p(T) \ge 4$ and
  $m(T, \lambda) = p(T) - 2$, and let $w$ be a major vertex of degree $s \ge 3$ such that $T - w$
  has at least $s - 1$ path-components $T_2, \dots, T_s$. Claim 3 asserts that if one component
  $T_k$ of $T - w$ satisfies $m(T_k, \lambda) = p(T_k) - 2$, then every other component $T_j$
  ($j \ne k$) satisfies $m(T_j, \lambda) = p(T_j) - 1$.
- **Source of the discrepancy**:
  The proof of Claim 3 (`p-2-0325.tex:574-583`) relies on the equality
  $m(T - w, \lambda) = p(T) - 1 = m(T, \lambda) + 1$ from `p-2-0325.tex:558-559`. When the chosen
  peripheral major vertex $w$ satisfies $m(T - w, \lambda) = m(T, \lambda) - 1$ instead of
  $m(T, \lambda) + 1$, two distinct components of $T - w$ can simultaneously satisfy
  $m(T_i, \lambda) = p(T_i) - 2$.
- **Counterexample, machine-checked disproof, and Parter-vertex repair**:
  Let $T_8$ (`claim3CounterexampleTree := bridgeJoin (pathGraph 3) (pathGraph 5) 1 2`) be the
  $8$-vertex tree formed by joining the center of $P_3$ to the center of $P_5$. Then $T_8$ is a
  tree with $p(T_8) = 4$, $\gamma(T_8) = 2$, and characteristic polynomial
  $\chi(T_8, x) = x^2 (x^6 - 7x^4 + 13x^2 - 7)$, so $m(T_8, 0) = 2 = p(T_8) - 2$. At the
  peripheral major vertex $w = \mathrm{inr}\ 2$ (the center of $P_5$), $T_8 - w$ has two
  path-components isomorphic to $P_2$ and one component isomorphic to $P_3$ (so
  $m(T_8 - w, 0) = 0 + 0 + 1 = 1 = m(T_8, 0) - 1$). Both $P_2$ components satisfy
  $m(P_2, 0) = 0 = p(P_2) - 2 \ne p(P_2) - 1$. When $w$ is explicitly required to be a Parter
  vertex ($m(T - w, \lambda) = m(T, \lambda) + 1$) satisfying the leaf-sum bound
  $\sum_C (p(C) - 1) \le p(T)$, Claim 3 holds.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2403_17715.claim3_standing_nonvacuous`
  - Disproof of unquantified Claim 3:
    `Papers.arxiv_2403_17715.not_claim3_witness`,
    `Papers.arxiv_2403_17715.not_claim3`
  - Proved Parter-vertex repair of Claim 3:
    `Papers.arxiv_2403_17715.claim3_repaired_of_parter_vertex`,
    `Papers.arxiv_2403_17715.claim3_repaired_of_parter_vertex_of_eq`

## Source & Attribution

- **Title**: *A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$*
- **Author(s)**: Sarula Chang, Jianxi Li, Yirong Zheng
- **Copyright**: Copyright © 2024 Sarula Chang, Jianxi Li, Yirong Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17715 (`arXiv:2403.17715v1`, `p-2-0325.tex`); arXiv math.SP (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2403.17715.lean` and `Papers/arxiv-2403.17715/*.lean`) and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.17715v1`. The paper's definitions, preliminary lemmas, sufficiency proofs, and explicit counterexamples to the refuted claims have been translated into machine-checked Lean 4 code.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.
