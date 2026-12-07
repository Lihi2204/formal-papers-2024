# Formalization of `arXiv:2406.17820`: Spectral Conditions for Doubly Chorded Cycles

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spectral conditions implying the existence of doubly chorded cycles without or with constraints*
- **Author(s)**: Leyou Xu, Bo Zhou
- **Copyright**: Copyright © 2025 Leyou Xu, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17820v2 (`arXiv:2406.17820v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, extremal graph constructions, lemmas, claims,
corollaries, and main theorems in the compiled LaTeX source `main.tex`
(`arXiv:2406.17820v2`), inside `namespace Papers.arxiv_2406_17820` and proved **strictly under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Main results**:
  - **Theorem 1.1 (answering Question 1.1)**:
    `adjSpectralRadius_le_dccSpectralBound_of_not_hasDoublyChordedCycle` and the joint
    non-vacuity witness `exists_not_hasDoublyChordedCycle_eq_dccSpectralBound`
    ([DoublyChorded.lean](Papers/arxiv_2406_17820/DoublyChorded.lean)).
  - **Theorem 1.2 (including Eq. (1.1), answering Question 1.2)**:
    `adjSpectralRadius_le_dcc1SpectralBound_of_not_hasDCC1` and the four-branch joint
    non-vacuity theorem `exists_not_hasDCC1_eq_dcc1SpectralBound_branches` (`n ∈ {3, 5, 6, 10}`)
    ([ConstrainedMain.lean](Papers/arxiv_2406_17820/ConstrainedMain.lean)).
  - **Section 5 corollary (`main.tex` lines 1382–1384)**:
    `adjSpectralRadius_le_graphF1_of_card_five_fanFourGraph_free`
    ([ConstrainedMain.lean](Papers/arxiv_2406_17820/ConstrainedMain.lean)), linking 5-vertex `(K₁ ∨ P₄)`-free graphs
    to $F_1$.
  - **Theorem 5.1**:
    `adjSpectralRadius_graphHn` ([HnSpectrum.lean](Papers/arxiv_2406_17820/HnSpectrum.lean)),
    `adjSpectralRadius_le_fanFourSpectralBound_of_fanFourGraph_free`, and the mod-4
    non-vacuity theorem `exists_fanFourGraph_free_eq_fanFourSpectralBound_mod_four`
    ([ConcludingRemarks.lean](Papers/arxiv_2406_17820/ConcludingRemarks.lean)). Although the compiled source cites Zhao and
    Park (2022) for Theorem 5.1, this formalization proves both the exact spectral radius
    `adjSpectralRadius_graphHn` of $H_n$ and Theorem 5.1 directly under standard Lean axioms.
- **Repaired source discrepancies and explicit counterexamples**:
  Eight mathematical discrepancies in `main.tex` are documented with
  explicit Lean 4 counterexample witnesses and repairs in [Formalization Notes](#formalization-notes).

---

## Module Map

| Module | Mathematical Contents |
| :--- | :--- |
| [../arxiv_2406_17820.lean](Papers/arxiv_2406_17820/) | Umbrella module re-exporting all 26 formalization modules. |
| [Defs.lean](Papers/arxiv_2406_17820/Defs.lean) | `IsChordedCycle`, `HasChordedCycle`, `IsDoublyChordedCycle`, `HasDoublyChordedCycle`, `IsDCC1At`, `IsDCC1`, `HasDCC1`, `fanFourGraph` ($K_1 \vee P_4$), and 5-vertex equivalence. |
| [Coalescence.lean](Papers/arxiv_2406_17820/Coalescence.lean) | Disjoint copies (`disjointCopies`), vertex coalescence (`coalesce`), isomorphism to `SimpleGraph.onePointUnionPair`, and cycle/chord splitting. |
| [ExtremalGraphs.lean](Papers/arxiv_2406_17820/ExtremalGraphs.lean) | `graphK11` ($K_{1,1,n-2}$), `graphK3` ($K_{3,n-3}$), `graphF1`, `windmillGraph`, `graphH`, `graphHPrime`, `dccSpectralBound`, `dcc1SpectralBound`, `IsDCC1ExtremalGraph`, `joinIndepMatchingGraph`, `graphHn`, `fanFourSpectralBound`, and non-containment proofs. |
| [Preliminaries.lean](Papers/arxiv_2406_17820/Preliminaries.lean) | `degIn`, `inducedEdgeCount`, `crossEdgeCount`, `IsCutVertex`, Perron-vector edge rotation (Lemma 2.2), Eq. (2.1), equitable quotients (Lemma 2.3), $K_{1,1,n-2}$ vs $K_{3,n-3}$ (Lemma 2.6), and rational bounds on $\rho(F_1)$. |
| [CoalescenceSpectrum.lean](Papers/arxiv_2406_17820/CoalescenceSpectrum.lean) | Schwenk's `charpoly_coalesce`, characteristic-polynomial coalescence comparison theorems, and connected counterexamples to Lemmas 2.4 and 2.5. |
| [MinDegreeBounds.lean](Papers/arxiv_2406_17820/MinDegreeBounds.lean) | Pósa rotation (`δ ≥ 3 → DCC`), Lemma 3.1 ($2n-3$ edge bound), Czipszer's bound (`δ ≥ 4 → DCC₁`), and `degIn` counting identities. |
| [EdgeBounds.lean](Papers/arxiv_2406_17820/EdgeBounds.lean) | Bondy's longest-cycle bound at $n = 6$ and Lemma 4.1 ($e(G) \le 3n - 9$ and bipartite equality iff $G \cong K_{3,n-3}$). |
| [NeighborhoodPartition.lean](Papers/arxiv_2406_17820/NeighborhoodPartition.lean) | `IsP4FreeOn`, `IsTriangleFreeOn`, neighborhood partition (`partX0`–`partX3`, `partX2Center`, `partX2PendantTwo`), and component degree/edge identities. |
| [DoublyChorded.lean](Papers/arxiv_2406_17820/DoublyChorded.lean) | Section 3 Claims 3.1–3.5 and **Theorem 1.1**. |
| [ConstrainedPrelim.lean](Papers/arxiv_2406_17820/ConstrainedPrelim.lean) | Characteristic polynomial of $K_{a,b}$, Lemma 4.2, Lemma 4.3, Corollary 4.1, Lemma 4.4 (with $n=7$ counterexample and $n \ge 10$ repair), and Lemma 4.5. |
| [ConstrainedClaims.lean](Papers/arxiv_2406_17820/ConstrainedClaims.lean) | Section 4 $Y$-partition finsets, Eq. (4.1), and Claims 4.1–4.9 (including repaired Claim 4.7 and `-1` cross-edge refinements). |
| [ConstrainedGlobalBounds.lean](Papers/arxiv_2406_17820/ConstrainedGlobalBounds.lean) | Global $Y$-partition identities, Eqs. (4.5)–(4.7), `-1` slack bound, and `claim47CounterexampleGraph`. |
| [ConstrainedGadgets.lean](Papers/arxiv_2406_17820/ConstrainedGadgets.lean) | Exact characteristic polynomials and coalescence spectral comparisons for `graphK23PlusEdge`, `graphHPlus`, `graphF0`, `graphF2`, `graphH321`, and `graphH2c`. |
| [ConstrainedExtraGadgets.lean](Papers/arxiv_2406_17820/ConstrainedExtraGadgets.lean) | Remaining comparison gadgets (`graphH321B0`, `graphH321B1`), strict Rayleigh lemma `adjSpectralRadius_lt_of_rayleigh_ge_ne`, and `not_hasDCC1_join_unit_star`. |
| [ConstrainedMaxReduce.lean](Papers/arxiv_2406_17820/ConstrainedMaxReduce.lean) | `n ≤ 4` bounds, maximizer connectedness/no-cut-vertex reductions, `X₃`-peeling coalescence isomorphisms, and extremal graph recognizers. |
| [ConstrainedCase12.lean](Papers/arxiv_2406_17820/ConstrainedCase12.lean) | Section 4 Case 1 (`|X₀*| + |Y₀| ≥ 5 → K_{3,n-3}`) and Case 2(a)–(c) reductions (`|X₀*| ≥ 2`). |
| [ConstrainedCase2cClaim.lean](Papers/arxiv_2406_17820/ConstrainedCase2cClaim.lean) | Claim 4.10 subcases (`Y = ∅`, `Y₂' ≠ ∅`, `|Y₁| = 1`). |
| [ConstrainedCase2c.lean](Papers/arxiv_2406_17820/ConstrainedCase2c.lean) | Remaining Claim 4.10 subcases (`|Y₁| = 2`, `Y₂ ≠ ∅`) and complete Section 4 Case 2 (`F₁`). |
| [ConstrainedCase31Claims.lean](Papers/arxiv_2406_17820/ConstrainedCase31Claims.lean) | Section 4 Case 3.1 Claims 4.11–4.13, component helpers, and Rayleigh edge-weight bounds. |
| [ConstrainedCase31.lean](Papers/arxiv_2406_17820/ConstrainedCase31.lean) | Complete Section 4 Case 3.1 (`X₀ = ∅`), including the amended $K_2$ Rayleigh rotation eliminating `Y` and reducing to $K_{1,1,n-2}$. |
| [ConstrainedCase321.lean](Papers/arxiv_2406_17820/ConstrainedCase321.lean) | Section 4 Case 3.2.1 (`X₀* = ∅`, `X₀' ≠ ∅`, `Y₁ ≠ ∅`) for both common and disjoint `Y`-neighborhood cases. |
| [ConstrainedCase32.lean](Papers/arxiv_2406_17820/ConstrainedCase32.lean) | Section 4 Case 3.2.2 (`Y₁ = ∅`) and complete Case 3.2 contradiction. |
| [ConstrainedMain.lean](Papers/arxiv_2406_17820/ConstrainedMain.lean) | Assembled **Theorem 1.2** (including Eq. (1.1)), 5-vertex `(K₁ ∨ P₄)`-free corollary, and 4-branch non-vacuity witnesses. |
| [ConstrainedErrata.lean](Papers/arxiv_2406_17820/ConstrainedErrata.lean) | Explicit compiling counterexamples for Lemma 4.5 (`t = 2`), Claim 4.10 (`main.tex` line 854, 12 vertices), and Case 3.1 `K₂` rotation (`main.tex` lines 951–955, 11 vertices). |
| [HnSpectrum.lean](Papers/arxiv_2406_17820/HnSpectrum.lean) | Collatz–Wielandt bounds, exact spectrum of `graphHn` (supporting Theorem 5.1), cubic/quartic maximality among $aK_1 \vee (bK_2 \cup cK_1)$, and small-order triangle bounds. |
| [ConcludingRemarks.lean](Papers/arxiv_2406_17820/ConcludingRemarks.lean) | Section 5 **Theorem 5.1** and mod-4 joint non-vacuity witnesses (`n ∈ {6, 7, 8, 9}`). |

## Formalization Notes

This section records eight mathematical discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2406.17820v2`: Leyou Xu and Bo Zhou,
*"Spectral conditions implying the existence of doubly chorded cycles without or with
constraints"*). Each item below cites the exact compiled location, summarizes the mathematical
discrepancy under the paper's standing assumptions, records a compiling Lean 4 counterexample
witness, and describes the repair used in the formalization (proved under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1.2 (Section 1, `main.tex` line 148): `n = 5` spectral upper bound

- **Source statement**: For $n = 5$, Theorem 1.2 states $\rho(G) \le 3.0861$, with equality if and
  only if $G \cong F_1$, where $F_1$ is obtained from $K_2$ and $K_4$ by identifying a vertex.
- **Discrepancy**: Using the $3$-cell equitable partition (`graphF1Partition`) of $F_1$
  (`graphF1`), $\rho(F_1)$ is the largest real root of `graphF1Poly = X^3 - 2X^2 - 4X + 2`,
  which evaluates to approximately $3.086130 > 3.0861$. Because `3.0861` truncates $\rho(F_1)$
  below rather than rounding upward, $F_1$ itself exceeds the printed bound `3.0861`.
- **Counterexample witness**: `Papers.arxiv_2406_17820.graphF1`
  ([ExtremalGraphs.lean](Papers/arxiv_2406_17820/ExtremalGraphs.lean)), with strict lower bound
  `30861 / 10000 < graphF1.adjSpectralRadius` proved in
  `graphF1_adjSpectralRadius_bounds` and `exists_five_vertex_not_hasDCC1_gt_30861`
  ([Preliminaries.lean](Papers/arxiv_2406_17820/Preliminaries.lean)).
- **Formalization repair**: `dcc1SpectralBound 5` is defined as `graphF1.adjSpectralRadius`
  ([ExtremalGraphs.lean](Papers/arxiv_2406_17820/ExtremalGraphs.lean)), so
  `adjSpectralRadius_le_dcc1SpectralBound_of_not_hasDCC1` ([ConstrainedMain.lean](Papers/arxiv_2406_17820/ConstrainedMain.lean))
  holds verbatim with exact equality at `graphF1`.

---

### 2. Lemma 2.4 (Section 2, `main.tex` lines 221–223): Coalescence vertex comparison

- **Source statement**: For a graph $G_1$ with $u \in V(G_1)$ and a connected graph $G_2$ with
  $v, w \in V(G_2)$, if $\rho(G_2 - v) < \rho(G_2 - w)$, then $\rho(G_1 u v G_2) > \rho(G_1 u w G_2)$.
- **Discrepancy**: The spectral radius inequality $\rho(G_2 - v) < \rho(G_2 - w)$ alone does not
  imply $\rho(G_1 u w G_2) < \rho(G_1 u v G_2)$, even when both $G_1$ and $G_2$ are connected.
  By Schwenk's coalescence characteristic polynomial formula (`charpoly_coalesce`), comparing the
  coalescence spectral radii depends on comparing the characteristic polynomials
  $\varphi(G_2 - v, x)$ and $\varphi(G_2 - w, x)$ at $x = \rho(G_1 u w G_2)$, which is not forced
  solely by the order of the largest roots of $G_2 - v$ and $G_2 - w$.
- **Counterexample witness**: `exists_connected_counterexample_lemma_2_5`
  ([CoalescenceSpectrum.lean](Papers/arxiv_2406_17820/CoalescenceSpectrum.lean)) exhibits connected $G_1 = K_6$
  (`u = 0 : Fin 6`) and connected $9$-vertex $G_2$ (`cliqueStarGraph 9` on `Fin 9` with
  $v = 0, w = 4$) such that $\rho(G_2 - v) < \rho(G_2 - w) = 3$, yet
  $\rho(G_1 u v G_2) < \rho(G_1 u w G_2)$.
- **Formalization repair**: `adjSpectralRadius_coalesce_lt_of_charpoly_induce_lt`
  ([CoalescenceSpectrum.lean](Papers/arxiv_2406_17820/CoalescenceSpectrum.lean)) assumes `G₁.Connected`, `1 ≤ G₁.degree u`,
  `G₂.Connected`, and the characteristic-polynomial inequality
  $\varphi(G_2 - w, x) < \varphi(G_2 - v, x)$ at $x = \rho(G_1 u w G_2)$, which suffices for all
  applications in Section 4 (Lemma 4.2).

---

### 3. Lemma 2.5 (Section 2, `main.tex` lines 227–229): Coalescence graph comparison

- **Source statement**: For a connected graph $G$ with $u \in V(G)$ and graphs $H_1, H_2$ of the
  same order with $v_i \in V(H_i)$, if $\rho(H_1) > \rho(H_2)$ and
  $\rho(H_1 - v_1) \le \rho(H_2 - v_2)$, then $\rho(G u v_1 H_1) > \rho(G u v_2 H_2)$.
- **Discrepancy**: Even when $G, H_1, H_2$ are all connected of matching order on the $H$-side,
  $\rho(H_2) < \rho(H_1)$ and $\rho(H_1 - v_1) \le \rho(H_2 - v_2)$ do not imply
  $\rho(G u v_2 H_2) < \rho(G u v_1 H_1)$.
- **Counterexample witness**: `exists_connected_counterexample_lemma_2_6`
  ([CoalescenceSpectrum.lean](Papers/arxiv_2406_17820/CoalescenceSpectrum.lean)) exhibits connected $G = K_{10}$
  (`u = 0 : Fin 10`) and equal-order $8$-vertex connected graphs `ce26H1` ($v_1 = 3$) and
  `cliqueStarGraph 8` ($v_2 = 4$) satisfying $\rho(H_2) < \rho(H_1)$ and
  $\rho(H_1 - v_1) \le \rho(H_2 - v_2) = 3$, yet $\rho(G u v_1 H_1) < \rho(G u v_2 H_2)$.
- **Formalization repair**: `adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le`
  ([CoalescenceSpectrum.lean](Papers/arxiv_2406_17820/CoalescenceSpectrum.lean)) replaces the spectral-radius hypotheses with
  the Schwenk characteristic-polynomial conditions $\varphi(H_1, x) < \varphi(H_2, x)$ and
  $\varphi(H_2 - v_2, x) \le \varphi(H_1 - v_1, x)$ at $x = \rho(G u v_2 H_2)$, which hold across
  every Section 4 coalescence gadget replacement (`graphF0`, `graphF2`, `graphH321`, `graphH2c`,
  `graphH321B0`, `graphH321B1`).

---

### 4. Lemma 4.4(i) (Section 4, `main.tex` line 531): `n = 7` windmill bound

- **Source statement**: For every integer $n \ge 7$ with $n \equiv 1 \pmod 3$, Lemma 4.4(i) states
  $\rho(K_1 \vee \frac{n-1}{3} K_3) < \sqrt{3(n-3)}$.
- **Discrepancy**: At $n = 7$, the windmill graph $K_1 \vee 2K_3$ (`windmillGraph 2`) is connected
  and `DCC₁`-free with $\rho(K_1 \vee 2K_3) = 1 + \sqrt{7} \approx 3.64575$, whereas
  $\rho(K_{3,4}) = \sqrt{12} \approx 3.46410$. Thus the stated inequality reverses at $n = 7$.
  (Theorem 1.2 remains valid at $n = 7$, where its bound is
  $\rho(K_{1,1,5}) = \frac{1}{2} + \frac{1}{2}\sqrt{41} \approx 3.70156 > 1 + \sqrt{7}$.)
- **Counterexample witness**: `windmillGraph_two_gt_graphK3_seven`
  ([ConstrainedPrelim.lean](Papers/arxiv_2406_17820/ConstrainedPrelim.lean)) proves
  `(graphK3 7).adjSpectralRadius < (windmillGraph 2).adjSpectralRadius`, alongside
  `connected_windmillGraph 2` and `not_hasDCC1_windmillGraph 2`
  ([ExtremalGraphs.lean](Papers/arxiv_2406_17820/ExtremalGraphs.lean)).
- **Formalization repair**: `adjSpectralRadius_windmillGraph_lt_graphK3`
  ([ConstrainedPrelim.lean](Papers/arxiv_2406_17820/ConstrainedPrelim.lean)) establishes Lemma 4.4(i) for $n \ge 10$ with
  $n \equiv 1 \pmod 3$; at $n = 7$, Case 3.1 ([ConstrainedCase31.lean](Papers/arxiv_2406_17820/ConstrainedCase31.lean))
  eliminates `windmillGraph 2` directly against `dcc1SpectralBound 7` (`graphK11 7`) via
  `windmillGraph_two_adjSpectralRadius_lt_dcc1SpectralBound_seven`
  ([ConstrainedMaxReduce.lean](Papers/arxiv_2406_17820/ConstrainedMaxReduce.lean)).

---

### 5. Lemma 4.5 (Section 4, `main.tex` line 599): `t = 2` eigenvector inequality

- **Source statement**: Inside the proof of Lemma 4.5 for
  $G = K_1 \vee (K_{1,t} \cup rK_3)$ with $t \ge 2$, $r = \frac{n-t-2}{3} \ge 1$,
  $x_1 = \frac{1}{\rho - 2} x_u$, and $x_v = \frac{\rho + t}{\rho^2 - t} x_u$, line 599 claims
  $\frac{1}{\rho - 2} < \frac{\rho + t}{\rho^2 - t}$ and hence $x_1 < x_v$.
- **Discrepancy**: For $t = 2$, $\frac{\rho + 2}{\rho^2 - 2} - \frac{1}{\rho - 2} =
  \frac{-2}{(\rho - 2)(\rho^2 - 2)} < 0$ for all $\rho > 2$, so the inequality reverses:
  $x_v < x_1$, and the Rayleigh edge rotation in lines 600–607 is strictly negative rather than
  positive when $t = 2$. (Lemma 4.5 itself remains true for all $t \ge 2, r \ge 1$.)
- **Counterexample witness**: `exists_counterexample_lemma_4_5_eigenvector_step`
  ([ConstrainedErrata.lean](Papers/arxiv_2406_17820/ConstrainedErrata.lean)) verifies on the $7$-vertex connected
  `DCC₁`-free graph `windmillPlusStarGraph 2 1` ($t = 2, r = 1$) that
  $3 < \rho$, $(\rho + 2)/(\rho^2 - 2) < 1/(\rho - 2)$, and for its positive Perron vector $x$,
  $x_v < x_{w_1}$ ($x_v < x_1$).
- **Formalization repair**: `adjSpectralRadius_windmillPlusStarGraph_lt_graphK11` and
  `adjSpectralRadius_windmillPlusStarGraph_lt_graphK11_of_mod`
  ([ConstrainedPrelim.lean](Papers/arxiv_2406_17820/ConstrainedPrelim.lean)) prove Lemma 4.5 directly for all $t \ge 2$ and
  $r \ge 1$ by analyzing the $4 \times 4$ equitable quotient characteristic polynomial at
  $\rho(K_{1,1,n-2}) = \frac{1}{2} + \sqrt{2n - \frac{15}{4}}$ and its derivative.

---

### 6. Claim 4.7 (Section 4, `main.tex` lines 721–723): `v ∈ X₁` neighborhood exclusion

- **Source statement**: For every $v \in X_1 \cup X_2'$ and $v_0 \in X_v$ with common neighbor
  $w \in N_Y(v) \cap N_Y(v_0)$, Claim 4.7 states that if $|N_Y(v_0)| \ge 2$, then
  $N_X(z) \subseteq \{v, v_0\}$ for every $z \in N_Y(v_0) \setminus \{w\}$, and similarly if
  $|N_Y(v)| \ge 2$.
- **Discrepancy**: In the proof of Claim 3.5 cited at line 719, when $v \in X_1$ has neighbor
  $v' \in X_1$ and $z$ is adjacent to $v_1 = v'$, the resulting cycle `u - v' - z - v₀ - w - v - u`
  has chords `uv₀` and `vv'`, which are vertex-disjoint (`DCC`, not `DCC₁`). Hence a vertex
  $z \in N_Y(v_0) \setminus \{w\}$ can be adjacent to $v'$ in a `DCC₁`-free graph when $v \in X_1$.
  (For star centers $v \in X_2'$, the stated conclusion holds without modification.)
- **Counterexample witness**: `exists_not_hasDCC1_claim47_counterexample` on the $6$-vertex graph
  `claim47CounterexampleGraph` ([ConstrainedGlobalBounds.lean](Papers/arxiv_2406_17820/ConstrainedGlobalBounds.lean)) gives
  a connected `DCC₁`-free graph with no cut vertex outside $u = 0$, $v = 1, v' = 2 \in X_1$ with
  $vv' \in E(G)$, $v_0 = 3 \in X_v$, $w = 4, z = 5 \in N_Y(v_0)$, $vw \in E(G)$, $z \ne w$, and
  $v' \in N_X(z) \setminus \{v, v_0\}$.
- **Formalization repair**: `filter_adj_subset_of_mem_partXOf_partX2Center`
  ([ConstrainedClaims.lean](Papers/arxiv_2406_17820/ConstrainedClaims.lean)) proves the unamended inclusion for $v \in X_2'$,
  while `filter_adj_subset_of_mem_partXOf_partX1` proves $N_X(z) \subseteq \{v, v', v_0\}$ for
  $v \in X_1$, tightening to $N_X(z) \subseteq \{v, v_0\}$ whenever $z \in N_Y(v)$ and
  $N_X(z) \subseteq \{v_0\}$ whenever $z \notin Y_1$. All downstream cross-edge bounds (Claim 4.9,
  Eqs. (4.5) and (4.6)) follow from this sharper statement.

---

### 7. Claim 4.10 (Section 4, `main.tex` line 854): `X₀' = ∅` and `Y₁ ≠ ∅` edge addition

- **Source statement**: Inside Case 2(c) ($|X_0^*| = 1, Y_0 = \emptyset$), line 854 asserts that
  when $Y_1 \ne \emptyset$ and $X_0' = \emptyset$, adding an edge between the vertex $x_0 \in X_0^*$
  and a vertex $w \in Y_1$ yields a `DCC₁`-free graph.
- **Discrepancy**: When $X_0' = \emptyset$, $|Y_1| = 2$ (say $Y_1 = \{w_1, w_2\}$), and
  $e(X_1, Y_1) = 4$ (with $X_1 = \{v_1, v_2\}$ completely joined to $Y_1$), adding the edge
  $x_0 w_1$ creates the $6$-cycle `v₁ - u - x₀ - w₁ - v₂ - w₂ - v₁` with two chords `v₁ v₂` and
  `v₁ w₁` incident at $v_1$, forming a `DCC₁`.
- **Counterexample witness**: `exists_counterexample_claim_4_10_line_854`
  ([ConstrainedErrata.lean](Papers/arxiv_2406_17820/ConstrainedErrata.lean)) constructs the $12$-vertex connected
  `DCC₁`-free graph `G = coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0`, verifying that no
  vertex other than $u$ is a cut vertex, $u$ maximizes the Perron vector, `partX0Star = {x₀}`,
  `partX0Prime = ∅`, `partY0 = ∅`, `partY1 = {w₁, w₂}`, yet adding `x₀ w` creates a `DCC₁` for
  every $w \in Y_1$.
- **Formalization repair**: In `claim4_10_partX1_partX2_empty` ([ConstrainedCase2c.lean](Papers/arxiv_2406_17820/ConstrainedCase2c.lean)),
  only the $|Y_1| = 1$ branch uses edge addition (`claim410_Y1_eq_one_false` in
  [ConstrainedCase2cClaim.lean](Papers/arxiv_2406_17820/ConstrainedCase2cClaim.lean)); the $|Y_1| = 2$ branch
  (`claim410_Y1_eq_two_false`) derives $e(X_1, Y_1) = 4$ from Eq. (4.1), shows
  $G - X_3 \simeq \text{graphH2c}$, and rules out $G$ via `adjSpectralRadius_graphH2c_lt_graphK11`
  and `adjSpectralRadius_coalesce_graphH2c_lt_graphK11` ([ConstrainedGadgets.lean](Papers/arxiv_2406_17820/ConstrainedGadgets.lean)).

---

### 8. Section 4 Case 3.1 (Proof of Theorem 1.2, `main.tex` lines 951–955): `H ≅ K₂` edge rotation

- **Source statement**: In Case 3.1 ($X_0 = \emptyset$), when $H \cong K_2$ is a $K_2$ component of
  $G[X]$ with $V(H) = \{v_1, v_2\}$, $x_{v_1} \ge x_{v_2}$, and $Y_H = N_Y(v_1) \cup N_Y(v_2) \ne \emptyset$,
  lines 951–955 define
  $$G' = G - \{v_2 z : z \in N_Y(v_2) \setminus N_Y(v_1)\} - \{zz' \in E(G) : z, z' \in Y_H\}
         + \{v_1 z : z \in N_Y(v_2) \setminus N_Y(v_1)\} + \{uz : z \in Y_H\}$$
  and claim that $G'$ contains no `DCC₁`.
- **Discrepancy**: Edges $v_2 z$ for $z \in U_0 := N_Y(v_1) \cap N_Y(v_2)$ are left intact in the
  printed formula for $G'$. Whenever $|U_0| \ge 2$ (with distinct $z_1, z_2 \in U_0$), retaining
  $v_2 z_1, v_2 z_2$ while adding $u z_1, u z_2$ produces the $5$-cycle
  `u - z₁ - v₁ - z₂ - v₂ - u` with two chords `u v₁` and `u z₂` incident at $u$, creating a
  `DCC₁`. (By contrast, the adjacent $H \cong K_{1,2}$ branch at lines 968 and 974 deletes all of
  $\{v_2 z : z \in N_Y(v_2)\}$.)
- **Counterexample witness**: `exists_counterexample_case_3_1_line_955`
  ([ConstrainedErrata.lean](Papers/arxiv_2406_17820/ConstrainedErrata.lean)) constructs the $11$-vertex connected
  `DCC₁`-free graph `G = coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) ⟨2, 0⟩`, verifying
  that no vertex other than $u$ is a cut vertex, $u$ maximizes the Perron vector, `partX0 = ∅`,
  `partX1 = {v₁, v₂}` is an edge with $x_{v_2} \le x_{v_1}$, and $N_Y(v_1) = N_Y(v_2) = \{z_1, z_2\}$,
  yet the unamended graph $G'$ satisfies `HasDCC1 G'`.
- **Formalization repair**: In `false_of_K2_pairY_nonempty` ([ConstrainedCase31.lean](Papers/arxiv_2406_17820/ConstrainedCase31.lean)),
  `Edel` deletes all edges $\{v_2 z : z \in N_Y(v_2)\}$ together with $E(G[Y_H])$, matching the
  $K_{1,2}$ branch, while `Eadd` adds $\{uz : z \in Y_H\} \cup \{v_1 z : z \in N_Y(v_2) \setminus N_Y(v_1)\}$.
  Then `G'` avoids `DCC₁` by `not_hasDCC1_of_split_bipartite_like`. For the spectral comparison,
  removing $\{v_2 z : z \in U_0\}$ and adding $\{uz : z \in U_0\}$ adds a nonnegative term
  $2 \sum_{z \in U_0} (x_u - x_{v_2}) x_z \ge 0$ to the Rayleigh difference; when
  $U_1 \cup U_2 \ne \emptyset$ the quadratic form difference is strictly positive, and when
  $U_1 \cup U_2 = \emptyset$ (so $U_0 \ne \emptyset$) the quadratic form difference is $\ge 0$ while
  $(A(G')x)_{v_2} < (A(G)x)_{v_2}$, still forcing $\rho(G') > \rho(G)$ via
  `adjSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt`.
