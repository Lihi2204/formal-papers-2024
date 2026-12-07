# Formalization of `arxiv-2401.06685`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *A counterexample to the coarse Menger conjecture*  
**Authors**: Tung Nguyen, Alex Scott, Paul Seymour  
**Informal source**: `main.tex`  
**Umbrella target**: [`Papers/arxiv-2401.06685.lean`](Papers/arxiv_2401_06685/) (`'Papers.arxiv_2401_06685'`)

All definitions, theorems, and counterexamples are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only), with zero `sorry`s, zero proxy structures, zero domain restrictions, and zero custom axioms.

---

## Formalization Notes

Source file: `main.tex`

Every mathematical error in a formal source theorem statement is documented below via the 4-point
protocol (exact source location, counterexample explanation, compiling Lean counterexample, and
amended theorem).

---

### Statement-Level Formalization notes (4-Point Protocol)

#### 1. Theorem 7 — Minimal vs Greedy Half-Powerful Overlap Bound

1. **Source location**: `main.tex`, lines 632–640 (Theorem 7), and proof line 661.
2. **Counterexample & mathematical issue**:
   Theorem 7 asserts the existence of a **minimally** `ℓ`-powerful subset
   $\mathcal{H}' \subseteq \mathcal{H}$ in standard form `{(a_i, b_i) : 1 ≤ i ≤ t}` satisfying
   $b_{i-1} - a_i \ge \ell$ for all $1 < i \le t$ (while line 627–629 and proof lines 661–662 pass to a
   minimal $\ell$-powerful subset of the greedy family and claim hereditary preservation). For
   $\ell = 2$ and $n = 7$, the family
   $$\mathcal{H} = \{(0, 4),\ (1, 5),\ (2, 6),\ (3, 7)\}$$
   is $4$-powerful ($2\ell$-powerful) in $(0, 7)$, yet its **unique** minimally $2$-powerful subset
   is $\mathcal{H}' = \{(0, 4), (3, 7)\}$ (removing either interval leaves $(0, 2)$ or $(5, 7)$
   uncovered, while $\mathcal{H}'$ alone captures $(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7)$),
   for which $b_1 - a_2 = 4 - 3 = 1 < 2 = \ell$. Dropping minimality gives the exact greedy overlap
   $b_{i-1} - a_i \ge \ell$ (used by Theorem 8); keeping minimality relaxes consecutive
   overlap sharply to $\ell - 1 \le b_{i-1} - a_i$.
3. **Compiling Lean counterexample**:
   - [`Set.exists_counterexample_int2_minimal_strict_overlap`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1053)
     in [`PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean).
4. **Amended theorems**:
   - Greedy `ℓ`-powerful subset (exact $b_{i-1} - a_i \ge \ell$, `b i - ℓ + 1 ≤ a j`):
     [`Set.IsPowerfulIntervalSet.exists_standardForm_half_powerful`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L892).
   - Minimally `ℓ`-powerful subset (sharp overlap $\ell - 1 \le b_{i-1} - a_i$, `b i - ℓ + 2 ≤ a j`):
     [`Set.IsPowerfulIntervalSet.exists_min_standardForm_half_powerful`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1026).

---

#### 2. Theorem 8 — Boundary Degeneration (`t = 1`) and Non-Strict `min ≤ max` Ordering

1. **Source location**: `main.tex`, lines 703–723 (Theorem 8).
2. **Counterexamples & mathematical issues**:
   The displayed chain in Theorem 8,
   $$0 = a_1 < a_2 < \min(a_3, b_1) < \max(a_3, b_1) < \cdots < \min(a_t, b_{t-2}) < \max(a_t, b_{t-2}) < b_{t-1} < b_t = n,$$
   contains two strict boundary edge cases that can fail under the stated hypotheses $0 < 4\ell \le n$:
   - **(a) Single-interval degeneration (`t = 1`)**: For $\ell = 1$, $n = 4$, and
     $\mathcal{H} = \{(0, 4)\}$, $\mathcal{H}$ is $4\ell$-powerful in $(0, n)$, yet its only
     $\ell$-powerful subset has $t = 1$ interval, so $a_2$ and $b_{t-1}$ do not even exist.
   - **(b) Coincidence $\min(a_i, b_{i-2}) = \max(a_i, b_{i-2})$ (`t ≥ 3`)**: For $\ell = 2$, $n = 16$,
     and $\mathcal{H} = \{(0, 8), (1, 15), (8, 16)\}$, $\mathcal{H}$ is $8$-powerful ($4\ell$-powerful)
     in $(0, 16)$, yet every $2$-powerful subset in standard form either equals $\mathcal{H}$ (with
     $t = 3$ and $a_3 = 8 = b_1$, so $\min(a_3, b_1) = \max(a_3, b_1) = 8$) or equals
     $\{(0, 8), (8, 16)\}$ (with $t = 2$ and $a_2 = 8 = b_1$, failing $a_2 < b_1$). Note that the
     last sentence of Theorem 8 (lines 721–722) explicitly exempts the pairs $(a_i, b_{i-2})$
     from differing by $\ge \ell$, which is why the proof of Theorem 9 never needs
     $a_i \ne b_{i-2}$.
3. **Compiling Lean counterexamples**:
   - (`t = 1` case):
     [`Set.exists_counterexample_mainint_two_le_card`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1296).
   - (`min = max` case):
     [`Set.exists_counterexample_mainint_strict_min_lt_max`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1323).
4. **Amended theorems**:
   - Signed separation across all `t ≥ 1`:
     [`Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful_signed`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1119).
   - Interleaved order guarded by `2 ≤ t` and `3 ≤ t` with `min (a i) (b (i - 2)) ≤ max (a i) (b (i - 2))`:
     [`Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1241).

---

#### 3. Theorem 10 (Bounded Degree Induced Menger) — Omitted Maximum-Degree Hypothesis in the Displayed Statement

1. **Source location**: `main.tex`, lines 1175–1183 (Theorem 10).
2. **Counterexample & mathematical issue**:
   While the surrounding prose (line 1173) states "under an additional bounded degree restriction",
   the formal statement block of Theorem 10 fixes $\Delta \ge 1$ and $C(\Delta) > 0$ and then
   quantifies "Let $G$ be a graph" without requiring $\Delta(G) \le \Delta$. Without that degree
   hypothesis, for any constant $C > 0$, taking $k = 2$ and the complete bipartite graph
   $G = K_{2C+1, 2C+1}$ with bipartition $S, T$ gives neither $2$ $S$–$T$ paths at distance
   $\ge 2$ (since every $s \in S$ and $t \in T$ are adjacent, distance $1$) nor a vertex separator
   $X$ of size $\le kC = 2C$ (any $X$ with $|X| \le 2C$ misses at least one vertex in $S$ and one
   in $T$, which form a length-$1$ $S$–$T$ path).
3. **Compiling Lean counterexamples**:
   - [`SimpleGraph.not_hasCoarseMengerProp_completeBipartiteGraph`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1157)
     and
     [`SimpleGraph.not_unbounded_degree_induced_menger`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1191).
4. **Amended definitions & unconditional base case**:
   - [`SimpleGraph.BoundedDegreeInducedMengerAtUniv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L764)
     (adding `(∀ v : V, (G.neighborSet v).encard ≤ Δ)`) and global version
     [`SimpleGraph.BoundedDegreeInducedMengerUniv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L796),
     plus the unconditional `Δ = 0` base case
     [`SimpleGraph.boundedDegreeInducedMengerAtUniv_zero`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1089).

---

#### 4. Theorem 11 Prose — False Lower Bound $n \ge \lfloor 3k/2 \rfloor$ Claimed via `r` Copies

1. **Source location**: `main.tex`, line 1198 (prose following Theorem 11).
2. **Counterexample & mathematical issue**:
   The prose at line 1198 claims "Here we need $n \ge \lfloor 3k/2 \rfloor$ (as taking $r$ copies of our
   construction (Theorem 3) ... gives a graph which does not contain $2r + 1$ paths at pairwise
   distance three, but no set of $3r - 1$ balls of radius at most $\ell$ separate $S$ from $T$)".
   Both the `r`-copy arithmetic and the global bound are off by $1$ or fail on small $k$:
   - **(a) On `r` copies of `counterGraph ℓ` (`k = 2r + 1`)**: Failing $3r - 1$ balls only proves
     $n \ge 3r$, whereas $\lfloor 3(2r + 1)/2 \rfloor = 3r + 1$; indeed, the $3r$-element set
     $S = \bigcup_{i < r} S_i$ itself is a $0$-coarse (hence $\ell$-coarse) separator of $r$ copies.
   - **(b) Globally across all simple graphs**: At $k = 2$ (every $d \ge 1$), Theorem 9 gives
     $n = 1 < 3 = \lfloor 3 \cdot 2 / 2 \rfloor$; at $k = 1$, $n = 0 < 1 = \lfloor 3 \cdot 1 / 2 \rfloor$.
3. **Compiling Lean counterexamples**:
   - (`r`-copy `3r`-separator witness):
     [`Papers.arxiv_2401_06685.exists_counterexample_linearBall_floor_bound`](Papers/arxiv_2401_06685/Main.lean) and
     [`Papers.arxiv_2401_06685.sigmaCounterGraph_hasCoarseSeparatorCardLe_three_mul`](Papers/arxiv_2401_06685/Main.lean).
   - (Global failure at `k = 2` and `k = 1`):
     [`Papers.arxiv_2401_06685.not_three_mul_div_two_le_linearBallCoarseMenger`](Papers/arxiv_2401_06685/Main.lean).
4. **Amended sharp theorem & conjecture**:
   - Sharp `r`-copy lower bound `3 * r ≤ n` for `k = 2 * r + 1` and `d ≥ 3`:
     [`Papers.arxiv_2401_06685.three_mul_le_of_linearBallCoarseMenger`](Papers/arxiv_2401_06685/Main.lean) (with path failure
     [`Papers.arxiv_2401_06685.sigmaCounterGraph_not_hasDistSeparatedPaths`](Papers/arxiv_2401_06685/Main.lean) and separator
     lower bound [`Papers.arxiv_2401_06685.sigmaCounterGraph_not_hasCoarseSeparatorCardLe`](Papers/arxiv_2401_06685/Main.lean)).
   - Canonical open conjecture:
     [`SimpleGraph.LinearBallCoarseMengerConjectureUniv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L848).

---

#### 5. Theorem 12 (Georgakopoulos's Conjecture) — Quantifier Range `k ≥ 1` and Missing Nonemptiness on `V(G)`

1. **Source location**: `main.tex`, lines 1201–1209 (Theorem 12, Georgakopoulos's conjecture).
2. **Counterexamples & mathematical issues**:
   The statement quantifies over all integers $k, d \ge 1$ and all graphs $G$:
   - **(a) Failure at $k = 1$**: For $k = 1$ and any nonempty graph $G$ with $S = \emptyset$ and
     $T = V(G)$, there is no single $S$–$T$ path, whereas for every $x \in V(G)$ the second outcome
     ("there do not exist $k - 1 = 0$ paths pairwise at distance $\ge \ell$ and at distance $\ge \ell$
     from $x$") is vacuously false because $0$ paths always exist.
   - **(b) Failure on the null/empty graph ($V(G) = \emptyset$)**: On the empty vertex type, neither
     $k \ge 1$ $S$–$T$ paths nor any center vertex $x \in V(G)$ can exist.
3. **Compiling Lean counterexamples**:
   - (`k = 1` failure):
     [`SimpleGraph.not_georgakopoulos_at_one`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1200).
   - (Empty graph failure):
     [`SimpleGraph.not_georgakopoulos_without_nonempty`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1210).
4. **Amended definitions & unconditional conditional / base results**:
   - [`SimpleGraph.GeorgakopoulosCoarseMengerConjectureUniv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L973)
     (requiring `2 ≤ k` globally and `[Nonempty V]` inside
     [`SimpleGraph.GeorgakopoulosCoarseMengerConjectureAtUniv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L938)),
     together with the standard Lean axioms implication from `CoarseMengerConjectureAtUniv` for `k ≥ 2`
     ([`SimpleGraph.CoarseMengerConjectureAtUniv.georgakopoulos`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean#L1000))
     and unconditional `k = 2` resolution
     ([`SimpleGraph.georgakopoulosCoarseMengerConjectureAtUniv_two`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/TwoPaths.lean#L1028)).

---

### Proof-Level and Typographical Formalization notes in Source Prose

* **Section 2 (`main.tex:318`)**: "...pairwise at distance at least $d$" is a typo for distance `3` (matching lines 127, 296, 508; formalized for $d = 3$ in [`Counterexample.lean`](Papers/arxiv_2401_06685/Counterexample.lean) and for all $d \ge 3$ in [`Main.lean`](Papers/arxiv_2401_06685/Main.lean)).
* **Section 2, proof of Theorem 5 (`main.tex:493–506`)**:
  - Line 493 claims induction base case $k = 1$ ("If $k = 1$ the result is clear"), even though $G_k$ is defined only for $k \ge 2$ (`main.tex:322`);
  - Lines 495–499 treat $k \ge 2$ uniformly using the two root children $a_1, a_2$ and subtree copies $G_{k-1}$ (`main.tex:497`), which exist only for $k \ge 3$;
  - Lines 504–506 take a subpath of length $h \ge 2$ and apply the inductive hypothesis to a copy of $G_{h-1}$ at child $c$ (so the base case $h = 2$ uses $G_1$ as well). In [`DisjointPaths.lean`](Papers/arxiv_2401_06685/DisjointPaths.lean), `k = 2` is proved directly via `Fin 4` crossing and root-neighbor exhaustion, and `3 ≤ k` uses only depth-`1` subtree embeddings.
* **Section 3, Theorem 7 proof (`main.tex:661`)**: `Choose \mathcal{H}' \subseteq \mathcal{H}_2` is a typo for `\mathcal{H}_1`.
* **Section 3, Claim `(4)` numbering (`main.tex:866, 888`)**: Two consecutive claims are both numbered `(4)` (distinguished in [`Supercomponent.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Supercomponent.lean) as 4-component threshold vs joint distance to `R`).
* **Section 3, proof of Claim `(5)` (`main.tex:924–926`)**:
  - Line 924 writes $(|Q| - 2 + (|X_1| - 1)/2)/2$, which can fail when the shortest exit of $Q^*$ to the surface passes through $f_1$'s side unless $Q^*$ attaches via $X_1$ so that every vertex in $X_1 \cup Q^*$ has surface distance at most $k_0 := (|X_1 \cup Q^*| - 1)/2$; choosing a last vertex of $Q^*$ within distance $k_0$ of the surface handles the attachment uniformly via a connected walk inside $X_1 \cup Q^*$.
  - Line 926 writes $\Delta(X_1) + 1$ for $|\Delta(X_1)| + 1$.
* **Section 3, Claim `(7)` (`main.tex:974–981`)**: Derived from Theorem 8, inheriting the $s = 1$ edge case (where the theorem handles $s = 1$ directly at line 1130) and $\min \le \max$ for $s \ge 3$; formalized in [`TwoPaths.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/TwoPaths.lean) using [`Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful_signed`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean#L1119).
* **Section 3 (`main.tex:1111, 1140`)**: Minor typos `b(v) = 0` (should be `b(v) = n`, matching line 774) and `R(b_j, a_{j+2})` (should be `R(b_i, a_{i+2})`, matching lines 1121, 1138).

## Source & Attribution

- **Title**: *A counterexample to the coarse Menger conjecture*
- **Author(s)**: Tung Nguyen, Alex Scott, Paul Seymour
- **Copyright**: Copyright © 2024 Tung Nguyen, Alex Scott, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06685 (`arXiv:2401.06685v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture Overview

Reusable mathematical infrastructure was extracted into **Layer 3 (`PaperLib`)**, while paper-specific counterexample graphs and main refutations live in **Layer 4 (`Papers/arxiv-2401.06685/`)**:

### Layer 3 (`PaperLib`)
1. [`PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PowerfulInterval.lean): integer interval capture, `ℓ`-powerful and minimally `ℓ`-powerful families, standard form, reversal involution, hereditary separation, half-powerful greedy/minimal reductions (Theorem 6, Theorem 7), and quarter-powerful interleaved separation (Theorem 8).
2. [`PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Basic.lean): canonical `HasDistSeparatedPaths`, `IsCoarseSeparator`, `HasCoarseSeparatorCardLe`, `HasCoarseMengerProp`, `graphPower` reduction from `d = 3` to all `d ≥ 1`, canonical standard Lean axioms conjecture predicates (`CoarseMengerConjectureAtUniv`, `BoundedDegreeInducedMengerAtUniv`, `LinearBallCoarseMengerConjectureAtUniv`, `GeorgakopoulosCoarseMengerConjectureAtUniv`), unconditional `k ∈ {0, 1}` / `Δ = 0` / arbitrary-graph `d = 1` Menger cases (via `SimpleGraph.exists_disjoint_paths_or_separator_lt` in [`PaperLib/Combinatorics/GraphMinor/ThomassenMenger.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/ThomassenMenger.lean)), and boundary counterexamples.
3. [`PaperLib/Combinatorics/SimpleGraph/CoarseMenger/WalkProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/WalkProjection.lean), [`Supercomponent.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/Supercomponent.lean), [`TwoPaths.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CoarseMenger/TwoPaths.lean): walk projection coordinates, `(16ℓ)`-powerful off-walk intervals, walk joints and supercomponent amalgamation, and the unconditional `k = 2` coarse Menger theorem at `d = 3` (`ℓ = 161`, parametrized by `8 * ℓ + c + 2`) and all `d ≥ 1`.

### Layer 4 (`Papers/arxiv-2401.06685/`)
1. [`ZSubdivision.lean`](Papers/arxiv_2401_06685/ZSubdivision.lean): general `Z`-incident edge subdivision `zSubdiv G Z m`, degree preservation, walk lifting, simple-path contraction, and root-to-`Z` cut lemmas.
2. [`RawGraph.lean`](Papers/arxiv_2401_06685/RawGraph.lean): unsubdivided depth-`k` binary-tree counterexample base graph `G_k` (`rawCounterGraph`), tree spine, reflection automorphism, degree-`3` bound, and single-vertex `Z`-bypass walks.
3. [`RawSubtree.lean`](Papers/arxiv_2401_06685/RawSubtree.lean): recursive subtree embeddings `rawSubtreeEmbed : rawCounterGraph (k - d) ↪g rawCounterGraph k` and exact 5-vertex boundary cut classification.
4. [`DisjointPaths.lean`](Papers/arxiv_2401_06685/DisjointPaths.lean): recursive `s₁`–`t₂` disjoint-paths vs non-`Z` short-walk dichotomy (Theorem 5) for all `k ≥ 2`.
5. [`Counterexample.lean`](Papers/arxiv_2401_06685/Counterexample.lean): subdivided counterexample graphs `counterGraphAt` / `counterGraph ℓ`, failure of `2`-ball separation (Theorem 4), failure of `3` paths at distance `3` (Theorem 3), and `[Nontrivial]` threshold witnesses.
6. [`Main.lean`](Papers/arxiv_2401_06685/Main.lean): padded degree-`3` refutations `counterPaddedGraph k ℓ` for all `k ≥ 3, d ≥ 3` (Theorem 2, Section 4), the complete dichotomy `CoarseMengerConjectureAtUniv k d ↔ k ≤ 2` (`3 ≤ d`), and the disjoint-union `r`-copy linear-ball lower bound `3 * r ≤ n` with `main.tex:1198` floor-bound counterexamples (Theorem 11).

---

## Theorem & Label Correspondence

| Source theorem / section (`main.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1 (Menger's theorem, `92–100`) | `SimpleGraph.hasCoarseMengerProp_one_dist_zero`, `SimpleGraph.coarseMengerConjectureAtUniv_dist_one` (via `SimpleGraph.exists_disjoint_paths_or_separator_lt`) | `CoarseMenger/Basic.lean`, `GraphMinor/ThomassenMenger.lean` |
| Theorem 2 (Coarse Menger Conjecture, `108–123`) | `SimpleGraph.CoarseMengerConjectureUniv`, `Papers.arxiv_2401_06685.not_coarseMengerConjecture`, `Papers.arxiv_2401_06685.not_coarseMengerConjectureAtUniv`, `Papers.arxiv_2401_06685.coarseMengerConjectureAtUniv_iff_le_two` | `CoarseMenger/Basic.lean`, `Main.lean` |
| Theorem 3 (`124–131`) | `Papers.arxiv_2401_06685.counterGraph`, `Papers.arxiv_2401_06685.exists_counterexample_construction`, `Papers.arxiv_2401_06685.counterGraph_not_hasCoarseMengerProp` | `Counterexample.lean` |
| Theorem 4 (`298–315`) | `Papers.arxiv_2401_06685.counterGraphAt_not_hasCoarseSeparatorCardLe`, `Papers.arxiv_2401_06685.counterGraphAt_exists_path_edist_gt`, `Papers.arxiv_2401_06685.counterGraph_not_hasCoarseSeparatorCardLe` | `Counterexample.lean` |
| Theorem 5 (`485–507`) | `Papers.arxiv_2401_06685.HasNonZShortWalk`, `Papers.arxiv_2401_06685.rawCounterGraph_disjoint_paths_or_nonZ_shortWalk` | `DisjointPaths.lean` |
| Section 3 (`515–576`) | `Set.IntervalCaptures`, `Set.IsPowerfulIntervalSet`, `Set.IsIntervalStandardForm` | `SetFamily/PowerfulInterval.lean` |
| Theorem 6 (`578–629`) | `Set.IsMinPowerfulIntervalSet.le_left_of_add_two_le`, `Set.IsIntervalStandardForm.hereditary_le_left_of_add_two_le` | `SetFamily/PowerfulInterval.lean` |
| Theorem 7 (`632–640`) *(repaired)* | `Set.IsPowerfulIntervalSet.exists_standardForm_half_powerful`, `Set.IsPowerfulIntervalSet.exists_min_standardForm_half_powerful`, `Set.exists_counterexample_int2_minimal_strict_overlap` | `SetFamily/PowerfulInterval.lean` |
| Theorem 8 (`703–723`) *(repaired)* | `Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful_signed`, `Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful`, `Set.exists_counterexample_mainint_two_le_card`, `Set.exists_counterexample_mainint_strict_min_lt_max` | `SetFamily/PowerfulInterval.lean` |
| Theorem 9 (`748–1162`) | `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_161`, `SimpleGraph.hasCoarseMengerProp_two_three`, `SimpleGraph.coarseMengerConjectureAtUniv_two_three`, `SimpleGraph.coarseMengerConjectureAtUniv_two` | `CoarseMenger/TwoPaths.lean` |
| Section 4 (`1167–1187`) | `Papers.arxiv_2401_06685.exists_bounded_degree_coarseMenger_counterexample`, `Papers.arxiv_2401_06685.not_bounded_degree_coarseMenger_at`, `Papers.arxiv_2401_06685.not_bounded_degree_coarseMenger_of_le` | `Main.lean` |
| Theorem 10 (Bounded degree induced Menger, `1175–1183`) *(repaired)* | `SimpleGraph.BoundedDegreeInducedMengerUniv`, `SimpleGraph.not_hasCoarseMengerProp_completeBipartiteGraph`, `SimpleGraph.not_unbounded_degree_induced_menger`, `SimpleGraph.boundedDegreeInducedMengerAtUniv_zero` | `CoarseMenger/Basic.lean` |
| Theorem 11 (`1189–1198`) *(formalization note repaired)* | `SimpleGraph.LinearBallCoarseMengerConjectureUniv`, `Papers.arxiv_2401_06685.sigmaCounterGraph`, `Papers.arxiv_2401_06685.three_mul_le_of_linearBallCoarseMenger`, `Papers.arxiv_2401_06685.exists_counterexample_linearBall_floor_bound`, `Papers.arxiv_2401_06685.not_three_mul_div_two_le_linearBallCoarseMenger` | `CoarseMenger/Basic.lean`, `Main.lean` |
| Theorem 12 (Georgakopoulos's conjecture, `1201–1209`) *(repaired)* | `SimpleGraph.GeorgakopoulosCoarseMengerConjectureUniv`, `SimpleGraph.CoarseMengerConjectureAtUniv.georgakopoulos`, `SimpleGraph.georgakopoulosCoarseMengerConjectureAtUniv_two`, `SimpleGraph.not_georgakopoulos_at_one`, `SimpleGraph.not_georgakopoulos_without_nonempty` | `CoarseMenger/Basic.lean`, `CoarseMenger/TwoPaths.lean` |

---
