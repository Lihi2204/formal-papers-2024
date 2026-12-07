# Snevily's Conjecture about $\mathcal{L}$-Intersecting Families on Set Systems and its Analogue on Vector Spaces (`arXiv:2403.04139v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, claims, theorems, and corollaries of Jiuqiang Liu, Guihai Yu, Lihua Feng, and Yongjiang Wu, *"Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems and its Analogue on Vector Spaces"* (`arXiv:2403.04139v1`, 2024).

## Formalization Notes

- **Paper**: Jiuqiang Liu, Guihai Yu, Lihua Feng, and Yongjiang Wu, *"Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems and its Analogue on Vector Spaces"*, `arXiv:2403.04139v1` (2024).

All notes below document boundary-parameter omissions in `main.tex` (`arXiv:2403.04139v1`). Each item is paired with a formal counterexample theorem and a sharp repaired theorem in `namespace Papers.arxiv_2403_04139` proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1.1 (`main.tex:113-118`) — Equality Characterization at $n = 2k$

- **Source statement** (`main.tex:113-118`, `arXiv:2403.04139v1`): States the Erdős–Ko–Rado upper bound $|\mathcal{A}| \leq \binom{n - 1}{k - 1}$ together with the star-family equality characterization ("equality holds if and only if $\mathcal{A}$ consists of all $k$-subsets containing a common element") under $n \geq 2k$.
- **Boundary counterexample**: At $n = 2k$ with $k \geq 2$, non-star intersecting $k$-uniform families also attain $\binom{2k - 1}{k - 1}$. For $n = 4, k = 2$, the family $\mathcal{A} = \{\{0, 1\}, \{0, 2\}, \{1, 2\}\}$ on $\{0, 1, 2, 3\}$ is $2$-uniform and intersecting with $|\mathcal{A}| = 3 = \binom{3}{1}$, yet $\bigcap_{A \in \mathcal{A}} A = \emptyset$. Formalized as `Papers.arxiv_2403_04139.thm1_1_eq_counterexample_even`.
- **Repair**: The inequality holds for all $n \geq 2k$ (`Papers.arxiv_2403_04139.thm1_1_bound`), and star uniqueness holds under the sharp strict inequality $n > 2k$ (`Papers.arxiv_2403_04139.thm1_1`).

---

### 2. Theorem 1.2 (`main.tex:130-135`) — Omitted $s \leq k$ Hypothesis

- **Source statement** (`main.tex:130-135`, `arXiv:2403.04139v1`): Cites the Ray-Chaudhuri–Wilson theorem $|\mathcal{A}| \leq \binom{n}{s}$ for a $k$-uniform $\mathcal{L}$-intersecting family $\mathcal{A}$ of subsets of $[n]$ with $|\mathcal{L}| = s$, without stating $s \leq k$ (or $s \leq n$).
- **Boundary counterexample**: When $k < s \leq n$, $\binom{n}{k}$ can exceed $\binom{n}{s}$ while every pair of $k$-subsets automatically intersects in at most $k$ elements. For $n = 5, k = 2$, and $\mathcal{L} = \{0, 1, 2, 3\}$ ($s = 4$), the family $\mathcal{A} = \binom{[5]}{2}$ of all $2$-element subsets is $2$-uniform and $\mathcal{L}$-intersecting, yet $|\mathcal{A}| = \binom{5}{2} = 10 > 5 = \binom{5}{4}$. Formalized as `Papers.arxiv_2403_04139.thm1_2_counterexample`.
- **Repair**: Adding the classical hypothesis $|\mathcal{L}| \leq k$ restores $|\mathcal{A}| \leq \binom{n}{|\mathcal{L}|}$ (`Papers.arxiv_2403_04139.thm1_2`).

---

### 3. Theorem 1.12 (`main.tex:267-272`) — Omitted $s \leq k$ Hypothesis in the Subspace Analogue

- **Source statement** (`main.tex:267-272`, `arXiv:2403.04139v1`): Cites the Frankl–Graham bound $|\mathcal{V}| \leq \qbinom{n}{s}$ for a family $\mathcal{V}$ of $k$-dimensional subspaces of an $n$-dimensional $\mathbb{F}_q$-vector space whose pairwise intersections have dimensions in $\mathcal{L}$ ($|\mathcal{L}| = s$), without stating $s \leq k$.
- **Boundary counterexample**: Over $\mathbb{F}_2^5$ ($q = 2, n = 5$) with $k = 2$ and $\mathcal{L} = \{0, 1, 2, 3\}$ ($s = 4$), the family $\mathcal{V}$ of all $2$-dimensional subspaces of $\mathbb{F}_2^5$ satisfies $\dim(U \cap V) \leq 2 \in \mathcal{L}$ for all distinct $U, V \in \mathcal{V}$, yet $|\mathcal{V}| = \qbinom{5}{2}_2 = 155 > 31 = \qbinom{5}{4}_2$. Formalized as `Papers.arxiv_2403_04139.thm1_12_counterexample`.
- **Repair**: Adding the sharp hypothesis $|\mathcal{L}| \leq k$ yields $|\mathcal{V}| \leq \qbinom{n}{|\mathcal{L}|}$ (`Papers.arxiv_2403_04139.thm1_12`).

---

### 4. Theorem 1.9 (`main.tex:221-226`) — Degenerate Regime $s \geq n$ When $k = 1$ and $l_1 = 0$

- **Source statement** (`main.tex:221-226`, `arXiv:2403.04139v1`): Replaces Snevily's condition $\max \mathcal{L} < \min_{A \in \mathcal{A}} |A|$ (Conjecture 1.7, `main.tex:201`) with the weaker non-membership condition $|A| \notin \mathcal{L}$ (`main.tex:223`) under $n \geq \binom{k^2}{l_1 + 1} s + l_1$. When $k = 1$ and $l_1 = 0$, the threshold evaluates to $\binom{1}{1} s + 0 = s$, allowing $n = s$ (where $\binom{n}{s} = 1$).
- **Boundary counterexample**: On $[2]$ ($n = 2$), $\mathcal{L} = \{0, 2\}$ ($s = 2, l_1 = 0$) and $\mathcal{A} = \{\{0\}, \{1\}\}$ ($k = 1$) satisfy $|A| = 1 \notin \mathcal{L}$, pairwise intersection $|\{0\} \cap \{1\}| = 0 \in \mathcal{L}$, and $n = 2 \geq \binom{1}{1}\cdot 2 + 0$, yet $|\mathcal{A}| = 2 > 1 = \binom{2}{2}$. Formalized as `Papers.arxiv_2403_04139.thm1_9_counterexample`.
- **Repairs**:
  - Under $|A| \notin \mathcal{L}$, adding the natural condition $|\mathcal{L}| < n$ (implicitly used throughout Section 2 whenever $\binom{n}{s} \geq n$ is invoked) makes the bound hold in full generality (`Papers.arxiv_2403_04139.thm1_9`), with sharpness witnessed on $[9]$ by `Papers.arxiv_2403_04139.exists_thm1_9_attainment_fin_nine`.
  - Under Snevily's original Conjecture 1.7 hypothesis $\max \mathcal{L} < \min_{A \in \mathcal{A}} |A|$ (`∀ l ∈ L, ∀ A ∈ 𝒜, l < #A`), Theorem 1.9 holds for every finite ground set without needing $|\mathcal{L}| < n$ separately (`Papers.arxiv_2403_04139.thm1_9_snevily`).

---

### 5. Theorem 1.10 (`main.tex:233-239`) — Degenerate Regime $s \geq n$ When $k = 1$ and $l_1 = 0$

- **Source statement** (`main.tex:233-239`, `arXiv:2403.04139v1`): Extends the $|A| \notin \mathcal{L}$ hypothesis to $t$-wise $\mathcal{L}$-intersecting families under $n \geq \binom{k^2}{l_1 + 1} s + l_1$, which similarly permits $n = s$ when $k = 1$ and $l_1 = 0$.
- **Boundary counterexample**: For $t = 3$ on $[4]$ ($n = 4$), $\mathcal{L} = \{0, 2, 3, 4\}$ ($s = 4, l_1 = 0$) and $\mathcal{A} = \{\{0\}, \{1\}, \{2\}, \{3\}\}$ ($k = 1$) satisfy $|A| = 1 \notin \mathcal{L}$, $3$-wise $\mathcal{L}$-intersection, and $n = 4 \geq \binom{1}{1}\cdot 4 + 0$, yet $|\mathcal{A}| = 4 > 2 = (3 - 1)\binom{4}{4}$. Formalized as `Papers.arxiv_2403_04139.thm1_10_counterexample`.
- **Repair**: Adding $|\mathcal{L}| < n$ (and $t \geq 2$) restores $|\mathcal{A}| \leq (t - 1)\binom{n}{|\mathcal{L}|}$ (`Papers.arxiv_2403_04139.thm1_10`).

---

### 6. Lemma 2.9 (`main.tex:583-589`) — Degenerate Regime $s \geq n$ When $k = 1$ and $l_1 = 0$

- **Source statement** (`main.tex:583-589`, `arXiv:2403.04139v1`): States the cross-intersecting bound $|\mathcal{A}| \leq \binom{n}{s}$ under $|A_i| \notin \mathcal{L}$ and $n \geq \binom{k^2}{l_1 + 1} s + l_1$, which also permits $n = s$ when $k = 1$ and $l_1 = 0$.
- **Boundary counterexample**: On $[3]$ ($n = 3, m = 3$), $\mathcal{L} = \{0, 2, 3\}$ ($s = 3, l_1 = 0$) and $A_i = B_i = \{i\}$ for $i \in \{0, 1, 2\}$ ($k = 1$) satisfy conditions (i)–(iii) ($k + 1 = 2 \leq m$, $A_0 \cap A_1 = \emptyset = \bigcap_{i=0}^{2} A_i$) and $n = 3 \geq \binom{1}{1}\cdot 3 + 0$, yet $m = 3 > 1 = \binom{3}{3}$. Formalized as `Papers.arxiv_2403_04139.lem2_9_counterexample`.
- **Repair**: Adding $|\mathcal{L}| < n$ restores $|\mathcal{A}| \leq \binom{n}{|\mathcal{L}|}$ (`Papers.arxiv_2403_04139.lem2_9`).

## Source & Attribution

- **Title**: *Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems and its Analogue on Vector Spaces*
- **Author(s)**: Jiuqiang Liu, Guihai Yu, Lihua Feng, Yongjiang Wu
- **Copyright**: Copyright © 2024 Jiuqiang Liu, Guihai Yu, Lihua Feng, Yongjiang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04139 (`arXiv:2403.04139v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom dependencies**: Every declaration in `Papers.arxiv_2403_04139` and `PaperLib.Combinatorics.SetFamily.SnevilyIntersecting` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms or external theorem pillars are used; all cited results from the extremal set-system and subspace literature (Erdős–Ko–Rado, Ray-Chaudhuri–Wilson, Frankl–Wilson, Alon–Babai–Suzuki, Grolmusz–Sudakov, Snevily, Liu–Zhang–Xiao, Deza–Frankl / Greene–Kleitman / Hsieh, Frankl–Graham, Lefmann / Qian–Ray-Chaudhuri, and Bey's $q$-LYM inequality) are proved in Lean.
- **Open conjecture representation**: Snevily's open Conjecture 1.7 (`main.tex:200-204`) is formalized as the canonical `Prop` definition `Finset.SnevilyIntersectingConjecture` in `PaperLib/Combinatorics/SetFamily/SnevilyIntersecting.lean` and linked in `Papers.arxiv_2403_04139.conj1_7_iff`. None of the proved theorems in the paper depend conditionally on `Finset.SnevilyIntersectingConjecture`.
- **Boundary counterexamples and sharp repairs**: Several statements in `main.tex` omit standard boundary inequalities ($n > 2k$ for star uniqueness in Theorem 1.1; $|\mathcal{L}| \leq k$ in Theorems 1.2 and 1.12; $|\mathcal{L}| < n$ when replacing $\max \mathcal{L} < \min |A|$ by $|A| \notin \mathcal{L}$ at $k = 1, l_1 = 0$ in Theorems 1.9–1.10 and Lemma 2.9). Each discrepancy is accompanied by a formal counterexample and a sharp repaired theorem; see the [Formalization Notes](#formalization-notes) section above for full details.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_04139.lean` | Umbrella module re-exporting all submodules of `Papers.arxiv_2403_04139`. |
| `Papers/arxiv_2403_04139/Defs.lean` | Core set-system and vector-space definitions (`maxSubsetSize`, `IsTWiseIntersectingOf`, `IsHellyFamily`, `IsCrossPairIntersectingOf`, `IsSubspaceIntersectingOf`, `IsSpernerSubspaceFamily`, `maxSubspaceDim`, `subspaceSnevilyThreshold`) and Gaussian binomial product formula (Equation (1)). |
| `Papers/arxiv_2403_04139/SetBackground.lean` | Classical set-system theorems from Section 1 (Theorems 1.1–1.6, Conjecture 1.7, and Theorem 1.8), plus boundary counterexamples for Theorems 1.1 and 1.2. |
| `Papers/arxiv_2403_04139/SetLemmas.lean` | Section 2 Helly, union-size, binomial, shifted Frankl–Wilson, and cross-intersection polynomial results (Lemmas 2.1–2.3, Corollary 2.4, Lemma 2.5, Theorem 2.6, Lemma 2.7 including Claims 1 and 2, and Corollary 2.8). |
| `Papers/arxiv_2403_04139/SetCrossMain.lean` | Boundary counterexamples for Theorems 1.9–1.10 and Lemma 2.9, binomial tail bounds, ground-set sdiff restriction helpers, and the proof of Lemma 2.9. |
| `Papers/arxiv_2403_04139/SetMain.lean` | Proofs of Theorem 1.10 and Theorem 1.9 (both `thm1_9` under $|A| \notin \mathcal{L}, |\mathcal{L}| < n$ and `thm1_9_snevily` under $\max \mathcal{L} < \min |A|$), plus attainment witness on `Fin 9`. |
| `Papers/arxiv_2403_04139/SubspacePrelims.lean` | Classical subspace intersection theorems (Theorems 1.11–1.14 and `thm1_12_counterexample`), Gaussian binomial Lemmas 3.1–3.2, Bey's $q$-LYM inequality (Theorem 3.3), bounded-dimension Sperner rigidity (Theorem 3.4), and the $q$-analogue Sperner theorem (Theorem 4.1). |
| `Papers/arxiv_2403_04139/SubspaceMain.lean` | Shifted subspace Frankl–Wilson bound (`subspace_lzx_bound`), main vector-space results Theorem 1.15, Theorem 1.16, and Corollary 1.17, and attainment witness over $\mathbb{F}_2^5$. |
| `PaperLib/Combinatorics/SetFamily/SnevilyIntersecting.lean` | Canonical statement `Finset.SnevilyIntersectingConjecture` of Snevily's conjecture together with Snevily's $\mathcal{L} = \{0, \dots, s - 1\}$ special cases. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Equation (1) (lines 244–249) | `qBinom_cast_eq_prod_div`, `card_subspaces_eq_qBinom` | `Defs.lean` |
| Theorem 1.1 (lines 113–118) | `thm1_1_bound`, `thm1_1_eq_counterexample_even`, `thm1_1` | `SetBackground.lean` |
| Theorem 1.2 (lines 130–135) | `thm1_2_counterexample`, `thm1_2` | `SetBackground.lean` |
| Theorem 1.3 (lines 143–149) | `thm1_3` | `SetBackground.lean` |
| Theorem 1.4 (lines 157–165) | `thm1_4` | `SetBackground.lean` |
| Theorem 1.5 (lines 172–181) | `thm1_5_unrestricted`, `thm1_5` | `SetBackground.lean` |
| Theorem 1.6 (lines 188–194) | `thm1_6` | `SetBackground.lean` |
| Conjecture 1.7 (lines 200–204) | `Finset.SnevilyIntersectingConjecture`, `conj1_7_iff` | `SnevilyIntersecting.lean`, `SetBackground.lean` |
| Theorem 1.8 (lines 208–212) | `thm1_8` | `SetBackground.lean` |
| Theorem 1.9 (lines 221–226) | `thm1_9_counterexample`, `thm1_9`, `thm1_9_snevily`, `exists_thm1_9_attainment_fin_nine` | `SetCrossMain.lean`, `SetMain.lean` |
| Theorem 1.10 (lines 233–239) | `thm1_10_counterexample`, `thm1_10` | `SetCrossMain.lean`, `SetMain.lean` |
| Theorem 1.11 (lines 254–259) | `thm1_11` | `SubspacePrelims.lean` |
| Theorem 1.12 (lines 267–272) | `thm1_12_counterexample`, `thm1_12` | `SubspacePrelims.lean` |
| Theorem 1.13 (lines 279–285) | `thm1_13` | `SubspacePrelims.lean` |
| Theorem 1.14 (lines 291–296) | `thm1_14` | `SubspacePrelims.lean` |
| Theorem 1.15 (lines 303–309) | `subspace_lzx_bound`, `thm1_15` | `SubspaceMain.lean` |
| Theorem 1.16 (lines 311–318) | `thm1_16`, `exists_thm1_16_attainment_zmod_two` | `SubspaceMain.lean` |
| Corollary 1.17 (lines 324–331) | `cor1_17` | `SubspaceMain.lean` |
| Lemma 2.1 (lines 345–349) | `lem2_1` | `SetLemmas.lean` |
| Lemma 2.2 (lines 355–361) | `lem2_2` | `SetLemmas.lean` |
| Lemma 2.3 (lines 363–366) | `lem2_3` | `SetLemmas.lean` |
| Corollary 2.4 (lines 371–374) | `cor2_4` | `SetLemmas.lean` |
| Lemma 2.5 (lines 379–382) | `lem2_5` | `SetLemmas.lean` |
| Theorem 2.6 (lines 398–402) | `thm2_6` | `SetLemmas.lean` |
| Lemma 2.7 (lines 414–419) | `lem2_7` | `SetLemmas.lean` |
| Claim 1 (in Lemma 2.7, line 447) | `lem2_7_claim1` | `SetLemmas.lean` |
| Claim 2 (in Lemma 2.7, line 454) | `lem2_7_claim2` | `SetLemmas.lean` |
| Corollary 2.8 (lines 490–495) | `cor2_8` | `SetLemmas.lean` |
| Lemma 2.9 (lines 583–589) | `lem2_9_counterexample`, `lem2_9` | `SetCrossMain.lean` |
| Lemma 3.1 (lines 700–704) | `lem3_1` | `SubspacePrelims.lean` |
| Lemma 3.2 (lines 729–734) | `lem3_2` | `SubspacePrelims.lean` |
| Theorem 3.3 (lines 751–757) | `thm3_3` | `SubspacePrelims.lean` |
| Theorem 3.4 (lines 762–769) | `thm3_4` | `SubspacePrelims.lean` |
| Theorem 4.1 (lines 840–843) | `thm4_1` | `SubspacePrelims.lean` |
