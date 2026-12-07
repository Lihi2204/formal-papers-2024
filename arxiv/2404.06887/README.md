# Formalization of arXiv:2404.06887 — *Quotient sets in nonabelian groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Vsevolod F. Lev, *Quotient sets in nonabelian groups* ([arXiv:2404.06887](https://arxiv.org/abs/2404.06887))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2404.06887.lean` (`Papers.arxiv_2404_06887`)
- **Layer 3 companion**: `PaperLib.Combinatorics.Additive.KempermanWehn` (`PaperLib/Combinatorics/Additive/KempermanWehn.lean`, `PaperLib/Combinatorics/Additive`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). Zero `megatheorem`s and zero open-conjecture hypotheses.

## Formalization Notes

All differences from the source statements, missing side conditions, and proof-step gaps discovered in
`main.tex` (*Quotient sets in nonabelian groups*, Vsevolod F. Lev)
are documented below: (1) exact source location, (2) mathematical
explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying all remaining
original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Missing normalizer hypothesis in Lemma 4 (Section 2, lines 223–226)

1. **Source location**: `main.tex`, Section 2, Lemma 4 (lines 223–226).
2. **Counterexample explanation**: Lemma 4 states that for any subgroup $H \le G$ and element $g \in G \setminus H$, the union $H \cup g H$ is a subgroup if and only if $g^2 \in H$. In a nonabelian group, $g^2 \in H$ alone is insufficient: when $g \notin N(H)$, the set $H \cup g H$ can fail to be closed under inversion and multiplication (in particular, $H g \ne g H$ prevents closure under $(a, b) \mapsto a^{-1} b$ asserted on line 233). Taking $G = \mathrm{DihedralGroup}\, n$ with $(2 : \mathbb{Z}/n\mathbb{Z}) \ne 0$ (including both finite dihedral groups $D_8 = \mathrm{DihedralGroup}\, 4$ and the infinite dihedral group $D_\infty = \mathrm{DihedralGroup}\, 0$), $H = \{r(0), \mathrm{sr}(0)\}$ (`Papers.arxiv_2404_06887.DihedralGroup.reflectionSubgroup n`), and $g = \mathrm{sr}(1)$, we have $g \notin H$ and $g^2 = r(0) \in H$, yet $H \cup g H = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\}$ contains $r(-1) = \mathrm{sr}(1) \cdot \mathrm{sr}(0)$ without its inverse $r(1)$ and therefore is not the carrier of any subgroup of $\mathrm{DihedralGroup}\, n$. Note that when Lemma 4 is invoked in the proof of Lemma 7 (lines 347–349; mis-cited in `main.tex` line 348 as Lemma 3 instead of Lemma 4), the paper already proved $a^{-1} b \in N(H)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_06887/CosetPreliminaries.lean`):
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_subgroup_coe_eq_union_sr_one_coset`
4. **Sharp amended theorems** (`Papers/arxiv_2404_06887/CosetPreliminaries.lean`):
   - `Papers.arxiv_2404_06887.Subgroup.unionLeftCosetSubgroup`
   - `Papers.arxiv_2404_06887.Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff` (exact equivalence `g ∈ normalizer (H : Set G) ∧ g ^ 2 ∈ H` for `g ∉ H`)
   - `Papers.arxiv_2404_06887.Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff_of_mem_normalizer` (guarded equivalence under `g ∈ normalizer (H : Set G)`)

---

### 2. Omitted non-normalizer self-inverse double-coset branch in Lemma 7 (Section 3, lines 329–353)

1. **Source location**: `main.tex`, Section 3, Lemma 7 (lines 329–353). (Also note two internal cross-reference label typos in the proof: line 341 cites Lemma 4 instead of Lemma 2 for $|H g \cap g H| \le \frac{1}{2} |H|$, and line 348 cites Lemma 3 instead of Lemma 4 for $H \cup (a^{-1} b) H$ being a subgroup.)
2. **Counterexample explanation**: Lemma 7 asserts that if $H \le G$ is a finite subgroup and $A \subseteq a H \cup b H$ satisfies $|A| > \frac{9}{5} |H|$ and $|A^{-1} A| \le 3 |H|$, then $A$ satisfies either condition (i) or condition (ii) of Theorem 1 according to whether $(a^{-1} b)^2 \in H$ or $(a^{-1} b)^2 \notin H$. In the proof (lines 345–347), the paper proves $|X^{-1} a^{-1} b Y| > |H|$ and $|Y^{-1} b^{-1} a X| > |H|$ when $a^{-1} b \notin N(H)$ and concludes $|A^{-1} A| > 3 |H|$ from Equation (1) (`main.tex` line 306) as if the sets $H$, $X^{-1} a^{-1} b Y$, and $Y^{-1} b^{-1} a X$ were pairwise disjoint. In reality, when $a^{-1} b \notin N(H)$, the two cross-products lie in $H (a^{-1} b) H$ and $H (b^{-1} a) H$, which need not be disjoint: whenever $H (a^{-1} b) H = H (b^{-1} a) H$ is a self-inverse double coset of size $2 |H|$, both cross-products coincide with $H (a^{-1} b) H$ and $A^{-1} A = H \sqcup H (a^{-1} b) H$ has size $3 |H|$. Specifically, in both $D_\infty = \mathrm{DihedralGroup}\, 0$ and $D_8 = \mathrm{DihedralGroup}\, 4$, taking $H = \mathrm{reflectionSubgroup}\, n = \{r(0), \mathrm{sr}(0)\}$ ($|H| = 2$), $a = 1$, $b = \mathrm{sr}(1)$, and $A = A_n = \mathrm{selfInvQuotientSet}\, n = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\}$ gives $|A_n| = 4 > \frac{9}{5} |H|$, $|A_n^{-1} A_n| = 6 \le 3 |H|$, and $(a^{-1} b)^2 = r(0) \in H$, yet $A_n^{-1} A_n = \{r(0), \mathrm{sr}(0), r(1), r(-1), \mathrm{sr}(1), \mathrm{sr}(-1)\}$ is not a subgroup (so condition (i) fails for every finite subgroup $K \le G$) and no order-two subgroup $K \subseteq A_n^{-1} A_n$ admits an element $z \in N(K)$ with $z^2 \notin K$ (so condition (ii) fails for every finite subgroup $K \le G$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_06887/DihedralCounterexample.lean` & `Papers/arxiv_2404_06887/Sufficiency.lean`):
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_subgroup_coe_eq_inv_mul_self_selfInvQuotientSet`
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero`
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four`
4. **Sharp amended theorems** (`Papers/arxiv_2404_06887/Sufficiency.lean`):
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset`
   - `Papers.arxiv_2404_06887.Set.subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul` (full three-way classification separating `(a⁻¹ * b) ∈ normalizer H ∧ (a⁻¹ * b) ^ 2 ∈ H` -> branch (i), `(a⁻¹ * b) ∈ normalizer H ∧ (a⁻¹ * b) ^ 2 ∉ H` -> branch (ii), and `a⁻¹ * b ∉ normalizer H` with self-inverse double coset `H (a⁻¹ * b) H = H (b⁻¹ * a) H` of cardinality `2 * H.ncard`)
   - `Papers.arxiv_2404_06887.Set.subset_two_leftCosets_dichotomy_of_not_selfInv_doubleCoset` (faithful two-branch corollary once the self-inverse double-coset branch is excluded)

---

### 3. Omitted third structural branch in Theorem 1 (Section 1, lines 121–134 & Section 4, lines 398–400, 425–427)

1. **Source location**: `main.tex`, Section 1, Theorem 1 (lines 121–134), and Section 4 (lines 398–400, 425–427). (Note also the minor typo "the $|A|^2 < \frac{8}{5} |A|$" in line 100 of the Introduction, which should read "$|A^2| < \frac{8}{5} |A|$".)
2. **Counterexample explanation**: Theorem 1 asserts that a finite subset $A$ of a group $G$ satisfies $|A^{-1} A| < \frac{5}{3} |A|$ if and only if (i) $A \subseteq a H$ with $|A| > \frac{3}{5} |H|$ or (ii) $A \subseteq a H \cup b H$ with $a^{-1} b \in N(H)$, $(a^{-1} b)^2 \notin H$, and $|A| > \frac{9}{5} |H|$. Because Section 4 invokes the incomplete Lemma 7 at lines 399–400 (in the non-stabilized case $A F \ne A$) and at lines 425–427 (in the $k = |A| / |F| = 2$ stabilized case), the necessity direction of Theorem 1 omits a third genuine nonabelian branch:
   - **(iii)** there exist a finite subgroup $H \le G$ and $a, b \in G$ with $a^{-1} b \notin N(H)$, $|H (a^{-1} b) H| = 2 |H|$, $H (a^{-1} b) H = H (b^{-1} a) H$, $A \subseteq a H \cup b H$, and $|A| > \frac{9}{5} |H|$, in which case $A^{-1} A = H \sqcup H (a^{-1} b) H$ is a disjoint union of $H$ and a single self-inverse double coset of size $2 |H|$.
   - On `A = Papers.arxiv_2404_06887.DihedralGroup.selfInvQuotientSet n` in both $D_8 = \mathrm{DihedralGroup}\, 4$ and $D_\infty = \mathrm{DihedralGroup}\, 0$, we have $|A| = 4$ and $|A^{-1} A| = 6 < \frac{20}{3} = \frac{5}{3} |A|$, yet neither condition (i) nor condition (ii) holds over any finite subgroup $K \le G$. In commutative groups (`[CommGroup G]`), $N(H) = \top$ rules out branch (iii), so Lev's two-branch classification is exact in the abelian setting.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_06887/CosetDecomposition.lean`):
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_four`
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_zero`
   - Strict proper-subset nonabelian witness in `DihedralGroup 4 × Multiplicative (ZMod 3)` (`|H| = 6`, `|A| = 11`, `|A⁻¹ * A| = 18`): `Papers.arxiv_2404_06887.Set.exists_nonabelian_proper_subset_selfInv_doubleCoset_lt_five_thirds`
4. **Sharp amended theorems** (`Papers/arxiv_2404_06887/QuotientSetStructure.lean`):
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff` (three-branch if-and-only-if classification)
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_and_structure` (full equivalence with `Moreover` quotient-set decomposition in all three branches)
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_rightCoset` and `Papers.arxiv_2404_06887.Set.ncard_mul_inv_self_lt_five_thirds_iff` (right-coset symmetry formulations including the index-two subgroup swap on branch (iii))
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup` (exact two-branch specialization in `[CommGroup G]`)

---

### 4. Refutation of Conjecture 1 for all $n \ge 2$ (Section 5, lines 554–564)

1. **Source location**: `main.tex`, Section 5, Conjecture 1 (lines 554–564, including the missing vertical bars in `$|A^{-1}A|=(2|A_0|-1)H$` on line 563 and the unstated assumption on line 572 that $n = 2$ corresponds to the two-branch Theorem 1).
2. **Counterexample explanation**: Conjecture 1 asserts that for every finite subset $A$ of a group $G$ and every integer $n \ge 1$ satisfying $|A^{-1} A| < \left(2 - \frac{1}{n+1}\right) |A|$, there exist a finite subgroup $H \le G$ and a subset $A_0 \subseteq A$ of size $|A_0| \le n$ contained in a single left coset of $N(H)$ such that $A \subseteq A_0 H$, $|A_0 H| = |A_0| |H|$, $|A| > \left(2 - \frac{1}{n+1}\right)^{-1} (2 |A_0| - 1) |H|$, $A^{-1} A = A_0^{-1} A_0 H$, and $|A^{-1} A| = (2 |A_0| - 1) |H|$. While true for $n = 1$ in arbitrary groups and for $n = 2$ in commutative groups, Conjecture 1 fails unconditionally under standard Lean axioms for **every** integer $n \ge 2$ in the infinite dihedral group $G = D_\infty = \mathrm{DihedralGroup}\, 0$ on $A = \mathrm{selfInvQuotientSet}\, 0 = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\}$:
   - First, $|A| = 4$ and $|A^{-1} A| = 6 < \left(2 - \frac{1}{n+1}\right) \cdot 4$ for every integer $n \ge 2$.
   - Second, every finite subgroup $H \le D_\infty$ has $|H| \in \{1, 2\}$, and every subgroup $H \le D_\infty$ of order $2$ is $\{r(0), \mathrm{sr}(k)\}$, which satisfies $N(H) = H$. Hence $|H| = 2$ forces $A \subseteq x N(H) H = x H$ and $|A| \le 2$, impossible since $|A| = 4$.
   - Thus $|H| = 1$ ($H = \bot$) is forced, and $A \subseteq A_0 H$ with $A_0 \subseteq A$ forces $|A_0| = 4$. For $n \in \{2, 3\}$, this directly refutes $|A_0| \le n$ (counterexample to even the first paragraph of Conjecture 1 alone), while for all $n \ge 2$ it forces $(2 |A_0| - 1) |H| = 7 \ne 6 = |A^{-1} A|$. (When $n \ge 4$, $H = \bot$ and $A_0 = A$ do satisfy every clause of the first paragraph of Conjecture 1, showing that $n \le 3$ is sharp for the weak refutation.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_06887/DihedralCounterexample.lean` & `Papers/arxiv_2404_06887/ConjectureSharpness.lean`):
   - `Papers.arxiv_2404_06887.DihedralGroup.ncard_le_two_of_finite_subgroup_zero`
   - `Papers.arxiv_2404_06887.DihedralGroup.normalizer_eq_self_of_ncard_eq_two_zero`
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_normalizer_coset_cover_selfInvQuotientSet_zero` (disproof of full Conjecture 1 for all $n \ge 2$)
   - `Papers.arxiv_2404_06887.DihedralGroup.not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero` (disproof of the first paragraph alone for $n \in \{2, 3\}$)
   - `Papers.arxiv_2404_06887.DihedralGroup.exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero` (sharpness of $n \le 3$ showing the first paragraph holds for $n \ge 4$ with $H = \bot$, $A_0 = A$)
4. **Sharp repaired / valid theorems** (`Papers/arxiv_2404_06887/ConjectureSharpness.lean` & `Papers/arxiv_2404_06887/QuotientSetStructure.lean`):
   - `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves` ($n = 1$ in arbitrary groups)
   - `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_five_thirds` ($n = 2$ in commutative groups `[CommGroup G]`)
   - `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_two_of_branches` ($n = 2$ in arbitrary groups when branches (i) or (ii) hold)
   - `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover` (Proposition 2, together with nonabelian witness `Papers.arxiv_2404_06887.Set.exists_nonabelian_normalizer_coset_cover_lt_two_sub_inv_succ`)

---

### 5. Nonabelian proof-step gap in Section 4 (`|F| \mid r(g)`, lines 436–442)

1. **Source location**: `main.tex`, Section 4, lines 436–442 (leading to the half-threshold estimate $|Q_1| \ge |A| + |F|$).
2. **Counterexample explanation**: Lines 436–439 argue that under $A F = A$, to every representation $g = a^{-1} b$ ($a, b \in A$) correspond $|F|$ distinct representations $g = (f a)^{-1} (f b)$ for $f \in F$ — adding the parenthetical remark "(Notice that these representations are 'legal' in the sense that both $a f$ and $b f$ lie in $A$)" — and deduce that $|F| \mid r(g)$ for every $g \in G$ and hence that the number of elements $g \in Q$ with $r(g) = m$ is divisible by $|F|$. In a nonabelian group, $A F = A$ guarantees $a f, b f \in A$ (not $f a, f b \in A$), whereas $(a f)^{-1} (b f) = f^{-1} (a^{-1} b) f \ne a^{-1} b$ in general and $(f a)^{-1} (f b)$ need not lie in $A^{-1} \times A$. In fact, $|F| \mid r(g)$ fails for sets invariant under $A F = A$ in nonabelian groups (which accounts for both why $|Q_1| \ge |A| + |F|$ holds and why line 436 is invalid as stated): for instance, in $\mathrm{Sym}_4$ with $F = \{\mathrm{id}, (0\ 1)\}$ ($|F| = 2$) and $A = F \cup (1\ 2) F \cup (2\ 3) F$ ($|A| = 6$, $A F = A$), the element $g = (1\ 2)^{-1} (2\ 3) = (1\ 2)(2\ 3)$ has $r(g) = 1$, which is not divisible by $|F| = 2$.
3. **Why $|Q_1| \ge |A| + |F|$ nonetheless holds** (`Papers/arxiv_2404_06887/StabilizerReduction.lean`):
   - Under right stability $A F = A$, the representation count $r(g)$ is invariant along left $F$-cosets (via right translation `g ↦ g * f`), proved in `Papers.arxiv_2404_06887.Set.inv_convolution_self_mul_of_mem_highRepSubgroup`: `A⁻¹.convolution A (g * f) = A⁻¹.convolution A g` for all $f \in F$.
   - Hence the half-threshold set $Q_1 = \mathrm{halfRepSet}\, A$ is right-stable under $F$ (`Papers.arxiv_2404_06887.Set.halfRepSet_mul_highRepSubgroup_eq`), so $|F| \mid |Q_1|$ (`Papers.arxiv_2404_06887.Set.ncard_highRepSubgroup_dvd_ncard_halfRepSet`) unconditionally without needing $|F| \mid r(g)$.
   - Comparing the total sum $\sum_{g \in Q} r(g) = |A|^2$ against the upper bounds $2 r(g) \le |A|$ on $Q \setminus Q_1$ (in integers, avoiding $|F| \mid r(g)$), $r(g) = |A|$ on $F$, and $r(g) \le |Q| - |A|$ on $Q_1 \setminus F$, together with $3 |A| \le 2 |Q|$ (`three_mul_ncard_le_two_mul_ncard_inv_mul_self`), yields $|Q_1| \ge |A| + |F|$ (`Papers.arxiv_2404_06887.Set.ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet`) cleanly under standard Lean axioms.

## Source & Attribution

- **Title**: *Quotient sets in nonabelian groups*
- **Author(s)**: Vsevolod F. Lev
- **Copyright**: Copyright © 2024 Vsevolod F. Lev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06887 (`arXiv:2404.06887v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Improvements

1. **Unconditional standard Lean axioms Kemperman–Wehn theorem in Layer 3 (`PaperLib/Combinatorics/Additive/KempermanWehn.lean`)**:
   - Proves the nonabelian Kemperman–Wehn representation inequality $|A| + |B| \le |A \cdot B| + (A \star B)(g)$ (`Finset.card_add_card_le_card_mul_add_convolution`, `Set.ncard_add_ncard_le_ncard_mul_add_convolution`, plus additive counterparts) from first principles under standard Lean axioms via lexicographic minimization and Kemperman–DeVos $e$-transforms.
   - Develops a reusable `Set`-level convolution calculus (`Set.convolution`, shifted-intersection identities, translation covariance, finiteness-free support and inversion identities) plus a nonabelian equality witness in $\mathrm{Sym}_3$ and a membership sharpness counterexample in $\mathbb{Z}/4\mathbb{Z}$.
2. **Complete identification and repair of 4 formalization notes + 1 nonabelian proof-step gap (`## Formalization Notes`)**:
   - **Note 1 (Lemma 4)**: Disproves $H \cup g H \le G \iff g^2 \in H$ in `DihedralGroup n` for $(2 : \mathbb{Z}/n\mathbb{Z}) \ne 0$ and proves the exact equivalence $g \in N(H) \wedge g^2 \in H$ (`Papers.arxiv_2404_06887.Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff`).
   - **Note 2 (Lemma 7)**: Exposes the omitted non-normalizer self-inverse double-coset branch using $A_n = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\}$ in both $D_8$ and $D_\infty$ and proves the sharp three-way trichotomy (`Papers.arxiv_2404_06887.Set.subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul`).
   - **Note 3 (Theorem 1)**: Disproves the unamended two-branch classification in $D_8$ and $D_\infty$ and proves the complete, repaired three-branch if-and-only-if structure theorem (`Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_and_structure`), its right-coset symmetry (`Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_rightCoset`, `Papers.arxiv_2404_06887.Set.ncard_mul_inv_self_lt_five_thirds_iff`), and the exact two-branch specialization in commutative groups (`Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup`), together with strict proper-subset nonabelian witnesses in all three branches ($\mathrm{Sym}_3 \times C_5$ and $D_8 \times C_3$).
   - **Note 4 (Conjecture 1)**: Proves Conjecture 1 unconditionally for $n = 1$ (via Kemperman–Wehn) and $n = 2$ in commutative groups, and refutes full Conjecture 1 under standard Lean axioms for **every** $n \ge 2$ in $D_\infty = \mathrm{DihedralGroup}\, 0$ (and its first paragraph alone sharply for $n \in \{2, 3\}$).
   - **Section 4 proof-step gap (`|F| \mid r(g)`, lines 436–442)**: Documents the failure of $|F| \mid r(g)$ under $A F = A$ in nonabelian groups (explicit $\mathrm{Sym}_4$ counterexample) and proves $|Q_1| \ge |A| + |F|$ unconditionally via right-translation invariance $r(g f) = r(g)$ (`Papers.arxiv_2404_06887.Set.inv_convolution_self_mul_of_mem_highRepSubgroup`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. 1 (lines 121–134) & Note 3 | `DihedralCounterexample.lean`, `CosetDecomposition.lean`, `QuotientSetStructure.lean` | `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_four`, `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_zero`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_and_structure`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup`, `Papers.arxiv_2404_06887.Set.exists_nonabelian_proper_subset_leftCoset_lt_five_thirds`, `Papers.arxiv_2404_06887.Set.exists_nonabelian_proper_subset_normalizer_two_leftCosets_lt_five_thirds`, `Papers.arxiv_2404_06887.Set.exists_nonabelian_proper_subset_selfInv_doubleCoset_lt_five_thirds` |
| Sec. 1, Threshold $\frac{5}{3}$ remark (lines 136–142) | `Sufficiency.lean` | `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_eq_five_thirds_of_three_cosets`, `Papers.arxiv_2404_06887.Set.exists_nonabelian_three_cosets_eq_five_thirds` |
| Sec. 1, Right-coset symmetry remark (lines 144–146) | `CosetDecomposition.lean`, `QuotientSetStructure.lean` | `Papers.arxiv_2404_06887.Subgroup.leftCoset_eq_rightCoset_conj`, `Papers.arxiv_2404_06887.Subgroup.rightCoset_eq_leftCoset_conj_inv`, `Papers.arxiv_2404_06887.Set.leftCoset_union_leftCoset_eq_rightCoset_union_rightCoset_of_mem_normalizer`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff_rightCoset`, `Papers.arxiv_2404_06887.Set.ncard_mul_inv_self_lt_five_thirds_iff` |
| Sec. 2, Double-coset lemma (lines 174–181) & $r(g)$ / stabilizer (lines 186–192) | `CosetPreliminaries.lean` | `Papers.arxiv_2404_06887.DoubleCoset.exists_iUnion_doubleCoset_iff_mul_eq`, `Papers.arxiv_2404_06887.DoubleCoset.exists_iUnion_doubleCoset_iff_exists_mul`, `Papers.arxiv_2404_06887.DoubleCoset.doubleCoset_eq_doubleCoset_iff`, `Papers.arxiv_2404_06887.DoubleCoset.inv_doubleCoset_self`, `Papers.arxiv_2404_06887.Set.inv_convolution_self_apply`, `Papers.arxiv_2404_06887.Set.inv_convolution_self_inv`, `Papers.arxiv_2404_06887.Set.inv_convolution_self_le_ncard`, `Papers.arxiv_2404_06887.Set.inv_convolution_self_eq_ncard_iff`, `Papers.arxiv_2404_06887.Set.exists_subgroup_coe_eq_setOf_op_smul_eq_self` |
| Sec. 2, Lem. 2 (lines 198–201) & Lem. 3 (lines 210–214) | `CosetPreliminaries.lean` | `Papers.arxiv_2404_06887.Subgroup.leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le`, `Papers.arxiv_2404_06887.Subgroup.leftCoset_eq_rightCoset_or_ncard_inter_le`, `Papers.arxiv_2404_06887.Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset`, `Papers.arxiv_2404_06887.Subgroup.leftCoset_eq_rightCoset_iff` |
| Sec. 2, Lem. 4 (lines 223–227) & Note 1 | `CosetPreliminaries.lean` | `Papers.arxiv_2404_06887.DihedralGroup.not_exists_subgroup_coe_eq_union_sr_one_coset`, `Papers.arxiv_2404_06887.Subgroup.unionLeftCosetSubgroup`, `Papers.arxiv_2404_06887.Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff`, `Papers.arxiv_2404_06887.Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff_of_mem_normalizer` |
| Sec. 2, Double-coset size lemma (lines 236–240) & Lem. 6 (lines 248–252) | `CosetPreliminaries.lean` | `Papers.arxiv_2404_06887.DoubleCoset.ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset`, `Papers.arxiv_2404_06887.DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset`, `Papers.arxiv_2404_06887.DoubleCoset.ncard_dvd_ncard_doubleCoset`, `Papers.arxiv_2404_06887.DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer`, `Papers.arxiv_2404_06887.Set.inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution`, `Papers.arxiv_2404_06887.Subgroup.inv_mul_eq_coe_of_ncard_lt_add` |
| Sec. 2, Thm. 2 Kemperman–Wehn (lines 272–275) | `PaperLib/Combinatorics/Additive/KempermanWehn.lean` | `Finset.card_add_card_le_card_mul_add_convolution`, `Finset.card_add_card_sub_convolution_le_card_mul`, `Set.ncard_add_ncard_le_ncard_mul_add_convolution`, `Finset.exists_nonabelian_kemperman_wehn_eq_perm_fin_three` |
| Sec. 3, Single-coset sufficiency (lines 287–292) & Prop. 1 (lines 295–301) | `Sufficiency.lean` | `Papers.arxiv_2404_06887.Set.inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_eq_three_mul_of_mem_normalizer`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset` |
| Sec. 3, Lem. 7 (lines 329–353) & Note 2 | `DihedralCounterexample.lean`, `Sufficiency.lean` | `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero`, `Papers.arxiv_2404_06887.DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four`, `Papers.arxiv_2404_06887.Set.subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul`, `Papers.arxiv_2404_06887.Set.subset_two_leftCosets_dichotomy_of_not_selfInv_doubleCoset` |
| Sec. 4, $r(g) \ge 2|A|-|Q|$, $Q^+$, $F = \langle Q^+ \rangle$, $(AF)^{-1}(AF)=Q$, $|Q| \le (\lceil \frac{5}{3} k \rceil - 1)|F|$, $|Q_1| \ge |A|+|F|$ (lines 363–480) | `StabilizerReduction.lean` | `Papers.arxiv_2404_06887.Set.highRepSet`, `Papers.arxiv_2404_06887.Set.highRepSubgroup`, `Papers.arxiv_2404_06887.Set.inv_mul_self_mul_highRepSubgroup`, `Papers.arxiv_2404_06887.Set.coe_highRepSubgroup_eq_highRepSet`, `Papers.arxiv_2404_06887.Set.convolution_bounds_of_lt_ncard`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_le_ceil_five_thirds_sub_one_mul`, `Papers.arxiv_2404_06887.Set.halfRepSet`, `Papers.arxiv_2404_06887.Set.inv_convolution_self_mul_of_mem_highRepSubgroup`, `Papers.arxiv_2404_06887.Set.ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet` |
| Sec. 4, Case 1 & Case 2 ($Q_1 \subseteq H$, $\frac{1}{3}|H| < |A_1| \le |A_2| < \frac{2}{3}|A|$, lines 494–548) & necessity | `CosetDecomposition.lean`, `QuotientSetStructure.lean` | `Papers.arxiv_2404_06887.Set.subset_and_inv_mul_self_eq_and_subset_of_subset_leftCoset`, `Papers.arxiv_2404_06887.Set.exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset`, `Papers.arxiv_2404_06887.Set.exists_subgroup_subset_of_subset_two_leftCosets_of_inv_eq_self`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_five_thirds_iff` |
| Sec. 5, Density remark (lines 566–569) & Prop. 2 (lines 577–584) | `ConjectureSharpness.lean` | `Papers.arxiv_2404_06887.Set.ncard_le_and_ncard_mul_lt_add_of_normalizer_coset_cover`, `Papers.arxiv_2404_06887.Set.inv_mul_self_eq_of_normalizer_coset_cover`, `Papers.arxiv_2404_06887.Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover`, `Papers.arxiv_2404_06887.Set.exists_nonabelian_normalizer_coset_cover_lt_two_sub_inv_succ` |
| Sec. 5, Conj. 1 (lines 554–564, 571–572) & Note 4 | `DihedralCounterexample.lean`, `ConjectureSharpness.lean`, `QuotientSetStructure.lean` | `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves`, `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_five_thirds`, `Papers.arxiv_2404_06887.Set.exists_normalizer_coset_cover_two_of_branches`, `Papers.arxiv_2404_06887.DihedralGroup.ncard_le_two_of_finite_subgroup_zero`, `Papers.arxiv_2404_06887.DihedralGroup.normalizer_eq_self_of_ncard_eq_two_zero`, `Papers.arxiv_2404_06887.DihedralGroup.not_exists_normalizer_coset_cover_selfInvQuotientSet_zero`, `Papers.arxiv_2404_06887.DihedralGroup.not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`, `Papers.arxiv_2404_06887.DihedralGroup.exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/Additive/KempermanWehn.lean` *(Layer 3)* | 671 |
| `Papers/arxiv-2404.06887/DihedralCounterexample.lean` | 500 |
| `Papers/arxiv-2404.06887/CosetPreliminaries.lean` | 921 |
| `Papers/arxiv-2404.06887/ConjectureSharpness.lean` | 942 |
| `Papers/arxiv-2404.06887/Sufficiency.lean` | 1,010 |
| `Papers/arxiv-2404.06887/StabilizerReduction.lean` | 900 |
| `Papers/arxiv-2404.06887/CosetDecomposition.lean` | 902 |
| `Papers/arxiv-2404.06887/QuotientSetStructure.lean` | 1,214 |
| `Papers/arxiv-2404.06887.lean` *(Layer 4 umbrella)* | 123 |
| **Total (`Papers` Layer 4 / `PaperLib` Layer 3 + `Papers` combined)** | **6,512 / 7,183** |
