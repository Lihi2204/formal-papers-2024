module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the maximum size
   of variable-length non-overlapping codes", arXiv:2402.18896 (v1),
   https://arxiv.org/abs/2402.18896v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18896.AverageLength

/-!
# Counterexamples for Source Discrepancies in Sections 3 and 4

This module constructs explicit variable-length non-overlapping codes witnessing the mathematical
discrepancies recorded in `README.md#formalization-notes` for Geyang Wang and Qi Wang, *On the
maximum size of
variable-length non-overlapping codes* (`arXiv:2402.18896v1`):

1. **`cexSuffixCode` (`counterexample_thm2_suffix_nonmono_and_eq4`)**:
   A variable-length $3$-ary non-overlapping code
   $S = \{[0, 1], [0, 0, 0, 2]\} \subseteq \bigcup_{i=2}^4 \mathbb{Z}_3^i$ ($n = 4 > 1$,
   $q = 3 > 1$, with $S_4 = \{[0, 0, 0, 2]\} \ne \emptyset$) showing that in the proof of
   Theorem 2 (`\label{thm:variableltfix}`, line 299 and Eq. (4) `\label{eqn-boundts}`, line 307),
   the suffix-count monotonicity $|\mathrm{Suf}(S, k)| \le |\mathrm{Suf}(S, k + 1)|$ and the
   intermediate inequality
   $|\tilde{S}| \ge |S_n| + \sum_{i=m}^{n-1} |\mathrm{Suf}(S, 1)|\, |S_i|$ fail on
   variable-length codes: $|\mathrm{Suf}(S, 1)| = 2 > 1 = |\mathrm{Suf}(S, 2)|$ and
   $|\tilde{S}| = 2 < 3 = |S_4| + \sum_{i=2}^3 |\mathrm{Suf}(S, 1)|\, |S_i|$.
2. **`cexCode1` (`counterexample_cor_L_low_strict_lt` and `counterexample_thm_L_strict_lt`)**:
   A variable-length $8$-ary non-overlapping code $S \subseteq \bigcup_{i=2}^3 \mathbb{Z}_8^i$
   ($n = 3 > 1$, $q = 8 > 1$) of cardinality $|S| = 71$, consisting of `[0, 5]` (length $2$) and
   the $70$ length-$3$ words `[a₁, a₂, b]` with $a_1, a_2 \in \{0, 1, 2, 3, 4\}$,
   $b \in \{5, 6, 7\}$, and $(a_2, b) \ne (0, 5)$. Since $C(2, 8) \le 8^2 = 64 < 71 \le C(3, 8)$,
   this cardinality lies strictly in the Theorem 4 range $(C(n - 1, q), C(n, q)]$, and
   $$
   \mathrm{minAvgCodeLength}(3, 8, 71) \le L(\mathrm{cexCode1}) = \frac{212}{71} < 3
     = \lceil \log_8 71 \rceil,
   $$
   showing that the un-ceiled left-hand side $L \ge \lceil \log_q \tilde{C} \rceil$ in Corollary 1
   and Eq. (5) of Theorem 4 can fail when $L$ is not rounded up to $\lceil L \rceil$.
3. **`cexCode2` (`counterexample_cor_L_low_eq_not_const`)**:
   A variable-length $8$-ary non-overlapping code $S \subseteq \bigcup_{i=2}^4 \mathbb{Z}_8^i$
   ($n = 4 > 1$, $q = 8 > 1$) of cardinality $|S| = 67$, consisting of `[0, 5]` (length $2$),
   `[0, 0, 0, 6]` (length $4$), and the $65$ length-$3$ words `[a₁, a₂, b]` with
   $a_1, a_2 \in \{0, 1, 2, 3, 4\}$, $b \in \{5, 6, 7\}$, and
   $(a_2, b) \notin \{(0, 5), (0, 6)\}$. Here
   $$
   L(\mathrm{cexCode2}) = \frac{201}{67} = 3 = \lceil \log_8 67 \rceil,
   $$
   even though `cexCode2` contains codewords of length $2 \ne 3$ and length $4 \ne 3$.

## Main declarations

- `Papers.arxiv_2402_18896.cexSuffixCode`,
  `Papers.arxiv_2402_18896.isVarLenNonOverlapping_cexSuffixCode`,
  `Papers.arxiv_2402_18896.counterexample_thm2_suffix_nonmono_and_eq4`: counterexample to the
  suffix-count monotonicity and intermediate Eq. (4) inequality in the proof of Theorem 2.
- `Papers.arxiv_2402_18896.cexCode1`, `Papers.arxiv_2402_18896.cexCode2`: concrete
  variable-length $8$-ary non-overlapping codes over $\mathbb{Z}_8 = \mathrm{Fin}\ 8$.
- `Papers.arxiv_2402_18896.isVarLenNonOverlapping_cexCode1`,
  `Papers.arxiv_2402_18896.isVarLenNonOverlapping_cexCode2`: proofs that `cexCode1` and
  `cexCode2` satisfy Definition 1 (`IsVarLenNonOverlapping`).
- `Papers.arxiv_2402_18896.counterexample_cor_L_low_strict_lt`,
  `Papers.arxiv_2402_18896.counterexample_thm_L_strict_lt`,
  `Papers.arxiv_2402_18896.counterexample_cor_L_low_eq_not_const`: compiled counterexample
  theorems for Corollary 1 and Eq. (5) of Theorem 4.

## Source correspondence

Corresponds to `maxsize_arxiv.tex` (`\label{sec-bound}`,
`\label{thm:variableltfix}` line 299 and `\label{eqn-boundts}` line 307; `\label{sec-avg}`,
`\label{cor:L_low}` lines 346–356 and `\label{thm:L}` Eq. (5) line 361) and
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_18896

open InformationTheory List

section CounterexamplesToCorollaryOne

/-- Prefix symbol set $A = \{0, 1, 2, 3, 4\} \subseteq \mathbb{Z}_8$ of cardinality $5$. -/
def cexPrefSyms : Finset (Fin 8) := {0, 1, 2, 3, 4}

/-- Suffix symbol set $B = \{5, 6, 7\} \subseteq \mathbb{Z}_8$ of cardinality $3$. -/
def cexSufSyms : Finset (Fin 8) := {5, 6, 7}

/-- The $14$ pairs $(a_2, b) \in A \times B \setminus \{(0, 5)\}$ used as length-$2$ suffixes of
length-$3$ codewords in `cexCode1`. -/
def cexSufPairs1 : Finset (Fin 8 × Fin 8) :=
  (cexPrefSyms ×ˢ cexSufSyms).erase (0, 5)

/-- The $13$ pairs $(a_2, b) \in A \times B \setminus \{(0, 5), (0, 6)\}$ used as length-$2$
suffixes of length-$3$ codewords in `cexCode2`. -/
def cexSufPairs2 : Finset (Fin 8 × Fin 8) :=
  cexSufPairs1.erase (0, 6)

/-- Embeds a triple `(a₁, (a₂, b))` as the length-$3$ word `[a₁, a₂, b]`. -/
def mkCexLen3 (p : Fin 8 × (Fin 8 × Fin 8)) : List (Fin 8) :=
  [p.1, p.2.1, p.2.2]

lemma mkCexLen3_injective : Function.Injective mkCexLen3 := by
  rintro ⟨a₁, a₂, b⟩ ⟨a₁', a₂', b'⟩ h
  simp only [mkCexLen3, cons.injEq, and_true] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

@[simp, grind =]
lemma length_mkCexLen3 (p : Fin 8 × (Fin 8 × Fin 8)) : (mkCexLen3 p).length = 3 := rfl

/-- The $70$ length-$3$ codewords of `cexCode1`. -/
def cexLen3Words1 : Finset (List (Fin 8)) :=
  (cexPrefSyms ×ˢ cexSufPairs1).image mkCexLen3

/-- The $65$ length-$3$ codewords of `cexCode2`. -/
def cexLen3Words2 : Finset (List (Fin 8)) :=
  (cexPrefSyms ×ˢ cexSufPairs2).image mkCexLen3

/-- Counterexample code 1 for Corollary 1: a variable-length $8$-ary
non-overlapping code $S \subseteq \bigcup_{i=2}^3 \mathbb{Z}_8^i$ of size $|S| = 71$ ($1$ codeword
`[0, 5]` of length $2$ and $70$ codewords `[a₁, a₂, b]` of length $3$). -/
def cexCode1 : Finset (List (Fin 8)) :=
  insert ([0, 5] : List (Fin 8)) cexLen3Words1

/-- Counterexample code 2 for Corollary 1: a variable-length $8$-ary
non-overlapping code $S \subseteq \bigcup_{i=2}^4 \mathbb{Z}_8^i$ of size $|S| = 67$ ($1$ codeword
`[0, 5]` of length $2$, $1$ codeword `[0, 0, 0, 6]` of length $4$, and $65$ codewords
`[a₁, a₂, b]` of length $3$). -/
def cexCode2 : Finset (List (Fin 8)) :=
  insert ([0, 5] : List (Fin 8)) (insert ([0, 0, 0, 6] : List (Fin 8)) cexLen3Words2)

private lemma mem_cexPrefSyms_lt {a : Fin 8} (ha : a ∈ cexPrefSyms) : a.1 < 5 := by
  revert a; decide

private lemma mem_cexSufSyms_ge {b : Fin 8} (hb : b ∈ cexSufSyms) : 5 ≤ b.1 := by
  revert b; decide

private lemma mem_cexSufPairs1_props {q : Fin 8 × Fin 8} (hq : q ∈ cexSufPairs1) :
    q.1.1 < 5 ∧ 5 ≤ q.2.1 ∧ q ≠ (0, 5) := by
  rw [cexSufPairs1, Finset.mem_erase, Finset.mem_product] at hq
  exact ⟨mem_cexPrefSyms_lt hq.2.1, mem_cexSufSyms_ge hq.2.2, hq.1⟩

private lemma mem_cexSufPairs2_props {q : Fin 8 × Fin 8} (hq : q ∈ cexSufPairs2) :
    q.1.1 < 5 ∧ 5 ≤ q.2.1 ∧ q ≠ (0, 5) ∧ q ≠ (0, 6) := by
  rw [cexSufPairs2, Finset.mem_erase] at hq
  obtain ⟨h1, h2, h3⟩ := mem_cexSufPairs1_props hq.2
  exact ⟨h1, h2, h3, hq.1⟩

private lemma length_of_mem_cexLen3Words1 {w : List (Fin 8)} (hw : w ∈ cexLen3Words1) :
    w.length = 3 := by
  rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
  rfl

private lemma length_of_mem_cexLen3Words2 {w : List (Fin 8)} (hw : w ∈ cexLen3Words2) :
    w.length = 3 := by
  rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
  rfl

/-- `cexLen3Words1` has cardinality $5 \times 14 = 70$. -/
theorem card_cexLen3Words1 : cexLen3Words1.card = 70 := by
  rw [cexLen3Words1, Finset.card_image_of_injective _ mkCexLen3_injective, Finset.card_product]
  have h1 : cexPrefSyms.card = 5 := by decide
  have h2 : cexSufPairs1.card = 14 := by decide
  rw [h1, h2]

/-- `cexLen3Words2` has cardinality $5 \times 13 = 65$. -/
theorem card_cexLen3Words2 : cexLen3Words2.card = 65 := by
  rw [cexLen3Words2, Finset.card_image_of_injective _ mkCexLen3_injective, Finset.card_product]
  have h1 : cexPrefSyms.card = 5 := by decide
  have h2 : cexSufPairs2.card = 13 := by decide
  rw [h1, h2]

/-- `cexCode1` has cardinality $1 + 70 = 71$. -/
theorem card_cexCode1 : cexCode1.card = 71 := by
  have hnot : ([0, 5] : List (Fin 8)) ∉ cexLen3Words1 := fun h ↦ by
    have hlen := length_of_mem_cexLen3Words1 h
    norm_num at hlen
  rw [cexCode1, Finset.card_insert_of_notMem hnot, card_cexLen3Words1]

/-- The total codeword length of `cexCode1` is $2 + 3 \cdot 70 = 212$. -/
theorem sum_length_cexCode1 : ∑ s ∈ cexCode1, s.length = 212 := by
  have hnot : ([0, 5] : List (Fin 8)) ∉ cexLen3Words1 := fun h ↦ by
    have hlen := length_of_mem_cexLen3Words1 h
    norm_num at hlen
  rw [cexCode1, Finset.sum_insert hnot]
  have hsum3 : ∑ s ∈ cexLen3Words1, s.length = 210 := by
    rw [Finset.sum_congr rfl fun s hs ↦ length_of_mem_cexLen3Words1 hs,
      Finset.sum_const, card_cexLen3Words1]
    rfl
  rw [hsum3]
  rfl

/-- `cexCode2` has cardinality $1 + 1 + 65 = 67$. -/
theorem card_cexCode2 : cexCode2.card = 67 := by
  have hnot4 : ([0, 0, 0, 6] : List (Fin 8)) ∉ cexLen3Words2 := fun h ↦ by
    have hlen := length_of_mem_cexLen3Words2 h
    norm_num at hlen
  have hnot2 : ([0, 5] : List (Fin 8)) ∉ insert ([0, 0, 0, 6] : List (Fin 8)) cexLen3Words2 := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · nomatch h
    · have hlen := length_of_mem_cexLen3Words2 h
      norm_num at hlen
  rw [cexCode2, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot4,
    card_cexLen3Words2]

/-- The total codeword length of `cexCode2` is $2 + 4 + 3 \cdot 65 = 201$. -/
theorem sum_length_cexCode2 : ∑ s ∈ cexCode2, s.length = 201 := by
  have hnot4 : ([0, 0, 0, 6] : List (Fin 8)) ∉ cexLen3Words2 := fun h ↦ by
    have hlen := length_of_mem_cexLen3Words2 h
    norm_num at hlen
  have hnot2 : ([0, 5] : List (Fin 8)) ∉ insert ([0, 0, 0, 6] : List (Fin 8)) cexLen3Words2 := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · nomatch h
    · have hlen := length_of_mem_cexLen3Words2 h
      norm_num at hlen
  rw [cexCode2, Finset.sum_insert hnot2, Finset.sum_insert hnot4]
  have hsum3 : ∑ s ∈ cexLen3Words2, s.length = 195 := by
    rw [Finset.sum_congr rfl fun s hs ↦ length_of_mem_cexLen3Words2 hs,
      Finset.sum_const, card_cexLen3Words2]
    rfl
  rw [hsum3]
  rfl

/-- Structural invariant shared by all codewords of `cexCode1` and `cexCode2`. -/
private def IsCexWord (w : List (Fin 8)) : Prop :=
  w = [0, 5] ∨ w = [0, 0, 0, 6] ∨
    ∃ a₁ a₂ b : Fin 8,
      w = [a₁, a₂, b] ∧ a₁.1 < 5 ∧ a₂.1 < 5 ∧ 5 ≤ b.1 ∧ (a₂, b) ≠ (0, 5)

private lemma isCexWord_of_mem_cexLen3Words1 {w : List (Fin 8)} (hw : w ∈ cexLen3Words1) :
    ∃ a₁ a₂ b : Fin 8,
      w = [a₁, a₂, b] ∧ a₁.1 < 5 ∧ a₂.1 < 5 ∧ 5 ≤ b.1 ∧ (a₂, b) ≠ (0, 5) := by
  rcases Finset.mem_image.mp hw with ⟨⟨a₁, a₂, b⟩, hp, rfl⟩
  rw [Finset.mem_product] at hp
  obtain ⟨ha₂, hb, hne⟩ := mem_cexSufPairs1_props hp.2
  exact ⟨a₁, a₂, b, rfl, mem_cexPrefSyms_lt hp.1, ha₂, hb, hne⟩

private lemma isCexWord_of_mem_cexLen3Words2 {w : List (Fin 8)} (hw : w ∈ cexLen3Words2) :
    ∃ a₁ a₂ b : Fin 8,
      w = [a₁, a₂, b] ∧ a₁.1 < 5 ∧ a₂.1 < 5 ∧ 5 ≤ b.1 ∧
        (a₂, b) ≠ (0, 5) ∧ (a₂, b) ≠ (0, 6) := by
  rcases Finset.mem_image.mp hw with ⟨⟨a₁, a₂, b⟩, hp, rfl⟩
  rw [Finset.mem_product] at hp
  obtain ⟨ha₂, hb, hne5, hne6⟩ := mem_cexSufPairs2_props hp.2
  exact ⟨a₁, a₂, b, rfl, mem_cexPrefSyms_lt hp.1, ha₂, hb, hne5, hne6⟩

private lemma isCexWord_of_mem_cexCode1 {w : List (Fin 8)} (hw : w ∈ cexCode1) :
    IsCexWord w := by
  rw [cexCode1, Finset.mem_insert] at hw
  rcases hw with rfl | hw3
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (isCexWord_of_mem_cexLen3Words1 hw3))

private lemma isCexWord_of_mem_cexCode2 {w : List (Fin 8)} (hw : w ∈ cexCode2) :
    IsCexWord w := by
  rw [cexCode2, Finset.mem_insert, Finset.mem_insert] at hw
  rcases hw with rfl | rfl | hw3
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases isCexWord_of_mem_cexLen3Words2 hw3 with ⟨a₁, a₂, b, rfl, h1, h2, h3, h4, _⟩
    exact Or.inr (Or.inr ⟨a₁, a₂, b, rfl, h1, h2, h3, h4⟩)

private lemma getLast_lt_five_of_mem_properPrefixes_isCexWord {u p : List (Fin 8)}
    (hu : IsCexWord u) (hp : p ∈ properPrefixes u) :
    ∃ a : Fin 8, p.getLast? = some a ∧ a.1 < 5 := by
  rw [mem_properPrefixes_iff] at hp
  rcases hp with ⟨hp1, hp2, hpeq⟩
  rcases hu with rfl | rfl | ⟨a₁, a₂, b, rfl, ha₁, ha₂, _, _⟩
  · have hplen : p.length = 1 := by simp only [length_cons, length_nil] at hp2; omega
    rw [hplen] at hpeq; subst hpeq; exact ⟨0, rfl, by decide⟩
  · have hplen : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by
      simp only [length_cons, length_nil] at hp2; omega
    rcases hplen with h1 | h2 | h3
    · rw [h1] at hpeq; subst hpeq; exact ⟨0, rfl, by decide⟩
    · rw [h2] at hpeq; subst hpeq; exact ⟨0, rfl, by decide⟩
    · rw [h3] at hpeq; subst hpeq; exact ⟨0, rfl, by decide⟩
  · have hplen : p.length = 1 ∨ p.length = 2 := by
      simp only [length_cons, length_nil] at hp2; omega
    rcases hplen with h1 | h2
    · rw [h1] at hpeq; subst hpeq; exact ⟨a₁, rfl, ha₁⟩
    · rw [h2] at hpeq; subst hpeq; exact ⟨a₂, rfl, ha₂⟩

private lemma getLast_ge_five_of_mem_properSuffixes_isCexWord {v p : List (Fin 8)}
    (hv : IsCexWord v) (hp : p ∈ properSuffixes v) :
    ∃ b : Fin 8, p.getLast? = some b ∧ 5 ≤ b.1 := by
  rw [mem_properSuffixes_iff] at hp
  rcases hp with ⟨hp1, hp2, hpeq⟩
  rcases hv with rfl | rfl | ⟨a₁, a₂, b, rfl, _, _, hb, _⟩
  · have hplen : p.length = 1 := by simp only [length_cons, length_nil] at hp2; omega
    rw [hplen] at hpeq; subst hpeq; exact ⟨5, rfl, by decide⟩
  · have hplen : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by
      simp only [length_cons, length_nil] at hp2; omega
    rcases hplen with h1 | h2 | h3
    · rw [h1] at hpeq; subst hpeq; exact ⟨6, rfl, by decide⟩
    · rw [h2] at hpeq; subst hpeq; exact ⟨6, rfl, by decide⟩
    · rw [h3] at hpeq; subst hpeq; exact ⟨6, rfl, by decide⟩
  · have hplen : p.length = 1 ∨ p.length = 2 := by
      simp only [length_cons, length_nil] at hp2; omega
    rcases hplen with h1 | h2
    · rw [h1] at hpeq; subst hpeq; exact ⟨b, rfl, hb⟩
    · rw [h2] at hpeq; subst hpeq; exact ⟨b, rfl, hb⟩

private lemma disjoint_properPrefixes_properSuffixes_of_isCexWord {u v : List (Fin 8)}
    (hu : IsCexWord u) (hv : IsCexWord v) :
    Disjoint (properPrefixes u) (properSuffixes v) := by
  rw [Finset.disjoint_left]
  intro p hpu hpv
  obtain ⟨a, ha, ha5⟩ := getLast_lt_five_of_mem_properPrefixes_isCexWord hu hpu
  obtain ⟨b, hb, hb5⟩ := getLast_ge_five_of_mem_properSuffixes_isCexWord hv hpv
  rw [ha, Option.some.injEq] at hb
  subst hb
  omega

private lemma eq_of_isInfix_of_length_eq {α : Type*} {u v : List α} (hinf : u <:+: v)
    (hlen : u.length = v.length) : u = v := by
  rcases hinf with ⟨l, r, rfl⟩
  simp only [length_append] at hlen
  have hl : l = [] := eq_nil_of_length_eq_zero (by omega)
  have hr : r = [] := eq_nil_of_length_eq_zero (by omega)
  subst hl; subst hr
  simp

private lemma not_isInfix_05_of_len3 {a₁ a₂ b : Fin 8} (ha₂ : a₂.1 < 5)
    (hne05 : (a₂, b) ≠ (0, 5)) : ¬ (([0, 5] : List (Fin 8)) <:+: [a₁, a₂, b]) := by
  rw [isInfix_iff_exists_slice]
  rintro ⟨_, j, hj, hslice⟩
  simp only [length_cons, length_nil] at hj hslice
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · simp only [drop_zero, take_succ_cons, take_zero, cons.injEq, and_true] at hslice
    rw [← hslice.2] at ha₂
    exact absurd ha₂ (by decide)
  · simp only [drop_succ_cons, drop_zero, take_succ_cons, take_zero, cons.injEq,
      and_true] at hslice
    exact hne05 (Prod.ext hslice.1.symm hslice.2.symm)

private lemma not_isInfix_len3_0006 {a₁ a₂ b : Fin 8} (hb : 5 ≤ b.1)
    (hne06 : (a₂, b) ≠ (0, 6)) : ¬ ([a₁, a₂, b] <:+: ([0, 0, 0, 6] : List (Fin 8))) := by
  rw [isInfix_iff_exists_slice]
  rintro ⟨_, j, hj, hslice⟩
  simp only [length_cons, length_nil] at hj hslice
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · simp only [drop_zero, take_succ_cons, take_zero, cons.injEq, and_true] at hslice
    rw [hslice.2.2] at hb
    exact absurd hb (by decide)
  · simp only [drop_succ_cons, drop_zero, take_succ_cons, take_zero, cons.injEq,
      and_true] at hslice
    exact hne06 (Prod.ext hslice.2.1 hslice.2.2)

/-- `cexCode1` is a variable-length $8$-ary non-overlapping code with codeword lengths in
$[2, 3]$. -/
theorem isVarLenNonOverlapping_cexCode1 : IsVarLenNonOverlapping 3 cexCode1 := by
  refine ⟨fun s hs ↦ ?_, isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix.mpr
    ⟨fun u hu v hv ↦
      disjoint_properPrefixes_properSuffixes_of_isCexWord
        (isCexWord_of_mem_cexCode1 hu) (isCexWord_of_mem_cexCode1 hv), ?_⟩⟩
  · rw [cexCode1, Finset.mem_insert] at hs
    rcases hs with rfl | hs3
    · decide
    · rw [length_of_mem_cexLen3Words1 hs3]; decide
  · intro u hu v hv hne hlen hinf
    rw [cexCode1, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu3
    · rcases hv with rfl | hv3
      · exact hne rfl
      · rcases isCexWord_of_mem_cexLen3Words1 hv3 with ⟨a₁, a₂, b, rfl, _, ha₂, _, hne05⟩
        exact not_isInfix_05_of_len3 ha₂ hne05 hinf
    · rcases hv with rfl | hv3
      · rw [length_of_mem_cexLen3Words1 hu3] at hlen
        norm_num at hlen
      · exact hne (eq_of_isInfix_of_length_eq hinf
          ((length_of_mem_cexLen3Words1 hu3).trans (length_of_mem_cexLen3Words1 hv3).symm))

/-- `cexCode2` is a variable-length $8$-ary non-overlapping code with codeword lengths in
$[2, 4]$. -/
theorem isVarLenNonOverlapping_cexCode2 : IsVarLenNonOverlapping 4 cexCode2 := by
  refine ⟨fun s hs ↦ ?_, isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix.mpr
    ⟨fun u hu v hv ↦
      disjoint_properPrefixes_properSuffixes_of_isCexWord
        (isCexWord_of_mem_cexCode2 hu) (isCexWord_of_mem_cexCode2 hv), ?_⟩⟩
  · rw [cexCode2, Finset.mem_insert, Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs3
    · decide
    · decide
    · rw [length_of_mem_cexLen3Words2 hs3]; decide
  · intro u hu v hv hne hlen hinf
    rw [cexCode2, Finset.mem_insert, Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | hu3
    · rcases hv with rfl | rfl | hv3
      · exact hne rfl
      · revert hinf; decide
      · rcases isCexWord_of_mem_cexLen3Words2 hv3 with ⟨a₁, a₂, b, rfl, _, ha₂, _, hne05, _⟩
        exact not_isInfix_05_of_len3 ha₂ hne05 hinf
    · rcases hv with rfl | rfl | hv3
      · norm_num at hlen
      · exact hne rfl
      · rw [length_of_mem_cexLen3Words2 hv3] at hlen
        norm_num at hlen
    · rcases hv with rfl | rfl | hv3
      · rw [length_of_mem_cexLen3Words2 hu3] at hlen
        norm_num at hlen
      · rcases isCexWord_of_mem_cexLen3Words2 hu3 with ⟨a₁, a₂, b, rfl, _, _, hb, _, hne06⟩
        exact not_isInfix_len3_0006 hb hne06 hinf
      · exact hne (eq_of_isInfix_of_length_eq hinf
          ((length_of_mem_cexLen3Words2 hu3).trans (length_of_mem_cexLen3Words2 hv3).symm))

private lemma ceil_logb_eight_71 : ⌈Real.logb 8 (71 : ℝ)⌉₊ = 3 := by
  have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hgt : (2 : ℝ) < Real.logb 8 (71 : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog8_pos]
    have h64 : (2 : ℝ) * Real.log 8 = Real.log ((8 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [h64]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hle : Real.logb 8 (71 : ℝ) ≤ (3 : ℕ) := by
    rw [Real.logb, div_le_iff₀ hlog8_pos]
    have h512 : ((3 : ℕ) : ℝ) * Real.log 8 = Real.log ((8 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]
    rw [h512]
    exact Real.log_le_log (by norm_num) (by norm_num)
  exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hgt)

private lemma ceil_logb_eight_67 : ⌈Real.logb 8 (67 : ℝ)⌉₊ = 3 := by
  have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hgt : (2 : ℝ) < Real.logb 8 (67 : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog8_pos]
    have h64 : (2 : ℝ) * Real.log 8 = Real.log ((8 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [h64]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hle : Real.logb 8 (67 : ℝ) ≤ (3 : ℕ) := by
    rw [Real.logb, div_le_iff₀ hlog8_pos]
    have h512 : ((3 : ℕ) : ℝ) * Real.log 8 = Real.log ((8 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]
    rw [h512]
    exact Real.log_le_log (by norm_num) (by norm_num)
  exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hgt)

/-- **Counterexample 1 to the un-ceiled inequality of Corollary 1**:
There exists a variable-length $8$-ary non-overlapping code
$S \subseteq \bigcup_{i=2}^3 \mathbb{Z}_8^i$ (`cexCode1`, with $n = 3 > 1$, $q = 8 > 1$, and
$|S| = 71$) whose average codeword length satisfies
$L(S) = 212 / 71 < 3 = \lceil \log_8 |S| \rceil$. -/
theorem counterexample_cor_L_low_strict_lt :
    IsVarLenNonOverlapping 3 cexCode1 ∧
      cexCode1.card = 71 ∧
      avgCodeLength cexCode1 = 212 / 71 ∧
      ⌈Real.logb 8 (cexCode1.card : ℝ)⌉₊ = 3 ∧
      avgCodeLength cexCode1 < (⌈Real.logb 8 (cexCode1.card : ℝ)⌉₊ : ℝ) := by
  have hsum : (∑ s ∈ cexCode1, (s.length : ℝ)) = 212 := by
    exact_mod_cast sum_length_cexCode1
  have havg : avgCodeLength cexCode1 = 212 / 71 := by
    rw [avgCodeLength_def, hsum, card_cexCode1]
    norm_num
  have hceil : ⌈Real.logb 8 (cexCode1.card : ℝ)⌉₊ = 3 := by
    rw [card_cexCode1]
    exact ceil_logb_eight_71
  refine ⟨isVarLenNonOverlapping_cexCode1, card_cexCode1, havg, hceil, ?_⟩
  rw [havg, hceil]
  norm_num

/-- **Counterexample to the un-ceiled inequality $\lceil \log_q \tilde{C} \rceil \le L$ in Eq. (5)
of Theorem 4**:
For $n = 3 > 1$, $q = 8 > 1$, and $\tilde{C} = 71$, one has
$C(n - 1, q) \le 64 < 71 \le C(n, q)$ and
$\mathrm{minAvgCodeLength}(3, 8, 71) \le 212 / 71 < 3 = \lceil \log_8 71 \rceil$. -/
theorem counterexample_thm_L_strict_lt :
    maxFixedCodeSize (3 - 1) 8 < 71 ∧
      71 ≤ maxFixedCodeSize 3 8 ∧
      minAvgCodeLength 3 8 71 ≤ 212 / 71 ∧
      minAvgCodeLength 3 8 71 < (⌈Real.logb 8 (71 : ℝ)⌉₊ : ℝ) := by
  have hlo : maxFixedCodeSize (3 - 1) 8 < 71 :=
    (maxFixedCodeSize_le_pow 2 8).trans_lt (by norm_num)
  have hhi : 71 ≤ maxFixedCodeSize 3 8 := by
    rw [← card_cexCode1]
    exact card_le_maxFixedCodeSize isVarLenNonOverlapping_cexCode1
  obtain ⟨hS, hcard, havg, _, _⟩ := counterexample_cor_L_low_strict_lt
  have hmin_le : minAvgCodeLength 3 8 71 ≤ 212 / 71 :=
    (minAvgCodeLength_le_avgCodeLength hS hcard).trans_eq havg
  refine ⟨hlo, hhi, hmin_le, ?_⟩
  rw [ceil_logb_eight_71]
  exact hmin_le.trans_lt (by norm_num)

/-- **Counterexample 2 to the "only if" equality direction of Corollary 1**:
There exists a variable-length $8$-ary non-overlapping code
$S \subseteq \bigcup_{i=2}^4 \mathbb{Z}_8^i$ (`cexCode2`, with $n = 4 > 1$, $q = 8 > 1$, and
$|S| = 67$) whose average codeword length satisfies
$L(S) = 3 = \lceil \log_8 |S| \rceil$, even though $S$ contains codewords of length $2 \ne 3$ and
$4 \ne 3$. -/
theorem counterexample_cor_L_low_eq_not_const :
    IsVarLenNonOverlapping 4 cexCode2 ∧
      cexCode2.card = 67 ∧
      avgCodeLength cexCode2 = (⌈Real.logb 8 (cexCode2.card : ℝ)⌉₊ : ℝ) ∧
      ∃ s ∈ cexCode2, s.length ≠ ⌈Real.logb 8 (cexCode2.card : ℝ)⌉₊ := by
  have hsum : (∑ s ∈ cexCode2, (s.length : ℝ)) = 201 := by
    exact_mod_cast sum_length_cexCode2
  have hceil : ⌈Real.logb 8 (cexCode2.card : ℝ)⌉₊ = 3 := by
    rw [card_cexCode2]
    exact ceil_logb_eight_67
  have havg : avgCodeLength cexCode2 = (⌈Real.logb 8 (cexCode2.card : ℝ)⌉₊ : ℝ) := by
    rw [hceil, avgCodeLength_def, hsum, card_cexCode2]
    norm_num
  refine ⟨isVarLenNonOverlapping_cexCode2, card_cexCode2, havg,
    ([0, 5] : List (Fin 8)), ?_, ?_⟩
  · simp [cexCode2]
  · rw [hceil]
    decide

end CounterexamplesToCorollaryOne

section CounterexampleToTheoremTwoProof

/-- Counterexample code for the proof of Theorem 2 (`\label{thm:variableltfix}`, line 299 and
Eq. (4) `\label{eqn-boundts}`, line 307): a strictly variable-length $3$-ary non-overlapping code
$S = \{[0, 1], [0, 0, 0, 2]\} \subseteq \bigcup_{i=2}^4 \mathbb{Z}_3^i$ attaining maximum length
$n = 4$. -/
def cexSuffixCode : Finset (List (Fin 3)) :=
  {[0, 1], [0, 0, 0, 2]}

/-- `cexSuffixCode` is a variable-length $3$-ary non-overlapping code with codeword lengths in
$[2, 4]$. -/
theorem isVarLenNonOverlapping_cexSuffixCode :
    IsVarLenNonOverlapping 4 cexSuffixCode := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [cexSuffixCode, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  · decide

/-- **Counterexample to suffix-count monotonicity and the intermediate Eq. (4) inequality in the
proof of Theorem 2 (`\label{thm:variableltfix}`, lines 299 & 307)**:
For $n = 4 > 1$, $q = 3 > 1$, and `cexSuffixCode = {[0, 1], [0, 0, 0, 2]}`, `cexSuffixCode` is a
strictly variable-length non-overlapping code with nonempty top level $S_4 = \{[0, 0, 0, 2]\}$,
yet:
1) $|\mathrm{Suf}(S, 2)| = 1 < 2 = |\mathrm{Suf}(S, 1)|$, refuting
   $|\mathrm{Suf}(S, k)| \le |\mathrm{Suf}(S, k + 1)|$ for $1 \le k \le n - 1$;
2) $|\tilde{S}| = 2 < 3 = |S_4| + \sum_{i=2}^{3} |\mathrm{Suf}(S, 1)|\, |S_i|$, refuting the
   intermediate inequality of Eq. (4). -/
theorem counterexample_thm2_suffix_nonmono_and_eq4 :
    IsVarLenNonOverlapping 4 cexSuffixCode ∧
      (codeLevel cexSuffixCode 4).Nonempty ∧
      (∃ u ∈ cexSuffixCode, ∃ v ∈ cexSuffixCode, u.length ≠ v.length) ∧
      (codeSuffixes cexSuffixCode 1).card = 2 ∧
      (codeSuffixes cexSuffixCode 2).card = 1 ∧
      (codeSuffixes cexSuffixCode 2).card < (codeSuffixes cexSuffixCode 1).card ∧
      (tildeCode 4 cexSuffixCode).card = 2 ∧
      (codeLevel cexSuffixCode 4).card +
          ∑ i ∈ Finset.Ico 2 4,
            (codeSuffixes cexSuffixCode 1).card * (codeLevel cexSuffixCode i).card = 3 ∧
      (tildeCode 4 cexSuffixCode).card <
        (codeLevel cexSuffixCode 4).card +
          ∑ i ∈ Finset.Ico 2 4,
            (codeSuffixes cexSuffixCode 1).card * (codeLevel cexSuffixCode i).card := by
  refine ⟨isVarLenNonOverlapping_cexSuffixCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨[0, 0, 0, 2], by decide⟩
  · exact ⟨[0, 1], by decide, [0, 0, 0, 2], by decide, by decide⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end CounterexampleToTheoremTwoProof

end Papers.arxiv_2402_18896

end
