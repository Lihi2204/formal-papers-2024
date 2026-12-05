module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00562.WordOperations

/-!
# The Precursor Colouring Function $\phi$

Formalization of the recursive colouring function $\phi : \{0, 1\}^* \to \{-1, 0, 1\}$ on binary
strings, its complement and reversal symmetries, vanishing criteria, closed-form evaluations on
two-block constant words $\mathbf{0}^i \mathbf{1}^j$, $\mathbf{1}^j \mathbf{0}^i$ and alternating
words $T^k, CT^k$, odd-length non-vanishing, and the middle-infix classification via almost-constant
strings $\Lambda^{\ge 2}$, corresponding to Section 2 of Jonathan Garbe, *An alternating colouring
function on strings* (`arXiv:2411.00562v1`).

## Main declarations

* `phi`: the recursive function $\phi : \mathrm{List}\;\mathrm{Bool} \to \mathbb{Z}$, together with
  `phi_def`, `phi_nil`, `phi_singleton_false`, `phi_singleton_true`, `phi_allZero_of_odd`,
  `phi_allOne_of_odd`, `phi_eq_sign_of_not_isOddConstWord`, `phi_mem_three_values`,
  `abs_phi_le_one`, and `table_phi`.
* `phi_comp_wordComp`, `phi_wordComp`, `phi_wordRev`: complement and reversal transformation laws
  for `phi`.
* `phi_eq_zero_of_even_of_palindrome`, `phi_allZero_of_even`, `phi_allOne_of_even`: vanishing of
  `phi` on even-length palindromes and even-length constant strings.
* `phi_eq_zero_iff`, `phi_eq_zero_iff_eq`: recursive characterizations of `phi w = 0` on nonempty
  binary strings.
* `phi_eq_phi_rightSuffix`, `phi_ne_phi_leftPrefix`, `phi_eq_neg_phi_leftPrefix`: sign propagation
  along `rightSuffix` and `leftPrefix` when `phi w ≠ 0`.
* `phi_allZero_append_allOne`, `phi_allOne_append_allZero`, `phi_altZero`, `phi_altOne`: closed
  formulas on $\mathbf{0}^i \mathbf{1}^j$, $\mathbf{1}^j \mathbf{0}^i$, $T^k$, and $CT^k$, plus
  one-symbol endpoint extensions.
* `isOddConstWord_of_phi_leftPrefix_rightSuffix_eq_zero`, `phi_middleInfix_eq_zero`,
  `phi_ne_zero_of_odd`, `phi_middleInfix_ne_zero`: three-value inequality consequences and
  non-vanishing of `phi` on all odd-length binary strings.
* `IsAlmostConstWord`, `almostConstWords`, `phi_ne_zero_iff_mem_almostConstWords`: the family
  $\Lambda^{\ge 2} = \bigcup_{n \ge 1} \{\mathbf{0}^n \mathbf{1}, \mathbf{0} \mathbf{1}^n,
  \mathbf{1} \mathbf{0}^n, \mathbf{1}^n \mathbf{0}\}$ and the characterization of non-zero `phi w`
  when `phi (middleInfix w) = 0`.

## Source correspondence

Corresponds to `chapters/content.tex`, Section 2 (*The function
$\phi$*, lines 780–1181):
* Definition of $\phi$ (lines 787–803): `phi`, `phi_def`, `phi_nil`, `phi_singleton_false`,
  `phi_singleton_true`, `phi_allZero_of_odd`, `phi_allOne_of_odd`,
  `phi_eq_sign_of_not_isOddConstWord`, `phi_mem_three_values`, `abs_phi_le_one`.
* Table 1 (`\label{tab:phi}`, lines 809–831): `phi_pair_false_false` through
  `phi_triple_true_true_true` and `table_phi`.
* Lemma 2.0 (`\label{eq:phiCphiR}`, lines 833–891): `phi_comp_wordComp`, `phi_wordComp`,
  `phi_wordRev`.
* Corollary 2.1 (`\label{corll:phipalindrome}`, lines 893–906):
  `phi_eq_zero_of_even_of_palindrome`.
* Corollary 2.2 (`\label{corll:phi01even}`, lines 908–919):
  `phi_allZero_of_even`, `phi_allOne_of_even`.
* Observation 2.3 (`\label{observ:phi0}`, lines 921–929): `phi_eq_zero_iff`.
* Corollary 2.4 (`\label{eq:phi0*}`, lines 931–941): `phi_eq_zero_iff_eq` (and disjunction form
  `phi_eq_zero_iff_eq_of_or`).
* Lemma 2.5 (`\label{lemma:phiphir}`, lines 943–961):
  `phi_eq_phi_rightSuffix`, `phi_ne_phi_leftPrefix`, `phi_eq_neg_phi_leftPrefix`.
* Lemma 2.6 (`\label{lemma:phi0i1j}`, lines 963–990):
  `phi_allZero_append_allOne`.
* Corollary 2.7 (`\label{corll:phi1j0i}`, lines 992–1008): `phi_allOne_append_allZero`.
* Lemma 2.8 (lines 1010–1023): `phi_altZero`, `phi_altOne`.
* Lemma 2.9 (`\label{lemma:philwrw0}`, lines 1025–1056):
  `isOddConstWord_of_phi_leftPrefix_rightSuffix_eq_zero`.
* Lemma 2.10 (`\label{lemma:phimw0}`, lines 1058–1090):
  `phi_middleInfix_eq_zero`.
* Corollary 2.11 (`\label{corll:phiodd}`, lines 1092–1101):
  `phi_ne_zero_of_odd`, `even_length_of_phi_eq_zero`.
* Lemma 2.12 (`\label{lemma:phimne0}`, lines 1103–1149): `phi_middleInfix_ne_zero`.
* Lemma 2.13 (`\label{lemma:phimw0w}`, lines 1151–1180): `IsAlmostConstWord`, `almostConstWords`,
  `phi_ne_zero_iff_mem_almostConstWords` (stated for all `2 ≤ w.length`, matching $\Lambda^{\ge 2}$
  in the proof and its Section 3 application).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Definition of $\phi$, Basic Unfoldings, Range Bounds, and Small-Length Evaluations -/

/-- The recursive colouring function $\phi : \{0, 1\}^* \to \{-1, 0, 1\}$ on binary strings,
mapping `[]` to `0`, odd-length all-zero strings to `-1`, odd-length all-one strings to `1`, and
every other string `w` to `Int.sign (phi (rightSuffix w) - phi (leftPrefix w))`. -/
def phi (w : List Bool) : ℤ :=
  if w = [] then 0
  else if Odd w.length ∧ w = allZero w.length then -1
  else if Odd w.length ∧ w = allOne w.length then 1
  else Int.sign (phi (rightSuffix w) - phi (leftPrefix w))
termination_by w.length
decreasing_by
  · have hpos : 0 < w.length := List.length_pos_iff.2 ‹¬w = []›
    rw [length_rightSuffix]; omega
  · have hpos : 0 < w.length := List.length_pos_iff.2 ‹¬w = []›
    rw [length_leftPrefix]; omega

/-- Recursive unfolding equation for `phi`. -/
theorem phi_def (w : List Bool) :
    phi w =
      if w = [] then 0
      else if Odd w.length ∧ w = allZero w.length then -1
      else if Odd w.length ∧ w = allOne w.length then 1
      else Int.sign (phi (rightSuffix w) - phi (leftPrefix w)) := by
  rw [phi]

@[simp, grind =] theorem phi_nil : phi [] = 0 := by
  rw [phi_def]; simp

/-- On an odd-length all-zero string $\mathbf{0}^k$, `phi` evaluates to `-1`. -/
theorem phi_allZero_of_odd {k : ℕ} (hk : Odd k) : phi (allZero k) = -1 := by
  have hk_pos : 0 < k := Odd.pos hk
  have hne : allZero k ≠ [] := by
    rw [← List.length_pos_iff, length_allZero]; exact hk_pos
  rw [phi_def]
  split_ifs with h0 h1 h2
  · exact (hne h0).elim
  · rfl
  · exfalso; exact h1 ⟨by rw [length_allZero]; exact hk, by rw [length_allZero]⟩
  · exfalso; exact h1 ⟨by rw [length_allZero]; exact hk, by rw [length_allZero]⟩

/-- On an odd-length all-one string $\mathbf{1}^k$, `phi` evaluates to `1`. -/
theorem phi_allOne_of_odd {k : ℕ} (hk : Odd k) : phi (allOne k) = 1 := by
  have hk_pos : 0 < k := Odd.pos hk
  have hne : allOne k ≠ [] := by
    rw [← List.length_pos_iff, length_allOne]; exact hk_pos
  have hne0 : allOne k ≠ allZero k := (allZero_ne_allOne_of_pos hk_pos).symm
  rw [phi_def]
  split_ifs with h0 h1 h2
  · exact (hne h0).elim
  · rw [length_allOne] at h1; exact (hne0 h1.2).elim
  · rfl
  · exfalso; exact h2 ⟨by rw [length_allOne]; exact hk, by rw [length_allOne]⟩

@[simp, grind =] theorem phi_singleton_false : phi [false] = -1 := by
  have h0 : ([false] : List Bool) = allZero 1 := by rw [allZero_succ, allZero_zero]
  rw [h0]; exact phi_allZero_of_odd odd_one

@[simp, grind =] theorem phi_singleton_true : phi [true] = 1 := by
  have h1 : ([true] : List Bool) = allOne 1 := by rw [allOne_succ, allOne_zero]
  rw [h1]; exact phi_allOne_of_odd odd_one

/-- Every odd-length constant binary string has non-zero `phi` value. -/
theorem phi_ne_zero_of_isOddConstWord {w : List Bool} (h : IsOddConstWord w) : phi w ≠ 0 := by
  rw [isOddConstWord_iff, isConstWord_iff] at h
  rcases h with ⟨hodd, hw0 | hw1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
    rw [length_allZero] at hodd
    rw [phi_allZero_of_odd hodd]; decide
  · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
    rw [length_allOne] at hodd
    rw [phi_allOne_of_odd hodd]; decide

/-- For any nonempty binary string `w` that is not an odd-length constant string, `phi w` reduces to
`Int.sign (phi (rightSuffix w) - phi (leftPrefix w))`. -/
theorem phi_eq_sign_of_not_isOddConstWord {w : List Bool} (hw : w ≠ [])
    (hnot : ¬IsOddConstWord w) :
    phi w = Int.sign (phi (rightSuffix w) - phi (leftPrefix w)) := by
  rw [isOddConstWord_iff, isConstWord_iff] at hnot
  rw [phi_def]
  split_ifs with h0 h1 h2
  · exact (hw h0).elim
  · exact (hnot ⟨h1.1, Or.inl h1.2⟩).elim
  · exact (hnot ⟨h2.1, Or.inr h2.2⟩).elim
  · rfl

private theorem int_sign_mem_three_values (x : ℤ) :
    Int.sign x = -1 ∨ Int.sign x = 0 ∨ Int.sign x = 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact Or.inl (Int.sign_eq_neg_one_of_neg hx)
  · exact Or.inr (Or.inl Int.sign_zero)
  · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos hx))

/-- For every binary string `w`, `phi w` belongs to `{-1, 0, 1}`. -/
theorem phi_mem_three_values (w : List Bool) : phi w = -1 ∨ phi w = 0 ∨ phi w = 1 := by
  rw [phi_def]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact int_sign_mem_three_values _

/-- The absolute value of `phi w` is bounded above by `1`. -/
theorem abs_phi_le_one (w : List Bool) : |phi w| ≤ 1 := by
  rcases phi_mem_three_values w with h | h | h <;> simp [h]

/-- Upper bound `phi w ≤ 1` for every binary string `w`. -/
theorem phi_le_one (w : List Bool) : phi w ≤ 1 := (abs_le.1 (abs_phi_le_one w)).2

/-- Lower bound `-1 ≤ phi w` for every binary string `w`. -/
theorem neg_one_le_phi (w : List Bool) : -1 ≤ phi w := (abs_le.1 (abs_phi_le_one w)).1

/-- Any non-zero value of `phi w` is either `-1` or `1`. -/
theorem phi_eq_neg_one_or_one_of_ne_zero {w : List Bool} (h : phi w ≠ 0) :
    phi w = -1 ∨ phi w = 1 := by
  rcases phi_mem_three_values w with h' | h' | h'
  · exact Or.inl h'
  · exact (h h').elim
  · exact Or.inr h'

/-- When `phi w ≠ 0`, the square `(phi w) ^ 2` equals `1`. -/
theorem phi_sq_of_ne_zero {w : List Bool} (h : phi w ≠ 0) : phi w ^ 2 = 1 := by
  rcases phi_eq_neg_one_or_one_of_ne_zero h with h' | h' <;> simp [h']

/-- Evaluation `phi [false, false] = 0`. -/
theorem phi_pair_false_false : phi [false, false] = 0 := by
  rw [phi_eq_sign_of_not_isOddConstWord (by simp) (by rw [isOddConstWord_iff]; simp)]
  simp

/-- Evaluation `phi [false, true] = 1`. -/
theorem phi_pair_false_true : phi [false, true] = 1 := by
  rw [phi_eq_sign_of_not_isOddConstWord (by simp) (by rw [isOddConstWord_iff]; simp)]
  simp

/-- Evaluation `phi [true, false] = -1`. -/
theorem phi_pair_true_false : phi [true, false] = -1 := by
  rw [phi_eq_sign_of_not_isOddConstWord (by simp) (by rw [isOddConstWord_iff]; simp)]
  simp

/-- Evaluation `phi [true, true] = 0`. -/
theorem phi_pair_true_true : phi [true, true] = 0 := by
  rw [phi_eq_sign_of_not_isOddConstWord (by simp) (by rw [isOddConstWord_iff]; simp)]
  simp

/-- Evaluation `phi [false, false, false] = -1`. -/
theorem phi_triple_false_false_false : phi [false, false, false] = -1 := by
  have h : ([false, false, false] : List Bool) = allZero 3 := by
    rw [allZero_succ, allZero_succ, allZero_succ, allZero_zero]
  rw [h]; exact phi_allZero_of_odd (by decide)

private theorem phi_triple_eq_sign {a b c : Bool} (h : ¬(a = b ∧ b = c)) :
    phi [a, b, c] = Int.sign (phi [b, c] - phi [a, b]) := by
  have hnot : ¬IsOddConstWord [a, b, c] := by
    rw [isOddConstWord_iff, isConstWord_iff, List.length_cons, List.length_cons,
      List.length_singleton, allZero_succ, allZero_succ, allZero_succ, allZero_zero,
      allOne_succ, allOne_succ, allOne_succ, allOne_zero]
    cases a <;> cases b <;> cases c <;> simp at h ⊢
  simpa using phi_eq_sign_of_not_isOddConstWord (by simp) hnot

/-- Evaluation `phi [false, false, true] = 1`. -/
theorem phi_triple_false_false_true : phi [false, false, true] = 1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_false_true, phi_pair_false_false]; rfl

/-- Evaluation `phi [false, true, false] = -1`. -/
theorem phi_triple_false_true_false : phi [false, true, false] = -1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_true_false, phi_pair_false_true]; rfl

/-- Evaluation `phi [false, true, true] = -1`. -/
theorem phi_triple_false_true_true : phi [false, true, true] = -1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_true_true, phi_pair_false_true]; rfl

/-- Evaluation `phi [true, false, false] = 1`. -/
theorem phi_triple_true_false_false : phi [true, false, false] = 1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_false_false, phi_pair_true_false]; rfl

/-- Evaluation `phi [true, false, true] = 1`. -/
theorem phi_triple_true_false_true : phi [true, false, true] = 1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_false_true, phi_pair_true_false]; rfl

/-- Evaluation `phi [true, true, false] = -1`. -/
theorem phi_triple_true_true_false : phi [true, true, false] = -1 := by
  rw [phi_triple_eq_sign (by decide), phi_pair_true_false, phi_pair_true_true]; rfl

/-- Evaluation `phi [true, true, true] = 1`. -/
theorem phi_triple_true_true_true : phi [true, true, true] = 1 := by
  have h : ([true, true, true] : List Bool) = allOne 3 := by
    rw [allOne_succ, allOne_succ, allOne_succ, allOne_zero]
  rw [h]; exact phi_allOne_of_odd (by decide)

/-- Explicit values of `phi w` for all binary strings `w` of length at most `3`. -/
theorem table_phi :
    phi [] = 0 ∧
      phi [false] = -1 ∧ phi [true] = 1 ∧
      phi [false, false] = 0 ∧ phi [false, true] = 1 ∧
      phi [true, false] = -1 ∧ phi [true, true] = 0 ∧
      phi [false, false, false] = -1 ∧ phi [false, false, true] = 1 ∧
      phi [false, true, false] = -1 ∧ phi [false, true, true] = -1 ∧
      phi [true, false, false] = 1 ∧ phi [true, false, true] = 1 ∧
      phi [true, true, false] = -1 ∧ phi [true, true, true] = 1 :=
  ⟨phi_nil, phi_singleton_false, phi_singleton_true,
    phi_pair_false_false, phi_pair_false_true, phi_pair_true_false, phi_pair_true_true,
    phi_triple_false_false_false, phi_triple_false_false_true,
    phi_triple_false_true_false, phi_triple_false_true_true,
    phi_triple_true_false_false, phi_triple_true_false_true,
    phi_triple_true_true_false, phi_triple_true_true_true⟩

/-! ### 2. Integer Sign Helpers on $\{-1, 0, 1\}$ -/

private theorem int_sign_neg (x : ℤ) : Int.sign (-x) = -Int.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx, Int.sign_eq_one_of_pos (neg_pos.2 hx)]; norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos hx, Int.sign_eq_neg_one_of_neg (neg_neg_of_pos hx)]

private theorem int_sign_sub_comm (x y : ℤ) : Int.sign (x - y) = -Int.sign (y - x) := by
  rw [← neg_sub y x, int_sign_neg]

private theorem int_sign_mul_neg_one_pow (k : ℕ) (x : ℤ) :
    Int.sign ((-1 : ℤ) ^ k * x) = (-1 : ℤ) ^ k * Int.sign x := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [Even.neg_one_pow hk, one_mul, one_mul]
  · rw [Odd.neg_one_pow hk, neg_one_mul, neg_one_mul, int_sign_neg]

private theorem int_sign_eq_zero_iff {x : ℤ} : Int.sign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos hx]; omega

private theorem int_sign_self_of_mem_three {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    Int.sign x = x := by
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem int_sign_neg_self_of_mem_three {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    Int.sign (-x) = -x := by
  rw [int_sign_neg, int_sign_self_of_mem_three hx]

private theorem int_sign_sub_eq_left_of_mem_three {a b : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hsign : Int.sign (b - a) ≠ 0) (hb0 : b ≠ 0) :
    Int.sign (b - a) = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hsign hb0 ⊢

private theorem int_sign_sub_eq_neg_right_of_mem_three {a b : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hsign : Int.sign (b - a) ≠ 0) (ha0 : a ≠ 0) :
    Int.sign (b - a) = -a := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hsign ha0 ⊢

private theorem int_sign_pos_iff {x : ℤ} : Int.sign x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos hx]; omega

private theorem int_sign_neg_one_iff {x : ℤ} : Int.sign x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos hx]; omega

/-- Three-value four-term sign chain: if `x₀, x₁, x₂, x₃ ∈ [-1, 1]` satisfy
`Int.sign (x₁ - x₀) = Int.sign (x₂ - x₁) = Int.sign (x₃ - x₂)`, then all three signs vanish. -/
private theorem three_val_four_step_eq_zero {x₀ x₁ x₂ x₃ : ℤ}
    (h0l : -1 ≤ x₀) (h0u : x₀ ≤ 1) (h3l : -1 ≤ x₃) (h3u : x₃ ≤ 1)
    (h12 : Int.sign (x₁ - x₀) = Int.sign (x₂ - x₁))
    (h23 : Int.sign (x₂ - x₁) = Int.sign (x₃ - x₂)) :
    Int.sign (x₁ - x₀) = 0 := by
  rcases int_sign_mem_three_values (x₁ - x₀) with hs | hs | hs
  · have hd1 : x₁ - x₀ < 0 := int_sign_neg_one_iff.1 hs
    have hd2 : x₂ - x₁ < 0 := int_sign_neg_one_iff.1 (h12.symm.trans hs)
    have hd3 : x₃ - x₂ < 0 := int_sign_neg_one_iff.1 ((h12.trans h23).symm.trans hs)
    omega
  · exact hs
  · have hd1 : 0 < x₁ - x₀ := int_sign_pos_iff.1 hs
    have hd2 : 0 < x₂ - x₁ := int_sign_pos_iff.1 (h12.symm.trans hs)
    have hd3 : 0 < x₃ - x₂ := int_sign_pos_iff.1 ((h12.trans h23).symm.trans hs)
    omega

/-- Three-value three-term sign chain: if `x₀, x₁, x₂ ∈ [-1, 1]` satisfy
`Int.sign (x₁ - x₀) = Int.sign (x₂ - x₁) ≠ 0`, then the middle term `x₁` must be `0`. -/
private theorem three_val_three_step_mid_eq_zero {x₀ x₁ x₂ : ℤ}
    (h0l : -1 ≤ x₀) (h0u : x₀ ≤ 1) (h2l : -1 ≤ x₂) (h2u : x₂ ≤ 1)
    (heq : Int.sign (x₁ - x₀) = Int.sign (x₂ - x₁))
    (hne : Int.sign (x₁ - x₀) ≠ 0) :
    x₁ = 0 := by
  rcases int_sign_mem_three_values (x₁ - x₀) with hs | hs | hs
  · have hd1 : x₁ - x₀ < 0 := int_sign_neg_one_iff.1 hs
    have hd2 : x₂ - x₁ < 0 := int_sign_neg_one_iff.1 (heq.symm.trans hs)
    omega
  · exact (hne hs).elim
  · have hd1 : 0 < x₁ - x₀ := int_sign_pos_iff.1 hs
    have hd2 : 0 < x₂ - x₁ := int_sign_pos_iff.1 (heq.symm.trans hs)
    omega

/-! ### 3. Complement and Reversal Symmetries, Palindromes, and Even Constant Strings -/

private theorem phi_wordComp_aux : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    phi (wordComp w) = -phi w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen
    by_cases hnil : w = []
    · subst hnil; simp
    · by_cases hodd : IsOddConstWord w
      · rw [isOddConstWord_iff, isConstWord_iff] at hodd
        rcases hodd with ⟨ho, hw0 | hw1⟩
        · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
          rw [length_allZero] at ho
          rw [wordComp_allZero, phi_allOne_of_odd ho, phi_allZero_of_odd ho]; ring
        · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
          rw [length_allOne] at ho
          rw [wordComp_allOne, phi_allZero_of_odd ho, phi_allOne_of_odd ho]
      · have hc_ne : wordComp w ≠ [] := by simp [hnil]
        have hc_not : ¬IsOddConstWord (wordComp w) := by simpa using hodd
        have hpos : 0 < w.length := List.length_pos_iff.2 hnil
        rw [phi_eq_sign_of_not_isOddConstWord hc_ne hc_not,
          phi_eq_sign_of_not_isOddConstWord hnil hodd,
          rightSuffix_wordComp, leftPrefix_wordComp,
          ih (rightSuffix w).length (by rw [length_rightSuffix, hlen]; omega) _ rfl,
          ih (leftPrefix w).length (by rw [length_leftPrefix, hlen]; omega) _ rfl]
        have hsub : -phi (rightSuffix w) - -phi (leftPrefix w) =
            -(phi (rightSuffix w) - phi (leftPrefix w)) := by ring
        rw [hsub, int_sign_neg]

/-- Bitwise complement negates `phi` pointwise: `phi (wordComp w) = -phi w`. -/
@[simp, grind =] theorem phi_wordComp (w : List Bool) : phi (wordComp w) = -phi w :=
  phi_wordComp_aux w.length w rfl

/-- Function-level complement antisymmetry $\phi \circ C = -\phi$. -/
theorem phi_comp_wordComp : phi ∘ wordComp = -phi := by
  funext w; exact phi_wordComp w

private theorem phi_wordRev_aux : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    phi (wordRev w) = (-1) ^ (w.length + 1) * phi w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen
    by_cases hnil : w = []
    · subst hnil; simp
    · by_cases hodd : IsOddConstWord w
      · rw [isOddConstWord_iff, isConstWord_iff] at hodd
        rcases hodd with ⟨ho, hw0 | hw1⟩
        · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
          rw [length_allZero] at ho ⊢
          rw [wordRev_allZero, Even.neg_one_pow ho.add_one, one_mul]
        · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
          rw [length_allOne] at ho ⊢
          rw [wordRev_allOne, Even.neg_one_pow ho.add_one, one_mul]
      · have hr_ne : wordRev w ≠ [] := by simp [hnil]
        have hr_not : ¬IsOddConstWord (wordRev w) := by simpa using hodd
        have hpos : 0 < w.length := List.length_pos_iff.2 hnil
        have hl_len : (leftPrefix w).length + 1 = w.length := by rw [length_leftPrefix]; omega
        have hr_len : (rightSuffix w).length + 1 = w.length := by rw [length_rightSuffix]; omega
        rw [phi_eq_sign_of_not_isOddConstWord hr_ne hr_not,
          phi_eq_sign_of_not_isOddConstWord hnil hodd,
          rightSuffix_wordRev, leftPrefix_wordRev,
          ih (leftPrefix w).length (by omega) _ rfl,
          ih (rightSuffix w).length (by omega) _ rfl, hl_len, hr_len]
        have hfac : (-1 : ℤ) ^ w.length * phi (leftPrefix w) -
            (-1 : ℤ) ^ w.length * phi (rightSuffix w) =
            (-1 : ℤ) ^ w.length * (phi (leftPrefix w) - phi (rightSuffix w)) := by ring
        rw [hfac, int_sign_mul_neg_one_pow, int_sign_sub_comm, pow_succ]; ring

/-- Reversal multiplies `phi w` by `(-1) ^ (w.length + 1)`. -/
@[simp, grind =] theorem phi_wordRev (w : List Bool) :
    phi (wordRev w) = (-1) ^ (w.length + 1) * phi w :=
  phi_wordRev_aux w.length w rfl

/-- Every even-length palindrome `w` satisfies `phi w = 0`. -/
theorem phi_eq_zero_of_even_of_palindrome {w : List Bool} (heven : Even w.length)
    (hpal : w.Palindrome) : phi w = 0 := by
  have hrev := phi_wordRev w
  rw [palindrome_iff_wordRev_eq.1 hpal, Odd.neg_one_pow heven.add_one] at hrev
  omega

/-- On an even-length all-zero string $\mathbf{0}^k$, `phi` evaluates to `0`. -/
theorem phi_allZero_of_even {k : ℕ} (hk : Even k) : phi (allZero k) = 0 :=
  phi_eq_zero_of_even_of_palindrome (by simpa using hk) (palindrome_allZero k)

/-- On an even-length all-one string $\mathbf{1}^k$, `phi` evaluates to `0`. -/
theorem phi_allOne_of_even {k : ℕ} (hk : Even k) : phi (allOne k) = 0 :=
  phi_eq_zero_of_even_of_palindrome (by simpa using hk) (palindrome_allOne k)

/-- `phi (allZero k) = 0` holds if and only if `k` is even. -/
theorem phi_allZero_eq_zero_iff {k : ℕ} : phi (allZero k) = 0 ↔ Even k := by
  rcases Nat.even_or_odd k with hk | hk
  · exact ⟨fun _ ↦ hk, fun _ ↦ phi_allZero_of_even hk⟩
  · rw [phi_allZero_of_odd hk, ← Nat.not_odd_iff_even]; simp [hk]

/-- `phi (allOne k) = 0` holds if and only if `k` is even. -/
theorem phi_allOne_eq_zero_iff {k : ℕ} : phi (allOne k) = 0 ↔ Even k := by
  rcases Nat.even_or_odd k with hk | hk
  · exact ⟨fun _ ↦ hk, fun _ ↦ phi_allOne_of_even hk⟩
  · rw [phi_allOne_of_odd hk, ← Nat.not_odd_iff_even]; simp [hk]

/-- If `phi (leftPrefix w) ≠ 0`, then `w` is not an odd-length constant string. -/
theorem not_isOddConstWord_of_phi_leftPrefix_ne_zero {w : List Bool}
    (hl : phi (leftPrefix w) ≠ 0) : ¬IsOddConstWord w := by
  rw [isOddConstWord_iff, isConstWord_iff]
  rintro ⟨hodd, hw0 | hw1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
    rw [length_allZero] at hodd
    have hev : Even (k - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    exact hl (by rw [leftPrefix_allZero, phi_allZero_of_even hev])
  · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
    rw [length_allOne] at hodd
    have hev : Even (k - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    exact hl (by rw [leftPrefix_allOne, phi_allOne_of_even hev])

/-- If `phi (rightSuffix w) ≠ 0`, then `w` is not an odd-length constant string. -/
theorem not_isOddConstWord_of_phi_rightSuffix_ne_zero {w : List Bool}
    (hr : phi (rightSuffix w) ≠ 0) : ¬IsOddConstWord w := by
  rw [isOddConstWord_iff, isConstWord_iff]
  rintro ⟨hodd, hw0 | hw1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
    rw [length_allZero] at hodd
    have hev : Even (k - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    exact hr (by rw [rightSuffix_allZero, phi_allZero_of_even hev])
  · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
    rw [length_allOne] at hodd
    have hev : Even (k - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    exact hr (by rw [rightSuffix_allOne, phi_allOne_of_even hev])

/-! ### 4. Vanishing Criteria and Non-Zero Sign Propagation -/

/-- For a nonempty binary string `w`, `phi w = 0` holds if and only if `w` is not an odd-length
constant string and `phi (leftPrefix w) = phi (rightSuffix w)`. -/
theorem phi_eq_zero_iff {w : List Bool} (hw : w ≠ []) :
    phi w = 0 ↔ ¬IsOddConstWord w ∧ phi (leftPrefix w) = phi (rightSuffix w) := by
  by_cases hodd : IsOddConstWord w
  · simp [hodd, phi_ne_zero_of_isOddConstWord hodd]
  · rw [phi_eq_sign_of_not_isOddConstWord hw hodd, int_sign_eq_zero_iff, sub_eq_zero, eq_comm]
    simp [hodd]

/-- If `w ≠ []`, `phi w ≠ 0`, and `phi (rightSuffix w) ≠ 0`, then `phi w = phi (rightSuffix w)`. -/
theorem phi_eq_phi_rightSuffix {w : List Bool} (hw : w ≠ []) (hphi : phi w ≠ 0)
    (hr : phi (rightSuffix w) ≠ 0) : phi w = phi (rightSuffix w) := by
  have hnot : ¬IsOddConstWord w := not_isOddConstWord_of_phi_rightSuffix_ne_zero hr
  have hsign : phi w = Int.sign (phi (rightSuffix w) - phi (leftPrefix w)) :=
    phi_eq_sign_of_not_isOddConstWord hw hnot
  rw [hsign] at hphi ⊢
  exact int_sign_sub_eq_left_of_mem_three (phi_mem_three_values _) (phi_mem_three_values _) hphi hr

/-- If `w ≠ []`, `phi w ≠ 0`, and `phi (leftPrefix w) ≠ 0`, then
`phi w = -phi (leftPrefix w)`. -/
theorem phi_eq_neg_phi_leftPrefix {w : List Bool} (hw : w ≠ []) (hphi : phi w ≠ 0)
    (hl : phi (leftPrefix w) ≠ 0) : phi w = -phi (leftPrefix w) := by
  have hnot : ¬IsOddConstWord w := not_isOddConstWord_of_phi_leftPrefix_ne_zero hl
  have hsign : phi w = Int.sign (phi (rightSuffix w) - phi (leftPrefix w)) :=
    phi_eq_sign_of_not_isOddConstWord hw hnot
  rw [hsign] at hphi ⊢
  exact int_sign_sub_eq_neg_right_of_mem_three
    (phi_mem_three_values _) (phi_mem_three_values _) hphi hl

/-- If `w ≠ []`, `phi w ≠ 0`, and `phi (leftPrefix w) ≠ 0`, then `phi w ≠ phi (leftPrefix w)`. -/
theorem phi_ne_phi_leftPrefix {w : List Bool} (hw : w ≠ []) (hphi : phi w ≠ 0)
    (hl : phi (leftPrefix w) ≠ 0) : phi w ≠ phi (leftPrefix w) := by
  rw [phi_eq_neg_phi_leftPrefix hw hphi hl]
  omega

/-- When `w ≠ []` and both `phi (leftPrefix w)` and `phi (rightSuffix w)` are non-zero,
`phi w = 0` is equivalent to `phi (leftPrefix w) = phi (rightSuffix w)`. -/
theorem phi_eq_zero_iff_eq {w : List Bool} (hw : w ≠ []) (hl : phi (leftPrefix w) ≠ 0)
    (hr : phi (rightSuffix w) ≠ 0) :
    phi w = 0 ↔ phi (leftPrefix w) = phi (rightSuffix w) := by
  refine ⟨fun h0 ↦ ((phi_eq_zero_iff hw).1 h0).2, fun heq ↦ ?_⟩
  by_contra hphi
  have h1 := phi_eq_phi_rightSuffix hw hphi hr
  have h2 := phi_eq_neg_phi_leftPrefix hw hphi hl
  omega

/-- Strengthened disjunction form: if `w ≠ []` and at least one of `phi (leftPrefix w)` or
`phi (rightSuffix w)` is non-zero, then `phi w = 0 ↔ phi (leftPrefix w) = phi (rightSuffix w)`. -/
theorem phi_eq_zero_iff_eq_of_or {w : List Bool} (hw : w ≠ [])
    (hor : phi (leftPrefix w) ≠ 0 ∨ phi (rightSuffix w) ≠ 0) :
    phi w = 0 ↔ phi (leftPrefix w) = phi (rightSuffix w) := by
  have hnot : ¬IsOddConstWord w :=
    hor.elim not_isOddConstWord_of_phi_leftPrefix_ne_zero
      not_isOddConstWord_of_phi_rightSuffix_ne_zero
  rw [phi_eq_zero_iff hw]
  simp [hnot]

/-- Prepending a symbol `a` preserves `phi` whenever both `phi w` and `phi (a :: w)` are
non-zero. -/
theorem phi_cons_eq_of_ne_zero {w : List Bool} (a : Bool) (hphi : phi (a :: w) ≠ 0)
    (hw : phi w ≠ 0) : phi (a :: w) = phi w := by
  simpa using phi_eq_phi_rightSuffix (List.cons_ne_nil a w) hphi (by simpa using hw)

/-- Appending a symbol `a` negates `phi` whenever both `phi w` and `phi (w ++ [a])` are
non-zero. -/
theorem phi_concat_eq_neg_of_ne_zero {w : List Bool} (a : Bool) (hphi : phi (w ++ [a]) ≠ 0)
    (hw : phi w ≠ 0) : phi (w ++ [a]) = -phi w := by
  have hne : w ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
  simpa using phi_eq_neg_phi_leftPrefix hne hphi (by simpa using hw)

/-! ### 5. Closed Formulas on $\mathbf{0}^i \mathbf{1}^j$, $\mathbf{1}^j \mathbf{0}^i$, and $T^k$ -/

/-- A two-block string `allZero i ++ allOne j` with `1 ≤ i` and `1 ≤ j` is never constant. -/
theorem not_isConstWord_allZero_append_allOne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ¬IsConstWord (allZero i ++ allOne j) := by
  rw [isConstWord_iff, List.length_append, length_allZero, length_allOne]
  rintro (h0 | h1)
  · have hget := congrArg (·[i]?) h0
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_append_right (by simp), getElem_allZero] at hget
    simp [getElem_allOne] at hget
  · have hget := congrArg (·[0]?) h1
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_append_left (by simp; omega), getElem_allZero, getElem_allOne] at hget
    simp at hget

/-- On any concatenation $\mathbf{0}^i \mathbf{1}^j$ with `1 ≤ i` and `1 ≤ j`,
`phi (allZero i ++ allOne j) = (-1) ^ (j + 1)`. -/
theorem phi_allZero_append_allOne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    phi (allZero i ++ allOne j) = (-1) ^ (j + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hi hj
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      rw [allZero_succ, allZero_zero, allOne_succ, allOne_zero]
      exact phi_pair_false_true
    | succ b ihb =>
      have hw_ne : allZero 1 ++ allOne (b + 2) ≠ [] := by simp [allZero_succ]
      have hw_not : ¬IsOddConstWord (allZero 1 ++ allOne (b + 2)) := fun h ↦
        not_isConstWord_allZero_append_allOne (by omega) (by omega) (isOddConstWord_iff.1 h).2
      have h0_ne : allZero 1 ≠ [] := by simp [allZero_succ]
      have h1_ne : allOne (b + 2) ≠ [] := by simp [allOne_succ]
      have hsubb : b + 2 - 1 = b + 1 := rfl
      rw [phi_eq_sign_of_not_isOddConstWord hw_ne hw_not,
        rightSuffix_append_of_ne_nil h0_ne, rightSuffix_allZero, allZero_zero, List.nil_append,
        leftPrefix_append_of_ne_nil _ h1_ne, leftPrefix_allOne, hsubb]
      change Int.sign (phi (allOne (b + 2)) - phi (allZero 1 ++ allOne (b + 1))) =
        (-1) ^ (b + 1 + 1 + 1)
      rw [ihb]
      rcases Nat.even_or_odd b with hb | hb
      · have hb2 : Even (b + 2) := hb.add (by decide)
        rw [phi_allOne_of_even hb2, Even.neg_one_pow hb2, Odd.neg_one_pow hb2.add_one]
        rfl
      · have hb2 : Odd (b + 2) := hb.add_even (by decide)
        rw [phi_allOne_of_odd hb2, Odd.neg_one_pow hb2, Even.neg_one_pow hb2.add_one]
        rfl
  | succ a iha =>
    induction b with
    | zero =>
      have hw_ne : allZero (a + 2) ++ allOne 1 ≠ [] := by simp [allZero_succ]
      have hw_not : ¬IsOddConstWord (allZero (a + 2) ++ allOne 1) := fun h ↦
        not_isConstWord_allZero_append_allOne (by omega) (by omega) (isOddConstWord_iff.1 h).2
      have h0_ne : allZero (a + 2) ≠ [] := by simp [allZero_succ]
      have h1_ne : allOne 1 ≠ [] := by simp [allOne_succ]
      have hsuba : a + 2 - 1 = a + 1 := rfl
      rw [phi_eq_sign_of_not_isOddConstWord hw_ne hw_not,
        rightSuffix_append_of_ne_nil h0_ne, rightSuffix_allZero, hsuba,
        leftPrefix_append_of_ne_nil _ h1_ne, leftPrefix_allOne, allOne_zero, List.append_nil,
        iha 0]
      rcases Nat.even_or_odd (a + 2) with ha | ha
      · rw [phi_allZero_of_even ha]; rfl
      · rw [phi_allZero_of_odd ha]; rfl
    | succ b ihb =>
      have hw_ne : allZero (a + 2) ++ allOne (b + 2) ≠ [] := by simp [allZero_succ]
      have hw_not : ¬IsOddConstWord (allZero (a + 2) ++ allOne (b + 2)) := fun h ↦
        not_isConstWord_allZero_append_allOne (by omega) (by omega) (isOddConstWord_iff.1 h).2
      have h0_ne : allZero (a + 2) ≠ [] := by simp [allZero_succ]
      have h1_ne : allOne (b + 2) ≠ [] := by simp [allOne_succ]
      have hsuba : a + 2 - 1 = a + 1 := rfl
      have hsubb : b + 2 - 1 = b + 1 := rfl
      rw [phi_eq_sign_of_not_isOddConstWord hw_ne hw_not,
        rightSuffix_append_of_ne_nil h0_ne, rightSuffix_allZero, hsuba,
        leftPrefix_append_of_ne_nil _ h1_ne, leftPrefix_allOne, hsubb,
        iha (b + 1), ihb]
      have h2 : (-1 : ℤ) ^ (b + 1 + 1 + 1) - (-1 : ℤ) ^ (b + 1 + 1) =
          (-1 : ℤ) ^ (b + 1 + 1 + 1) * 2 := by rw [pow_succ (-1 : ℤ) (b + 1 + 1)]; ring
      rw [h2, int_sign_mul_neg_one_pow]
      simp

/-- On any concatenation $\mathbf{1}^j \mathbf{0}^i$ with `1 ≤ i` and `1 ≤ j`,
`phi (allOne j ++ allZero i) = (-1) ^ i`. -/
theorem phi_allOne_append_allZero {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    phi (allOne j ++ allZero i) = (-1) ^ i := by
  have hrev : wordRev (allZero i ++ allOne j) = allOne j ++ allZero i := by
    rw [wordRev_append, wordRev_allOne, wordRev_allZero]
  rw [← hrev, phi_wordRev, List.length_append, length_allZero, length_allOne,
    phi_allZero_append_allOne hi hj, ← pow_add]
  have hexp : i + j + 1 + (j + 1) = i + 2 * (j + 1) := by omega
  rw [hexp, pow_add, Even.neg_one_pow ⟨j + 1, two_mul (j + 1)⟩, mul_one]

/-- Single-bit right extension `phi (allZero k ++ [true]) = 1` for `1 ≤ k`. -/
theorem phi_allZero_concat_true {k : ℕ} (hk : 1 ≤ k) :
    phi (allZero k ++ [true]) = 1 := by
  have h1 : ([true] : List Bool) = allOne 1 := by rw [allOne_succ, allOne_zero]
  rw [h1, phi_allZero_append_allOne hk (le_refl 1)]; rfl

/-- Single-bit left extension `phi (false :: allOne k) = (-1) ^ (k + 1)` for `1 ≤ k`. -/
theorem phi_false_cons_allOne {k : ℕ} (hk : 1 ≤ k) :
    phi (false :: allOne k) = (-1) ^ (k + 1) := by
  have h0 : false :: allOne k = allZero 1 ++ allOne k := by
    rw [allZero_succ, allZero_zero]; rfl
  rw [h0, phi_allZero_append_allOne (le_refl 1) hk]

/-- When `k` is odd, `phi (false :: allOne k) = 1`. -/
theorem phi_false_cons_allOne_of_odd {k : ℕ} (hk : Odd k) :
    phi (false :: allOne k) = 1 := by
  rw [phi_false_cons_allOne (Odd.pos hk), Even.neg_one_pow hk.add_one]

/-- Single-bit left extension `phi (true :: allZero k) = (-1) ^ k` for `1 ≤ k`. -/
theorem phi_true_cons_allZero {k : ℕ} (hk : 1 ≤ k) :
    phi (true :: allZero k) = (-1) ^ k := by
  have h1 : true :: allZero k = allOne 1 ++ allZero k := by
    rw [allOne_succ, allOne_zero]; rfl
  rw [h1, phi_allOne_append_allZero hk (le_refl 1)]

/-- When `k` is odd, `phi (true :: allZero k) = -1`. -/
theorem phi_true_cons_allZero_of_odd {k : ℕ} (hk : Odd k) :
    phi (true :: allZero k) = -1 := by
  rw [phi_true_cons_allZero (Odd.pos hk), Odd.neg_one_pow hk]

/-- Single-bit right extension `phi (allOne k ++ [false]) = -1` for `1 ≤ k`. -/
theorem phi_allOne_concat_false {k : ℕ} (hk : 1 ≤ k) :
    phi (allOne k ++ [false]) = -1 := by
  have h0 : ([false] : List Bool) = allZero 1 := by rw [allZero_succ, allZero_zero]
  rw [h0, phi_allOne_append_allZero (le_refl 1) hk]; rfl

/-- On any nonempty alternating string $T^k$ (`0 < k`), `phi (altZero k) = (-1) ^ k`. -/
theorem phi_altZero {k : ℕ} (hk : 0 < k) : phi (altZero k) = (-1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    rw [altZero_succ, altZero_zero]; simp
  | succ m ih =>
    have hne : altZero (m + 2) ≠ [] := by
      rw [← List.length_pos_iff, length_altZero]; omega
    have hnot : ¬IsOddConstWord (altZero (m + 2)) := fun h ↦
      not_isConstWord_altZero_of_two_le (by omega) (isOddConstWord_iff.1 h).2
    have hsub : m + 2 - 1 = m + 1 := rfl
    rw [phi_eq_sign_of_not_isOddConstWord hne hnot, rightSuffix_altZero, leftPrefix_altZero,
      hsub, altOne_def, phi_wordComp, ih]
    have h2 : -(-1 : ℤ) ^ (m + 1) - (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (m + 2) * 2 := by
      rw [pow_succ (-1 : ℤ) (m + 1)]; ring
    rw [h2, int_sign_mul_neg_one_pow]
    simp

/-- On any nonempty alternating string $CT^k$ (`0 < k`), `phi (altOne k) = (-1) ^ (k + 1)`. -/
theorem phi_altOne {k : ℕ} (hk : 0 < k) : phi (altOne k) = (-1) ^ (k + 1) := by
  rw [altOne_def, phi_wordComp, phi_altZero hk, pow_succ]; ring

/-- For `2 ≤ k`, prepending `false` to `altZero k` yields `phi (false :: altZero k) = (-1) ^ k`. -/
theorem phi_false_cons_altZero {k : ℕ} (hk : 2 ≤ k) :
    phi (false :: altZero k) = (-1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    rw [altZero_succ_eq_cons, altOne_succ_eq_cons, altZero_zero]
    exact phi_triple_false_false_true
  | succ m ih =>
    have hw_ne : false :: altZero (m + 3) ≠ [] := List.cons_ne_nil _ _
    have hw_not : ¬IsOddConstWord (false :: altZero (m + 3)) := fun h ↦
      not_isConstWord_altZero_of_two_le (n := m + 3) (by omega)
        (by simpa using (isOddConstWord_iff.1 h).2.rightSuffix)
    have hlt_ne : altZero (m + 3) ≠ [] := by
      rw [← List.length_pos_iff, length_altZero]; omega
    have hsub : m + 3 - 1 = m + 2 := rfl
    rw [phi_eq_sign_of_not_isOddConstWord hw_ne hw_not, rightSuffix_cons,
      leftPrefix_cons_of_ne_nil _ hlt_ne, leftPrefix_altZero, hsub,
      phi_altZero (by omega), ih]
    have h2 : (-1 : ℤ) ^ (m + 3) - (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ (m + 3) * 2 := by
      rw [pow_succ (-1 : ℤ) (m + 2)]; ring
    rw [h2, int_sign_mul_neg_one_pow]; simp

/-- For `2 ≤ k`, prepending `true` to `altOne k` yields
`phi (true :: altOne k) = (-1) ^ (k + 1)`. -/
theorem phi_true_cons_altOne {k : ℕ} (hk : 2 ≤ k) :
    phi (true :: altOne k) = (-1) ^ (k + 1) := by
  have hc : wordComp (false :: altZero k) = true :: altOne k := by
    rw [wordComp_cons, wordComp_altZero]; rfl
  rw [← hc, phi_wordComp, phi_false_cons_altZero hk, pow_succ]; ring

/-- For `2 ≤ k`, appending `false` to `altZero k` yields
`phi (altZero k ++ [false]) = (-1) ^ (k + 1)`. -/
theorem phi_altZero_concat_false {k : ℕ} (hk : 2 ≤ k) :
    phi (altZero k ++ [false]) = (-1) ^ (k + 1) := by
  rcases Nat.even_or_odd k with hev | hodd
  · have hcat : altZero (k + 1) = altZero k ++ [false] := by
      simpa using altZero_of_odd hev.add_one
    rw [← hcat, phi_altZero (by omega)]
  · have hrev : wordRev (false :: altZero k) = altZero k ++ [false] := by
      rw [wordRev_cons, wordRev_altZero_of_odd hodd]
    rw [← hrev, phi_wordRev, List.length_cons, length_altZero, phi_false_cons_altZero hk,
      ← pow_add]
    have hexp : k + 1 + 1 + k = 2 * (k + 1) := by omega
    rw [hexp, Even.neg_one_pow ⟨k + 1, two_mul (k + 1)⟩, Even.neg_one_pow hodd.add_one]

/-- For `2 ≤ k`, appending `true` to `altOne k` yields `phi (altOne k ++ [true]) = (-1) ^ k`. -/
theorem phi_altOne_concat_true {k : ℕ} (hk : 2 ≤ k) :
    phi (altOne k ++ [true]) = (-1) ^ k := by
  have hc : wordComp (altZero k ++ [false]) = altOne k ++ [true] := by
    rw [wordComp_append, wordComp_altZero, wordComp_singleton]; rfl
  rw [← hc, phi_wordComp, phi_altZero_concat_false hk, pow_succ]; ring

/-- For `1 ≤ k`, appending `true` to `altZero k` yields
`phi (altZero k ++ [true]) = (-1) ^ (k + 1)`. -/
theorem phi_altZero_concat_true {k : ℕ} (hk : 1 ≤ k) :
    phi (altZero k ++ [true]) = (-1) ^ (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [altZero_succ, altZero_zero]; exact phi_pair_false_true
  · rcases Nat.even_or_odd k with hev | hodd
    · have hrev : wordRev (true :: altOne k) = altZero k ++ [true] := by
        rw [wordRev_cons, wordRev_altOne_of_even hev]
      rw [← hrev, phi_wordRev, List.length_cons, length_altOne, phi_true_cons_altOne hgt,
        ← pow_add]
      rcases hev with ⟨m, rfl⟩
      have hexp : (m + m) + 1 + 1 + ((m + m) + 1) = ((m + m) + 1) + 2 * (m + 1) := by omega
      rw [hexp, pow_add, Even.neg_one_pow ⟨m + 1, two_mul (m + 1)⟩, mul_one]
    · have hev1 : Even (k + 1) := hodd.add_one
      have hcat : altZero (k + 1) = altZero k ++ [true] := by
        simpa using altZero_of_even_pos hev1 (by omega)
      rw [← hcat, phi_altZero (by omega)]

/-- For `1 ≤ k`, appending `false` to `altOne k` yields `phi (altOne k ++ [false]) = (-1) ^ k`. -/
theorem phi_altOne_concat_false {k : ℕ} (hk : 1 ≤ k) :
    phi (altOne k ++ [false]) = (-1) ^ k := by
  have hc : wordComp (altZero k ++ [true]) = altOne k ++ [false] := by
    rw [wordComp_append, wordComp_altZero, wordComp_singleton]; rfl
  rw [← hc, phi_wordComp, phi_altZero_concat_true hk, pow_succ]; ring

/-! ### 6. Three-Value Inequality Consequences, Odd Non-Vanishing, and $\Lambda^{\ge 2}$ -/

private theorem not_isOddConstWord_snoc_of_phi_eq_zero {u : List Bool} {b : Bool}
    (hnotM : ¬IsOddConstWord (rightSuffix (u ++ [b])))
    (hphi : phi (u ++ [b]) = 0) : ¬IsOddConstWord u := by
  rw [isOddConstWord_iff, isConstWord_iff]
  rintro ⟨hodd, hu0 | hu1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, u = allZero k := ⟨u.length, hu0⟩
    rw [length_allZero] at hodd
    cases b
    · rw [allZero_concat, rightSuffix_allZero, Nat.add_sub_cancel, isOddConstWord_allZero_iff]
        at hnotM
      exact hnotM hodd
    · rw [phi_allZero_concat_true (Odd.pos hodd)] at hphi
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, u = allOne k := ⟨u.length, hu1⟩
    rw [length_allOne] at hodd
    cases b
    · rw [phi_allOne_concat_false (Odd.pos hodd)] at hphi
      omega
    · rw [allOne_concat, rightSuffix_allOne, Nat.add_sub_cancel, isOddConstWord_allOne_iff]
        at hnotM
      exact hnotM hodd

private theorem not_isOddConstWord_cons_of_phi_eq_zero {u : List Bool} {a : Bool}
    (hnotM : ¬IsOddConstWord (leftPrefix (a :: u)))
    (hphi : phi (a :: u) = 0) : ¬IsOddConstWord u := by
  rw [isOddConstWord_iff, isConstWord_iff]
  rintro ⟨hodd, hu0 | hu1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, u = allZero k := ⟨u.length, hu0⟩
    rw [length_allZero] at hodd
    cases a
    · rw [← allZero_succ, leftPrefix_allZero, Nat.add_sub_cancel, isOddConstWord_allZero_iff]
        at hnotM
      exact hnotM hodd
    · rw [phi_true_cons_allZero_of_odd hodd] at hphi
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, u = allOne k := ⟨u.length, hu1⟩
    rw [length_allOne] at hodd
    cases a
    · rw [phi_false_cons_allOne_of_odd hodd] at hphi
      omega
    · rw [← allOne_succ, leftPrefix_allOne, Nat.add_sub_cancel, isOddConstWord_allOne_iff]
        at hnotM
      exact hnotM hodd

private theorem isOddConstWord_aux : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    w ≠ [] → phi (leftPrefix w) = 0 → phi (rightSuffix w) = 0 → IsOddConstWord w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen hw hl hr
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact (hw rfl).elim
    · exact isOddConstWord_singleton a
    · rcases rest with _ | ⟨c, rest'⟩
      · cases a <;> simp at hl
      · set v := a :: b :: c :: rest'
        have hv_len : 3 ≤ v.length := by simp [v]
        by_cases hM : IsOddConstWord (middleInfix v)
        · obtain ⟨x, y, hv_eq, hl_eq, hr_eq⟩ := exists_cons_concat_of_two_le (w := v) (by omega)
          rw [isOddConstWord_iff, isConstWord_iff] at hM
          rcases hM with ⟨hoddM, hm0 | hm1⟩
          · obtain ⟨k, hk_eq⟩ : ∃ k, middleInfix v = allZero k := ⟨(middleInfix v).length, hm0⟩
            rw [hk_eq, length_allZero] at hoddM
            rw [hk_eq] at hv_eq hl_eq hr_eq
            cases x
            · cases y
              · rw [hv_eq, allZero_concat, ← allZero_succ, isOddConstWord_allZero_iff]
                exact hoddM.add_one.add_one
              · rw [hr_eq, phi_allZero_concat_true (Odd.pos hoddM)] at hr; omega
            · rw [hl_eq, phi_true_cons_allZero_of_odd hoddM] at hl; omega
          · obtain ⟨k, hk_eq⟩ : ∃ k, middleInfix v = allOne k := ⟨(middleInfix v).length, hm1⟩
            rw [hk_eq, length_allOne] at hoddM
            rw [hk_eq] at hv_eq hl_eq hr_eq
            cases x
            · rw [hl_eq, phi_false_cons_allOne_of_odd hoddM] at hl; omega
            · cases y
              · rw [hr_eq, phi_allOne_concat_false (Odd.pos hoddM)] at hr; omega
              · rw [hv_eq, allOne_concat, ← allOne_succ, isOddConstWord_allOne_iff]
                exact hoddM.add_one.add_one
        · exfalso
          have hl_ne : leftPrefix v ≠ [] := by
            rw [← List.length_pos_iff, length_leftPrefix]; omega
          have hr_ne : rightSuffix v ≠ [] := by
            rw [← List.length_pos_iff, length_rightSuffix]; omega
          obtain ⟨hnotL1, hLL_M⟩ := (phi_eq_zero_iff hl_ne).1 hl
          obtain ⟨_, hM_RR⟩ := (phi_eq_zero_iff hr_ne).1 hr
          rw [rightSuffix_leftPrefix] at hLL_M
          rw [← middleInfix_def] at hM_RR
          have hnotLL : ¬IsOddConstWord (leftPrefix (leftPrefix v)) := by
            have hcat := eq_leftPrefix_append_getLast hl_ne
            refine not_isOddConstWord_snoc_of_phi_eq_zero (b := (leftPrefix v).getLast hl_ne)
              ?_ (by rwa [hcat])
            rwa [hcat, rightSuffix_leftPrefix]
          have hnotRR : ¬IsOddConstWord (rightSuffix (rightSuffix v)) := by
            have hcons := cons_head_rightSuffix hr_ne
            refine not_isOddConstWord_cons_of_phi_eq_zero (a := (rightSuffix v).head hr_ne)
              ?_ (by rwa [hcons])
            rwa [hcons, ← middleInfix_def]
          have hLL_ne : leftPrefix (leftPrefix v) ≠ [] := by
            rw [← List.length_pos_iff, length_leftPrefix, length_leftPrefix]; omega
          have hM_ne : middleInfix v ≠ [] := by
            rw [← List.length_pos_iff, length_middleInfix]; omega
          have hRR_ne : rightSuffix (rightSuffix v) ≠ [] := by
            rw [← List.length_pos_iff, length_rightSuffix, length_rightSuffix]; omega
          have hsL : phi (leftPrefix (leftPrefix v)) =
              Int.sign (phi (leftPrefix (middleInfix v)) -
                phi (leftPrefix (leftPrefix (leftPrefix v)))) := by
            rw [phi_eq_sign_of_not_isOddConstWord hLL_ne hnotLL, rightSuffix_leftPrefix_leftPrefix]
          have hsM : phi (middleInfix v) =
              Int.sign (phi (rightSuffix (middleInfix v)) - phi (leftPrefix (middleInfix v))) :=
            phi_eq_sign_of_not_isOddConstWord hM_ne hM
          have hsR : phi (rightSuffix (rightSuffix v)) =
              Int.sign (phi (rightSuffix (rightSuffix (rightSuffix v))) -
                phi (rightSuffix (middleInfix v))) := by
            rw [phi_eq_sign_of_not_isOddConstWord hRR_ne hnotRR, leftPrefix_rightSuffix_rightSuffix]
          have hLL0 : phi (leftPrefix (leftPrefix v)) = 0 := by
            rw [hsL]
            exact three_val_four_step_eq_zero (neg_one_le_phi _) (phi_le_one _)
              (neg_one_le_phi _) (phi_le_one _)
              (by rw [← hsL, ← hsM, hLL_M]) (by rw [← hsM, ← hsR, hM_RR])
          have hM0 : phi (middleInfix v) = 0 := hLL_M.symm.trans hLL0
          exact hnotL1 (ih (leftPrefix v).length (by rw [length_leftPrefix, ← hlen]; omega)
            (leftPrefix v) rfl hl_ne hLL0 (by rwa [rightSuffix_leftPrefix]))

/-- If `w ≠ []` satisfies `phi (leftPrefix w) = 0` and `phi (rightSuffix w) = 0`, then `w` is an
odd-length constant string. -/
theorem isOddConstWord_of_phi_leftPrefix_rightSuffix_eq_zero {w : List Bool} (hw : w ≠ [])
    (hl : phi (leftPrefix w) = 0) (hr : phi (rightSuffix w) = 0) : IsOddConstWord w :=
  isOddConstWord_aux w.length w rfl hw hl hr

/-- For any binary string `w` of length at least `2`, `phi w = 0` implies
`phi (middleInfix w) = 0`. -/
theorem phi_middleInfix_eq_zero {w : List Bool} (hw : 2 ≤ w.length) (hphi : phi w = 0) :
    phi (middleInfix w) = 0 := by
  by_contra hm_ne0
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hnotW, hlr⟩ := (phi_eq_zero_iff hw_ne).1 hphi
  have hl_ne0 : phi (leftPrefix w) ≠ 0 := fun hl0 ↦
    hnotW (isOddConstWord_of_phi_leftPrefix_rightSuffix_eq_zero hw_ne hl0 (hlr.symm.trans hl0))
  have hoddL : ¬IsOddConstWord (leftPrefix w) :=
    not_isOddConstWord_of_phi_rightSuffix_ne_zero (by rwa [rightSuffix_leftPrefix])
  have hoddR : ¬IsOddConstWord (rightSuffix w) :=
    not_isOddConstWord_of_phi_leftPrefix_ne_zero (by rwa [← middleInfix_def])
  have hl_ne : leftPrefix w ≠ [] := by rw [← List.length_pos_iff, length_leftPrefix]; omega
  have hr_ne : rightSuffix w ≠ [] := by rw [← List.length_pos_iff, length_rightSuffix]; omega
  have hsL : phi (leftPrefix w) =
      Int.sign (phi (middleInfix w) - phi (leftPrefix (leftPrefix w))) := by
    rw [phi_eq_sign_of_not_isOddConstWord hl_ne hoddL, rightSuffix_leftPrefix]
  have hsR : phi (rightSuffix w) =
      Int.sign (phi (rightSuffix (rightSuffix w)) - phi (middleInfix w)) := by
    rw [phi_eq_sign_of_not_isOddConstWord hr_ne hoddR, middleInfix_def]
  exact hm_ne0 (three_val_three_step_mid_eq_zero (neg_one_le_phi _) (phi_le_one _)
    (neg_one_le_phi _) (phi_le_one _) (by rw [← hsL, ← hsR, hlr]) (by rwa [← hsL]))

private theorem phi_ne_zero_of_odd_aux : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    Odd w.length → phi w ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen hodd hphi
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hodd
    · cases a <;> simp at hphi
    · set v := a :: b :: u
      have hv_ge : 2 ≤ v.length := by simp [v]
      have hm0 : phi (middleInfix v) = 0 := phi_middleInfix_eq_zero hv_ge hphi
      have hm_odd : Odd (middleInfix v).length := by
        rw [length_middleInfix]
        rcases hodd with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        exact ⟨k - 1, by omega⟩
      exact ih (middleInfix v).length (by rw [length_middleInfix, ← hlen]; omega)
        (middleInfix v) rfl hm_odd hm0

/-- For every odd-length binary string `w`, `phi w ≠ 0`. -/
theorem phi_ne_zero_of_odd {w : List Bool} (hodd : Odd w.length) : phi w ≠ 0 :=
  phi_ne_zero_of_odd_aux w.length w rfl hodd

/-- Any binary string `w` with `phi w = 0` must have even length. -/
theorem even_length_of_phi_eq_zero {w : List Bool} (hphi : phi w = 0) : Even w.length := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  exact phi_ne_zero_of_odd hnot hphi

/-- If `2 ≤ w.length` and `phi (leftPrefix (leftPrefix w)) = phi (rightSuffix (rightSuffix w)) ≠ 0`,
then `phi (middleInfix w) ≠ 0`. -/
theorem phi_middleInfix_ne_zero {w : List Bool} (hw : 2 ≤ w.length)
    (hlr : phi (leftPrefix (leftPrefix w)) = phi (rightSuffix (rightSuffix w)))
    (hne : phi (leftPrefix (leftPrefix w)) ≠ 0) : phi (middleInfix w) ≠ 0 := by
  intro hm
  have hevM : Even (middleInfix w).length := even_length_of_phi_eq_zero hm
  rw [length_middleInfix] at hevM
  have hevW : Even w.length := by
    rcases hevM with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hll_pos : 0 < (leftPrefix (leftPrefix w)).length := by
    by_contra h0
    have hnil : leftPrefix (leftPrefix w) = [] := List.length_eq_zero_iff.1 (by omega)
    exact hne (by simp [hnil])
  rw [length_leftPrefix_leftPrefix] at hll_pos
  have hw4 : 4 ≤ w.length := by
    rcases hevW with ⟨k, hk⟩; omega
  have hLL_ne : leftPrefix (leftPrefix w) ≠ [] := by
    rw [← List.length_pos_iff, length_leftPrefix_leftPrefix]; omega
  have hM_ne : middleInfix w ≠ [] := by
    rw [← List.length_pos_iff, length_middleInfix]; omega
  have hRR_ne : rightSuffix (rightSuffix w) ≠ [] := by
    rw [← List.length_pos_iff, length_rightSuffix_rightSuffix]; omega
  have hnotLL : ¬IsOddConstWord (leftPrefix (leftPrefix w)) := by
    rw [isOddConstWord_iff, length_leftPrefix_leftPrefix]
    exact fun h ↦ (Nat.not_odd_iff_even.2 hevM) h.1
  have hnotRR : ¬IsOddConstWord (rightSuffix (rightSuffix w)) := by
    rw [isOddConstWord_iff, length_rightSuffix_rightSuffix]
    exact fun h ↦ (Nat.not_odd_iff_even.2 hevM) h.1
  have hlm_rm : phi (leftPrefix (middleInfix w)) = phi (rightSuffix (middleInfix w)) :=
    ((phi_eq_zero_iff hM_ne).1 hm).2
  have hsL : phi (leftPrefix (leftPrefix w)) =
      Int.sign (phi (leftPrefix (middleInfix w)) -
        phi (leftPrefix (leftPrefix (leftPrefix w)))) := by
    rw [phi_eq_sign_of_not_isOddConstWord hLL_ne hnotLL, rightSuffix_leftPrefix_leftPrefix]
  have hsR : phi (rightSuffix (rightSuffix w)) =
      Int.sign (phi (rightSuffix (rightSuffix (rightSuffix w))) -
        phi (leftPrefix (middleInfix w))) := by
    rw [phi_eq_sign_of_not_isOddConstWord hRR_ne hnotRR, leftPrefix_rightSuffix_rightSuffix,
      ← hlm_rm]
  have hlm0 : phi (leftPrefix (middleInfix w)) = 0 :=
    three_val_three_step_mid_eq_zero (neg_one_le_phi _) (phi_le_one _)
      (neg_one_le_phi _) (phi_le_one _) (by rw [← hsL, ← hsR, hlr]) (by rwa [← hsL])
  have hodd_lm : Odd (leftPrefix (middleInfix w)).length := by
    rw [length_leftPrefix, length_middleInfix]
    rcases hevM with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    exact ⟨k - 1, by omega⟩
  exact phi_ne_zero_of_odd hodd_lm hlm0

/-- When `2 ≤ w.length`, `leftPrefix w` is not an odd-length constant string, and
`phi (middleInfix w) = 0`, we have `phi (leftPrefix w) = -phi (leftPrefix (leftPrefix w))`. -/
theorem phi_leftPrefix_of_phi_middleInfix_eq_zero {w : List Bool} (hw : 2 ≤ w.length)
    (hnot : ¬IsOddConstWord (leftPrefix w)) (hm : phi (middleInfix w) = 0) :
    phi (leftPrefix w) = -phi (leftPrefix (leftPrefix w)) := by
  have hl_ne : leftPrefix w ≠ [] := by rw [← List.length_pos_iff, length_leftPrefix]; omega
  rw [phi_eq_sign_of_not_isOddConstWord hl_ne hnot, rightSuffix_leftPrefix, hm, zero_sub,
    int_sign_neg_self_of_mem_three (phi_mem_three_values _)]

/-- When `2 ≤ w.length`, `rightSuffix w` is not an odd-length constant string, and
`phi (middleInfix w) = 0`, we have `phi (rightSuffix w) = phi (rightSuffix (rightSuffix w))`. -/
theorem phi_rightSuffix_of_phi_middleInfix_eq_zero {w : List Bool} (hw : 2 ≤ w.length)
    (hnot : ¬IsOddConstWord (rightSuffix w)) (hm : phi (middleInfix w) = 0) :
    phi (rightSuffix w) = phi (rightSuffix (rightSuffix w)) := by
  have hr_ne : rightSuffix w ≠ [] := by rw [← List.length_pos_iff, length_rightSuffix]; omega
  rw [phi_eq_sign_of_not_isOddConstWord hr_ne hnot, ← middleInfix_def, hm, sub_zero,
    int_sign_self_of_mem_three (phi_mem_three_values _)]

/-- Predicate for almost-constant binary strings in
$\Lambda^{\ge 2} = \bigcup_{n \ge 1} \{\mathbf{0}^n \mathbf{1}, \mathbf{0} \mathbf{1}^n,
\mathbf{1} \mathbf{0}^n, \mathbf{1}^n \mathbf{0}\}$. -/
def IsAlmostConstWord (w : List Bool) : Prop :=
  ∃ n ≥ 1, w = allZero n ++ [true] ∨ w = false :: allOne n ∨
    w = true :: allZero n ∨ w = allOne n ++ [false]

/-- Definitional unfolding of `IsAlmostConstWord`. -/
theorem isAlmostConstWord_def (w : List Bool) :
    IsAlmostConstWord w =
      (∃ n ≥ 1, w = allZero n ++ [true] ∨ w = false :: allOne n ∨
        w = true :: allZero n ∨ w = allOne n ++ [false]) := rfl

theorem isAlmostConstWord_iff {w : List Bool} :
    IsAlmostConstWord w ↔
      ∃ n ≥ 1, w = allZero n ++ [true] ∨ w = false :: allOne n ∨
        w = true :: allZero n ∨ w = allOne n ++ [false] := Iff.rfl

/-- Characterization of `IsAlmostConstWord w` in terms of `w.length ≥ 2` and `n = w.length - 1`. -/
theorem isAlmostConstWord_iff_length {w : List Bool} :
    IsAlmostConstWord w ↔
      2 ≤ w.length ∧
        (w = allZero (w.length - 1) ++ [true] ∨ w = false :: allOne (w.length - 1) ∨
          w = true :: allZero (w.length - 1) ∨ w = allOne (w.length - 1) ++ [false]) := by
  rw [isAlmostConstWord_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl | rfl | rfl | rfl⟩
    · refine ⟨by simp; omega, Or.inl ?_⟩; simp
    · refine ⟨by simp; omega, Or.inr (Or.inl ?_)⟩; simp
    · refine ⟨by simp; omega, Or.inr (Or.inr (Or.inl ?_))⟩; simp
    · refine ⟨by simp; omega, Or.inr (Or.inr (Or.inr ?_))⟩; simp
  · rintro ⟨hw, h⟩
    exact ⟨w.length - 1, by omega, h⟩

/-- Computable `Decidable` instance for `IsAlmostConstWord`. -/
instance instDecidableIsAlmostConstWord (w : List Bool) : Decidable (IsAlmostConstWord w) :=
  decidable_of_iff' _ isAlmostConstWord_iff_length

/-- Characterization of `IsAlmostConstWord w` at fixed length `w.length = k + 1` (`1 ≤ k`). -/
theorem isAlmostConstWord_iff_of_length_eq {w : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hlen : w.length = k + 1) :
    IsAlmostConstWord w ↔
      w = allZero k ++ [true] ∨ w = false :: allOne k ∨
        w = true :: allZero k ∨ w = allOne k ++ [false] := by
  rw [isAlmostConstWord_iff_length, hlen, Nat.add_sub_cancel]
  exact and_iff_right (by omega)

@[simp] theorem not_isAlmostConstWord_nil : ¬IsAlmostConstWord [] := by
  rw [isAlmostConstWord_iff_length]; simp

@[simp] theorem not_isAlmostConstWord_singleton (a : Bool) : ¬IsAlmostConstWord [a] := by
  rw [isAlmostConstWord_iff_length]; simp

@[simp, grind =] theorem isAlmostConstWord_wordComp_iff {w : List Bool} :
    IsAlmostConstWord (wordComp w) ↔ IsAlmostConstWord w := by
  have imp : ∀ u : List Bool, IsAlmostConstWord u → IsAlmostConstWord (wordComp u) := by
    rintro u ⟨n, hn, rfl | rfl | rfl | rfl⟩
    · exact ⟨n, hn, Or.inr (Or.inr (Or.inr (by simp)))⟩
    · exact ⟨n, hn, Or.inr (Or.inr (Or.inl (by simp)))⟩
    · exact ⟨n, hn, Or.inr (Or.inl (by simp))⟩
    · exact ⟨n, hn, Or.inl (by simp)⟩
  exact ⟨fun h ↦ by simpa using imp _ h, imp w⟩

@[simp, grind =] theorem isAlmostConstWord_wordRev_iff {w : List Bool} :
    IsAlmostConstWord (wordRev w) ↔ IsAlmostConstWord w := by
  have imp : ∀ u : List Bool, IsAlmostConstWord u → IsAlmostConstWord (wordRev u) := by
    rintro u ⟨n, hn, rfl | rfl | rfl | rfl⟩
    · exact ⟨n, hn, Or.inr (Or.inr (Or.inl (by rw [wordRev_concat, wordRev_allZero])))⟩
    · exact ⟨n, hn, Or.inr (Or.inr (Or.inr (by rw [wordRev_cons, wordRev_allOne])))⟩
    · exact ⟨n, hn, Or.inl (by rw [wordRev_cons, wordRev_allZero])⟩
    · exact ⟨n, hn, Or.inr (Or.inl (by rw [wordRev_concat, wordRev_allOne]))⟩
  exact ⟨fun h ↦ by simpa using imp _ h, imp w⟩

/-- The set $\Lambda^{\ge 2} = \{w \mid \mathrm{IsAlmostConstWord}\; w\}$ of almost-constant binary
strings of length at least `2`. -/
def almostConstWords : Set (List Bool) := {w | IsAlmostConstWord w}

/-- Definitional unfolding of `almostConstWords`. -/
theorem almostConstWords_def : almostConstWords = {w | IsAlmostConstWord w} := rfl

@[simp, grind =] theorem mem_almostConstWords_iff {w : List Bool} :
    w ∈ almostConstWords ↔ IsAlmostConstWord w := Iff.rfl

/-- Characterization of `w ∈ almostConstWords` at fixed length `w.length = k + 1` (`1 ≤ k`). -/
theorem mem_almostConstWords_iff_of_length_eq {w : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hlen : w.length = k + 1) :
    w ∈ almostConstWords ↔
      w = allZero k ++ [true] ∨ w = false :: allOne k ∨
        w = true :: allZero k ∨ w = allOne k ++ [false] :=
  isAlmostConstWord_iff_of_length_eq hk hlen

/-- Every almost-constant binary string `w ∈ almostConstWords` satisfies `phi w ≠ 0`. -/
theorem phi_ne_zero_of_mem_almostConstWords {w : List Bool} (hw : w ∈ almostConstWords) :
    phi w ≠ 0 := by
  rcases hw with ⟨n, hn, rfl | rfl | rfl | rfl⟩
  · rw [phi_allZero_concat_true hn]; decide
  · rw [phi_false_cons_allOne hn]; exact pow_ne_zero _ (by decide)
  · rw [phi_true_cons_allZero hn]; exact pow_ne_zero _ (by decide)
  · rw [phi_allOne_concat_false hn]; decide

private theorem not_isOddConstWord_leftPrefix_of_not_const_not_almost {w : List Bool}
    (hw_ne : w ≠ []) (hnotConst : ¬IsConstWord w) (hnotAlmost : ¬IsAlmostConstWord w) :
    ¬IsOddConstWord (leftPrefix w) := by
  rw [isOddConstWord_iff, isConstWord_iff]
  rintro ⟨hoL, hl0 | hl1⟩
  · obtain ⟨n, hn⟩ : ∃ n, leftPrefix w = allZero n := ⟨(leftPrefix w).length, hl0⟩
    have hn1 : 1 ≤ n := by rw [hn, length_allZero] at hoL; exact Odd.pos hoL
    have hcat := eq_leftPrefix_append_getLast hw_ne
    rw [hn] at hcat
    cases hb : w.getLast hw_ne
    · rw [hb, allZero_concat] at hcat
      exact hnotConst (by rw [← hcat]; exact isConstWord_allZero (n + 1))
    · rw [hb] at hcat
      exact hnotAlmost ⟨n, hn1, Or.inl hcat.symm⟩
  · obtain ⟨n, hn⟩ : ∃ n, leftPrefix w = allOne n := ⟨(leftPrefix w).length, hl1⟩
    have hn1 : 1 ≤ n := by rw [hn, length_allOne] at hoL; exact Odd.pos hoL
    have hcat := eq_leftPrefix_append_getLast hw_ne
    rw [hn] at hcat
    cases hb : w.getLast hw_ne
    · rw [hb] at hcat
      exact hnotAlmost ⟨n, hn1, Or.inr (Or.inr (Or.inr hcat.symm))⟩
    · rw [hb, allOne_concat] at hcat
      exact hnotConst (by rw [← hcat]; exact isConstWord_allOne (n + 1))

/-- For any binary string `w` of length `2 ≤ w.length` with `phi (middleInfix w) = 0`, we have
`phi w ≠ 0` if and only if `w ∈ almostConstWords`. -/
theorem phi_ne_zero_iff_mem_almostConstWords {w : List Bool} (hw : 2 ≤ w.length)
    (hm : phi (middleInfix w) = 0) :
    phi w ≠ 0 ↔ w ∈ almostConstWords := by
  refine ⟨fun hphi ↦ ?_, phi_ne_zero_of_mem_almostConstWords⟩
  by_contra hnot
  rw [mem_almostConstWords_iff] at hnot
  have hevM : Even (middleInfix w).length := even_length_of_phi_eq_zero hm
  rw [length_middleInfix] at hevM
  have hevW : Even w.length := by
    rcases hevM with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hnotConst : ¬IsConstWord w := by
    rw [isConstWord_iff]
    rintro (hw0 | hw1)
    · obtain ⟨k, rfl⟩ : ∃ k, w = allZero k := ⟨w.length, hw0⟩
      rw [length_allZero] at hevW; exact hphi (phi_allZero_of_even hevW)
    · obtain ⟨k, rfl⟩ : ∃ k, w = allOne k := ⟨w.length, hw1⟩
      rw [length_allOne] at hevW; exact hphi (phi_allOne_of_even hevW)
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnotL : ¬IsOddConstWord (leftPrefix w) :=
    not_isOddConstWord_leftPrefix_of_not_const_not_almost hw_ne hnotConst hnot
  have hnotR : ¬IsOddConstWord (rightSuffix w) := by
    rw [← isOddConstWord_wordRev_iff, ← leftPrefix_wordRev]
    exact not_isOddConstWord_leftPrefix_of_not_const_not_almost
      (by simp [hw_ne]) (by simpa using hnotConst) (by simpa using hnot)
  have hl_eq : phi (leftPrefix w) = -phi (leftPrefix (leftPrefix w)) :=
    phi_leftPrefix_of_phi_middleInfix_eq_zero hw hnotL hm
  have hr_eq : phi (rightSuffix w) = phi (rightSuffix (rightSuffix w)) :=
    phi_rightSuffix_of_phi_middleInfix_eq_zero hw hnotR hm
  have hoddL : Odd (leftPrefix w).length := by
    rw [length_leftPrefix]; rcases hevW with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    exact ⟨k - 1, by omega⟩
  have hoddR : Odd (rightSuffix w).length := by
    rw [length_rightSuffix]; rw [length_leftPrefix] at hoddL; exact hoddL
  have hl_ne0 : phi (leftPrefix w) ≠ 0 := phi_ne_zero_of_odd hoddL
  have hr_ne0 : phi (rightSuffix w) ≠ 0 := phi_ne_zero_of_odd hoddR
  have hLL_ne0 : phi (leftPrefix (leftPrefix w)) ≠ 0 := by omega
  have hLL_ne_RR : phi (leftPrefix (leftPrefix w)) ≠ phi (rightSuffix (rightSuffix w)) :=
    fun heq ↦ phi_middleInfix_ne_zero hw heq hLL_ne0 hm
  have hl_eq_hr : phi (leftPrefix w) = phi (rightSuffix w) := by
    rcases phi_eq_neg_one_or_one_of_ne_zero hLL_ne0 with h1 | h1 <;>
      rcases phi_eq_neg_one_or_one_of_ne_zero (hr_eq ▸ hr_ne0) with h2 | h2 <;>
      omega
  have hnotW : ¬IsOddConstWord w := fun h ↦
    (Nat.not_odd_iff_even.2 hevW) (isOddConstWord_iff.1 h).1
  exact hphi ((phi_eq_zero_iff hw_ne).2 ⟨hnotW, hl_eq_hr⟩)

end Papers.arxiv_2411_00562
