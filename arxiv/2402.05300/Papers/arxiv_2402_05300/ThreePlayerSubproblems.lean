module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.Formulation

/-!
# Subproblems and Worst-Case Utility for the Three-Player Singleton Game ($m = 3, r = 1$)

Formalization of the worst-case opponent assignment analysis and auxiliary linear programs (P1-1)
and (P1-2) in Section III-B (including Subsections III-B.1 and III-B.2, `main.tex:506-1123`) of
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.assignSame`, `Papers.arxiv_2402_05300.assignPair`,
  `Papers.arxiv_2402_05300.mem_actionSet_two_one_iff`,
  `Papers.arxiv_2402_05300.worstCaseUtility_three_one_of_gt`,
  `Papers.arxiv_2402_05300.worstCaseUtility_three_one_of_le`,
  `Papers.arxiv_2402_05300.worstCaseUtility_three_one_eq_ite`:
  canonical two-opponent assignments in $\mathcal{J}_2$, classification of $\mathcal{J}_2$, and
  closed-form worst-case expected utility $f^{\mathrm{worst}}(\vec{p})$ for $m = 3, r = 1$.
- `Papers.arxiv_2402_05300.seqUDenom`, `Papers.arxiv_2402_05300.seqU`,
  `Papers.arxiv_2402_05300.seqVDenom`, `Papers.arxiv_2402_05300.seqV`,
  `Papers.arxiv_2402_05300.argmaxU`, `Papers.arxiv_2402_05300.argmaxUFromTwo`,
  `Papers.arxiv_2402_05300.argmaxV`:
  leading harmonic sequences $U_i$ and $V_i$ and canonical least-index maximizers $u$ and $v$.
- `Papers.arxiv_2402_05300.f1Obj`, `Papers.arxiv_2402_05300.p21FeasibleSet`,
  `Papers.arxiv_2402_05300.p21Opt`, `Papers.arxiv_2402_05300.p21Mu`,
  `Papers.arxiv_2402_05300.p21Mu_nonneg`, `Papers.arxiv_2402_05300.p21Mu_lagrangian_coeff`,
  `Papers.arxiv_2402_05300.p21Mu_tail_le`, `Papers.arxiv_2402_05300.isMaxOn_p21Opt`:
  subproblem (P2-1), Lagrange multipliers $\vec{\mu}$, and optimality of $\vec{p}^*$ for (P2-1).
- `Papers.arxiv_2402_05300.f2Obj`, `Papers.arxiv_2402_05300.p22FeasibleSet`,
  `Papers.arxiv_2402_05300.p22OptCase1`, `Papers.arxiv_2402_05300.p22MuCase1`,
  `Papers.arxiv_2402_05300.p22MuCase1_nonneg`,
  `Papers.arxiv_2402_05300.p22MuCase1_lagrangian_coeff`,
  `Papers.arxiv_2402_05300.p22MuCase1_tail_le`,
  `Papers.arxiv_2402_05300.isMaxOn_p22OptCase1`,
  `Papers.arxiv_2402_05300.p22OptCase2`, `Papers.arxiv_2402_05300.p22MuCase2`,
  `Papers.arxiv_2402_05300.p22MuCase2_nonneg`,
  `Papers.arxiv_2402_05300.p22MuCase2_lagrangian_coeff`,
  `Papers.arxiv_2402_05300.p22MuCase2_tail_le`,
  `Papers.arxiv_2402_05300.isMaxOn_p22OptCase2`:
  subproblem (P2-2), Lagrange multiplier identities in both cases, and optimality for (P2-2).

## Source correspondence

- Section III-B, Lemma 5 (`\label{lemma:worst_case}`,
  `main.tex:524-564`), eqs.,,: `assignSame`, `assignPair`, `mem_actionSet_two_one_iff`,
  `worstCaseUtility_three_one_of_gt`, `worstCaseUtility_three_one_of_le`,
  `worstCaseUtility_three_one_eq_ite`.
- Section III-B.1 (`\label{sec:solving_P2_1}`, `main.tex:782-882`), Lemma 7, Lemma 8: `seqU`,
  `seqV`,
  `f1Obj`, `p21FeasibleSet`, `p21Opt`, `p21Mu`, `p21Mu_nonneg`, `p21Mu_lagrangian_coeff`,
  `p21Mu_tail_le`, `isMaxOn_p21Opt`.
- Section III-B.2 (`\label{sec:solving_P2_2}`, `main.tex:884-1121`), Lemma 9, Lemma 10, Lemma
  11, Lemma 12: `f2Obj`,
  `p22FeasibleSet`,
  `p22OptCase1`, `p22MuCase1`, `p22MuCase1_nonneg`, `p22MuCase1_lagrangian_coeff`,
  `p22MuCase1_tail_le`, `isMaxOn_p22OptCase1`, `p22OptCase2`, `p22MuCase2`, `p22MuCase2_nonneg`,
  `p22MuCase2_lagrangian_coeff`, `p22MuCase2_tail_le`, `isMaxOn_p22OptCase2`.

## Source notes

None.
-/

public section

open Set

namespace Papers.arxiv_2402_05300

/-! ### Opponent Assignments in $\mathcal{J}_2$ and Worst-Case Expected Utility -/

/-- Opponent count assignment placing both opponents on a single resource $a$:
$x_k = 2$ if $k = a$ and $0$ otherwise. -/
def assignSame {n : ℕ} (a : Fin n) : Fin n → ℕ := fun k ↦ if k = a then 2 else 0
theorem assignSame_def {n : ℕ} (a : Fin n) :
    assignSame a = fun k ↦ if k = a then 2 else 0 := by rfl
@[simp, grind =] theorem assignSame_apply {n : ℕ} (a k : Fin n) :
    assignSame a k = if k = a then 2 else 0 := by rfl

/-- Opponent count assignment placing one opponent on resource $a$ and one on resource $b$:
$x_k = 1$ if $k \in \{a, b\}$ and $0$ otherwise. -/
def assignPair {n : ℕ} (a b : Fin n) : Fin n → ℕ := fun k ↦ if k = a ∨ k = b then 1 else 0
theorem assignPair_def {n : ℕ} (a b : Fin n) :
    assignPair a b = fun k ↦ if k = a ∨ k = b then 1 else 0 := by rfl
@[simp, grind =] theorem assignPair_apply {n : ℕ} (a b k : Fin n) :
    assignPair a b k = if k = a ∨ k = b then 1 else 0 := by rfl

/-- Symmetry of `assignPair` in its two resource arguments. -/
theorem assignPair_comm {n : ℕ} (a b : Fin n) : assignPair a b = assignPair b a := by
  ext k; simp [assignPair_apply, or_comm]

/-- Decomposition of `assignPair a b` into two disjoint indicator terms when $a \neq b$. -/
theorem assignPair_eq_add_ite {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : Fin n) :
    assignPair a b k = (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
  simp only [assignPair_apply]
  by_cases hka : k = a
  · subst hka; simp [hab]
  · by_cases hkb : k = b
    · subst hkb; simp [hab.symm]
    · simp [hka, hkb]

/-- Placing both opponents on resource $a$ yields a valid count vector in $\mathcal{J}_2$. -/
theorem assignSame_mem_actionSet {n : ℕ} (a : Fin n) :
    assignSame a ∈ actionSet n 2 1 := by
  rw [mem_actionSet_iff]
  exact ⟨fun j ↦ by simp only [assignSame_apply]; split_ifs <;> omega, by simp [assignSame_apply]⟩

/-- Placing two opponents on distinct resources $a \neq b$ yields a valid count vector in
$\mathcal{J}_2$. -/
theorem assignPair_mem_actionSet {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    assignPair a b ∈ actionSet n 2 1 := by
  rw [mem_actionSet_iff]
  refine ⟨fun j ↦ by simp only [assignPair_apply]; split_ifs <;> omega, ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ assignPair_eq_add_ite hab j, Finset.sum_add_distrib]
  simp

private theorem mem_actionSet_one_one_iff {n : ℕ} {y : Fin n → ℕ} :
    y ∈ actionSet n 1 1 ↔ ∃ a : Fin n, y = fun k ↦ if k = a then 1 else 0 := by
  rw [mem_actionSet_iff]
  constructor
  · rintro ⟨hy_le, hy_sum⟩
    have hne : ∃ a ∈ (Finset.univ : Finset (Fin n)), y a ≠ 0 := by
      by_contra hzero; push Not at hzero
      have := Finset.sum_eq_zero hzero; omega
    obtain ⟨a, _, ha_ne⟩ := hne
    have hya : y a = 1 := by have := hy_le a; omega
    refine ⟨a, funext fun k ↦ ?_⟩
    by_cases hka : k = a
    · subst hka; simp [hya]
    · simp only [hka, ↓reduceIte]
      have hsum_er := Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)
      have h_er_zero : ∑ j ∈ Finset.univ.erase a, y j = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h_er_zero k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)
  · rintro ⟨a, rfl⟩
    exact ⟨fun j ↦ by dsimp only; split_ifs <;> omega, by simp⟩

/-- Classification of $\mathcal{J}_2 = \mathrm{actionSet}(n, 2, 1)$: every two-opponent count vector
either places both opponents on a single resource $a$ (`assignSame a`) or places them on two
distinct resources $a \neq b$ (`assignPair a b`). -/
theorem mem_actionSet_two_one_iff {n : ℕ} {x : Fin n → ℕ} :
    x ∈ actionSet n 2 1 ↔
      (∃ a : Fin n, x = assignSame a) ∨ (∃ a b : Fin n, a ≠ b ∧ x = assignPair a b) := by
  constructor
  · intro hx
    rw [← sumActionSet_eq_actionSet_all n 2 1, mem_sumActionSet_iff] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨a, ha⟩ := mem_actionSet_one_one_iff.mp (hα 0)
    obtain ⟨b, hb⟩ := mem_actionSet_one_one_iff.mp (hα 1)
    by_cases hab : a = b
    · subst hab; left; refine ⟨a, funext fun k ↦ ?_⟩
      rw [Finset.sum_apply, Fin.sum_univ_two, ha, hb, assignSame_apply]; dsimp only
      split_ifs <;> omega
    · right; refine ⟨a, b, hab, funext fun k ↦ ?_⟩
      rw [Finset.sum_apply, Fin.sum_univ_two, ha, hb, assignPair_eq_add_ite hab]
  · rintro (⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact assignSame_mem_actionSet a
    · exact assignPair_mem_actionSet hab

/-- Expected utility under `assignSame a`:
$f(\vec{p}, \vec{x}) = \sum_{k=1}^n E_k p_k - \frac{2}{3} E_a p_a$. -/
theorem expectedUtility_assignSame {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (a : Fin n) :
    expectedUtility E p (assignSame a) =
      (∑ k : Fin n, E k * p k) - (2 / 3 : ℝ) * (E a * p a) := by
  rw [expectedUtility_def]
  have hterm : ∀ k : Fin n, E k * p k / (1 + (assignSame a k : ℝ)) =
      E k * p k - (if k = a then (2 / 3 : ℝ) * (E a * p a) else 0) := fun k ↦ by
    simp only [assignSame_apply]; split_ifs with hka
    · subst hka; push_cast; ring
    · push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]; simp

/-- Expected utility under `assignPair a b` for $a \neq b$:
$f(\vec{p}, \vec{x}) = \sum_{k=1}^n E_k p_k - \frac{1}{2} E_a p_a - \frac{1}{2} E_b p_b$. -/
theorem expectedUtility_assignPair {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    {a b : Fin n} (hab : a ≠ b) :
    expectedUtility E p (assignPair a b) =
      (∑ k : Fin n, E k * p k) - (1 / 2 : ℝ) * (E a * p a) - (1 / 2 : ℝ) * (E b * p b) := by
  rw [expectedUtility_def]
  have hterm : ∀ k : Fin n, E k * p k / (1 + (assignPair a b k : ℝ)) =
      E k * p k - (if k = a then (1 / 2 : ℝ) * (E a * p a) else 0) -
        (if k = b then (1 / 2 : ℝ) * (E b * p b) else 0) := fun k ↦ by
    simp only [assignPair_apply]
    by_cases hka : k = a
    · subst hka; simp only [true_or, ↓reduceIte, hab, Nat.cast_one]; ring
    · by_cases hkb : k = b
      · subst hkb; simp only [or_true, ↓reduceIte, hka, Nat.cast_one]; ring
      · simp only [hka, hkb, or_self, ↓reduceIte, Nat.cast_zero]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp

/-- Existence of top two distinct indices $a \neq b$ maximizing $E_k p_k$ when $n \ge 2$. -/
theorem exists_top_two_indices {n : ℕ} (hn : 2 ≤ n) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ a b : Fin n, a ≠ b ∧ (∀ k : Fin n, E k * p k ≤ E a * p a) ∧
      (∀ k : Fin n, k ≠ a → E k * p k ≤ E b * p b) := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun k ↦ E k * p k) huniv_ne
  have her_card : 0 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨b, hb_mem, hb⟩ :=
    Finset.exists_max_image (Finset.univ.erase a) (fun k ↦ E k * p k) (Finset.card_pos.mp her_card)
  exact ⟨a, b, (Finset.ne_of_mem_erase hb_mem).symm, fun k ↦ ha k (Finset.mem_univ k),
    fun k hka ↦ hb k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)⟩

private theorem expectedUtility_ge_min_assignSame_assignPair {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (ha : ∀ k : Fin n, E k * p k ≤ E a * p a) (hb : ∀ k : Fin n, k ≠ a → E k * p k ≤ E b * p b)
    {x : Fin n → ℕ} (hx : x ∈ actionSet n 2 1) :
    min (expectedUtility E p (assignSame a)) (expectedUtility E p (assignPair a b)) ≤
      expectedUtility E p x := by
  rcases mem_actionSet_two_one_iff.mp hx with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · refine (min_le_left _ _).trans ?_
    rw [expectedUtility_assignSame, expectedUtility_assignSame]; linarith [ha i]
  · refine (min_le_right _ _).trans ?_
    rw [expectedUtility_assignPair E p hab, expectedUtility_assignPair E p hij]
    have hsum_le : E i * p i + E j * p j ≤ E a * p a + E b * p b := by
      by_cases hia : i = a
      · subst hia; linarith [hb j hij.symm]
      · by_cases hja : j = a
        · subst hja; linarith [hb i hia]
        · linarith [hb i hia, hb j hja, ha b]
    linarith

/-- When $E_a p_a \ge 3 E_b p_b$ for top two maximizing resources $a \neq b$, `assignSame a`
minimizes $f(\vec{p}, \vec{x})$ over $\vec{x} \in \mathcal{J}_2$ and
$f^{\mathrm{worst}}(\vec{p}) = \sum_{k=1}^n E_k p_k - \frac{2}{3} E_a p_a$. -/
theorem worstCaseUtility_three_one_of_gt {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (ha : ∀ k : Fin n, E k * p k ≤ E a * p a) (hb : ∀ k : Fin n, k ≠ a → E k * p k ≤ E b * p b)
    (hgt : 3 * (E b * p b) ≤ E a * p a) :
    (∀ x ∈ actionSet n 2 1, expectedUtility E p (assignSame a) ≤ expectedUtility E p x) ∧
    worstCaseUtility 3 1 E p = expectedUtility E p (assignSame a) ∧
    worstCaseUtility 3 1 E p = (∑ k : Fin n, E k * p k) - (2 / 3 : ℝ) * (E a * p a) := by
  have hle_pair : expectedUtility E p (assignSame a) ≤ expectedUtility E p (assignPair a b) := by
    rw [expectedUtility_assignSame, expectedUtility_assignPair E p hab]; linarith
  have hmin : ∀ x ∈ actionSet n 2 1,
      expectedUtility E p (assignSame a) ≤ expectedUtility E p x := fun x hx ↦ by
    have := expectedUtility_ge_min_assignSame_assignPair E p hab ha hb hx
    rwa [min_eq_left hle_pair] at this
  have hw : worstCaseUtility 3 1 E p = expectedUtility E p (assignSame a) :=
    le_antisymm (worstCaseUtility_le_expectedUtility E p (assignSame_mem_actionSet a))
      ((le_worstCaseUtility_iff (by decide) (Nat.succ_le_of_lt a.pos) E p _).mpr hmin)
  exact ⟨hmin, hw, hw.trans (expectedUtility_assignSame E p a)⟩

/-- When $E_a p_a \le 3 E_b p_b$ for top two maximizing resources $a \neq b$, `assignPair a b`
minimizes $f(\vec{p}, \vec{x})$ over $\vec{x} \in \mathcal{J}_2$ and
$f^{\mathrm{worst}}(\vec{p}) = \sum_{k=1}^n E_k p_k - \frac{1}{2} E_a p_a - \frac{1}{2} E_b p_b$. -/
theorem worstCaseUtility_three_one_of_le {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (ha : ∀ k : Fin n, E k * p k ≤ E a * p a) (hb : ∀ k : Fin n, k ≠ a → E k * p k ≤ E b * p b)
    (hle : E a * p a ≤ 3 * (E b * p b)) :
    (∀ x ∈ actionSet n 2 1, expectedUtility E p (assignPair a b) ≤ expectedUtility E p x) ∧
    worstCaseUtility 3 1 E p = expectedUtility E p (assignPair a b) ∧
    worstCaseUtility 3 1 E p =
      (∑ k : Fin n, E k * p k) - (1 / 2 : ℝ) * (E a * p a) - (1 / 2 : ℝ) * (E b * p b) := by
  have hle_same : expectedUtility E p (assignPair a b) ≤ expectedUtility E p (assignSame a) := by
    rw [expectedUtility_assignSame, expectedUtility_assignPair E p hab]; linarith
  have hmin : ∀ x ∈ actionSet n 2 1,
      expectedUtility E p (assignPair a b) ≤ expectedUtility E p x := fun x hx ↦ by
    have := expectedUtility_ge_min_assignSame_assignPair E p hab ha hb hx
    rwa [min_eq_right hle_same] at this
  have hw : worstCaseUtility 3 1 E p = expectedUtility E p (assignPair a b) :=
    le_antisymm (worstCaseUtility_le_expectedUtility E p (assignPair_mem_actionSet hab))
      ((le_worstCaseUtility_iff (by decide) (Nat.succ_le_of_lt a.pos) E p _).mpr hmin)
  exact ⟨hmin, hw, hw.trans (expectedUtility_assignPair E p hab)⟩

/-- Piecewise closed-form expression for $f^{\mathrm{worst}}(\vec{p})$ when $m = 3, r = 1$ in
terms of the largest and second-largest values $\Gamma_1 = E_a p_a$ and $\Gamma_2 = E_b p_b$. -/
theorem worstCaseUtility_three_one_eq_ite {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (ha : ∀ k : Fin n, E k * p k ≤ E a * p a)
    (hb : ∀ k : Fin n, k ≠ a → E k * p k ≤ E b * p b) :
    worstCaseUtility 3 1 E p =
      if 3 * (E b * p b) < E a * p a then
        (∑ k : Fin n, E k * p k) - (2 / 3 : ℝ) * (E a * p a)
      else
        (∑ k : Fin n, E k * p k) - (1 / 2 : ℝ) * (E a * p a) - (1 / 2 : ℝ) * (E b * p b) := by
  split_ifs with hgt
  · exact (worstCaseUtility_three_one_of_gt E p hab ha hb hgt.le).2.2
  · exact (worstCaseUtility_three_one_of_le E p hab ha hb (not_lt.mp hgt)).2.2

/-! ### Sequences $U_i$ and $V_i$ and Canonical Tie-Breaking Argmax Indices -/

/-- Weighted harmonic prefix denominator $\frac{3}{F_1} + \sum_{k=2}^i \frac{1}{F_k}$ of $U_i$,
indexed 0-based by `i : Fin n` (corresponding to 1-based index $i + 1 \in \{1, \dots, n\}$). -/
noncomputable def seqUDenom {n : ℕ} (F : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ i, (if k.1 = 0 then (3 : ℝ) else 1) / F k
theorem seqUDenom_def {n : ℕ} (F : Fin n → ℝ) (i : Fin n) :
    seqUDenom F i = ∑ k : Fin n with k ≤ i, (if k.1 = 0 then (3 : ℝ) else 1) / F k := by rfl

/-- Sequence $U_i = \frac{i}{\frac{3}{F_1} + \sum_{k=2}^i \frac{1}{F_k}}$, indexed 0-based by
`i : Fin n` (with numerator $i.1 + 1$). -/
noncomputable def seqU {n : ℕ} (F : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((i.1 + 1 : ℕ) : ℝ) / seqUDenom F i
theorem seqU_def {n : ℕ} (F : Fin n → ℝ) (i : Fin n) :
    seqU F i = ((i.1 + 1 : ℕ) : ℝ) / seqUDenom F i := by rfl

/-- Harmonic prefix denominator $\sum_{k=1}^i \frac{1}{F_k}$ of $V_i$, indexed 0-based by
`i : Fin n` (corresponding to 1-based index $i + 1 \in \{1, \dots, n\}$). -/
noncomputable def seqVDenom {n : ℕ} (F : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ i, 1 / F k
theorem seqVDenom_def {n : ℕ} (F : Fin n → ℝ) (i : Fin n) :
    seqVDenom F i = ∑ k : Fin n with k ≤ i, 1 / F k := by rfl

/-- Sequence $V_i = \frac{i - 1}{\sum_{k=1}^i \frac{1}{F_k}}$, indexed 0-based by `i : Fin n`
(with numerator $i.1 = (i + 1) - 1$). -/
noncomputable def seqV {n : ℕ} (F : Fin n → ℝ) (i : Fin n) : ℝ :=
  (i.1 : ℝ) / seqVDenom F i
theorem seqV_def {n : ℕ} (F : Fin n → ℝ) (i : Fin n) :
    seqV F i = (i.1 : ℝ) / seqVDenom F i := by rfl

private theorem sum_filter_le_split_zero {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n with k ≤ i, g k) =
      g ⟨0, hn⟩ + ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ i, g k := by
  have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
    Fin.le_def]
  omega

private theorem sum_filter_le_split_two {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ)
    {w : Fin n} (hw1 : 1 ≤ w.1) :
    (∑ k : Fin n with k ≤ w, g k) =
      g ⟨0, by omega⟩ + g ⟨1, hn⟩ + ∑ k : Fin n with 2 ≤ k.1 ∧ k ≤ w, g k := by
  rw [sum_filter_le_split_zero (by omega) g w]
  have hmem1 : (⟨1, hn⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k ≤ w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Fin.le_def.mpr hw1⟩
  rw [← Finset.add_sum_erase _ _ hmem1, ← add_assoc]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
    Fin.le_def]
  omega

/-- Separation of the $k = 0$ term in `seqUDenom`. -/
theorem seqUDenom_eq {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (i : Fin n) :
    seqUDenom F i = 3 / F ⟨0, hn⟩ + ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ i, 1 / F k := by
  rw [seqUDenom_def, sum_filter_le_split_zero hn _ i]
  simp only [↓reduceIte, add_right_inj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k.1 ≠ 0 := by have := (Finset.mem_filter.mp hk).2.1; omega
  simp [hk0]

/-- Relation $\mathrm{seqUDenom}(F, i) = \frac{2}{F_1} + \mathrm{seqVDenom}(F, i)$. -/
theorem seqUDenom_eq_add_seqVDenom {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (i : Fin n) :
    seqUDenom F i = 2 / F ⟨0, hn⟩ + seqVDenom F i := by
  rw [seqUDenom_eq hn, seqVDenom_def, sum_filter_le_split_zero hn _ i]; ring

/-- Positivity of `seqVDenom` when all rewards are positive. -/
theorem seqVDenom_pos {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (i : Fin n) :
    0 < seqVDenom F i := by
  rw [seqVDenom_def]
  exact Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (hF k))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Positivity of `seqUDenom` when all rewards are positive. -/
theorem seqUDenom_pos {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (i : Fin n) :
    0 < seqUDenom F i := by
  rw [seqUDenom_eq_add_seqVDenom i.pos]
  exact add_pos (div_pos zero_lt_two (hF _)) (seqVDenom_pos hF i)

/-- Positivity of `seqU` when all rewards are positive. -/
theorem seqU_pos {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (i : Fin n) : 0 < seqU F i := by
  rw [seqU_def]; exact div_pos (by positivity) (seqUDenom_pos hF i)

/-- Nonnegativity of `seqV` when all rewards are positive. -/
theorem seqV_nonneg {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (i : Fin n) : 0 ≤ seqV F i := by
  rw [seqV_def]; exact div_nonneg (Nat.cast_nonneg i.1) (seqVDenom_pos hF i).le

/-- Strict positivity of `seqV` for indices $i \ge 1$ when all rewards are positive. -/
theorem seqV_pos {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) {i : Fin n} (hi : 1 ≤ i.1) :
    0 < seqV F i := by
  rw [seqV_def]; exact div_pos (Nat.cast_pos.mpr hi) (seqVDenom_pos hF i)

private theorem filter_le_step {n : ℕ} {i i' : Fin n} (hstep : i'.1 = i.1 + 1) :
    Finset.univ.filter (fun k : Fin n ↦ k ≤ i') =
      insert i' (Finset.univ.filter (fun k : Fin n ↦ k ≤ i)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
    Fin.ext_iff]
  omega

private theorem not_mem_filter_le_of_step {n : ℕ} {i i' : Fin n} (hstep : i'.1 = i.1 + 1) :
    i' ∉ Finset.univ.filter (fun k : Fin n ↦ k ≤ i) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

/-- One-step recurrence $\mathrm{seqVDenom}(F, i + 1) = \mathrm{seqVDenom}(F, i) + 1 / F_{i+1}$. -/
theorem seqVDenom_step {n : ℕ} (F : Fin n → ℝ) {i i' : Fin n} (hstep : i'.1 = i.1 + 1) :
    seqVDenom F i' = seqVDenom F i + 1 / F i' := by
  rw [seqVDenom_def, seqVDenom_def, filter_le_step hstep,
    Finset.sum_insert (not_mem_filter_le_of_step hstep), add_comm]

/-- One-step recurrence $\mathrm{seqUDenom}(F, i + 1) = \mathrm{seqUDenom}(F, i) + 1 / F_{i+1}$. -/
theorem seqUDenom_step {n : ℕ} (F : Fin n → ℝ) {i i' : Fin n} (hstep : i'.1 = i.1 + 1) :
    seqUDenom F i' = seqUDenom F i + 1 / F i' := by
  rw [seqUDenom_eq_add_seqVDenom i.pos, seqUDenom_eq_add_seqVDenom i.pos,
    seqVDenom_step F hstep, add_assoc]

private theorem div_le_of_step_prev {a D D' F : ℝ} (hD' : 0 < D') (hD : 0 < D) (hF : 0 < F)
    (hstep : D = D' + 1 / F) (hle : a / D' ≤ (a + 1) / D) :
    (a + 1) / D ≤ F := by
  rw [div_le_div_iff₀ hD' hD] at hle
  have h1 : (a + 1) * (1 / F) ≤ D := by
    have : D' = D - 1 / F := by linarith
    rw [this] at hle; linarith
  rw [div_le_iff₀ hD]
  have h2 := mul_le_mul_of_nonneg_right h1 hF.le
  rw [mul_assoc, one_div_mul_cancel hF.ne', mul_one] at h2; linarith

private theorem le_div_of_step_next {a D D' F : ℝ} (hD : 0 < D) (hD' : 0 < D') (hF : 0 < F)
    (hstep : D' = D + 1 / F) (hle : (a + 1) / D' ≤ a / D) :
    F ≤ a / D := by
  rw [div_le_div_iff₀ hD' hD] at hle
  have h1 : D ≤ a * (1 / F) := by rw [hstep] at hle; linarith
  rw [le_div_iff₀ hD]
  have h2 := mul_le_mul_of_nonneg_right h1 hF.le
  rw [mul_assoc, one_div_mul_cancel hF.ne', mul_one] at h2; linarith

/-- Nonemptiness of the subset of `s` achieving the maximum value `s.sup' hs g`. -/
theorem exists_mem_eq_sup'_nonempty {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (g : Fin n → ℝ) :
    (s.filter (fun i ↦ g i = s.sup' hs g)).Nonempty := by
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_sup' hs g
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi.symm⟩⟩

/-- Least-index maximizer of a real-valued function $g$ over a nonempty finite set
$s \subseteq \mathrm{Fin}(n)$. -/
noncomputable def leastArgmaxOn {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (g : Fin n → ℝ) : Fin n :=
  (s.filter (fun i ↦ g i = s.sup' hs g)).min' (exists_mem_eq_sup'_nonempty s hs g)

/-- The least-index maximizer over `s` belongs to `s`. -/
theorem leastArgmaxOn_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (g : Fin n → ℝ) :
    leastArgmaxOn s hs g ∈ s :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (s.filter (fun i ↦ g i = s.sup' hs g))
      (exists_mem_eq_sup'_nonempty s hs g))).1

/-- The function value at `leastArgmaxOn s hs g` equals the supremum `s.sup' hs g`. -/
theorem apply_leastArgmaxOn {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (g : Fin n → ℝ) :
    g (leastArgmaxOn s hs g) = s.sup' hs g :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (s.filter (fun i ↦ g i = s.sup' hs g))
      (exists_mem_eq_sup'_nonempty s hs g))).2

/-- Every element of `s` has value at most `g (leastArgmaxOn s hs g)`. -/
theorem le_leastArgmaxOn {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (g : Fin n → ℝ)
    {j : Fin n} (hj : j ∈ s) :
    g j ≤ g (leastArgmaxOn s hs g) := by
  rw [apply_leastArgmaxOn s hs g]; exact Finset.le_sup' g hj

/-- Tie-breaking minimality: `leastArgmaxOn s hs g` is at most any index in `s` attaining a value
at least as large. -/
theorem leastArgmaxOn_le_of_ge {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (g : Fin n → ℝ)
    {j : Fin n} (hj : j ∈ s) (hge : g (leastArgmaxOn s hs g) ≤ g j) :
    leastArgmaxOn s hs g ≤ j := by
  have hj_eq : g j = s.sup' hs g :=
    le_antisymm (Finset.le_sup' g hj) ((apply_leastArgmaxOn s hs g) ▸ hge)
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, hj_eq⟩)

/-- Canonical least-index maximizer $u = \arg\max_{1 \le i \le n} U_i$ over all resources. -/
noncomputable def argmaxU {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) : Fin n :=
  leastArgmaxOn Finset.univ
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (seqU F)

/-- Maximality of `argmaxU` over all indices in `Fin n`. -/
theorem seqU_le_argmaxU {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (j : Fin n) :
    seqU F j ≤ seqU F (argmaxU hn F) :=
  le_leastArgmaxOn _ _ (seqU F) (Finset.mem_univ j)

/-- Least-index property of `argmaxU` among maximizers of `seqU`. -/
theorem argmaxU_le_of_ge {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) {j : Fin n}
    (hge : seqU F (argmaxU hn F) ≤ seqU F j) :
    argmaxU hn F ≤ j :=
  leastArgmaxOn_le_of_ge _ _ (seqU F) (Finset.mem_univ j) hge

/-- Nonemptiness of the index subset $\{i \in \mathrm{Fin}(n) \mid 1 \le i.1\}$ when $n \ge 2$. -/
theorem filter_one_le_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.1)).Nonempty :=
  ⟨⟨1, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

/-- Canonical least-index maximizer $u = \arg\max_{2 \le i \le n} U_i$ over indices $i.1 \ge 1$. -/
noncomputable def argmaxUFromTwo {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) : Fin n :=
  leastArgmaxOn (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.1))
    (filter_one_le_nonempty hn) (seqU F)

/-- Lower bound $1 \le (\mathrm{argmaxUFromTwo}\; F).1$. -/
theorem one_le_argmaxUFromTwo {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) :
    1 ≤ (argmaxUFromTwo hn F).1 :=
  (Finset.mem_filter.mp
    (leastArgmaxOn_mem (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.1))
      (filter_one_le_nonempty hn) (seqU F))).2

/-- Maximality of `argmaxUFromTwo` over all indices $j$ with $1 \le j.1$. -/
theorem seqU_le_argmaxUFromTwo {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) {j : Fin n} (hj : 1 ≤ j.1) :
    seqU F j ≤ seqU F (argmaxUFromTwo hn F) :=
  le_leastArgmaxOn _ _ (seqU F) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Canonical least-index maximizer $v = \arg\max_{2 \le i \le n} V_i$ over indices $i.1 \ge 1$. -/
noncomputable def argmaxV {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) : Fin n :=
  leastArgmaxOn (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.1))
    (filter_one_le_nonempty hn) (seqV F)

/-- Lower bound $1 \le (\mathrm{argmaxV}\; F).1$. -/
theorem one_le_argmaxV {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) :
    1 ≤ (argmaxV hn F).1 :=
  (Finset.mem_filter.mp
    (leastArgmaxOn_mem (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.1))
      (filter_one_le_nonempty hn) (seqV F))).2

/-- Maximality of `argmaxV` over all indices $j$ with $1 \le j.1$. -/
theorem seqV_le_argmaxV {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) {j : Fin n} (hj : 1 ≤ j.1) :
    seqV F j ≤ seqV F (argmaxV hn F) :=
  le_leastArgmaxOn _ _ (seqV F) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Least-index property of `argmaxV` among maximizers of `seqV` on $\{j \mid 1 \le j.1\}$. -/
theorem argmaxV_le_of_ge {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) {j : Fin n} (hj : 1 ≤ j.1)
    (hge : seqV F (argmaxV hn F) ≤ seqV F j) :
    argmaxV hn F ≤ j :=
  leastArgmaxOn_le_of_ge _ _ (seqV F) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hge

/-! ### Helper Lemmas on Filtered `Fin n` Sums and Cardinalities -/

private theorem card_filter_Icc_fin {n : ℕ} (c : ℕ) (w : Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1 ∧ k ≤ w)).card = w.1 + 1 - c := by
  have himg : (Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1 ∧ k ≤ w)).image Fin.val =
      Finset.Icc c w.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Finset.mem_Icc]
    exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨m, Nat.lt_of_le_of_lt h2 w.2⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]

private theorem sum_fin_split_one {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    (∑ k : Fin n, g k) = g ⟨0, hn⟩ + ∑ k : Fin n with 1 ≤ k.1, g k := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨0, hn⟩)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter, ne_eq,
    Fin.ext_iff]
  omega

private theorem sum_fin_split_two {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) :
    (∑ k : Fin n, g k) =
      g ⟨0, by omega⟩ + g ⟨1, hn⟩ + ∑ k : Fin n with 2 ≤ k.1, g k := by
  rw [sum_fin_split_one (by omega) g]
  have hmem : (⟨1, hn⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem, add_assoc]
  congr 2; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  omega

private theorem sum_filter_split_le {n : ℕ} (c : ℕ) (w : Fin n) (g : Fin n → ℝ) :
    (∑ k : Fin n with c ≤ k.1, g k) =
      (∑ k : Fin n with c ≤ k.1 ∧ k ≤ w, g k) +
        (∑ k : Fin n with c ≤ k.1 ∧ w < k, g k) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1)) (fun k : Fin n ↦ k ≤ w) g]
  congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;>
    (ext k; simp [Finset.mem_filter, not_le])

private theorem sum_prefix_add_tail_le {n : ℕ} {F : Fin n → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n 1) (w : Fin n) (C : ℝ)
    (htail : ∀ k : Fin n, w < k → F k ≤ C) :
    (∑ k : Fin n with k ≤ w, p k * C) + (∑ k : Fin n with w < k, p k * F k) ≤ C := by
  obtain ⟨hp_bounds, hp_sum⟩ := mem_hypersimplex_iff.mp hp
  have htail_le : (∑ k : Fin n with w < k, p k * F k) ≤ ∑ k : Fin n with w < k, p k * C :=
    Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (htail k (Finset.mem_filter.mp hk).2) (hp_bounds k).1
  have hsplit : (∑ k : Fin n with k ≤ w, p k * C) + (∑ k : Fin n with w < k, p k * C) =
      (∑ k : Fin n, p k) * C := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n ↦ k ≤ w) (fun k ↦ p k * C)
    have hnot : Finset.univ.filter (fun k : Fin n ↦ ¬ k ≤ w) =
        Finset.univ.filter (fun k : Fin n ↦ w < k) := by ext k; simp [not_le]
    rw [hnot] at h1
    exact h1.trans (Finset.sum_mul Finset.univ p C).symm
  rw [hp_sum, one_mul] at hsplit
  linarith

/-! ### Subproblem (P2-1) and Its Lagrange Multiplier Solution -/

/-- Linear objective $f_1(\vec{p}) = \sum_{k=1}^n p_k F_k - \frac{2}{3} p_1 F_1$ of subproblem
(P2-1). -/
noncomputable def f1Obj {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin n, p k * F k) - (2 / 3 : ℝ) * (p ⟨0, hn⟩ * F ⟨0, hn⟩)
theorem f1Obj_def {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    f1Obj hn F p = (∑ k : Fin n, p k * F k) - (2 / 3 : ℝ) * (p ⟨0, hn⟩ * F ⟨0, hn⟩) := by rfl

/-- Constraint slack $p_1 F_1 - 3 p_k F_k$ of subproblem (P2-1) for resource $k$ ($k.1 \ge 1$). -/
noncomputable def p21Constraint {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p ⟨0, hn⟩ * F ⟨0, hn⟩ - 3 * (p k * F k)
theorem p21Constraint_def {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) :
    p21Constraint hn F k p = p ⟨0, hn⟩ * F ⟨0, hn⟩ - 3 * (p k * F k) := by rfl

/-- Feasible set $\{\vec{p} \in \mathcal{I} \mid p_1 F_1 \ge 3 p_k F_k \;\forall k \ge 2\}$ of
subproblem (P2-1). -/
def p21FeasibleSet {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ hypersimplex n 1 | ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
    0 ≤ p21Constraint hn F k p}
@[simp, grind =] theorem mem_p21FeasibleSet_iff {n : ℕ} {hn : 0 < n} {F : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ p21FeasibleSet hn F ↔
      p ∈ hypersimplex n 1 ∧ ∀ k : Fin n, 1 ≤ k.1 → 3 * (p k * F k) ≤ p ⟨0, hn⟩ * F ⟨0, hn⟩ := by
  simp only [p21FeasibleSet, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    p21Constraint, sub_nonneg]

/-- Candidate optimal strategy $\vec{p}^*$ for subproblem (P2-1) supported on indices $k \le u$. -/
noncomputable def p21Opt {n : ℕ} (F : Fin n → ℝ) (u : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    if k ≤ u then ((if k.1 = 0 then (3 : ℝ) else 1) / F k) / seqUDenom F u else 0
theorem p21Opt_def {n : ℕ} (F : Fin n → ℝ) (u : Fin n) :
    p21Opt F u = WithLp.toLp 2 fun k ↦
      if k ≤ u then ((if k.1 = 0 then (3 : ℝ) else 1) / F k) / seqUDenom F u else 0 := by rfl
@[simp, grind =] theorem p21Opt_apply {n : ℕ} (F : Fin n → ℝ) (u k : Fin n) :
    p21Opt F u k =
      if k ≤ u then ((if k.1 = 0 then (3 : ℝ) else 1) / F k) / seqUDenom F u else 0 := by rfl

/-- Lagrange multiplier vector $\vec{\mu}$ for subproblem (P2-1), indexed by resource
$k \in \mathrm{Fin}(n)$ ($1 \le k.1$ corresponding to $1 \le m \le n - 1$). -/
noncomputable def p21Mu {n : ℕ} (F : Fin n → ℝ) (u : Fin n) (k : Fin n) : ℝ :=
  if 1 ≤ k.1 ∧ k ≤ u then (1 / 3 : ℝ) * (1 - seqU F u / F k) else 0
theorem p21Mu_def {n : ℕ} (F : Fin n → ℝ) (u k : Fin n) :
    p21Mu F u k = if 1 ≤ k.1 ∧ k ≤ u then (1 / 3 : ℝ) * (1 - seqU F u / F k) else 0 := by rfl
@[simp, grind =] theorem p21Mu_apply {n : ℕ} (F : Fin n → ℝ) (u k : Fin n) :
    p21Mu F u k = if 1 ≤ k.1 ∧ k ≤ u then (1 / 3 : ℝ) * (1 - seqU F u / F k) else 0 := by rfl

private theorem seqU_le_self_of_ge_prev {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {u : Fin n} (hu1 : 1 ≤ u.1)
    (hmax_prev : seqU F ⟨u.1 - 1, by omega⟩ ≤ seqU F u) :
    seqU F u ≤ F u := by
  let u' : Fin n := ⟨u.1 - 1, by omega⟩
  have hstep : u.1 = u'.1 + 1 := by dsimp [u']; omega
  have hnum : ((u.1 + 1 : ℕ) : ℝ) = ((u'.1 + 1 : ℕ) : ℝ) + 1 := by
    push_cast; rw [hstep]; push_cast; ring
  rw [seqU_def, seqU_def, hnum] at hmax_prev; rw [seqU_def, hnum]
  exact div_le_of_step_prev (seqUDenom_pos hF u') (seqUDenom_pos hF u) (hF u)
    (seqUDenom_step F hstep) hmax_prev

private theorem seqU_next_le {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {u : Fin n} (hu_lt : u.1 + 1 < n) (hle : seqU F ⟨u.1 + 1, hu_lt⟩ ≤ seqU F u) :
    F ⟨u.1 + 1, hu_lt⟩ ≤ seqU F u := by
  let u' : Fin n := ⟨u.1 + 1, hu_lt⟩
  have hstep : u'.1 = u.1 + 1 := rfl
  have hnum : ((u'.1 + 1 : ℕ) : ℝ) = ((u.1 + 1 : ℕ) : ℝ) + 1 := by
    dsimp [u']; push_cast; ring
  rw [seqU_def, seqU_def, hnum] at hle; rw [seqU_def]
  exact le_div_of_step_next (seqUDenom_pos hF u) (seqUDenom_pos hF u') (hF u')
    (seqUDenom_step F hstep) hle

/-- Under positive rewards $F_k > 0$ that are non-increasing for $k.1 \ge 1$ and $u$ maximizing
$U_j$, the multiplier `p21Mu F u k` is nonnegative for every $k$. -/
theorem p21Mu_nonneg {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 1 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu : ∀ j : Fin n, seqU F j ≤ seqU F u) (k : Fin n) :
    0 ≤ p21Mu F u k := by
  simp only [p21Mu_apply]
  split_ifs with hk
  · obtain ⟨hk1, hku⟩ := hk
    have hu1 : 1 ≤ u.1 := hk1.trans (Fin.le_def.mp hku)
    have hFk : seqU F u ≤ F k :=
      (seqU_le_self_of_ge_prev hF hu1 (hu ⟨u.1 - 1, by omega⟩)).trans (hF_anti k u hk1 hku)
    linarith [(div_le_one (hF k)).mpr hFk]
  · exact le_rfl

/-- Active prefix Lagrangian coefficient identities for `p21Mu`:
$F_1 (\frac{1}{3} + \sum_{1 \le i.1, i \le u} \mu_i) = U_u$ and $F_k (1 - 3 \mu_k) = U_u$ for
$1 \le k.1$ and $k \le u$. -/
theorem p21Mu_lagrangian_coeff {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (u : Fin n) :
    F ⟨0, hn⟩ * (1 / 3 + ∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, p21Mu F u i) = seqU F u ∧
    ∀ k : Fin n, 1 ≤ k.1 → k ≤ u → F k * (1 - 3 * p21Mu F u k) = seqU F u := by
  have hF0_ne : F ⟨0, hn⟩ ≠ 0 := (hF ⟨0, hn⟩).ne'
  have hD_pos : 0 < seqUDenom F u := seqUDenom_pos hF u
  have hCD : seqU F u * seqUDenom F u = ((u.1 + 1 : ℕ) : ℝ) := by
    rw [seqU_def]; exact div_mul_cancel₀ _ hD_pos.ne'
  constructor
  · have hsum_mu : (∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, p21Mu F u i) =
        (1 / 3 : ℝ) * ((u.1 : ℝ) - seqU F u * ∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, 1 / F i) := by
      have hcongr : (∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, p21Mu F u i) =
          ∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, (1 / 3 : ℝ) * (1 - seqU F u * (1 / F i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hcond : 1 ≤ i.1 ∧ i ≤ u := (Finset.mem_filter.mp hi).2
        simp only [p21Mu_apply, hcond, and_self, ↓reduceIte]; ring
      rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        card_filter_Icc_fin 1 u, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hsum_inv : (∑ i : Fin n with 1 ≤ i.1 ∧ i ≤ u, 1 / F i) =
        seqUDenom F u - 3 / F ⟨0, hn⟩ := by linarith [seqUDenom_eq hn F u]
    rw [hsum_mu, hsum_inv]
    calc F ⟨0, hn⟩ * (1 / 3 + (1 / 3 : ℝ) *
          ((u.1 : ℝ) - seqU F u * (seqUDenom F u - 3 / F ⟨0, hn⟩)))
        = F ⟨0, hn⟩ * ((1 / 3 : ℝ) *
          (((u.1 + 1 : ℕ) : ℝ) - seqU F u * seqUDenom F u + seqU F u * (3 / F ⟨0, hn⟩))) := by
          push_cast; ring
      _ = F ⟨0, hn⟩ * ((1 / 3 : ℝ) * (seqU F u * (3 / F ⟨0, hn⟩))) := by
          rw [hCD, sub_self, zero_add]
      _ = seqU F u := by field_simp
  · intro k hk1 hku
    have hFk_ne : F k ≠ 0 := (hF k).ne'
    simp only [p21Mu_apply, hk1, hku, and_self, ↓reduceIte]; field_simp; ring

/-- Tail upper bound $F_k \le U_u$ for all $k > u$ when $u$ maximizes $U_j$ and $F$ is
non-increasing on $j.1 \ge 1$. -/
theorem p21Mu_tail_le {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 1 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu : ∀ j : Fin n, seqU F j ≤ seqU F u) {k : Fin n} (huk : u < k) :
    F k ≤ seqU F u := by
  have hu_lt : u.1 + 1 < n := by have := Fin.lt_def.mp huk; have := k.2; omega
  have hu'k : (⟨u.1 + 1, hu_lt⟩ : Fin n) ≤ k :=
    Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp huk))
  exact (hF_anti ⟨u.1 + 1, hu_lt⟩ k (by dsimp; omega) hu'k).trans
    (seqU_next_le hF hu_lt (hu ⟨u.1 + 1, hu_lt⟩))

/-- Membership of `p21Opt F u` in the simplex $\mathcal{I} = \mathrm{hypersimplex}(n, 1)$. -/
theorem p21Opt_mem_hypersimplex {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (u : Fin n) :
    p21Opt F u ∈ hypersimplex n 1 := by
  have hD_pos : 0 < seqUDenom F u := seqUDenom_pos hF u
  have hsum : ∑ k : Fin n, p21Opt F u k = 1 := by
    simp only [p21Opt_apply, ← Finset.sum_filter]
    rw [← Finset.sum_div, ← seqUDenom_def]; exact div_self hD_pos.ne'
  have hnonneg : ∀ k : Fin n, 0 ≤ p21Opt F u k := fun k ↦ by
    simp only [p21Opt_apply]; split_ifs
    · exact div_nonneg (div_nonneg zero_le_three (hF k).le) hD_pos.le
    · exact div_nonneg (div_nonneg zero_le_one (hF k).le) hD_pos.le
    · exact le_rfl
  rw [mem_hypersimplex_iff]
  exact ⟨fun k ↦ ⟨hnonneg k, hsum ▸ Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)⟩,
    hsum⟩

/-- Feasibility of `p21Opt F u` for subproblem (P2-1). -/
theorem p21Opt_mem_p21FeasibleSet {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (u : Fin n) :
    p21Opt F u ∈ p21FeasibleSet hn F := by
  have hD_pos : 0 < seqUDenom F u := seqUDenom_pos hF u
  have hF0_ne : F ⟨0, hn⟩ ≠ 0 := (hF ⟨0, hn⟩).ne'
  have hp0 : p21Opt F u ⟨0, hn⟩ * F ⟨0, hn⟩ = 3 / seqUDenom F u := by
    have h0u : (⟨0, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
    simp only [p21Opt_apply, h0u, ↓reduceIte]; field_simp
  rw [mem_p21FeasibleSet_iff]
  refine ⟨p21Opt_mem_hypersimplex hF u, fun k hk1 ↦ ?_⟩
  rw [hp0]
  have hk0 : k.1 ≠ 0 := by omega
  have hFk_ne : F k ≠ 0 := (hF k).ne'
  simp only [p21Opt_apply, hk0, ↓reduceIte]
  split_ifs with hku
  · have : 1 / F k / seqUDenom F u * F k = 1 / seqUDenom F u := by field_simp
    rw [this]; exact le_of_eq (by ring)
  · simp only [zero_mul, mul_zero]; positivity

/-- Evaluation $f_1(\mathrm{p21Opt}(F, u)) = U_u$. -/
theorem f1Obj_p21Opt {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (u : Fin n) :
    f1Obj hn F (p21Opt F u) = seqU F u := by
  have hD_ne : seqUDenom F u ≠ 0 := (seqUDenom_pos hF u).ne'
  have hF0_ne : F ⟨0, hn⟩ ≠ 0 := (hF ⟨0, hn⟩).ne'
  have h0u : (⟨0, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
  have hp0 : p21Opt F u ⟨0, hn⟩ * F ⟨0, hn⟩ = 3 / seqUDenom F u := by
    simp only [p21Opt_apply, h0u, ↓reduceIte]; field_simp
  have hterm : ∀ k : Fin n, p21Opt F u k * F k =
      if k ≤ u then (if k.1 = 0 then (3 : ℝ) else 1) / seqUDenom F u else 0 := fun k ↦ by
    have hFk_ne : F k ≠ 0 := (hF k).ne'
    simp only [p21Opt_apply]
    by_cases hku : k ≤ u
    · simp only [hku, ↓reduceIte]; field_simp
    · simp [hku]
  rw [f1Obj_def, hp0]
  simp only [hterm, ← Finset.sum_filter, ← Finset.sum_div]
  rw [sum_filter_le_split_zero hn (fun k : Fin n ↦ if k.1 = 0 then (3 : ℝ) else 1) u]
  have hrest : (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, (if k.1 = 0 then (3 : ℝ) else 1)) =
      (u.1 : ℝ) := by
    have h1 : (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, (if k.1 = 0 then (3 : ℝ) else 1)) =
        ∑ _k : Fin n with 1 ≤ _k.1 ∧ _k ≤ u, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k.1 ≠ 0 := by have := (Finset.mem_filter.mp hk).2.1; omega
      simp [hk0]
    rw [h1, Finset.sum_const, card_filter_Icc_fin 1 u, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp only [↓reduceIte, hrest]; rw [seqU_def]; push_cast; field_simp; ring

private theorem p21_lagrangian_eq {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (u : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    f1Obj hn F p +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
          p21Mu F u k * p21Constraint hn F k p) =
      (∑ k : Fin n with k ≤ u, p k * seqU F u) +
        (∑ k : Fin n with u < k, p k * F k) := by
  obtain ⟨hc0, hck⟩ := p21Mu_lagrangian_coeff hn hF u
  have h1 : f1Obj hn F p =
      (1 / 3 : ℝ) * (p ⟨0, hn⟩ * F ⟨0, hn⟩) +
        (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p k * F k) +
        (∑ k : Fin n with 1 ≤ k.1 ∧ u < k, p k * F k) := by
    rw [f1Obj_def, sum_fin_split_one hn (fun k ↦ p k * F k),
      sum_filter_split_le 1 u (fun k ↦ p k * F k)]
    ring
  have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
        p21Mu F u k * p21Constraint hn F k p) =
      (p ⟨0, hn⟩ * F ⟨0, hn⟩) * (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p21Mu F u k) -
        (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p k * F k * (3 * p21Mu F u k)) := by
    rw [sum_filter_split_le 1 u (fun k ↦ p21Mu F u k * p21Constraint hn F k p)]
    have htail_zero : (∑ k : Fin n with 1 ≤ k.1 ∧ u < k,
        p21Mu F u k * p21Constraint hn F k p) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [p21Mu_apply, not_le.mpr (Finset.mem_filter.mp hk).2.2]
    rw [htail_zero, add_zero]
    have hsplit : ∀ k : Fin n, p21Mu F u k * p21Constraint hn F k p =
        (p ⟨0, hn⟩ * F ⟨0, hn⟩) * p21Mu F u k - p k * F k * (3 * p21Mu F u k) := fun k ↦ by
      rw [p21Constraint_def]; ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmid : (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p k * F k) -
        (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p k * F k * (3 * p21Mu F u k)) =
      ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p k * seqU F u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hku⟩ := (Finset.mem_filter.mp hk).2
    calc p k * F k - p k * F k * (3 * p21Mu F u k)
        = p k * (F k * (1 - 3 * p21Mu F u k)) := by ring
      _ = p k * seqU F u := by rw [hck k hk1 hku]
  have hfirst : (1 / 3 : ℝ) * (p ⟨0, hn⟩ * F ⟨0, hn⟩) +
        (p ⟨0, hn⟩ * F ⟨0, hn⟩) * (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p21Mu F u k) =
      p ⟨0, hn⟩ * seqU F u := by
    calc (1 / 3 : ℝ) * (p ⟨0, hn⟩ * F ⟨0, hn⟩) +
          (p ⟨0, hn⟩ * F ⟨0, hn⟩) * (∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p21Mu F u k)
        = p ⟨0, hn⟩ * (F ⟨0, hn⟩ * (1 / 3 + ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ u, p21Mu F u k)) := by
          ring
      _ = p ⟨0, hn⟩ * seqU F u := by rw [hc0]
  have htail_eq : (∑ k : Fin n with 1 ≤ k.1 ∧ u < k, p k * F k) =
      ∑ k : Fin n with u < k, p k * F k := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [h1, h2, sum_filter_le_split_zero hn (fun k ↦ p k * seqU F u) u, htail_eq]
  linarith

/-- Optimality of `p21Opt F u` for subproblem (P2-1) when $F_k > 0$ is non-increasing on $k.1 \ge 1$
and $u$ maximizes $U_j$. -/
theorem isMaxOn_p21Opt {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 1 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu : ∀ j : Fin n, seqU F j ≤ seqU F u) :
    IsMaxOn (f1Obj hn F) (p21FeasibleSet hn F) (p21Opt F u) := by
  have hfeas := p21Opt_mem_p21FeasibleSet hn hF u
  have hcompl : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
      0 < p21Mu F u k → p21Constraint hn F k (p21Opt F u) = 0 := by
    intro k _ hmu_pos
    have hcond : 1 ≤ k.1 ∧ k ≤ u := by by_contra hnot; simp [p21Mu_apply, hnot] at hmu_pos
    obtain ⟨hk1, hku⟩ := hcond
    have hk0 : k.1 ≠ 0 := by omega
    have h0u : (⟨0, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
    have hF0_ne : F ⟨0, hn⟩ ≠ 0 := (hF ⟨0, hn⟩).ne'
    have hFk_ne : F k ≠ 0 := (hF k).ne'
    rw [p21Constraint_def]; simp only [p21Opt_apply, h0u, hku, hk0, ↓reduceIte]; field_simp; ring
  have hstar_lag : f1Obj hn F (p21Opt F u) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
        p21Mu F u k * p21Constraint hn F k (p21Opt F u)) = seqU F u := by
    have hsum_zero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1),
        p21Mu F u k * p21Constraint hn F k (p21Opt F u)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases eq_or_lt_of_le (p21Mu_nonneg hF hF_anti hu k) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hcompl k hk hpos, mul_zero]
    rw [hsum_zero, add_zero, f1Obj_p21Opt hn hF u]
  refine isMaxOn_of_lagrange_multiplier (fun k _ ↦ p21Mu_nonneg hF hF_anti hu k) ?_ hfeas.2 hcompl
  intro p hp
  rw [hstar_lag, p21_lagrangian_eq hn hF u p]
  exact sum_prefix_add_tail_le hp u (seqU F u) (fun _ huk ↦ p21Mu_tail_le hF hF_anti hu huk)

/-! ### Subproblem (P2-2) and Its Two-Case Lagrange Multiplier Solution -/

/-- Linear objective
$f_2(\vec{p}) = \sum_{k=1}^n p_k F_k - \frac{1}{2} p_1 F_1 - \frac{1}{2} p_2 F_2$
of subproblem (P2-2). -/
noncomputable def f2Obj {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin n, p k * F k) - (1 / 2 : ℝ) * (p ⟨0, by omega⟩ * F ⟨0, by omega⟩) -
    (1 / 2 : ℝ) * (p ⟨1, hn⟩ * F ⟨1, hn⟩)
theorem f2Obj_def {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    f2Obj hn F p =
      (∑ k : Fin n, p k * F k) - (1 / 2 : ℝ) * (p ⟨0, by omega⟩ * F ⟨0, by omega⟩) -
        (1 / 2 : ℝ) * (p ⟨1, hn⟩ * F ⟨1, hn⟩) := by rfl

/-- The $n$ inequality constraint slacks of subproblem (P2-2):
$3 p_2 F_2 - p_1 F_1$ for $k = 0$, $p_1 F_1 - p_2 F_2$ for $k = 1$, and
$p_2 F_2 - p_k F_k$ for $k.1 \ge 2$. -/
noncomputable def p22Constraint {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if k.1 = 0 then
    3 * (p ⟨1, hn⟩ * F ⟨1, hn⟩) - p ⟨0, by omega⟩ * F ⟨0, by omega⟩
  else if k.1 = 1 then
    p ⟨0, by omega⟩ * F ⟨0, by omega⟩ - p ⟨1, hn⟩ * F ⟨1, hn⟩
  else
    p ⟨1, hn⟩ * F ⟨1, hn⟩ - p k * F k
theorem p22Constraint_def {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) :
    p22Constraint hn F k p =
      if k.1 = 0 then
        3 * (p ⟨1, hn⟩ * F ⟨1, hn⟩) - p ⟨0, by omega⟩ * F ⟨0, by omega⟩
      else if k.1 = 1 then
        p ⟨0, by omega⟩ * F ⟨0, by omega⟩ - p ⟨1, hn⟩ * F ⟨1, hn⟩
      else
        p ⟨1, hn⟩ * F ⟨1, hn⟩ - p k * F k := by rfl

/-- Feasible set of subproblem (P2-2): $\vec{p} \in \mathcal{I}$ with $p_1 F_1 \le 3 p_2 F_2$,
$p_1 F_1 \ge p_2 F_2$, and $p_2 F_2 \ge p_k F_k$ for all $k.1 \ge 2$. -/
def p22FeasibleSet {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ hypersimplex n 1 | ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p22Constraint hn F k p}

/-- Characterization of membership in `p22FeasibleSet`. -/
theorem mem_p22FeasibleSet_iff {n : ℕ} {hn : 2 ≤ n} {F : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ p22FeasibleSet hn F ↔
      p ∈ hypersimplex n 1 ∧
      p ⟨0, by omega⟩ * F ⟨0, by omega⟩ ≤ 3 * (p ⟨1, hn⟩ * F ⟨1, hn⟩) ∧
      p ⟨1, hn⟩ * F ⟨1, hn⟩ ≤ p ⟨0, by omega⟩ * F ⟨0, by omega⟩ ∧
      ∀ k : Fin n, 2 ≤ k.1 → p k * F k ≤ p ⟨1, hn⟩ * F ⟨1, hn⟩ := by
  simp only [p22FeasibleSet, mem_ofPred_eq, Finset.mem_univ, forall_const]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, ?_, fun k hk2 ↦ ?_⟩, fun ⟨h0, h1, hk⟩ k ↦ ?_⟩
  · have := h ⟨0, by omega⟩; simp only [p22Constraint, ↓reduceIte, sub_nonneg] at this; exact this
  · have := h ⟨1, hn⟩
    simp only [p22Constraint, one_ne_zero, ↓reduceIte, sub_nonneg] at this; exact this
  · have := h k
    have hk0 : k.1 ≠ 0 := by omega
    have hk1 : k.1 ≠ 1 := by omega
    simp only [p22Constraint, hk0, hk1, ↓reduceIte, sub_nonneg] at this; exact this
  · rw [p22Constraint_def]; split_ifs with hk0 hk1
    · linarith
    · linarith
    · linarith [hk k (by omega)]

private theorem f2Obj_add_sum_p22Constraint {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ)
    (μ : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    f2Obj hn F p + (∑ k : Fin n, μ k * p22Constraint hn F k p) =
      (p ⟨0, by omega⟩ * F ⟨0, by omega⟩) * (1 / 2 - μ ⟨0, by omega⟩ + μ ⟨1, hn⟩) +
      (p ⟨1, hn⟩ * F ⟨1, hn⟩) *
        (1 / 2 + 3 * μ ⟨0, by omega⟩ - μ ⟨1, hn⟩ + ∑ k : Fin n with 2 ≤ k.1, μ k) +
      ∑ k : Fin n with 2 ≤ k.1, p k * F k * (1 - μ k) := by
  rw [f2Obj_def, sum_fin_split_two hn (fun k ↦ p k * F k),
    sum_fin_split_two hn (fun k ↦ μ k * p22Constraint hn F k p)]
  have h0 : p22Constraint hn F ⟨0, by omega⟩ p =
      3 * (p ⟨1, hn⟩ * F ⟨1, hn⟩) - p ⟨0, by omega⟩ * F ⟨0, by omega⟩ := by simp [p22Constraint_def]
  have h1 : p22Constraint hn F ⟨1, hn⟩ p =
      p ⟨0, by omega⟩ * F ⟨0, by omega⟩ - p ⟨1, hn⟩ * F ⟨1, hn⟩ := by simp [p22Constraint_def]
  have hrest : (∑ k : Fin n with 2 ≤ k.1, μ k * p22Constraint hn F k p) =
      (p ⟨1, hn⟩ * F ⟨1, hn⟩) * (∑ k : Fin n with 2 ≤ k.1, μ k) -
        ∑ k : Fin n with 2 ≤ k.1, p k * F k * μ k := by
    have hcongr : (∑ k : Fin n with 2 ≤ k.1, μ k * p22Constraint hn F k p) =
        ∑ k : Fin n with 2 ≤ k.1, ((p ⟨1, hn⟩ * F ⟨1, hn⟩) * μ k - p k * F k * μ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp only [p22Constraint_def, hk0, hk1, ↓reduceIte]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomb : (∑ k : Fin n with 2 ≤ k.1, p k * F k) -
      (∑ k : Fin n with 2 ≤ k.1, p k * F k * μ k) =
      ∑ k : Fin n with 2 ≤ k.1, p k * F k * (1 - μ k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h0, h1, hrest]; linarith

private theorem p22_lagrangian_eq {n : ℕ} (hn : 2 ≤ n) (F : Fin n → ℝ) (μ : Fin n → ℝ)
    {w : Fin n} (hw1 : 1 ≤ w.1) (C : ℝ)
    (htail0 : ∀ k : Fin n, 2 ≤ k.1 → w < k → μ k = 0)
    (hc0 : F ⟨0, by omega⟩ * (1 / 2 - μ ⟨0, by omega⟩ + μ ⟨1, hn⟩) = C)
    (hc1 : F ⟨1, hn⟩ * (1 / 2 + 3 * μ ⟨0, by omega⟩ - μ ⟨1, hn⟩ +
      ∑ k : Fin n with 2 ≤ k.1 ∧ k ≤ w, μ k) = C)
    (hck : ∀ k : Fin n, 2 ≤ k.1 → k ≤ w → F k * (1 - μ k) = C)
    (p : EuclideanSpace ℝ (Fin n)) :
    f2Obj hn F p + (∑ k : Fin n, μ k * p22Constraint hn F k p) =
      (∑ k : Fin n with k ≤ w, p k * C) + (∑ k : Fin n with w < k, p k * F k) := by
  rw [f2Obj_add_sum_p22Constraint hn F μ p]
  have hsum_mu : (∑ k : Fin n with 2 ≤ k.1, μ k) = ∑ k : Fin n with 2 ≤ k.1 ∧ k ≤ w, μ k := by
    rw [sum_filter_split_le 2 w μ]
    have hzero : (∑ k : Fin n with 2 ≤ k.1 ∧ w < k, μ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        htail0 k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    rw [hzero, add_zero]
  have hrest : (∑ k : Fin n with 2 ≤ k.1, p k * F k * (1 - μ k)) =
      (∑ k : Fin n with 2 ≤ k.1 ∧ k ≤ w, p k * C) + (∑ k : Fin n with w < k, p k * F k) := by
    rw [sum_filter_split_le 2 w (fun k ↦ p k * F k * (1 - μ k))]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk2, hkw⟩ := (Finset.mem_filter.mp hk).2
      rw [mul_assoc, hck k hk2 hkw]
    · refine Finset.sum_congr ?_ fun k hk ↦ ?_
      · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      · have hwk : w < k := (Finset.mem_filter.mp hk).2
        have hk2 : 2 ≤ k.1 := by have := Fin.lt_def.mp hwk; omega
        rw [htail0 k hk2 hwk, sub_zero, mul_one]
  rw [hsum_mu, hrest, sum_filter_le_split_two hn (fun k ↦ p k * C) hw1]
  have h0_eq : (p ⟨0, by omega⟩ * F ⟨0, by omega⟩) * (1 / 2 - μ ⟨0, by omega⟩ + μ ⟨1, hn⟩) =
      p ⟨0, by omega⟩ * C := by rw [mul_assoc, hc0]
  have h1_eq : (p ⟨1, hn⟩ * F ⟨1, hn⟩) *
      (1 / 2 + 3 * μ ⟨0, by omega⟩ - μ ⟨1, hn⟩ + ∑ k : Fin n with 2 ≤ k.1 ∧ k ≤ w, μ k) =
      p ⟨1, hn⟩ * C := by rw [mul_assoc, hc1]
  linarith

/-- Candidate optimal strategy $\vec{p}^*$ for subproblem (P2-2) when $V_v > U_u$, equalizing
$p_k F_k$ across indices $k \le v$. -/
noncomputable def p22OptCase1 {n : ℕ} (F : Fin n → ℝ) (v : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if k ≤ v then (1 / F k) / seqVDenom F v else 0
theorem p22OptCase1_def {n : ℕ} (F : Fin n → ℝ) (v : Fin n) :
    p22OptCase1 F v = WithLp.toLp 2 fun k ↦ if k ≤ v then (1 / F k) / seqVDenom F v else 0 := by rfl
@[simp, grind =] theorem p22OptCase1_apply {n : ℕ} (F : Fin n → ℝ) (v k : Fin n) :
    p22OptCase1 F v k = if k ≤ v then (1 / F k) / seqVDenom F v else 0 := by rfl

/-- Lagrange multiplier vector $\vec{\mu}$ for subproblem (P2-2) in the regime $V_v \ge U_v$. -/
noncomputable def p22MuCase1 {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (v : Fin n) (k : Fin n) : ℝ :=
  if k.1 = 1 then seqV F v / F ⟨0, hn⟩ - 1 / 2
  else if 2 ≤ k.1 ∧ k ≤ v then 1 - seqV F v / F k else 0
theorem p22MuCase1_def {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (v k : Fin n) :
    p22MuCase1 hn F v k =
      if k.1 = 1 then seqV F v / F ⟨0, hn⟩ - 1 / 2
      else if 2 ≤ k.1 ∧ k ≤ v then 1 - seqV F v / F k else 0 := by rfl
@[simp, grind =] theorem p22MuCase1_apply {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (v k : Fin n) :
    p22MuCase1 hn F v k =
      if k.1 = 1 then seqV F v / F ⟨0, hn⟩ - 1 / 2
      else if 2 ≤ k.1 ∧ k ≤ v then 1 - seqV F v / F k else 0 := by rfl

private theorem seqV_le_self_of_ge_prev {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {v : Fin n} (hv2 : 2 ≤ v.1) (hmax_prev : seqV F ⟨v.1 - 1, by omega⟩ ≤ seqV F v) :
    seqV F v ≤ F v := by
  let v' : Fin n := ⟨v.1 - 1, by omega⟩
  have hstep : v.1 = v'.1 + 1 := by dsimp [v']; omega
  have hnum : (v.1 : ℝ) = (v'.1 : ℝ) + 1 := by rw [hstep]; push_cast; ring
  rw [seqV_def, seqV_def, hnum] at hmax_prev; rw [seqV_def, hnum]
  exact div_le_of_step_prev (seqVDenom_pos hF v') (seqVDenom_pos hF v) (hF v)
    (seqVDenom_step F hstep) hmax_prev

/-- Nonnegativity of the multiplier vector `p22MuCase1` when $V_v \ge U_v$, $v$ maximizes $V_j$
over $j.1 \ge 1$, and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem p22MuCase1_nonneg {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {v : Fin n} (hv : ∀ j : Fin n, 1 ≤ j.1 → seqV F j ≤ seqV F v)
    (hVU : seqU F v ≤ seqV F v) (k : Fin n) :
    0 ≤ p22MuCase1 hn F v k := by
  simp only [p22MuCase1_apply]
  split_ifs with hk1 hk2
  · have hDU : 0 < seqUDenom F v := seqUDenom_pos hF v
    have hDV : 0 < seqVDenom F v := seqVDenom_pos hF v
    have hF0 : 0 < F ⟨0, hn⟩ := hF ⟨0, hn⟩
    rw [seqU_def, seqV_def, div_le_div_iff₀ hDU hDV, seqUDenom_eq_add_seqVDenom hn F v] at hVU
    rw [seqV_def]
    have h1 : seqVDenom F v ≤ (v.1 : ℝ) * (2 / F ⟨0, hn⟩) := by push_cast at hVU; linarith
    rw [sub_nonneg, div_div, le_div_iff₀ (mul_pos hDV hF0)]
    have h2 := mul_le_mul_of_nonneg_right h1 hF0.le
    rw [mul_assoc, div_mul_cancel₀ _ hF0.ne'] at h2; linarith
  · obtain ⟨hk_ge2, hkv⟩ := hk2
    have hv2 : 2 ≤ v.1 := hk_ge2.trans (Fin.le_def.mp hkv)
    have hFk : seqV F v ≤ F k :=
      (seqV_le_self_of_ge_prev hF hv2 (hv ⟨v.1 - 1, by omega⟩ (by dsimp; omega))).trans
        (hF_anti k v hk_ge2 hkv)
    linarith [(div_le_one (hF k)).mpr hFk]
  · exact le_rfl

/-- Active prefix Lagrangian coefficient identities for `p22MuCase1`:
$F_1(\frac{1}{2} + \mu_2) = F_2(\frac{1}{2} - \mu_2 + \sum_{2 \le i.1, i \le v} \mu_i) =
F_k(1 - \mu_k) = V_v$ for $2 \le k.1$ and $k \le v$. -/
theorem p22MuCase1_lagrangian_coeff {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {v : Fin n} (hv1 : 1 ≤ v.1) :
    F ⟨0, by omega⟩ * (1 / 2 + p22MuCase1 (by omega) F v ⟨1, hn⟩) = seqV F v ∧
    F ⟨1, hn⟩ * (1 / 2 - p22MuCase1 (by omega) F v ⟨1, hn⟩ +
      ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, p22MuCase1 (by omega) F v i) = seqV F v ∧
    ∀ k : Fin n, 2 ≤ k.1 → k ≤ v → F k * (1 - p22MuCase1 (by omega) F v k) = seqV F v := by
  have hF0_ne : F ⟨0, by omega⟩ ≠ 0 := (hF ⟨0, by omega⟩).ne'
  have hF1_ne : F ⟨1, hn⟩ ≠ 0 := (hF ⟨1, hn⟩).ne'
  have hDV_pos : 0 < seqVDenom F v := seqVDenom_pos hF v
  have hCD : seqV F v * seqVDenom F v = (v.1 : ℝ) := by
    rw [seqV_def]; exact div_mul_cancel₀ _ hDV_pos.ne'
  have hmu1 : p22MuCase1 (by omega) F v ⟨1, hn⟩ = seqV F v / F ⟨0, by omega⟩ - 1 / 2 := by
    simp [p22MuCase1_apply]
  refine ⟨by rw [hmu1]; field_simp; ring, ?_, fun k hk2 hkv ↦ ?_⟩
  · have hsum_mu : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, p22MuCase1 (by omega) F v i) =
        ((v.1 : ℝ) - 1) - seqV F v * ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, 1 / F i := by
      have hcongr : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, p22MuCase1 (by omega) F v i) =
          ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, (1 - seqV F v * (1 / F i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi2, hiv⟩ := (Finset.mem_filter.mp hi).2
        have hi1 : i.1 ≠ 1 := by omega
        simp only [p22MuCase1_apply, hi1, hi2, hiv, and_self, ↓reduceIte]; ring
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, card_filter_Icc_fin 2 v,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      have : v.1 + 1 - 2 = v.1 - 1 := by omega
      rw [this, Nat.cast_sub hv1, Nat.cast_one]
    have hDV_split : seqVDenom F v =
        1 / F ⟨0, by omega⟩ + 1 / F ⟨1, hn⟩ + ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, 1 / F i := by
      rw [seqVDenom_def, sum_filter_le_split_two hn (fun k ↦ 1 / F k) hv1]
    have hsum_inv : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ v, 1 / F i) =
        seqVDenom F v - 1 / F ⟨0, by omega⟩ - 1 / F ⟨1, hn⟩ := by linarith
    rw [hmu1, hsum_mu, hsum_inv]
    calc F ⟨1, hn⟩ * (1 / 2 - (seqV F v / F ⟨0, by omega⟩ - 1 / 2) +
          ((v.1 : ℝ) - 1 - seqV F v * (seqVDenom F v - 1 / F ⟨0, by omega⟩ - 1 / F ⟨1, hn⟩)))
        = F ⟨1, hn⟩ * ((v.1 : ℝ) - seqV F v * seqVDenom F v + seqV F v * (1 / F ⟨1, hn⟩)) := by
          ring
      _ = F ⟨1, hn⟩ * (seqV F v * (1 / F ⟨1, hn⟩)) := by rw [hCD, sub_self, zero_add]
      _ = seqV F v := by field_simp
  · have hFk_ne : F k ≠ 0 := (hF k).ne'
    have hk1 : k.1 ≠ 1 := by omega
    simp only [p22MuCase1_apply, hk1, hk2, hkv, and_self, ↓reduceIte]; field_simp; ring

/-- Tail upper bound $F_k \le V_v$ for all $k > v$ (with $1 \le v.1$) when $v$ maximizes $V_j$
over $j.1 \ge 1$ and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem p22MuCase1_tail_le {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {v : Fin n} (hv1 : 1 ≤ v.1) (hv : ∀ j : Fin n, 1 ≤ j.1 → seqV F j ≤ seqV F v)
    {k : Fin n} (hvk : v < k) :
    F k ≤ seqV F v := by
  have hv_lt : v.1 + 1 < n := by have := Fin.lt_def.mp hvk; have := k.2; omega
  let v' : Fin n := ⟨v.1 + 1, hv_lt⟩
  have hle : seqV F v' ≤ seqV F v := hv v' (by dsimp [v']; omega)
  have hnum : (v'.1 : ℝ) = (v.1 : ℝ) + 1 := by dsimp [v']; push_cast; ring
  rw [seqV_def, seqV_def, hnum] at hle; rw [seqV_def]
  have hFv' : F v' ≤ (v.1 : ℝ) / seqVDenom F v :=
    le_div_of_step_next (seqVDenom_pos hF v) (seqVDenom_pos hF v') (hF v')
      (seqVDenom_step F rfl) hle
  have hv'k : v' ≤ k := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hvk))
  exact (hF_anti v' k (by dsimp [v']; omega) hv'k).trans hFv'

/-- Membership of `p22OptCase1 F v` in the simplex $\mathcal{I} = \mathrm{hypersimplex}(n, 1)$. -/
theorem p22OptCase1_mem_hypersimplex {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k) (v : Fin n) :
    p22OptCase1 F v ∈ hypersimplex n 1 := by
  have hD_pos : 0 < seqVDenom F v := seqVDenom_pos hF v
  have hsum : ∑ k : Fin n, p22OptCase1 F v k = 1 := by
    simp only [p22OptCase1_apply, ← Finset.sum_filter, ← Finset.sum_div]
    rw [← seqVDenom_def]; exact div_self hD_pos.ne'
  have hnonneg : ∀ k : Fin n, 0 ≤ p22OptCase1 F v k := fun k ↦ by
    simp only [p22OptCase1_apply]; split_ifs
    · exact div_nonneg (div_nonneg zero_le_one (hF k).le) hD_pos.le
    · exact le_rfl
  rw [mem_hypersimplex_iff]
  exact ⟨fun k ↦ ⟨hnonneg k, hsum ▸ Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)⟩,
    hsum⟩

private lemma p22OptCase1_apply_mul {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (v k : Fin n) :
    p22OptCase1 F v k * F k = if k ≤ v then 1 / seqVDenom F v else 0 := by
  have hFk_ne : F k ≠ 0 := (hF k).ne'
  simp only [p22OptCase1_apply]; split_ifs
  · field_simp
  · ring

/-- Feasibility of `p22OptCase1 F v` for subproblem (P2-2) whenever $1 \le v.1$. -/
theorem p22OptCase1_mem_p22FeasibleSet {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {v : Fin n} (hv1 : 1 ≤ v.1) :
    p22OptCase1 F v ∈ p22FeasibleSet hn F := by
  have hD_pos : 0 < seqVDenom F v := seqVDenom_pos hF v
  have h0v : (⟨0, by omega⟩ : Fin n) ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : (⟨1, hn⟩ : Fin n) ≤ v := Fin.le_def.mpr hv1
  have hprod := p22OptCase1_apply_mul hF v
  rw [mem_p22FeasibleSet_iff]
  refine ⟨p22OptCase1_mem_hypersimplex hF v, ?_, ?_, fun k _ ↦ ?_⟩
  · rw [hprod, hprod]; simp only [h0v, h1v, ↓reduceIte]; linarith [one_div_pos.mpr hD_pos]
  · rw [hprod, hprod]; simp only [h0v, h1v, ↓reduceIte, le_rfl]
  · rw [hprod, hprod]; simp only [h1v, ↓reduceIte]; split_ifs
    · exact le_rfl
    · positivity

/-- Evaluation $f_2(\mathrm{p22OptCase1}(F, v)) = V_v$ whenever $1 \le v.1$. -/
theorem f2Obj_p22OptCase1 {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {v : Fin n} (hv1 : 1 ≤ v.1) :
    f2Obj hn F (p22OptCase1 F v) = seqV F v := by
  have h0v : (⟨0, by omega⟩ : Fin n) ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : (⟨1, hn⟩ : Fin n) ≤ v := Fin.le_def.mpr hv1
  have hprod := p22OptCase1_apply_mul hF v
  rw [f2Obj_def, hprod ⟨0, by omega⟩, hprod ⟨1, hn⟩, Finset.sum_congr rfl fun k _ ↦ hprod k]
  simp only [h0v, h1v, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun k : Fin n ↦ k ≤ v)).card = v.1 + 1 := by
    simpa using card_filter_Icc_fin 0 v
  rw [hcard, seqV_def]; push_cast; ring

/-- Optimality of `p22OptCase1 F v` for subproblem (P2-2) when $V_v \ge U_v$, $v$ maximizes $V_j$
over $j.1 \ge 1$, and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem isMaxOn_p22OptCase1 {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {v : Fin n} (hv1 : 1 ≤ v.1) (hv : ∀ j : Fin n, 1 ≤ j.1 → seqV F j ≤ seqV F v)
    (hVU : seqU F v ≤ seqV F v) :
    IsMaxOn (f2Obj hn F) (p22FeasibleSet hn F) (p22OptCase1 F v) := by
  have hfeas := p22OptCase1_mem_p22FeasibleSet hn hF hv1
  have h0v : (⟨0, by omega⟩ : Fin n) ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : (⟨1, hn⟩ : Fin n) ≤ v := Fin.le_def.mpr hv1
  have hprod := p22OptCase1_apply_mul hF v
  have hcompl : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 < p22MuCase1 (by omega) F v k → p22Constraint hn F k (p22OptCase1 F v) = 0 := by
    intro k _ hmu_pos
    rw [p22Constraint_def]; split_ifs with hk0 hk1
    · exfalso; simp [p22MuCase1_apply, hk0] at hmu_pos
    · rw [hprod, hprod]; simp [h0v, h1v]
    · have hkv : k ≤ v := by by_contra hnot; simp [p22MuCase1_apply, hk1, hnot] at hmu_pos
      rw [hprod, hprod]; simp [h1v, hkv]
  obtain ⟨hc0, hc1, hck⟩ := p22MuCase1_lagrangian_coeff hn hF hv1
  have hmu0 : p22MuCase1 (by omega) F v ⟨0, by omega⟩ = 0 := by simp [p22MuCase1_apply]
  have hstar_lag : f2Obj hn F (p22OptCase1 F v) +
      (∑ k : Fin n, p22MuCase1 (by omega) F v k * p22Constraint hn F k (p22OptCase1 F v)) =
      seqV F v := by
    have hsum_zero : (∑ k : Fin n,
        p22MuCase1 (by omega) F v k * p22Constraint hn F k (p22OptCase1 F v)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases eq_or_lt_of_le (p22MuCase1_nonneg (by omega) hF hF_anti hv hVU k) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hcompl k hk hpos, mul_zero]
    rw [hsum_zero, add_zero, f2Obj_p22OptCase1 hn hF hv1]
  refine isMaxOn_of_lagrange_multiplier
    (fun k _ ↦ p22MuCase1_nonneg (by omega) hF hF_anti hv hVU k) ?_ hfeas.2 hcompl
  intro p hp
  rw [hstar_lag, p22_lagrangian_eq hn F (p22MuCase1 (by omega) F v) hv1 (seqV F v)
    (fun k hk2 hvk ↦ by simp [p22MuCase1_apply, show k.1 ≠ 1 by omega, not_le.mpr hvk])
    (by rwa [hmu0, sub_zero]) (by rwa [hmu0, mul_zero, add_zero]) hck p]
  exact sum_prefix_add_tail_le hp v (seqV F v)
    (fun _ hvk ↦ p22MuCase1_tail_le hF hF_anti hv1 hv hvk)

/-- Candidate optimal strategy $\vec{p}^*$ for subproblem (P2-2) when $U_u \ge V_v$, coinciding
with `p21Opt F u` for $u = \arg\max_{2 \le i \le n} U_i$. -/
noncomputable def p22OptCase2 {n : ℕ} (F : Fin n → ℝ) (u : Fin n) : EuclideanSpace ℝ (Fin n) :=
  p21Opt F u
theorem p22OptCase2_def {n : ℕ} (F : Fin n → ℝ) (u : Fin n) :
    p22OptCase2 F u = p21Opt F u := by rfl
@[simp, grind =] theorem p22OptCase2_apply {n : ℕ} (F : Fin n → ℝ) (u k : Fin n) :
    p22OptCase2 F u k =
      if k ≤ u then ((if k.1 = 0 then (3 : ℝ) else 1) / F k) / seqUDenom F u else 0 := by rfl

/-- Lagrange multiplier vector $\vec{\mu}$ for subproblem (P2-2) in the regime $U_u \ge V_u$. -/
noncomputable def p22MuCase2 {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (u : Fin n) (k : Fin n) : ℝ :=
  if k.1 = 0 then 1 / 2 - seqU F u / F ⟨0, hn⟩
  else if 2 ≤ k.1 ∧ k ≤ u then 1 - seqU F u / F k else 0
theorem p22MuCase2_def {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (u k : Fin n) :
    p22MuCase2 hn F u k =
      if k.1 = 0 then 1 / 2 - seqU F u / F ⟨0, hn⟩
      else if 2 ≤ k.1 ∧ k ≤ u then 1 - seqU F u / F k else 0 := by rfl
@[simp, grind =] theorem p22MuCase2_apply {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (u k : Fin n) :
    p22MuCase2 hn F u k =
      if k.1 = 0 then 1 / 2 - seqU F u / F ⟨0, hn⟩
      else if 2 ≤ k.1 ∧ k ≤ u then 1 - seqU F u / F k else 0 := by rfl

/-- Nonnegativity of the multiplier vector `p22MuCase2` when $U_u \ge V_u$, $u$ maximizes $U_j$
over $j.1 \ge 1$, and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem p22MuCase2_nonneg {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu : ∀ j : Fin n, 1 ≤ j.1 → seqU F j ≤ seqU F u)
    (hUV : seqV F u ≤ seqU F u) (k : Fin n) :
    0 ≤ p22MuCase2 hn F u k := by
  simp only [p22MuCase2_apply]
  split_ifs with hk0 hk2
  · have hDU : 0 < seqUDenom F u := seqUDenom_pos hF u
    have hDV : 0 < seqVDenom F u := seqVDenom_pos hF u
    have hF0 : 0 < F ⟨0, hn⟩ := hF ⟨0, hn⟩
    rw [seqV_def, seqU_def, div_le_div_iff₀ hDV hDU, seqUDenom_eq_add_seqVDenom hn F u] at hUV
    rw [seqU_def]
    have h1 : ((u.1 + 1 : ℕ) : ℝ) * (2 / F ⟨0, hn⟩) ≤ seqUDenom F u := by
      rw [seqUDenom_eq_add_seqVDenom hn F u]; push_cast at hUV ⊢; linarith
    rw [sub_nonneg, div_div, div_le_iff₀ (mul_pos hDU hF0)]
    have h2 := mul_le_mul_of_nonneg_right h1 hF0.le
    rw [mul_assoc, div_mul_cancel₀ _ hF0.ne'] at h2; linarith
  · obtain ⟨hk_ge2, hku⟩ := hk2
    have hu2 : 2 ≤ u.1 := hk_ge2.trans (Fin.le_def.mp hku)
    have hFk : seqU F u ≤ F k :=
      (seqU_le_self_of_ge_prev hF (by omega) (hu ⟨u.1 - 1, by omega⟩ (by dsimp; omega))).trans
        (hF_anti k u hk_ge2 hku)
    linarith [(div_le_one (hF k)).mpr hFk]
  · exact le_rfl

/-- Active prefix Lagrangian coefficient identities for `p22MuCase2`:
$F_1(\frac{1}{2} - \mu_1) = F_2(\frac{1}{2} + 3\mu_1 + \sum_{2 \le i.1, i \le u} \mu_i) =
F_k(1 - \mu_k) = U_u$ for $2 \le k.1$ and $k \le u$. -/
theorem p22MuCase2_lagrangian_coeff {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {u : Fin n} (hu1 : 1 ≤ u.1) :
    F ⟨0, by omega⟩ * (1 / 2 - p22MuCase2 (by omega) F u ⟨0, by omega⟩) = seqU F u ∧
    F ⟨1, hn⟩ * (1 / 2 + 3 * p22MuCase2 (by omega) F u ⟨0, by omega⟩ +
      ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, p22MuCase2 (by omega) F u i) = seqU F u ∧
    ∀ k : Fin n, 2 ≤ k.1 → k ≤ u → F k * (1 - p22MuCase2 (by omega) F u k) = seqU F u := by
  have hF0_ne : F ⟨0, by omega⟩ ≠ 0 := (hF ⟨0, by omega⟩).ne'
  have hF1_ne : F ⟨1, hn⟩ ≠ 0 := (hF ⟨1, hn⟩).ne'
  have hDU_pos : 0 < seqUDenom F u := seqUDenom_pos hF u
  have hCD : seqU F u * seqUDenom F u = ((u.1 + 1 : ℕ) : ℝ) := by
    rw [seqU_def]; exact div_mul_cancel₀ _ hDU_pos.ne'
  have hmu0 : p22MuCase2 (by omega) F u ⟨0, by omega⟩ = 1 / 2 - seqU F u / F ⟨0, by omega⟩ := by
    simp [p22MuCase2_apply]
  refine ⟨by rw [hmu0]; field_simp; ring, ?_, fun k hk2 hku ↦ ?_⟩
  · have hsum_mu : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, p22MuCase2 (by omega) F u i) =
        ((u.1 : ℝ) - 1) - seqU F u * ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, 1 / F i := by
      have hcongr : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, p22MuCase2 (by omega) F u i) =
          ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, (1 - seqU F u * (1 / F i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi2, hiu⟩ := (Finset.mem_filter.mp hi).2
        have hi0 : i.1 ≠ 0 := by omega
        simp only [p22MuCase2_apply, hi0, hi2, hiu, and_self, ↓reduceIte]; ring
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, card_filter_Icc_fin 2 u,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      have : u.1 + 1 - 2 = u.1 - 1 := by omega
      rw [this, Nat.cast_sub hu1, Nat.cast_one]
    have hDU_split : seqUDenom F u =
        3 / F ⟨0, by omega⟩ + 1 / F ⟨1, hn⟩ + ∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, 1 / F i := by
      rw [seqUDenom_eq_add_seqVDenom (by omega) F u, seqVDenom_def,
        sum_filter_le_split_two hn (fun k ↦ 1 / F k) hu1]; ring
    have hsum_inv : (∑ i : Fin n with 2 ≤ i.1 ∧ i ≤ u, 1 / F i) =
        seqUDenom F u - 3 / F ⟨0, by omega⟩ - 1 / F ⟨1, hn⟩ := by linarith
    rw [hmu0, hsum_mu, hsum_inv]
    calc F ⟨1, hn⟩ * (1 / 2 + 3 * (1 / 2 - seqU F u / F ⟨0, by omega⟩) +
          ((u.1 : ℝ) - 1 - seqU F u * (seqUDenom F u - 3 / F ⟨0, by omega⟩ - 1 / F ⟨1, hn⟩)))
        = F ⟨1, hn⟩ *
          (((u.1 + 1 : ℕ) : ℝ) - seqU F u * seqUDenom F u + seqU F u * (1 / F ⟨1, hn⟩)) := by
          push_cast; ring
      _ = F ⟨1, hn⟩ * (seqU F u * (1 / F ⟨1, hn⟩)) := by rw [hCD, sub_self, zero_add]
      _ = seqU F u := by field_simp
  · have hFk_ne : F k ≠ 0 := (hF k).ne'
    have hk0 : k.1 ≠ 0 := by omega
    simp only [p22MuCase2_apply, hk0, hk2, hku, and_self, ↓reduceIte]; field_simp; ring

/-- Tail upper bound $F_k \le U_u$ for all $k > u$ (with $1 \le u.1$) when $u$ maximizes $U_j$
over $j.1 \ge 1$ and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem p22MuCase2_tail_le {n : ℕ} {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu1 : 1 ≤ u.1) (hu : ∀ j : Fin n, 1 ≤ j.1 → seqU F j ≤ seqU F u)
    {k : Fin n} (huk : u < k) :
    F k ≤ seqU F u := by
  have hu_lt : u.1 + 1 < n := by have := Fin.lt_def.mp huk; have := k.2; omega
  have hu'k : (⟨u.1 + 1, hu_lt⟩ : Fin n) ≤ k :=
    Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp huk))
  exact (hF_anti ⟨u.1 + 1, hu_lt⟩ k (by dsimp; omega) hu'k).trans
    (seqU_next_le hF hu_lt (hu ⟨u.1 + 1, hu_lt⟩ (by dsimp; omega)))

/-- Feasibility of `p22OptCase2 F u` for subproblem (P2-2) whenever $1 \le u.1$. -/
theorem p22OptCase2_mem_p22FeasibleSet {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {u : Fin n} (hu1 : 1 ≤ u.1) :
    p22OptCase2 F u ∈ p22FeasibleSet hn F := by
  have hD_pos : 0 < seqUDenom F u := seqUDenom_pos hF u
  have h0u : (⟨0, by omega⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
  have h1u : (⟨1, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr hu1
  have hprod : ∀ k : Fin n, p22OptCase2 F u k * F k =
      if k ≤ u then (if k.1 = 0 then (3 : ℝ) else 1) / seqUDenom F u else 0 := fun k ↦ by
    have hFk_ne : F k ≠ 0 := (hF k).ne'
    simp only [p22OptCase2_apply]; by_cases hku : k ≤ u
    · simp only [hku, ↓reduceIte]; field_simp
    · simp [hku]
  rw [mem_p22FeasibleSet_iff]
  refine ⟨by rw [p22OptCase2_def]; exact p21Opt_mem_hypersimplex hF u, ?_, ?_, fun k hk2 ↦ ?_⟩
  · rw [hprod, hprod]; simp only [h0u, h1u, one_ne_zero, ↓reduceIte]; exact le_of_eq (by ring)
  · rw [hprod, hprod]; simp only [h0u, h1u, one_ne_zero, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by norm_num) hD_pos.le
  · have hk0 : k.1 ≠ 0 := by omega
    rw [hprod, hprod]; simp only [h1u, one_ne_zero, hk0, ↓reduceIte]; split_ifs
    · exact le_rfl
    · positivity

/-- Evaluation $f_2(\mathrm{p22OptCase2}(F, u)) = U_u$ whenever $1 \le u.1$. -/
theorem f2Obj_p22OptCase2 {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    {u : Fin n} (hu1 : 1 ≤ u.1) :
    f2Obj hn F (p22OptCase2 F u) = seqU F u := by
  have h0u : (⟨0, by omega⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
  have h1u : (⟨1, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr hu1
  have hF0_ne : F ⟨0, by omega⟩ ≠ 0 := (hF ⟨0, by omega⟩).ne'
  have hF1_ne : F ⟨1, hn⟩ ≠ 0 := (hF ⟨1, hn⟩).ne'
  have hp0 : p21Opt F u ⟨0, by omega⟩ * F ⟨0, by omega⟩ = 3 / seqUDenom F u := by
    simp only [p21Opt_apply, h0u, ↓reduceIte]; field_simp
  have hp1 : p21Opt F u ⟨1, hn⟩ * F ⟨1, hn⟩ = 1 / seqUDenom F u := by
    simp only [p21Opt_apply, h1u, one_ne_zero, ↓reduceIte]; field_simp
  have h_eq : f2Obj hn F (p22OptCase2 F u) = f1Obj (by omega) F (p21Opt F u) := by
    rw [p22OptCase2_def, f2Obj_def, f1Obj_def, hp0, hp1]; ring
  rw [h_eq, f1Obj_p21Opt (by omega) hF u]

/-- Optimality of `p22OptCase2 F u` for subproblem (P2-2) when $U_u \ge V_u$, $u$ maximizes $U_j$
over $j.1 \ge 1$, and $F$ is non-increasing on $j.1 \ge 2$. -/
theorem isMaxOn_p22OptCase2 {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ} (hF : ∀ k, 0 < F k)
    (hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j)
    {u : Fin n} (hu1 : 1 ≤ u.1) (hu : ∀ j : Fin n, 1 ≤ j.1 → seqU F j ≤ seqU F u)
    (hUV : seqV F u ≤ seqU F u) :
    IsMaxOn (f2Obj hn F) (p22FeasibleSet hn F) (p22OptCase2 F u) := by
  have hfeas := p22OptCase2_mem_p22FeasibleSet hn hF hu1
  have h0u : (⟨0, by omega⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
  have h1u : (⟨1, hn⟩ : Fin n) ≤ u := Fin.le_def.mpr hu1
  have hprod : ∀ k : Fin n, p22OptCase2 F u k * F k =
      if k ≤ u then (if k.1 = 0 then (3 : ℝ) else 1) / seqUDenom F u else 0 := fun k ↦ by
    have hFk_ne : F k ≠ 0 := (hF k).ne'
    simp only [p22OptCase2_apply]; by_cases hku : k ≤ u
    · simp only [hku, ↓reduceIte]; field_simp
    · simp [hku]
  have hcompl : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 < p22MuCase2 (by omega) F u k → p22Constraint hn F k (p22OptCase2 F u) = 0 := by
    intro k _ hmu_pos
    rw [p22Constraint_def]; split_ifs with hk0 hk1
    · rw [hprod, hprod]; simp only [h0u, h1u, one_ne_zero, ↓reduceIte]; ring
    · exfalso; simp [p22MuCase2_apply, hk1] at hmu_pos
    · have hku : k ≤ u := by by_contra hnot; simp [p22MuCase2_apply, hk0, hnot] at hmu_pos
      rw [hprod, hprod]; simp [h1u, hku, hk0]
  obtain ⟨hc0, hc1, hck⟩ := p22MuCase2_lagrangian_coeff hn hF hu1
  have hmu1 : p22MuCase2 (by omega) F u ⟨1, hn⟩ = 0 := by simp [p22MuCase2_apply]
  have hstar_lag : f2Obj hn F (p22OptCase2 F u) +
      (∑ k : Fin n, p22MuCase2 (by omega) F u k * p22Constraint hn F k (p22OptCase2 F u)) =
      seqU F u := by
    have hsum_zero : (∑ k : Fin n,
        p22MuCase2 (by omega) F u k * p22Constraint hn F k (p22OptCase2 F u)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases eq_or_lt_of_le (p22MuCase2_nonneg (by omega) hF hF_anti hu hUV k) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hcompl k hk hpos, mul_zero]
    rw [hsum_zero, add_zero, f2Obj_p22OptCase2 hn hF hu1]
  refine isMaxOn_of_lagrange_multiplier
    (fun k _ ↦ p22MuCase2_nonneg (by omega) hF hF_anti hu hUV k) ?_ hfeas.2 hcompl
  intro p hp
  rw [hstar_lag, p22_lagrangian_eq hn F (p22MuCase2 (by omega) F u) hu1 (seqU F u)
    (fun k hk2 huk ↦ by simp [p22MuCase2_apply, show k.1 ≠ 0 by omega, not_le.mpr huk])
    (by rwa [hmu1, add_zero]) (by rwa [hmu1, sub_zero]) hck p]
  exact sum_prefix_add_tail_le hp u (seqU F u)
    (fun _ huk ↦ p22MuCase2_tail_le hF hF_anti hu1 hu huk)

end Papers.arxiv_2402_05300

end
