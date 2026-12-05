module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00688.LinearOrderEF

/-!
# Linear Orders: Alternating Prefixes, CMA Patterns, and the `q*` Recurrences

This module develops the combinatorial theory of alternating quantifier prefixes, the `CMA`
pattern, and the upper-bound functions `q*_∃`, `q*_∀`, and `q*` from Section 4 and Appendix A of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`).

## Main definitions

- `IsAlternating`: strictly alternating quantifier prefixes.
- `altEndingAll`, `altEndingAllAll`: canonical alternating prefixes ending in `∀` or `∀∀`.
- `cmaPattern`: the quantifier pattern of the `CMA` strategy.
- `qStarEx`, `qStarAll`, `qStar`: the functions `q*_∃(ℓ)`, `q*_∀(ℓ)`, and `q*(ℓ)`.

## Main results

- `claim_simple` (Claim `claim:simple`).
- `qStar_vals` (Lemma `lem:q*-vals`), `qStar_induction_separate`
  (Claim `claim:q*inductionseparate`), `qStar_powers_of_two` (Proposition `prop:q*-powers-of-two`).
- `cmaPattern_shape`, `cmaPattern_sublist_of_le`, `qStar_optimal_cmaPattern`, and
  `qStar_le_minQR_add_one`.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language

/-! ### Alternating quantifier prefixes and Claim `claim:simple` -/

/-- A quantifier prefix strictly alternates if no two adjacent entries are equal. -/
def IsAlternating : List Quantifier → Prop
  | [] => True
  | [_] => True
  | q₁ :: q₂ :: rest => q₁ ≠ q₂ ∧ IsAlternating (q₂ :: rest)

/-- The canonical strictly alternating quantifier prefix of length `n` ending in `∀`
(for `n ≥ 1`). -/
@[expose] def altEndingAll : ℕ → List Quantifier
  | 0 => []
  | n + 1 => (if n % 2 = 0 then .all else .ex) :: altEndingAll n

/-- The quantifier prefix of length `n` (`n ≥ 2`) obtained by appending a second `∀` to
`altEndingAll (n - 1)`. -/
@[expose] def altEndingAllAll (n : ℕ) : List Quantifier :=
  altEndingAll (n - 1) ++ [.all]

@[simp]
theorem altEndingAll_length (n : ℕ) : (altEndingAll n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altEndingAll, ih]

theorem altEndingAll_succ_even {n : ℕ} (h : n % 2 = 0) :
    altEndingAll (n + 1) = .all :: altEndingAll n := by
  simp only [altEndingAll, h, ↓reduceIte]

theorem altEndingAll_succ_odd {n : ℕ} (h : n % 2 = 1) :
    altEndingAll (n + 1) = .ex :: altEndingAll n := by
  have hne : n % 2 ≠ 0 := by omega
  simp only [altEndingAll, hne, ↓reduceIte]

theorem altEndingAll_tail {n : ℕ} (hn : 1 ≤ n) :
    (altEndingAll n).tail = altEndingAll (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem altEndingAll_isAlternating (n : ℕ) : IsAlternating (altEndingAll n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ m =>
      refine ⟨?_, ih⟩
      split_ifs <;> first | decide | omega

theorem altEndingAll_getLast {n : ℕ} (hn : 1 ≤ n) :
    (altEndingAll n).getLast (by intro h; have := congrArg List.length h; simp at this; omega) =
      .all := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [altEndingAll, List.getLast_cons_cons]
      exact ih (by omega)

theorem altEndingAll_head? {n : ℕ} (hn : 1 ≤ n) :
    (altEndingAll n).head? = some (if n % 2 = 1 then .all else .ex) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [altEndingAll, List.head?_cons]
    congr 1
    split_ifs <;> first | rfl | omega

theorem altEndingAll_add_two (k : ℕ) :
    altEndingAll (k + 2) = altEndingAll k ++ [.ex, .all] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmod : (k + 2) % 2 = k % 2 := by omega
    change (if (k + 2) % 2 = 0 then Quantifier.all else Quantifier.ex) :: altEndingAll (k + 2) =
      (if k % 2 = 0 then Quantifier.all else Quantifier.ex) :: altEndingAll k ++ [.ex, .all]
    rw [hmod, ih, List.cons_append]

theorem altEndingAll_succ_eq_map_dual (n : ℕ) :
    altEndingAll (n + 1) = (altEndingAll n).map Quantifier.dual ++ [.all] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altEndingAll, List.map_cons, List.cons_append] at ih ⊢
    rw [ih]
    congr 1
    split_ifs with h1 h2 <;> first | rfl | omega

theorem altEndingAll_sublist_of_le {a b : ℕ} (hab : a ≤ b) :
    List.Sublist (altEndingAll a) (altEndingAll b) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .slnil
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact List.Sublist.refl _
    · exact (ih (by omega)).cons _

theorem map_dual_altEndingAll_sublist (n : ℕ) :
    List.Sublist ((altEndingAll n).map Quantifier.dual) (altEndingAll (n + 1)) := by
  rw [altEndingAll_succ_eq_map_dual]
  exact List.sublist_append_left _ _

theorem sublist_altEndingAll_altEndingAllAll (n : ℕ) :
    List.Sublist (altEndingAll n) (altEndingAllAll (n + 1)) := by
  simp [altEndingAllAll]

theorem sublist_altEndingAllAll_altEndingAll {n : ℕ} (hn : 2 ≤ n) :
    List.Sublist (altEndingAllAll n) (altEndingAll (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [altEndingAllAll, Nat.add_sub_cancel, altEndingAll_add_two]
  exact (List.Sublist.refl _).append
    (.cons Quantifier.ex (.cons_cons Quantifier.all .slnil))

theorem sublist_tail_of_cons_sublist {α : Type*} {q : α} {l₁ l₂ : List α}
    (h : List.Sublist (q :: l₁) (q :: l₂)) : List.Sublist l₁ l₂ := by
  cases h with
  | cons _ h' => exact (List.sublist_cons_self q l₁).trans h'
  | cons_cons _ h' => exact h'

/-- **Claim `claim:simple`**: combining a strategy with pattern `P ++ [∀, ∃, ∀]` and a strategy
with pattern `P ++ [∀, ∀]` on cross-non-matching subgames gives a strategy with pattern
`P ++ [∀, ∃, ∀]`. -/
theorem claim_simple {L : Language.{0, 0}} {k : ℕ}
    {𝒜 𝒜₁ 𝒜₂ ℬ ℬ₁ ℬ₂ : Set (PebbledStructure.{0, 0, 0} L k)}
    (hA : 𝒜 = 𝒜₁ ∪ 𝒜₂) (hB : ℬ = ℬ₁ ∪ ℬ₂)
    (h12 : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₂, ¬ MatchingPair A B)
    (h21 : ∀ A ∈ 𝒜₂, ∀ B ∈ ℬ₁, ¬ MatchingPair A B)
    {P : List Quantifier}
    (hwin₁ : SpoilerWinsWithPattern L (P ++ [.all, .ex, .all]) 𝒜₁ ℬ₁)
    (hwin₂ : SpoilerWinsWithPattern L (P ++ [.all, .all]) 𝒜₂ ℬ₂) :
    SpoilerWinsWithPattern L (P ++ [.all, .ex, .all]) 𝒜 ℬ := by
  have hsub : List.Sublist (P ++ [.all, .all]) (P ++ [.all, .ex, .all]) :=
    (List.Sublist.refl P).append
      (.cons_cons Quantifier.all (.cons Quantifier.ex (.cons_cons Quantifier.all .slnil)))
  rw [hA, hB]
  exact parallelPlay_preseparated hwin₁ (hwin₂.of_sublist hsub) h12 h21

/-! ### The `CMA` quantifier pattern and `q*` functions -/

/-- The quantifier pattern of the `CMA` strategy for `MSL_{Q, q*_Q(ℓ)}(ℓ)` (Section 4.2). -/
def cmaPattern : Quantifier → ℕ → List Quantifier
  | .all, 0 => [.all]
  | .ex, 0 => [.ex, .all]
  | .all, 1 => [.all]
  | .ex, 1 => [.ex, .all]
  | .all, 2 => [.all, .all]
  | .ex, 2 => [.ex, .all]
  | .ex, ℓ + 3 => .ex :: cmaPattern .all ((ℓ + 4) / 2)
  | .all, ℓ + 3 => .all :: cmaPattern .ex ((ℓ + 3) / 2)
termination_by _ ℓ => ℓ

/-- The number of rounds `q*_∃(ℓ)` of the `CMA` strategy starting with an existential move. -/
@[expose] def qStarEx (ℓ : ℕ) : ℕ :=
  (cmaPattern .ex ℓ).length

/-- The number of rounds `q*_∀(ℓ)` of the `CMA` strategy starting with a universal move. -/
@[expose] def qStarAll (ℓ : ℕ) : ℕ :=
  (cmaPattern .all ℓ).length

/-- The minimum `q*(ℓ) = min(q*_∃(ℓ), q*_∀(ℓ))` (Section 4.3). -/
@[expose] def qStar (ℓ : ℕ) : ℕ :=
  min (qStarEx ℓ) (qStarAll ℓ)

@[simp]
theorem cmaPattern_all_zero : cmaPattern .all 0 = [.all] := by rw [cmaPattern]

@[simp]
theorem cmaPattern_ex_zero : cmaPattern .ex 0 = [.ex, .all] := by rw [cmaPattern]

@[simp]
theorem cmaPattern_all_one : cmaPattern .all 1 = [.all] := by rw [cmaPattern]

@[simp]
theorem cmaPattern_ex_one : cmaPattern .ex 1 = [.ex, .all] := by rw [cmaPattern]

@[simp]
theorem cmaPattern_all_two : cmaPattern .all 2 = [.all, .all] := by rw [cmaPattern]

@[simp]
theorem cmaPattern_ex_two : cmaPattern .ex 2 = [.ex, .all] := by rw [cmaPattern]

@[simp]
theorem qStarAll_one : qStarAll 1 = 1 := by simp [qStarAll]

@[simp]
theorem qStarEx_one : qStarEx 1 = 2 := by simp [qStarEx]

@[simp]
theorem qStarAll_two : qStarAll 2 = 2 := by simp [qStarAll]

@[simp]
theorem qStarEx_two : qStarEx 2 = 2 := by simp [qStarEx]

@[simp]
theorem qStarAll_three : qStarAll 3 = 3 := by simp [qStarAll, cmaPattern]

@[simp]
theorem qStarEx_three : qStarEx 3 = 3 := by simp [qStarEx, cmaPattern]

@[simp]
theorem qStarAll_four : qStarAll 4 = 3 := by simp [qStarAll, cmaPattern]

theorem cmaPattern_head? (Q : Quantifier) (ℓ : ℕ) :
    (cmaPattern Q ℓ).head? = some Q := by
  cases Q <;> cases ℓ with
  | zero => simp
  | succ ℓ =>
    cases ℓ with
    | zero => simp
    | succ ℓ =>
      cases ℓ with
      | zero => simp
      | succ ℓ => simp [cmaPattern]

theorem cmaPattern_ex_ge_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cmaPattern .ex ℓ = .ex :: cmaPattern .all ((ℓ + 1) / 2) := by
  match ℓ, hℓ with
  | 2, _ => simp
  | n + 3, _ => simp [cmaPattern]

theorem cmaPattern_all_ge_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    cmaPattern .all ℓ = .all :: cmaPattern .ex (ℓ / 2) := by
  match ℓ, hℓ with
  | n + 3, _ => simp [cmaPattern]

theorem qStarEx_eq_succ_qStarAll {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    qStarEx ℓ = qStarAll ((ℓ + 1) / 2) + 1 := by
  simp [qStarEx, qStarAll, cmaPattern_ex_ge_two hℓ]

theorem qStarAll_eq_succ_qStarEx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    qStarAll ℓ = qStarEx (ℓ / 2) + 1 := by
  simp [qStarAll, qStarEx, cmaPattern_all_ge_three hℓ]

/-- **Lemma `lem:q*-vals`**: base values and recursive equations for `q*_∀` and `q*_∃`. -/
theorem qStar_vals :
    qStarAll 1 = 1 ∧ qStarEx 1 = 2 ∧ qStarAll 2 = 2 ∧
    (∀ ℓ ≥ 1, qStarEx (2 * ℓ) = qStarAll ℓ + 1) ∧
    (∀ ℓ ≥ 1, qStarEx (2 * ℓ + 1) = qStarAll (ℓ + 1) + 1) ∧
    (∀ ℓ ≥ 2, qStarAll (2 * ℓ) = qStarEx ℓ + 1) ∧
    (∀ ℓ ≥ 1, qStarAll (2 * ℓ + 1) = qStarEx ℓ + 1) := by
  refine ⟨qStarAll_one, qStarEx_one, qStarAll_two, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [qStarEx_eq_succ_qStarAll (by omega)]
    congr 2; omega
  · intro ℓ hℓ
    rw [qStarEx_eq_succ_qStarAll (by omega)]
    congr 2; omega
  · intro ℓ hℓ
    rw [qStarAll_eq_succ_qStarEx (by omega)]
    congr 2; omega
  · intro ℓ hℓ
    rw [qStarAll_eq_succ_qStarEx (by omega)]
    congr 2; omega

/-- **Claim `claim:q*inductionseparate`**: decoupled recurrences for `q*_∃` and `q*_∀`. -/
theorem qStar_induction_separate :
    (∀ ℓ ≥ 5, qStarEx ℓ = 2 + qStarEx ((ℓ + 1) / 4)) ∧
    (∀ ℓ ≥ 3, qStarAll ℓ = 2 + qStarAll ((ℓ + 2) / 4)) := by
  constructor
  · intro ℓ hℓ
    rw [qStarEx_eq_succ_qStarAll (by omega), qStarAll_eq_succ_qStarEx (by omega)]
    have hdiv : (ℓ + 1) / 2 / 2 = (ℓ + 1) / 4 := by omega
    rw [hdiv]
    omega
  · intro ℓ hℓ
    rw [qStarAll_eq_succ_qStarEx (by omega)]
    by_cases h4 : ℓ < 4
    · obtain rfl : ℓ = 3 := by omega
      simp
    · rw [qStarEx_eq_succ_qStarAll (by omega)]
      have hdiv : (ℓ / 2 + 1) / 2 = (ℓ + 2) / 4 := by omega
      rw [hdiv]
      omega

/-- **Proposition `prop:q*-powers-of-two`**: `q*_∀` and `q*_∃` increase by `1` at each power of
two. -/
theorem qStar_powers_of_two :
    (∀ k ≥ 1, qStarAll (2 ^ k) = qStarAll (2 ^ (k - 1)) + 1) ∧
    (∀ k ≥ 2, qStarEx (2 ^ k) = qStarEx (2 ^ (k - 1)) + 1) := by
  have hall : ∀ k ≥ 1, qStarAll (2 ^ k) = k + 1 := by
    intro k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k, hk with
      | 1, _ => simp
      | 2, _ => simp
      | m + 3, _ =>
        have h3 : 3 ≤ 2 ^ (m + 3) := by
          have : 8 ≤ 2 ^ (m + 3) := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [qStar_induction_separate.2 _ h3]
        have hdiv : (2 ^ (m + 3) + 2) / 4 = 2 ^ (m + 1) := by
          have hpow : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
          omega
        rw [hdiv, ih (m + 1) (by omega) (by omega)]
        omega
  have hex : ∀ k ≥ 1, qStarEx (2 ^ k) = k + 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [qStarEx_eq_succ_qStarAll h2]
    have hdiv : (2 ^ (m + 1) + 1) / 2 = 2 ^ m := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [hdiv]
    cases m with
    | zero => simp
    | succ m' => rw [hall (m' + 1) (by omega)]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m' => rw [hall (m' + 2) (by omega), hall (m' + 1) (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, hex (m + 1) (by omega), hex m (by omega)]

theorem qStarAll_pow_two {k : ℕ} (hk : 1 ≤ k) : qStarAll (2 ^ k) = k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have h := qStar_powers_of_two.1 (m' + 2) (by omega)
      have hsub : m' + 2 - 1 = m' + 1 := by omega
      rw [hsub] at h
      rw [h, ih (by omega)]

theorem qStarEx_pow_two {k : ℕ} (hk : 1 ≤ k) : qStarEx (2 ^ k) = k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have h := qStar_powers_of_two.2 (m' + 2) (by omega)
      have hsub : m' + 2 - 1 = m' + 1 := by omega
      rw [hsub] at h
      rw [h, ih (by omega)]

theorem qStar_mono_and_step :
    ∀ ℓ ≥ 1,
      qStarEx ℓ ≤ qStarEx (ℓ + 1) ∧ qStarEx (ℓ + 1) ≤ qStarEx ℓ + 1 ∧
      qStarAll ℓ ≤ qStarAll (ℓ + 1) ∧ qStarAll (ℓ + 1) ≤ qStarAll ℓ + 1 := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro hℓ
    match ℓ, hℓ with
    | 1, _ => simp
    | 2, _ => simp
    | n + 3, _ =>
      have hex1 := qStarEx_eq_succ_qStarAll (ℓ := n + 3) (by omega)
      have hex2 := qStarEx_eq_succ_qStarAll (ℓ := n + 3 + 1) (by omega)
      have hall1 := qStarAll_eq_succ_qStarEx (ℓ := n + 3) (by omega)
      have hall2 := qStarAll_eq_succ_qStarEx (ℓ := n + 3 + 1) (by omega)
      have hstepA : qStarAll ((n + 3 + 1) / 2) ≤ qStarAll ((n + 3 + 1 + 1) / 2) ∧
          qStarAll ((n + 3 + 1 + 1) / 2) ≤ qStarAll ((n + 3 + 1) / 2) + 1 := by
        by_cases heq : (n + 3 + 1 + 1) / 2 = (n + 3 + 1) / 2
        · rw [heq]; omega
        · have hsucc : (n + 3 + 1 + 1) / 2 = (n + 3 + 1) / 2 + 1 := by omega
          rw [hsucc]
          have hih := ih ((n + 3 + 1) / 2) (by omega) (by omega)
          exact ⟨hih.2.2.1, hih.2.2.2⟩
      have hstepE : qStarEx ((n + 3) / 2) ≤ qStarEx ((n + 3 + 1) / 2) ∧
          qStarEx ((n + 3 + 1) / 2) ≤ qStarEx ((n + 3) / 2) + 1 := by
        by_cases heq : (n + 3 + 1) / 2 = (n + 3) / 2
        · rw [heq]; omega
        · have hsucc : (n + 3 + 1) / 2 = (n + 3) / 2 + 1 := by omega
          rw [hsucc]
          have hih := ih ((n + 3) / 2) (by omega) (by omega)
          exact ⟨hih.1, hih.2.1⟩
      omega

theorem qStarEx_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : qStarEx a ≤ qStarEx b := by
  induction hab with
  | refl => exact le_refl _
  | @step m hm ih => exact ih.trans (qStar_mono_and_step m (le_trans ha hm)).1

theorem qStarAll_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : qStarAll a ≤ qStarAll b := by
  induction hab with
  | refl => exact le_refl _
  | @step m hm ih => exact ih.trans (qStar_mono_and_step m (le_trans ha hm)).2.2.1

theorem qStar_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : qStar a ≤ qStar b :=
  min_le_min (qStarEx_mono ha hab) (qStarAll_mono ha hab)

theorem qStarEx_ge_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ≤ qStarEx ℓ :=
  (show 2 ≤ qStarEx 1 by simp).trans (qStarEx_mono (le_refl 1) hℓ)

theorem qStarAll_ge_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ qStarAll ℓ :=
  (show 1 ≤ qStarAll 1 by simp).trans (qStarAll_mono (le_refl 1) hℓ)

theorem qStarAll_ge_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 2 ≤ qStarAll ℓ :=
  (show 2 ≤ qStarAll 2 by simp).trans (qStarAll_mono (by omega) hℓ)

theorem qStar_ge_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ qStar ℓ := by
  have h1 := qStarEx_ge_two hℓ
  have h2 := qStarAll_ge_one hℓ
  unfold qStar
  omega

/-- Exact characterization of `cmaPattern`: alternating ending in `∀` when the parity matches the
leading quantifier, and alternating ending in `∀∀` otherwise. -/
theorem cmaPattern_shape :
    ∀ ℓ ≥ 1,
      cmaPattern .all ℓ =
        (if qStarAll ℓ % 2 = 1 then altEndingAll (qStarAll ℓ)
          else altEndingAllAll (qStarAll ℓ)) ∧
      cmaPattern .ex ℓ =
        (if qStarEx ℓ % 2 = 0 then altEndingAll (qStarEx ℓ)
          else altEndingAllAll (qStarEx ℓ)) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro hℓ
    match ℓ, hℓ with
    | 1, _ => simp [altEndingAll]
    | 2, _ => simp [altEndingAll, altEndingAllAll]
    | n + 3, _ =>
      have ihE := (ih ((n + 3) / 2) (by omega) (by omega)).2
      have ihA := (ih ((n + 3 + 1) / 2) (by omega) (by omega)).1
      constructor
      · rw [cmaPattern_all_ge_three (by omega), qStarAll_eq_succ_qStarEx (by omega), ihE]
        have hge2 : 2 ≤ qStarEx ((n + 3) / 2) := qStarEx_ge_two (by omega)
        split_ifs with h1 h2 h3
        · simp only [altEndingAll, h1, ↓reduceIte]
        · omega
        · omega
        · obtain ⟨m, hm⟩ : ∃ m, qStarEx ((n + 3) / 2) = m + 1 :=
            ⟨qStarEx ((n + 3) / 2) - 1, by omega⟩
          rw [hm, altEndingAllAll, altEndingAllAll]
          simp only [Nat.add_sub_cancel, altEndingAll, List.cons_append]
          split_ifs <;> first | rfl | omega
      · rw [cmaPattern_ex_ge_two (by omega), qStarEx_eq_succ_qStarAll (by omega), ihA]
        have hge2 : 2 ≤ qStarAll ((n + 3 + 1) / 2) := qStarAll_ge_two (by omega)
        split_ifs with h1 h2 h3
        · have hne : qStarAll ((n + 3 + 1) / 2) % 2 ≠ 0 := by omega
          simp only [altEndingAll, hne, ↓reduceIte]
        · omega
        · omega
        · obtain ⟨m, hm⟩ : ∃ m, qStarAll ((n + 3 + 1) / 2) = m + 1 :=
            ⟨qStarAll ((n + 3 + 1) / 2) - 1, by omega⟩
          rw [hm, altEndingAllAll, altEndingAllAll]
          simp only [Nat.add_sub_cancel, altEndingAll, List.cons_append]
          split_ifs <;> first | rfl | omega

theorem cmaPattern_sublist_succ (Q : Quantifier) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    List.Sublist (cmaPattern Q ℓ) (cmaPattern Q (ℓ + 1)) := by
  have hs1 := cmaPattern_shape ℓ hℓ
  have hs2 := cmaPattern_shape (ℓ + 1) (by omega)
  have hstep := qStar_mono_and_step ℓ hℓ
  cases Q with
  | all =>
    rw [hs1.1, hs2.1]
    rcases eq_or_lt_of_le hstep.2.2.1 with heq | hlt
    · rw [heq]
    · have hsucc : qStarAll (ℓ + 1) = qStarAll ℓ + 1 := by omega
      rw [hsucc]
      split_ifs with h1 h2 h3
      · omega
      · exact sublist_altEndingAll_altEndingAllAll _
      · have hge2 : 2 ≤ qStarAll ℓ := by
          have := qStarAll_ge_one hℓ; omega
        exact sublist_altEndingAllAll_altEndingAll hge2
      · omega
  | ex =>
    rw [hs1.2, hs2.2]
    rcases eq_or_lt_of_le hstep.1 with heq | hlt
    · rw [heq]
    · have hsucc : qStarEx (ℓ + 1) = qStarEx ℓ + 1 := by omega
      rw [hsucc]
      split_ifs with h1 h2 h3
      · omega
      · exact sublist_altEndingAll_altEndingAllAll _
      · exact sublist_altEndingAllAll_altEndingAll (qStarEx_ge_two hℓ)
      · omega

theorem cmaPattern_sublist_of_le (Q : Quantifier) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    List.Sublist (cmaPattern Q a) (cmaPattern Q b) := by
  induction hab with
  | refl => exact List.Sublist.refl _
  | @step m hm ih => exact ih.trans (cmaPattern_sublist_succ Q (le_trans ha hm))

/-- Parity relation between `qStarAll` and `qStarEx` needed for Theorem `thm:alternation1`. -/
private theorem qStarAll_jump_odd :
    ∀ m ≥ 1, qStarAll (m + 1) = qStarAll m + 1 → qStarAll m % 2 = 1 →
      qStarEx m = qStarAll m + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hjump hodd
    match m, hm with
    | 1, _ => simp
    | 2, _ => simp at hodd
    | k + 3, _ =>
      have h1 := qStar_induction_separate.2 (k + 3) (by omega)
      have h2 := qStar_induction_separate.2 (k + 3 + 1) (by omega)
      have hdiv_ne : (k + 3 + 2) / 4 ≠ (k + 3 + 1 + 2) / 4 := by
        intro heq
        rw [heq] at h1
        omega
      obtain ⟨j, hj⟩ : ∃ j, k + 3 = 4 * j + 1 := ⟨(k + 3) / 4, by omega⟩
      have hj1 : 1 ≤ j := by omega
      have ha1 : qStarAll (4 * j + 1) = 2 + qStarAll j := by
        have := qStar_induction_separate.2 (4 * j + 1) (by omega)
        have hd : (4 * j + 1 + 2) / 4 = j := by omega
        rwa [hd] at this
      have ha2 : qStarAll (4 * j + 1 + 1) = 2 + qStarAll (j + 1) := by
        have := qStar_induction_separate.2 (4 * j + 1 + 1) (by omega)
        have hd : (4 * j + 1 + 1 + 2) / 4 = j + 1 := by omega
        rwa [hd] at this
      have he1 : qStarEx (4 * j + 1) = 2 + qStarEx j := by
        have := qStar_induction_separate.1 (4 * j + 1) (by omega)
        have hd : (4 * j + 1 + 1) / 4 = j := by omega
        rwa [hd] at this
      rw [hj] at hjump hodd ⊢
      have ihj := ih j (by omega) hj1 (by omega) (by omega)
      omega

theorem qStar_parity_trichotomy :
    ∀ ℓ ≥ 1,
      qStarEx ℓ = qStarAll ℓ ∨
      (qStarAll ℓ % 2 = 1 ∧ qStarEx ℓ = qStarAll ℓ + 1) ∨
      (qStarEx ℓ % 2 = 0 ∧ qStarAll ℓ = qStarEx ℓ + 1) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro hℓ
    match ℓ, hℓ with
    | 1, _ => right; left; simp
    | 2, _ => left; simp
    | 3, _ => left; simp
    | n + 4, _ =>
      by_cases heven : (n + 4) % 2 = 0
      · obtain ⟨m, hm⟩ : ∃ m, n + 4 = 2 * m := ⟨(n + 4) / 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have he := qStar_vals.2.2.2.1 m (by omega)
        have ha := qStar_vals.2.2.2.2.2.1 m hm2
        have ihm := ih m (by omega) (by omega)
        rw [hm]
        rcases ihm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · obtain ⟨m, hm⟩ : ∃ m, n + 4 = 2 * m + 1 := ⟨(n + 4) / 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have he := qStar_vals.2.2.2.2.1 m (by omega)
        have ha := qStar_vals.2.2.2.2.2.2 m (by omega)
        have ihm := ih m (by omega) (by omega)
        have hstep := qStar_mono_and_step m (by omega)
        rw [hm]
        rcases eq_or_lt_of_le hstep.2.2.1 with hstay | hinc
        · rcases ihm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · have hjump : qStarAll (m + 1) = qStarAll m + 1 := by omega
          rcases ihm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hodd : qStarAll m % 2 = 1
            · have := qStarAll_jump_odd m (by omega) hjump hodd
              omega
            · omega
          · omega
          · have hodd : qStarAll m % 2 = 1 := by omega
            have := qStarAll_jump_odd m (by omega) hjump hodd
            omega

theorem qStar_optimal_cmaPattern {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (qStar ℓ % 2 = 1 → qStarAll ℓ = qStar ℓ ∧ cmaPattern .all ℓ = altEndingAll (qStar ℓ)) ∧
    (qStar ℓ % 2 = 0 → qStarEx ℓ = qStar ℓ ∧ cmaPattern .ex ℓ = altEndingAll (qStar ℓ)) := by
  have htri := qStar_parity_trichotomy ℓ hℓ
  have hsh := cmaPattern_shape ℓ hℓ
  constructor
  · intro hodd
    have hEq : qStarAll ℓ = qStar ℓ := by
      unfold qStar at hodd ⊢
      rcases htri with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine ⟨hEq, ?_⟩
    rw [hsh.1, hEq]
    simp only [hodd, ↓reduceIte]
  · intro heven
    have hEq : qStarEx ℓ = qStar ℓ := by
      unfold qStar at heven ⊢
      rcases htri with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine ⟨hEq, ?_⟩
    rw [hsh.2, hEq]
    simp only [heven, ↓reduceIte]

/-- Both `q*_∃(ℓ)` and `q*_∀(ℓ)` are bounded above by `r(ℓ) + 1 = Nat.log 2 ℓ + 2`. -/
theorem qStar_le_minQR_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    qStarEx ℓ ≤ minQR ℓ + 1 ∧ qStarAll ℓ ≤ minQR ℓ + 1 := by
  rw [minQR_eq hℓ]
  have hlt : ℓ < 2 ^ (Nat.log 2 ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ
  have hex : qStarEx ℓ ≤ qStarEx (2 ^ (Nat.log 2 ℓ + 1)) := qStarEx_mono hℓ hlt.le
  have hall : qStarAll ℓ ≤ qStarAll (2 ^ (Nat.log 2 ℓ + 1)) := qStarAll_mono hℓ hlt.le
  rw [qStarEx_pow_two (by omega)] at hex
  rw [qStarAll_pow_two (by omega)] at hall
  omega

end Papers.arxiv_2407_00688
