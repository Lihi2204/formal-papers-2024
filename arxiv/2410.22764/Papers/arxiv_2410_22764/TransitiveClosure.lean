module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Martens, Anton Wijs, "An Evaluation of
   Massively Parallel Algorithms for DFA Minimization", arXiv:2410.22764,
   https://arxiv.org/abs/2410.22764, DOI: https://doi.org/10.4204/EPTCS.409.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_22764.Defs

/-!
# Transitive Closure DFA Minimization (`arXiv:2410.22764`, Section 3.1, Algorithm 1)

This module formalizes Algorithm 1 (`\label{alg:fulltrans}`, `trans`, `main.tex:283-368`) of
Martens and Wijs, *An Evaluation of Massively Parallel Algorithms for DFA Minimization*
(`arXiv:2410.22764`).

## Main definitions

* `Papers.arxiv_2410_22764.apartInit` and `Papers.arxiv_2410_22764.reachInit`: initial
  apartness and product-graph adjacency relations on `V = Q × Q` (`main.tex:344-350`).
* `Papers.arxiv_2410_22764.reachIter` and `Papers.arxiv_2410_22764.apartIter`: state of the
  `Reach` and `Apart` matrices after `k` parallel squaring iterations (`main.tex:352-365`).
* `Papers.arxiv_2410_22764.transStable`: fixpoint termination predicate (`stable = true`).

## Main results

* `Papers.arxiv_2410_22764.trans_vertex_card` and
  `Papers.arxiv_2410_22764.trans_processor_card`:
  `|V| = n^2` and `|V|^3 = n^6` parallel processors (`main.tex:320-322`).
* `Papers.arxiv_2410_22764.reachIter_iff_word`: after `k` iterations, `Reach` captures paths in
  the product graph of length in `[1, 2^k]`.
* `Papers.arxiv_2410_22764.apartIter_iff_word`: after `k` iterations, `Apart` captures all state
  pairs distinguishable by a word of length at most `2^(k + 1) - 2`.
* `Papers.arxiv_2410_22764.not_apartIter_iff_stateEquiv_of_stable`: soundness and completeness
  of Algorithm 1 upon termination.
* `Papers.arxiv_2410_22764.transStable_of_card_le_pow` and
  `Papers.arxiv_2410_22764.transStable_log`: logarithmic `O(log n)` iteration bound.
* `Papers.arxiv_2410_22764.trans_quotient_isMinimal`: the quotient DFA defined by `¬ Apart` at
  termination is minimal under `AllReachable`.
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section TransitiveAlgorithm

universe u v

variable {Q : Type u} {α : Type v}

/-- Initial apartness matrix `Apart[(q, q')] := (q ∈ F ↔ q' ∉ F)` (`main.tex:346`). -/
def apartInit (A : DA.FinAcc Q α) (s : Q × Q) : Prop :=
  s.1 ∈ A.accept ↔ s.2 ∉ A.accept

/-- Initial product-graph edge relation `Reach[(q, q')][(δ(q, a), δ(q', a))]`
(`main.tex:290-291, 347-349`). -/
def reachInit (A : DA.FinAcc Q α) (s t : Q × Q) : Prop :=
  ∃ a : α, A.tr s.1 a = t.1 ∧ A.tr s.2 a = t.2

/-- One parallel squaring step on `Reach` (`main.tex:354-358`). -/
def reachStep (R : Q × Q → Q × Q → Prop) (s u : Q × Q) : Prop :=
  R s u ∨ ∃ t, R s t ∧ R t u

/-- One parallel propagation step on `Apart` using the updated `Reach` (`main.tex:359-364`). -/
def apartStep (R : Q × Q → Q × Q → Prop) (Ap : Q × Q → Prop) (s : Q × Q) : Prop :=
  Ap s ∨ ∃ t, R s t ∧ Ap t

/-- The `Reach` matrix of Algorithm 1 after `k` completed `while`-loop iterations. -/
def reachIter (A : DA.FinAcc Q α) : ℕ → Q × Q → Q × Q → Prop
  | 0 => reachInit A
  | k + 1 => reachStep (reachIter A k)

/-- The `Apart` array of Algorithm 1 after `k` completed `while`-loop iterations. -/
def apartIter (A : DA.FinAcc Q α) : ℕ → Q × Q → Prop
  | 0 => apartInit A
  | k + 1 => apartStep (reachIter A (k + 1)) (apartIter A k)

/-- Termination condition of Algorithm 1 (`stable = true` after iteration `k + 1`,
`main.tex:352-365`): no new pair is marked apart in the next iteration. -/
def transStable (A : DA.FinAcc Q α) (k : ℕ) : Prop :=
  ∀ s, apartIter A (k + 1) s ↔ apartIter A k s

@[simp]
theorem reachIter_zero (A : DA.FinAcc Q α) : reachIter A 0 = reachInit A := by rfl

@[simp]
theorem reachIter_succ (A : DA.FinAcc Q α) (k : ℕ) :
    reachIter A (k + 1) = reachStep (reachIter A k) := by rfl

@[simp]
theorem apartIter_zero (A : DA.FinAcc Q α) : apartIter A 0 = apartInit A := by rfl

@[simp]
theorem apartIter_succ (A : DA.FinAcc Q α) (k : ℕ) :
    apartIter A (k + 1) = apartStep (reachIter A (k + 1)) (apartIter A k) := by rfl

/-- The product graph has `|V| = n^2` nodes (`main.tex:296, 321-322`). -/
theorem trans_vertex_card [Fintype Q] :
    Fintype.card (Q × Q) = Fintype.card Q ^ 2 := by
  simp only [Fintype.card_prod, sq]

/-- The triple parallel loop `s, t, u ∈ V` uses `|V|^3 = n^6` processors (`main.tex:320-322`). -/
theorem trans_processor_card [Fintype Q] :
    Fintype.card ((Q × Q) × (Q × Q) × (Q × Q)) = Fintype.card Q ^ 6 := by
  simp only [Fintype.card_prod]
  ring

/-- Exact path-length characterization of `reachIter`: `reachIter A k s t` holds iff `t` is
reachable from `s` in the product graph via a nonempty word of length at most `2^k`. -/
theorem reachIter_iff_word (A : DA.FinAcc Q α) (k : ℕ) (s t : Q × Q) :
    reachIter A k s t ↔
      ∃ w : List α, 1 ≤ w.length ∧ w.length ≤ 2 ^ k ∧
        A.mtr s.1 w = t.1 ∧ A.mtr s.2 w = t.2 := by
  induction k generalizing s t with
  | zero =>
    constructor
    · rintro ⟨a, h1, h2⟩
      exact ⟨[a], by simp, by simp, h1, h2⟩
    · rintro ⟨w, hge, hle, h1, h2⟩
      cases w with
      | nil => simp at hge
      | cons a u =>
        cases u with
        | nil => exact ⟨a, h1, h2⟩
        | cons b v =>
          simp only [List.length_cons, pow_zero] at hle
          omega
  | succ k ih =>
    constructor
    · rintro (h | ⟨u, hsu, hut⟩)
      · obtain ⟨w, hge, hle, h1, h2⟩ := (ih s t).mp h
        refine ⟨w, hge, Nat.le_trans hle ?_, h1, h2⟩
        exact Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      · obtain ⟨w₁, hge₁, hle₁, h1₁, h2₁⟩ := (ih s u).mp hsu
        obtain ⟨w₂, hge₂, hle₂, h1₂, h2₂⟩ := (ih u t).mp hut
        refine ⟨w₁ ++ w₂, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · simp only [List.length_append, pow_succ]; omega
        · rw [FLTS.mtr_append_eq, h1₁, h1₂]
        · rw [FLTS.mtr_append_eq, h2₁, h2₂]
    · rintro ⟨w, hge, hle, h1, h2⟩
      by_cases hshort : w.length ≤ 2 ^ k
      · exact Or.inl ((ih s t).mpr ⟨w, hge, hshort, h1, h2⟩)
      · right
        let w₁ := w.take (2 ^ k)
        let w₂ := w.drop (2 ^ k)
        let u : Q × Q := (A.mtr s.1 w₁, A.mtr s.2 w₁)
        refine ⟨u, (ih s u).mpr ?_, (ih u t).mpr ?_⟩
        · refine ⟨w₁, ?_, ?_, rfl, rfl⟩
          · have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
            simp only [w₁, List.length_take]
            omega
          · simp only [w₁, List.length_take]
            exact Nat.min_le_left _ _
        · refine ⟨w₂, ?_, ?_, ?_, ?_⟩
          · simp only [w₂, List.length_drop]; omega
          · simp only [w₂, List.length_drop, pow_succ] at hle ⊢; omega
          · rw [← FLTS.mtr_append_eq, List.take_append_drop]; exact h1
          · rw [← FLTS.mtr_append_eq, List.take_append_drop]; exact h2

/-- Exact distinguishing-word characterization of `apartIter`: after `k` iterations,
`apartIter A k s` holds iff `s` is distinguished by a word of length at most `2^(k + 1) - 2`. -/
theorem apartIter_iff_word (A : DA.FinAcc Q α) (k : ℕ) (s : Q × Q) :
    apartIter A k s ↔
      ∃ w : List α, w.length ≤ 2 ^ (k + 1) - 2 ∧
        (A.mtr s.1 w ∈ A.accept ↔ A.mtr s.2 w ∉ A.accept) := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro h
      exact ⟨[], by simp, h⟩
    · rintro ⟨w, hle, hdiff⟩
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hle)
      subst hnil
      exact hdiff
  | succ k ih =>
    have hpow : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
      simpa using this
    constructor
    · rintro (h | ⟨t, hst, ht⟩)
      · obtain ⟨w, hle, hdiff⟩ := (ih s).mp h
        refine ⟨w, Nat.le_trans hle ?_, hdiff⟩
        have : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        omega
      · obtain ⟨w₁, _, hle₁, h1, h2⟩ := (reachIter_iff_word A (k + 1) s t).mp hst
        obtain ⟨w₂, hle₂, hdiff⟩ := (ih t).mp ht
        refine ⟨w₁ ++ w₂, ?_, ?_⟩
        · simp only [List.length_append, pow_succ] at hle₁ hle₂ ⊢
          omega
        · simpa only [FLTS.mtr_append_eq, h1, h2] using hdiff
    · rintro ⟨w, hle, hdiff⟩
      by_cases hshort : w.length ≤ 2 ^ (k + 1) - 2
      · exact Or.inl ((ih s).mpr ⟨w, hshort, hdiff⟩)
      · right
        let d := w.length - (2 ^ (k + 1) - 2)
        let w₁ := w.take d
        let w₂ := w.drop d
        let t : Q × Q := (A.mtr s.1 w₁, A.mtr s.2 w₁)
        have hd_ge : 1 ≤ d := by omega
        have hd_le : d ≤ 2 ^ (k + 1) := by
          have : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
          omega
        have hd_w : d ≤ w.length := Nat.sub_le _ _
        refine ⟨t, (reachIter_iff_word A (k + 1) s t).mpr ?_, (ih t).mpr ?_⟩
        · refine ⟨w₁, ?_, ?_, rfl, rfl⟩
          · simp only [w₁, List.length_take, Nat.min_eq_left hd_w]; exact hd_ge
          · simp only [w₁, List.length_take, Nat.min_eq_left hd_w]; exact hd_le
        · refine ⟨w₂, ?_, ?_⟩
          · simp only [w₂, List.length_drop]; omega
          · simpa only [t, ← FLTS.mtr_append_eq, w₁, w₂, List.take_append_drop] using hdiff

/-- Non-apartness after `k` iterations of Algorithm 1 is exactly `(2^(k + 1) - 2)`-step
indistinguishability. -/
theorem not_apartIter_iff_kStepEquiv (A : DA.FinAcc Q α) (k : ℕ) (q₁ q₂ : Q) :
    ¬ apartIter A k (q₁, q₂) ↔ KStepEquiv A (2 ^ (k + 1) - 2) q₁ q₂ := by
  rw [apartIter_iff_word, kStepEquiv_iff]
  constructor
  · intro h w hw
    by_contra hne
    apply h
    refine ⟨w, hw, ?_⟩
    by_cases h1 : A.mtr q₁ w ∈ A.accept <;> by_cases h2 : A.mtr q₂ w ∈ A.accept <;> simp_all
  · rintro h ⟨w, hw, hdiff⟩
    have heq := h w hw
    tauto

/-- Soundness and completeness of Algorithm 1 (`trans`, `main.tex:314-317, 352-365`): once `Apart`
stabilizes, `¬ apartIter A k (q₁, q₂)` coincides exactly with `StateEquiv A q₁ q₂`. -/
theorem not_apartIter_iff_stateEquiv_of_stable (A : DA.FinAcc Q α) (k : ℕ)
    (hstable : transStable A k) (q₁ q₂ : Q) :
    ¬ apartIter A k (q₁, q₂) ↔ StateEquiv A q₁ q₂ := by
  have hstep : ∀ x y, KStepEquiv A (2 ^ (k + 1) - 2) x y →
      KStepEquiv A (2 ^ (k + 1) - 2 + 1) x y := by
    intro x y hxy
    have hna : ¬ apartIter A k (x, y) := (not_apartIter_iff_kStepEquiv A k x y).mpr hxy
    have hna' : ¬ apartIter A (k + 1) (x, y) := fun h ↦ hna ((hstable (x, y)).mp h)
    have hk' : KStepEquiv A (2 ^ (k + 2) - 2) x y :=
      (not_apartIter_iff_kStepEquiv A (k + 1) x y).mp hna'
    have hpow : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
      simpa using this
    have hle : 2 ^ (k + 1) - 2 + 1 ≤ 2 ^ (k + 2) - 2 := by
      have : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
      omega
    exact hk'.antitone hle
  rw [not_apartIter_iff_kStepEquiv]
  exact kStepEquiv_eq_stateEquiv_of_stable A (2 ^ (k + 1) - 2) hstep q₁ q₂

/-- Whenever `|Q| ≤ 2^(k + 1)`, Algorithm 1 has already stabilized and computed exact state
equivalence. -/
theorem not_apartIter_iff_stateEquiv_of_card_le_pow [Fintype Q] (A : DA.FinAcc Q α) (k : ℕ)
    (hk : Fintype.card Q ≤ 2 ^ (k + 1)) (q₁ q₂ : Q) :
    ¬ apartIter A k (q₁, q₂) ↔ StateEquiv A q₁ q₂ := by
  rw [not_apartIter_iff_kStepEquiv]
  constructor
  · intro h
    exact (kStepEquiv_card_sub_two_iff_stateEquiv A q₁ q₂).mp (h.antitone (by omega))
  · intro h
    exact h.toKStepEquiv _

/-- Termination bound for Algorithm 1: `transStable A k` holds whenever `|Q| ≤ 2^(k + 1)`. -/
theorem transStable_of_card_le_pow [Fintype Q] (A : DA.FinAcc Q α) (k : ℕ)
    (hk : Fintype.card Q ≤ 2 ^ (k + 1)) :
    transStable A k := by
  intro ⟨q₁, q₂⟩
  have hk1 : Fintype.card Q ≤ 2 ^ (k + 2) :=
    Nat.le_trans hk (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h0 := not_apartIter_iff_stateEquiv_of_card_le_pow A k hk q₁ q₂
  have h1 := not_apartIter_iff_stateEquiv_of_card_le_pow A (k + 1) hk1 q₁ q₂
  tauto

/-- Logarithmic iteration bound for Algorithm 1 (`main.tex:284-285, 319, 995-996`): `trans`
stabilizes within `⌊log₂ n⌋` squaring iterations (hence terminates after at most `⌊log₂ n⌋ + 1`
iterations including the final stability check). -/
theorem transStable_log [Fintype Q] (A : DA.FinAcc Q α) :
    transStable A (Nat.log 2 (Fintype.card Q)) := by
  apply transStable_of_card_le_pow
  by_cases h0 : Fintype.card Q = 0
  · simp [h0]
  · exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Fintype.card Q))

/-- Exact state equivalence computed by `trans` at `k = ⌊log₂ n⌋`. -/
theorem not_apartIter_log_iff_stateEquiv [Fintype Q] (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    ¬ apartIter A (Nat.log 2 (Fintype.card Q)) (q₁, q₂) ↔ StateEquiv A q₁ q₂ :=
  not_apartIter_iff_stateEquiv_of_stable A _ (transStable_log A) q₁ q₂

end TransitiveAlgorithm

section TransMinimality

variable {Q : Type} {α : Type}

/-- Upon stabilization of Algorithm 1, `fun q₁ q₂ ↦ ¬ apartIter A k (q₁, q₂)` is a congruence on
`A`. -/
theorem trans_isCongruence_of_stable (A : DA.FinAcc Q α) (k : ℕ) (hstable : transStable A k) :
    IsCongruence A (fun q₁ q₂ ↦ ¬ apartIter A k (q₁, q₂)) := by
  have hiff := not_apartIter_iff_stateEquiv_of_stable A k hstable
  refine ⟨⟨fun q ↦ (hiff q q).mpr (StateEquiv.refl A q),
    fun h ↦ (hiff _ _).mpr ((hiff _ _).mp h).symm,
    fun h₁ h₂ ↦ (hiff _ _).mpr (((hiff _ _).mp h₁).trans ((hiff _ _).mp h₂))⟩, ?_, ?_⟩
  · intro q₁ q₂ h
    exact ((hiff q₁ q₂).mp h).accept_iff
  · intro q₁ q₂ a h
    exact (hiff _ _).mpr (((hiff q₁ q₂).mp h).tr a)

/-- Minimality of the quotient DFA output by Algorithm 1 (`main.tex:315-317, 339`) under
`AllReachable A`. -/
theorem trans_quotient_isMinimal (A : DA.FinAcc Q α) (hreach : AllReachable A)
    (k : ℕ) (hstable : transStable A k) :
    (quotientBy A (fun q₁ q₂ ↦ ¬ apartIter A k (q₁, q₂))
      (trans_isCongruence_of_stable A k hstable)).IsMinimalAutomaton (Acceptor.language A) :=
  quotientBy_isMinimal_of_iff_stateEquiv A hreach _ _
    (not_apartIter_iff_stateEquiv_of_stable A k hstable)

end TransMinimality

end Papers.arxiv_2410_22764
