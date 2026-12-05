module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.Lazy

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Upper Bound for the Online `k`-Attractor Problem

Formalizes Section 5.1 of Philip Whittington, *"Online String Attractors"* (`arXiv:2407.15599`):
* **Lemma `lemma:kgap`** (`main.tex:583-591`): if `Lazy_k` leaves no gap of `k - 1` consecutive
  unmarked positions, then `Lazy_k(T) = Lazy_{k-1}(T)`.
* **Lemma `lemma:onlineupper`** (`main.tex:593-632`): `Lazy` is strictly `k`-competitive for both
  the online `k`-attractor problem and the online sharp `k`-attractor problem.

## Main definitions

* `Papers.arxiv_2407_15599.HasUnmarkedGap`: existence of `k - 1` consecutive unmarked positions
  in `T`.

## Main results

* `Papers.arxiv_2407_15599.lazyKAttractor_eq_pred_of_not_hasUnmarkedGap`: Lemma `lemma:kgap`
  (`main.tex:583-591`).
* `Papers.arxiv_2407_15599.card_lazyKAttractor_le_mul_min`,
  `Papers.arxiv_2407_15599.isStrictlyCompetitiveK_lazyKAlg`: Lemma `lemma:onlineupper`
  (`main.tex:593-632`).
* `Papers.arxiv_2407_15599.card_lazySharpKAttractor_le_mul_min`,
  `Papers.arxiv_2407_15599.isStrictlyCompetitiveSharpK_lazySharpKAlg`: strict `k`-competitiveness
  of `Lazy` for the online sharp `k`-attractor problem (`main.tex:549-550`).
-/

public section

namespace Papers.arxiv_2407_15599

section ScopeUpperBound

variable {α : Type*}

/-- `Γ` leaves a block of at least `k - 1` consecutive unmarked positions inside `T`
(`main.tex:585`). For `T ≠ []` and `k ≥ 1`, `Lazy_k` always marks position `0`, so any such block
occurs between two markings or after the last marking. -/
def HasUnmarkedGap (k : ℕ) (T : List α) (Γ : Finset ℕ) : Prop :=
  ∃ g : ℕ, g + (k - 1) ≤ T.length ∧ ∀ i, g ≤ i → i < g + (k - 1) → i ∉ Γ

theorem hasUnmarkedGap_iff {k : ℕ} {T : List α} {Γ : Finset ℕ} :
    HasUnmarkedGap k T Γ ↔
      ∃ g : ℕ, g + (k - 1) ≤ T.length ∧ ∀ i, g ≤ i → i < g + (k - 1) → i ∉ Γ :=
  Iff.rfl

variable [DecidableEq α]

/-- For `k ≥ 1` and `T ≠ []`, `Lazy_k` always marks position `0`. -/
theorem zero_mem_lazyKState {k : ℕ} (hk : 1 ≤ k) {T : List α} (hT : 1 ≤ T.length)
    {m : ℕ} (hm : 1 ≤ m) : 0 ∈ (lazyKState k T m).1 := by
  have h1 : 0 ∈ (lazyKState k T 1).1 := by
    rw [lazyKState_one_of_pos hk hT]
    simp
  exact lazyKState_mono_marks k T hm h1

theorem zero_mem_lazyKAttractor {k : ℕ} (hk : 1 ≤ k) {T : List α} (hT : 1 ≤ T.length) :
    0 ∈ lazyKAttractor k T :=
  zero_mem_lazyKState hk hT hT

/-- **Lemma `lemma:kgap` (`main.tex:583-591`)**: if `k ≥ 2` and `Lazy_k(T)` has no run of `k - 1`
consecutive unmarked positions, then `Lazy_k(T) = Lazy_{k-1}(T)`. -/
theorem lazyKAttractor_eq_pred_of_not_hasUnmarkedGap {k : ℕ} (hk : 2 ≤ k) (T : List α)
    (hgap : ¬ HasUnmarkedGap k T (lazyKAttractor k T)) :
    lazyKAttractor k T = lazyKAttractor (k - 1) T := by
  suffices ∀ m ≤ T.length, lazyKState k T m = lazyKState (k - 1) T m by
    exact congrArg Prod.fst (this T.length le_rfl)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (by omega)
    have hk0 : k ≠ 0 := by omega
    have hk10 : k - 1 ≠ 0 := by omega
    have hmT : m < T.length := by omega
    simp only [lazyKState_succ, hk0, hk10, ↓reduceIte, hmT, ← ih']
    cases h2 : (lazyKState k T m).2 with
    | none =>
      have hm0 : m = 0 := by
        by_contra hne
        have hinv := lazyKState_inv k T m
        rw [h2] at hinv
        have h0 : 0 ∈ (lazyKState k T m).1 :=
          zero_mem_lazyKState (by omega) (by omega) (by omega)
        rw [hinv.2] at h0
        exact Finset.notMem_empty 0 h0
      subst hm0
      have hsub1 : 0 + 1 - k = 0 := by omega
      have hsub2 : 0 + 1 - (k - 1) = 0 := by omega
      simp [hsub1, hsub2]
    | some j =>
      have hinv := lazyKState_inv k T m
      rw [h2] at hinv
      have hj_lt : j < m := (hinv.1 j hinv.2.1).1
      -- No gap of `k - 1` unmarked positions in `(j, m)` forces `m - j ≤ k - 1`.
      have hmj : m ≤ j + (k - 1) := by
        by_contra hgt
        refine hgap ⟨j + 1, by omega, fun i hi1 hi2 hi_mem ↦ ?_⟩
        have hi_lt_m : i < m := by omega
        have hi_m : i ∈ (lazyKState k T m).1 := by
          rw [← lazyKState_filter_lt k T (by omega : m ≤ T.length)]
          exact Finset.mem_filter.mpr ⟨hi_mem, hi_lt_m⟩
        have hij : i ≤ j := hinv.2.2 i hi_m
        omega
      have hmax1 : max (j + 1) (m + 1 - k) = j + 1 := max_eq_left (by omega)
      have hmax2 : max (j + 1) (m + 1 - (k - 1)) = j + 1 := max_eq_left (by omega)
      simp [hmax1, hmax2]

/-- Base case `k = 1` of Lemma `lemma:onlineupper`: `Lazy_1` marks each distinct symbol once, so
`|Lazy_1(T)| ≤ γ_1*(T)`. -/
private theorem card_lazyKAttractor_one_le (T : List α) :
    (lazyKAttractor 1 T).card ≤ minKAttractorSize 1 T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor 1 T
  rw [← hcard]
  have hinj : Set.InjOn (fun m ↦ subword T m 1) (lazyKAttractor 1 T) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    dsimp only at hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm₂_lt : m₂ < T.length := ((lazyKState_inv 1 T T.length).1 m₂ hm₂).2
      have hnov₂ := lazyKState_mem_novel hm₂_lt hm₂
      have hnot_inf : ¬ (subword T m₂ 1 <:+: T.take m₂) := by
        have h := hnov₂.2.2.2.2.2
        have hinv := lazyKState_inv 1 T m₂
        cases h2 : (lazyKState 1 T m₂).2 with
        | none =>
          simp only [h2, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h
          exact h
        | some j =>
          rw [h2] at hinv
          have hj : j < m₂ := (hinv.1 j hinv.2.1).1
          simp only [h2, Nat.add_sub_cancel, max_eq_right (show j + 1 ≤ m₂ by omega),
            Nat.add_sub_cancel_left] at h
          exact h
      have hocc₁ : IsOccurrence T (subword T m₁ 1) m₁ :=
        isOccurrence_subword (by have := ((lazyKState_inv 1 T T.length).1 m₁ hm₁).2; omega)
      have hocc₂ : IsOccurrence T (subword T m₂ 1) m₁ := hEq ▸ hocc₁
      have hlen : (subword T m₂ 1).length = 1 := subword_length (by omega)
      exact hnot_inf (hocc₂.take (by omega)).isInfix
    · have hm₁_lt : m₁ < T.length := ((lazyKState_inv 1 T T.length).1 m₁ hm₁).2
      have hnov₁ := lazyKState_mem_novel hm₁_lt hm₁
      have hnot_inf : ¬ (subword T m₁ 1 <:+: T.take m₁) := by
        have h := hnov₁.2.2.2.2.2
        have hinv := lazyKState_inv 1 T m₁
        cases h2 : (lazyKState 1 T m₁).2 with
        | none =>
          simp only [h2, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h
          exact h
        | some j =>
          rw [h2] at hinv
          have hj : j < m₁ := (hinv.1 j hinv.2.1).1
          simp only [h2, Nat.add_sub_cancel, max_eq_right (show j + 1 ≤ m₁ by omega),
            Nat.add_sub_cancel_left] at h
          exact h
      have hocc₂ : IsOccurrence T (subword T m₂ 1) m₂ :=
        isOccurrence_subword (by have := ((lazyKState_inv 1 T T.length).1 m₂ hm₂).2; omega)
      have hocc₁ : IsOccurrence T (subword T m₁ 1) m₂ := hEq.symm ▸ hocc₂
      have hlen : (subword T m₁ 1).length = 1 := subword_length (by omega)
      exact hnot_inf (hocc₁.take (by omega)).isInfix
  have hmaps : ∀ m ∈ lazyKAttractor 1 T, subword T m 1 ∈ distinctSubwords 1 T := by
    intro m hm
    have hm_lt : m < T.length := ((lazyKState_inv 1 T T.length).1 m hm).2
    rw [mem_distinctSubwords_iff]
    exact ⟨subword_length (by omega), subword_isInfix T m 1⟩
  have hle_sub : (lazyKAttractor 1 T).card ≤ (distinctSubwords 1 T).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hrel := card_distinctSubwords_le_mul_card_of_isSharpKAttractor le_rfl (hΓ.toSharp le_rfl)
  omega

/-- **Lemma `lemma:onlineupper` (`main.tex:593-632`)**, exact natural-number form: for every `k`
and every string `T`, `|Lazy_k(T)| ≤ k · γ_k*(T)`. -/
theorem card_lazyKAttractor_le_mul_min (k : ℕ) (T : List α) :
    (lazyKAttractor k T).card ≤ k * minKAttractorSize k T := by
  induction k with
  | zero => simp [lazyKAttractor_zero]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using card_lazyKAttractor_one_le T
    · have hk2 : 2 ≤ k + 1 := by omega
      by_cases hgap : HasUnmarkedGap (k + 1) T (lazyKAttractor (k + 1) T)
      · -- There exists a gap of `k` consecutive unmarked positions; pick the leftmost `g`.
        classical
        let P : ℕ → Prop := fun g ↦ g + k ≤ T.length ∧
          ∀ i, g ≤ i → i < g + k → i ∉ lazyKAttractor (k + 1) T
        have hP : ∃ g, P g := hgap
        let g := Nat.find hP
        have hg_spec : P g := Nat.find_spec hP
        have hg_leT : g + k ≤ T.length := hg_spec.1
        have hg_unmarked : ∀ i, g ≤ i → i < g + k → i ∉ lazyKAttractor (k + 1) T := hg_spec.2
        have hg_pos : 1 ≤ g := by
          by_contra hg0
          have hg_eq : g = 0 := by omega
          have hT1 : 1 ≤ T.length := by omega
          exact hg_unmarked 0 (by omega) (by omega) (zero_mem_lazyKAttractor (by omega) hT1)
        -- Map each mark `m` to its rightward extension `RE` (if `m < g`) or leftward extension
        -- `LE` (if `m ≥ g + k`).
        let a : ℕ → ℕ := fun m ↦ match (lazyKState (k + 1) T m).2 with
          | none => m + 1 - (k + 1)
          | some j => max (j + 1) (m + 1 - (k + 1))
        let extK : ℕ → List α := fun m ↦
          if m < g then subword T (a m) (k + 1)
          else subword T (m - k) (k + 1)
        have hmaps : ∀ m ∈ lazyKAttractor (k + 1) T, extK m ∈ distinctSubwords (k + 1) T := by
          intro m hm
          have hm_lt : m < T.length := ((lazyKState_inv (k + 1) T T.length).1 m hm).2
          have hnov := lazyKState_mem_novel hm_lt hm
          have ha_le : a m ≤ m := hnov.2.2.1
          rw [mem_distinctSubwords_iff]
          by_cases hmg : m < g
          · simp only [extK, hmg, ↓reduceIte]
            exact ⟨subword_length (by omega), subword_isInfix T (a m) (k + 1)⟩
          · simp only [extK, hmg, ↓reduceIte]
            have hmgk : g + k ≤ m := by
              by_contra hlt
              exact hg_unmarked m (by omega) (by omega) hm
            exact ⟨subword_length (by omega), subword_isInfix T (m - k) (k + 1)⟩
        have hinj : Set.InjOn extK (lazyKAttractor (k + 1) T) := by
          -- Helper: if `m₁ < m₂` are both marks, `extK m₁ = extK m₂` contradicts novelty at `m₂`.
          have hne_lt : ∀ m₁ ∈ lazyKAttractor (k + 1) T, ∀ m₂ ∈ lazyKAttractor (k + 1) T,
              m₁ < m₂ → extK m₁ ≠ extK m₂ := by
            intro m₁ hm₁ m₂ hm₂ hlt hEq
            have hm₁_lt : m₁ < T.length := ((lazyKState_inv (k + 1) T T.length).1 m₁ hm₁).2
            have hm₂_lt : m₂ < T.length := ((lazyKState_inv (k + 1) T T.length).1 m₂ hm₂).2
            have hnov₁ := lazyKState_mem_novel hm₁_lt hm₁
            have hnov₂ := lazyKState_mem_novel hm₂_lt hm₂
            have hm₁_prev : m₁ ∈ (lazyKState (k + 1) T m₂).1 := by
              rw [← lazyKState_filter_lt (k + 1) T hm₂_lt.le]
              exact Finset.mem_filter.mpr ⟨hm₁, hlt⟩
            have hm₁_lt_a₂ : m₁ < a m₂ := hnov₂.2.2.2.2.1 m₁ hm₁_prev
            set ℓ₂ := m₂ + 1 - a m₂
            have hℓ₂_le : ℓ₂ ≤ k + 1 := hnov₂.2.2.2.1
            have ha₂_le : a m₂ ≤ m₂ := hnov₂.2.2.1
            have ha₁_le : a m₁ ≤ m₁ := hnov₁.2.2.1
            have hnot_inf₂ : ¬ (subword T (a m₂) ℓ₂ <:+: T.take m₂) := hnov₂.2.2.2.2.2
            by_cases hm₁g : m₁ < g <;> by_cases hm₂g : m₂ < g
            · -- Both extended rightwards: `w_{m₂}` is a prefix of `RE(m₂) = RE(m₁)`.
              simp only [extK, hm₁g, hm₂g, ↓reduceIte] at hEq
              have hpre₂ := subword_eq_subword_of_eq (T := T) (i := a m₂) (l := k + 1)
                (a := 0) (b := ℓ₂) (by omega) (by omega)
              have hpre₁ := subword_eq_subword_of_eq (T := T) (i := a m₁) (l := k + 1)
                (a := 0) (b := ℓ₂) (by omega) (by omega)
              simp only [add_zero] at hpre₁ hpre₂
              have hw_eq : subword T (a m₁) ℓ₂ = subword T (a m₂) ℓ₂ := by
                rw [← hpre₁, hEq, hpre₂]
              have hocc : IsOccurrence T (subword T (a m₂) ℓ₂) (a m₁) := by
                rw [← hw_eq]; exact isOccurrence_subword (by omega)
              have hlen : (subword T (a m₂) ℓ₂).length = ℓ₂ := subword_length (by omega)
              exact hnot_inf₂ (hocc.take (by omega)).isInfix
            · -- `m₁ < g` (rightward) and `m₂ ≥ g + k` (leftward): `w_{m₂}` is a suffix of
              -- `LE(m₂) = RE(m₁)`, ending at `a m₁ + k ≤ g - 1 + k < g + k ≤ m₂`.
              have hm₂gk : g + k ≤ m₂ := by
                by_contra hlt'; exact hg_unmarked m₂ (by omega) (by omega) hm₂
              simp only [extK, hm₁g, hm₂g, ↓reduceIte] at hEq
              have hsuf₂ := subword_eq_subword_of_eq (T := T) (i := m₂ - k) (l := k + 1)
                (a := k + 1 - ℓ₂) (b := ℓ₂) (by omega) (by omega)
              have hsuf₁ := subword_eq_subword_of_eq (T := T) (i := a m₁) (l := k + 1)
                (a := k + 1 - ℓ₂) (b := ℓ₂) (by omega) (by omega)
              have hidx₂ : m₂ - k + (k + 1 - ℓ₂) = a m₂ := by omega
              rw [hidx₂] at hsuf₂
              have hw_eq : subword T (a m₁ + (k + 1 - ℓ₂)) ℓ₂ = subword T (a m₂) ℓ₂ := by
                rw [← hsuf₁, hEq, hsuf₂]
              have hocc : IsOccurrence T (subword T (a m₂) ℓ₂) (a m₁ + (k + 1 - ℓ₂)) := by
                rw [← hw_eq]; exact isOccurrence_subword (by omega)
              have hlen : (subword T (a m₂) ℓ₂).length = ℓ₂ := subword_length (by omega)
              exact hnot_inf₂ (hocc.take (by omega)).isInfix
            · omega
            · -- Both extended leftwards: `w_{m₂}` is a suffix of `LE(m₂) = LE(m₁)`, ending at
              -- `m₁ < m₂`.
              have hm₁gk : g + k ≤ m₁ := by
                by_contra hlt'; exact hg_unmarked m₁ (by omega) (by omega) hm₁
              have hm₂gk : g + k ≤ m₂ := by omega
              simp only [extK, hm₁g, hm₂g, ↓reduceIte] at hEq
              have hsuf₂ := subword_eq_subword_of_eq (T := T) (i := m₂ - k) (l := k + 1)
                (a := k + 1 - ℓ₂) (b := ℓ₂) (by omega) (by omega)
              have hsuf₁ := subword_eq_subword_of_eq (T := T) (i := m₁ - k) (l := k + 1)
                (a := k + 1 - ℓ₂) (b := ℓ₂) (by omega) (by omega)
              have hidx₂ : m₂ - k + (k + 1 - ℓ₂) = a m₂ := by omega
              rw [hidx₂] at hsuf₂
              have hw_eq : subword T (m₁ - k + (k + 1 - ℓ₂)) ℓ₂ = subword T (a m₂) ℓ₂ := by
                rw [← hsuf₁, hEq, hsuf₂]
              have hocc : IsOccurrence T (subword T (a m₂) ℓ₂) (m₁ - k + (k + 1 - ℓ₂)) := by
                rw [← hw_eq]; exact isOccurrence_subword (by omega)
              have hlen : (subword T (a m₂) ℓ₂).length = ℓ₂ := subword_length (by omega)
              exact hnot_inf₂ (hocc.take (by omega)).isInfix
          intro m₁ hm₁ m₂ hm₂ hEq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hne_lt m₁ hm₁ m₂ hm₂ hlt hEq
          · exact hne_lt m₂ hm₂ m₁ hm₁ hgt hEq.symm
        have hle_sub : (lazyKAttractor (k + 1) T).card ≤ (distinctSubwords (k + 1) T).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor (k + 1) T
        rw [← hcard]
        exact hle_sub.trans (card_distinctSubwords_le_mul_card_of_isSharpKAttractor
          (by omega) (hΓ.toSharp le_rfl))
      · -- No gap of `k` unmarked positions: apply Lemma `lemma:kgap` and induction hypothesis.
        have heq := lazyKAttractor_eq_pred_of_not_hasUnmarkedGap hk2 T hgap
        simp only [Nat.add_sub_cancel] at heq
        rw [heq]
        calc
          (lazyKAttractor k T).card ≤ k * minKAttractorSize k T := ih
          _ ≤ (k + 1) * minKAttractorSize k T := Nat.mul_le_mul_right _ (Nat.le_succ k)
          _ ≤ (k + 1) * minKAttractorSize (k + 1) T :=
            Nat.mul_le_mul_left _ (minKAttractorSize_mono (Nat.le_succ k) T)

/-- **Lemma `lemma:onlineupper` (`main.tex:593-632`)**: `Lazy` is strictly `k`-competitive for
the online `k`-attractor problem. -/
theorem isStrictlyCompetitiveK_lazyKAlg (k : ℕ) :
    IsStrictlyCompetitiveK k (k : ℝ) (lazyKAlg (α := α) k) := by
  rw [isStrictlyCompetitiveK_iff]
  intro T
  rw [lazyKAlg_run]
  exact_mod_cast card_lazyKAttractor_le_mul_min k T

/-- Strict `k`-competitiveness of `Lazy` for the online sharp `k`-attractor problem
(`main.tex:549-550`): every marking corresponds to a distinct length-`k` substring, so
`|LazySharp_k(T)| ≤ k · γ_{sharp, k}*(T)`. -/
theorem card_lazySharpKAttractor_le_mul_min (k : ℕ) (T : List α) :
    (lazySharpKAttractor k T).card ≤ k * minSharpKAttractorSize k T := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [lazySharpKAttractor_zero]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let f : ℕ → List α := fun m ↦ subword T (m + 1 - k) k
    have hmaps : ∀ m ∈ lazySharpKAttractor k T, f m ∈ distinctSubwords k T := by
      intro m hm
      have hm_lt : m < T.length := ((lazySharpKState_inv k T T.length).1 m hm).2
      have hnov := lazySharpKState_mem_novel hm_lt hm
      have hkm : k ≤ m + 1 := hnov.2.2.1
      rw [mem_distinctSubwords_iff]
      exact ⟨subword_length (by omega), subword_isInfix T _ k⟩
    have hinj : Set.InjOn f (lazySharpKAttractor k T) := by
      have hne_lt : ∀ m₁ ∈ lazySharpKAttractor k T, ∀ m₂ ∈ lazySharpKAttractor k T,
          m₁ < m₂ → f m₁ ≠ f m₂ := by
        intro m₁ hm₁ m₂ hm₂ hlt hEq
        have hm₁_lt : m₁ < T.length := ((lazySharpKState_inv k T T.length).1 m₁ hm₁).2
        have hm₂_lt : m₂ < T.length := ((lazySharpKState_inv k T T.length).1 m₂ hm₂).2
        have hnov₁ := lazySharpKState_mem_novel hm₁_lt hm₁
        have hnov₂ := lazySharpKState_mem_novel hm₂_lt hm₂
        have hkm₁ : k ≤ m₁ + 1 := hnov₁.2.2.1
        have hocc₁ : IsOccurrence T (f m₁) (m₁ + 1 - k) := isOccurrence_subword (by omega)
        have hocc₂ : IsOccurrence T (f m₂) (m₁ + 1 - k) := hEq ▸ hocc₁
        have hlen : (f m₂).length = k := subword_length (by have := hnov₂.2.2.1; omega)
        exact hnov₂.2.2.2.2 (hocc₂.take (by omega)).isInfix
      intro m₁ hm₁ m₂ hm₂ hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hne_lt m₁ hm₁ m₂ hm₂ hlt hEq
      · exact hne_lt m₂ hm₂ m₁ hm₁ hgt hEq.symm
    have hle_sub : (lazySharpKAttractor k T).card ≤ (distinctSubwords k T).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    obtain ⟨Γ, hΓ, hcard⟩ := exists_minSharpKAttractor k T
    rw [← hcard]
    exact hle_sub.trans (card_distinctSubwords_le_mul_card_of_isSharpKAttractor hk1 hΓ)

/-- `Lazy` is strictly `k`-competitive for the online sharp `k`-attractor problem. -/
theorem isStrictlyCompetitiveSharpK_lazySharpKAlg (k : ℕ) :
    IsStrictlyCompetitiveSharpK k (k : ℝ) (lazySharpKAlg (α := α) k) := by
  rw [isStrictlyCompetitiveSharpK_iff]
  intro T
  rw [lazySharpKAlg_run]
  exact_mod_cast card_lazySharpKAttractor_le_mul_min k T

end ScopeUpperBound

end Papers.arxiv_2407_15599
