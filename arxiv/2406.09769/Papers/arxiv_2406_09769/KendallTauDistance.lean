module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import Papers.arxiv_2406_09769.Defs

/-!
# Kendall-Tau Distance and Concatenation Decomposition

Formalization under standard Lean axioms of the Kendall-Tau distance and block-concatenation
identities from `arXiv:2406.09769v3`:

1. **`background_swap.tex:4-17` (`defn:ktdist`)**: `ktDist`, `ktDist_eq_orderedInvCard`,
   `two_mul_ktDist_eq_orderedIndicatorSum`, `ktDist_le_adjacentSwapPath_length`, and
   `exists_adjacentSwapPath_length_eq`.
2. **`appendix_ordering.tex:16-28` (`lem:ktdist_1`)**: `restrictLeft`, `restrictRight`,
   `concatOrder`, `ktDist_concat`, `k`-ary `ktDist_concatList`, `ktDist_reverse_left`, and
   `ktDist_concat_swap_add`.
3. **List ordering bridge**: `listKtDist`, `listToOrder`, `orderToList`,
   `listKtDist_eq_ktDist`, `listKtDist_filter`, `listKtDist_append`, and
   `listKtDist_flatten_le_of_perm`.

## Source correspondence

* `background_swap.tex:4-17` (`defn:ktdist`): `ktDist`,
  `two_mul_ktDist_eq_orderedIndicatorSum`, `ktDist_le_adjacentSwapPath_length`,
  `exists_adjacentSwapPath_length_eq`.
* `appendix_ordering.tex:16-28` (`lem:ktdist_1`): `ktDist_concat`, `ktDist_concatList`.

## Formalization notes

* `background_swap.tex:11-16` (`defn:ktdist`): Summing `|(σ(c, c') - τ(c, c'))|` over all
  ordered pairs `(c, c') ∈ S × S` equals `2 * ktDist σ τ`
  (`two_mul_ktDist_eq_orderedIndicatorSum`).
-/

public section

namespace Papers.arxiv_2406_09769


/-! ### 1. Kendall-Tau Distance and Geodesic Theorem (`defn:ktdist`) -/

section KendallTauDistance

open PaperLib

private lemma order_lt_not_iff {S : Type*} {n : ℕ} (σ : S ≃ Fin n) {a b : S} (h : a ≠ b) :
    ¬ σ a < σ b ↔ σ b < σ a :=
  ⟨fun hlt ↦ lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne h).symm, lt_asymm⟩

private lemma discordant_prop_symm {S : Type*} {n : ℕ} (σ τ : S ≃ Fin n) (c c' : S) :
    ((σ c < σ c') ≠ (τ c < τ c')) ↔ ((σ c' < σ c) ≠ (τ c' < τ c)) := by
  by_cases h : c = c'; · subst h; simp
  rw [ne_eq, ne_eq, eq_iff_iff, eq_iff_iff, ← order_lt_not_iff σ h, ← order_lt_not_iff τ h]
  exact not_congr not_iff_not.symm

/-- Kendall-Tau distance `ktDist σ τ` between linear orderings `σ, τ : S ≃ Fin n`: number of
unordered pairs `{c, c'}` ordered differently (`defn:ktdist`, `background_swap.tex:4-17`). -/
def ktDist {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) : ℕ :=
  ((Finset.univ : Finset (Sym2 S)).filter fun p ↦
    Sym2.lift ⟨fun c c' ↦ decide ((σ c < σ c') ≠ (τ c < τ c')), fun c c' ↦
      decide_eq_decide.mpr (discordant_prop_symm σ τ c c')⟩ p = true).card

@[simp] theorem ktDist_self {S : Type*} [Fintype S] {n : ℕ} (σ : S ≃ Fin n) :
    ktDist σ σ = 0 := by
  rw [ktDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; induction p using Sym2.ind with | _ _ _ => simp

theorem ktDist_comm {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) :
    ktDist σ τ = ktDist τ σ := by
  rw [ktDist, ktDist]; congr 1; ext p; induction p using Sym2.ind with | _ _ _ =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk, decide_eq_true_eq,
      ne_eq]; rw [eq_comm]

/-- `ktDist σ τ` equals the number of ordered inversions `(c, c') ∈ S × S` with `σ c < σ c'` and
`τ c' < τ c`. -/
theorem ktDist_eq_orderedInvCard {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) : ktDist σ τ =
      ((Finset.univ : Finset (S × S)).filter fun p ↦ σ p.1 < σ p.2 ∧ τ p.2 < τ p.1).card := by
  rw [ktDist]; refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ by rcases (Finset.mem_filter.mp hp).2 with ⟨hσ, hτ⟩; simp [hσ, lt_asymm hτ])
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) fun q hq ↦ ?_).symm
  · have h1 := (Finset.mem_filter.mp hp₁).2.1; have h2 := (Finset.mem_filter.mp hp₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Prod.ext h1' h2'
    · exact absurd ((h1' ▸ h2' ▸ h1).trans h2) (lt_irrefl _)
  · induction q using Sym2.ind with | _ a b =>
      have hne : (σ a < σ b) ≠ (τ a < τ b) := by simpa using (Finset.mem_filter.mp hq).2
      have hab : a ≠ b := by rintro rfl; exact hne (by simp)
      rcases lt_or_gt_of_ne (σ.injective.ne hab) with hσ | hσ <;>
        rcases lt_or_gt_of_ne (τ.injective.ne hab) with hτ | hτ
      · exact absurd (propext (iff_of_true hσ hτ)) hne
      · exact ⟨(a, b), by simp [hσ, hτ], rfl⟩
      · exact ⟨(b, a), by simp [hσ, hτ], Sym2.eq_swap⟩
      · exact absurd (propext (iff_of_false (lt_asymm hσ) (lt_asymm hτ))) hne

private lemma ktDist_eq_orderedSum {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) :
    ktDist σ τ = ∑ a : S, ∑ b : S, if σ a < σ b ∧ τ b < τ a then 1 else 0 := by
  rw [ktDist_eq_orderedInvCard, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

/-- Factor-of-2 ordered-pair indicator sum formula (`background_swap.tex:11-16`). -/
theorem two_mul_ktDist_eq_orderedIndicatorSum {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) :
    2 * ktDist σ τ = ∑ c : S, ∑ c' : S, if (σ c < σ c') ≠ (τ c < τ c') then 1 else 0 := by
  rw [two_mul]; nth_rw 1 [ktDist_eq_orderedSum σ τ]
  nth_rw 1 [ktDist_comm, ktDist_eq_orderedSum τ σ]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  by_cases hcc' : c = c'; · subst hcc'; simp
  rcases lt_or_gt_of_ne (σ.injective.ne hcc') with hσ | hσ <;>
    rcases lt_or_gt_of_ne (τ.injective.ne hcc') with hτ | hτ <;>
    simp [hσ, hτ, lt_asymm hσ, lt_asymm hτ]

theorem ktDist_comp_equiv {S S' : Type*} [Fintype S] [Fintype S'] {n : ℕ}
    (e : S' ≃ S) (σ τ : S ≃ Fin n) :
    ktDist (e.trans σ) (e.trans τ) = ktDist σ τ := by
  rw [ktDist_eq_orderedSum, ktDist_eq_orderedSum]; simp only [Equiv.trans_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Bridge to `PaperLib`'s `Equiv.Perm.kendallDist`: `ktDist σ τ` equals the Kendall distance
between `1 : Equiv.Perm (Fin n)` and `σ.symm.trans τ`. -/
theorem ktDist_eq_permKendallDist {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) :
    ktDist σ τ = Equiv.Perm.kendallDist (1 : Equiv.Perm (Fin n)) (σ.symm.trans τ) := by
  rw [ktDist_eq_orderedInvCard, Equiv.Perm.kendallDist_eq_card_discordantPairs]
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hσ, hτ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.ne,
        by simpa [Equiv.trans_apply] using hτ, hσ⟩)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
      (σ.injective (congrArg Prod.snd h)))
    (fun q hq ↦ by
      rcases (Finset.mem_filter.mp hq).2 with ⟨_, hτ, hσ⟩
      exact ⟨(σ.symm q.1, σ.symm q.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hσ, by simpa using hτ⟩,
        Prod.ext (σ.apply_symm_apply q.1) (σ.apply_symm_apply q.2)⟩)

private lemma strictMono_fin_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ x : Fin n, x ≤ f x := fun ⟨k, hk⟩ ↦ by
  induction k with
  | zero => exact Fin.le_def.mpr (Nat.zero_le _)
  | succ k ih =>
    have hlt := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) : ⟨k, by omega⟩ < ⟨k + 1, hk⟩)
    exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt))

theorem ktDist_eq_zero_iff {S : Type*} [Fintype S] {n : ℕ}
    {σ τ : S ≃ Fin n} : ktDist σ τ = 0 ↔ σ = τ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ ktDist_self σ⟩
  rw [ktDist_eq_orderedInvCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hinv : ∀ x y : S, σ x < σ y → ¬ τ y < τ x :=
    fun x y h1 h2 ↦ h0 (Finset.mem_univ (x, y)) ⟨h1, h2⟩
  have hsm1 : StrictMono (fun i : Fin n ↦ τ (σ.symm i)) := fun _ _ hab ↦ lt_of_le_of_ne
    (not_lt.mp (hinv _ _ (by simpa using hab))) (τ.injective.ne (σ.symm.injective.ne hab.ne))
  have hsm2 : StrictMono (fun i : Fin n ↦ σ (τ.symm i)) := fun _ _ hab ↦ lt_of_le_of_ne
    (not_lt.mp fun hlt ↦ hinv _ _ hlt (by simpa using hab))
    (σ.injective.ne (τ.symm.injective.ne hab.ne))
  refine Equiv.ext fun x ↦ ?_
  have h1 := strictMono_fin_id hsm1 (σ x); have h2 := strictMono_fin_id hsm2 (τ x)
  simp only [Equiv.symm_apply_apply] at h1 h2; exact (le_antisymm h2 h1).symm

/-- Adjacent transposition `Equiv.swap i (i + 1)` on `Fin n`. -/
def adjSwapPerm {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem adjSwapPerm_def {n : ℕ} (i : Fin (n - 1)) :
    adjSwapPerm i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by rw [adjSwapPerm]

/-- Single adjacent swap step on `σ : S ≃ Fin n` swapping positions `i` and `i + 1`. -/
def adjSwapStep {S : Type*} {n : ℕ} (σ : S ≃ Fin n) (i : Fin (n - 1)) : S ≃ Fin n :=
  σ.trans (adjSwapPerm i)

@[simp] theorem adjSwapStep_apply {S : Type*} {n : ℕ} (σ : S ≃ Fin n) (i : Fin (n - 1))
    (c : S) : adjSwapStep σ i c = adjSwapPerm i (σ c) := by rw [adjSwapStep]; rfl

/-- Apply a list of adjacent transpositions to an ordering `σ : S ≃ Fin n`. -/
def applyAdjacentSwaps {S : Type*} {n : ℕ} (σ : S ≃ Fin n) : List (Fin (n - 1)) → S ≃ Fin n
  | [] => σ | i :: rest => applyAdjacentSwaps (adjSwapStep σ i) rest

@[simp] theorem applyAdjacentSwaps_nil {S : Type*} {n : ℕ} (σ : S ≃ Fin n) :
    applyAdjacentSwaps σ [] = σ := by rw [applyAdjacentSwaps]

@[simp] theorem applyAdjacentSwaps_cons {S : Type*} {n : ℕ} (σ : S ≃ Fin n) (i : Fin (n - 1))
    (rest : List (Fin (n - 1))) :
    applyAdjacentSwaps σ (i :: rest) = applyAdjacentSwaps (adjSwapStep σ i) rest := by
  rw [applyAdjacentSwaps]

/-- Predicate stating that `steps` transforms ordering `σ` into `τ` via adjacent swaps. -/
def IsAdjacentSwapPath {S : Type*} {n : ℕ} (σ τ : S ≃ Fin n) (steps : List (Fin (n - 1))) : Prop :=
  applyAdjacentSwaps σ steps = τ

theorem isAdjacentSwapPath_def {S : Type*} {n : ℕ} (σ τ : S ≃ Fin n)
    (steps : List (Fin (n - 1))) :
    IsAdjacentSwapPath σ τ steps ↔ applyAdjacentSwaps σ steps = τ := Iff.rfl

private lemma adjSwapPerm_lt_iff {n : ℕ} (i : Fin (n - 1)) {a b : Fin n}
    (hnot : ¬ ((a = ⟨i.val, by omega⟩ ∧ b = ⟨i.val + 1, by omega⟩) ∨
      (a = ⟨i.val + 1, by omega⟩ ∧ b = ⟨i.val, by omega⟩))) :
    (adjSwapPerm i a < adjSwapPerm i b) ↔ (a < b) := by
  rw [adjSwapPerm_def, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem ktDist_adjSwapStep_eq {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) (i : Fin (n - 1)) :
    let c0 := σ.symm ⟨i.val, by omega⟩; let c1 := σ.symm ⟨i.val + 1, by omega⟩
    (τ c1 < τ c0 → ktDist (adjSwapStep σ i) τ + 1 = ktDist σ τ) ∧
    (τ c0 < τ c1 → ktDist (adjSwapStep σ i) τ = ktDist σ τ + 1) := by
  classical
  intro c0 c1; let p0 : Sym2 S := s(c0, c1)
  let P (ρ : S ≃ Fin n) : Finset (Sym2 S) := Finset.univ.filter fun p ↦
    Sym2.lift ⟨fun c c' ↦ decide ((ρ c < ρ c') ≠ (τ c < τ c')), fun c c' ↦
      decide_eq_decide.mpr (discordant_prop_symm ρ τ c c')⟩ p = true
  have h01 : (σ c0 < σ c1) = True := eq_true (by simp [c0, c1, Fin.lt_def])
  have h'01 : (adjSwapStep σ i c0 < adjSwapStep σ i c1) = False :=
    eq_false (lt_asymm (by simp [c0, c1, adjSwapStep_apply, adjSwapPerm_def, Fin.lt_def]))
  have herase : (P (adjSwapStep σ i)).erase p0 = (P σ).erase p0 := by
    ext q; by_cases hq : q = p0; · simp [hq]
    induction q using Sym2.ind with | _ a b =>
      have hnot : ¬ ((σ a = ⟨i.val, by omega⟩ ∧ σ b = ⟨i.val + 1, by omega⟩) ∨
          (σ a = ⟨i.val + 1, by omega⟩ ∧ σ b = ⟨i.val, by omega⟩)) := by
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · obtain rfl : a = c0 := σ.injective (by simp [c0, ha])
          obtain rfl : b = c1 := σ.injective (by simp [c1, hb]); exact hq rfl
        · obtain rfl : a = c1 := σ.injective (by simp [c1, ha])
          obtain rfl : b = c0 := σ.injective (by simp [c0, hb]); exact hq Sym2.eq_swap
      simp only [Finset.mem_erase, P, Finset.mem_filter, Finset.mem_univ, Sym2.lift_mk,
        decide_eq_true_eq, adjSwapStep_apply, adjSwapPerm_lt_iff i hnot]
  have hcard : ∀ ρ, (P ρ).card = ((P ρ).erase p0).card +
      if (ρ c0 < ρ c1) ≠ (τ c0 < τ c1) then 1 else 0 := fun ρ ↦ by
    split_ifs with h
    · exact (Finset.card_erase_add_one (by simpa [P, p0] using h)).symm
    · rw [Finset.erase_eq_of_notMem (by simpa [P, p0] using h), add_zero]
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩ <;> rw [ktDist, ktDist] <;>
    [change (P (adjSwapStep σ i)).card + 1 = (P σ).card;
     change (P (adjSwapStep σ i)).card = (P σ).card + 1] <;>
    (rw [hcard (adjSwapStep σ i), hcard σ, herase]; simp only [h01, h'01]; simp [hτ, lt_asymm hτ])

/-- Every adjacent swap changes `ktDist` by at most `1`, so any adjacent-swap sequence
transforming `σ` to `τ` has length at least `ktDist σ τ` (`background_swap.tex:2-9`). -/
theorem ktDist_le_adjacentSwapPath_length {S : Type*} [Fintype S] {n : ℕ}
    {σ τ : S ≃ Fin n} {steps : List (Fin (n - 1))} (h : IsAdjacentSwapPath σ τ steps) :
    ktDist σ τ ≤ steps.length := by
  induction steps generalizing σ with
  | nil => rw [isAdjacentSwapPath_def, applyAdjacentSwaps_nil] at h; subst h; simp
  | cons i _ ih =>
    rw [isAdjacentSwapPath_def, applyAdjacentSwaps_cons] at h
    have hih := ih h; have hstep := ktDist_adjSwapStep_eq σ τ i
    have hcne : σ.symm ⟨i.val, by omega⟩ ≠ σ.symm ⟨i.val + 1, by omega⟩ :=
      σ.symm.injective.ne (by simp [Fin.ext_iff])
    rcases lt_or_gt_of_ne (τ.injective.ne hcne) with hlt | hgt <;>
      [have := hstep.2 hlt; have := hstep.1 hgt] <;> (simp only [List.length_cons]; omega)

/-- Constructive geodesic theorem: there exists an adjacent-swap sequence from `σ` to `τ` of
exact length `ktDist σ τ` (`defn:ktdist`, `background_swap.tex:4-9`). -/
theorem exists_adjacentSwapPath_length_eq {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) :
    ∃ steps : List (Fin (n - 1)), IsAdjacentSwapPath σ τ steps ∧ steps.length = ktDist σ τ := by
  induction hd : ktDist σ τ generalizing σ with
  | zero =>
    obtain rfl := ktDist_eq_zero_iff.mp hd
    exact ⟨[], by rw [isAdjacentSwapPath_def, applyAdjacentSwaps_nil], rfl⟩
  | succ _ ih =>
    have hex : ∃ i : Fin (n - 1),
        τ (σ.symm ⟨i.val + 1, by omega⟩) < τ (σ.symm ⟨i.val, by omega⟩) := by
      by_contra hnone; push Not at hnone
      have hsm : StrictMono (fun k : Fin n ↦ τ (σ.symm k)) := by
        cases n with
        | zero => exact fun a ↦ Fin.elim0 a
        | succ m =>
          exact Fin.strictMono_iff_lt_succ.mpr fun j ↦ lt_of_le_of_ne (hnone ⟨j.val, by omega⟩)
            (τ.injective.ne (σ.symm.injective.ne (by simp [Fin.ext_iff])))
      have h0 : ktDist σ τ = 0 := by
        rw [ktDist_eq_orderedInvCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun _ _ ⟨hσ, hτ⟩ ↦ lt_asymm (by simpa using hsm hσ) hτ
      omega
    obtain ⟨i, hi⟩ := hex; have hstep := (ktDist_adjSwapStep_eq σ τ i).1 hi
    obtain ⟨rest, hpath, hlen⟩ := ih (adjSwapStep σ i) (by omega)
    exact ⟨i :: rest, by rw [isAdjacentSwapPath_def, applyAdjacentSwaps_cons]; exact hpath,
      by simp [hlen]⟩

@[simp] theorem applyAdjacentSwaps_append {S : Type*} {n : ℕ} (σ : S ≃ Fin n)
    (xs ys : List (Fin (n - 1))) :
    applyAdjacentSwaps σ (xs ++ ys) = applyAdjacentSwaps (applyAdjacentSwaps σ xs) ys := by
  induction xs generalizing σ with
  | nil => simp
  | cons i xs ih => simp [ih]

theorem ktDist_applyAdjacentSwaps_le {S : Type*} [Fintype S] {n : ℕ} (σ : S ≃ Fin n)
    (steps : List (Fin (n - 1))) : ktDist σ (applyAdjacentSwaps σ steps) ≤ steps.length :=
  ktDist_le_adjacentSwapPath_length rfl

theorem ktDist_triangle {S : Type*} [Fintype S] {n : ℕ} (σ ρ τ : S ≃ Fin n) :
    ktDist σ τ ≤ ktDist σ ρ + ktDist ρ τ := by
  obtain ⟨xs, hxs, hlen_xs⟩ := exists_adjacentSwapPath_length_eq σ ρ
  obtain ⟨ys, hys, hlen_ys⟩ := exists_adjacentSwapPath_length_eq ρ τ
  have hpath : IsAdjacentSwapPath σ τ (xs ++ ys) := by
    rw [isAdjacentSwapPath_def, applyAdjacentSwaps_append,
      (isAdjacentSwapPath_def _ _ _).mp hxs, (isAdjacentSwapPath_def _ _ _).mp hys]
  have hle := ktDist_le_adjacentSwapPath_length hpath
  rw [List.length_append, hlen_xs, hlen_ys] at hle
  exact hle

/-- Ordering obtained after applying the first `m` swaps of a shortest geodesic path from `σ` to
`τ`. -/
noncomputable def geodesicPrefixOrder {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) (m : ℕ) : S ≃ Fin n :=
  applyAdjacentSwaps σ ((exists_adjacentSwapPath_length_eq σ τ).choose.take m)

theorem geodesicPrefixOrder_def {S : Type*} [Fintype S] {n : ℕ}
    (σ τ : S ≃ Fin n) (m : ℕ) :
    geodesicPrefixOrder σ τ m =
      applyAdjacentSwaps σ ((exists_adjacentSwapPath_length_eq σ τ).choose.take m) := by
  simp only [geodesicPrefixOrder]

@[simp] theorem geodesicPrefixOrder_zero {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) :
    geodesicPrefixOrder σ τ 0 = σ := by
  simp [geodesicPrefixOrder]

theorem geodesicPrefixOrder_of_le {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) {m : ℕ}
    (hm : ktDist σ τ ≤ m) : geodesicPrefixOrder σ τ m = τ := by
  have hspec := (exists_adjacentSwapPath_length_eq σ τ).choose_spec
  rw [geodesicPrefixOrder, List.take_of_length_le (hspec.2.le.trans hm)]
  exact hspec.1

theorem ktDist_geodesicPrefixOrder_le {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n)
    {a b : ℕ} (hab : a ≤ b) :
    ktDist (geodesicPrefixOrder σ τ a) (geodesicPrefixOrder σ τ b) ≤ b - a := by
  have htake : (exists_adjacentSwapPath_length_eq σ τ).choose.take b =
      (exists_adjacentSwapPath_length_eq σ τ).choose.take a ++
        ((exists_adjacentSwapPath_length_eq σ τ).choose.drop a).take (b - a) := by
    conv_lhs => rw [← Nat.add_sub_of_le hab]
    exact List.take_add
  rw [geodesicPrefixOrder, geodesicPrefixOrder, htake, applyAdjacentSwaps_append]
  exact (ktDist_applyAdjacentSwaps_le _ _).trans (List.length_take_le _ _)

end KendallTauDistance

/-! ### 2. Concatenation Decomposition and Reversal (`lem:ktdist_1`, `appendix_ordering.tex`) -/

section ConcatDecomposition

private lemma restrictRank_lt {S₁ S : Type*} [Fintype S₁] {n : ℕ}
    (e : S₁ ↪ S) (τ : S ≃ Fin n) {a b : S₁} (hab : τ (e a) < τ (e b)) :
    (Finset.univ.filter fun z : S₁ ↦ τ (e z) < τ (e a)).card <
      (Finset.univ.filter fun z : S₁ ↦ τ (e z) < τ (e b)).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hab⟩).mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by simp⟩)

/-- Restriction of `τ : S ≃ Fin n` along `e : S₁ ↪ S` to ranks among `e(S₁)`. -/
noncomputable def restrictOrder {S₁ S : Type*} [Fintype S₁] {n : ℕ}
    (e : S₁ ↪ S) (τ : S ≃ Fin n) : S₁ ≃ Fin (Fintype.card S₁) :=
  Equiv.ofBijective
    (fun x ↦ ⟨(Finset.univ.filter fun y : S₁ ↦ τ (e y) < τ (e x)).card,
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨x, Finset.mem_univ _, by simp⟩)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      have hc : (Finset.univ.filter fun z : S₁ ↦ τ (e z) < τ (e x)).card =
          (Finset.univ.filter fun z : S₁ ↦ τ (e z) < τ (e y)).card := by
        simpa [Fin.ext_iff] using hxy
      rcases lt_trichotomy (τ (e x)) (τ (e y)) with h | heq | h
      · exact absurd hc (restrictRank_lt e τ h).ne
      · exact e.injective (τ.injective heq)
      · exact absurd hc.symm (restrictRank_lt e τ h).ne, by simp⟩)

theorem restrictOrder_lt_iff {S₁ S : Type*} [Fintype S₁] {n : ℕ}
    (e : S₁ ↪ S) (τ : S ≃ Fin n) (x y : S₁) :
    restrictOrder e τ x < restrictOrder e τ y ↔ τ (e x) < τ (e y) :=
  ⟨fun hlt ↦ (lt_trichotomy (τ (e x)) (τ (e y))).resolve_right (Or.rec
    (fun heq ↦ absurd (congrArg (restrictOrder e τ) (e.injective (τ.injective heq))) hlt.ne)
    (fun h ↦ absurd (hlt.trans (restrictRank_lt e τ h)) (lt_irrefl _))), restrictRank_lt e τ⟩

/-- Left restriction `τ^(S₁)` of a linear ordering `τ` on `S₁ ⊕ S₂`. -/
noncomputable def restrictLeft {S₁ S₂ : Type*} [Fintype S₁] {N : ℕ}
    (τ : (S₁ ⊕ S₂) ≃ Fin N) : S₁ ≃ Fin (Fintype.card S₁) :=
  restrictOrder ⟨Sum.inl, Sum.inl_injective⟩ τ

/-- Right restriction `τ^(S₂)` of a linear ordering `τ` on `S₁ ⊕ S₂`. -/
noncomputable def restrictRight {S₁ S₂ : Type*} [Fintype S₂] {N : ℕ}
    (τ : (S₁ ⊕ S₂) ≃ Fin N) : S₂ ≃ Fin (Fintype.card S₂) :=
  restrictOrder ⟨Sum.inr, Sum.inr_injective⟩ τ

theorem restrictLeft_lt_iff {S₁ S₂ : Type*} [Fintype S₁] {N : ℕ}
    (τ : (S₁ ⊕ S₂) ≃ Fin N) (x y : S₁) :
    restrictLeft τ x < restrictLeft τ y ↔ τ (Sum.inl x) < τ (Sum.inl y) :=
  restrictOrder_lt_iff _ τ x y

theorem restrictRight_lt_iff {S₁ S₂ : Type*} [Fintype S₂] {N : ℕ}
    (τ : (S₁ ⊕ S₂) ≃ Fin N) (x y : S₂) :
    restrictRight τ x < restrictRight τ y ↔ τ (Sum.inr x) < τ (Sum.inr y) :=
  restrictOrder_lt_iff _ τ x y

/-- Concatenation `σ₁ ⊕ σ₂` (`appendix_tree_def.tex:15`, `appendix_ordering.tex:27`). -/
def concatOrder {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁) (σ₂ : S₂ ≃ Fin n₂) :
    (S₁ ⊕ S₂) ≃ Fin (n₁ + n₂) := (Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv

@[simp] theorem concatOrder_inl {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁)
    (σ₂ : S₂ ≃ Fin n₂) (x : S₁) : concatOrder σ₁ σ₂ (Sum.inl x) = Fin.castAdd n₂ (σ₁ x) := by
  simp [concatOrder]

@[simp] theorem concatOrder_inr {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁)
    (σ₂ : S₂ ≃ Fin n₂) (y : S₂) : concatOrder σ₁ σ₂ (Sum.inr y) = Fin.natAdd n₁ (σ₂ y) := by
  simp [concatOrder]

theorem concatOrder_lt_inl_inl {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁)
    (σ₂ : S₂ ≃ Fin n₂) (x y : S₁) :
    concatOrder σ₁ σ₂ (Sum.inl x) < concatOrder σ₁ σ₂ (Sum.inl y) ↔ σ₁ x < σ₁ y := by
  rw [concatOrder_inl, concatOrder_inl, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd, Fin.lt_def]

theorem concatOrder_lt_inr_inr {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁)
    (σ₂ : S₂ ≃ Fin n₂) (x y : S₂) :
    concatOrder σ₁ σ₂ (Sum.inr x) < concatOrder σ₁ σ₂ (Sum.inr y) ↔ σ₂ x < σ₂ y := by
  rw [concatOrder_inr, concatOrder_inr, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd, Fin.lt_def]
  omega

theorem concatOrder_lt_inl_inr {S₁ S₂ : Type*} {n₁ n₂ : ℕ} (σ₁ : S₁ ≃ Fin n₁)
    (σ₂ : S₂ ≃ Fin n₂) (x : S₁) (y : S₂) :
    concatOrder σ₁ σ₂ (Sum.inl x) < concatOrder σ₁ σ₂ (Sum.inr y) := by
  rw [concatOrder_inl, concatOrder_inr, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

private lemma ktDist_concat_aux {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (τ : (S₁ ⊕ S₂) ≃ Fin (Fintype.card S₁ + Fintype.card S₂))
    (σ₁ : S₁ ≃ Fin (Fintype.card S₁)) (σ₂ : S₂ ≃ Fin (Fintype.card S₂)) :
    ktDist τ (concatOrder σ₁ σ₂) =
      (∑ y : S₂, ∑ x : S₁, if τ (Sum.inr y) < τ (Sum.inl x) then 1 else 0) +
      ktDist (restrictLeft τ) σ₁ + ktDist (restrictRight τ) σ₂ := by
  rw [ktDist_eq_orderedSum, ktDist_eq_orderedSum (restrictLeft τ),
    ktDist_eq_orderedSum (restrictRight τ)]
  simp only [Fintype.sum_sum_type, concatOrder_lt_inl_inl, concatOrder_lt_inr_inr,
    restrictLeft_lt_iff, restrictRight_lt_iff, concatOrder_lt_inl_inr, and_true,
    lt_asymm (concatOrder_lt_inl_inr σ₁ σ₂ _ _), and_false, ↓reduceIte, Finset.sum_const_zero,
    Finset.sum_add_distrib]; omega

/-- Exact concatenation decomposition (`lem:ktdist_1`, `appendix_ordering.tex:16-28`):
`ktDist τ (σ₁ ⊕ σ₂) = ktDist τ (τ₁ ⊕ τ₂) + ktDist τ₁ σ₁ + ktDist τ₂ σ₂`. -/
theorem ktDist_concat {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (τ : (S₁ ⊕ S₂) ≃ Fin (Fintype.card S₁ + Fintype.card S₂))
    (σ₁ : S₁ ≃ Fin (Fintype.card S₁)) (σ₂ : S₂ ≃ Fin (Fintype.card S₂)) :
    ktDist τ (concatOrder σ₁ σ₂) =
      ktDist τ (concatOrder (restrictLeft τ) (restrictRight τ)) +
      ktDist (restrictLeft τ) σ₁ + ktDist (restrictRight τ) σ₂ := by
  have h0 := ktDist_concat_aux τ (restrictLeft τ) (restrictRight τ)
  simp only [ktDist_self, add_zero] at h0; rw [ktDist_concat_aux, ← h0]

/-- Concatenation of `k` disjoint block orderings `σ i : B i ≃ Fin (n i)`. -/
def concatBlocks {k : ℕ} {B : Fin k → Type*} {n : Fin k → ℕ}
    (σ : ∀ i : Fin k, B i ≃ Fin (n i)) : ((i : Fin k) × B i) ≃ Fin (∑ i : Fin k, n i) :=
  (Equiv.sigmaCongrRight σ).trans finSigmaFinEquiv

/-- Restriction of a linear ordering `τ` on `(i : Fin k) × B i` to block `i`. -/
noncomputable def restrictBlock {k : ℕ} {B : Fin k → Type*} [∀ i, Fintype (B i)]
    {N : ℕ} (τ : ((i : Fin k) × B i) ≃ Fin N) (i : Fin k) :
    B i ≃ Fin (Fintype.card (B i)) :=
  restrictOrder ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ by cases h; rfl⟩ τ

theorem restrictBlock_lt_iff {k : ℕ} {B : Fin k → Type*} [∀ i, Fintype (B i)]
    {N : ℕ} (τ : ((i : Fin k) × B i) ≃ Fin N)
    (i : Fin k) (x y : B i) : restrictBlock τ i x < restrictBlock τ i y ↔ τ ⟨i, x⟩ < τ ⟨i, y⟩ :=
  restrictOrder_lt_iff _ τ x y

private lemma finSigmaFinEquiv_val {m : ℕ} {n : Fin m → ℕ} (x : (i : Fin m) × Fin (n i)) :
    (finSigmaFinEquiv x).val = (∑ t ∈ Finset.univ.filter (· < x.1), n t) + x.2.val := by
  rw [finSigmaFinEquiv_apply]; congr 1
  exact Finset.sum_bij (fun (t : Fin x.1.val) _ ↦ Fin.castLE (le_of_lt x.1.isLt) t)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr t.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun t ht ↦ ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun _ _ ↦ rfl

private lemma finSigmaFinEquiv_lt_iff {m : ℕ} {n : Fin m → ℕ}
    {i j : Fin m} (a : Fin (n i)) (b : Fin (n j)) :
    finSigmaFinEquiv ⟨i, a⟩ < finSigmaFinEquiv ⟨j, b⟩ ↔ i < j ∨ ∃ _ : i = j, a.val < b.val := by
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]; dsimp only
  have hmono : ∀ {u v : Fin m} (x : Fin (n u)) (y : Fin (n v)), u < v →
      (∑ t ∈ Finset.univ.filter (· < u), n t) + x.val <
        (∑ t ∈ Finset.univ.filter (· < v), n t) + y.val := fun {u v} x y huv ↦ by
    have hsum : n u + ∑ t ∈ Finset.univ.filter (· < u), n t ≤
        ∑ t ∈ Finset.univ.filter (· < v), n t := by
      rw [← Finset.sum_insert (Finset.mem_filter.not.mpr (by simp))]
      exact Finset.sum_le_sum_of_subset fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_insert.mp ht).elim (· ▸ huv) fun ht' ↦ (Finset.mem_filter.mp ht').2.trans huv⟩
    have := x.isLt; omega
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ⟨fun _ ↦ Or.inl hij, fun _ ↦ hmono a b hij⟩
  · exact ⟨fun h ↦ Or.inr ⟨rfl, by omega⟩, fun h ↦ h.elim (fun h ↦ absurd h (lt_irrefl _))
      fun ⟨_, _⟩ ↦ by omega⟩
  · exact ⟨fun h ↦ absurd (h.trans (hmono b a hij)) (lt_irrefl _),
      fun h ↦ h.elim (fun h ↦ absurd (hij.trans h) (lt_irrefl _))
        fun ⟨h', _⟩ ↦ absurd (h' ▸ hij) (lt_irrefl _)⟩

theorem concatBlocks_lt_of_lt {k : ℕ} {B : Fin k → Type*} {n : Fin k → ℕ}
    (σ : ∀ i : Fin k, B i ≃ Fin (n i)) {i j : Fin k} (hij : i < j) (a : B i) (b : B j) :
    concatBlocks σ ⟨i, a⟩ < concatBlocks σ ⟨j, b⟩ := by
  simp only [concatBlocks, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact (finSigmaFinEquiv_lt_iff (σ i a) (σ j b)).mpr (Or.inl hij)

theorem concatBlocks_lt_same_iff {k : ℕ} {B : Fin k → Type*} {n : Fin k → ℕ}
    (σ : ∀ i : Fin k, B i ≃ Fin (n i)) (i : Fin k) (a b : B i) :
    concatBlocks σ ⟨i, a⟩ < concatBlocks σ ⟨i, b⟩ ↔ σ i a < σ i b := by
  simp only [concatBlocks, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  rw [finSigmaFinEquiv_lt_iff, Fin.lt_def]; simp

/-- `$k$-ary` generalization of `lem:ktdist_1`: Kendall-Tau distance between `τ` and
`concatBlocks σ` decomposes into cross-block distance plus within-block distances. -/
theorem ktDist_concatList {k : ℕ} {B : Fin k → Type*} [∀ i, Fintype (B i)]
    (τ : ((i : Fin k) × B i) ≃ Fin (∑ i : Fin k, Fintype.card (B i)))
    (σ : ∀ i : Fin k, B i ≃ Fin (Fintype.card (B i))) :
    ktDist τ (concatBlocks σ) =
      ktDist τ (concatBlocks (fun i ↦ restrictBlock τ i)) +
      ∑ i : Fin k, ktDist (restrictBlock τ i) (σ i) := by
  let τ₀ := fun i ↦ restrictBlock τ i
  let f (ρ : ∀ i : Fin k, B i ≃ Fin (Fintype.card (B i))) (i j : Fin k) : ℕ :=
    ∑ a : B i, ∑ b : B j,
      if τ ⟨i, a⟩ < τ ⟨j, b⟩ ∧ concatBlocks ρ ⟨j, b⟩ < concatBlocks ρ ⟨i, a⟩ then 1 else 0
  have hsum : ∀ ρ, ktDist τ (concatBlocks ρ) = ∑ i : Fin k, ∑ j : Fin k, f ρ i j := fun ρ ↦ by
    rw [ktDist_eq_orderedSum, Fintype.sum_sigma]; simp_rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hblock : ∀ i j : Fin k,
      f σ i j = f τ₀ i j + if i = j then ktDist (restrictBlock τ i) (σ i) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have h0 : f τ₀ i i = 0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp only [concatBlocks_lt_same_iff, restrictBlock_lt_iff, τ₀]
        split_ifs with h <;> [exact absurd h.2 (lt_asymm h.1); rfl]
      have h1 : f σ i i = ktDist (restrictBlock τ i) (σ i) := by
        rw [ktDist_eq_orderedSum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
          fun _ _ ↦ by simp [concatBlocks_lt_same_iff, restrictBlock_lt_iff]
      simp [h0, h1]
    · simp only [hij, ↓reduceIte, add_zero, f]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rcases lt_or_gt_of_ne hij with h | h <;>
        simp [lt_asymm (concatBlocks_lt_of_lt _ h _ _), concatBlocks_lt_of_lt _ h _ _]
  rw [hsum σ, hsum τ₀]; simp [hblock, Finset.sum_add_distrib]

/-- Reversal of an ordering `σ : S ≃ Fin n`, mapping position `i` to `n - 1 - i`. -/
def reverseOrder {S : Type*} {n : ℕ} (σ : S ≃ Fin n) : S ≃ Fin n := σ.trans Fin.revPerm

@[simp] theorem reverseOrder_apply {S : Type*} {n : ℕ} (σ : S ≃ Fin n) (x : S) :
    reverseOrder σ x = (σ x).rev := by rw [reverseOrder]; rfl

theorem reverseOrder_lt_iff {S : Type*} {n : ℕ} (σ : S ≃ Fin n) (x y : S) :
    reverseOrder σ x < reverseOrder σ y ↔ σ y < σ x := by
  simp only [reverseOrder_apply, Fin.rev_lt_rev]

/-- Reversing the first ordering complements `ktDist` inside `(Fintype.card S).choose 2`. -/
theorem ktDist_reverse_left {S : Type*} [Fintype S] {n : ℕ} (σ τ : S ≃ Fin n) :
    ktDist (reverseOrder σ) τ + ktDist σ τ = (Fintype.card S).choose 2 := by
  classical
  have hsum : 2 * (ktDist (reverseOrder σ) τ + ktDist σ τ) =
      ∑ c : S, ∑ c' : S, if c ≠ c' then 1 else 0 := by
    rw [mul_add, two_mul_ktDist_eq_orderedIndicatorSum, two_mul_ktDist_eq_orderedIndicatorSum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
      by_cases hcc' : c = c'; · subst hcc'; simp
      rcases lt_or_gt_of_ne (σ.injective.ne hcc') with hσ | hσ <;>
        rcases lt_or_gt_of_ne (τ.injective.ne hcc') with hτ | hτ <;>
        simp [hcc', hσ, hτ, lt_asymm hσ, lt_asymm hτ]
  have hoff : (∑ c : S, ∑ c' : S, if c ≠ c' then (1 : ℕ) else 0) =
      Fintype.card S * (Fintype.card S - 1) := by
    have heq : (Finset.univ : Finset S).offDiag = Finset.univ.filter fun p : S × S ↦ p.1 ≠ p.2 :=
      by ext ⟨_, _⟩; simp
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← heq, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  have hdvd := (Nat.even_mul_pred_self (Fintype.card S)).two_dvd
  rw [Nat.choose_two_right]; omega

/-- Reversing a concatenated ordering reverses both block order and internal block orderings
(`binary_tree.tex:53`). -/
theorem reverseOrder_concatOrder {S₁ S₂ : Type*} {n₁ n₂ : ℕ}
    (σ₁ : S₁ ≃ Fin n₁) (σ₂ : S₂ ≃ Fin n₂) :
    reverseOrder (concatOrder σ₁ σ₂) =
      ((Equiv.sumComm S₁ S₂).trans (concatOrder (reverseOrder σ₂) (reverseOrder σ₁))).trans
        (finCongr (add_comm n₂ n₁)) := by
  apply Equiv.ext; rintro (x | y) <;> apply Fin.ext <;> simp <;>
    [have := (σ₁ x).isLt; have := (σ₂ y).isLt] <;> omega

/-- Complementary cross-term identity for swapping two concatenated blocks. -/
theorem ktDist_concat_swap_add {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (τ : (S₁ ⊕ S₂) ≃ Fin (Fintype.card S₁ + Fintype.card S₂))
    (σ₁ : S₁ ≃ Fin (Fintype.card S₁)) (σ₂ : S₂ ≃ Fin (Fintype.card S₂)) :
    ktDist τ (concatOrder σ₁ σ₂) +
      ktDist τ (((Equiv.sumComm S₁ S₂).trans (concatOrder σ₂ σ₁)).trans
        (finCongr (add_comm (Fintype.card S₂) (Fintype.card S₁)))) =
      Fintype.card S₁ * Fintype.card S₂ +
      2 * ktDist (restrictLeft τ) σ₁ + 2 * ktDist (restrictRight τ) σ₂ := by
  let ρ := ((Equiv.sumComm S₁ S₂).trans (concatOrder σ₂ σ₁)).trans
    (finCongr (add_comm (Fintype.card S₂) (Fintype.card S₁)))
  have hbwd : ktDist τ ρ =
      (∑ x : S₁, ∑ y : S₂, if τ (Sum.inl x) < τ (Sum.inr y) then 1 else 0) +
      ktDist (restrictLeft τ) σ₁ + ktDist (restrictRight τ) σ₂ := by
    rw [ktDist_eq_orderedSum, ktDist_eq_orderedSum (restrictLeft τ),
      ktDist_eq_orderedSum (restrictRight τ)]
    have hlt_ii : ∀ x x' : S₁, ρ (Sum.inl x) < ρ (Sum.inl x') ↔ σ₁ x < σ₁ x' := fun _ _ ↦ by
      simp only [ρ, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, concatOrder_inr,
        finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_natAdd, add_lt_add_iff_left]
    have hlt_jj : ∀ y y' : S₂, ρ (Sum.inr y) < ρ (Sum.inr y') ↔ σ₂ y < σ₂ y' := fun _ _ ↦ by
      simp only [ρ, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, concatOrder_inl,
        finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_castAdd]
    have hlt_ji : ∀ (y : S₂) (x : S₁), ρ (Sum.inr y) < ρ (Sum.inl x) :=
      fun _ _ ↦ by simp only [ρ, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        concatOrder_inl, concatOrder_inr, finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_castAdd,
        Fin.val_natAdd]; omega
    simp only [Fintype.sum_sum_type, hlt_ii, hlt_jj, hlt_ji, restrictLeft_lt_iff,
      restrictRight_lt_iff, and_true, lt_asymm (hlt_ji _ _), and_false, ↓reduceIte,
      Finset.sum_const_zero, Finset.sum_add_distrib]; omega
  have hcross : (∑ y : S₂, ∑ x : S₁, if τ (Sum.inr y) < τ (Sum.inl x) then 1 else 0) +
      (∑ x : S₁, ∑ y : S₂, if τ (Sum.inl x) < τ (Sum.inr y) then 1 else 0) =
      Fintype.card S₁ * Fintype.card S₂ := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset S₁)), ← Finset.sum_add_distrib]
    trans ∑ _y : S₂, ∑ _x : S₁, 1
    · refine Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases lt_or_gt_of_ne (τ.injective.ne (Sum.inr_ne_inl (a := x) (b := y))) with h | h <;>
          simp [h, lt_asymm h]
    · simp [Finset.sum_const, mul_comm]
  rw [ktDist_concat_aux, hbwd]; omega

end ConcatDecomposition

/-! ### 2b. List Orderings and Permutation-Invariant Block Decomposition -/

section ListOrderingBridge

/-- Computable Kendall-Tau distance on list orderings `σ, τ : List α`, counting pairs `(a, b)`
appearing with `a` before `b` in `σ` and `b` before `a` in `τ`. -/
def listKtDist {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | a :: rest, τ => rest.countP (fun b ↦ decide (τ.idxOf b < τ.idxOf a)) + listKtDist rest τ

@[simp] theorem listKtDist_nil {α : Type*} [DecidableEq α] (τ : List α) :
    listKtDist [] τ = 0 := by simp only [listKtDist]

@[simp] theorem listKtDist_cons {α : Type*} [DecidableEq α] (a : α) (rest τ : List α) :
    listKtDist (a :: rest) τ =
      rest.countP (fun b ↦ decide (τ.idxOf b < τ.idxOf a)) + listKtDist rest τ := by
  simp only [listKtDist]

/-- Convert a list permutation `l` of `L` (with `L.Nodup`) into `{x // x ∈ L} ≃ Fin L.length`. -/
def listToOrder {α : Type*} [DecidableEq α] {L : List α} (l : List α)
    (hp : l.Perm L) (hn : L.Nodup) : {x : α // x ∈ L} ≃ Fin L.length where
  toFun x :=
    ⟨l.idxOf x.1, by rw [← hp.length_eq]; exact List.idxOf_lt_length_of_mem (hp.mem_iff.mpr x.2)⟩
  invFun i := ⟨l[i.val]'(by rw [hp.length_eq]; exact i.isLt), hp.mem_iff.mp (List.getElem_mem _)⟩
  left_inv _ := by ext; exact List.getElem_idxOf _
  right_inv i := by ext; exact (hp.nodup_iff.mpr hn).idxOf_getElem i.val _

theorem listToOrder_lt_iff {α : Type*} [DecidableEq α] {L : List α} (l : List α)
    (hp : l.Perm L) (hn : L.Nodup) (x y : {z : α // z ∈ L}) :
    listToOrder l hp hn x < listToOrder l hp hn y ↔ l.idxOf x.1 < l.idxOf y.1 := Fin.lt_def

@[simp] theorem listToOrder_val {α : Type*} [DecidableEq α] {L : List α} (l : List α)
    (hp : l.Perm L) (hn : L.Nodup) (x : {z : α // z ∈ L}) :
    (listToOrder l hp hn x).val = l.idxOf x.1 := by rw [listToOrder]; rfl

/-- Convert a linear ordering `σ : {x // x ∈ L} ≃ Fin L.length` into a `List α`. -/
def orderToList {α : Type*} {L : List α} (σ : {x : α // x ∈ L} ≃ Fin L.length) : List α :=
  List.ofFn fun i : Fin L.length ↦ (σ.symm i).1

theorem orderToList_perm {α : Type*} {L : List α}
    (σ : {x : α // x ∈ L} ≃ Fin L.length) (hn : L.Nodup) : (orderToList σ).Perm L := by
  classical
  have hnd : (orderToList σ).Nodup := by
    rw [orderToList, List.nodup_ofFn]; exact fun _ _ h ↦ σ.symm.injective (Subtype.ext h)
  rw [List.perm_ext_iff_of_nodup hnd hn]; intro a; simp only [orderToList, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ.symm i).2,
    fun ha ↦ ⟨σ ⟨a, ha⟩, congrArg Subtype.val (σ.symm_apply_apply ⟨a, ha⟩)⟩⟩

theorem orderToList_listToOrder {α : Type*} [DecidableEq α] {L : List α} (l : List α)
    (hp : l.Perm L) (hn : L.Nodup) : orderToList (listToOrder l hp hn) = l :=
  List.ext_getElem (by simp [orderToList, hp.length_eq]) fun i _ _ ↦ by
    simp [orderToList, listToOrder]

theorem listToOrder_orderToList {α : Type*} [DecidableEq α] {L : List α}
    (σ : {x : α // x ∈ L} ≃ Fin L.length) (hn : L.Nodup) :
    listToOrder (orderToList σ) (orderToList_perm σ hn) hn = σ := by
  apply Equiv.ext; intro x; apply Fin.ext
  have hget : (orderToList σ)[(σ x).val]'(by simp [orderToList]) = x.1 := by simp [orderToList]
  change (orderToList σ).idxOf x.1 = (σ x).val; conv_lhs => rw [← hget]
  exact ((orderToList_perm σ hn).nodup_iff.mpr hn).idxOf_getElem (σ x).val _

private lemma idxOf_cons_ne {α : Type*} [DecidableEq α] {a x : α} {xs : List α} (hne : x ≠ a) :
    (a :: xs).idxOf x = xs.idxOf x + 1 := by simp [List.idxOf_cons, beq_false_of_ne hne.symm]

private lemma listKtDist_eq_sum {α : Type*} [DecidableEq α] (l τ : List α) (hn : l.Nodup) :
    listKtDist l τ = ∑ x ∈ l.toFinset, ∑ y ∈ l.toFinset,
      if l.idxOf x < l.idxOf y ∧ τ.idxOf y < τ.idxOf x then 1 else 0 := by
  induction l with
  | nil => simp [listKtDist]
  | cons a rest ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, hrest⟩
    have ha_mem : a ∉ rest.toFinset := by simpa using ha
    have hcnt : rest.countP (fun b ↦ decide (τ.idxOf b < τ.idxOf a)) =
        ∑ y ∈ rest.toFinset, if τ.idxOf y < τ.idxOf a then 1 else 0 := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hrest.filter _),
        List.toFinset_filter, Finset.card_filter]; simp
    rw [listKtDist, ih hrest, hcnt]
    simp only [List.toFinset_cons, Finset.sum_insert ha_mem, lt_self_iff_false, false_and,
      ↓reduceIte, zero_add]; congr 1
    · exact Finset.sum_congr rfl fun y hy ↦ by
        have hya : y ≠ a := by rintro rfl; exact ha_mem hy
        simp [idxOf_cons_ne hya]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := by rintro rfl; exact ha_mem hx
      rw [List.idxOf_cons_self, idxOf_cons_ne hxa]
      simp only [Nat.not_lt_zero, false_and, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [idxOf_cons_ne (by rintro rfl; exact ha_mem hy)]; simp

theorem listKtDist_eq_ktDist {α : Type*} [DecidableEq α] {L : List α} (l₁ l₂ : List α)
    (hp1 : l₁.Perm L) (hp2 : l₂.Perm L) (hn : L.Nodup) :
    listKtDist l₁ l₂ = ktDist (listToOrder l₁ hp1 hn) (listToOrder l₂ hp2 hn) := by
  have hfs : l₁.toFinset = L.toFinset := by ext z; simp [hp1.mem_iff]
  rw [listKtDist_eq_sum l₁ l₂ (hp1.nodup_iff.mpr hn), ktDist_eq_orderedSum, hfs]
  let he : {x : α // x ∈ L} ≃ L.toFinset :=
    ⟨fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩, fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Finset.sum_coe_sort L.toFinset]; refine (Fintype.sum_equiv he _ _ fun x ↦ ?_).symm
  rw [← Finset.sum_coe_sort L.toFinset]
  exact Fintype.sum_equiv he _ _ fun y ↦ by simp [he, listToOrder_lt_iff]

theorem idxOf_filter_lt_iff {α : Type*} [DecidableEq α] (τ : List α) (hn : τ.Nodup)
    (p : α → Bool) {x y : α} (hx : x ∈ τ) (hy : y ∈ τ) (hpx : p x = true) (hpy : p y = true) :
    (τ.filter p).idxOf x < (τ.filter p).idxOf y ↔ τ.idxOf x < τ.idxOf y := by
  induction τ with
  | nil => simp at hx
  | cons z rest ih =>
    rcases List.nodup_cons.mp hn with ⟨hz, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · have hyx : y ≠ x := by rintro rfl; exact hz hy'
      simp [hpx, idxOf_cons_ne hyx]
    · have hxy : x ≠ y := by rintro rfl; exact hz hx'
      simp [hpy, idxOf_cons_ne hxy]
    · have hxz : x ≠ z := by rintro rfl; exact hz hx'
      have hyz : y ≠ z := by rintro rfl; exact hz hy'
      by_cases hpz : p z = true <;>
        simp [hpz, idxOf_cons_ne hxz, idxOf_cons_ne hyz, ih hrest hx' hy']

theorem listKtDist_filter {α : Type*} [DecidableEq α] (σ τ : List α) (hn : τ.Nodup)
    (p : α → Bool) (hsub : ∀ x ∈ σ, x ∈ τ) (hp : ∀ x ∈ σ, p x = true) :
    listKtDist σ (τ.filter p) = listKtDist σ τ := by
  induction σ with
  | nil => simp [listKtDist]
  | cons a _ ih =>
    rw [listKtDist, listKtDist, ih (fun x hx ↦ hsub x (.tail a hx)) (fun x hx ↦ hp x (.tail a hx))]
    congr 1; refine List.countP_congr fun b hb ↦ by
      simp only [decide_eq_true_eq]
      exact idxOf_filter_lt_iff τ hn p (hsub b (.tail a hb)) (hsub a (.head _))
        (hp b (.tail a hb)) (hp a (.head _))

theorem listKtDist_append {α : Type*} [DecidableEq α] (xs ys τ : List α) :
    listKtDist (xs ++ ys) τ = listKtDist xs τ + listKtDist ys τ +
      (xs.map fun a ↦ ys.countP fun b ↦ decide (τ.idxOf b < τ.idxOf a)).sum := by
  induction xs with
  | nil => simp [listKtDist]
  | cons _ _ ih =>
    simp only [List.cons_append, listKtDist, List.countP_append, List.map_cons, List.sum_cons, ih]
    omega

private lemma forall₂_perm_flatten {α : Type*} {bs₁ bs₂ : List (List α)}
    (h : List.Forall₂ List.Perm bs₁ bs₂) : bs₁.flatten.Perm bs₂.flatten := by
  induction h with | nil => exact .refl _ | cons h1 _ ih => exact h1.append ih

/-- `$k$-ary` list block comparison (`lem:ktdist_1`): replacing each block `b₂` by a permutation
`b₁` with `listKtDist b₁ τ ≤ listKtDist b₂ τ` preserves the cross-block inversion count and
reduces total `listKtDist` after flattening. -/
theorem listKtDist_flatten_le_of_perm {α : Type*} [DecidableEq α] (τ : List α)
    {bs₁ bs₂ : List (List α)}
    (h : List.Forall₂ (fun b₁ b₂ ↦ b₁.Perm b₂ ∧ listKtDist b₁ τ ≤ listKtDist b₂ τ) bs₁ bs₂) :
    listKtDist bs₁.flatten τ ≤ listKtDist bs₂.flatten τ := by
  induction h with
  | nil => simp
  | @cons b₁ b₂ rest₁ rest₂ hh ht ih =>
    simp only [List.flatten_cons, listKtDist_append]
    have hflat := forall₂_perm_flatten (ht.imp fun _ _ x ↦ x.1)
    have hcross : (b₁.map fun a ↦ rest₁.flatten.countP fun b ↦ decide (τ.idxOf b < τ.idxOf a)).sum =
        (b₂.map fun a ↦ rest₂.flatten.countP fun b ↦ decide (τ.idxOf b < τ.idxOf a)).sum := by
      rw [List.map_congr_left
        (g := fun a ↦ rest₂.flatten.countP fun b ↦ decide (τ.idxOf b < τ.idxOf a))
        fun _ _ ↦ hflat.countP_eq _]
      exact (hh.1.map _).sum_eq
    have := hh.2; omega

end ListOrderingBridge

end Papers.arxiv_2406_09769
