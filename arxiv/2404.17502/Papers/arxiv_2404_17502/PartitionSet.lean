module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.Strings
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# τ-Partitioning Sets

Formalizes Definition 3.2 and Theorem 3.3 from
Section 3 of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal
Pattern Matching in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Definition 3.2**: `IsTauPartitioningSet` encoding properties
  (a), (b), and (c).
* **Theorem 3.3**: `HasPeriodicAvoidance` and unconditional combinatorial
  existence of a `τ`-partitioning set of size `≤ 28 * |S| / τ + 3` satisfying periodic avoidance
  (`exists_tauPartitioningSet`).
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section PartitioningSet

variable {α : Type u}

/-- **Definition 3.2 (`\label{def:partition-set}`, `τ`-partitioning set)**:
for `4 ≤ τ` with `2 * τ ≤ |S|`, a subset `P ⊆ {0, ..., |S| - 1}` satisfying local consistency (a),
right-context consistency (b), and density (c). -/
@[ext]
structure IsTauPartitioningSet [DecidableEq α] (S : List α) (τ : ℕ) (P : Finset ℕ) : Prop where
  /-- Parameter lower bound `4 ≤ τ`. -/
  tau_ge : 4 ≤ τ
  /-- Parameter upper bound `2 * τ ≤ |S|`. -/
  two_tau_le : 2 * τ ≤ S.length
  /-- All anchor positions lie within `[0, |S|)`. -/
  subset_range : ∀ i ∈ P, i < S.length
  /-- Property (a): local consistency on `2τ + 1`-letter neighborhoods. -/
  cond_a : ∀ i j, τ ≤ i → i + τ < S.length → τ ≤ j → j + τ < S.length →
    slice S (i - τ) (i + τ + 1) = slice S (j - τ) (j + τ + 1) → (i ∈ P ↔ j ∈ P)
  /-- Property (b): right-context consistency for `i, j ∈ P`. -/
  cond_b : ∀ i ∈ P, ∀ j ∈ P, ∀ ℓ, i + ℓ < S.length → j + ℓ < S.length →
    slice S i (i + ℓ + 1) = slice S j (j + ℓ + 1) →
    ∀ d, d + τ < ℓ → (i + d ∈ P ↔ j + d ∈ P)
  /-- Property (c): any `P`-free open interval `(i, j)` with `j - i > τ` has period `≤ τ / 4`. -/
  cond_c : ∀ i j, i < S.length → j < S.length → i + τ < j →
    (∀ k, i < k → k < j → k ∉ P) → 4 * minPeriod (slice S i (j + 1)) ≤ τ

/-- Converse periodic-avoidance property from Theorem 3.3 (`\label{thm:part}`, line 347):
if `S[i .. j]` has period `≤ τ / 4`, then `P ∩ [i + τ .. j - τ] = ∅`. -/
@[expose] def HasPeriodicAvoidance [DecidableEq α] (S : List α) (τ : ℕ) (P : Finset ℕ) : Prop :=
  ∀ i j, i ≤ j → j < S.length → 4 * minPeriod (slice S i (j + 1)) ≤ τ →
    ∀ k, i + τ ≤ k → k + τ ≤ j → k ∉ P

private lemma card_le_div_add_one_of_spaced {A : Finset ℕ} {n step : ℕ}
    (hstep : 0 < step) (hsub : ∀ x ∈ A, x < n)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x < y → step ≤ y - x) :
    A.card ≤ n / step + 1 := by
  have hinj : Set.InjOn (fun x => x / step) (A : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hs : step ≤ y - x := hsep x hx y hy hlt
      have h1 : x / step + 1 ≤ y / step := by
        have hdiv := Nat.div_le_div_right (c := step) (show x + step ≤ y by omega)
        rwa [Nat.add_div_right _ hstep] at hdiv
      omega
    · rfl
    · have hs : step ≤ x - y := hsep y hy x hx hgt
      have h1 : y / step + 1 ≤ x / step := by
        have hdiv := Nat.div_le_div_right (c := step) (show y + step ≤ x by omega)
        rwa [Nat.add_div_right _ hstep] at hdiv
      omega
  have hmaps : ∀ x ∈ A, x / step ∈ Finset.range (n / step + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have hxn : x < n := hsub x hx
    have : x / step ≤ n / step := Nat.div_le_div_right (le_of_lt hxn)
    omega
  calc A.card = (A.image (fun x => x / step)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n / step + 1)).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = n / step + 1 := Finset.card_range _

private lemma minPeriod_eq_of_sub_periodic [DecidableEq α] {S : List α} {l r r' q : ℕ}
    (hr : r ≤ r') (hr' : r' ≤ S.length) (h3q : l + 3 * q ≤ r)
    (hp_big : IsPeriod (slice S l r') (minPeriod (slice S l r')))
    (hsmall : minPeriod (slice S l r') ≤ q) :
    minPeriod (slice S l r) = minPeriod (slice S l r') := by
  have hle : minPeriod (slice S l r) ≤ minPeriod (slice S l r') := by
    have hsub : slice S l r = slice (slice S l r') 0 (r - l) := by
      rw [slice_slice S (by omega)]; simp only [Nat.add_zero]
      have : l + (r - l) = r := by omega
      rw [this]
    rw [hsub]
    exact minPeriod_slice_le (by rw [slice_length S hr']; omega)
  have hne_r : slice S l r ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [slice_length S (by omega), List.length_nil] at this
    have hpos : 0 < minPeriod (slice S l r') := hp_big.1
    omega
  have hpr : IsPeriod (slice S l r) (minPeriod (slice S l r)) := isPeriod_minPeriod hne_r
  have hlen_ov : minPeriod (slice S l r) + minPeriod (slice S l r') -
      Nat.gcd (minPeriod (slice S l r)) (minPeriod (slice S l r')) ≤
      min r r' - max l l := by
    have := Nat.gcd_pos_of_pos_left (minPeriod (slice S l r')) hpr.1
    omega
  have hper_big : IsPeriod (slice S (min l l) (max r r'))
      (Nat.gcd (minPeriod (slice S l r)) (minPeriod (slice S l r'))) :=
    fine_wilf_overlap (by omega) hr' hpr hp_big hlen_ov
  rw [min_self, max_eq_right hr] at hper_big
  have hge : minPeriod (slice S l r') ≤
      Nat.gcd (minPeriod (slice S l r)) (minPeriod (slice S l r')) :=
    minPeriod_le_of_isPeriod hper_big
  have hgcd_le : Nat.gcd (minPeriod (slice S l r)) (minPeriod (slice S l r')) ≤
      minPeriod (slice S l r) := Nat.gcd_le_left _ hpr.1
  omega

/-- **Theorem 3.3 (`\label{thm:part}`, combinatorial existence & `O(n / τ)` size)**:
for every string `S` and every `τ` with `4 ≤ τ` and `2 * τ ≤ |S|`, there exists a
`τ`-partitioning set `P` of size at most `28 * |S| / τ + 3` that also satisfies
`HasPeriodicAvoidance S τ P`. -/
theorem exists_tauPartitioningSet [DecidableEq α] (S : List α) {τ : ℕ}
    (hτ4 : 4 ≤ τ) (h2τ : 2 * τ ≤ S.length) :
    ∃ P : Finset ℕ,
      IsTauPartitioningSet S τ P ∧
      HasPeriodicAvoidance S τ P ∧
      P.card ≤ 28 * S.length / τ + 3 := by
  classical
  let n := S.length
  let q := τ / 4
  have hq : 1 ≤ q := by omega
  have h4q : 4 * q ≤ τ := by omega
  have hτ_lt : τ < 4 * q + 4 := by omega
  let Q : Finset ℕ := (Finset.range n).filter fun k =>
    k + 3 * q ≤ n ∧ q < minPeriod (slice S k (k + 3 * q))
  have mem_Q : ∀ k, k ∈ Q ↔ k + 3 * q ≤ n ∧ q < minPeriod (slice S k (k + 3 * q)) := by
    intro k
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  have hkey_inj : ∀ {a b : ℕ}, a ∈ Q → a < b → b - a ≤ q →
      slice S a (a + 3 * q) ≠ slice S b (b + 3 * q) := by
    intro a b ha hab hba heq
    obtain ⟨ha_le, ha_per⟩ := (mem_Q a).mp ha
    have hd_per : IsPeriod (slice S a (a + 3 * q)) (b - a) := by
      refine ⟨by omega, fun i hi => ?_⟩
      rw [slice_length S ha_le] at hi
      have hget := congrArg (fun l => l[i]?) heq
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
      have : b + i = a + (i + (b - a)) := by omega
      rwa [this] at hget
    have := minPeriod_le_of_isPeriod hd_per
    omega
  let ValidWin : ℕ → Prop := fun p => p + 4 * q ≤ n ∧ ∀ x ∈ Finset.Ico p (p + q + 1), x ∈ Q
  let validWins : Finset ℕ := (Finset.range n).filter ValidWin
  let K : Finset (List α) := Q.image fun k => slice S k (k + 3 * q)
  let M := K.card
  let e : K ≃ Fin M := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let keyOf : ∀ k ∈ Q, Fin M := fun k hk =>
    e ⟨slice S k (k + 3 * q), Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
  have hkeyOf_eq : ∀ {a b : ℕ} (ha : a ∈ Q) (hb : b ∈ Q),
      slice S a (a + 3 * q) = slice S b (b + 3 * q) → keyOf a ha = keyOf b hb := by
    intro a b ha hb heq
    simp only [keyOf]
    congr 1
    exact Subtype.ext heq
  have hkeyOf_inj_win : ∀ {p x y : ℕ} (hp : ValidWin p)
      (hx : x ∈ Finset.Ico p (p + q + 1)) (hy : y ∈ Finset.Ico p (p + q + 1)),
      keyOf x (hp.2 x hx) = keyOf y (hp.2 y hy) → x = y := by
    intro p x y hp hx hy heq
    have hsub : slice S x (x + 3 * q) = slice S y (y + 3 * q) := by
      have := e.injective heq
      exact congrArg Subtype.val this
    rw [Finset.mem_Ico] at hx hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hsub (hkey_inj (hp.2 x (Finset.mem_Ico.mpr hx)) hlt (by omega))
    · rfl
    · exact absurd hsub.symm (hkey_inj (hp.2 y (Finset.mem_Ico.mpr hy)) hgt (by omega))
  let rk : Equiv.Perm (Fin M) → ∀ k ∈ Q, ℕ := fun σ k hk => (σ (keyOf k hk)).1
  have hrk_inj_win : ∀ (σ : Equiv.Perm (Fin M)) {p x y : ℕ} (hp : ValidWin p)
      (hx : x ∈ Finset.Ico p (p + q + 1)) (hy : y ∈ Finset.Ico p (p + q + 1)),
      rk σ x (hp.2 x hx) = rk σ y (hp.2 y hy) → x = y := by
    intro σ p x y hp hx hy heq
    exact hkeyOf_inj_win hp hx hy (σ.injective (Fin.ext heq))
  have hex_winMin : ∀ (σ : Equiv.Perm (Fin M)) {p : ℕ} (hp : ValidWin p),
      ∃ (k : ℕ) (hk : k ∈ Finset.Ico p (p + q + 1)),
        ∀ x (hx : x ∈ Finset.Ico p (p + q + 1)), x ≠ k →
          rk σ k (hp.2 k hk) < rk σ x (hp.2 x hx) := by
    intro σ p hp
    have hne : (Finset.Ico p (p + q + 1)).Nonempty :=
      ⟨p, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let f : ℕ → ℕ := fun x => if hx : x ∈ Q then rk σ x hx else 0
    obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.Ico p (p + q + 1)) f hne
    refine ⟨k, hk_mem, fun x hx hxk => ?_⟩
    have hle : f k ≤ f x := hk_min x hx
    simp only [f, dite_eq_left (hp.2 k hk_mem), dite_eq_left (hp.2 x hx)] at hle
    exact lt_of_le_of_ne hle (fun heq => hxk (hrk_inj_win σ hp hk_mem hx heq).symm)
  let winMin (σ : Equiv.Perm (Fin M)) (p : ℕ) : ℕ :=
    if hp : ValidWin p then (hex_winMin σ hp).choose else 0
  have winMin_mem : ∀ σ {p : ℕ} (hp : ValidWin p), winMin σ p ∈ Finset.Ico p (p + q + 1) := by
    intro σ p hp
    simp only [winMin, dite_eq_left hp]
    exact (hex_winMin σ hp).choose_spec.1
  have winMin_lt : ∀ σ {p : ℕ} (hp : ValidWin p) {x : ℕ} (hx : x ∈ Finset.Ico p (p + q + 1)),
      x ≠ winMin σ p → rk σ (winMin σ p) (hp.2 _ (winMin_mem σ hp)) < rk σ x (hp.2 x hx) := by
    intro σ p hp x hx hne
    simp only [winMin, dite_eq_left hp] at hne ⊢
    exact (hex_winMin σ hp).choose_spec.2 x hx hne
  have winMin_eq_iff : ∀ σ {p k : ℕ} (hp : ValidWin p) (hk : k ∈ Finset.Ico p (p + q + 1)),
      winMin σ p = k ↔
        ∀ x (hx : x ∈ Finset.Ico p (p + q + 1)), x ≠ k →
          rk σ k (hp.2 k hk) < rk σ x (hp.2 x hx) := by
    intro σ p k hp hk
    constructor
    · rintro rfl x hx hne
      exact winMin_lt σ hp hx hne
    · intro hmin
      by_contra hne
      have h1 := winMin_lt σ hp hk (Ne.symm hne)
      have h2 := hmin (winMin σ p) (winMin_mem σ hp) hne
      omega
  let Pmin (σ : Equiv.Perm (Fin M)) : Finset ℕ := validWins.image (winMin σ)
  let StartWin : Finset ℕ := validWins.filter fun p => p = 0 ∨ ¬ ValidWin (p - 1)
  let LeftMin (σ : Equiv.Perm (Fin M)) : Finset ℕ := validWins.filter fun p => winMin σ p = p
  let RightMin (σ : Equiv.Perm (Fin M)) : Finset ℕ :=
    validWins.filter fun p => winMin σ p = p + q
  have hStartWin_card : StartWin.card ≤ n / (q + 1) + 1 := by
    apply card_le_div_add_one_of_spaced (step := q + 1) (by omega)
    · intro p hp
      exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ hlt
      have hv₁ : ValidWin p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hstart₂ := (Finset.mem_filter.mp hp₂).2
      have hv₂ : ValidWin p₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      have hnot : ¬ ValidWin (p₂ - 1) := by
        rcases hstart₂ with h0 | hnot
        · omega
        · exact hnot
      have hp2m1_notQ : p₂ - 1 ∉ Q := by
        intro hmem
        apply hnot
        refine ⟨by have := hv₂.1; omega, fun x hx => ?_⟩
        rw [Finset.mem_Ico] at hx
        by_cases hx1 : x = p₂ - 1
        · rwa [hx1]
        · exact hv₂.2 x (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      by_contra hclose
      exact hp2m1_notQ (hv₁.2 (p₂ - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hPmin_card : ∀ σ, (Pmin σ).card ≤ StartWin.card + (RightMin σ).card + (LeftMin σ).card := by
    intro σ
    have hex_p : ∀ k ∈ Pmin σ, ∃ p ∈ validWins, winMin σ p = k ∧
        ∀ p' ∈ validWins, winMin σ p' = k → p ≤ p' := by
      intro k hk
      let Wk := validWins.filter fun p => winMin σ p = k
      have hne : Wk.Nonempty := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      let p₀ := Wk.min' hne
      have hp₀ := Finset.mem_filter.mp (Finset.min'_mem Wk hne)
      exact ⟨p₀, hp₀.1, hp₀.2, fun p' hp' hwp' =>
        Finset.min'_le Wk p' (Finset.mem_filter.mpr ⟨hp', hwp'⟩)⟩
    let T := StartWin ∪ RightMin σ ∪ (LeftMin σ).image (· + 1)
    have hsub : Pmin σ ⊆ T.image (winMin σ) := by
      intro k hk
      obtain ⟨p, hp, hwp, hmin⟩ := hex_p k hk
      refine Finset.mem_image.mpr ⟨p, ?_, hwp⟩
      simp only [T, Finset.mem_union, Finset.mem_image]
      by_cases h0 : p = 0 ∨ ¬ ValidWin (p - 1)
      · left; left; exact Finset.mem_filter.mpr ⟨hp, h0⟩
      · push Not at h0
        have hp_v : ValidWin p := (Finset.mem_filter.mp hp).2
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have hprev_in : p - 1 ∈ validWins :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0.2⟩
        by_cases hright : winMin σ p = p + q
        · left; right; exact Finset.mem_filter.mpr ⟨hp, hright⟩
        · right
          refine ⟨p - 1, Finset.mem_filter.mpr ⟨hprev_in, ?_⟩, by omega⟩
          have hk_mem := winMin_mem σ hp_v
          rw [hwp, Finset.mem_Ico] at hk_mem
          have hk_prev : k ∈ Finset.Ico (p - 1) (p - 1 + q + 1) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          let r := winMin σ (p - 1)
          have hr_mem : r ∈ Finset.Ico (p - 1) (p - 1 + q + 1) := winMin_mem σ h0.2
          have hr_ne_k : r ≠ k := by
            intro hrk
            have := hmin (p - 1) hprev_in hrk
            omega
          have hr_lt_k : rk σ r (h0.2.2 r hr_mem) < rk σ k (h0.2.2 k hk_prev) :=
            winMin_lt σ h0.2 hk_prev hr_ne_k.symm
          have hr_ico := Finset.mem_Ico.mp hr_mem
          by_contra hr_ne
          have hr_in_p : r ∈ Finset.Ico p (p + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hk_lt_r : rk σ (winMin σ p) (hp_v.2 _ (winMin_mem σ hp_v)) <
              rk σ r (hp_v.2 r hr_in_p) := winMin_lt σ hp_v hr_in_p (by rwa [hwp])
          have heq_k : rk σ (winMin σ p) (hp_v.2 _ (winMin_mem σ hp_v)) =
              rk σ k (h0.2.2 k hk_prev) :=
            congrArg (fun z => (σ z).1)
              (hkeyOf_eq (hp_v.2 _ (winMin_mem σ hp_v)) (h0.2.2 k hk_prev) (by rw [hwp]))
          omega
    calc (Pmin σ).card ≤ (T.image (winMin σ)).card := Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
      _ ≤ (StartWin ∪ RightMin σ).card + ((LeftMin σ).image (· + 1)).card :=
        Finset.card_union_le _ _
      _ ≤ StartWin.card + (RightMin σ).card + (LeftMin σ).card := by
        have h1 := Finset.card_union_le StartWin (RightMin σ)
        have h2 : ((LeftMin σ).image (· + 1)).card ≤ (LeftMin σ).card := Finset.card_image_le
        omega
  have hfiber_eq : ∀ {p : ℕ} (hp : ValidWin p) (t₁ t₂ : ℕ),
      t₁ ∈ Finset.Ico p (p + q + 1) → t₂ ∈ Finset.Ico p (p + q + 1) →
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = t₁).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = t₂).card := by
    intro p hp t₁ t₂ ht₁ ht₂
    let a₁ := keyOf t₁ (hp.2 t₁ ht₁)
    let a₂ := keyOf t₂ (hp.2 t₂ ht₂)
    let sw : Equiv.Perm (Fin M) := Equiv.swap a₁ a₂
    refine Finset.card_bij (fun σ _ => σ * sw) ?_ ?_ ?_
    · intro σ hσ
      have hmin₁ := (winMin_eq_iff σ hp ht₁).mp (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (winMin_eq_iff (σ * sw) hp ht₂).mpr ?_⟩
      intro x hx hxt₂
      dsimp only [rk]
      have hsw2 : sw (keyOf t₂ (hp.2 t₂ ht₂)) = a₁ := Equiv.swap_apply_right a₁ a₂
      simp only [Equiv.Perm.mul_apply, hsw2]
      by_cases hxt₁ : x = t₁
      · subst hxt₁
        have hsw1 : sw (keyOf x (hp.2 x hx)) = a₂ := Equiv.swap_apply_left a₁ a₂
        rw [hsw1]
        exact hmin₁ t₂ ht₂ (Ne.symm hxt₂)
      · have hne1 : keyOf x (hp.2 x hx) ≠ a₁ :=
          fun heq => hxt₁ (hkeyOf_inj_win hp hx ht₁ heq)
        have hne2 : keyOf x (hp.2 x hx) ≠ a₂ :=
          fun heq => hxt₂ (hkeyOf_inj_win hp hx ht₂ heq)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hmin₁ x hx hxt₁
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      have hmin₂ := (winMin_eq_iff τ hp ht₂).mp (Finset.mem_filter.mp hτ).2
      refine ⟨τ * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (winMin_eq_iff (τ * sw) hp ht₁).mpr ?_⟩, ?_⟩
      · intro x hx hxt₁
        dsimp only [rk]
        have hsw1 : sw (keyOf t₁ (hp.2 t₁ ht₁)) = a₂ := Equiv.swap_apply_left a₁ a₂
        simp only [Equiv.Perm.mul_apply, hsw1]
        by_cases hxt₂ : x = t₂
        · subst hxt₂
          have hsw2 : sw (keyOf x (hp.2 x hx)) = a₁ := Equiv.swap_apply_right a₁ a₂
          rw [hsw2]
          exact hmin₂ t₁ ht₁ (Ne.symm hxt₁)
        · have hne1 : keyOf x (hp.2 x hx) ≠ a₁ :=
            fun heq => hxt₁ (hkeyOf_inj_win hp hx ht₁ heq)
          have hne2 : keyOf x (hp.2 x hx) ≠ a₂ :=
            fun heq => hxt₂ (hkeyOf_inj_win hp hx ht₂ heq)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact hmin₂ x hx hxt₂
      · simp [sw, mul_assoc]
  have hfiber_mul : ∀ {p : ℕ} (hp : ValidWin p) (t : ℕ) (ht : t ∈ Finset.Ico p (p + q + 1)),
      (q + 1) * ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = t).card =
      Fintype.card (Equiv.Perm (Fin M)) := by
    intro p hp t ht
    have hsum : ∑ x ∈ Finset.Ico p (p + q + 1),
        ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = x).card =
        Fintype.card (Equiv.Perm (Fin M)) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨winMin σ p, winMin_mem σ hp, rfl⟩
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ hx hy
        exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hconst : ∀ x ∈ Finset.Ico p (p + q + 1),
        ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = x).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = t).card :=
      fun x hx => hfiber_eq hp x t hx ht
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico] at hsum
    have hlen : p + q + 1 - p = q + 1 := by omega
    rw [hlen, nsmul_eq_mul] at hsum
    exact hsum
  have hsum_left : (q + 1) * ∑ σ : Equiv.Perm (Fin M), (LeftMin σ).card ≤
      n * Fintype.card (Equiv.Perm (Fin M)) := by
    have hswap : ∑ σ : Equiv.Perm (Fin M), (LeftMin σ).card =
        ∑ p ∈ validWins,
          ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ => winMin σ p = p).card := by
      simp only [LeftMin, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ p ∈ validWins,
        (q + 1) * ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ =>
          winMin σ p = p).card = Fintype.card (Equiv.Perm (Fin M)) := fun p hp =>
      hfiber_mul (Finset.mem_filter.mp hp).2 p (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : validWins.card ≤ n := by
      calc validWins.card ≤ (Finset.range n).card := Finset.card_filter_le _ _
        _ = n := Finset.card_range n
    exact Nat.mul_le_mul_right _ hcard
  have hsum_right : (q + 1) * ∑ σ : Equiv.Perm (Fin M), (RightMin σ).card ≤
      n * Fintype.card (Equiv.Perm (Fin M)) := by
    have hswap : ∑ σ : Equiv.Perm (Fin M), (RightMin σ).card =
        ∑ p ∈ validWins,
          ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ =>
            winMin σ p = p + q).card := by
      simp only [RightMin, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ p ∈ validWins,
        (q + 1) * ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun σ =>
          winMin σ p = p + q).card = Fintype.card (Equiv.Perm (Fin M)) := fun p hp =>
      hfiber_mul (Finset.mem_filter.mp hp).2 (p + q) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : validWins.card ≤ n := by
      calc validWins.card ≤ (Finset.range n).card := Finset.card_filter_le _ _
        _ = n := Finset.card_range n
    exact Nat.mul_le_mul_right _ hcard
  have hex_good_σ : ∃ σ : Equiv.Perm (Fin M),
      (q + 1) * ((LeftMin σ).card + (RightMin σ).card) ≤ 2 * n := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _σ : Equiv.Perm (Fin M), (2 * n) <
        ∑ σ : Equiv.Perm (Fin M), (q + 1) * ((LeftMin σ).card + (RightMin σ).card) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hall σ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
    have hcomb : ∑ σ : Equiv.Perm (Fin M), (q + 1) * ((LeftMin σ).card + (RightMin σ).card) =
        (q + 1) * ∑ σ : Equiv.Perm (Fin M), (LeftMin σ).card +
        (q + 1) * ∑ σ : Equiv.Perm (Fin M), (RightMin σ).card := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add]
    rw [hcomb] at hgt
    linarith [hsum_left, hsum_right]
  obtain ⟨σ, hσ_bound⟩ := hex_good_σ
  let Bstart : Finset ℕ := (Finset.range n).filter fun k =>
    0 < k ∧ k + 3 * q ≤ n ∧ minPeriod (slice S k (k + 3 * q)) ≤ q ∧
      S[k - 1]? ≠ S[k - 1 + minPeriod (slice S k (k + 3 * q))]?
  have mem_Bstart : ∀ k, k ∈ Bstart ↔
      0 < k ∧ k + 3 * q ≤ n ∧ minPeriod (slice S k (k + 3 * q)) ≤ q ∧
        S[k - 1]? ≠ S[k - 1 + minPeriod (slice S k (k + 3 * q))]? := by
    intro k
    simp only [Bstart, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, h1, h2, h3, h4⟩
  have hBstart_card : Bstart.card ≤ n / q + 1 := by
    apply card_le_div_add_one_of_spaced (step := q) (by omega)
    · intro k hk; exact Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    · intro k₁ hk₁ k₂ hk₂ hlt
      by_contra hclose
      obtain ⟨_, hk₁_le, hp₁_le, _⟩ := (mem_Bstart k₁).mp hk₁
      obtain ⟨_, hk₂_le, hp₂_le, hbrk₂⟩ := (mem_Bstart k₂).mp hk₂
      have hne₁ : slice S k₁ (k₁ + 3 * q) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hk₁_le, List.length_nil] at this; omega
      have hne₂ : slice S k₂ (k₂ + 3 * q) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hk₂_le, List.length_nil] at this; omega
      let p₁ := minPeriod (slice S k₁ (k₁ + 3 * q))
      let p₂ := minPeriod (slice S k₂ (k₂ + 3 * q))
      have hp₁ : IsPeriod (slice S k₁ (k₁ + 3 * q)) p₁ := isPeriod_minPeriod hne₁
      have hp₂ : IsPeriod (slice S k₂ (k₂ + 3 * q)) p₂ := isPeriod_minPeriod hne₂
      have hov : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ min (k₁ + 3 * q) (k₂ + 3 * q) - max k₁ k₂ := by
        have := Nat.gcd_pos_of_pos_left p₂ hp₁.1
        omega
      have hunion := fine_wilf_overlap hk₁_le hk₂_le hp₁ hp₂ hov
      rw [min_eq_left (le_of_lt hlt), max_eq_right (by omega : k₁ + 3 * q ≤ k₂ + 3 * q)] at hunion
      have hp₂_per : IsPeriod (slice S k₁ (k₂ + 3 * q)) p₂ :=
        isPeriod_of_dvd hunion hp₂.1 (Nat.gcd_dvd_right p₁ p₂)
      have heq := hp₂_per.2 (k₂ - 1 - k₁) (by rw [slice_length S hk₂_le]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at heq
      have e1 : k₁ + (k₂ - 1 - k₁) = k₂ - 1 := by omega
      have e2 : k₁ + (k₂ - 1 - k₁ + p₂) = k₂ - 1 + p₂ := by omega
      rw [e1, e2] at heq
      exact hbrk₂ heq
  let P : Finset ℕ := Pmin σ ∪ Bstart ∪ {n - 1 - q}
  have hP_sub : ∀ i ∈ P, i < n := by
    intro i hi
    simp only [P, Finset.mem_union, Finset.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      have hv := (Finset.mem_filter.mp hp).2
      have hm := Finset.mem_Ico.mp (winMin_mem σ hv)
      have := hv.1
      omega
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    · omega
  have hQ_transfer : ∀ {a b : ℕ}, a + 3 * q ≤ n → b + 3 * q ≤ n →
      slice S a (a + 3 * q) = slice S b (b + 3 * q) → (a ∈ Q ↔ b ∈ Q) := by
    intro a b ha hb hslice
    rw [mem_Q, mem_Q, hslice]
    exact ⟨fun ⟨_, h⟩ => ⟨hb, h⟩, fun ⟨_, h⟩ => ⟨ha, h⟩⟩
  have hValidWin_transfer : ∀ {p₁ p₂ : ℕ}, p₁ + 4 * q ≤ n → p₂ + 4 * q ≤ n →
      slice S p₁ (p₁ + 4 * q) = slice S p₂ (p₂ + 4 * q) → (ValidWin p₁ ↔ ValidWin p₂) := by
    intro p₁ p₂ hp₁ hp₂ hslice
    have hsub : ∀ d ≤ q, slice S (p₁ + d) (p₁ + d + 3 * q) =
        slice S (p₂ + d) (p₂ + d + 3 * q) := by
      intro d hd
      have e1 : slice S (p₁ + d) (p₁ + d + 3 * q) =
          slice (slice S p₁ (p₁ + 4 * q)) d (d + 3 * q) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      have e2 : slice S (p₂ + d) (p₂ + d + 3 * q) =
          slice (slice S p₂ (p₂ + 4 * q)) d (d + 3 * q) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      rw [e1, e2, hslice]
    constructor
    · intro hv₁
      refine ⟨hp₂, fun x hx => ?_⟩
      rw [Finset.mem_Ico] at hx
      have h := (hQ_transfer (by omega) (by omega) (hsub (x - p₂) (by omega))).mp
        (hv₁.2 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      have hx' : p₂ + (x - p₂) = x := by omega
      rwa [hx'] at h
    · intro hv₂
      refine ⟨hp₁, fun x hx => ?_⟩
      rw [Finset.mem_Ico] at hx
      have h := (hQ_transfer (by omega) (by omega) (hsub (x - p₁) (by omega))).mpr
        (hv₂.2 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      have hx' : p₁ + (x - p₁) = x := by omega
      rwa [hx'] at h
  have hwinMin_transfer : ∀ {p₁ p₂ d : ℕ} (hv₁ : ValidWin p₁) (hv₂ : ValidWin p₂),
      d ≤ q → slice S p₁ (p₁ + 4 * q) = slice S p₂ (p₂ + 4 * q) →
      (winMin σ p₁ = p₁ + d ↔ winMin σ p₂ = p₂ + d) := by
    intro p₁ p₂ d hv₁ hv₂ hd hslice
    have hsub : ∀ r ≤ q, slice S (p₁ + r) (p₁ + r + 3 * q) =
        slice S (p₂ + r) (p₂ + r + 3 * q) := by
      intro r hr
      have e1 : slice S (p₁ + r) (p₁ + r + 3 * q) =
          slice (slice S p₁ (p₁ + 4 * q)) r (r + 3 * q) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      have e2 : slice S (p₂ + r) (p₂ + r + 3 * q) =
          slice (slice S p₂ (p₂ + 4 * q)) r (r + 3 * q) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      rw [e1, e2, hslice]
    have hd₁ : p₁ + d ∈ Finset.Ico p₁ (p₁ + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hd₂ : p₂ + d ∈ Finset.Ico p₂ (p₂ + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [winMin_eq_iff σ hv₁ hd₁, winMin_eq_iff σ hv₂ hd₂]
    constructor
    · intro h₁ x hx hne
      have hx' := Finset.mem_Ico.mp hx
      let r := x - p₂
      have hr : r ≤ q := by omega
      have hx_eq : x = p₂ + r := by omega
      have h1_mem : p₁ + r ∈ Finset.Ico p₁ (p₁ + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h1_lt := h₁ (p₁ + r) h1_mem (by omega)
      have hk_d : rk σ (p₁ + d) (hv₁.2 _ hd₁) = rk σ (p₂ + d) (hv₂.2 _ hd₂) :=
        congrArg (fun z => (σ z).1) (hkeyOf_eq (hv₁.2 _ hd₁) (hv₂.2 _ hd₂) (hsub d hd))
      have hk_r : rk σ (p₁ + r) (hv₁.2 _ h1_mem) = rk σ x (hv₂.2 x hx) :=
        congrArg (fun z => (σ z).1)
          (hkeyOf_eq (hv₁.2 _ h1_mem) (hv₂.2 x hx) (by rw [hx_eq]; exact hsub r hr))
      omega
    · intro h₂ x hx hne
      have hx' := Finset.mem_Ico.mp hx
      let r := x - p₁
      have hr : r ≤ q := by omega
      have hx_eq : x = p₁ + r := by omega
      have h2_mem : p₂ + r ∈ Finset.Ico p₂ (p₂ + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h2_lt := h₂ (p₂ + r) h2_mem (by omega)
      have hk_d : rk σ (p₁ + d) (hv₁.2 _ hd₁) = rk σ (p₂ + d) (hv₂.2 _ hd₂) :=
        congrArg (fun z => (σ z).1) (hkeyOf_eq (hv₁.2 _ hd₁) (hv₂.2 _ hd₂) (hsub d hd))
      have hk_r : rk σ x (hv₁.2 x hx) = rk σ (p₂ + r) (hv₂.2 _ h2_mem) :=
        congrArg (fun z => (σ z).1)
          (hkeyOf_eq (hv₁.2 x hx) (hv₂.2 _ h2_mem) (by rw [hx_eq]; exact hsub r hr))
      omega
  have hBstart_transfer : ∀ {a b : ℕ}, 0 < a → a + 3 * q ≤ n → 0 < b → b + 3 * q ≤ n →
      slice S (a - 1) (a + 3 * q) = slice S (b - 1) (b + 3 * q) →
      (a ∈ Bstart ↔ b ∈ Bstart) := by
    intro a b ha0 hale hb0 hble hslice
    have hcore : slice S a (a + 3 * q) = slice S b (b + 3 * q) := by
      have e1 : slice S a (a + 3 * q) = slice (slice S (a - 1) (a + 3 * q)) 1 (1 + 3 * q) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have e2 : slice S b (b + 3 * q) = slice (slice S (b - 1) (b + 3 * q)) 1 (1 + 3 * q) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      rw [e1, e2, hslice]
    have hchar : ∀ m < 3 * q + 1, S[a - 1 + m]? = S[b - 1 + m]? := by
      intro m hm
      have h := congrArg (fun l => l[m]?) hslice
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
      exact h
    rw [mem_Bstart, mem_Bstart, hcore]
    constructor
    · rintro ⟨_, _, hp, hne⟩
      refine ⟨hb0, hble, hp, ?_⟩
      have h0 := hchar 0 (by omega)
      have h1 := hchar (minPeriod (slice S b (b + 3 * q))) (by omega)
      simp only [Nat.add_zero] at h0
      rwa [← h0, ← h1]
    · rintro ⟨_, _, hp, hne⟩
      refine ⟨ha0, hale, hp, ?_⟩
      have h0 := hchar 0 (by omega)
      have h1 := hchar (minPeriod (slice S b (b + 3 * q))) (by omega)
      simp only [Nat.add_zero] at h0
      rwa [h0, h1]
  refine ⟨P, ?_, ?_, ?_⟩
  · refine ⟨hτ4, h2τ, hP_sub, ?_, ?_, ?_⟩
    · intro i j hi1 hi2 hj1 hj2 hctx
      have hi_ne : i ≠ n - 1 - q := by omega
      have hj_ne : j ≠ n - 1 - q := by omega
      have hsub_ctx : ∀ {a b : ℕ}, a ≤ b → b ≤ 2 * τ + 1 →
          slice S (i - τ + a) (i - τ + b) = slice S (j - τ + a) (j - τ + b) := by
        intro a b hab hb
        have e1 : slice S (i - τ + a) (i - τ + b) =
            slice (slice S (i - τ) (i + τ + 1)) a b := (slice_slice S (by omega)).symm
        have e2 : slice S (j - τ + a) (j - τ + b) =
            slice (slice S (j - τ) (j + τ + 1)) a b := (slice_slice S (by omega)).symm
        rw [e1, e2, hctx]
      have hB : i ∈ Bstart ↔ j ∈ Bstart := by
        apply hBstart_transfer (by omega) (by omega) (by omega) (by omega)
        have := hsub_ctx (a := τ - 1) (b := τ + 3 * q) (by omega) (by omega)
        have e1 : i - τ + (τ - 1) = i - 1 := by omega
        have e2 : i - τ + (τ + 3 * q) = i + 3 * q := by omega
        have e3 : j - τ + (τ - 1) = j - 1 := by omega
        have e4 : j - τ + (τ + 3 * q) = j + 3 * q := by omega
        rwa [e1, e2, e3, e4] at this
      have hPm : i ∈ Pmin σ ↔ j ∈ Pmin σ := by
        simp only [Pmin, Finset.mem_image, validWins, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨p, ⟨_, hpv⟩, hwp⟩
          have hpm := Finset.mem_Ico.mp (winMin_mem σ hpv)
          rw [hwp] at hpm
          let d := i - p
          have hd : d ≤ q := by omega
          let p' := j - d
          have hwin_eq : slice S p (p + 4 * q) = slice S p' (p' + 4 * q) := by
            have := hsub_ctx (a := τ - d) (b := τ - d + 4 * q) (by omega) (by omega)
            have e1 : i - τ + (τ - d) = p := by omega
            have e2 : i - τ + (τ - d + 4 * q) = p + 4 * q := by omega
            have e3 : j - τ + (τ - d) = p' := by omega
            have e4 : j - τ + (τ - d + 4 * q) = p' + 4 * q := by omega
            rwa [e1, e2, e3, e4] at this
          have hpv' : ValidWin p' :=
            (hValidWin_transfer (by omega) (by omega) hwin_eq).mp hpv
          refine ⟨p', ⟨by omega, hpv'⟩, ?_⟩
          have h1 := (hwinMin_transfer hpv hpv' hd hwin_eq).mp (by omega)
          omega
        · rintro ⟨p', ⟨_, hpv'⟩, hwp'⟩
          have hpm := Finset.mem_Ico.mp (winMin_mem σ hpv')
          rw [hwp'] at hpm
          let d := j - p'
          have hd : d ≤ q := by omega
          let p := i - d
          have hwin_eq : slice S p (p + 4 * q) = slice S p' (p' + 4 * q) := by
            have := hsub_ctx (a := τ - d) (b := τ - d + 4 * q) (by omega) (by omega)
            have e1 : i - τ + (τ - d) = p := by omega
            have e2 : i - τ + (τ - d + 4 * q) = p + 4 * q := by omega
            have e3 : j - τ + (τ - d) = p' := by omega
            have e4 : j - τ + (τ - d + 4 * q) = p' + 4 * q := by omega
            rwa [e1, e2, e3, e4] at this
          have hpv : ValidWin p :=
            (hValidWin_transfer (by omega) (by omega) hwin_eq).mpr hpv'
          refine ⟨p, ⟨by omega, hpv⟩, ?_⟩
          have h1 := (hwinMin_transfer hpv hpv' hd hwin_eq).mpr (by omega)
          omega
      simp only [P, Finset.mem_union, Finset.mem_singleton, hi_ne, hj_ne, or_false]
      exact or_congr hPm hB
    · intro i hi j hj ℓ hiℓ hjℓ hslice d hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simpa using ⟨fun _ => hj, fun _ => hi⟩
      · have hid_ne : i + d ≠ n - 1 - q := by omega
        have hjd_ne : j + d ≠ n - 1 - q := by omega
        have hi_ne : i ≠ n - 1 - q := by omega
        have hj_ne : j ≠ n - 1 - q := by omega
        have hsub_right : ∀ {a b : ℕ}, a ≤ b → b ≤ ℓ + 1 →
            slice S (i + a) (i + b) = slice S (j + a) (j + b) := by
          intro a b hab hb
          have e1 : slice S (i + a) (i + b) = slice (slice S i (i + ℓ + 1)) a b :=
            (slice_slice S (by omega)).symm
          have e2 : slice S (j + a) (j + b) = slice (slice S j (j + ℓ + 1)) a b :=
            (slice_slice S (by omega)).symm
          rw [e1, e2, hslice]
        have hB : i + d ∈ Bstart ↔ j + d ∈ Bstart := by
          apply hBstart_transfer (by omega) (by omega) (by omega) (by omega)
          have := hsub_right (a := d - 1) (b := d + 3 * q) (by omega) (by omega)
          have e1 : i + (d - 1) = i + d - 1 := by omega
          have e2 : j + (d - 1) = j + d - 1 := by omega
          rwa [e1, e2, ← Nat.add_assoc, ← Nat.add_assoc] at this
        have hPm_imp : ∀ {u v : ℕ}, u ∈ P → v ∈ P → u + ℓ < n → v + ℓ < n →
            slice S u (u + ℓ + 1) = slice S v (v + ℓ + 1) →
            u + d ∈ Pmin σ → v + d ∈ Pmin σ := by
          intro u v hu hv huℓ hvℓ h_uv hud_pm
          have hsub_uv : ∀ {a b : ℕ}, a ≤ b → b ≤ ℓ + 1 →
              slice S (u + a) (u + b) = slice S (v + a) (v + b) := by
            intro a b hab hb
            have e1 : slice S (u + a) (u + b) = slice (slice S u (u + ℓ + 1)) a b :=
              (slice_slice S (by omega)).symm
            have e2 : slice S (v + a) (v + b) = slice (slice S v (v + ℓ + 1)) a b :=
              (slice_slice S (by omega)).symm
            rw [e1, e2, h_uv]
          obtain ⟨p, hp, hwp⟩ := Finset.mem_image.mp hud_pm
          have hpv : ValidWin p := (Finset.mem_filter.mp hp).2
          have hpm := Finset.mem_Ico.mp (winMin_mem σ hpv)
          rw [hwp] at hpm
          by_cases hpu : u ≤ p
          · let off := p - u
            let p' := v + off
            have hwin_eq : slice S p (p + 4 * q) = slice S p' (p' + 4 * q) := by
              have := hsub_uv (a := off) (b := off + 4 * q) (by omega) (by omega)
              have e1 : u + off = p := by omega
              have e2 : u + (off + 4 * q) = p + 4 * q := by omega
              have e3 : v + (off + 4 * q) = p' + 4 * q := by omega
              rwa [e1, e2, e3] at this
            have hpv' : ValidWin p' :=
              (hValidWin_transfer (by omega) (by omega) hwin_eq).mp hpv
            refine Finset.mem_image.mpr ⟨p', Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hpv'⟩, ?_⟩
            have h1 := (hwinMin_transfer hpv hpv' (d := u + d - p) (by omega) hwin_eq).mp (by omega)
            omega
          · have hlt_pu : p < u := by omega
            have hu_in_p : u ∈ Finset.Ico p (p + q + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hu_Q : u ∈ Q := hpv.2 u hu_in_p
            have hv_Q : v ∈ Q :=
              (hQ_transfer (by omega) (by omega) (by
                simpa using hsub_uv (a := 0) (b := 3 * q) (by omega) (by omega))).mp hu_Q
            have hv_pm : v ∈ Pmin σ := by
              simp only [P, Finset.mem_union, Finset.mem_singleton] at hv
              rcases hv with (h1 | h2) | h3
              · exact h1
              · exfalso
                have h2' := (mem_Bstart v).mp h2
                have hQ' := (mem_Q v).mp hv_Q
                omega
              · omega
            obtain ⟨r₀, hr₀, hwr₀⟩ := Finset.mem_image.mp hv_pm
            have hr₀v : ValidWin r₀ := (Finset.mem_filter.mp hr₀).2
            have hr₀m := Finset.mem_Ico.mp (winMin_mem σ hr₀v)
            rw [hwr₀] at hr₀m
            have hud_lt_u : rk σ (u + d) (hpv.2 _ (by rw [← hwp]; exact winMin_mem σ hpv)) <
                rk σ u hu_Q := by
              have := winMin_lt σ hpv hu_in_p (by omega)
              simpa only [hwp] using this
            have hud_Q : u + d ∈ Q := hpv.2 (u + d) (by rw [← hwp]; exact winMin_mem σ hpv)
            have hvd_Q : v + d ∈ Q :=
              (hQ_transfer (by omega) (by omega) (by
                simpa [Nat.add_assoc] using hsub_uv (a := d) (b := d + 3 * q)
                  (by omega) (by omega))).mp hud_Q
            have hrk_uv : rk σ u hu_Q = rk σ v hv_Q :=
              congrArg (fun z => (σ z).1) (hkeyOf_eq hu_Q hv_Q (by
                simpa using hsub_uv (a := 0) (b := 3 * q) (by omega) (by omega)))
            have hrk_udvd : rk σ (u + d) hud_Q = rk σ (v + d) hvd_Q :=
              congrArg (fun z => (σ z).1) (hkeyOf_eq hud_Q hvd_Q (by
                simpa [Nat.add_assoc] using hsub_uv (a := d) (b := d + 3 * q)
                  (by omega) (by omega)))
            have hr₀_le : r₀ + q + 1 ≤ v + d := by
              by_contra hlt_vd
              have hvd_in : v + d ∈ Finset.Ico r₀ (r₀ + q + 1) :=
                Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hlt := winMin_lt σ hr₀v hvd_in (by omega)
              simp only [hwr₀] at hlt
              omega
            let r := v - (u - p)
            have hup_le_v : u - p ≤ v := by omega
            have hr_ge : r₀ < r := by omega
            have hr_valid : ValidWin r := by
              refine ⟨by omega, fun x hx => ?_⟩
              rw [Finset.mem_Ico] at hx
              by_cases hxv : x < v
              · exact hr₀v.2 x (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              · let off := x - v
                have hoff_le : off ≤ q := by omega
                have hx_eq : x = v + off := by omega
                have huoff : u + off ∈ Finset.Ico p (p + q + 1) :=
                  Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                have hq_uoff := hpv.2 (u + off) huoff
                have h := (hQ_transfer (a := u + off) (b := v + off) (by omega) (by omega) (by
                  simpa [Nat.add_assoc] using hsub_uv (a := off) (b := off + 3 * q)
                    (by omega) (by omega))).mp hq_uoff
                rwa [← hx_eq] at h
            have hvd_in_r : v + d ∈ Finset.Ico r (r + q + 1) :=
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hr_valid⟩, ?_⟩
            rw [winMin_eq_iff σ hr_valid hvd_in_r]
            intro x hx hne
            have hx' := Finset.mem_Ico.mp hx
            by_cases hxv : x < v
            · have hx_in_r0 : x ∈ Finset.Ico r₀ (r₀ + q + 1) :=
                Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hv_lt_x := winMin_lt σ hr₀v hx_in_r0 (by omega)
              simp only [hwr₀] at hv_lt_x
              omega
            · let off := x - v
              have hoff_le : off ≤ q := by omega
              have hx_eq : x = v + off := by omega
              have huoff : u + off ∈ Finset.Ico p (p + q + 1) :=
                Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hlt := winMin_lt σ hpv huoff (by omega)
              simp only [hwp] at hlt
              have hrk_x : rk σ (u + off) (hpv.2 _ huoff) = rk σ x (hr_valid.2 x hx) :=
                congrArg (fun z => (σ z).1) (hkeyOf_eq (hpv.2 _ huoff) (hr_valid.2 x hx) (by
                  rw [hx_eq]
                  simpa [Nat.add_assoc] using hsub_uv (a := off) (b := off + 3 * q)
                    (by omega) (by omega)))
              omega
        simp only [P, Finset.mem_union, Finset.mem_singleton, hid_ne, hjd_ne, or_false]
        exact or_congr ⟨hPm_imp hi hj hiℓ hjℓ hslice, hPm_imp hj hi hjℓ hiℓ hslice.symm⟩ hB
    · intro i j hi hj hij hgap
      have hj_le : j ≤ n - 1 - q := by
        by_contra hgt
        have hmem : n - 1 - q ∈ P := by simp [P]
        exact hgap (n - 1 - q) (by omega) (by omega) hmem
      have hjq : j + 1 + q ≤ n := by omega
      have hi1_notQ : i + 1 ∉ Q := by
        have hnotv : ¬ ValidWin (i + 1) := by
          intro hv
          have hm := Finset.mem_Ico.mp (winMin_mem σ hv)
          have hmem : winMin σ (i + 1) ∈ P := by
            simp only [P, Finset.mem_union]
            left; left
            exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hv⟩, rfl⟩
          exact hgap _ (by omega) (by omega) hmem
        have hex_notQ : ∃ y ∈ Finset.Ico (i + 1) (i + 1 + q + 1), y ∉ Q := by
          by_contra hall
          push Not at hall
          exact hnotv ⟨by omega, hall⟩
        let bad := (Finset.Ico (i + 1) (i + 1 + q + 1)).filter (· ∉ Q)
        have hne_bad : bad.Nonempty := by
          obtain ⟨y, hy1, hy2⟩ := hex_notQ
          exact ⟨y, Finset.mem_filter.mpr ⟨hy1, hy2⟩⟩
        let y := bad.min' hne_bad
        have hy_mem := Finset.mem_filter.mp (Finset.min'_mem bad hne_bad)
        have hy_ico := Finset.mem_Ico.mp hy_mem.1
        by_cases hy_eq : y = i + 1
        · rw [← hy_eq]; exact hy_mem.2
        · exfalso
          have hym1_Q : y - 1 ∈ Q := by
            by_contra hnot
            have : y - 1 ∈ bad :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hnot⟩
            have := Finset.min'_le bad (y - 1) this
            omega
          have hy_per : minPeriod (slice S y (y + 3 * q)) ≤ q := by
            by_contra hgt
            exact hy_mem.2 ((mem_Q y).mpr ⟨by omega, by omega⟩)
          have hy_brk : S[y - 1]? ≠ S[y - 1 + minPeriod (slice S y (y + 3 * q))]? := by
            intro heq
            have hne_y : slice S y (y + 3 * q) ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [slice_length S (by omega), List.length_nil] at this; omega
            let py := minPeriod (slice S y (y + 3 * q))
            have hpy : IsPeriod (slice S y (y + 3 * q)) py := isPeriod_minPeriod hne_y
            have hext : IsPeriod (slice S (y - 1) (y + 3 * q)) py := by
              refine ⟨hpy.1, fun m hm => ?_⟩
              rw [slice_length S (by omega)] at hm
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
              rcases Nat.eq_zero_or_pos m with rfl | hmpos
              · simpa [py] using heq
              · have h := hpy.2 (m - 1) (by rw [slice_length S (by omega)]; omega)
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at h
                have e1 : y + (m - 1) = y - 1 + m := by omega
                have e2 : y + (m - 1 + py) = y - 1 + (m + py) := by omega
                rwa [e1, e2] at h
            have hsub : slice S (y - 1) (y - 1 + 3 * q) =
                slice (slice S (y - 1) (y + 3 * q)) 0 (3 * q) := by
              rw [slice_slice S (by omega)]; simp only [Nat.add_zero]
            have hper_ym1 : IsPeriod (slice S (y - 1) (y - 1 + 3 * q)) py := by
              rw [hsub]
              exact isPeriod_slice hext (by rw [slice_length S (by omega)]; omega)
            have := minPeriod_le_of_isPeriod hper_ym1
            have := ((mem_Q (y - 1)).mp hym1_Q).2
            omega
          have hy_in_P : y ∈ P := by
            simp only [P, Finset.mem_union]
            left; right
            exact (mem_Bstart y).mpr ⟨by omega, by omega, hy_per, hy_brk⟩
          exact hgap y (by omega) (by omega) hy_in_P
      have hall_notQ : ∀ k, i + 1 ≤ k → k ≤ j + 1 - 3 * q → k ∉ Q := by
        intro k hk1 hk2
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          by_cases hkeq : k = i + 1
          · rwa [hkeq]
          · intro hkQ
            have hkm1_notQ : k - 1 ∉ Q := ih (k - 1) (by omega) (by omega) (by omega)
            have hkm1_per : minPeriod (slice S (k - 1) (k - 1 + 3 * q)) ≤ q := by
              by_contra hgt
              exact hkm1_notQ ((mem_Q (k - 1)).mpr ⟨by omega, by omega⟩)
            have hwin_Q : ValidWin k := by
              refine ⟨by omega, fun z hz => ?_⟩
              rw [Finset.mem_Ico] at hz
              by_contra hz_notQ
              have hz_per : minPeriod (slice S z (z + 3 * q)) ≤ q := by
                by_contra hgt
                exact hz_notQ ((mem_Q z).mpr ⟨by omega, by omega⟩)
              have hne1 : slice S (k - 1) (k - 1 + 3 * q) ≠ [] := by
                intro hnil; have := congrArg List.length hnil
                rw [slice_length S (by omega), List.length_nil] at this; omega
              have hne2 : slice S z (z + 3 * q) ≠ [] := by
                intro hnil; have := congrArg List.length hnil
                rw [slice_length S (by omega), List.length_nil] at this; omega
              let p₁ := minPeriod (slice S (k - 1) (k - 1 + 3 * q))
              let p₂ := minPeriod (slice S z (z + 3 * q))
              have hp₁ : IsPeriod (slice S (k - 1) (k - 1 + 3 * q)) p₁ := isPeriod_minPeriod hne1
              have hp₂ : IsPeriod (slice S z (z + 3 * q)) p₂ := isPeriod_minPeriod hne2
              have hov : p₁ + p₂ - Nat.gcd p₁ p₂ ≤
                  min (k - 1 + 3 * q) (z + 3 * q) - max (k - 1) z := by
                have := Nat.gcd_pos_of_pos_left p₂ hp₁.1
                omega
              have hunion := fine_wilf_overlap (by omega) (by omega) hp₁ hp₂ hov
              rw [min_eq_left (by omega : k - 1 ≤ z),
                max_eq_right (by omega : k - 1 + 3 * q ≤ z + 3 * q)] at hunion
              have hsub_k : slice S k (k + 3 * q) =
                  slice (slice S (k - 1) (z + 3 * q)) 1 (1 + 3 * q) := by
                rw [slice_slice S (by omega)]; congr 1 <;> omega
              have hper_k : IsPeriod (slice S k (k + 3 * q)) (Nat.gcd p₁ p₂) := by
                rw [hsub_k]
                exact isPeriod_slice hunion (by rw [slice_length S (by omega)]; omega)
              have hle1 : minPeriod (slice S k (k + 3 * q)) ≤ Nat.gcd p₁ p₂ :=
                minPeriod_le_of_isPeriod hper_k
              have hle2 : Nat.gcd p₁ p₂ ≤ p₁ := Nat.gcd_le_left p₂ hp₁.1
              have hgt_k := ((mem_Q k).mp hkQ).2
              omega
            have hm := Finset.mem_Ico.mp (winMin_mem σ hwin_Q)
            have hmem : winMin σ k ∈ P := by
              simp only [P, Finset.mem_union]
              left; left
              exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), hwin_Q⟩, rfl⟩
            exact hgap _ (by omega) (by omega) hmem
      have hglue : ∀ r, i + 1 + 3 * q ≤ r → r ≤ j + 1 →
          minPeriod (slice S (i + 1) r) ≤ q := by
        intro r hr1 hr2
        induction r with
        | zero => omega
        | succ r ih =>
          by_cases hbase : r < i + 1 + 3 * q
          · have hreq : r + 1 = i + 1 + 3 * q := by omega
            rw [hreq]
            by_contra hgt
            exact hall_notQ (i + 1) le_rfl (by omega) ((mem_Q (i + 1)).mpr ⟨by omega, by omega⟩)
          · have hprev : minPeriod (slice S (i + 1) r) ≤ q := ih (by omega) (by omega)
            let k := r + 1 - 3 * q
            have hk_notQ : k ∉ Q := hall_notQ k (by omega) (by omega)
            have hk_per : minPeriod (slice S k (k + 3 * q)) ≤ q := by
              by_contra hgt
              exact hk_notQ ((mem_Q k).mpr ⟨by omega, by omega⟩)
            have hne1 : slice S (i + 1) r ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [slice_length S (by omega), List.length_nil] at this; omega
            have hne2 : slice S k (k + 3 * q) ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [slice_length S (by omega), List.length_nil] at this; omega
            let p₁ := minPeriod (slice S (i + 1) r)
            let p₂ := minPeriod (slice S k (k + 3 * q))
            have hp₁ : IsPeriod (slice S (i + 1) r) p₁ := isPeriod_minPeriod hne1
            have hp₂ : IsPeriod (slice S k (k + 3 * q)) p₂ := isPeriod_minPeriod hne2
            have hov : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ min r (k + 3 * q) - max (i + 1) k := by
              have := Nat.gcd_pos_of_pos_left p₂ hp₁.1
              omega
            have hunion := fine_wilf_overlap (by omega) (by omega) hp₁ hp₂ hov
            have hmin_eq : min (i + 1) k = i + 1 := min_eq_left (by omega)
            have hmax_eq : max r (k + 3 * q) = r + 1 := by
              have : k + 3 * q = r + 1 := by omega
              rw [this]; exact max_eq_right (Nat.le_succ r)
            rw [hmin_eq, hmax_eq] at hunion
            exact (minPeriod_le_of_isPeriod hunion).trans ((Nat.gcd_le_left p₂ hp₁.1).trans hprev)
      have hper_ip1 : minPeriod (slice S (i + 1) (j + 1)) ≤ q :=
        hglue (j + 1) (by omega) le_rfl
      have hne_big : slice S (i + 1) (j + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S (by omega), List.length_nil] at this; omega
      let p_big := minPeriod (slice S (i + 1) (j + 1))
      have hp_big : IsPeriod (slice S (i + 1) (j + 1)) p_big := isPeriod_minPeriod hne_big
      have hpeq : minPeriod (slice S (i + 1) (i + 1 + 3 * q)) = p_big :=
        minPeriod_eq_of_sub_periodic (by omega) (by omega) le_rfl hp_big hper_ip1
      have hnotB : i + 1 ∉ Bstart := fun hB =>
        hgap (i + 1) (by omega) (by omega) (by simp [P, hB])
      have hmatch : S[i]? = S[i + p_big]? := by
        by_contra hne
        apply hnotB
        rw [mem_Bstart, hpeq]
        refine ⟨by omega, by omega, hper_ip1, ?_⟩
        simpa using hne
      have hper_full : IsPeriod (slice S i (j + 1)) p_big := by
        refine ⟨hp_big.1, fun m hm => ?_⟩
        rw [slice_length S (by omega)] at hm
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simpa using hmatch
        · have h := hp_big.2 (m - 1) (by rw [slice_length S (by omega)]; omega)
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
          have e1 : i + 1 + (m - 1) = i + m := by omega
          have e2 : i + 1 + (m - 1 + p_big) = i + (m + p_big) := by omega
          rwa [e1, e2] at h
      have := minPeriod_le_of_isPeriod hper_full
      omega
  · intro i j hij hj hper k hk1 hk2 hkP
    have hk_ne : k ≠ n - 1 - q := by omega
    have hne_ij : slice S i (j + 1) ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S (by omega), List.length_nil] at this; omega
    have hp_ij := isPeriod_minPeriod hne_ij
    have hle_q : minPeriod (slice S i (j + 1)) ≤ q := by omega
    have hk_notQ : k ∉ Q := by
      intro hkQ
      have hsub : slice S k (k + 3 * q) = slice (slice S i (j + 1)) (k - i) (k - i + 3 * q) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have hpk_per : IsPeriod (slice S k (k + 3 * q)) (minPeriod (slice S i (j + 1))) := by
        rw [hsub]
        exact isPeriod_slice hp_ij (by rw [slice_length S (by omega)]; omega)
      have hpk := minPeriod_le_of_isPeriod hpk_per
      have := ((mem_Q k).mp hkQ).2
      omega
    have hk_notPmin : k ∉ Pmin σ := by
      intro hpm
      obtain ⟨p, hp, hwp⟩ := Finset.mem_image.mp hpm
      have hv := (Finset.mem_filter.mp hp).2
      have hm := winMin_mem σ hv
      rw [hwp] at hm
      exact hk_notQ (hv.2 k hm)
    have hk_notBstart : k ∉ Bstart := by
      intro hkB
      obtain ⟨_, _, hpk_le, hbrk⟩ := (mem_Bstart k).mp hkB
      have hsub_ext : slice S (k - 1) (k + 3 * q) =
          slice (slice S i (j + 1)) (k - 1 - i) (k + 3 * q - i) := by
        rw [slice_slice S (by omega)]; congr 1 <;> omega
      have hp_ext_per : IsPeriod (slice S (k - 1) (k + 3 * q)) (minPeriod (slice S i (j + 1))) := by
        rw [hsub_ext]
        exact isPeriod_slice hp_ij (by rw [slice_length S (by omega)]; omega)
      have hne_k : slice S k (k + 3 * q) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S (by omega), List.length_nil] at this; omega
      let pk := minPeriod (slice S k (k + 3 * q))
      have hpk : IsPeriod (slice S k (k + 3 * q)) pk := isPeriod_minPeriod hne_k
      have hov : minPeriod (slice S i (j + 1)) + pk -
          Nat.gcd (minPeriod (slice S i (j + 1))) pk ≤
          min (k + 3 * q) (k + 3 * q) - max (k - 1) k := by
        have := Nat.gcd_pos_of_pos_left pk hp_ij.1
        omega
      have hunion := fine_wilf_overlap (by omega) (by omega) hp_ext_per hpk hov
      rw [min_eq_left (by omega : k - 1 ≤ k), max_self] at hunion
      have hpk_ext : IsPeriod (slice S (k - 1) (k + 3 * q)) pk :=
        isPeriod_of_dvd hunion hpk.1 (Nat.gcd_dvd_right _ _)
      have hmatch := hpk_ext.2 0 (by rw [slice_length S (by omega)]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hmatch
      simp only [Nat.add_zero, Nat.zero_add] at hmatch
      exact hbrk hmatch
    simp only [P, Finset.mem_union, Finset.mem_singleton, hk_ne, hk_notPmin, hk_notBstart,
      or_self] at hkP
  · have hlr : (LeftMin σ).card + (RightMin σ).card ≤ 2 * n / (q + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hσ_bound)
    have hP_le : P.card ≤ (Pmin σ).card + Bstart.card + 1 := by
      have h1 : P.card ≤ (Pmin σ ∪ Bstart).card + ({n - 1 - q} : Finset ℕ).card :=
        Finset.card_union_le (Pmin σ ∪ Bstart) {n - 1 - q}
      have h2 := Finset.card_union_le (Pmin σ) Bstart
      rw [Finset.card_singleton] at h1
      omega
    have hPm_le : (Pmin σ).card ≤ 3 * n / (q + 1) + 1 := by
      have h1 := hPmin_card σ
      have hdiv : n / (q + 1) + 2 * n / (q + 1) ≤ 3 * n / (q + 1) := by
        have ha := Nat.div_mul_le_self n (q + 1)
        have hb := Nat.div_mul_le_self (2 * n) (q + 1)
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      omega
    have hq_div : n / q ≤ 7 * n / τ := by
      have h7q : τ ≤ 7 * q := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
        calc n / q * τ ≤ n / q * (7 * q) := Nat.mul_le_mul_left _ h7q
          _ = 7 * (n / q * q) := by ring
          _ ≤ 7 * n := Nat.mul_le_mul_left 7 (Nat.div_mul_le_self n q))
    have hq1_div : 3 * n / (q + 1) ≤ 21 * n / τ := by
      have h7q : τ ≤ 7 * (q + 1) := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
        calc 3 * n / (q + 1) * τ ≤ 3 * n / (q + 1) * (7 * (q + 1)) := Nat.mul_le_mul_left _ h7q
          _ = 7 * (3 * n / (q + 1) * (q + 1)) := by ring
          _ ≤ 7 * (3 * n) := Nat.mul_le_mul_left 7 (Nat.div_mul_le_self (3 * n) (q + 1))
          _ = 21 * n := by ring)
    have hsum_div : 21 * n / τ + 7 * n / τ ≤ 28 * n / τ := by
      have ha := Nat.div_mul_le_self (21 * n) τ
      have hb := Nat.div_mul_le_self (7 * n) τ
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hBs := hBstart_card
    dsimp only [n] at hP_le hPm_le hq_div hq1_div hsum_div hBs
    omega

end PartitioningSet

end Papers.arxiv_2404_17502
