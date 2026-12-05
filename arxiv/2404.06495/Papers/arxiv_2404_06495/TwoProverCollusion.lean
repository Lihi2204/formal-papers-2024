module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan
   Zhang, Ben Fisch, Benjamin Livshits, "$Prooφ$: A ZKP Market Mechanism", arXiv:2404.06495,
   https://arxiv.org/abs/2404.06495. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06495.SybilAndCapacity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Prover Collusion Analysis (Proposition 8)

This module formalizes Proposition 8 (`prop:collusion-two-prover`, `main.tex:697-700`) of
*"$Proo\varphi$: A ZKP Market Mechanism"* (`arXiv:2404.06495`), proving that whenever two
provers with distinct unit costs collude by changing their bids, there always exist honest bids
for the other provers and users causing the coalition to receive strictly lower joint utility.

## Main results

* `collusion_two_prover_can_lose`: Proposition 8 (`prop:collusion-two-prover`).
-/

public section

namespace Papers.arxiv_2404_06495

open Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SingleParameter.MultiUnit

private theorem exists_third_fin {N : ℕ} (hN : 3 ≤ N) {j₁ j₂ : Fin N} :
    ∃ k : Fin N, k ≠ j₁ ∧ k ≠ j₂ := by
  classical
  have hcard : 1 ≤ ((Finset.univ.erase j₁).erase j₂ : Finset (Fin N)).card := by
    have h1 : (Finset.univ.erase j₁ : Finset (Fin N)).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_fin]
    have h2 : (Finset.univ.erase j₁ : Finset (Fin N)).card - 1 ≤
        ((Finset.univ.erase j₁).erase j₂).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  exact ⟨k, (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1, (Finset.mem_erase.1 hk).1⟩

/-- Given `a < b` and four real points `x₁, x₂, x₃, x₄`, there exists `t ∈ (a, b)` distinct from
all four points. -/
private theorem exists_between_avoiding_four {a b : ℝ} (hab : a < b) (x₁ x₂ x₃ x₄ : ℝ) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ≠ x₁ ∧ t ≠ x₂ ∧ t ≠ x₃ ∧ t ≠ x₄ := by
  let pts : Fin 5 → ℝ := fun r => a + ((r.val + 1 : ℕ) : ℝ) * (b - a) / 6
  have hinj : Function.Injective pts := by
    intro r₁ r₂ heq
    have hpos : (0 : ℝ) < b - a := sub_pos.2 hab
    have h1 : ((r₁.val + 1 : ℕ) : ℝ) = ((r₂.val + 1 : ℕ) : ℝ) := by
      dsimp only [pts] at heq
      nlinarith
    have h2 : r₁.val + 1 = r₂.val + 1 := by exact_mod_cast h1
    exact Fin.ext (by omega)
  have hnot : ∃ r : Fin 5, pts r ∉ ({x₁, x₂, x₃, x₄} : Finset ℝ) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image pts) ⊆ ({x₁, x₂, x₃, x₄} : Finset ℝ) := by
      intro y hy
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
      exact hall r
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
    have h4 : ({x₁, x₂, x₃, x₄} : Finset ℝ).card ≤ 4 := by
      calc ({x₁, x₂, x₃, x₄} : Finset ℝ).card
          ≤ ({x₂, x₃, x₄} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₃, x₄} : Finset ℝ).card + 1 + 1 := by linarith [Finset.card_insert_le x₂ {x₃, x₄}]
        _ ≤ ({x₄} : Finset ℝ).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le x₃ {x₄}]
        _ = 4 := by simp
    omega
  obtain ⟨r, hr⟩ := hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have hr_ge : (1 : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r.val
  have hr_le : ((r.val + 1 : ℕ) : ℝ) ≤ 5 := by
    have : r.val + 1 ≤ 5 := r.isLt
    exact_mod_cast this
  refine ⟨pts r, ?_, ?_, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · dsimp only [pts]; nlinarith
  · dsimp only [pts]; nlinarith

/-- Given `t` and four reals `x₁, x₂, x₃, x₄`, there exists `v > t` such that every `xᵢ > t`
also satisfies `v < xᵢ`. -/
private theorem exists_gt_below_four (t x₁ x₂ x₃ x₄ : ℝ) :
    ∃ v : ℝ, t < v ∧ (t < x₁ → v < x₁) ∧ (t < x₂ → v < x₂) ∧
      (t < x₃ → v < x₃) ∧ (t < x₄ → v < x₄) := by
  let g : ℝ → ℝ := fun x => if t < x then x - t else 1
  have hg_pos : ∀ x, 0 < g x := fun x => by
    dsimp only [g]; split_ifs with h <;> linarith
  set δ := min (g x₁) (min (g x₂) (min (g x₃) (g x₄)))
  have hδ_pos : 0 < δ :=
    lt_min (hg_pos x₁) (lt_min (hg_pos x₂) (lt_min (hg_pos x₃) (hg_pos x₄)))
  refine ⟨t + δ / 2, by linarith, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 : δ ≤ g x₁ := min_le_left _ _
    simp only [g, ite_eq_left h] at h1; linarith
  · intro h; have h2 : δ ≤ g x₂ := (min_le_right _ _).trans (min_le_left _ _)
    simp only [g, ite_eq_left h] at h2; linarith
  · intro h; have h3 : δ ≤ g x₃ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    simp only [g, ite_eq_left h] at h3; linarith
  · intro h; have h4 : δ ≤ g x₄ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    simp only [g, ite_eq_left h] at h4; linarith


/-! ### Proposition 8: Two-Prover Collusion (`prop:collusion-two-prover`) -/

/-- Threshold-market evaluation helper for a two-prover coalition `{j₁, j₂}` with a probe prover
`k` at cost `t` and all remaining provers at cost `M > v`, where `t < v`, `t ∉ {q₁, q₂}`, and
`t < qᵢ → v < qᵢ` for both coalition provers. -/
private theorem twoProver_threshold_jointUtility {N : ℕ} {j₁ j₂ k : Fin N}
    (hj₁₂ : j₁ ≠ j₂) (hkj₁ : k ≠ j₁) (hkj₂ : k ≠ j₂)
    {a₁ a₂ : ℕ} {q₁ q₂ p₁ p₂ t v M : ℝ}
    (htv : t < v) (hvM : v < M)
    (hq₁_sep : q₁ < t ∨ v < q₁) (hq₂_sep : q₂ < t ∨ v < q₂)
    {n : ℕ} (hn : a₁ + a₂ < n) :
    let users : Fin n → ℝ := fun _ => v
    let provers : Fin N → ProverBid := fun x =>
      if x = j₁ then ⟨a₁, q₁⟩ else if x = j₂ then ⟨a₂, q₂⟩ else if x = k then ⟨1, t⟩ else ⟨1, M⟩
    let out := prooPhiOutcome users provers
    outcomeProverUtility out j₁ p₁ + outcomeProverUtility out j₂ p₂ =
      (if q₁ < t then (a₁ : ℝ) * (t - p₁) else 0) +
        (if q₂ < t then (a₂ : ℝ) * (t - p₂) else 0) := by
  classical
  intro users provers out
  have hpk : (provers k).cost = t := by simp [provers, hkj₁, hkj₂]
  have hsep : ∀ x : Fin N, x ≠ k → (provers x).cost < t ∨ v < (provers x).cost := fun x hxk => by
    by_cases hx1 : x = j₁
    · subst hx1; simpa [provers] using hq₁_sep
    · by_cases hx2 : x = j₂
      · subst hx2; simpa [provers, hx1] using hq₂_sep
      · right; simpa [provers, hx1, hx2, hxk] using hvM
  have hsep' : ∀ x : Fin N, x ≠ k → (provers x).cost < t ∨ t < (provers x).cost :=
    fun x hxk => (hsep x hxk).imp id (lt_trans htv)
  obtain ⟨_, hcostL, hlt_iff, hcapL⟩ := threshold_proverRank_props hpk hsep'
  set Slt := Finset.univ.filter fun x : Fin N => (provers x).cost < t
  have hSlt_sub : Slt ⊆ {j₁, j₂} := by
    intro x hx
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hlt := (Finset.mem_filter.1 hx).2
    by_cases hxk : x = k
    · subst hxk; rw [hpk] at hlt; linarith
    · have : (provers x).cost = M := by simp [provers, hnot.1, hnot.2, hxk]
      linarith
  have hcap_le : cumCap provers Slt.card ≤ a₁ + a₂ := by
    rw [hcapL]
    calc ∑ x ∈ Slt, (provers x).capacity
        ≤ ∑ x ∈ ({j₁, j₂} : Finset (Fin N)), (provers x).capacity :=
          Finset.sum_le_sum_of_subset hSlt_sub
      _ = a₁ + a₂ := by
          rw [Finset.sum_pair hj₁₂]; simp [provers, hj₁₂.symm]
  have hℓ : allocProverCount users provers = Slt.card := by
    have h := allocProverCount_threshold_eq (users := users) hpk hsep htv.le
      (fun _ => le_rfl)
      (by
        have heq : cumCap provers ((@Finset.filter _ (fun x : Fin N => (provers x).cost < t)
            (Classical.decPred _) Finset.univ).card) = cumCap provers Slt.card := by
          congr 1
        rw [heq]; omega)
      (by
        have heq : cumCap provers ((@Finset.filter _ (fun x : Fin N => (provers x).cost < t)
            (Classical.decPred _) Finset.univ).card) = cumCap provers Slt.card := by
          congr 1
        rw [heq, feeAtRank_const v (by omega)]; exact htv.le)
    rw [h]
  have hu1 : outcomeProverUtility out j₁ p₁ = if q₁ < t then (a₁ : ℝ) * (t - p₁) else 0 := by
    by_cases h1 : q₁ < t
    · have hr1 : proverRank provers j₁ < allocProverCount users provers := by
        rw [hℓ, hlt_iff]; simpa [provers] using h1
      rw [ite_eq_left h1, prooPhi_proverUtility_of_lt hr1, hℓ, hcostL]; simp [provers]
    · have hr1 : ¬ proverRank provers j₁ < allocProverCount users provers := by
        rw [hℓ, hlt_iff]; simpa [provers] using h1
      rw [ite_eq_right h1, prooPhi_proverUtility_of_not_lt hr1]
  have hu2 : outcomeProverUtility out j₂ p₂ = if q₂ < t then (a₂ : ℝ) * (t - p₂) else 0 := by
    by_cases h2 : q₂ < t
    · have hr2 : proverRank provers j₂ < allocProverCount users provers := by
        rw [hℓ, hlt_iff]; simpa [provers, hj₁₂.symm] using h2
      rw [ite_eq_left h2, prooPhi_proverUtility_of_lt hr2, hℓ, hcostL]
      simp [provers, hj₁₂.symm]
    · have hr2 : ¬ proverRank provers j₂ < allocProverCount users provers := by
        rw [hℓ, hlt_iff]; simpa [provers, hj₁₂.symm] using h2
      rw [ite_eq_right h2, prooPhi_proverUtility_of_not_lt hr2]
  rw [hu1, hu2]

/-- Core asymmetric version of Proposition 8 assuming `p₁ < p₂`. -/
private theorem collusion_two_prover_can_lose_of_lt {N : ℕ} (hN : 3 ≤ N)
    {j₁ j₂ : Fin N} (hj₁₂ : j₁ ≠ j₂)
    {s₁ s₂ s₁' s₂' : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {p₁ p₂ p₁' p₂' : ℝ} (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₁' : 0 ≤ p₁') (hp₂' : 0 ≤ p₂')
    (hdev : s₁' ≠ s₁ ∨ p₁' ≠ p₁ ∨ s₂' ≠ s₂ ∨ p₂' ≠ p₂) :
    ∃ (n : ℕ) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
      (∀ a, 0 ≤ users a) ∧
      (∀ x, x ≠ j₁ → x ≠ j₂ → 1 ≤ (provers x).capacity ∧ 0 ≤ (provers x).cost) ∧
      provers j₁ = ⟨s₁, p₁⟩ ∧
      provers j₂ = ⟨s₂, p₂⟩ ∧
      let provers' := Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩
      let out₀ := prooPhiOutcome users provers
      let out₁ := prooPhiOutcome users provers'
      outcomeProverUtility out₁ j₁ p₁ + outcomeProverUtility out₁ j₂ p₂ <
        outcomeProverUtility out₀ j₁ p₁ + outcomeProverUtility out₀ j₂ p₂ := by
  classical
  obtain ⟨k, hkj₁, hkj₂⟩ := exists_third_fin hN (j₁ := j₁) (j₂ := j₂)
  -- Helper: packaging a threshold-`t` witness when `n > max (s₁ + s₂) (s₁' + s₂')`
  have mk_threshold : ∀ (t v : ℝ), 0 ≤ t → t < v →
      (p₁ < t ∨ v < p₁) → (p₂ < t ∨ v < p₂) → (p₁' < t ∨ v < p₁') → (p₂' < t ∨ v < p₂') →
      (if p₁' < t then (s₁' : ℝ) * (t - p₁) else 0) +
          (if p₂' < t then (s₂' : ℝ) * (t - p₂) else 0) <
        (if p₁ < t then (s₁ : ℝ) * (t - p₁) else 0) +
          (if p₂ < t then (s₂ : ℝ) * (t - p₂) else 0) →
      ∃ (n : ℕ) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
        (∀ a, 0 ≤ users a) ∧
        (∀ x, x ≠ j₁ → x ≠ j₂ → 1 ≤ (provers x).capacity ∧ 0 ≤ (provers x).cost) ∧
        provers j₁ = ⟨s₁, p₁⟩ ∧
        provers j₂ = ⟨s₂, p₂⟩ ∧
        let provers' := Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩
        outcomeProverUtility (prooPhiOutcome users provers') j₁ p₁ +
            outcomeProverUtility (prooPhiOutcome users provers') j₂ p₂ <
          outcomeProverUtility (prooPhiOutcome users provers) j₁ p₁ +
            outcomeProverUtility (prooPhiOutcome users provers) j₂ p₂ := by
    intro t v ht0 htv h1 h2 h1' h2' hlt_u
    let M : ℝ := v + 10
    let n : ℕ := max (s₁ + s₂) (s₁' + s₂') + 1
    let users : Fin n → ℝ := fun _ => v
    let provers : Fin N → ProverBid := fun x =>
      if x = j₁ then ⟨s₁, p₁⟩ else if x = j₂ then ⟨s₂, p₂⟩ else if x = k then ⟨1, t⟩ else ⟨1, M⟩
    have hprovers'_eq : Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩ =
        fun x => if x = j₁ then ⟨s₁', p₁'⟩ else if x = j₂ then ⟨s₂', p₂'⟩
          else if x = k then ⟨1, t⟩ else ⟨1, M⟩ := by
      ext x <;> by_cases hx2 : x = j₂
      · subst hx2; simp [hj₁₂.symm]
      · by_cases hx1 : x = j₁
        · subst hx1; simp [hx2]
        · simp [provers, hx1, hx2]
      · subst hx2; simp [hj₁₂.symm]
      · by_cases hx1 : x = j₁
        · subst hx1; simp [hx2]
        · simp [provers, hx1, hx2]
    have hU0 := twoProver_threshold_jointUtility hj₁₂ hkj₁ hkj₂ htv (by linarith : v < M)
      h1 h2 (show s₁ + s₂ < n by omega) (p₁ := p₁) (p₂ := p₂)
    have hU1 := twoProver_threshold_jointUtility hj₁₂ hkj₁ hkj₂ htv (by linarith : v < M)
      h1' h2' (show s₁' + s₂' < n by omega) (p₁ := p₁) (p₂ := p₂)
    refine ⟨n, users, provers, fun _ => by linarith, fun x hx1 hx2 => by
        dsimp only [provers]; rw [ite_eq_right hx1, ite_eq_right hx2]
        split_ifs <;> exact ⟨le_rfl, by linarith⟩,
      by simp [provers], by simp [provers, hj₁₂.symm], ?_⟩
    rw [hprovers'_eq]
    dsimp only [users, provers] at hU0 hU1
    linarith
  -- Step 1: Compare total reported capacity `s₁' + s₂'` vs `s₁ + s₂`
  by_cases hsum_lt : s₁' + s₂' < s₁ + s₂
  · -- Subcase 1a: `s₁' + s₂' < s₁ + s₂` — huge `t` makes `(s₁' + s₂') t < (s₁ + s₂) t`
    set Pmax := max p₂ (max p₁' p₂')
    set B : ℝ := (s₁ : ℝ) * p₁ + (s₂ : ℝ) * p₂
    set t := max Pmax B + 2
    have hP_lt : p₁ < t ∧ p₂ < t ∧ p₁' < t ∧ p₂' < t := by
      have h1 : p₂ ≤ Pmax := le_max_left _ _
      have h2 : p₁' ≤ Pmax := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : p₂' ≤ Pmax := (le_max_right _ _).trans (le_max_right _ _)
      have h4 : Pmax ≤ max Pmax B := le_max_left _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hsum_diff : (1 : ℝ) ≤ ((s₁ + s₂ : ℕ) : ℝ) - ((s₁' + s₂' : ℕ) : ℝ) := by
      have : s₁' + s₂' + 1 ≤ s₁ + s₂ := hsum_lt
      have : ((s₁' + s₂' + 1 : ℕ) : ℝ) ≤ ((s₁ + s₂ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    have hB_le : B ≤ max Pmax B := le_max_right _ _
    have hp₂ : 0 ≤ p₂ := by linarith
    have hnn : (0 : ℝ) ≤ (s₁' : ℝ) * p₁ + (s₂' : ℝ) * p₂ := by positivity
    refine mk_threshold t (t + 1) (by linarith) (by linarith) (Or.inl hP_lt.1) (Or.inl hP_lt.2.1)
      (Or.inl hP_lt.2.2.1) (Or.inl hP_lt.2.2.2) ?_
    simp only [ite_eq_left hP_lt.1, ite_eq_left hP_lt.2.1, ite_eq_left hP_lt.2.2.1,
      ite_eq_left hP_lt.2.2.2]
    have hcast1 : ((s₁ + s₂ : ℕ) : ℝ) = (s₁ : ℝ) + (s₂ : ℝ) := by push_cast; rfl
    have hcast2 : ((s₁' + s₂' : ℕ) : ℝ) = (s₁' : ℝ) + (s₂' : ℝ) := by push_cast; rfl
    nlinarith
  by_cases hsum_gt : s₁ + s₂ < s₁' + s₂'
  · -- Subcase 1b: `s₁ + s₂ < s₁' + s₂'` — capacity overflow with `n = s₁ + s₂ + 1` users!
    set Pmax := max p₂ (max p₁' p₂')
    set Kbound : ℝ := ((max s₁' s₂' : ℕ) : ℝ) * (Pmax - p₁) + (s₁ : ℝ) * p₁ + (s₂ : ℝ) * p₂
    set t := max Pmax Kbound + 5
    set v := t + 1
    set M := t + 10
    let n : ℕ := s₁ + s₂ + 1
    let users : Fin n → ℝ := fun _ => v
    let provers : Fin N → ProverBid := fun x =>
      if x = j₁ then ⟨s₁, p₁⟩ else if x = j₂ then ⟨s₂, p₂⟩ else if x = k then ⟨1, t⟩ else ⟨1, M⟩
    set provers' := Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩
    have hP_lt : p₁ < t ∧ p₂ < t ∧ p₁' < t ∧ p₂' < t := by
      have h1 : p₂ ≤ Pmax := le_max_left _ _
      have h2 : p₁' ≤ Pmax := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : p₂' ≤ Pmax := (le_max_right _ _).trans (le_max_right _ _)
      have h4 : Pmax ≤ max Pmax Kbound := le_max_left _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hU0 := twoProver_threshold_jointUtility hj₁₂ hkj₁ hkj₂ (by linarith : t < v)
      (by linarith : v < M) (Or.inl hP_lt.1) (Or.inl hP_lt.2.1) (show s₁ + s₂ < n by omega)
      (p₁ := p₁) (p₂ := p₂)
    simp only [ite_eq_left hP_lt.1, ite_eq_left hP_lt.2.1] at hU0
    -- Under `provers'`, the two lowest-cost provers are `{j₁, j₂}` with combined capacity
    -- `s₁' + s₂' ≥ n`, so `ℓ₁ ≤ 1`! And if `ℓ₁ = 1`, `costAtRank provers' 1 ≤ Pmax`!
    have hprovers'_eq : ∀ x, provers' x =
        if x = j₁ then ⟨s₁', p₁'⟩ else if x = j₂ then ⟨s₂', p₂'⟩
          else if x = k then ⟨1, t⟩ else ⟨1, M⟩ := fun x => by
      by_cases hx2 : x = j₂
      · subst hx2; simp [provers', hj₁₂.symm]
      · by_cases hx1 : x = j₁
        · subst hx1; simp [provers', hx2]
        · simp [provers', provers, hx1, hx2]
    have hpk' : (provers' k).cost = t := by rw [hprovers'_eq]; simp [hkj₁, hkj₂]
    have hsep' : ∀ x : Fin N, x ≠ k → (provers' x).cost < t ∨ t < (provers' x).cost := by
      intro x hxk
      rw [hprovers'_eq]
      by_cases hx1 : x = j₁
      · subst hx1; left; simpa using hP_lt.2.2.1
      · by_cases hx2 : x = j₂
        · subst hx2; left; simpa [hx1] using hP_lt.2.2.2
        · right; simp [hx1, hx2, hxk]; linarith
    obtain ⟨_, _, hlt_iff', hcapL'⟩ := threshold_proverRank_props hpk' hsep'
    have hSlt' : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t) = {j₁, j₂} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hlt; by_contra hnot; push Not at hnot
        rw [hprovers'_eq] at hlt
        by_cases hxk : x = k
        · subst hxk; simp [hnot.1, hnot.2] at hlt
        · simp [hnot.1, hnot.2, hxk] at hlt; linarith
      · rintro (rfl | rfl)
        · rw [hprovers'_eq]; simpa using hP_lt.2.2.1
        · rw [hprovers'_eq]; simpa [hj₁₂.symm] using hP_lt.2.2.2
    have hL2 : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t).card = 2 := by
      rw [hSlt', Finset.card_pair hj₁₂]
    have hcum2' : cumCap provers' 2 = s₁' + s₂' := by
      rw [← hL2, hcapL', hSlt', Finset.sum_pair hj₁₂, hprovers'_eq, hprovers'_eq]
      simp [hj₁₂.symm]
    have hℓ₁_le1 : allocProverCount users provers' ≤ 1 := by
      refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
      have hcap_ge : s₁' + s₂' ≤ cumCap provers' r := hcum2' ▸ cumCap_mono provers' hr
      have := hfr.2.1; omega
    -- Bound dishonest joint utility by `max(s₁', s₂') * (Pmax - p₁)`!
    have hU1_le : outcomeProverUtility (prooPhiOutcome users provers') j₁ p₁ +
        outcomeProverUtility (prooPhiOutcome users provers') j₂ p₂ ≤
        ((max s₁' s₂' : ℕ) : ℝ) * (Pmax - p₁) := by
      have hPmax_ge : p₁ ≤ Pmax := le_trans hp₁₂.le (le_max_left _ _)
      have hPmax_ge1 : p₁' ≤ Pmax := (le_max_left _ _).trans (le_max_right _ _)
      have hPmax_ge2 : p₂' ≤ Pmax := (le_max_right _ _).trans (le_max_right _ _)
      have hcost1_le : costAtRank provers' 1 ≤ Pmax := by
        obtain ⟨x, hx⟩ := exists_proverRank_eq provers' (by omega : 1 < N)
        rw [costAtRank_eq_of_rank hx]
        have hxlt : proverRank provers' x < 2 := by omega
        rw [← hL2, hlt_iff'] at hxlt
        have hxmem : x ∈ ({j₁, j₂} : Finset (Fin N)) :=
          hSlt' ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, hxlt⟩
        rcases Finset.mem_insert.1 hxmem with rfl | hx2
        · rw [hprovers'_eq]; simpa using hPmax_ge1
        · rw [Finset.mem_singleton.1 hx2, hprovers'_eq]; simpa [hj₁₂.symm] using hPmax_ge2
      rcases Nat.eq_zero_or_pos (allocProverCount users provers') with h0 | hpos
      · rw [prooPhi_proverUtility_of_not_lt (by omega),
          prooPhi_proverUtility_of_not_lt (by omega), add_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · have h1 : allocProverCount users provers' = 1 := by omega
        by_cases hr1 : proverRank provers' j₁ < 1
        · have hr2 : ¬ proverRank provers' j₂ < 1 := fun h2 =>
            hj₁₂ (proverRank_injective provers' (by omega))
          rw [prooPhi_proverUtility_of_lt (by omega), prooPhi_proverUtility_of_not_lt (by omega),
            add_zero, h1, hprovers'_eq, ite_eq_left rfl]
          have hs1_le : (s₁' : ℝ) ≤ ((max s₁' s₂' : ℕ) : ℝ) := by
            exact_mod_cast le_max_left s₁' s₂'
          calc (s₁' : ℝ) * (costAtRank provers' 1 - p₁)
              ≤ (s₁' : ℝ) * (Pmax - p₁) :=
                mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
            _ ≤ ((max s₁' s₂' : ℕ) : ℝ) * (Pmax - p₁) :=
                mul_le_mul_of_nonneg_right hs1_le (by linarith)
        · by_cases hr2 : proverRank provers' j₂ < 1
          · rw [prooPhi_proverUtility_of_not_lt (by omega), prooPhi_proverUtility_of_lt (by omega),
              zero_add, h1, hprovers'_eq, ite_eq_right hj₁₂.symm, ite_eq_left rfl]
            have hs2_le : (s₂' : ℝ) ≤ ((max s₁' s₂' : ℕ) : ℝ) := by
              exact_mod_cast le_max_right s₁' s₂'
            calc (s₂' : ℝ) * (costAtRank provers' 1 - p₂)
                ≤ (s₂' : ℝ) * (Pmax - p₁) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
              _ ≤ ((max s₁' s₂' : ℕ) : ℝ) * (Pmax - p₁) :=
                  mul_le_mul_of_nonneg_right hs2_le (by linarith)
          · rw [prooPhi_proverUtility_of_not_lt (by omega),
              prooPhi_proverUtility_of_not_lt (by omega), add_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    refine ⟨n, users, provers, fun _ => by linarith, fun x hx1 hx2 => by
        dsimp only [provers]; rw [ite_eq_right hx1, ite_eq_right hx2]
        split_ifs <;> exact ⟨le_rfl, by linarith⟩,
      by simp [provers], by simp [provers, hj₁₂.symm], ?_⟩
    have hK_le : Kbound ≤ max Pmax Kbound := le_max_right _ _
    have hs12_ge : (2 : ℝ) ≤ (s₁ : ℝ) + (s₂ : ℝ) := by
      have : (2 : ℕ) ≤ s₁ + s₂ := by omega
      exact_mod_cast this
    have ht_ge : (0 : ℝ) ≤ t := by linarith
    nlinarith
  -- Step 2: Now `s₁' + s₂' = s₁ + s₂`!
  have hsum_eq : s₁' + s₂' = s₁ + s₂ := by omega
  by_cases hs1_lt : s₁' < s₁
  · -- Subcase 2a: `s₁' < s₁` (hence `s₂ < s₂'`): large `t` gives `(s₂' - s₂)(p₂ - p₁) > 0`
    set t := max p₂ (max p₁' p₂') + 2
    have hP_lt : p₁ < t ∧ p₂ < t ∧ p₁' < t ∧ p₂' < t := by
      have h1 : p₂ ≤ max p₂ (max p₁' p₂') := le_max_left _ _
      have h2 : p₁' ≤ max p₂ (max p₁' p₂') := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : p₂' ≤ max p₂ (max p₁' p₂') := (le_max_right _ _).trans (le_max_right _ _)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine mk_threshold t (t + 1) (by linarith) (by linarith) (Or.inl hP_lt.1) (Or.inl hP_lt.2.1)
      (Or.inl hP_lt.2.2.1) (Or.inl hP_lt.2.2.2) ?_
    simp only [ite_eq_left hP_lt.1, ite_eq_left hP_lt.2.1, ite_eq_left hP_lt.2.2.1,
      ite_eq_left hP_lt.2.2.2]
    have hsumR : (s₁' : ℝ) + (s₂' : ℝ) = (s₁ : ℝ) + (s₂ : ℝ) := by exact_mod_cast hsum_eq
    have hs1_ltR : (s₁' : ℝ) < (s₁ : ℝ) := Nat.cast_lt.2 hs1_lt
    nlinarith
  by_cases hs1_gt : s₁ < s₁'
  · -- Subcase 2b: `s₁ < s₁'` (hence `s₂' < s₂`)
    by_cases hp1'_gt : p₁ < p₁'
    · -- Pick `t ∈ (p₁, min p₂ p₁')` avoiding `p₂'`!
      obtain ⟨t, ht_lo, ht_hi, _, _, _, htp₂'⟩ :=
        exists_between_avoiding_four (lt_min hp₁₂ hp1'_gt) p₁ p₂ p₁' p₂'
      have ht_p2 : t < p₂ := lt_of_lt_of_le ht_hi (min_le_left _ _)
      have ht_p1' : t < p₁' := lt_of_lt_of_le ht_hi (min_le_right _ _)
      obtain ⟨v, htv, _, hv_p2, hv_p1', hv_p2'⟩ := exists_gt_below_four t p₁ p₂ p₁' p₂'
      refine mk_threshold t v (by linarith) htv (Or.inl ht_lo) (Or.inr (hv_p2 ht_p2))
        (Or.inr (hv_p1' ht_p1'))
        ((lt_or_gt_of_ne htp₂'.symm).imp id (fun h => hv_p2' h)) ?_
      simp only [ite_eq_left ht_lo, ite_eq_right (not_lt.2 ht_p2.le),
        ite_eq_right (not_lt.2 ht_p1'.le), add_zero, zero_add]
      have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast (by omega : 0 < s₁)
      have hhon_pos : 0 < (s₁ : ℝ) * (t - p₁) := mul_pos hs1_pos (by linarith)
      by_cases h2 : p₂' < t
      · rw [ite_eq_left h2]
        have hnp : (s₂' : ℝ) * (t - p₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        linarith
      · rw [ite_eq_right h2]; exact hhon_pos
    · -- `p₁' ≤ p₁`: use capacity overflow with `n = s₁ + 1` users at `t ∈ (p₁, p₂)` avoiding `p₂'`!
      push Not at hp1'_gt
      obtain ⟨t, ht_lo, ht_hi, _, _, _, htp₂'⟩ :=
        exists_between_avoiding_four hp₁₂ p₁ p₂ p₁' p₂'
      obtain ⟨v, htv, _, hv_p2, _, hv_p2'⟩ := exists_gt_below_four t p₁ p₂ p₁' p₂'
      set M := v + 10
      let n : ℕ := s₁ + 1
      let users : Fin n → ℝ := fun _ => v
      let provers : Fin N → ProverBid := fun x =>
        if x = j₁ then ⟨s₁, p₁⟩ else if x = j₂ then ⟨s₂, p₂⟩ else if x = k then ⟨1, t⟩ else ⟨1, M⟩
      set provers' := Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩
      have hprovers'_eq : ∀ x, provers' x =
          if x = j₁ then ⟨s₁', p₁'⟩ else if x = j₂ then ⟨s₂', p₂'⟩
            else if x = k then ⟨1, t⟩ else ⟨1, M⟩ := fun x => by
        by_cases hx2 : x = j₂
        · subst hx2; simp [provers', hj₁₂.symm]
        · by_cases hx1 : x = j₁
          · subst hx1; simp [provers', hx2]
          · simp [provers', provers, hx1, hx2]
      -- Honestly: `j₁` at `p₁ < t`, `k` at `t`, `j₂` at `p₂ > v`, rest at `M > v`
      -- Since `s₁ < s₁ + 1 = n`, `ℓ₀ = 1` and honest joint utility is `s₁ * (t - p₁) > 0`!
      have hpk0 : (provers k).cost = t := by simp [provers, hkj₁, hkj₂]
      have hsep0 : ∀ x : Fin N, x ≠ k → (provers x).cost < t ∨ v < (provers x).cost := by
        intro x hxk
        by_cases hx1 : x = j₁
        · subst hx1; left; simpa [provers] using ht_lo
        · by_cases hx2 : x = j₂
          · subst hx2; right; simpa [provers, hx1] using hv_p2 ht_hi
          · right; simp [provers, hx1, hx2, hxk]; linarith
      have hsep0' : ∀ x : Fin N, x ≠ k → (provers x).cost < t ∨ t < (provers x).cost :=
        fun x hxk => (hsep0 x hxk).imp id (lt_trans htv)
      obtain ⟨_, hcostL0, hlt_iff0, hcapL0⟩ := threshold_proverRank_props hpk0 hsep0'
      have hSlt0 : (Finset.univ.filter fun x : Fin N => (provers x).cost < t) = {j₁} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hlt; by_contra hx1
          by_cases hxk : x = k
          · subst hxk; rw [hpk0] at hlt; linarith
          · rcases hsep0 x hxk with h1 | h2
            · by_cases hx2 : x = j₂
              · subst hx2; simp [provers, hx1] at h1; linarith
              · simp [provers, hx1, hx2, hxk] at h1; linarith
            · linarith
        · rintro rfl; simpa [provers] using ht_lo
      have hL0 : (Finset.univ.filter fun x : Fin N => (provers x).cost < t).card = 1 := by
        rw [hSlt0]; simp
      have hcum0 : cumCap provers 1 = s₁ := by
        rw [← hL0, hcapL0, hSlt0, Finset.sum_singleton]; simp [provers]
      have hℓ₀ : allocProverCount users provers = 1 := by
        have h := allocProverCount_threshold_eq (users := users) hpk0 hsep0 htv.le
          (fun _ => le_rfl)
          (by convert (show s₁ < n by omega) using 1; rw [← hcum0]; congr 1)
          (by
            have heq : cumCap provers ((@Finset.filter _ (fun x : Fin N => (provers x).cost < t)
                (Classical.decPred _) Finset.univ).card) = s₁ := by rw [← hcum0]; congr 1
            rw [heq, feeAtRank_const v (by omega)]; exact htv.le)
        rw [h]; convert hL0 using 2
      have hU0 : outcomeProverUtility (prooPhiOutcome users provers) j₁ p₁ +
          outcomeProverUtility (prooPhiOutcome users provers) j₂ p₂ = (s₁ : ℝ) * (t - p₁) := by
        have hr1 : proverRank provers j₁ < allocProverCount users provers := by
          rw [hℓ₀, ← hL0, hlt_iff0]; simpa [provers] using ht_lo
        have hr2 : ¬ proverRank provers j₂ < allocProverCount users provers := by
          rw [hℓ₀, ← hL0, hlt_iff0]; simpa [provers, hj₁₂.symm] using ht_hi.le
        rw [prooPhi_proverUtility_of_lt hr1, prooPhi_proverUtility_of_not_lt hr2, add_zero,
          hℓ₀, ← hL0, hcostL0]; simp [provers]
      -- Dishonestly: show joint utility ≤ 0!
      have hU1_le0 : outcomeProverUtility (prooPhiOutcome users provers') j₁ p₁ +
          outcomeProverUtility (prooPhiOutcome users provers') j₂ p₂ ≤ 0 := by
        have hpk1 : (provers' k).cost = t := by rw [hprovers'_eq]; simp [hkj₁, hkj₂]
        have hsep1 : ∀ x : Fin N, x ≠ k → (provers' x).cost < t ∨ v < (provers' x).cost := by
          intro x hxk
          rw [hprovers'_eq]
          by_cases hx1 : x = j₁
          · subst hx1; left; simp; linarith
          · by_cases hx2 : x = j₂
            · subst hx2; rw [ite_eq_right hx1, ite_eq_left rfl]
              exact (lt_or_gt_of_ne htp₂'.symm).imp id hv_p2'
            · right; simp [hx1, hx2, hxk]; linarith
        have hsep1' : ∀ x : Fin N, x ≠ k → (provers' x).cost < t ∨ t < (provers' x).cost :=
          fun x hxk => (hsep1 x hxk).imp id (lt_trans htv)
        obtain ⟨_, _, hlt_iff1, hcapL1⟩ := threshold_proverRank_props hpk1 hsep1'
        have hℓ₁_le :=
          allocProverCount_threshold_le (users := users) hpk1 hsep1 htv.le (fun _ => le_rfl)
        rcases lt_or_gt_of_ne htp₂'.symm with hp2'_lt | hp2'_gt
        · -- Both `j₁` and `j₂` have cost `< t` and capacity `s₁' + s₂' = s₁ + s₂ ≥ n`, so `ℓ₁ ≤ 1`
          have hSlt1 : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t) = {j₁, j₂} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hlt; by_contra hnot; push Not at hnot
              rw [hprovers'_eq] at hlt
              by_cases hxk : x = k
              · subst hxk; simp [hnot.1, hnot.2] at hlt
              · simp [hnot.1, hnot.2, hxk] at hlt; linarith
            · rintro (rfl | rfl)
              · rw [hprovers'_eq]; simp; linarith
              · rw [hprovers'_eq]; simpa [hj₁₂.symm] using hp2'_lt
          have hL1 : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t).card = 2 := by
            rw [hSlt1, Finset.card_pair hj₁₂]
          have hcum2 : cumCap provers' 2 = s₁' + s₂' := by
            rw [← hL1, hcapL1, hSlt1, Finset.sum_pair hj₁₂, hprovers'_eq, hprovers'_eq]
            simp [hj₁₂.symm]
          have hℓ₁_le1 : allocProverCount users provers' ≤ 1 := by
            refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
            have hcap_ge : s₁' + s₂' ≤ cumCap provers' r := hcum2 ▸ cumCap_mono provers' hr
            have := hfr.2.1; omega
          rcases Nat.eq_zero_or_pos (allocProverCount users provers') with h0 | hpos
          · rw [prooPhi_proverUtility_of_not_lt (by omega),
              prooPhi_proverUtility_of_not_lt (by omega), add_zero]
          · have h1 : allocProverCount users provers' = 1 := by omega
            have hf1 := feasible_allocProverCount_of_pos hpos
            -- `j₁` CANNOT have rank 0 because `s₁' ≥ s₁ + 1 = n`!
            have hr1_not0 : ¬ proverRank provers' j₁ < 1 := by
              intro hr1
              have hr1_eq : proverRank provers' j₁ = 0 := by omega
              have hc1 : cumCap provers' 1 = s₁' := by
                rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hr1_eq, cumCap_zero,
                  zero_add, hprovers'_eq]; simp
              have := hf1.2.1; rw [h1, hc1] at this; omega
            -- Thus `j₂` must have rank 0 and `j₁` must have rank 1 (price `p₁' ≤ p₁ < p₂`)!
            have hr2_eq0 : proverRank provers' j₂ = 0 := by
              have h1lt : proverRank provers' j₁ < 2 := by
                rw [← hL1, hlt_iff1, hprovers'_eq]; simp; linarith
              have h2lt : proverRank provers' j₂ < 2 := by
                rw [← hL1, hlt_iff1, hprovers'_eq]; simpa [hj₁₂.symm] using hp2'_lt
              have hne : proverRank provers' j₁ ≠ proverRank provers' j₂ :=
                fun h => hj₁₂ (proverRank_injective provers' h)
              omega
            have hr1_eq1 : proverRank provers' j₁ = 1 := by
              have h1lt : proverRank provers' j₁ < 2 := by
                rw [← hL1, hlt_iff1, hprovers'_eq]; simp; linarith
              omega
            rw [prooPhi_proverUtility_of_not_lt (by omega),
              prooPhi_proverUtility_of_lt (by omega), zero_add, h1,
              costAtRank_eq_of_rank hr1_eq1, hprovers'_eq, hprovers'_eq,
              ite_eq_right hj₁₂.symm, ite_eq_left rfl, ite_eq_left rfl]
            exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        · -- Only `j₁` has cost `< t`, with capacity `s₁' ≥ s₁ + 1 = n`, so `ℓ₁ = 0`!
          have hSlt1 : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t) = {j₁} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hlt; by_contra hx1
              rw [hprovers'_eq] at hlt
              by_cases hx2 : x = j₂
              · subst hx2; simp [hx1] at hlt; linarith
              · by_cases hxk : x = k
                · subst hxk; simp [hx1, hx2] at hlt
                · simp [hx1, hx2, hxk] at hlt; linarith
            · rintro rfl; rw [hprovers'_eq]; simp; linarith
          have hL1 : (Finset.univ.filter fun x : Fin N => (provers' x).cost < t).card = 1 := by
            rw [hSlt1]; simp
          have hcum1 : cumCap provers' 1 = s₁' := by
            rw [← hL1, hcapL1, hSlt1, Finset.sum_singleton, hprovers'_eq]; simp
          have hℓ₁0 : allocProverCount users provers' = 0 := by
            rw [allocProverCount_eq_zero_iff]
            intro hf1; have := hf1.2.1; rw [hcum1] at this; omega
          rw [prooPhi_proverUtility_of_not_lt (by rw [hℓ₁0]; omega),
            prooPhi_proverUtility_of_not_lt (by rw [hℓ₁0]; omega), add_zero]
      refine ⟨n, users, provers, fun _ => by linarith, fun x hx1 hx2 => by
          dsimp only [provers]; rw [ite_eq_right hx1, ite_eq_right hx2]
          split_ifs <;> exact ⟨le_rfl, by linarith⟩,
        by simp [provers], by simp [provers, hj₁₂.symm], ?_⟩
      have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast (by omega : 0 < s₁)
      have hpos : 0 < (s₁ : ℝ) * (t - p₁) := mul_pos hs1_pos (by linarith)
      linarith
  -- Step 3: Now `s₁' = s₁` and `s₂' = s₂`, so `p₁' ≠ p₁ ∨ p₂' ≠ p₂`!
  have hs1_eq : s₁' = s₁ := by omega
  have hs2_eq : s₂' = s₂ := by omega
  rcases hs1_eq.symm with rfl
  rcases hs2_eq.symm with rfl
  have hp_diff : p₁' ≠ p₁ ∨ p₂' ≠ p₂ := by
    rcases hdev with h | h | h | h
    · exact absurd rfl h
    · exact Or.inl h
    · exact absurd rfl h
    · exact Or.inr h
  -- For every `t ∉ {p₁, p₂, p₁', p₂'}`, both terms `(1_{pᵢ' < t} - 1_{pᵢ < t}) * sᵢ * (t - pᵢ) ≤ 0`
  -- and strictly `< 0` when `t` lies strictly between `pᵢ` and `pᵢ'`!
  have hterm_le : ∀ (sVal : ℕ) (pVal qVal t : ℝ),
      (if qVal < t then (sVal : ℝ) * (t - pVal) else 0) ≤
        (if pVal < t then (sVal : ℝ) * (t - pVal) else 0) := fun sVal pVal qVal t => by
    by_cases h1 : qVal < t <;> by_cases h2 : pVal < t
    · simp only [ite_eq_left h1, ite_eq_left h2]; exact le_rfl
    · simp only [ite_eq_left h1, ite_eq_right h2]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    · simp only [ite_eq_right h1, ite_eq_left h2]
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    · simp only [ite_eq_right h1, ite_eq_right h2]; exact le_rfl
  have hterm_lt : ∀ {sVal : ℕ} {pVal qVal t : ℝ}, 1 ≤ sVal →
      ((pVal < t ∧ t < qVal) ∨ (qVal < t ∧ t < pVal)) →
      (if qVal < t then (sVal : ℝ) * (t - pVal) else 0) <
        (if pVal < t then (sVal : ℝ) * (t - pVal) else 0) := by
    intro sVal pVal qVal t hsVal hbet
    have hspos : (0 : ℝ) < (sVal : ℝ) := by exact_mod_cast (by omega : 0 < sVal)
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [ite_eq_left h1, ite_eq_right (not_lt.2 h2.le)]
      exact mul_pos hspos (by linarith)
    · simp only [ite_eq_left h1, ite_eq_right (not_lt.2 h2.le)]
      exact mul_neg_of_pos_of_neg hspos (by linarith)
  rcases hp_diff with hp1_ne | hp2_ne
  · obtain ⟨t, ht_lo, ht_hi, htp1, htp2, htp1', htp2'⟩ :=
      exists_between_avoiding_four (show min p₁ p₁' < max p₁ p₁' by
        rcases lt_or_gt_of_ne hp1_ne with h | h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h) p₁ p₂ p₁' p₂'
    obtain ⟨v, htv, hv1, hv2, hv1', hv2'⟩ := exists_gt_below_four t p₁ p₂ p₁' p₂'
    have ht0 : 0 ≤ t := by
      have : 0 ≤ min p₁ p₁' := le_min hp₁ hp₁'
      linarith
    have hbet : (p₁ < t ∧ t < p₁') ∨ (p₁' < t ∧ t < p₁) := by
      rcases lt_or_gt_of_ne hp1_ne with h | h
      · rw [min_eq_right h.le] at ht_lo; rw [max_eq_left h.le] at ht_hi; exact Or.inr ⟨ht_lo, ht_hi⟩
      · rw [min_eq_left h.le] at ht_lo; rw [max_eq_right h.le] at ht_hi; exact Or.inl ⟨ht_lo, ht_hi⟩
    refine mk_threshold t v ht0 htv
      ((lt_or_gt_of_ne htp1.symm).imp id hv1)
      ((lt_or_gt_of_ne htp2.symm).imp id hv2)
      ((lt_or_gt_of_ne htp1'.symm).imp id hv1')
      ((lt_or_gt_of_ne htp2'.symm).imp id hv2') ?_
    linarith [hterm_lt hs₁ hbet, hterm_le s₂ p₂ p₂' t]
  · obtain ⟨t, ht_lo, ht_hi, htp1, htp2, htp1', htp2'⟩ :=
      exists_between_avoiding_four (show min p₂ p₂' < max p₂ p₂' by
        rcases lt_or_gt_of_ne hp2_ne with h | h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h) p₁ p₂ p₁' p₂'
    obtain ⟨v, htv, hv1, hv2, hv1', hv2'⟩ := exists_gt_below_four t p₁ p₂ p₁' p₂'
    have ht0 : 0 ≤ t := by
      have : 0 ≤ min p₂ p₂' := le_min (by linarith) hp₂'
      linarith
    have hbet : (p₂ < t ∧ t < p₂') ∨ (p₂' < t ∧ t < p₂) := by
      rcases lt_or_gt_of_ne hp2_ne with h | h
      · rw [min_eq_right h.le] at ht_lo; rw [max_eq_left h.le] at ht_hi; exact Or.inr ⟨ht_lo, ht_hi⟩
      · rw [min_eq_left h.le] at ht_lo; rw [max_eq_right h.le] at ht_hi; exact Or.inl ⟨ht_lo, ht_hi⟩
    refine mk_threshold t v ht0 htv
      ((lt_or_gt_of_ne htp1.symm).imp id hv1)
      ((lt_or_gt_of_ne htp2.symm).imp id hv2)
      ((lt_or_gt_of_ne htp1'.symm).imp id hv1')
      ((lt_or_gt_of_ne htp2'.symm).imp id hv2') ?_
    linarith [hterm_le s₁ p₁ p₁' t, hterm_lt hs₂ hbet]

/-- **Proposition 8 (`prop:collusion-two-prover`, `main.tex:697-700`)**:
When two distinct provers `j₁ ≠ j₂` (among `N ≥ 3` provers) with positive capacities `1 ≤ s₁, s₂`
and distinct nonnegative costs `p₁ ≠ p₂` collude by changing their bids
(`(s₁', p₁', s₂', p₂') ≠ (s₁, p₁, s₂, p₂)` with `0 ≤ p₁', p₂'`), there always exist nonnegative
honest bids for the other provers (with positive capacities) and users causing the coalition to
receive strictly lower joint utility than if they had bid honestly. -/
theorem collusion_two_prover_can_lose {N : ℕ} (hN : 3 ≤ N)
    {j₁ j₂ : Fin N} (hj₁₂ : j₁ ≠ j₂)
    {s₁ s₂ s₁' s₂' : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {p₁ p₂ p₁' p₂' : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁₂ : p₁ ≠ p₂)
    (hp₁' : 0 ≤ p₁') (hp₂' : 0 ≤ p₂')
    (hdev : s₁' ≠ s₁ ∨ p₁' ≠ p₁ ∨ s₂' ≠ s₂ ∨ p₂' ≠ p₂) :
    ∃ (n : ℕ) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
      (∀ a, 0 ≤ users a) ∧
      (∀ x, x ≠ j₁ → x ≠ j₂ → 1 ≤ (provers x).capacity ∧ 0 ≤ (provers x).cost) ∧
      provers j₁ = ⟨s₁, p₁⟩ ∧
      provers j₂ = ⟨s₂, p₂⟩ ∧
      let provers' := Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩
      let out₀ := prooPhiOutcome users provers
      let out₁ := prooPhiOutcome users provers'
      outcomeProverUtility out₁ j₁ p₁ + outcomeProverUtility out₁ j₂ p₂ <
        outcomeProverUtility out₀ j₁ p₁ + outcomeProverUtility out₀ j₂ p₂ := by
  rcases lt_or_gt_of_ne hp₁₂ with hlt | hgt
  · exact collusion_two_prover_can_lose_of_lt hN hj₁₂ hs₁ hs₂ hp₁ hlt hp₁' hp₂' hdev
  · have hdev' : s₂' ≠ s₂ ∨ p₂' ≠ p₂ ∨ s₁' ≠ s₁ ∨ p₁' ≠ p₁ := by
      rcases hdev with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨n, users, provers, hu, hoth, hpj₂, hpj₁, hloss⟩ :=
      collusion_two_prover_can_lose_of_lt hN hj₁₂.symm hs₂ hs₁ hp₂ hgt hp₂' hp₁' hdev'
    have hcomm : Function.update (Function.update provers j₂ ⟨s₂', p₂'⟩) j₁ ⟨s₁', p₁'⟩ =
        Function.update (Function.update provers j₁ ⟨s₁', p₁'⟩) j₂ ⟨s₂', p₂'⟩ :=
      Function.update_comm hj₁₂.symm ⟨s₂', p₂'⟩ ⟨s₁', p₁'⟩ provers
    refine ⟨n, users, provers, hu, fun x h1 h2 => hoth x h2 h1, hpj₁, hpj₂, ?_⟩
    rw [hcomm] at hloss
    linarith

end Papers.arxiv_2404_06495
