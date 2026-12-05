module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Durvasula, Tim Roughgarden, "Robust
   Restaking Networks", arXiv:2407.21785, https://arxiv.org/abs/2407.21785. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2407_21785.GlobalSecurity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade Length Bounds under Multiplicative Slack

This module formalizes Section 8 (`thm:length`, `main.tex:982-1040`) of Naveen Durvasula and
Tim Roughgarden, *Robust Restaking Networks* (`arXiv:2407.21785`).

## Main results

- `cascade_length_lt_of_isGammaSlackSecure` (Theorem `thm:length`, `main.tex:992-1040`, sharp
  block-nonempty form): under `γ`-slack security (`γ > 0`), minimum validator stake `ε > 0`,
  initial shock `B₀ ∈ 𝔻_ψ(G)`, and a valid cascade `c` of reference depth `k` whose final
  `k`-block involves at least one validator, `T < k * (1 + log_{1 + γ} (ψ * σ_V / (ε * γ)))`.
- `cascade_length_lt_of_last_nonempty` and `cascade_length_lt_of_forall_nonempty`: corollaries
  when the last step `B_T` (respectively every step `B_t`) is nonempty.
- `cascade_length_bound_false_of_empty_final_validators`: formalization note counterexample
  showing the strict inequality fails when `B_T = ∅`.
-/

public section

namespace Papers.arxiv_2407_21785

open RestakingGraph

universe u v

section CascadeLength

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- If `(A, B)` is an attacking coalition on `G ↘ (D₁ ∪ D₂)` and `N_G(A)` is disjoint from `D₁`,
then `(A, B)` is already an attacking coalition on `G ↘ D₂` (`main.tex:1014-1018`). -/
theorem isAttackingCoalition_of_deleteValidators_union_disjoint (G : RestakingGraph ιS ιV)
    {D₁ D₂ : Finset ιV} {A : Finset ιS} {B : Finset ιV}
    (hAB : (G.deleteValidators (D₁ ∪ D₂)).IsAttackingCoalition A B)
    (hdisj : Disjoint (G.serviceNeighbors A) D₁) :
    (G.deleteValidators D₂).IsAttackingCoalition A B := by
  have hA : A ⊆ G.services := by
    simpa [deleteValidators_services] using hAB.services_subset
  have hB : B ⊆ G.validators \ (D₁ ∪ D₂) := by
    simpa [deleteValidators_validators] using hAB.validators_subset
  have hB₂ : B ⊆ (G.deleteValidators D₂).validators := by
    rw [deleteValidators_validators]
    intro v hv
    rcases Finset.mem_sdiff.1 (hB hv) with ⟨hvV, hvD⟩
    exact Finset.mem_sdiff.2 ⟨hvV, fun hv₂ ↦ hvD (Finset.mem_union_right _ hv₂)⟩
  rw [isAttackingCoalition_iff]
  refine ⟨by simpa [deleteValidators_services] using hA, hB₂, fun s hs ↦ ?_⟩
  have hth := hAB.threshold hs
  have hNs_disj : Disjoint (G.serviceNeighbors {s}) D₁ :=
    hdisj.mono_left (G.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hs))
  have hNs_eq : (G.deleteValidators (D₁ ∪ D₂)).serviceNeighbors {s} =
      (G.deleteValidators D₂).serviceNeighbors {s} := by
    rw [serviceNeighbors_deleteValidators, serviceNeighbors_deleteValidators]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hvN, _, hv₂⟩
      exact ⟨hvN, hv₂⟩
    · rintro ⟨hvN, hv₂⟩
      exact ⟨hvN, Finset.disjoint_left.1 hNs_disj hvN, hv₂⟩
  rw [serviceStake_eq, hNs_eq, deleteValidators_alpha, deleteValidators_stake,
    deleteValidators_stake] at hth
  rw [serviceStake_eq, deleteValidators_alpha, deleteValidators_stake, deleteValidators_stake]
  exact hth

/-- **Theorem (`thm:length`, `main.tex:992-1040`, sharp final-block nonempty form)**:
Suppose `G` is secure with `γ`-slack (`γ > 0`), every validator has stake at least `ε > 0`,
total validator stake `σ_V > 0`, `ψ > 0`, `B₀ ∈ 𝔻_ψ(G)`, and `c` is a valid cascade on `G ↘ B₀`
with reference depth `k` whose final `k`-block `c.drop (((c.length - 1) / k) * k)` involves at
least one validator. Then
`c.length < k * (1 + Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ)))`. -/
theorem cascade_length_lt_of_isGammaSlackSecure (G : RestakingGraph ιS ιV)
    {γ ψ ε : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hε : 0 < ε)
    (hmin : ∀ v ∈ G.validators, ε ≤ G.sigma v)
    (hV : 0 < G.stake G.validators)
    (hslack : G.IsGammaSlackSecure γ)
    {B₀ : Finset ιV} (hB₀ : B₀ ∈ G.shockSet ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators B₀).IsValidCascade c)
    {k : ℕ} (hdepth : G.HasReferenceDepth B₀ c k)
    (hlast_block : (cascadeValidators (c.drop (((c.length - 1) / k) * k))).Nonempty) :
    (c.length : ℝ) <
      (k : ℝ) * (1 + Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ))) := by
  have hk_pos : 1 ≤ k := hdepth.one_le
  have hT_pos : 1 ≤ c.length := hk_pos.trans hdepth.le_length
  let q : ℕ := (c.length - 1) / k
  let m : ℕ := q + 1
  have hqk_lt : q * k < c.length := by
    have hle : q * k ≤ c.length - 1 := Nat.div_mul_le_self (c.length - 1) k
    omega
  have hT_le_mk : c.length ≤ m * k := by
    have hlt : c.length - 1 < (q + 1) * k := by
      have h1 := Nat.lt_div_mul_add (a := c.length - 1) (b := k) (by omega)
      change c.length - 1 < q * k + k at h1
      rw [Nat.add_mul, one_mul]
      exact h1
    change c.length ≤ (q + 1) * k
    omega
  have hB₀_mem := (G.mem_shockSet ψ).1 hB₀
  have hB₀_sub : B₀ ⊆ G.validators := hB₀_mem.1
  have hB₀_le : G.stake B₀ ≤ ψ * G.stake G.validators := (div_le_iff₀ hV).1 hB₀_mem.2
  have hc_sub_del : cascadeValidators c ⊆ G.validators \ B₀ := by
    simpa [deleteValidators_validators] using hc.validators_subset
  have hc_sub : cascadeValidators c ⊆ G.validators := hc_sub_del.trans Finset.sdiff_subset
  -- Define block validators `B'_i` (`B'_0 = B₀`, `B'_i = cascadeValidators (block i)` for `i ≥ 1`)
  -- and tail stake `S_i = σ_{⋃_{t ≥ i*k} B_t}`.
  let blockV : ℕ → Finset ιV := fun i ↦
    if i = 0 then B₀ else cascadeValidators ((c.drop ((i - 1) * k)).take k)
  let tailS : ℕ → ℝ := fun i ↦ G.stake (cascadeValidators (c.drop (i * k)))
  -- Step 1: Prove the key recurrence `γ * tailS i < G.stake (blockV i)` for every `i < m`.
  have hrec : ∀ i < m, γ * tailS i < G.stake (blockV i) := by
    intro i hi
    have hik_lt : i * k < c.length := by
      have hile : i ≤ q := by omega
      exact (Nat.mul_le_mul_right k hile).trans_lt hqk_lt
    let pref := c.take (i * k)
    let suff := c.drop (i * k)
    have hsplit : c = pref ++ suff := (List.take_append_drop (i * k) c).symm
    have hsuff_ne : suff ≠ [] := by
      intro hnil
      have hlen : suff.length = 0 := by simp [hnil]
      simp [suff] at hlen
      omega
    have hc_app : (G.deleteValidators B₀).IsValidCascade (pref ++ suff) := hsplit ▸ hc
    have hsuff_casc :
        ((G.deleteValidators B₀).deleteValidators (cascadeValidators pref)).IsValidCascade suff :=
      hc_app.suffix
    rw [G.deleteValidators_deleteValidators] at hsuff_casc
    have hval_full :
        (G.deleteValidators (B₀ ∪ cascadeValidators pref)).IsValidAttack
          (cascadeServices suff) (cascadeValidators suff) :=
      isValidAttack_of_isValidCascade _ hsuff_casc hsuff_ne
    -- Split `B₀ ∪ cascadeValidators pref` into `oldV ∪ blockV i` where `N_G(suff)` avoids `oldV`.
    let oldV : Finset ιV :=
      if i = 0 then ∅ else B₀ ∪ cascadeValidators (c.take ((i - 1) * k))
    have hunion_eq : B₀ ∪ cascadeValidators pref = oldV ∪ blockV i := by
      by_cases hi0 : i = 0
      · subst hi0
        simp [oldV, blockV, pref]
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi0
        have hmul : (i - 1) * k + k = i * k := by
          have := Nat.sub_add_cancel hi1
          calc (i - 1) * k + k = (i - 1 + 1) * k := by ring
            _ = i * k := by rw [this]
        have htake_eq : pref = c.take ((i - 1) * k) ++ (c.drop ((i - 1) * k)).take k := by
          dsimp [pref]
          rw [← hmul, List.take_add]
        simp only [oldV, blockV, hi0, ↓reduceIte]
        rw [htake_eq, cascadeValidators_append, Finset.union_assoc]
    have hold_disj : Disjoint (G.serviceNeighbors (cascadeServices suff)) oldV := by
      by_cases hi0 : i = 0
      · simp [oldV, hi0]
      · simp only [oldV, hi0, ↓reduceIte]
        rw [Finset.disjoint_left]
        intro v hvN hvOld
        rcases (G.mem_serviceNeighbors).1 hvN with ⟨s, hsSuff, he⟩
        rcases mem_cascadeServices.1 hsSuff with ⟨p, hpSuff, hsp⟩
        rcases List.mem_iff_getElem.1 hpSuff with ⟨r, hr, rfl⟩
        have ht : i * k + r < c.length := by
          simp only [suff, List.length_drop] at hr
          omega
        have hget_suff : suff[r]'hr = c[i * k + r]'ht := List.getElem_drop
        rw [hget_suff] at hsp
        have hvNt : v ∈ G.serviceNeighbors c[i * k + r].1 :=
          (G.mem_serviceNeighbors).2 ⟨s, hsp, he⟩
        rcases Finset.mem_union.1 hvOld with hvB₀ | hvPref
        · have hdisj0 := hdepth.disjoint_of_add_lt (u := 0) ht (by
            have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi0
            nlinarith)
          rw [stepValidators_zero] at hdisj0
          exact Finset.disjoint_left.1 hdisj0 hvNt hvB₀
        · rcases mem_cascadeValidators.1 hvPref with ⟨q', hq', hvq'⟩
          rcases List.mem_iff_getElem.1 hq' with ⟨j, hj, rfl⟩
          have hj_lt_bound : j < (i - 1) * k := by
            simp only [List.length_take] at hj
            exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hj_lt_c : j < c.length := by
            have hle : (i - 1) * k ≤ i * k := Nat.mul_le_mul_right k (Nat.sub_le i 1)
            omega
          have hget_take : (c.take ((i - 1) * k))[j]'hj = c[j]'hj_lt_c := List.getElem_take
          rw [hget_take] at hvq'
          have huk : (j + 1) + k < (i * k + r) + 1 := by
            have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi0
            have hmul : (i - 1) * k + k = i * k := by
              calc (i - 1) * k + k = (i - 1 + 1) * k := by ring
                _ = i * k := by rw [Nat.sub_add_cancel hi1]
            omega
          have hdisj_j := hdepth.disjoint_of_add_lt (u := j + 1) ht huk
          rw [stepValidators_succ B₀ c hj_lt_c] at hdisj_j
          exact Finset.disjoint_left.1 hdisj_j hvNt hvq'
    have hcoal_block :
        (G.deleteValidators (blockV i)).IsAttackingCoalition
          (cascadeServices suff) (cascadeValidators suff) := by
      rw [hunion_eq] at hval_full
      exact isAttackingCoalition_of_deleteValidators_union_disjoint G hval_full.coalition hold_disj
    have hblock_sub : blockV i ⊆ G.validators := by
      by_cases hi0 : i = 0
      · simp [blockV, hi0, hB₀_sub]
      · simp only [blockV, hi0, ↓reduceIte]
        intro v hv
        rcases mem_cascadeValidators.1 hv with ⟨p, hp, hvp⟩
        have hpc : p ∈ c := List.mem_of_mem_drop (List.mem_of_mem_take hp)
        exact hc_sub (mem_cascadeValidators.2 ⟨p, hpc, hvp⟩)
    have hcomb :
        G.IsAttackingCoalition (cascadeServices suff) (cascadeValidators suff ∪ blockV i) :=
      isAttackingCoalition_union_of_deleteValidators G hblock_sub hcoal_block
    have hdisj_suff_block : Disjoint (cascadeValidators suff) (blockV i) := by
      have hsub_del : cascadeValidators suff ⊆ G.validators \ blockV i := by
        simpa [deleteValidators_validators] using hcoal_block.validators_subset
      exact Finset.disjoint_left.2 fun v hv1 hv2 ↦ (Finset.mem_sdiff.1 (hsub_del hv1)).2 hv2
    have h1 : (1 + γ) * G.profit (cascadeServices suff) ≤
        G.stake (cascadeValidators suff) + G.stake (blockV i) := by
      rw [← G.stake_union_of_disjoint hdisj_suff_block]
      exact hslack.mul_profit_le_stake hcomb
    have h2 : G.stake (cascadeValidators suff) < G.profit (cascadeServices suff) := by
      simpa using hval_full.profit_gt_stake
    have h3 : (1 + γ) * G.stake (cascadeValidators suff) <
        (1 + γ) * G.profit (cascadeServices suff) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    dsimp [tailS]
    linarith
  -- Step 2: Telescoping step `tailS (i - 1) = G.stake (blockV i) + tailS i` for `1 ≤ i ≤ q`.
  have htele : ∀ i, 1 ≤ i → i ≤ q → (1 + γ) * tailS i < tailS (i - 1) := by
    intro i hi1 hiq
    have hmul : (i - 1) * k + k = i * k := by
      calc (i - 1) * k + k = (i - 1 + 1) * k := by ring
        _ = i * k := by rw [Nat.sub_add_cancel hi1]
    have hdrop_split :
        c.drop ((i - 1) * k) = (c.drop ((i - 1) * k)).take k ++ c.drop (i * k) := by
      have h := (List.take_append_drop k (c.drop ((i - 1) * k))).symm
      rwa [List.drop_drop, hmul] at h
    have hpw : (c.drop ((i - 1) * k)).Pairwise (fun p q ↦ Disjoint p.2 q.2) :=
      hc.validators_disjoint.drop
    rw [hdrop_split, List.pairwise_append] at hpw
    have hdisj : Disjoint (cascadeValidators ((c.drop ((i - 1) * k)).take k))
        (cascadeValidators (c.drop (i * k))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases mem_cascadeValidators.1 hv1 with ⟨p, hp, hvp⟩
      rcases mem_cascadeValidators.1 hv2 with ⟨p', hp', hvp'⟩
      exact Finset.disjoint_left.1 (hpw.2.2 p hp p' hp') hvp hvp'
    have hsum : tailS (i - 1) = G.stake (blockV i) + tailS i := by
      have hi0 : i ≠ 0 := by omega
      dsimp [tailS, blockV]
      simp only [hi0, ↓reduceIte]
      conv_lhs => rw [hdrop_split]
      rw [cascadeValidators_append, G.stake_union_of_disjoint hdisj]
    have hri := hrec i (by omega)
    linarith
  -- Step 3: Base case `ε ≤ tailS q` from `hlast_block`.
  have hbase : ε ≤ tailS q := by
    rcases hlast_block with ⟨v₀, hv₀⟩
    have hv₀_in_c : v₀ ∈ cascadeValidators c := by
      rcases mem_cascadeValidators.1 hv₀ with ⟨p, hp, hvp⟩
      exact mem_cascadeValidators.2 ⟨p, List.mem_of_mem_drop hp, hvp⟩
    have hsub_V : cascadeValidators (c.drop (q * k)) ⊆ G.validators := by
      intro v hv
      rcases mem_cascadeValidators.1 hv with ⟨p, hp, hvp⟩
      exact hc_sub (mem_cascadeValidators.2 ⟨p, List.mem_of_mem_drop hp, hvp⟩)
    have h1 : G.sigma v₀ ≤ tailS q := by
      have hle := G.stake_mono (Finset.singleton_subset_iff.2 hv₀) hsub_V
      simpa [tailS] using hle
    exact (hmin v₀ (hc_sub hv₀_in_c)).trans h1
  -- Step 4: Downward induction `ε * (1 + γ) ^ d ≤ tailS (q - d)` for `0 ≤ d ≤ q`.
  have hind : ∀ d ≤ q, ε * (1 + γ) ^ d ≤ tailS (q - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hbase
    | succ d ih =>
      intro hdq
      have hstep := htele (q - d) (by omega) (Nat.sub_le q d)
      have hprev := ih (by omega)
      have hsub_eq : q - d - 1 = q - (d + 1) := by omega
      rw [hsub_eq] at hstep
      have hmul_le : (1 + γ) * (ε * (1 + γ) ^ d) ≤ (1 + γ) * tailS (q - d) :=
        mul_le_mul_of_nonneg_left hprev (by linarith)
      have hpow : ε * (1 + γ) ^ (d + 1) = (1 + γ) * (ε * (1 + γ) ^ d) := by
        rw [pow_succ]; ring
      linarith
  have hS0 : ε * (1 + γ) ^ q ≤ tailS 0 := by
    have h := hind q le_rfl
    rwa [Nat.sub_self] at h
  -- Step 5: Combine with `i = 0` (`γ * tailS 0 < G.stake B₀ ≤ ψ * σ_V`) and take `logb (1 + γ)`.
  have hrec0 : γ * tailS 0 < G.stake B₀ := by
    have h := hrec 0 (Nat.succ_pos q)
    simpa [blockV] using h
  have hpow_lt : (1 + γ) ^ q < (ψ * G.stake G.validators) / (ε * γ) := by
    rw [lt_div_iff₀ (mul_pos hε hγ)]
    have h1 : γ * (ε * (1 + γ) ^ q) ≤ γ * tailS 0 := mul_le_mul_of_nonneg_left hS0 hγ.le
    linarith
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1g_gt : (1 : ℝ) < 1 + γ := by linarith
  have hexp_le : (c.length : ℝ) / (k : ℝ) - 1 ≤ (q : ℝ) := by
    have hT_le_real : (c.length : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hT_le_mk
    rw [Nat.cast_add, Nat.cast_one] at hT_le_real
    have hdiv : (c.length : ℝ) / (k : ℝ) ≤ (q : ℝ) + 1 :=
      (div_le_iff₀ hk_real_pos).2 hT_le_real
    linarith
  have hrpow_le : (1 + γ) ^ ((c.length : ℝ) / (k : ℝ) - 1) ≤ (1 + γ) ^ (q : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1g_gt.le hexp_le
  rw [Real.rpow_natCast] at hrpow_le
  have hrpow_lt : (1 + γ) ^ ((c.length : ℝ) / (k : ℝ) - 1) <
      (ψ * G.stake G.validators) / (ε * γ) := hrpow_le.trans_lt hpow_lt
  have harg_pos : 0 < (ψ * G.stake G.validators) / (ε * γ) := by positivity
  have hlog : (c.length : ℝ) / (k : ℝ) - 1 <
      Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ)) :=
    (Real.lt_logb_iff_rpow_lt h1g_gt harg_pos).2 hrpow_lt
  have hmul_lt := mul_lt_mul_of_pos_left (show (c.length : ℝ) / (k : ℝ) <
      1 + Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ)) by linarith) hk_real_pos
  rwa [mul_div_cancel₀ _ hk_real_pos.ne'] at hmul_lt

/-- Corollary of Theorem `thm:length` (`main.tex:992-997`) when the final step `B_T` is nonempty. -/
theorem cascade_length_lt_of_last_nonempty (G : RestakingGraph ιS ιV)
    {γ ψ ε : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hε : 0 < ε)
    (hmin : ∀ v ∈ G.validators, ε ≤ G.sigma v)
    (hV : 0 < G.stake G.validators)
    (hslack : G.IsGammaSlackSecure γ)
    {B₀ : Finset ιV} (hB₀ : B₀ ∈ G.shockSet ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators B₀).IsValidCascade c)
    {k : ℕ} (hdepth : G.HasReferenceDepth B₀ c k)
    (hne : c ≠ []) (hlast : (c.getLast hne).2.Nonempty) :
    (c.length : ℝ) <
      (k : ℝ) * (1 + Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ))) := by
  refine cascade_length_lt_of_isGammaSlackSecure G hγ hψ hε hmin hV hslack hB₀ hc hdepth ?_
  rcases hlast with ⟨v, hv⟩
  refine ⟨v, mem_cascadeValidators.2 ⟨c.getLast hne, ?_, hv⟩⟩
  have hT_pos : 1 ≤ c.length := hdepth.one_le.trans hdepth.le_length
  have hle : ((c.length - 1) / k) * k ≤ c.length - 1 := Nat.div_mul_le_self (c.length - 1) k
  have hlast_eq : c.getLast hne = c[c.length - 1]'(by omega) := List.getLast_eq_getElem hne
  rw [hlast_eq]
  have hr : c.length - 1 - ((c.length - 1) / k) * k < (c.drop (((c.length - 1) / k) * k)).length :=
    by simp; omega
  have hget : (c.drop (((c.length - 1) / k) * k))[c.length - 1 - ((c.length - 1) / k) * k]'hr =
      c[c.length - 1]'(by omega) := by
    rw [List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hr

/-- Corollary of Theorem `thm:length` (`main.tex:992-997`) when every attack in the cascade slashes
at least one validator. -/
theorem cascade_length_lt_of_forall_nonempty (G : RestakingGraph ιS ιV)
    {γ ψ ε : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hε : 0 < ε)
    (hmin : ∀ v ∈ G.validators, ε ≤ G.sigma v)
    (hV : 0 < G.stake G.validators)
    (hslack : G.IsGammaSlackSecure γ)
    {B₀ : Finset ιV} (hB₀ : B₀ ∈ G.shockSet ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators B₀).IsValidCascade c)
    {k : ℕ} (hdepth : G.HasReferenceDepth B₀ c k)
    (hstep_ne : ∀ p ∈ c, p.2.Nonempty) :
    (c.length : ℝ) <
      (k : ℝ) * (1 + Real.logb (1 + γ) ((ψ * G.stake G.validators) / (ε * γ))) := by
  have hne : c ≠ [] := by
    intro hnil
    have hlen := hdepth.one_le.trans hdepth.le_length
    simp [hnil] at hlen
  exact cascade_length_lt_of_last_nonempty G hγ hψ hε hmin hV hslack hB₀ hc hdepth hne
    (hstep_ne _ (List.getLast_mem hne))

/-- Formalization note counterexample for Theorem `thm:length` (`main.tex:992-997`):
if the final attack in the cascade has `B_T = ∅` (all supporting validators were already removed by
the initial shock `B₀`), then every hypothesis of `thm:length` holds with `γ = 1, ψ = 1, ε = 1,
T = 1, k = 1`, yet the RHS equals `1` so `T < 1` is false. -/
theorem cascade_length_bound_false_of_empty_final_validators :
    ∃ (G : RestakingGraph ℕ ℕ) (B₀ : Finset ℕ) (c : List (Finset ℕ × Finset ℕ)),
      G.IsGammaSlackSecure 1 ∧
      (∀ v ∈ G.validators, (1 : ℝ) ≤ G.sigma v) ∧
      0 < G.stake G.validators ∧
      B₀ ∈ G.shockSet 1 ∧
      (G.deleteValidators B₀).IsValidCascade c ∧
      G.HasReferenceDepth B₀ c 1 ∧
      ¬ ((c.length : ℝ) <
          (1 : ℝ) * (1 + Real.logb (1 + 1) ((1 * G.stake G.validators) / (1 * 1)))) := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0}
      validators := {0}
      edges := {(0, 0)}
      mem_services_of_mem_edges := by
        intro s v h; simp only [Finset.mem_singleton, Prod.mk.injEq] at h ⊢; exact h.1
      mem_validators_of_mem_edges := by
        intro s v h; simp only [Finset.mem_singleton, Prod.mk.injEq] at h ⊢; exact h.2
      pi := fun _ ↦ 1 / 2
      sigma := fun _ ↦ 1
      alpha := fun _ ↦ 1
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro _ _; norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hN0 : G.serviceNeighbors {0} = {0} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hslack : G.IsGammaSlackSecure 1 := by
    rw [isGammaSlackSecure_iff]
    intro A B hAB
    rcases Finset.subset_singleton_iff.1 hAB.services_subset with rfl | rfl
    · rw [profit_empty, mul_zero]; exact G.stake_nonneg hAB.validators_subset
    · rcases Finset.subset_singleton_iff.1 hAB.validators_subset with rfl | rfl
      · exfalso
        have hth := hAB.threshold (Finset.mem_singleton_self 0)
        rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN0, stake_singleton] at hth
        norm_num [G] at hth
      · rw [profit_singleton, stake_singleton]; norm_num [G]
  have hV_stake : G.stake G.validators = 1 := by
    simp [G]
  have hB₀ : ({0} : Finset ℕ) ∈ G.shockSet 1 := by
    rw [mem_shockSet, hV_stake, div_one]
    exact ⟨by simp [G], by simp⟩
  have hval : (G.deleteValidators {0}).IsValidAttack {0} ∅ := by
    rw [isValidAttack_iff]
    refine ⟨?_, ?_⟩
    · rw [isAttackingCoalition_iff]
      refine ⟨by simp [G], Finset.empty_subset _, fun s hs ↦ ?_⟩
      have hs0 : s = 0 := Finset.mem_singleton.1 hs
      subst hs0
      have hNd : (G.deleteValidators {0}).serviceNeighbors {0} = ∅ := by
        rw [serviceNeighbors_deleteValidators, hN0, Finset.sdiff_self]
      rw [serviceStake_eq, hNd, Finset.inter_empty, deleteValidators_stake, stake_empty, mul_zero]
    · rw [deleteValidators_profit, deleteValidators_stake, profit_singleton, stake_empty]
      norm_num [G]
  have hcasc : (G.deleteValidators {0}).IsValidCascade [({0}, ∅)] :=
    (isValidCascade_singleton_iff _ _ _).2 hval
  have hdepth : G.HasReferenceDepth {0} [({0}, ∅)] 1 := by
    refine ⟨le_rfl, by simp, ⟨0, by simp, le_rfl, ?_⟩, ?_⟩
    · simp only [List.getElem_cons_zero, Nat.sub_self, stepValidators_zero, hN0, Finset.inter_self]
      exact Finset.singleton_nonempty 0
    · intro i t ht _ hi2 _
      have ht0 : t = 0 := by simp at ht; omega
      omega
  refine ⟨G, {0}, [({0}, ∅)], hslack, fun _ _ ↦ by norm_num [G], by linarith, hB₀, hcasc,
    hdepth, ?_⟩
  rw [hV_stake]
  simp [Real.logb_one]

end CascadeLength

end Papers.arxiv_2407_21785
