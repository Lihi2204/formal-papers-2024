module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation Cycle Counts and Valid-Pair Counting (Section 3.2, Claim 3.8)

This module proves the exact harmonic expectation and Markov tail for the cycle count of a uniform
random permutation on `Fin n`, asymptotic `log₂` vs `rpow` comparison helpers, and both the
generalized cycle-cover version and the verbatim Hamiltonian-cycle version of Claim 3.8
(`clm: number of partition`) of Yu Chen and Zihan Tan,
*Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`).

## Main definitions

* `Papers.arxiv_2401_09585.permCycleReps` and `Papers.arxiv_2401_09585.permCycleCount`:
  orbit-maximum cycle representatives and exact cycle count of a permutation on `Fin n`.
* `Papers.arxiv_2401_09585.ValidColoringPair`: labeled clustering and symmetric friendship
  relation with bounded friend degree and large-cluster total size at most `0.1 n`.
* `Papers.arxiv_2401_09585.unfriendlyDirectedCount`: number of unfriendly directed edges
  `(v, π v)` under `(c, R)`.

## Main results

* `Papers.arxiv_2401_09585.sum_permCycleCount` and
  `Papers.arxiv_2401_09585.prob_permCycleCount_ge_le`: exact cycle-count expectation `H_n` and
  Markov tail bound.
* `Papers.arxiv_2401_09585.card_colorings_given_R_U_le` and
  `Papers.arxiv_2401_09585.card_relations_le`: combinatorial coloring and relation bounds.
* `Papers.arxiv_2401_09585.card_bad_pairs_of_cycleCount_le` and
  `Papers.arxiv_2401_09585.card_bad_pairs_of_hamiltonianCycle` (Claim 3.8): at most `n^(n / 4)`
  valid pairs incur fewer than `n / 10` unfriendly edges.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset Equiv Filter
open scoped Nat

/-! ### Cycle count of a uniform random permutation -/

section PermCycleCount

/-- Canonical representative of each cycle of `π : Perm (Fin n)`: the maximum element of its
orbit under `π`. -/
noncomputable def permCycleReps {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ ∀ k : ℕ, (π ^ k) x ≤ x

/-- Exact number of disjoint cycles (including fixed points) of `π : Perm (Fin n)`. -/
noncomputable def permCycleCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (permCycleReps π).card

/-- Extend `τ : Perm (Fin n)` to `Perm (Fin (n + 1))` by fixing `0` and acting as `τ` on `succ`. -/
private def extendPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := fun x ↦ Fin.cases 0 (fun y ↦ (τ y).succ) x
  invFun := fun x ↦ Fin.cases 0 (fun y ↦ (τ.symm y).succ) x
  left_inv := fun x ↦ by refine Fin.cases ?_ ?_ x <;> simp
  right_inv := fun x ↦ by refine Fin.cases ?_ ?_ x <;> simp

private theorem extendPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) : extendPerm τ 0 = 0 := rfl

private theorem extendPerm_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    extendPerm τ x.succ = (τ x).succ := rfl

private theorem extendPerm_pow_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : ℕ) :
    (extendPerm τ ^ k) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, extendPerm_zero]

private theorem extendPerm_pow_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    (extendPerm τ ^ k) x.succ = ((τ ^ k) x).succ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, extendPerm_succ, pow_succ', Equiv.Perm.mul_apply]

/-- Canonical insertion bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))`:
`(p, τ) ↦ swap 0 p * extendPerm τ`. -/
private def insertPermEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun := fun ⟨p, τ⟩ ↦ Equiv.swap 0 p * extendPerm τ
  invFun := fun π ↦
    let σ := Equiv.swap 0 (π 0) * π
    (π 0,
      { toFun := fun x ↦ (σ x.succ).pred (by
          intro h0
          have hσ0 : σ 0 = 0 := by simp [σ, Equiv.Perm.mul_apply]
          exact Fin.succ_ne_zero x (σ.injective (h0.trans hσ0.symm)))
        invFun := fun y ↦ (σ.symm y.succ).pred (by
          intro h0
          have hσ0 : σ.symm 0 = 0 := by
            have : σ 0 = 0 := by simp [σ, Equiv.Perm.mul_apply]
            exact σ.symm_apply_eq.mpr this.symm
          exact Fin.succ_ne_zero y (σ.symm.injective (h0.trans hσ0.symm)))
        left_inv := fun x ↦ by
          dsimp
          simp only [Fin.succ_pred, Equiv.symm_apply_apply, Fin.pred_succ]
        right_inv := fun y ↦ by
          dsimp
          simp only [Fin.succ_pred, Equiv.apply_symm_apply, Fin.pred_succ] })
  left_inv := fun ⟨p, τ⟩ ↦ by
    have h0 : (Equiv.swap 0 p * extendPerm τ) 0 = p := by
      simp [Equiv.Perm.mul_apply, extendPerm_zero]
    refine Prod.ext h0 ?_
    ext x
    simp [h0, ← mul_assoc, extendPerm_succ]
  right_inv := fun π ↦ by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [Equiv.Perm.mul_apply, extendPerm_zero]
    · intro y
      simp [Equiv.Perm.mul_apply, extendPerm_succ]

private theorem permCycleCount_insert_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permCycleCount (insertPermEquiv n (0, τ)) = permCycleCount τ + 1 := by
  classical
  have hπ : insertPermEquiv n (0, τ) = extendPerm τ := by
    ext x; simp [insertPermEquiv, Equiv.Perm.mul_apply]
  rw [hπ]
  dsimp only [permCycleCount, permCycleReps]
  have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter fun x ↦ ∀ k : ℕ, (extendPerm τ ^ k) x ≤ x :=
    mem_filter.mpr ⟨mem_univ _, fun k ↦ by rw [extendPerm_pow_zero]⟩
  have hEq : (Finset.univ.filter fun x : Fin (n + 1) ↦ ∀ k : ℕ, (extendPerm τ ^ k) x ≤ x) =
      insert 0 ((Finset.univ.filter fun x : Fin n ↦ ∀ k : ℕ, (τ ^ k) x ≤ x).image Fin.succ) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [h0_mem]
    · intro y
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.succ_ne_zero, false_or, mem_image,
        Fin.succ_inj, exists_eq_right]
      constructor
      · intro h k
        have := h k
        rw [extendPerm_pow_succ] at this
        exact Fin.succ_le_succ_iff.mp this
      · intro h k
        rw [extendPerm_pow_succ]
        exact Fin.succ_le_succ_iff.mpr (h k)
  rw [hEq, card_insert_of_notMem, card_image_of_injective _ (Fin.succ_injective _)]
  simp

private theorem permCycleCount_insert_ne_zero {n : ℕ} {p : Fin (n + 1)} (hp : p ≠ 0)
    (τ : Equiv.Perm (Fin n)) :
    permCycleCount (insertPermEquiv n (p, τ)) = permCycleCount τ := by
  classical
  set π : Equiv.Perm (Fin (n + 1)) := insertPermEquiv n (p, τ)
  have hπ0 : π 0 = p := by simp [π, insertPermEquiv, Equiv.Perm.mul_apply, extendPerm_zero]
  have hπs : ∀ x : Fin n, π x.succ = Equiv.swap 0 p (τ x).succ := fun x ↦ by
    simp [π, insertPermEquiv, Equiv.Perm.mul_apply, extendPerm_succ]
  have h0_not : (0 : Fin (n + 1)) ∉ permCycleReps π := by
    simp only [permCycleReps, mem_filter, mem_univ, true_and, not_forall]
    refine ⟨1, ?_⟩
    rw [pow_one, hπ0]
    exact not_le.mpr (Fin.pos_of_ne_zero hp)
  have hfwd : ∀ (k : ℕ) (x : Fin n),
      ∃ m : ℕ, (π ^ k) x.succ = ((τ ^ m) x).succ ∨
        ((π ^ k) x.succ = 0 ∧ ((τ ^ m) x).succ = p) := by
    intro k x
    induction k with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨m, hm | ⟨h0, hmp⟩⟩ := ih
      · rw [pow_succ', Equiv.Perm.mul_apply, hm, hπs]
        by_cases hEq : (τ ((τ ^ m) x)).succ = p
        · refine ⟨m + 1, Or.inr ⟨?_, ?_⟩⟩
          · rw [hEq, Equiv.swap_apply_right]
          · simpa [pow_succ', Equiv.Perm.mul_apply] using hEq
        · refine ⟨m + 1, Or.inl ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hEq]
      · rw [pow_succ', Equiv.Perm.mul_apply, h0, hπ0]
        exact ⟨m, Or.inl hmp.symm⟩
  have hbwd : ∀ (m : ℕ) (x : Fin n), ∃ k : ℕ, (π ^ k) x.succ = ((τ ^ m) x).succ := by
    intro m x
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hEq : (τ ((τ ^ m) x)).succ = p
      · refine ⟨k + 2, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hk, hπs, hEq,
          Equiv.swap_apply_right, hπ0, ← hEq, pow_succ', Equiv.Perm.mul_apply]
      · refine ⟨k + 1, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hk, hπs,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hEq, pow_succ', Equiv.Perm.mul_apply]
  have hEq : permCycleReps π = (permCycleReps τ).image Fin.succ := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [h0_not]
    · intro y
      simp only [permCycleReps, mem_filter, mem_univ, true_and, mem_image, Fin.succ_inj,
        exists_eq_right]
      constructor
      · intro h m
        obtain ⟨k, hk⟩ := hbwd m y
        exact Fin.succ_le_succ_iff.mp (hk ▸ h k)
      · intro h k
        obtain ⟨m, hm | ⟨h0, _⟩⟩ := hfwd k y
        · rw [hm]; exact Fin.succ_le_succ_iff.mpr (h m)
        · rw [h0]; exact Fin.zero_le _
  dsimp only [permCycleCount]
  rw [hEq, card_image_of_injective _ (Fin.succ_injective _)]

/-- Exact total cycle count summed over all permutations on `Fin n`:
`∑ π : Perm (Fin n), permCycleCount π = n! · H_n`. -/
theorem sum_permCycleCount (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n), (permCycleCount π : ℝ)) =
      (n ! : ℝ) * ∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero =>
    have h0 : ∀ π : Equiv.Perm (Fin 0), permCycleCount π = 0 := fun π ↦ by
      simp [permCycleCount, permCycleReps]
    simp [h0]
  | succ n ih =>
    have hsum_eq : (∑ π : Equiv.Perm (Fin (n + 1)), (permCycleCount π : ℝ)) =
        ∑ p : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          (permCycleCount (insertPermEquiv n (p, τ)) : ℝ) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (insertPermEquiv n) _ _ (fun _ ↦ rfl)).symm
    have hinner : ∀ p : Fin (n + 1),
        (∑ τ : Equiv.Perm (Fin n), (permCycleCount (insertPermEquiv n (p, τ)) : ℝ)) =
          (∑ τ : Equiv.Perm (Fin n), (permCycleCount τ : ℝ)) +
            if p = 0 then (n ! : ℝ) else 0 := by
      intro p
      by_cases hp : p = 0
      · subst hp
        simp only [↓reduceIte, permCycleCount_insert_zero, Nat.cast_add, Nat.cast_one,
          Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      · simp only [hp, ↓reduceIte, add_zero, permCycleCount_insert_ne_zero hp]
    rw [hsum_eq]
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      ih, Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul]
    simp only [mem_univ, ↓reduceIte]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]

/-- Harmonic sum upper bound: `H_n ≤ 1 + ln n` for `n ≥ 1`. -/
theorem harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [Finset.sum_range_succ]
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have h1 : 1 - 1 / ((k + 2 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 2 : ℕ) : ℝ))) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / ((k + 2 : ℕ) : ℝ)))
        have hfrac : 1 - 1 / ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hk2pos.ne']; push_cast; ring
        rw [hfrac] at h1
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_div hkpos.ne' hk2pos.ne', Real.log_exp] at hlog
        linarith
      push_cast at hih hstep ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

/-- Markov tail bound on the cycle count of a uniform random permutation. -/
theorem prob_permCycleCount_ge_le {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) :
    (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ) / (n ! : ℝ) ≤
      (1 + Real.log (n : ℝ)) / M := by
  classical
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hmarkov : M * (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n), (permCycleCount π : ℝ) := by
    calc M * (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ)
        = ∑ _π ∈ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ M ≤ (permCycleCount π : ℝ), M := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π ∈ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ M ≤ (permCycleCount π : ℝ),
            (permCycleCount π : ℝ) := sum_le_sum fun π hπ ↦ (mem_filter.mp hπ).2
      _ ≤ ∑ π : Equiv.Perm (Fin n), (permCycleCount π : ℝ) :=
          sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [sum_permCycleCount] at hmarkov
  have hH := harmonic_le_one_add_log hn
  have hcomb : M * (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ) ≤
      (n ! : ℝ) * (1 + Real.log (n : ℝ)) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hH hfac_pos.le)
  rw [div_le_div_iff₀ hfac_pos hM]
  linarith

end PermCycleCount

/-! ### Asymptotic `log₂` vs `rpow` helpers -/

section AsymptoticHelpers

/-- For every `s > 0`, `r : ℝ`, and `C : ℝ`, `C * (log₂ n)^r ≤ n^s` eventually as `n → ∞`. -/
theorem eventually_mul_logb_rpow_le_rpow (r : ℝ) {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.logb 2 (n : ℝ)) ^ r ≤ (n : ℝ) ^ s := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have hc_pos : 0 < (Real.log 2) ^ r / max C 1 := div_pos (Real.rpow_pos_of_pos hlog2_pos r) hC1
  have hlo := (isLittleO_log_rpow_rpow_atTop r hs).bound hc_pos
  have hnat := tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hnat, eventually_ge_atTop 2] with n hn h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnorm1 : ‖(Real.log (n : ℝ)) ^ r‖ = (Real.log (n : ℝ)) ^ r :=
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le r)
  have hnorm2 : ‖(n : ℝ) ^ s‖ = (n : ℝ) ^ s :=
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le s)
  rw [hnorm1, hnorm2] at hn
  have hlogb_eq : (Real.logb 2 (n : ℝ)) ^ r = (Real.log (n : ℝ)) ^ r / (Real.log 2) ^ r := by
    rw [Real.logb, Real.div_rpow hlog_pos.le hlog2_pos.le]
  rw [hlogb_eq]
  have hC_le : C ≤ max C 1 := le_max_left C 1
  calc C * ((Real.log (n : ℝ)) ^ r / (Real.log 2) ^ r)
      ≤ max C 1 * ((Real.log (n : ℝ)) ^ r / (Real.log 2) ^ r) := by gcongr
    _ ≤ max C 1 * (((Real.log 2) ^ r / max C 1 * (n : ℝ) ^ s) / (Real.log 2) ^ r) := by gcongr
    _ = (n : ℝ) ^ s := by
        have h1 : (Real.log 2) ^ r ≠ 0 := (Real.rpow_pos_of_pos hlog2_pos r).ne'
        field_simp [h1, hC1.ne']

/-- `Real.logb 2 (n : ℝ) → ∞` as `n → ∞`. -/
theorem tendsto_logb_two_nat_atTop : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Real.logb, div_eq_mul_inv] using
    h1.atTop_mul_const (inv_pos.mpr hlog2)

/-- For every `s > 0` and `C : ℝ`, `C ≤ (log₂ n)^s` eventually as `n → ∞`. -/
theorem eventually_le_logb_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (Real.logb 2 (n : ℝ)) ^ s := by
  have ht : Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_logb_two_nat_atTop
  exact ht.eventually_ge_atTop C

end AsymptoticHelpers

/-! ### Valid clustering-friendship pairs and Claim 3.8 -/

section ValidPairsAndLemma37

/-- A labeled clustering `c : Fin n → Fin L` together with a symmetric friendship relation
`R : Fin L → Fin L → Bool` is **valid** (for parameters `n, L, D`) if:
1. `R` is symmetric,
2. every cluster has at most `D` friend clusters, and
3. the total number of vertices in large clusters (`|c⁻¹(a)| ≥ n^{0.1}`) is at most `0.1 n`
(`main.tex` line 468). -/
@[expose] def ValidColoringPair (n L D : ℕ) (c : Fin n → Fin L) (R : Fin L → Fin L → Bool) : Prop :=
  (∀ a b : Fin L, R a b = R b a) ∧
  (∀ a : Fin L, #{b : Fin L | R a b = true} ≤ D) ∧
  (∑ a ∈ (Finset.univ : Finset (Fin L)).filter
      (fun a ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (#{v : Fin n | c v = a} : ℝ)),
    (#{v : Fin n | c v = a} : ℝ)) ≤ (1 / 10 : ℝ) * (n : ℝ)

/-- Number of directed edges `(v, π v)` that are unfriendly with respect to `(c, R)`:
`c (π v) ≠ c v` and `R (c v) (c (π v)) = false`. -/
@[expose] def unfriendlyDirectedCount {n L : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin n → Fin L)
    (R : Fin L → Fin L → Bool) : ℕ :=
  #{v : Fin n | c (π v) ≠ c v ∧ R (c v) (c (π v)) = false}

/-- Every vertex reaches a cycle representative in finitely many steps of `π⁻¹`. -/
private theorem exists_pow_inv_mem_permCycleReps {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    ∃ k : ℕ, (π⁻¹ ^ k) v ∈ permCycleReps π := by
  classical
  have hd_pos : 0 < orderOf π := orderOf_pos π
  let Orb : Finset (Fin n) := (Finset.range (orderOf π)).image fun j ↦ (π ^ j) v
  have hne : Orb.Nonempty := ⟨v, mem_image.mpr ⟨0, mem_range.mpr hd_pos, rfl⟩⟩
  let m := Orb.max' hne
  have hm_mem : m ∈ Orb := Orb.max'_mem hne
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := mem_image.mp hm_mem
  have hk₀_lt' : k₀ < orderOf π := mem_range.mp hk₀_lt
  have hm_rep : m ∈ permCycleReps π := by
    simp only [permCycleReps, mem_filter, mem_univ, true_and]
    intro j
    have hpow : (π ^ j) m = (π ^ ((j + k₀) % orderOf π)) v := by
      rw [← hk₀_eq, ← Equiv.Perm.mul_apply, ← pow_add, pow_mod_orderOf]
    rw [hpow]
    exact Orb.le_max' _ (mem_image.mpr ⟨(j + k₀) % orderOf π,
      mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩)
  refine ⟨orderOf π - k₀, ?_⟩
  have hinv_eq : π⁻¹ ^ (orderOf π - k₀) = π ^ k₀ := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk₀_lt'), pow_orderOf_eq_one]
  rw [hinv_eq, hk₀_eq]
  exact hm_rep

/-- Forward step distance from the unique cycle representative of `v`'s cycle. -/
private noncomputable def distFromRep {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact Nat.find (exists_pow_inv_mem_permCycleReps π v)

private theorem distFromRep_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    distFromRep π v = 0 ↔ v ∈ permCycleReps π := by
  classical
  dsimp only [distFromRep]
  constructor
  · intro h0
    have hspec := Nat.find_spec (exists_pow_inv_mem_permCycleReps π v)
    rw [h0, pow_zero] at hspec
    exact hspec
  · intro hv
    exact Nat.le_zero.mp (Nat.find_min' (exists_pow_inv_mem_permCycleReps π v) (by simpa using hv))

private theorem distFromRep_inv_add_one {n : ℕ} (π : Equiv.Perm (Fin n)) {v : Fin n}
    (hv : v ∉ permCycleReps π) : distFromRep π (π⁻¹ v) + 1 = distFromRep π v := by
  classical
  have hne0 : distFromRep π v ≠ 0 := mt (distFromRep_eq_zero_iff π v).mp hv
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hle : distFromRep π (π⁻¹ v) ≤ j := by
    apply Nat.find_min'
    have hspec := Nat.find_spec (exists_pow_inv_mem_permCycleReps π v)
    change (π⁻¹ ^ distFromRep π v) v ∈ permCycleReps π at hspec
    rw [hj, pow_succ, Equiv.Perm.mul_apply] at hspec
    exact hspec
  have hge : j ≤ distFromRep π (π⁻¹ v) := by
    have hspec := Nat.find_spec (exists_pow_inv_mem_permCycleReps π (π⁻¹ v))
    change (π⁻¹ ^ distFromRep π (π⁻¹ v)) (π⁻¹ v) ∈ permCycleReps π at hspec
    have h1 : (π⁻¹ ^ (distFromRep π (π⁻¹ v) + 1)) v ∈ permCycleReps π := by
      rw [pow_succ, Equiv.Perm.mul_apply]; exact hspec
    have h2 : distFromRep π v ≤ distFromRep π (π⁻¹ v) + 1 := Nat.find_min' _ h1
    omega
  omega

/-- Core cycle-cover coloring count (`main.tex` line 497, generalized to arbitrary cycle count):
for any `π : Perm (Fin n)`, friendship relation `R` with out-degree `≤ D`, and allowed unfriendly
directed-edge set `U ⊆ Fin n`, at most `L^(permCycleCount π + U.card) * (D + 1)^n` colorings
`c : Fin n → Fin L` have all unfriendly directed edges of `π` inside `U`. -/
theorem card_colorings_given_R_U_le {n L D : ℕ} (π : Equiv.Perm (Fin n))
    (R : Fin L → Fin L → Bool) (hR : ∀ a : Fin L, #{b : Fin L | R a b = true} ≤ D)
    (U : Finset (Fin n)) :
    #{c : Fin n → Fin L | ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true} ≤
      L ^ (permCycleCount π + U.card) * (D + 1) ^ n := by
  classical
  have hind : ∀ (k : ℕ) (A : Finset (Fin n)), A.card = k →
      ∀ (hclosed : ∀ v ∈ A, v ∉ permCycleReps π → π⁻¹ v ∈ A),
      #{c : {v : Fin n // v ∈ A} → Fin L |
          ∀ (v : Fin n) (hv : v ∈ A) (hrep : v ∉ permCycleReps π),
            π⁻¹ v ∉ U →
              c ⟨v, hv⟩ = c ⟨π⁻¹ v, hclosed v hv hrep⟩ ∨
              R (c ⟨π⁻¹ v, hclosed v hv hrep⟩) (c ⟨v, hv⟩) = true} ≤
        L ^ ((A ∩ permCycleReps π).card +
              (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) *
        (D + 1) ^ (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card := by
    intro k
    induction k with
    | zero =>
      intro A hA _
      have hAe : A = ∅ := Finset.card_eq_zero.mp hA
      subst hAe
      have hcard1 : Fintype.card ({v : Fin n // v ∈ (∅ : Finset (Fin n))} → Fin L) = 1 := by
        have : IsEmpty {v : Fin n // v ∈ (∅ : Finset (Fin n))} :=
          ⟨fun x ↦ Finset.notMem_empty _ x.2⟩
        exact Fintype.card_unique
      calc _ ≤ Fintype.card ({v : Fin n // v ∈ (∅ : Finset (Fin n))} → Fin L) := card_le_univ _
        _ = 1 := hcard1
        _ ≤ _ := by simp
    | succ k ih =>
      intro A hA hclosed
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀A, hv₀_max⟩ := Finset.exists_max_image A (distFromRep π) hAne
      let A' := A.erase v₀
      have hA'_card : A'.card = k := by rw [card_erase_of_mem hv₀A, hA]; omega
      have hnot_inv_v0 : ∀ v ∈ A', v ∉ permCycleReps π → π⁻¹ v ≠ v₀ := by
        intro v hv hrep hEq
        have hvA : v ∈ A := mem_of_mem_erase hv
        have hd := distFromRep_inv_add_one π hrep
        rw [hEq] at hd
        have hle := hv₀_max v hvA
        omega
      have hA'_closed : ∀ v ∈ A', v ∉ permCycleReps π → π⁻¹ v ∈ A' := fun v hv hrep ↦
        mem_erase.mpr ⟨hnot_inv_v0 v hv hrep, hclosed v (mem_of_mem_erase hv) hrep⟩
      let S_A := Finset.univ.filter fun c : {v : Fin n // v ∈ A} → Fin L ↦
        ∀ (v : Fin n) (hv : v ∈ A) (hrep : v ∉ permCycleReps π),
          π⁻¹ v ∉ U →
            c ⟨v, hv⟩ = c ⟨π⁻¹ v, hclosed v hv hrep⟩ ∨
            R (c ⟨π⁻¹ v, hclosed v hv hrep⟩) (c ⟨v, hv⟩) = true
      let S_A' := Finset.univ.filter fun c' : {v : Fin n // v ∈ A'} → Fin L ↦
        ∀ (v : Fin n) (hv : v ∈ A') (hrep : v ∉ permCycleReps π),
          π⁻¹ v ∉ U →
            c' ⟨v, hv⟩ = c' ⟨π⁻¹ v, hA'_closed v hv hrep⟩ ∨
            R (c' ⟨π⁻¹ v, hA'_closed v hv hrep⟩) (c' ⟨v, hv⟩) = true
      let restrict : ({v : Fin n // v ∈ A} → Fin L) → ({v : Fin n // v ∈ A'} → Fin L) :=
        fun c x ↦ c ⟨x.1, mem_of_mem_erase x.2⟩
      have hrestrict_mem : ∀ c ∈ S_A, restrict c ∈ S_A' := by
        intro c hc
        simp only [S_A, S_A', mem_filter, mem_univ, true_and] at hc ⊢
        intro v hv hrep hU
        exact hc v (mem_of_mem_erase hv) hrep hU
      have hfib_decomp : S_A.card = ∑ c' ∈ S_A', #{c ∈ S_A | restrict c = c'} := by
        rw [← Finset.card_biUnion]
        · congr 1; ext c; simp only [mem_biUnion, mem_filter]
          constructor
          · intro hc; exact ⟨restrict c, hrestrict_mem c hc, hc, rfl⟩
          · rintro ⟨_, _, hc, _⟩; exact hc
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c hca hcb
          exact hab ((mem_filter.mp hca).2.symm.trans (mem_filter.mp hcb).2)
      have hfib_inj : ∀ c' : {v : Fin n // v ∈ A'} → Fin L,
          Set.InjOn (fun c : {v : Fin n // v ∈ A} → Fin L ↦ c ⟨v₀, hv₀A⟩)
            ((S_A.filter fun c ↦ restrict c = c') : Set _) := by
        intro c' c₁ hc₁ c₂ hc₂ hval
        have hr1 : restrict c₁ = c' := (mem_filter.mp (mem_coe.mp hc₁)).2
        have hr2 : restrict c₂ = c' := (mem_filter.mp (mem_coe.mp hc₂)).2
        funext ⟨x, hx⟩
        by_cases hxv : x = v₀
        · subst hxv; exact hval
        · have hx' : x ∈ A' := mem_erase.mpr ⟨hxv, hx⟩
          have h1 := congrFun hr1 ⟨x, hx'⟩
          have h2 := congrFun hr2 ⟨x, hx'⟩
          exact h1.trans h2.symm
      have hih := ih A' hA'_card hA'_closed
      by_cases hfree : v₀ ∈ permCycleReps π ∨ π⁻¹ v₀ ∈ U
      · have hfib_le : ∀ c' ∈ S_A', #{c ∈ S_A | restrict c = c'} ≤ L := fun c' _ ↦ by
          calc #{c ∈ S_A | restrict c = c'}
              = ((S_A.filter fun c ↦ restrict c = c').image fun c ↦ c ⟨v₀, hv₀A⟩).card :=
                (card_image_of_injOn (hfib_inj c')).symm
            _ ≤ (Finset.univ : Finset (Fin L)).card := card_le_univ _
            _ = L := Fintype.card_fin L
        have hcnt_free : (A ∩ permCycleReps π).card +
              (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card =
            ((A' ∩ permCycleReps π).card +
              (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) + 1 := by
          have hA_ins : A = insert v₀ A' := (insert_erase hv₀A).symm
          have hv₀_not : v₀ ∉ A' := notMem_erase v₀ A
          by_cases hrep : v₀ ∈ permCycleReps π
          · have h1 : A ∩ permCycleReps π = insert v₀ (A' ∩ permCycleReps π) := by
              ext x; simp only [hA_ins, mem_inter, mem_insert]
              constructor
              · rintro ⟨rfl | hx, hr⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hr⟩
              · rintro (rfl | ⟨hx, hr⟩)
                · exact ⟨Or.inl rfl, hrep⟩
                · exact ⟨Or.inr hx, hr⟩
            have h2 : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) =
                (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) := by
              ext x; simp only [hA_ins, mem_filter, mem_insert]
              constructor
              · rintro ⟨rfl | hx, hnr, hU⟩
                · exact absurd hrep hnr
                · exact ⟨hx, hnr, hU⟩
              · rintro ⟨hx, hnr, hU⟩; exact ⟨Or.inr hx, hnr, hU⟩
            rw [h1, h2, card_insert_of_notMem (fun h ↦ hv₀_not (mem_inter.mp h).1)]; omega
          · have hU0 : π⁻¹ v₀ ∈ U := hfree.resolve_left hrep
            have h1 : A ∩ permCycleReps π = A' ∩ permCycleReps π := by
              ext x; simp only [hA_ins, mem_inter, mem_insert]
              constructor
              · rintro ⟨rfl | hx, hr⟩
                · exact absurd hr hrep
                · exact ⟨hx, hr⟩
              · rintro ⟨hx, hr⟩; exact ⟨Or.inr hx, hr⟩
            have h2 : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) =
                insert v₀ (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) := by
              ext x; simp only [hA_ins, mem_filter, mem_insert]
              constructor
              · rintro ⟨rfl | hx, hnr, hU⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hnr, hU⟩
              · rintro (rfl | ⟨hx, hnr, hU⟩)
                · exact ⟨Or.inl rfl, hrep, hU0⟩
                · exact ⟨Or.inr hx, hnr, hU⟩
            rw [h1, h2, card_insert_of_notMem (fun h ↦ hv₀_not (mem_filter.mp h).1)]; omega
        have hcnt_f : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card =
            (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card := by
          have hA_ins : A = insert v₀ A' := (insert_erase hv₀A).symm
          congr 1; ext x; simp only [hA_ins, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnr, hU⟩
            · exact False.elim (hfree.elim hnr hU)
            · exact ⟨hx, hnr, hU⟩
          · rintro ⟨hx, hnr, hU⟩; exact ⟨Or.inr hx, hnr, hU⟩
        calc S_A.card = ∑ c' ∈ S_A', #{c ∈ S_A | restrict c = c'} := hfib_decomp
          _ ≤ ∑ _c' ∈ S_A', L := sum_le_sum hfib_le
          _ = S_A'.card * L := by rw [sum_const, smul_eq_mul]
          _ ≤ (L ^ ((A' ∩ permCycleReps π).card +
                (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) *
              (D + 1) ^ (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card) * L :=
                Nat.mul_le_mul_right L hih
          _ = L ^ ((A ∩ permCycleReps π).card +
                (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) *
              (D + 1) ^ (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card := by
                rw [hcnt_free, hcnt_f, pow_succ]; ring
      · push Not at hfree
        obtain ⟨hrep0, hU0⟩ := hfree
        have hpred_mem : π⁻¹ v₀ ∈ A' := by
          refine mem_erase.mpr ⟨?_, hclosed v₀ hv₀A hrep0⟩
          intro hEq
          have hd := distFromRep_inv_add_one π hrep0
          rw [hEq] at hd; omega
        have hfib_le : ∀ c' ∈ S_A', #{c ∈ S_A | restrict c = c'} ≤ D + 1 := by
          intro c' _
          let a := c' ⟨π⁻¹ v₀, hpred_mem⟩
          have himg_sub : ((S_A.filter fun c ↦ restrict c = c').image fun c ↦ c ⟨v₀, hv₀A⟩) ⊆
              insert a (Finset.univ.filter fun b : Fin L ↦ R a b = true) := by
            intro b hb
            obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
            obtain ⟨hcS, hrc⟩ := mem_filter.mp hc
            have hcond := (mem_filter.mp hcS).2 v₀ hv₀A hrep0 hU0
            have ha_eq : c ⟨π⁻¹ v₀, hclosed v₀ hv₀A hrep0⟩ = a := congrFun hrc ⟨π⁻¹ v₀, hpred_mem⟩
            rw [ha_eq] at hcond
            rcases hcond with hEq | hRab
            · exact hEq ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hRab⟩)
          calc #{c ∈ S_A | restrict c = c'}
              = ((S_A.filter fun c ↦ restrict c = c').image fun c ↦ c ⟨v₀, hv₀A⟩).card :=
                (card_image_of_injOn (hfib_inj c')).symm
            _ ≤ (insert a (Finset.univ.filter fun b : Fin L ↦ R a b = true)).card :=
                card_le_card himg_sub
            _ ≤ #{b : Fin L | R a b = true} + 1 := card_insert_le _ _
            _ ≤ D + 1 := Nat.add_le_add_right (hR a) 1
        have hA_ins : A = insert v₀ A' := (insert_erase hv₀A).symm
        have hv₀_not : v₀ ∉ A' := notMem_erase v₀ A
        have hcnt_free : (A ∩ permCycleReps π).card +
              (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card =
            (A' ∩ permCycleReps π).card +
              (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card := by
          have h1 : A ∩ permCycleReps π = A' ∩ permCycleReps π := by
            ext x; simp only [hA_ins, mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hx, hr⟩
              · exact absurd hr hrep0
              · exact ⟨hx, hr⟩
            · rintro ⟨hx, hr⟩; exact ⟨Or.inr hx, hr⟩
          have h2 : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) =
              (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U) := by
            ext x; simp only [hA_ins, mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnr, hU⟩
              · exact absurd hU hU0
              · exact ⟨hx, hnr, hU⟩
            · rintro ⟨hx, hnr, hU⟩; exact ⟨Or.inr hx, hnr, hU⟩
          rw [h1, h2]
        have hcnt_f : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card =
            (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card + 1 := by
          have hEq : (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U) =
              insert v₀ (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U) := by
            ext x; simp only [hA_ins, mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnr, hU⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hnr, hU⟩
            · rintro (rfl | ⟨hx, hnr, hU⟩)
              · exact ⟨Or.inl rfl, hrep0, hU0⟩
              · exact ⟨Or.inr hx, hnr, hU⟩
          rw [hEq, card_insert_of_notMem (fun h ↦ hv₀_not (mem_filter.mp h).1)]
        calc S_A.card = ∑ c' ∈ S_A', #{c ∈ S_A | restrict c = c'} := hfib_decomp
          _ ≤ ∑ _c' ∈ S_A', (D + 1) := sum_le_sum hfib_le
          _ = S_A'.card * (D + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ (L ^ ((A' ∩ permCycleReps π).card +
                (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) *
              (D + 1) ^ (A'.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card) * (D + 1) :=
                Nat.mul_le_mul_right (D + 1) hih
          _ = L ^ ((A ∩ permCycleReps π).card +
                (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card) *
              (D + 1) ^ (A.filter fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card := by
                rw [hcnt_free, hcnt_f, pow_succ]; ring
  have hbase := hind n Finset.univ (by simp) (fun _ _ _ ↦ mem_univ _)
  have hcard_le : #{c : Fin n → Fin L |
        ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true} ≤
      #{c : {v : Fin n // v ∈ (Finset.univ : Finset (Fin n))} → Fin L |
        ∀ (v : Fin n) (hv : v ∈ Finset.univ) (hrep : v ∉ permCycleReps π),
          π⁻¹ v ∉ U → c ⟨v, hv⟩ = c ⟨π⁻¹ v, mem_univ _⟩ ∨
            R (c ⟨π⁻¹ v, mem_univ _⟩) (c ⟨v, hv⟩) = true} := by
    refine Finset.card_le_card_of_injOn (fun c x ↦ c x.1) ?_ ?_
    · intro c hc
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
      intro v _ _ hU
      have h1 := hc (π⁻¹ v) hU
      simpa using h1
    · intro c₁ _ c₂ _ hEq
      funext v; exact congrFun hEq ⟨v, mem_univ v⟩
  have hm_eq : (Finset.univ ∩ permCycleReps π).card = permCycleCount π := by
    simp [permCycleCount]
  have hu_le : ((Finset.univ : Finset (Fin n)).filter
      fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∈ U).card ≤ U.card := by
    calc _ ≤ ((Finset.univ : Finset (Fin n)).filter fun v ↦ π⁻¹ v ∈ U).card :=
          card_le_card fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
      _ = (U.image π).card := by
          congr 1; ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hv; exact ⟨π⁻¹ v, hv, by simp⟩
          · rintro ⟨u, hu, rfl⟩; simpa using hu
      _ = U.card := card_image_of_injective _ π.injective
  have hf_le : ((Finset.univ : Finset (Fin n)).filter
      fun v ↦ v ∉ permCycleReps π ∧ π⁻¹ v ∉ U).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  by_cases hL0 : L = 0
  · subst hL0
    by_cases hn0 : n = 0
    · subst hn0
      have hU0 : U = ∅ := Finset.eq_empty_of_isEmpty U
      have hC0 : permCycleCount π = 0 := by simp [permCycleCount, permCycleReps]
      simp [hU0, hC0]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      have : IsEmpty (Fin n → Fin 0) :=
        ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hn0⟩)⟩
      simp [Finset.eq_empty_of_isEmpty]
  · calc _ ≤ _ := hcard_le.trans hbase
      _ ≤ L ^ (permCycleCount π + U.card) * (D + 1) ^ n := by
          rw [hm_eq]
          exact Nat.mul_le_mul
            (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hL0) (Nat.add_le_add_left hu_le _))
            (Nat.pow_le_pow_right (Nat.succ_pos D) hf_le)

/-- Number of subsets of `Fin L` of size at most `D` is at most `(L + 1) ^ D`. -/
private theorem card_subsets_card_le (L D : ℕ) :
    #{S : Finset (Fin L) | S.card ≤ D} ≤ (L + 1) ^ D := by
  classical
  have hinj : ∀ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S ↦ S.card ≤ D),
      ∃ f : Fin D → Option (Fin L), ∀ x : Fin L, x ∈ S ↔ ∃ i : Fin D, f i = some x := by
    intro S hS
    have hcard : S.card ≤ D := (mem_filter.mp hS).2
    let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨fun i ↦ if h : i.1 < S.card then some (e ⟨i.1, h⟩).1 else none, fun x ↦ ?_⟩
    constructor
    · intro hx
      let j := e.symm ⟨x, hx⟩
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩, ?_⟩
      simp [j.2, j]
    · rintro ⟨i, hi⟩
      by_cases h : i.1 < S.card
      · simp only [h, ↓reduceDIte, Option.some.injEq] at hi
        rw [← hi]; exact (e ⟨i.1, h⟩).2
      · simp [h] at hi
  choose f hf using hinj
  calc #{S : Finset (Fin L) | S.card ≤ D}
      ≤ (Finset.univ : Finset (Fin D → Option (Fin L))).card := by
        refine Finset.card_le_card_of_injOn
          (fun S ↦ if h : S ∈ (Finset.univ.filter fun T : Finset (Fin L) ↦ T.card ≤ D)
            then f S h else fun _ ↦ none) (fun _ _ ↦ mem_univ _) ?_
        intro S₁ hS₁ S₂ hS₂ hEq
        have h1 : S₁ ∈ Finset.univ.filter fun T : Finset (Fin L) ↦ T.card ≤ D := mem_coe.mp hS₁
        have h2 : S₂ ∈ Finset.univ.filter fun T : Finset (Fin L) ↦ T.card ≤ D := mem_coe.mp hS₂
        simp only [h1, h2, ↓reduceDIte] at hEq
        ext x
        rw [hf S₁ h1 x, hf S₂ h2 x, hEq]
    _ = (L + 1) ^ D := by
        rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

/-- Number of relations `R : Fin L → Fin L → Bool` with out-degree `≤ D` is at most
`(L + 1) ^ (L * D)`. -/
theorem card_relations_le (L D : ℕ) :
    #{R : Fin L → Fin L → Bool | ∀ a : Fin L, #{b : Fin L | R a b = true} ≤ D} ≤
      (L + 1) ^ (L * D) := by
  classical
  let mapR : (Fin L → Fin L → Bool) → (Fin L → Finset (Fin L)) :=
    fun R a ↦ Finset.univ.filter fun b ↦ R a b = true
  have hinj : Function.Injective mapR := by
    intro R₁ R₂ hEq
    funext a b
    have h1 := congrFun hEq a
    have hmem : b ∈ mapR R₁ a ↔ b ∈ mapR R₂ a := by rw [h1]
    simp only [mapR, mem_filter, mem_univ, true_and] at hmem
    cases hR1 : R₁ a b <;> cases hR2 : R₂ a b <;> simp_all
  calc #{R : Fin L → Fin L → Bool | ∀ a : Fin L, #{b : Fin L | R a b = true} ≤ D}
      ≤ (Fintype.piFinset fun _ : Fin L ↦
          (Finset.univ : Finset (Finset (Fin L))).filter fun S ↦ S.card ≤ D).card := by
        refine Finset.card_le_card_of_injOn mapR ?_ (fun _ _ _ _ h ↦ hinj h)
        intro R hR
        rw [mem_coe, Fintype.mem_piFinset]
        intro a
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hR)).2 a⟩
    _ = ∏ _a : Fin L, #{S : Finset (Fin L) | S.card ≤ D} := Fintype.card_piFinset _
    _ ≤ ∏ _a : Fin L, (L + 1) ^ D := Finset.prod_le_prod fun _ _ ↦ card_subsets_card_le L D
    _ = (L + 1) ^ (L * D) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Finset of valid pairs `(c, R)` incurring fewer than `n / 10` unfriendly directed edges under
`π : Perm (Fin n)`. -/
noncomputable def badValidPairs {n : ℕ} (L D : ℕ) (π : Equiv.Perm (Fin n)) :
    Finset ((Fin n → Fin L) × (Fin L → Fin L → Bool)) := by
  classical
  exact Finset.univ.filter fun p ↦
    ValidColoringPair n L D p.1 p.2 ∧ 10 * unfriendlyDirectedCount π p.1 p.2 < n

theorem mem_badValidPairs {n L D : ℕ} {π : Equiv.Perm (Fin n)}
    {p : (Fin n → Fin L) × (Fin L → Fin L → Bool)} :
    p ∈ badValidPairs L D π ↔
      ValidColoringPair n L D p.1 p.2 ∧ 10 * unfriendlyDirectedCount π p.1 p.2 < n := by
  classical
  simp [badValidPairs]

/-- Generalized **Claim 3.8 (`clm: number of partition`, `main.tex` line 472)**: for any `0 < ε`
and `c_star > 0`, for all sufficiently large `n`, any permutation `π` with at most `10 (log₂ n)²`
cycles has at most `n^(n / 4)` valid pairs `(c, R)` with `< n / 10` unfriendly directed edges. -/
theorem card_bad_pairs_of_cycleCount_le {ε c_star : ℝ} (hε : 0 < ε) (hc : 0 < c_star) :
    ∀ᶠ n : ℕ in atTop,
      let L := Nat.floor (c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε)
      let D := Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε))
      ∀ π : Equiv.Perm (Fin n),
        (permCycleCount π : ℝ) ≤ 10 * (Real.logb 2 (n : ℝ)) ^ 2 →
        ((badValidPairs L D π).card : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
  classical
  have hev_rel : ∀ᶠ n : ℕ in atTop,
      20 * c_star ≤ (Real.logb 2 (n : ℝ)) ^ ((9 / 10 : ℝ) * ε) :=
    eventually_le_logb_rpow (by positivity : (0 : ℝ) < (9 / 10 : ℝ) * ε) (20 * c_star)
  have hev_Lle : ∀ᶠ n : ℕ in atTop,
      2 * c_star ≤ (Real.logb 2 (n : ℝ)) ^ ε :=
    eventually_le_logb_rpow hε (2 * c_star)
  have hev_M : ∀ᶠ n : ℕ in atTop,
      400 * (Real.logb 2 (n : ℝ)) ^ (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
    eventually_mul_logb_rpow_le_rpow 2 zero_lt_one 400
  have hev_D : ∀ᶠ n : ℕ in atTop,
      2 * (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    eventually_mul_logb_rpow_le_rpow ((1 / 10 : ℝ) * ε) (by norm_num) 2
  have hev_Dge : ∀ᶠ n : ℕ in atTop,
      1 ≤ (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) :=
    eventually_le_logb_rpow (by positivity) 1
  filter_upwards [hev_rel, hev_Lle, hev_M, hev_D, hev_Dge, eventually_ge_atTop (2 ^ 20)] with
      n hrel hLle hM hD hDge hn20
  intro L D π hπ_cyc
  have hM' : 400 * (Real.logb 2 (n : ℝ)) ^ (2 : ℕ) ≤ (n : ℝ) := by
    simpa [Real.rpow_two, Real.rpow_one] using hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hL_le_real : (L : ℝ) ≤ c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε :=
    Nat.floor_le (by positivity)
  have hD_le_real : (D : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) :=
    Nat.floor_le (by positivity)
  have hL1_le_n : (L : ℝ) + 1 ≤ (n : ℝ) := by
    have hL_half : (L : ℝ) ≤ (n : ℝ) / 2 := by
      have hdiv : c_star / (Real.logb 2 (n : ℝ)) ^ ε ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog2_pos ε) (by norm_num)]
        linarith
      calc (L : ℝ) ≤ (c_star / (Real.logb 2 (n : ℝ)) ^ ε) * (n : ℝ) := by
            linarith [show c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε =
              (c_star / (Real.logb 2 (n : ℝ)) ^ ε) * (n : ℝ) by ring]
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv hn_pos.le
        _ = (n : ℝ) / 2 := by ring
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hLD_le : ((L * D : ℕ) : ℝ) ≤ (n : ℝ) / 20 := by
    push_cast
    have hsplit : (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) / (Real.logb 2 (n : ℝ)) ^ ε =
        1 / (Real.logb 2 (n : ℝ)) ^ ((9 / 10 : ℝ) * ε) := by
      rw [← Real.rpow_sub hlog2_pos, one_div ((Real.logb 2 (n : ℝ)) ^ ((9 / 10 : ℝ) * ε)),
        ← Real.rpow_neg hlog2_pos.le]
      congr 1; ring
    have h910_pos : 0 < (Real.logb 2 (n : ℝ)) ^ ((9 / 10 : ℝ) * ε) :=
      Real.rpow_pos_of_pos hlog2_pos _
    calc (L : ℝ) * (D : ℝ)
        ≤ (c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε) *
            (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) :=
          mul_le_mul hL_le_real hD_le_real (Nat.cast_nonneg _) (by positivity)
      _ = (c_star * ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) /
            (Real.logb 2 (n : ℝ)) ^ ε)) * (n : ℝ) := by ring
      _ = (c_star / (Real.logb 2 (n : ℝ)) ^ ((9 / 10 : ℝ) * ε)) * (n : ℝ) := by
          rw [hsplit]; ring
      _ ≤ (1 / 20 : ℝ) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
          rw [div_le_div_iff₀ h910_pos (by norm_num)]
          linarith only [hrel]
      _ = (n : ℝ) / 20 := by ring
  let Rset : Finset (Fin L → Fin L → Bool) :=
    Finset.univ.filter fun R ↦ ∀ a : Fin L, #{b : Fin L | R a b = true} ≤ D
  let Uset : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun U : Finset (Fin n) ↦ 10 * U.card < n
  have hsub : badValidPairs L D π ⊆
      Rset.biUnion fun R ↦ Uset.biUnion fun U ↦
        (Finset.univ.filter fun c : Fin n → Fin L ↦
            ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true).image
          fun c ↦ (c, R) := by
    rintro ⟨c, R⟩ hp
    rw [mem_badValidPairs] at hp
    let U : Finset (Fin n) := Finset.univ.filter fun v ↦
      c (π v) ≠ c v ∧ R (c v) (c (π v)) = false
    refine mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨mem_univ _, hp.1.2.1⟩,
      mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hp.2⟩,
        mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, fun v hv ↦ ?_⟩, rfl⟩⟩⟩
    simp only [U, mem_filter, mem_univ, true_and, not_and, Bool.not_eq_false] at hv
    by_cases hEq : c (π v) = c v
    · exact Or.inl hEq
    · exact Or.inr (hv hEq)
  have hnat_bound :
      (badValidPairs L D π).card ≤
        ((L + 1) ^ (L * D)) * (2 ^ n) * (L ^ (permCycleCount π + n / 10) * (D + 1) ^ n) := by
    have hUcard : Uset.card ≤ 2 ^ n := by
      calc Uset.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
        _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    have hinner : ∀ R ∈ Rset, ∀ U ∈ Uset,
        ((Finset.univ.filter fun c : Fin n → Fin L ↦
            ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true).image
          fun c ↦ (c, R)).card ≤
          L ^ (permCycleCount π + n / 10) * (D + 1) ^ n := by
      intro R hR U hU
      have hU_le : U.card ≤ n / 10 := by
        have := (mem_filter.mp hU).2; omega
      have hcnt := card_colorings_given_R_U_le π R (mem_filter.mp hR).2 U
      by_cases hL0 : L = 0
      · have : IsEmpty (Fin n → Fin L) := ⟨fun f ↦ by have := (f ⟨0, by omega⟩).2; omega⟩
        have hempty : (Finset.univ.filter fun c : Fin n → Fin L ↦
            ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true) = ∅ :=
          Finset.eq_empty_of_isEmpty _
        rw [hempty, image_empty, card_empty]; exact Nat.zero_le _
      · calc _ ≤ _ := card_image_le.trans hcnt
          _ ≤ L ^ (permCycleCount π + n / 10) * (D + 1) ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hL0)
              (Nat.add_le_add_left hU_le _))
    calc _ ≤ (Rset.biUnion fun R ↦ Uset.biUnion fun U ↦ _).card := card_le_card hsub
      _ ≤ ∑ R ∈ Rset, (Uset.biUnion fun U ↦ _).card := card_biUnion_le
      _ ≤ ∑ R ∈ Rset, ∑ U ∈ Uset,
            ((Finset.univ.filter fun c : Fin n → Fin L ↦
              ∀ v : Fin n, v ∉ U → c (π v) = c v ∨ R (c v) (c (π v)) = true).image
              fun c ↦ (c, R)).card := sum_le_sum fun _ _ ↦ card_biUnion_le
      _ ≤ ∑ _R ∈ Rset, ∑ _U ∈ Uset, (L ^ (permCycleCount π + n / 10) * (D + 1) ^ n) :=
          sum_le_sum fun R hR ↦ sum_le_sum fun U hU ↦ hinner R hR U hU
      _ = Rset.card * Uset.card * (L ^ (permCycleCount π + n / 10) * (D + 1) ^ n) := by
          simp [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ((L + 1) ^ (L * D)) * (2 ^ n) * (L ^ (permCycleCount π + n / 10) * (D + 1) ^ n) := by
          have hR_le : Rset.card ≤ (L + 1) ^ (L * D) := card_relations_le L D
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hR_le hUcard)
  have hcast :
      ((badValidPairs L D π).card : ℝ) ≤
        ((L : ℝ) + 1) ^ (L * D) * (2 : ℝ) ^ n *
          ((L : ℝ) ^ (permCycleCount π + n / 10) * ((D : ℝ) + 1) ^ n) := by
    exact_mod_cast hnat_bound
  have hb1 : ((L : ℝ) + 1) ^ (L * D) ≤ (n : ℝ) ^ ((n : ℝ) / 20) := by
    calc ((L : ℝ) + 1) ^ (L * D)
        ≤ (n : ℝ) ^ (L * D) := pow_le_pow_left₀ (by positivity) hL1_le_n _
      _ = (n : ℝ) ^ ((L * D : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (n : ℝ) ^ ((n : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hn1 hLD_le
  have hb2 : (2 : ℝ) ^ n ≤ (n : ℝ) ^ ((n : ℝ) / 20) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      have h20 : (2 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn20
      calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity)
            · simpa [Real.rpow_natCast] using h20
            · norm_num
    calc (2 : ℝ) ^ n ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h2le n
      _ = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ ((n : ℝ) / 20) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hb3 : (L : ℝ) ^ (permCycleCount π + n / 10) ≤ (n : ℝ) ^ ((n : ℝ) / 40 + (n : ℝ) / 10) := by
    have hcyc_le : (permCycleCount π : ℝ) ≤ (n : ℝ) / 40 := by linarith only [hπ_cyc, hM']
    have hdiv_le : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
      have : (n / 10) * 10 ≤ n := Nat.div_mul_le_self n 10
      have hR : ((n / 10 : ℕ) : ℝ) * 10 ≤ (n : ℝ) := by exact_mod_cast this
      linarith only [hR]
    calc (L : ℝ) ^ (permCycleCount π + n / 10)
        ≤ (n : ℝ) ^ (permCycleCount π + n / 10) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hL1_le_n]) _
      _ = (n : ℝ) ^ (((permCycleCount π + n / 10 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (n : ℝ) ^ ((n : ℝ) / 40 + (n : ℝ) / 10) := by
          apply Real.rpow_le_rpow_of_exponent_le hn1
          push_cast; exact add_le_add hcyc_le hdiv_le
  have hb4 : ((D : ℝ) + 1) ^ n ≤ (n : ℝ) ^ ((n : ℝ) / 40) := by
    have hD1 : (D : ℝ) + 1 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by linarith
    calc ((D : ℝ) + 1) ^ n
        ≤ ((n : ℝ) ^ (1 / 40 : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hD1 n
      _ = ((n : ℝ) ^ (1 / 40 : ℝ)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ ((n : ℝ) / 40) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  calc ((badValidPairs L D π).card : ℝ)
      ≤ ((L : ℝ) + 1) ^ (L * D) * (2 : ℝ) ^ n *
          ((L : ℝ) ^ (permCycleCount π + n / 10) * ((D : ℝ) + 1) ^ n) := hcast
    _ ≤ (n : ℝ) ^ ((n : ℝ) / 20) * (n : ℝ) ^ ((n : ℝ) / 20) *
          ((n : ℝ) ^ ((n : ℝ) / 40 + (n : ℝ) / 10) * (n : ℝ) ^ ((n : ℝ) / 40)) := by
        gcongr
    _ = (n : ℝ) ^ ((n : ℝ) / 20 + (n : ℝ) / 20 + ((n : ℝ) / 40 + (n : ℝ) / 10 + (n : ℝ) / 40)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    _ = (n : ℝ) ^ ((n : ℝ) / 4) := by congr 1; ring

/-- **Claim 3.8 (`clm: number of partition`, `main.tex` line 472)**: verbatim specialization to any
Hamiltonian cycle (a single-cycle permutation `π : Perm (Fin n)` with `permCycleCount π = 1`). -/
theorem card_bad_pairs_of_hamiltonianCycle {ε c_star : ℝ} (hε : 0 < ε) (hc : 0 < c_star) :
    ∀ᶠ n : ℕ in atTop,
      let L := Nat.floor (c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε)
      let D := Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε))
      ∀ π : Equiv.Perm (Fin n), permCycleCount π = 1 →
        ((badValidPairs L D π).card : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
  filter_upwards [card_bad_pairs_of_cycleCount_le hε hc, eventually_ge_atTop 2] with n hn h2
  intro L D π h1
  apply hn π
  rw [h1, Nat.cast_one]
  have hlog : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h2)
  nlinarith


end ValidPairsAndLemma37

end Papers.arxiv_2401_09585
