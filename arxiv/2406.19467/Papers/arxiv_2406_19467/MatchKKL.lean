module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.TribesThreshold
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Exactly Balanced Circuits Matching KKL (`thm:match-kkl`)

Formalizes Theorem 5 (`thm:match-kkl`, `AL_june26.tex:279-283`, `1075-1097`, `arXiv:2406.19467`):
for infinitely many `n`, a fully computable depth-`4` unbounded-fan-in circuit
`kklBalancedCircuit w : Circuit Unbounded.signature (kklN w + kklN w) 1` with exact expectation
`𝔼[C] = 1 / 2` under the uniform distribution and every single-bit influence at most
`112 · ln (2 · kklN w) / (2 · kklN w)`.
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Probability
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Exact Zero-Count and Single-Bit Influence of Read-Once Padded Tribes -/

/-- Exact zero-input count for `paddedTribesCircuit v' w' N hvw`:
`#{y | C(y) = false} = (2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w')`. -/
theorem card_paddedTribesCircuit_false {v' w' N : ℕ} (hv' : 1 ≤ v') (hw' : 1 ≤ w')
    (hvw : v' * w' ≤ N) :
    #(Finset.univ.filter fun y : Fin N → Bool =>
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) =
      (2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w') := by
  have h0 := card_tribesZero_prefix hw' hvw (fun _ => false) 0 (Nat.zero_le N)
  simp only [tribesStateAt_zero, Nat.not_lt_zero, false_implies, implies_true, true_and] at h0
  rw [h0, countTribesZeroExt_zero_eq hv' hw']

/-- Exact true-input count for `paddedTribesCircuit v' w' N hvw`:
`#{y | C(y) = true} = 2 ^ N - (2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w')`. -/
theorem card_paddedTribesCircuit_true {v' w' N : ℕ} (hv' : 1 ≤ v') (hw' : 1 ≤ w')
    (hvw : v' * w' ≤ N) :
    #(Finset.univ.filter fun y : Fin N → Bool =>
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = true) =
      2 ^ N - (2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w') := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Bool)))
    (p := fun y => (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false)
  have hnot :
      (Finset.univ.filter fun y : Fin N → Bool =>
          ¬(paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) =
        Finset.univ.filter fun y : Fin N → Bool =>
          (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = true := by
    ext y; simp only [mem_filter, mem_univ, true_and]
    cases (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 <;> simp
  rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_paddedTribesCircuit_false hv' hw' hvw] at hadd
  omega

/-- Exact expectation of `paddedTribesCircuit v' w' N hvw` under the uniform distribution:
`𝔼[C] = 1 - (1 - 2 ^ (-w')) ^ v'`. -/
theorem expect_paddedTribesCircuit_false {v' w' N : ℕ} (hv' : 1 ≤ v') (hw' : 1 ≤ w')
    (hvw : v' * w' ≤ N) :
    (𝔼 y : Fin N → Bool,
        if (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false
          then (1 : ℝ) else 0) =
      (1 - (1 / 2 : ℝ) ^ w') ^ v' := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_paddedTribesCircuit_false hv' hw' hvw]
  have h1le : (1 : ℕ) ≤ 2 ^ w' := Nat.one_le_pow w' 2 (by norm_num)
  have hsplit : (2 : ℝ) ^ N = ((2 : ℝ) ^ w') ^ v' * (2 : ℝ) ^ (N - v' * w') := by
    rw [← pow_mul, mul_comm w' v', ← pow_add, Nat.add_sub_cancel' hvw]
  have h2w : (0 : ℝ) < (2 : ℝ) ^ w' := by positivity
  have h2rem : (0 : ℝ) < (2 : ℝ) ^ (N - v' * w') := by positivity
  have hcast : (((2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w') : ℕ) : ℝ) =
      ((2 : ℝ) ^ w' - 1) ^ v' * (2 : ℝ) ^ (N - v' * w') := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le]
    push_cast; rfl
  have hsub : 1 - (1 / 2 : ℝ) ^ w' = ((2 : ℝ) ^ w' - 1) / (2 : ℝ) ^ w' := by
    rw [one_div, inv_pow]; field_simp [h2w.ne']
  rw [hcast, hsub, div_pow, show ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N by push_cast; rfl, hsplit]
  field_simp [h2w.ne', h2rem.ne']

/-- Single-bit influence bound for read-once padded Tribes `paddedTribesCircuit v' w' N hvw`:
for every bit `i : Fin N`, `I_{ {i} }(C) ≤ (1 - 2 ^ (-w')) ^ (v' - 1) · 2 ^ (-(w' - 1))`. -/
theorem coalitionInfluence_paddedTribesCircuit_singleton_le {v' w' N : ℕ}
    (hv' : 1 ≤ v') (hw' : 1 ≤ w') (hvw : v' * w' ≤ N) (i : Fin N) :
    coalitionInfluence (uniformOfFintype (Fin N → Bool)) {i}
        (fun y => (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0) ≤
      (1 - (1 / 2 : ℝ) ^ w') ^ (v' - 1) * (1 / 2 : ℝ) ^ (w' - 1) := by
  let f : (Fin N → Bool) → Bool :=
    fun y => (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0
  have h1le_r : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ w' :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  by_cases hi : i.val < v' * w'
  · -- Coordinate `i` lies in tribe `j₀ = i / w'` at position `k₀ = i % w'`
    let j₀ : Fin v' := ⟨i.val / w', (Nat.div_lt_iff_lt_mul hw').mpr hi⟩
    let k₀ : Fin w' := ⟨i.val % w', Nat.mod_lt i.val hw'⟩
    have hi_eq : j₀.val * w' + k₀.val = i.val := by
      dsimp only [j₀, k₀]; rw [mul_comm]; exact Nat.div_add_mod i.val w'
    -- Equivalence splitting `Fin N → Bool` into `v'` tribes of `w'` bits and `N - v' * w'` pad bits
    let splitE : (Fin N → Bool) ≃ (Fin v' → Fin w' → Bool) × (Fin (N - v' * w') → Bool) :=
      { toFun := fun y =>
          (fun j k => y ⟨j.val * w' + k.val, by
            have hj : j.val + 1 ≤ v' := j.isLt
            have hk : k.val < w' := k.isLt
            nlinarith⟩,
           fun r => y ⟨v' * w' + r.val, by omega⟩)
        invFun := fun p a =>
          if h : a.val < v' * w' then
            p.1 ⟨a.val / w', (Nat.div_lt_iff_lt_mul hw').mpr h⟩ ⟨a.val % w', Nat.mod_lt a.val hw'⟩
          else
            p.2 ⟨a.val - v' * w', by omega⟩
        left_inv := fun y => by
          funext a
          dsimp only
          split_ifs with h
          · congr 1; ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod a.val w'
          · congr 1; ext; dsimp only; omega
        right_inv := fun ⟨g, pad⟩ => Prod.ext
          (funext fun j => funext fun k => by
            have hlt : j.val * w' + k.val < v' * w' := by
              have hj : j.val + 1 ≤ v' := j.isLt
              have hk : k.val < w' := k.isLt
              nlinarith
            simp only [hlt, ↓reduceDIte]
            have hdiv : (j.val * w' + k.val) / w' = j.val := by
              rw [mul_comm, Nat.mul_add_div hw', Nat.div_eq_of_lt k.isLt, add_zero]
            have hmod : (j.val * w' + k.val) % w' = k.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
            congr 1 <;> ext <;> assumption)
          (funext fun r => by
            have hnot : ¬(v' * w' + r.val < v' * w') := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; ext; dsimp only; omega) }
    -- Necessary condition for `IsUndetermined {i} f y`
    have hnec : ∀ y : Fin N → Bool, IsUndetermined {i} f y →
        (∀ j : Fin v', j ≠ j₀ → ¬∀ k : Fin w', (splitE y).1 j k = true) ∧
        (∀ k : Fin w', k ≠ k₀ → (splitE y).1 j₀ k = true) := by
      intro y ⟨x0, x1, hx0, hx1, hne⟩
      have hne_idx : ∀ (j : Fin v') (k : Fin w'),
          (j ≠ j₀ ∨ k ≠ k₀) → (⟨j.val * w' + k.val, by
            have hj : j.val + 1 ≤ v' := j.isLt
            have hk : k.val < w' := k.isLt
            nlinarith⟩ : Fin N) ≠ i := by
        intro j k hjk hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        rw [← hi_eq] at hval
        have hdiv : (j.val * w' + k.val) / w' = j.val := by
          rw [mul_comm, Nat.mul_add_div hw', Nat.div_eq_of_lt k.isLt, add_zero]
        have hdiv0 : (j₀.val * w' + k₀.val) / w' = j₀.val := by
          rw [mul_comm, Nat.mul_add_div hw', Nat.div_eq_of_lt k₀.isLt, add_zero]
        have hmod : (j.val * w' + k.val) % w' = k.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        have hmod0 : (j₀.val * w' + k₀.val) % w' = k₀.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k₀.isLt]
        rcases hjk with hj | hk
        · exact hj (Fin.ext (by rw [← hdiv, hval, hdiv0]))
        · exact hk (Fin.ext (by rw [← hmod, hval, hmod0]))
      constructor
      · intro j hj hall
        apply hne
        have htrue : ∀ z : Fin N → Bool, (∀ a ∉ ({i} : Finset (Fin N)), z a = y a) →
            f z = true := fun z hz => by
          simp only [f, eval_paddedTribesCircuit, decide_eq_true_eq]
          refine ⟨j, fun k => ?_⟩
          rw [hz _ (Finset.notMem_singleton.mpr (hne_idx j k (Or.inl hj)))]
          exact hall k
        rw [htrue x0 hx0, htrue x1 hx1]
      · intro k hk
        by_contra hfalse
        have hfalse' : y ⟨j₀.val * w' + k.val, by
            have hj : j₀.val + 1 ≤ v' := j₀.isLt
            have hkl : k.val < w' := k.isLt
            nlinarith⟩ = false := by
          cases h : y ⟨j₀.val * w' + k.val, _⟩ <;> simp_all [splitE]
        apply hne
        have hsame : ∀ z : Fin N → Bool, (∀ a ∉ ({i} : Finset (Fin N)), z a = y a) →
            f z = f y := fun z hz => by
          simp only [f, eval_paddedTribesCircuit]
          congr 1
          refine propext (exists_congr fun j => ?_)
          by_cases hjj : j = j₀
          · subst hjj
            have hnot_z : ¬∀ k' : Fin w', z ⟨j₀.val * w' + k'.val, _⟩ = true := fun h => by
              have h1 := h k
              have hhz := hz ⟨j₀.val * w' + k.val, by
                  have hj : j₀.val + 1 ≤ v' := j₀.isLt
                  have hkl : k.val < w' := k.isLt
                  nlinarith⟩ (Finset.notMem_singleton.mpr (hne_idx j₀ k (Or.inr hk)))
              have h1' : z ⟨j₀.val * w' + k.val, by
                  have hj : j₀.val + 1 ≤ v' := j₀.isLt
                  have hkl : k.val < w' := k.isLt
                  nlinarith⟩ = true := by convert h1 using 2
              rw [hhz, hfalse'] at h1'
              exact absurd h1' (by decide)
            have hnot_y : ¬∀ k' : Fin w', y ⟨j₀.val * w' + k'.val, _⟩ = true := fun h => by
              have h1 := h k
              have h1' : y ⟨j₀.val * w' + k.val, by
                  have hj : j₀.val + 1 ≤ v' := j₀.isLt
                  have hkl : k.val < w' := k.isLt
                  nlinarith⟩ = true := by convert h1 using 2
              rw [hfalse'] at h1'
              exact absurd h1' (by decide)
            exact ⟨fun h => absurd h hnot_z, fun h => absurd h hnot_y⟩
          · refine forall_congr' fun k' => ?_
            rw [hz _ (Finset.notMem_singleton.mpr (hne_idx j k' (Or.inl hjj)))]
        rw [hsame x0 hx0, hsame x1 hx1]
    -- Count the upper-bound product set via `Fintype.piFinset`
    let A : Fin v' → Finset (Fin w' → Bool) := fun j =>
      if j = j₀ then
        Finset.univ.filter fun g : Fin w' → Bool => ∀ k : Fin w', k ≠ k₀ → g k = true
      else
        Finset.univ.filter fun g : Fin w' → Bool => ¬∀ k : Fin w', g k = true
    have hA_j0 : #(A j₀) = 2 := by
      have heq : A j₀ = {Function.update (fun _ : Fin w' => true) k₀ false, fun _ => true} := by
        ext g
        simp only [A, ↓reduceIte, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hg
          cases hgk : g k₀
          · left; funext k
            by_cases hk : k = k₀
            · subst hk; simp [hgk]
            · simp [Function.update_of_ne hk, hg k hk]
          · right; funext k
            by_cases hk : k = k₀
            · subst hk; exact hgk
            · exact hg k hk
        · rintro (rfl | rfl) k hk
          · simp [Function.update_of_ne hk]
          · rfl
      rw [heq, Finset.card_pair]
      intro hEq
      have h0 := congrFun hEq k₀
      simp at h0
    have hA_ne : ∀ j : Fin v', j ≠ j₀ → #(A j) = 2 ^ w' - 1 := by
      intro j hj
      have heq : A j = Finset.univ.erase (fun _ : Fin w' => true) := by
        ext g
        simp only [A, hj, ↓reduceIte, mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact ⟨fun h hEq => h fun k => congrFun hEq k, fun h hall => h (funext hall)⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hprod_A : ∏ j : Fin v', #(A j) = 2 * (2 ^ w' - 1) ^ (v' - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => #(A j)) (Finset.mem_univ j₀), hA_j0]
      congr 1
      have hcongr : ∏ j ∈ Finset.univ.erase j₀, #(A j) =
          ∏ _j ∈ Finset.univ.erase j₀, (2 ^ w' - 1) :=
        Finset.prod_congr rfl fun j hj => hA_ne j (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin]
    have hcard_le :
        #(Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y) ≤
          2 * (2 ^ w' - 1) ^ (v' - 1) * 2 ^ (N - v' * w') := by
      have hsub : (Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y).image splitE ⊆
          (Fintype.piFinset A) ×ˢ (Finset.univ : Finset (Fin (N - v' * w') → Bool)) := by
        intro p hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hother, hcur⟩ := hnec y (Finset.mem_filter.mp hy).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Finset.mem_univ _⟩
        dsimp only [A]
        split_ifs with hjj
        · subst hjj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother j hjj⟩
      calc #(Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y)
          = #((Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y).image splitE) :=
            (Finset.card_image_of_injective _ splitE.injective).symm
        _ ≤ #((Fintype.piFinset A) ×ˢ (Finset.univ : Finset (Fin (N - v' * w') → Bool))) :=
            Finset.card_le_card hsub
        _ = 2 * (2 ^ w' - 1) ^ (v' - 1) * 2 ^ (N - v' * w') := by
            rw [Finset.card_product, Fintype.card_piFinset, hprod_A, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    change ∑ y, (uniformOfFintype _ y).toReal * (if IsUndetermined {i} f y then (1 : ℝ) else 0) ≤ _
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, Fintype.expect_eq_sum_div_card,
      Finset.sum_boole, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcard_r : (#(Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y) : ℝ) ≤
        2 * ((2 : ℝ) ^ w' - 1) ^ (v' - 1) * (2 : ℝ) ^ (N - v' * w') := by
      have h1le : (1 : ℕ) ≤ 2 ^ w' := Nat.one_le_pow w' 2 (by norm_num)
      have hcast : ((2 * (2 ^ w' - 1) ^ (v' - 1) * 2 ^ (N - v' * w') : ℕ) : ℝ) =
          2 * ((2 : ℝ) ^ w' - 1) ^ (v' - 1) * (2 : ℝ) ^ (N - v' * w') := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le]; push_cast; rfl
      rw [← hcast]
      exact_mod_cast hcard_le
    have hsplit : ((2 ^ N : ℕ) : ℝ) =
        ((2 : ℝ) ^ w') ^ (v' - 1) * (2 : ℝ) ^ w' * (2 : ℝ) ^ (N - v' * w') := by
      have hN_eq : w' * (v' - 1) + w' + (N - v' * w') = N := by
        have h1 : w' * (v' - 1) + w' = v' * w' := by
          rw [mul_comm, ← Nat.succ_mul, show (v' - 1).succ = v' by omega]
        omega
      push_cast
      rw [← pow_mul, ← pow_add, ← pow_add, hN_eq]
    have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w' := by positivity
    have h2rem_pos : (0 : ℝ) < (2 : ℝ) ^ (N - v' * w') := by positivity
    have hsub : 1 - (1 / 2 : ℝ) ^ w' = ((2 : ℝ) ^ w' - 1) / (2 : ℝ) ^ w' := by
      rw [one_div, inv_pow]; field_simp [h2w_pos.ne']
    have hpow_w1 : (2 : ℝ) / (2 : ℝ) ^ w' = (1 / 2 : ℝ) ^ (w' - 1) := by
      have h2w : (2 : ℝ) ^ w' = 2 * (2 : ℝ) ^ (w' - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw', pow_succ']
      rw [h2w, one_div, inv_pow]
      have hne : (2 : ℝ) ^ (w' - 1) ≠ 0 := by positivity
      field_simp [hne]
    calc (#(Finset.univ.filter fun y : Fin N → Bool => IsUndetermined {i} f y) : ℝ) /
            ((2 ^ N : ℕ) : ℝ)
        ≤ (2 * ((2 : ℝ) ^ w' - 1) ^ (v' - 1) * (2 : ℝ) ^ (N - v' * w')) / ((2 ^ N : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = (((2 : ℝ) ^ w' - 1) / (2 : ℝ) ^ w') ^ (v' - 1) * ((2 : ℝ) / (2 : ℝ) ^ w') := by
          rw [hsplit, div_pow]; field_simp [h2w_pos.ne', h2rem_pos.ne']
      _ = (1 - (1 / 2 : ℝ) ^ w') ^ (v' - 1) * (1 / 2 : ℝ) ^ (w' - 1) := by rw [hsub, hpow_w1]
  · -- Coordinate `i` is a padding bit (`i.val ≥ v' * w'`): influence is `0`
    have hzero : coalitionInfluence (uniformOfFintype (Fin N → Bool)) {i} f = 0 := by
      change ∑ y,
          (uniformOfFintype _ y).toReal * (if IsUndetermined {i} f y then (1 : ℝ) else 0) = 0
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : ¬IsUndetermined {i} f y := by
        rintro ⟨x0, x1, hx0, hx1, hne⟩
        apply hne
        simp only [f, eval_paddedTribesCircuit]
        congr 1
        refine propext (exists_congr fun j => forall_congr' fun k => ?_)
        have hlt : j.val * w' + k.val < v' * w' := by
          have hj : j.val + 1 ≤ v' := j.isLt
          have hk : k.val < w' := k.isLt
          nlinarith
        have hne_i : (⟨j.val * w' + k.val, by omega⟩ : Fin N) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [hx0 _ (Finset.notMem_singleton.mpr hne_i), hx1 _ (Finset.notMem_singleton.mpr hne_i)]
      rw [ite_eq_right hnot, mul_zero]
    rw [hzero]
    positivity

/-! ### Computable Parameter Selection and Explicit Balancing Circuit for Theorem 5 -/

/-- Bounded computable search returning the smallest `v ∈ [lo, lo + fuel]` satisfying `P v`, or
`lo + fuel` if none exists. -/
private def findFirstBounded (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | lo, 0 => lo
  | lo, fuel + 1 => if P lo then lo else findFirstBounded P (lo + 1) fuel

private theorem findFirstBounded_spec (P : ℕ → Bool) :
    ∀ (fuel lo : ℕ), (∃ v, lo ≤ v ∧ v ≤ lo + fuel ∧ P v = true) →
      let v := findFirstBounded P lo fuel
      lo ≤ v ∧ v ≤ lo + fuel ∧ P v = true ∧ ∀ k, lo ≤ k → k < v → P k = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo ⟨v, hlo, hhi, hPv⟩
    have hv : v = lo := by omega
    subst hv
    unfold findFirstBounded
    exact ⟨le_rfl, by omega, hPv, fun k hk1 hk2 => by omega⟩
  | succ fuel ih =>
    intro lo ⟨v, hlo, hhi, hPv⟩
    unfold findFirstBounded
    cases hPlo : P lo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv_gt : lo + 1 ≤ v := by
        rcases eq_or_lt_of_le hlo with rfl | hlt
        · rw [hPlo] at hPv; exact absurd hPv (by decide)
        · omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 1) ⟨v, hv_gt, by omega, hPv⟩
      refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact hPlo
      · exact h4 k (by omega) hk2
    · simp only [↓reduceIte]
      exact ⟨le_rfl, by omega, hPlo, fun k hk1 hk2 => by omega⟩

/-- Computable number of tribes `v₁` for `C₁`: smallest `v ≥ 1` with `2 · (2^w - 1)^v ≤ (2^w)^v`. -/
def kklV1 (w : ℕ) : ℕ :=
  findFirstBounded (fun v => decide (2 * (2 ^ w - 1) ^ v ≤ (2 ^ w) ^ v)) 1 (2 ^ w)

/-- Computable width `w₂ = w - ⌊log₂ w⌋` for the auxiliary Tribes circuit `C₂`. -/
def kklW2 (w : ℕ) : ℕ :=
  w - Nat.log 2 w

/-- Computable number of tribes `v₂` for `C₂`: smallest `v ≥ 1` with
`2^(w - 2) · (2^(w₂) - 1)^v ≤ (2^(w₂))^v`. -/
def kklV2 (w : ℕ) : ℕ :=
  let w₂ := kklW2 w
  findFirstBounded (fun v => decide (2 ^ (w - 2) * (2 ^ w₂ - 1) ^ v ≤ (2 ^ w₂) ^ v)) 1
    (w * 2 ^ w₂)

/-- Computable block size `N = max (v₁ · w) (v₂ · w₂)` (total circuit input length is `2 · N`). -/
def kklN (w : ℕ) : ℕ :=
  max (kklV1 w * w) (kklV2 w * kklW2 w)

/-- Computable `C₁` for Theorem 5 (`paddedTribesCircuit (kklV1 w) w (kklN w)`). -/
def kklC1 (w : ℕ) : Circuit Unbounded.signature (kklN w) 1 :=
  paddedTribesCircuit (kklV1 w) w (kklN w) (le_max_left _ _)

/-- Computable `C₂` for Theorem 5 (`paddedTribesCircuit (kklV2 w) (kklW2 w) (kklN w)`). -/
def kklC2 (w : ℕ) : Circuit Unbounded.signature (kklN w) 1 :=
  paddedTribesCircuit (kklV2 w) (kklW2 w) (kklN w) (le_max_right _ _)

/-- Computable quotient `q` and remainder `r` for balancing `kklC1 w` and `kklC2 w`. -/
def kklQR (w : ℕ) : ℕ × ℕ :=
  let N := kklN w
  let v₁ := kklV1 w
  let v₂ := kklV2 w
  let w₂ := kklW2 w
  let a := 2 ^ N - (2 ^ w - 1) ^ v₁ * 2 ^ (N - v₁ * w)
  let b := (2 ^ w₂ - 1) ^ v₂ * 2 ^ (N - v₂ * w₂)
  let b1 := 2 ^ N - b
  let Ntarget := 2 ^ (2 * N - 1) - a * b1
  (Ntarget / b, Ntarget % b)

/-- Fully computable depth-`4` explicit balanced circuit `kklBalancedCircuit w` on `kklN w + kklN w`
bits for Theorem 5 (`thm:match-kkl`). -/
def kklBalancedCircuit (w : ℕ) : Circuit Unbounded.signature (kklN w + kklN w) 1 :=
  let qr := kklQR w
  let m := findTribesThreshold (kklV2 w) (kklW2 w) (kklN w) qr.2
  alBalancedCircuit (kklC1 w) (kklC2 w) qr.1 m

private theorem kklV1_spec {w : ℕ} (hw : 2 ≤ w) :
    2 ^ (w - 1) ≤ kklV1 w ∧ kklV1 w ≤ 2 ^ w ∧
      (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w ≤ 1 / 2 ∧
      1 / 2 - (1 / 2 : ℝ) ^ (w + 1) < (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w := by
  have hex : ∃ v, 1 ≤ v ∧ v ≤ 1 + 2 ^ w ∧
      decide (2 * (2 ^ w - 1) ^ v ≤ (2 ^ w) ^ v) = true := by
    refine ⟨2 ^ w, Nat.one_le_pow w 2 (by norm_num), by omega, decide_eq_true ?_⟩
    have h1le : (1 : ℕ) ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
    have hreal : (2 : ℝ) * ((2 : ℝ) ^ w - 1) ^ (2 ^ w) ≤ ((2 : ℝ) ^ w) ^ (2 ^ w) := by
      have hdiv : (1 - (1 / 2 : ℝ) ^ w) ^ (2 ^ w) ≤ 1 / 2 := by
        have h1 : 1 - (1 / 2 : ℝ) ^ w ≤ Real.exp (-((1 / 2 : ℝ) ^ w)) := by
          linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ w))]
        have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ w :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        calc (1 - (1 / 2 : ℝ) ^ w) ^ (2 ^ w)
            ≤ (Real.exp (-((1 / 2 : ℝ) ^ w))) ^ (2 ^ w) := pow_le_pow_left₀ hnn h1 _
          _ = Real.exp (-1) := by
              rw [← Real.exp_nat_mul]; congr 1
              have hne : (2 : ℝ) ^ w ≠ 0 := by positivity
              rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
              field_simp [hne]
          _ ≤ 1 / 2 := by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
              linarith [Real.exp_one_gt_d9]
      have h2w : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      have hsub : 1 - (1 / 2 : ℝ) ^ w = ((2 : ℝ) ^ w - 1) / (2 : ℝ) ^ w := by
        rw [one_div, inv_pow]; field_simp [h2w.ne']
      rw [hsub, div_pow, div_le_iff₀ (pow_pos h2w _)] at hdiv
      linarith
    have hcast : ((2 * (2 ^ w - 1) ^ (2 ^ w) : ℕ) : ℝ) ≤ (((2 ^ w) ^ (2 ^ w) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le]; push_cast; exact hreal
    exact_mod_cast hcast
  obtain ⟨hv1_lo, _, hv1_ok, hv1_min⟩ := findFirstBounded_spec _ (2 ^ w) 1 hex
  change 1 ≤ kklV1 w at hv1_lo
  change ∀ k, 1 ≤ k → k < kklV1 w → decide (2 * (2 ^ w - 1) ^ k ≤ (2 ^ w) ^ k) = false at hv1_min
  have h1le : (1 : ℕ) ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hsub : 1 - (1 / 2 : ℝ) ^ w = ((2 : ℝ) ^ w - 1) / (2 : ℝ) ^ w := by
    rw [one_div, inv_pow]; field_simp [h2w_pos.ne']
  have hv1_le_pow : kklV1 w ≤ 2 ^ w := by
    by_contra hgt
    have hlt : 2 ^ w < kklV1 w := by omega
    have hfalse := hv1_min (2 ^ w) (Nat.one_le_pow w 2 (by norm_num)) hlt
    obtain ⟨v, _, _, hv_ok⟩ := hex
    -- `2 ^ w` actually satisfies the predicate!
    have hok2 : decide (2 * (2 ^ w - 1) ^ (2 ^ w) ≤ (2 ^ w) ^ (2 ^ w)) = true := by
      -- Re-extract from `hex`? Simpler: repeat the 1-line proof or check directly
      exact decide_eq_true (by
        have hreal : (2 : ℝ) * ((2 : ℝ) ^ w - 1) ^ (2 ^ w) ≤ ((2 : ℝ) ^ w) ^ (2 ^ w) := by
          have hdiv : (1 - (1 / 2 : ℝ) ^ w) ^ (2 ^ w) ≤ 1 / 2 := by
            have h1 : 1 - (1 / 2 : ℝ) ^ w ≤ Real.exp (-((1 / 2 : ℝ) ^ w)) := by
              linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ w))]
            have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ w :=
              sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
            calc (1 - (1 / 2 : ℝ) ^ w) ^ (2 ^ w)
                ≤ (Real.exp (-((1 / 2 : ℝ) ^ w))) ^ (2 ^ w) := pow_le_pow_left₀ hnn h1 _
              _ = Real.exp (-1) := by
                  rw [← Real.exp_nat_mul]; congr 1
                  have hne : (2 : ℝ) ^ w ≠ 0 := by positivity
                  rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hne]
              _ ≤ 1 / 2 := by
                  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                  linarith [Real.exp_one_gt_d9]
          rw [hsub, div_pow, div_le_iff₀ (pow_pos h2w_pos _)] at hdiv; linarith
        have hcast : ((2 * (2 ^ w - 1) ^ (2 ^ w) : ℕ) : ℝ) ≤ (((2 ^ w) ^ (2 ^ w) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le]; push_cast; exact hreal
        exact_mod_cast hcast)
    rw [hok2] at hfalse; exact absurd hfalse (by decide)
  have hp_le : (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w ≤ 1 / 2 := by
    have hnat : 2 * (2 ^ w - 1) ^ kklV1 w ≤ (2 ^ w) ^ kklV1 w := of_decide_eq_true hv1_ok
    have hreal : (2 : ℝ) * ((2 : ℝ) ^ w - 1) ^ kklV1 w ≤ ((2 : ℝ) ^ w) ^ kklV1 w := by
      have hcast : ((2 * (2 ^ w - 1) ^ kklV1 w : ℕ) : ℝ) ≤ (((2 ^ w) ^ kklV1 w : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le] at hcast
      push_cast at hcast; exact hcast
    rw [hsub, div_pow, div_le_iff₀ (pow_pos h2w_pos _)]; linarith
  have hv1_ge : 2 ^ (w - 1) ≤ kklV1 w := by
    have hbern : 1 - (kklV1 w : ℝ) * (1 / 2 : ℝ) ^ w ≤ (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w := by
      have h := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ w)) (by
        have : (1 / 2 : ℝ) ^ w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (kklV1 w)
      simpa only [← sub_eq_add_neg, mul_neg] using h
    have h1 : (1 / 2 : ℝ) ≤ (kklV1 w : ℝ) * (1 / 2 : ℝ) ^ w := by linarith
    have h2 : (2 : ℝ) ^ (w - 1) ≤ (kklV1 w : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) w)
      have hcancel : (1 / 2 : ℝ) ^ w * (2 : ℝ) ^ w = 1 := by
        rw [← mul_pow]; norm_num
      have hl : (1 / 2 : ℝ) * (2 : ℝ) ^ w = (2 : ℝ) ^ (w - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ w), pow_succ']
        ring
      rw [mul_assoc, hcancel, mul_one, hl] at hmul
      exact hmul
    exact_mod_cast h2
  have hv1_ge2 : 2 ≤ kklV1 w := by
    have : 2 ≤ 2 ^ (w - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp_gt : 1 / 2 - (1 / 2 : ℝ) ^ (w + 1) < (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w := by
    have hprev_false := hv1_min (kklV1 w - 1) (by omega) (by omega)
    have hprev_gt : (2 ^ w) ^ (kklV1 w - 1) < 2 * (2 ^ w - 1) ^ (kklV1 w - 1) := by
      have hnot : ¬(2 * (2 ^ w - 1) ^ (kklV1 w - 1) ≤ (2 ^ w) ^ (kklV1 w - 1)) :=
        of_decide_eq_false hprev_false
      omega
    have hprev_real : (1 / 2 : ℝ) < (1 - (1 / 2 : ℝ) ^ w) ^ (kklV1 w - 1) := by
      have hcast : (((2 ^ w) ^ (kklV1 w - 1) : ℕ) : ℝ) <
          ((2 * (2 ^ w - 1) ^ (kklV1 w - 1) : ℕ) : ℝ) := by exact_mod_cast hprev_gt
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      rw [hsub, div_pow, lt_div_iff₀ (pow_pos h2w_pos _)]; linarith
    have hstep : (1 - (1 / 2 : ℝ) ^ w) ^ kklV1 w =
        (1 - (1 / 2 : ℝ) ^ w) * (1 - (1 / 2 : ℝ) ^ w) ^ (kklV1 w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hv1_lo, pow_succ']
    have h1m_pos : 0 < 1 - (1 / 2 : ℝ) ^ w := by
      have : (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at this; linarith
    rw [hstep]
    have hmul := mul_lt_mul_of_pos_left hprev_real h1m_pos
    rw [pow_succ']
    linarith
  exact ⟨hv1_ge, hv1_le_pow, hp_le, hp_gt⟩

private theorem kklW2_spec {w : ℕ} (hw : 20 ≤ w) :
    2 ≤ kklW2 w ∧ kklW2 w ≤ w ∧ 2 ^ kklW2 w * w < 2 * 2 ^ w := by
  have hlog_lt : Nat.log 2 w + 2 ≤ w := by
    have h2 : w < 2 ^ (w - 2) := by
      have hgen : ∀ k : ℕ, 5 ≤ k → k + 2 < 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ihm => rw [pow_succ']; omega
      have := hgen (w - 2) (by omega)
      omega
    have hlt := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega : w ≠ 0)).mpr h2
    omega
  refine ⟨by unfold kklW2; omega, Nat.sub_le _ _, ?_⟩
  have hlt_pow : w < 2 ^ (Nat.log 2 w + 1) := Nat.lt_pow_succ_log_self (by norm_num) w
  calc 2 ^ kklW2 w * w < 2 ^ kklW2 w * 2 ^ (Nat.log 2 w + 1) :=
        Nat.mul_lt_mul_of_pos_left hlt_pow (by positivity)
    _ = 2 ^ (kklW2 w + (Nat.log 2 w + 1)) := (pow_add 2 _ _).symm
    _ = 2 ^ (w + 1) := by unfold kklW2; congr 1; omega
    _ = 2 * 2 ^ w := by rw [pow_succ']

private theorem kklV2_spec {w : ℕ} (hw : 20 ≤ w) :
    1 ≤ kklV2 w ∧ kklV2 w ≤ w * 2 ^ kklW2 w ∧
      (1 - (1 / 2 : ℝ) ^ kklW2 w) ^ kklV2 w ≤ 4 * (1 / 2 : ℝ) ^ w ∧
      2 * (1 / 2 : ℝ) ^ w < (1 - (1 / 2 : ℝ) ^ kklW2 w) ^ kklV2 w := by
  set w₂ := kklW2 w
  obtain ⟨hw2_ge2, hw2_le, _⟩ := kklW2_spec hw
  have h1le : (1 : ℕ) ≤ 2 ^ w₂ := Nat.one_le_pow w₂ 2 (by norm_num)
  have h2w2_pos : (0 : ℝ) < (2 : ℝ) ^ w₂ := by positivity
  have hsub : 1 - (1 / 2 : ℝ) ^ w₂ = ((2 : ℝ) ^ w₂ - 1) / (2 : ℝ) ^ w₂ := by
    rw [one_div, inv_pow]; field_simp [h2w2_pos.ne']
  have hok_max : decide (2 ^ (w - 2) * (2 ^ w₂ - 1) ^ (w * 2 ^ w₂) ≤ (2 ^ w₂) ^ (w * 2 ^ w₂)) =
      true := by
    refine decide_eq_true ?_
    have hdiv : (1 - (1 / 2 : ℝ) ^ w₂) ^ (w * 2 ^ w₂) ≤ 4 * (1 / 2 : ℝ) ^ w := by
      have h1 : 1 - (1 / 2 : ℝ) ^ w₂ ≤ Real.exp (-((1 / 2 : ℝ) ^ w₂)) := by
        linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ w₂))]
      have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ w₂ :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have he2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      calc (1 - (1 / 2 : ℝ) ^ w₂) ^ (w * 2 ^ w₂)
          ≤ (Real.exp (-((1 / 2 : ℝ) ^ w₂))) ^ (w * 2 ^ w₂) := pow_le_pow_left₀ hnn h1 _
        _ = Real.exp (-(w : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1
            have hne : (2 : ℝ) ^ w₂ ≠ 0 := by positivity
            rw [one_div, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hne]
        _ = (Real.exp (-1)) ^ w := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_left₀ (Real.exp_pos _).le he2 w
        _ ≤ 4 * (1 / 2 : ℝ) ^ w := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) w]
    have hpow_w2 : (2 : ℝ) ^ (w - 2) * (4 * (1 / 2 : ℝ) ^ w) = 1 := by
      have h2w : (2 : ℝ) ^ w = 4 * (2 : ℝ) ^ (w - 2) := by
        have : w = (w - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]; norm_num
        ring
      have hne : (2 : ℝ) ^ (w - 2) ≠ 0 := by positivity
      rw [one_div, inv_pow, h2w]; field_simp [hne]
    have hreal : (2 : ℝ) ^ (w - 2) * ((2 : ℝ) ^ w₂ - 1) ^ (w * 2 ^ w₂) ≤
        ((2 : ℝ) ^ w₂) ^ (w * 2 ^ w₂) := by
      rw [hsub, div_pow, div_le_iff₀ (pow_pos h2w2_pos _)] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (w - 2))
      rw [← mul_assoc, hpow_w2, one_mul] at hmul
      exact hmul
    have hcast : ((2 ^ (w - 2) * (2 ^ w₂ - 1) ^ (w * 2 ^ w₂) : ℕ) : ℝ) ≤
        (((2 ^ w₂) ^ (w * 2 ^ w₂) : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat, Nat.cast_one]
      exact hreal
    exact_mod_cast hcast
  have hex : ∃ v, 1 ≤ v ∧ v ≤ 1 + w * 2 ^ w₂ ∧
      decide (2 ^ (w - 2) * (2 ^ w₂ - 1) ^ v ≤ (2 ^ w₂) ^ v) = true :=
    ⟨w * 2 ^ w₂, Nat.mul_pos (by omega) (Nat.one_le_pow w₂ 2 (by norm_num)), by omega, hok_max⟩
  obtain ⟨hv2_lo, _, hv2_ok, hv2_min⟩ := findFirstBounded_spec _ (w * 2 ^ w₂) 1 hex
  change 1 ≤ kklV2 w at hv2_lo
  change ∀ k, 1 ≤ k → k < kklV2 w →
    decide (2 ^ (w - 2) * (2 ^ w₂ - 1) ^ k ≤ (2 ^ w₂) ^ k) = false at hv2_min
  have hv2_le : kklV2 w ≤ w * 2 ^ w₂ := by
    by_contra hgt
    have hfalse := hv2_min (w * 2 ^ w₂) (Nat.mul_pos (by omega) (by positivity)) (by omega)
    rw [hok_max] at hfalse; exact absurd hfalse (by decide)
  have hpow_w2 : (2 : ℝ) ^ (w - 2) * (4 * (1 / 2 : ℝ) ^ w) = 1 := by
    have h2w : (2 : ℝ) ^ w = 4 * (2 : ℝ) ^ (w - 2) := by
      have : w = (w - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
      ring
    have hne : (2 : ℝ) ^ (w - 2) ≠ 0 := by positivity
    rw [one_div, inv_pow, h2w]; field_simp [hne]
  have hp_le : (1 - (1 / 2 : ℝ) ^ w₂) ^ kklV2 w ≤ 4 * (1 / 2 : ℝ) ^ w := by
    have hnat : 2 ^ (w - 2) * (2 ^ w₂ - 1) ^ kklV2 w ≤ (2 ^ w₂) ^ kklV2 w :=
      of_decide_eq_true hv2_ok
    have hreal : (2 : ℝ) ^ (w - 2) * ((2 : ℝ) ^ w₂ - 1) ^ kklV2 w ≤ ((2 : ℝ) ^ w₂) ^ kklV2 w := by
      have hcast : ((2 ^ (w - 2) * (2 ^ w₂ - 1) ^ kklV2 w : ℕ) : ℝ) ≤
          (((2 ^ w₂) ^ kklV2 w : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      exact hcast
    rw [hsub, div_pow, div_le_iff₀ (pow_pos h2w2_pos _)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (w - 2) := by positivity
    have hmul : (2 : ℝ) ^ (w - 2) * ((2 : ℝ) ^ w₂ - 1) ^ kklV2 w ≤
        (2 : ℝ) ^ (w - 2) * (4 * (1 / 2 : ℝ) ^ w * ((2 : ℝ) ^ w₂) ^ kklV2 w) := by
      rw [← mul_assoc, hpow_w2, one_mul]; exact hreal
    exact le_of_mul_le_mul_left hmul hpos
  have hv2_ge2 : 2 ≤ kklV2 w := by
    by_contra hlt
    have hv2_eq1 : kklV2 w = 1 := by omega
    rw [hv2_eq1, pow_one] at hp_le
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ w₂ := by
      have : (1 / 2 : ℝ) ^ w₂ ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at this; linarith
    have hsmall : 4 * (1 / 2 : ℝ) ^ w ≤ 4 * (1 / 2 : ℝ) ^ 20 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw) (by norm_num)
    norm_num at hsmall; linarith
  have hp_gt : 2 * (1 / 2 : ℝ) ^ w < (1 - (1 / 2 : ℝ) ^ w₂) ^ kklV2 w := by
    have hprev_false := hv2_min (kklV2 w - 1) (by omega) (by omega)
    have hprev_gt : (2 ^ w₂) ^ (kklV2 w - 1) < 2 ^ (w - 2) * (2 ^ w₂ - 1) ^ (kklV2 w - 1) := by
      have hnot : ¬(2 ^ (w - 2) * (2 ^ w₂ - 1) ^ (kklV2 w - 1) ≤ (2 ^ w₂) ^ (kklV2 w - 1)) :=
        of_decide_eq_false hprev_false
      omega
    have hprev_real : 4 * (1 / 2 : ℝ) ^ w < (1 - (1 / 2 : ℝ) ^ w₂) ^ (kklV2 w - 1) := by
      have hcast : (((2 ^ w₂) ^ (kklV2 w - 1) : ℕ) : ℝ) <
          ((2 ^ (w - 2) * (2 ^ w₂ - 1) ^ (kklV2 w - 1) : ℕ) : ℝ) := by exact_mod_cast hprev_gt
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      rw [hsub, div_pow ((2 : ℝ) ^ w₂ - 1), lt_div_iff₀ (pow_pos h2w2_pos _)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (w - 2) := by positivity
      have hmul : (2 : ℝ) ^ (w - 2) * (4 * (1 / 2 : ℝ) ^ w * ((2 : ℝ) ^ w₂) ^ (kklV2 w - 1)) <
          (2 : ℝ) ^ (w - 2) * ((2 : ℝ) ^ w₂ - 1) ^ (kklV2 w - 1) := by
        rw [← mul_assoc, hpow_w2, one_mul]; exact hcast
      exact lt_of_mul_lt_mul_left hmul hpos.le
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ w₂ := by
      have : (1 / 2 : ℝ) ^ w₂ ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at this; linarith
    have hstep : (1 - (1 / 2 : ℝ) ^ w₂) ^ kklV2 w =
        (1 - (1 / 2 : ℝ) ^ w₂) * (1 - (1 / 2 : ℝ) ^ w₂) ^ (kklV2 w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hv2_lo, pow_succ']
    rw [hstep]
    calc 2 * (1 / 2 : ℝ) ^ w = (1 / 2 : ℝ) * (4 * (1 / 2 : ℝ) ^ w) := by ring
      _ < (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ w₂) ^ (kklV2 w - 1) :=
          mul_lt_mul_of_pos_left hprev_real (by norm_num)
      _ ≤ (1 - (1 / 2 : ℝ) ^ w₂) * (1 - (1 / 2 : ℝ) ^ w₂) ^ (kklV2 w - 1) :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
  exact ⟨hv2_lo, hv2_le, hp_le, hp_gt⟩

/-- **Theorem 5 (`thm:match-kkl`, `AL_june26.tex:279-283`, `1075-1097`)** (explicit computable
parametric family): for every `w ≥ 20`, letting `N = kklN w` and `n = N + N`, the computable
unbounded-fan-in circuit `C = kklBalancedCircuit w` satisfies:
1. `w · 2 ^ w ≤ n` (so `n → ∞` as `w → ∞`);
2. `C.depthWith Unbounded.andOrCost ≤ 4`;
3. exact uniform balance `𝔼[C] = 1 / 2`;
4. for every single-bit coalition `{i}`, `I_{ {i} }(C) ≤ 112 · ln n / n`. -/
theorem thm_match_kkl_explicit {w : ℕ} (hw : 20 ≤ w) :
    let N := kklN w
    let n := N + N
    let C := kklBalancedCircuit w
    w * 2 ^ w ≤ n ∧
    C.depthWith Unbounded.andOrCost ≤ 4 ∧
    (𝔼 xy : Fin n → Bool,
        if C.eval Unbounded.interpretation xy 0 = true then (1 : ℝ) else 0) = 1 / 2 ∧
    ∀ i : Fin n,
      coalitionInfluence (uniformOfFintype (Fin n → Bool)) {i}
          (fun xy => C.eval Unbounded.interpretation xy 0) ≤
        112 * Real.log (n : ℝ) / (n : ℝ) := by
  intro N n C
  obtain ⟨hv1_ge, hv1_le, hp1_le, hp1_gt⟩ := kklV1_spec (by omega : 2 ≤ w)
  obtain ⟨hw2_ge2, hw2_le, h2w2_lt⟩ := kklW2_spec hw
  obtain ⟨hv2_lo, hv2_le, hp2_le, hp2_gt⟩ := kklV2_spec hw
  have hv1_pos : 1 ≤ kklV1 w := by
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ 2 (by norm_num); omega
  have hN_lo : w * 2 ^ (w - 1) ≤ N := by
    calc w * 2 ^ (w - 1) = 2 ^ (w - 1) * w := Nat.mul_comm _ _
      _ ≤ kklV1 w * w := Nat.mul_le_mul_right w hv1_ge
      _ ≤ N := le_max_left _ _
  have hN_hi : N ≤ 2 * w * 2 ^ w := by
    refine max_le ?_ ?_
    · calc kklV1 w * w ≤ 2 ^ w * w := Nat.mul_le_mul_right w hv1_le
        _ ≤ 2 * w * 2 ^ w := by nlinarith
    · calc kklV2 w * kklW2 w ≤ (w * 2 ^ kklW2 w) * w := Nat.mul_le_mul hv2_le hw2_le
        _ = (2 ^ kklW2 w * w) * w := by ring
        _ ≤ (2 * 2 ^ w) * w := Nat.mul_le_mul_right w h2w2_lt.le
        _ = 2 * w * 2 ^ w := by ring
  have hn_lo : w * 2 ^ w ≤ n := by
    have h2 : 2 * 2 ^ (w - 1) = 2 ^ w := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ w)]
    dsimp only [n]; nlinarith
  have hn_hi : n ≤ 4 * w * 2 ^ w := by
    calc n = N + N := rfl
      _ ≤ 2 * w * 2 ^ w + 2 * w * 2 ^ w := Nat.add_le_add hN_hi hN_hi
      _ = 4 * w * 2 ^ w := by ring
  have hN_ge1 : 1 ≤ N := by
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  -- Verify `q < 2 ^ N` and `r < b` so `alBalancedCircuit` and `findTribesThreshold_spec` fire!
  set v₁ := kklV1 w
  set v₂ := kklV2 w
  set w₂ := kklW2 w
  set a : ℕ := 2 ^ N - (2 ^ w - 1) ^ v₁ * 2 ^ (N - v₁ * w)
  set b : ℕ := (2 ^ w₂ - 1) ^ v₂ * 2 ^ (N - v₂ * w₂)
  set b1 : ℕ := 2 ^ N - b
  have ha_card : #(Finset.univ.filter fun x : Fin N → Bool =>
      (kklC1 w).eval Unbounded.interpretation x 0 = true) = a :=
    card_paddedTribesCircuit_true hv1_pos (by omega) (le_max_left _ _)
  have hb_card : #(Finset.univ.filter fun y : Fin N → Bool =>
      (kklC2 w).eval Unbounded.interpretation y 0 = false) = b :=
    card_paddedTribesCircuit_false hv2_lo (by omega) (le_max_right _ _)
  have hb1_card : #(Finset.univ.filter fun y : Fin N → Bool =>
      (kklC2 w).eval Unbounded.interpretation y 0 = true) = b1 :=
    card_paddedTribesCircuit_true hv2_lo (by omega) (le_max_right _ _)
  have hN2_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have ha_real : (a : ℝ) / (2 : ℝ) ^ N = 1 - (1 - (1 / 2 : ℝ) ^ w) ^ v₁ := by
    have hadd :
        (𝔼 x : Fin N → Bool,
          if (kklC1 w).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) +
        (𝔼 x : Fin N → Bool,
          if (kklC1 w).eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_add_distrib]
      have h1 : ∀ x : Fin N → Bool,
          (if (kklC1 w).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) +
          (if (kklC1 w).eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = 1 :=
        fun x => by cases (kklC1 w).eval Unbounded.interpretation x 0 <;> simp
      simp [h1]
    have ht : (𝔼 x : Fin N → Bool,
        if (kklC1 w).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) =
        (a : ℝ) / (2 : ℝ) ^ N := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, ha_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    have hf := expect_paddedTribesCircuit_false hv1_pos (by omega : 1 ≤ w)
      (le_max_left (v₁ * w) (v₂ * w₂))
    change (𝔼 x : Fin N → Bool,
        if (kklC1 w).eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = _ at hf
    linarith
  have hb_real : (b : ℝ) / (2 : ℝ) ^ N = (1 - (1 / 2 : ℝ) ^ w₂) ^ v₂ := by
    have hf := expect_paddedTribesCircuit_false hv2_lo (by omega : 1 ≤ w₂)
      (le_max_right (v₁ * w) (v₂ * w₂))
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hf
    change ((#(Finset.univ.filter fun y : Fin N → Bool =>
        (kklC2 w).eval Unbounded.interpretation y 0 = false) : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ) = _ at hf
    rw [hb_card] at hf
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hf
  have hb_le : b ≤ 2 ^ N := by
    rw [← hb_card]
    calc #(Finset.univ.filter _) ≤ #(Finset.univ : Finset (Fin N → Bool)) :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ N := by simp
  have hb1_real : (b1 : ℝ) / (2 : ℝ) ^ N = 1 - (b : ℝ) / (2 : ℝ) ^ N := by
    have hcast : (b1 : ℝ) = (2 : ℝ) ^ N - (b : ℝ) := by
      dsimp only [b1]; rw [Nat.cast_sub hb_le]; push_cast; rfl
    rw [hcast]; field_simp [hN2_pos.ne']
  set δ : ℝ := (a : ℝ) / (2 : ℝ) ^ N - 1 / 2
  set μ : ℝ := (b : ℝ) / (2 : ℝ) ^ N
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; rw [ha_real]; linarith
  have hδ_lt : δ < (1 / 2 : ℝ) ^ (w + 1) := by dsimp only [δ]; rw [ha_real]; linarith
  have hμ_gt : 2 * (1 / 2 : ℝ) ^ w < μ := hb_real ▸ hp2_gt
  have hμ_le1 : μ ≤ 1 := by
    dsimp only [μ]; rw [div_le_one hN2_pos]; exact_mod_cast hb_le
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ_gt
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < (b : ℝ) := (div_pos_iff_of_pos_right hN2_pos).mp hμ_pos
    exact Nat.cast_pos.mp this
  have hhalf_eq : 2 ^ (2 * N - 1) * 2 = 2 ^ (N + N) := by
    rw [← pow_succ, show 2 * N - 1 + 1 = N + N by omega]
  have hhalf_r : (1 / 2 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) = (2 : ℝ) ^ (2 * N - 1) := by
    have hcast : ((2 ^ (2 * N - 1) : ℕ) : ℝ) * 2 = ((2 ^ (N + N) : ℕ) : ℝ) := by
      exact_mod_cast hhalf_eq
    push_cast at hcast; rw [← pow_add]; linarith
  have hlo_nat : a * b1 < 2 ^ (2 * N - 1) := by
    have h2δ_lt_μ : 2 * δ < μ := by rw [pow_succ'] at hδ_lt; linarith
    have hprod : (1 / 2 + δ) * (1 - μ) < 1 / 2 := by
      have : (1 / 2 + δ) * (1 - μ) - 1 / 2 = δ * (1 - μ) - μ / 2 := by ring
      have : δ * (1 - μ) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ_nn
      linarith
    have hrat : (a : ℝ) * (b1 : ℝ) / ((2 : ℝ) ^ N * (2 : ℝ) ^ N) = (1 / 2 + δ) * (1 - μ) := by
      have ha1 : (a : ℝ) / (2 : ℝ) ^ N = 1 / 2 + δ := by dsimp only [δ]; ring
      calc (a : ℝ) * (b1 : ℝ) / ((2 : ℝ) ^ N * (2 : ℝ) ^ N)
          = ((a : ℝ) / (2 : ℝ) ^ N) * ((b1 : ℝ) / (2 : ℝ) ^ N) := by ring
        _ = (1 / 2 + δ) * (1 - μ) := by rw [ha1, hb1_real]
    have hlt := (div_lt_iff₀ (mul_pos hN2_pos hN2_pos)).mp (hrat.trans_lt hprod)
    have hlt' : (a : ℝ) * (b1 : ℝ) < (2 : ℝ) ^ (2 * N - 1) := by linarith
    exact_mod_cast hlt'
  have hhi_nat : 2 ^ (2 * N - 1) < a * b1 + 2 ^ N * b := by
    have hprod : 1 / 2 < (1 / 2 + δ) * (1 - μ) + μ := by
      have : (1 / 2 + δ) * (1 - μ) + μ - 1 / 2 = μ / 2 + δ * (1 - μ) := by ring
      have : 0 ≤ δ * (1 - μ) := mul_nonneg hδ_nn (by linarith)
      linarith
    have hrat : ((a : ℝ) * (b1 : ℝ) + (2 : ℝ) ^ N * (b : ℝ)) / ((2 : ℝ) ^ N * (2 : ℝ) ^ N) =
        (1 / 2 + δ) * (1 - μ) + μ := by
      have ha1 : (a : ℝ) / (2 : ℝ) ^ N = 1 / 2 + δ := by dsimp only [δ]; ring
      calc ((a : ℝ) * (b1 : ℝ) + (2 : ℝ) ^ N * (b : ℝ)) / ((2 : ℝ) ^ N * (2 : ℝ) ^ N)
          = ((a : ℝ) / (2 : ℝ) ^ N) * ((b1 : ℝ) / (2 : ℝ) ^ N) + (b : ℝ) / (2 : ℝ) ^ N := by
            field_simp [hN2_pos.ne']
        _ = (1 / 2 + δ) * (1 - μ) + μ := by rw [ha1, hb1_real]
    have hlt := (lt_div_iff₀ (mul_pos hN2_pos hN2_pos)).mp (hprod.trans_eq hrat.symm)
    have hlt' : (2 : ℝ) ^ (2 * N - 1) < (a : ℝ) * (b1 : ℝ) + (2 : ℝ) ^ N * (b : ℝ) := by linarith
    exact_mod_cast hlt'
  set Ntarget : ℕ := 2 ^ (2 * N - 1) - a * b1
  set q : ℕ := (kklQR w).1
  set r : ℕ := (kklQR w).2
  have hq_eq : q = Ntarget / b := rfl
  have hr_eq : r = Ntarget % b := rfl
  have hNt_lt : Ntarget < 2 ^ N * b := by dsimp only [Ntarget]; omega
  have hq_lt : q < 2 ^ N := (Nat.div_lt_iff_lt_mul hb_pos).mpr hNt_lt
  have hr_lt : r < b := Nat.mod_lt Ntarget hb_pos
  have hr_lt_cnt : r < countTribesZeroExt v₂ w₂ N 0 false true := by
    rw [countTribesZeroExt_zero_eq hv2_lo (by omega)]; exact hr_lt
  obtain ⟨hm_lt, hm_cnt⟩ := findTribesThreshold_spec (by omega : 1 ≤ w₂)
    (le_max_right (v₁ * w) (v₂ * w₂)) hr_lt_cnt
  change findTribesThreshold v₂ w₂ N r < 2 ^ N at hm_lt
  change #(Finset.univ.filter fun y : Fin N → Bool =>
      (kklC2 w).eval Unbounded.interpretation y 0 = false ∧
      bitsToNat y < findTribesThreshold v₂ w₂ N r) = r at hm_cnt
  refine ⟨hn_lo, ?_, ?_, ?_⟩
  · -- Depth `≤ 4`
    exact depthWith_alBalancedCircuit_le (kklC1 w) (kklC2 w)
      (depthWith_paddedTribesCircuit_le _) (depthWith_paddedTribesCircuit_le _) _ _
  · -- Exact uniform balance `𝔼[C] = 1 / 2`
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    change ((#(Finset.univ.filter fun xy : Fin (N + N) → Bool =>
        (alBalancedCircuit (kklC1 w) (kklC2 w) q
          (findTribesThreshold v₂ w₂ N r)).eval Unbounded.interpretation xy 0 = true) : ℕ) : ℝ) /
        ((2 ^ (N + N) : ℕ) : ℝ) = 1 / 2
    rw [card_eval_alBalancedCircuit_eq hq_lt hm_lt, ha_card, hb1_card, hb_card, hm_cnt]
    have hdiv_mod : q * b + r = Ntarget := by rw [hq_eq, hr_eq, mul_comm]; exact Nat.div_add_mod _ _
    have htot : a * b1 + q * b + r = 2 ^ (2 * N - 1) := by omega
    rw [htot, ← hhalf_eq]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * N - 1) := by positivity
    field_simp [h2pos.ne']
  · -- Single-bit influence bound `I_{ {i} }(C) ≤ 112 · ln n / n`
    intro i
    have hbal := coalitionInfluence_alBalancedCircuit_le hq_lt hm_lt (kklC1 w) (kklC2 w) {i}
    dsimp only at hbal
    set Q₁ : Finset (Fin N) := Finset.univ.filter fun j => Fin.castAdd N j ∈ ({i} : Finset (Fin n))
    set Q₂ : Finset (Fin N) := Finset.univ.filter fun j => Fin.natAdd N j ∈ ({i} : Finset (Fin n))
    have hinf_empty : ∀ (g : (Fin N → Bool) → Bool),
        coalitionInfluence (uniformOfFintype (Fin N → Bool)) ∅ g = 0 := fun g => by
      change ∑ z, (uniformOfFintype _ z).toReal * (if IsUndetermined ∅ g z then (1 : ℝ) else 0) = 0
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnot : ¬IsUndetermined ∅ g z := by
        rintro ⟨x0, x1, hx0, hx1, hne⟩
        have h0 : x0 = z := funext fun a => hx0 a (Finset.notMem_empty a)
        have h1 : x1 = z := funext fun a => hx1 a (Finset.notMem_empty a)
        exact hne (by rw [h0, h1])
      rw [ite_eq_right hnot, mul_zero]
    have hQ1_le :
        coalitionInfluence (uniformOfFintype (Fin N → Bool)) Q₁
          (fun x => (kklC1 w).eval Unbounded.interpretation x 0) ≤ 2 * (1 / 2 : ℝ) ^ w := by
      rcases Finset.eq_empty_or_nonempty Q₁ with hQ1_e | ⟨j1, hj1⟩
      · rw [hQ1_e, hinf_empty]; positivity
      · have hQ1_eq : Q₁ = {j1} := by
          ext j; simp only [Q₁, mem_filter, mem_univ, true_and, mem_singleton] at hj1 ⊢
          constructor
          · intro h; exact Fin.castAdd_injective N N (h.trans hj1.symm)
          · rintro rfl; exact hj1
        rw [hQ1_eq]
        refine (coalitionInfluence_paddedTribesCircuit_singleton_le hv1_pos (by omega)
          (le_max_left _ _) j1).trans ?_
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
        have h1 : (1 - (1 / 2 : ℝ) ^ w) ^ (v₁ - 1) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
            (by linarith only [hpow_nn])
        have h2 : (1 / 2 : ℝ) ^ (w - 1) = 2 * (1 / 2 : ℝ) ^ w := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ w), pow_succ']
          ring
        rw [h2]
        nlinarith only [h1, hpow_nn]
    have hQ2_le :
        coalitionInfluence (uniformOfFintype (Fin N → Bool)) Q₂
          (fun y => (kklC2 w).eval Unbounded.interpretation y 0) ≤ 8 * (1 / 2 : ℝ) ^ w := by
      rcases Finset.eq_empty_or_nonempty Q₂ with hQ2_e | ⟨j2, hj2⟩
      · rw [hQ2_e, hinf_empty]; positivity
      · have hQ2_eq : Q₂ = {j2} := by
          ext j; simp only [Q₂, mem_filter, mem_univ, true_and, mem_singleton] at hj2 ⊢
          constructor
          · intro h; exact Fin.natAdd_injective N N (h.trans hj2.symm)
          · rintro rfl; exact hj2
        rw [hQ2_eq]
        refine (coalitionInfluence_paddedTribesCircuit_singleton_le hv2_lo (by omega)
          (le_max_right _ _) j2).trans ?_
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ w₂ := by
          have : (1 / 2 : ℝ) ^ w₂ ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          norm_num at this; linarith only [this]
        have hprev_le : (1 - (1 / 2 : ℝ) ^ w₂) ^ (v₂ - 1) ≤ 8 * (1 / 2 : ℝ) ^ w := by
          have hstep : (1 - (1 / 2 : ℝ) ^ w₂) ^ v₂ =
              (1 - (1 / 2 : ℝ) ^ w₂) * (1 - (1 / 2 : ℝ) ^ w₂) ^ (v₂ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hv2_lo, pow_succ']
          have h1 : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ w₂) ^ (v₂ - 1) ≤
              (1 - (1 / 2 : ℝ) ^ w₂) ^ v₂ := by
            rw [hstep]
            exact mul_le_mul_of_nonneg_right hhalf
              (pow_nonneg (by linarith only [hhalf]) _)
          linarith only [h1, hp2_le]
        have hpow_le1 : (1 / 2 : ℝ) ^ (w₂ - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (1 - (1 / 2 : ℝ) ^ w₂) ^ (v₂ - 1) * (1 / 2 : ℝ) ^ (w₂ - 1)
            ≤ (8 * (1 / 2 : ℝ) ^ w) * 1 :=
              mul_le_mul hprev_le hpow_le1 (by positivity) (by positivity)
          _ = 8 * (1 / 2 : ℝ) ^ w := mul_one _
    have hP2_le : (𝔼 y : Fin N → Bool,
        if (kklC2 w).eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0) ≤
        4 * (1 / 2 : ℝ) ^ w := by
      have hf := expect_paddedTribesCircuit_false hv2_lo (by omega : 1 ≤ w₂)
        (le_max_right (v₁ * w) (v₂ * w₂))
      change (𝔼 y : Fin N → Bool,
          if (kklC2 w).eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0) = _ at hf
      rw [hf]; exact hp2_le
    have htot14 : coalitionInfluence (uniformOfFintype (Fin n → Bool)) {i}
        (fun xy => C.eval Unbounded.interpretation xy 0) ≤ 14 * (1 / 2 : ℝ) ^ w := by
      have hbal' : coalitionInfluence (uniformOfFintype (Fin n → Bool)) {i}
          (fun xy => C.eval Unbounded.interpretation xy 0) ≤
          coalitionInfluence (uniformOfFintype (Fin N → Bool)) Q₁
            (fun x => (kklC1 w).eval Unbounded.interpretation x 0) +
          coalitionInfluence (uniformOfFintype (Fin N → Bool)) Q₂
            (fun y => (kklC2 w).eval Unbounded.interpretation y 0) +
          𝔼 y : Fin N → Bool,
            if (kklC2 w).eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0 := hbal
      linarith only [hbal', hQ1_le, hQ2_le, hP2_le]
    -- Convert `14 · 2^(-w)` to `≤ 112 · ln n / n` using `w · 2^w ≤ n ≤ 4 · w · 2^w`
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : (1 / 2 : ℝ) * (w : ℝ) ≤ Real.log (n : ℝ) := by
      have h2w_le_n : ((2 ^ w : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : 2 ^ w ≤ w * 2 ^ w := Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this.trans hn_lo
      have hlog := Real.log_le_log (by positivity) h2w_le_n
      simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      nlinarith only [hlog, hln2, hw_nn]
    have hinv_pow : (1 / 2 : ℝ) ^ w ≤ 4 * (w : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hn_r : (n : ℝ) ≤ 4 * (w : ℝ) * (2 : ℝ) ^ w := by exact_mod_cast hn_hi
      have hmul := mul_le_mul_of_nonneg_left hn_r (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) w)
      have hcancel : (1 / 2 : ℝ) ^ w * (4 * (w : ℝ) * (2 : ℝ) ^ w) = 4 * (w : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ w * (2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ w * (4 * (w : ℝ) * (2 : ℝ) ^ w)
            = 4 * (w : ℝ) * ((1 / 2 : ℝ) ^ w * (2 : ℝ) ^ w) := by ring
          _ = 4 * (w : ℝ) := by rw [h1, mul_one]
      linarith only [hmul, hcancel]
    calc coalitionInfluence (uniformOfFintype (Fin n → Bool)) {i}
            (fun xy => C.eval Unbounded.interpretation xy 0)
        ≤ 14 * (1 / 2 : ℝ) ^ w := htot14
      _ ≤ 14 * (4 * (w : ℝ) / (n : ℝ)) := by gcongr
      _ = 112 * ((1 / 2 : ℝ) * (w : ℝ)) / (n : ℝ) := by ring
      _ ≤ 112 * Real.log (n : ℝ) / (n : ℝ) := by gcongr

/-- **Theorem 5 (`thm:match-kkl`, `AL_june26.tex:279-283`)** (infinitely-many-`n` statement):
for every `M : ℕ`, there exist `n ≥ M` and a depth-`4` explicit unbounded-fan-in circuit
`C : Circuit Unbounded.signature n 1` with `𝔼[C] = 1 / 2` and `I_{Q}(C) ≤ 112 · ln n / n` for
every singleton coalition `Q` (`#Q = 1`). -/
theorem thm_match_kkl (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ ∃ C : Circuit Unbounded.signature n 1,
      C.depthWith Unbounded.andOrCost ≤ 4 ∧
      (𝔼 x : Fin n → Bool,
          if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) = 1 / 2 ∧
      ∀ Q : Finset (Fin n), #Q = 1 →
        coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q
          (fun x => C.eval Unbounded.interpretation x 0) ≤
          112 * Real.log (n : ℝ) / (n : ℝ) := by
  set w := max 20 M
  obtain ⟨hn_lo, hdepth, hbal, hinf⟩ := thm_match_kkl_explicit (w := w) (le_max_left 20 M)
  refine ⟨kklN w + kklN w, ?_, kklBalancedCircuit w, hdepth, hbal, ?_⟩
  · have h1 : M ≤ w := le_max_right 20 M
    have h2 : w ≤ w * 2 ^ w := Nat.le_mul_of_pos_right w (by positivity)
    exact (h1.trans h2).trans hn_lo
  · intro Q hQ
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hQ
    exact hinf i

end Papers.arxiv_2406_19467
