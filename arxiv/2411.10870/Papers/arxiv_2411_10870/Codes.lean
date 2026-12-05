module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.Extractors
public import Papers.arxiv_2411_10870.MatrixChernoff
public import Papers.arxiv_2411_10870.MatrixSamplers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to List-Decodable Codes and Headline Non-Vacuity Witnesses

This module proves Section 5.2 of `arXiv:2411.10870` (binary list-decodable codes from strong
averaging samplers) together with unconditional non-degenerate joint-hypothesis witnesses for all
headline theorems:

- `sampler_implies_codes_counterexample` and `sampler_implies_codes_strict`
  (`lem:sampler_implies_codes`): concrete counterexample (`n = 4, t = 4, δ = 1/4, ε = 1/4`) refuting
  the literal `≤ (1/2 - ε) t` radius bound, together with the sharp strict-radius repair
  `< (1/2 - ε) t`.
- `code_sampler` (`lem:code_sampler`) and `our_code` (`thm:our_code`, Main Theorem 7): binary
  `(1/2 - ε, 2^((1 - c) n))` list-decodable codes with rate `Ω(ε^(2 + α))`.
- `headline_samplers_nonvacuity` and `headline_applications_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witnesses for all headline theorems.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### List-Decodable Codes (`lem:sampler_implies_codes`, `lem:code_sampler`, `thm:our_code`) -/

/-- **Counterexample to the literal non-strict `≤ (1/2 - ε) t` radius of `lem:sampler_implies_codes`
(`main.tex:1427`)**: the identity map `samp : BitString 4 → Fin 4 → BitString 1` is a strong
`(1/4, 1/4)` averaging sampler over the binary domain, yet `5 > (1/4) * 2 ^ 4 = 4` codewords lie
within closed Hamming ball `≤ (1/2 - 1/4) * 4 = 1` of the all-zero word `0000`. -/
theorem sampler_implies_codes_counterexample :
    ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString 1) (δ ε : ℝ),
      1 ≤ n ∧ 1 ≤ t ∧ 0 < δ ∧ δ ≤ ε ∧ ε < 1 / 2 ∧
      IsStrongAveragingSampler samp δ ε ∧
      ¬ IsListDecodableCode samp (1 / 2 - ε) (δ * (2 : ℝ) ^ n) := by
  let samp : BitString 4 → Fin 4 → BitString 1 := fun x i _ => x i
  refine ⟨4, 4, samp, 1 / 4, 1 / 4, by omega, by omega, by norm_num, le_rfl, by norm_num, ?_, ?_⟩
  · -- Prove `IsStrongAveragingSampler samp (1 / 4) (1 / 4)`.
    intro f hf
    rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
    -- Let `a i = f i (fun _ => true) - f i (fun _ => false) ∈ [-1, 1]`.
    let a : Fin 4 → ℝ := fun i => f i (fun _ => true) - f i (fun _ => false)
    have ha (i : Fin 4) : |a i| ≤ 1 := by
      have h1 := hf i (fun _ => true)
      have h2 := hf i (fun _ => false)
      rw [abs_le]; constructor <;> dsimp only [a] <;> linarith
    -- For every `x : BitString 4`, `8 * avgReal (...) = ∑ i, (if x i then 1 else -1) * a i`.
    have havg (x : BitString 4) :
        avgReal (fun i : Fin 4 => f i (samp x i) - expectUniform (f i)) =
          (∑ i : Fin 4, (if x i then (1 : ℝ) else -1) * a i) / 8 := by
      have hdiff (i : Fin 4) :
          f i (samp x i) - expectUniform (f i) =
            ((if x i then (1 : ℝ) else -1) * a i) / 2 := by
        have hexp : expectUniform (f i) = (f i (fun _ => true) + f i (fun _ => false)) / 2 := by
          rw [expectUniform_eq_sum_div]
          have hsum : ∑ y : BitString 1, f i y = f i (fun _ => true) + f i (fun _ => false) := by
            let e : Bool ≃ BitString 1 :=
              { toFun := fun b _ => b
                invFun := fun y => y 0
                left_inv := fun _ => rfl
                right_inv := fun y => by funext j; fin_cases j; rfl }
            rw [← Equiv.sum_comp e, Fintype.sum_bool]; rfl
          rw [hsum]; norm_num
        rw [hexp]
        cases hx : x i <;> simp only [samp, hx, ↓reduceIte, Bool.false_eq_true, a] <;> ring
      rw [avgReal_eq_sum_div]
      simp_rw [hdiff, ← Finset.sum_div]
      norm_num; ring
    -- Flip signs to make `b i = |a i| ≥ 0` via the bijection `x ↦ (fun i => xor (x i) (a i < 0))`.
    let flip : BitString 4 ≃ BitString 4 :=
      { toFun := fun x i => if a i < 0 then !x i else x i
        invFun := fun x i => if a i < 0 then !x i else x i
        left_inv := fun x => by funext i; dsimp only; split_ifs <;> simp
        right_inv := fun x => by funext i; dsimp only; split_ifs <;> simp }
    let b : Fin 4 → ℝ := fun i => |a i|
    have hb0 (i : Fin 4) : 0 ≤ b i := abs_nonneg _
    have hb1 (i : Fin 4) : b i ≤ 1 := ha i
    -- Sort `b` by a permutation `σ : Equiv.Perm (Fin 4)` so `b (σ 0) ≤ b (σ 1) ≤ b (σ 2) ≤ b (σ
    -- 3)`.
    let σ : Equiv.Perm (Fin 4) := Tuple.sort b
    let c : Fin 4 → ℝ := b ∘ σ
    have hc_mono : Monotone c := Tuple.monotone_sort b
    have hc0 (i : Fin 4) : 0 ≤ c i := hb0 (σ i)
    have hc1 (i : Fin 4) : c i ≤ 1 := hb1 (σ i)
    let permBits : BitString 4 ≃ BitString 4 := Equiv.piCongrLeft' (fun _ => Bool) σ.symm
    let eAll : BitString 4 ≃ BitString 4 := flip.trans permBits
    have hcard_eq :
        #(univ.filter fun x : BitString 4 =>
            x ∈ {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ 1 / 4}ᶜ) =
          #(univ.filter fun y : BitString 4 =>
            2 < |∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i|) := by
      refine Finset.card_bij (fun x _ => eAll x) ?_ (fun _ _ _ _ h => eAll.injective h) ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
          havg] at hx ⊢
        have hsum_eq :
            ∑ i : Fin 4, (if eAll x i then (1 : ℝ) else -1) * c i =
              ∑ i : Fin 4, (if x i then (1 : ℝ) else -1) * a i := by
          trans ∑ i : Fin 4, (if flip x i then (1 : ℝ) else -1) * b i
          · rw [← Equiv.sum_comp σ (fun i => (if flip x i then (1 : ℝ) else -1) * b i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [eAll, permBits, c]
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hneg : a i < 0
            · simp only [flip, Equiv.coe_fn_mk, hneg, ↓reduceIte, b, abs_of_neg hneg]
              cases x i <;> simp
            · simp only [flip, Equiv.coe_fn_mk, hneg, ↓reduceIte, b, abs_of_nonneg (not_lt.mp hneg)]
        rw [hsum_eq]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hx
        linarith
      · intro y hy
        refine ⟨eAll.symm y, ?_, eAll.apply_symm_apply y⟩
        simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
          havg] at hy ⊢
        have hsum_eq :
            ∑ i : Fin 4, (if eAll.symm y i then (1 : ℝ) else -1) * a i =
              ∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i := by
          have hy_eq : y = eAll (eAll.symm y) := (eAll.apply_symm_apply y).symm
          conv_rhs => rw [hy_eq]
          symm
          trans ∑ i : Fin 4, (if flip (eAll.symm y) i then (1 : ℝ) else -1) * b i
          · rw [← Equiv.sum_comp σ (fun i => (if flip (eAll.symm y) i then (1 : ℝ) else -1) * b i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [eAll, permBits, c]
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hneg : a i < 0
            · simp only [flip, Equiv.coe_fn_mk, hneg, ↓reduceIte, b, abs_of_neg hneg]
              cases eAll.symm y i <;> simp
            · simp only [flip, Equiv.coe_fn_mk, hneg, ↓reduceIte, b, abs_of_nonneg (not_lt.mp hneg)]
        rw [hsum_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
    -- Every `y` with `2 < |∑ ± c i|` must lie in `{TTTT, FTTT, FFFF, TFFF}` (at most 4 elements!).
    let allowed : Finset (BitString 4) :=
      { ![true, true, true, true], ![false, true, true, true],
        ![false, false, false, false], ![true, false, false, false] }
    have hsub :
        (univ.filter fun y : BitString 4 =>
            2 < |∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i|) ⊆ allowed := by
      intro y hy
      have hgt : 2 < |∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i| := (mem_filter.mp hy).2
      rw [Fin.sum_univ_four] at hgt
      have h01 : c 0 ≤ c 1 := hc_mono (by decide : (0 : Fin 4) ≤ 1)
      have h12 : c 1 ≤ c 2 := hc_mono (by decide : (1 : Fin 4) ≤ 2)
      have h23 : c 2 ≤ c 3 := hc_mono (by decide : (2 : Fin 4) ≤ 3)
      have hc0_0 := hc0 0; have hc0_1 := hc0 1; have hc0_2 := hc0 2; have hc0_3 := hc0 3
      have hc1_0 := hc1 0; have hc1_1 := hc1 1; have hc1_2 := hc1 2; have hc1_3 := hc1 3
      have hy_vec : y = ![y 0, y 1, y 2, y 3] := by
        funext i; fin_cases i <;> rfl
      rw [hy_vec]
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3
      all_goals
        simp only [h0, h1, h2, h3, ↓reduceIte, Bool.false_eq_true] at hgt ⊢
        first
          | (dsimp only [allowed]; decide)
          | (exfalso; rw [lt_abs] at hgt; rcases hgt with hgt | hgt <;> linarith)
    have hcard_le4 : #(univ.filter fun y : BitString 4 =>
        2 < |∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i|) ≤ 4 := by
      have hcard_allowed : #allowed = 4 := by decide
      exact (Finset.card_le_card hsub).trans hcard_allowed.le
    rw [hcard_eq, div_le_iff₀ (by positivity)]
    have hreal : (#(univ.filter fun y : BitString 4 =>
        2 < |∑ i : Fin 4, (if y i then (1 : ℝ) else -1) * c i|) : ℝ) ≤ 4 := by
      exact_mod_cast hcard_le4
    linarith
  · -- Show `¬ IsListDecodableCode samp (1 / 2 - 1 / 4) ((1 / 4) * 2 ^ 4)` at `r = 0000`.
    intro hcode
    let r0 : Fin 4 → BitString 1 := fun _ _ => false
    have hr0 := hcode r0
    norm_num at hr0
    let ball : Finset (BitString 4) :=
      { ![false, false, false, false], ![true, false, false, false],
        ![false, true, false, false], ![false, false, true, false],
        ![false, false, false, true] }
    have hball_card : #ball = 5 := by decide
    have hball_sub :
        ball ⊆ univ.filter fun x : BitString 4 => hammingDist (samp x) r0 ≤ 1 := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      simp only [ball, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    have h5 : 5 ≤ #(univ.filter fun x : BitString 4 => hammingDist (samp x) r0 ≤ 1) := by
      rw [← hball_card]; exact Finset.card_le_card hball_sub
    omega

/-- **Sharp Strict-Radius Repair of `lem:sampler_implies_codes`**: any strong `(δ, ε)` averaging
sampler `samp : BitString n → Fin t → BitString 1` (`t ≥ 1`) over the binary domain is strictly
`(1 / 2 - ε, δ * 2 ^ n)` list-decodable (at most `δ * 2 ^ n` codewords strictly within Hamming
distance `< (1 / 2 - ε) * t` of any received word). -/
theorem sampler_implies_codes_strict {n t : ℕ} (ht : 1 ≤ t)
    {samp : BitString n → Fin t → BitString 1} {δ ε : ℝ}
    (hsamp : IsStrongAveragingSampler samp δ ε) :
    IsStrictListDecodableCode samp (1 / 2 - ε) (δ * (2 : ℝ) ^ n) := by
  intro r
  let f : Fin t → BitString 1 → ℝ := fun i y => if y = r i then 1 else 0
  have hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1 := fun i y => by
    dsimp only [f]; split_ifs <;> norm_num
  have hexp (i : Fin t) : expectUniform (f i) = 1 / 2 := by
    rw [expectUniform_eq_sum_div]
    let e : Bool ≃ BitString 1 :=
      { toFun := fun b _ => b
        invFun := fun y => y 0
        left_inv := fun _ => rfl
        right_inv := fun y => by funext j; fin_cases j; rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_bool]
    have hne : e true ≠ e false := fun h => by
      have := congrFun h 0; simp [e] at this
    have hr_cases : r i = e true ∨ r i = e false := by
      cases h : r i 0
      · exact Or.inr (by funext j; fin_cases j; exact h)
      · exact Or.inl (by funext j; fin_cases j; exact h)
    rcases hr_cases with hr | hr
    · simp [f, hr, hne.symm]
    · simp [f, hr, hne]
  have hbad := one_sub_le_uniformProb_iff.mp (hsamp f hf)
  rw [uniformProb_eq_card_div, div_le_iff₀ (by positivity)] at hbad
  have hsub :
      (univ.filter fun x : BitString n => (hammingDist (samp x) r : ℝ) < (1 / 2 - ε) * (t : ℝ)) ⊆
        univ.filter fun x : BitString n =>
          x ∈ {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε}ᶜ := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have hmatch :
        (∑ i : Fin t, f i (samp x i)) = (t : ℝ) - (hammingDist (samp x) r : ℝ) := by
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin t))) (fun i : Fin t => samp x i = r i)
      rw [Finset.card_univ, Fintype.card_fin] at hcomp
      have hhd : hammingDist (samp x) r = #(univ.filter fun i : Fin t => samp x i ≠ r i) := rfl
      have hsum_eq : (∑ i : Fin t, f i (samp x i)) =
          (#(univ.filter fun i : Fin t => samp x i = r i) : ℝ) := by
        simp [f, Finset.sum_boole]
      have hcast :
          (#(univ.filter fun i : Fin t => samp x i = r i) : ℝ) +
            (hammingDist (samp x) r : ℝ) = (t : ℝ) := by
        rw [hhd]; exact_mod_cast hcomp
      linarith
    have havg_eq :
        avgReal (fun i => f i (samp x i) - expectUniform (f i)) =
          1 / 2 - (hammingDist (samp x) r : ℝ) / (t : ℝ) := by
      simp_rw [hexp, avgReal_sub, avgReal_const (Nat.ne_of_gt ht)]
      rw [avgReal_eq_sum_div, hmatch, sub_div,
        div_self (by exact_mod_cast Nat.ne_of_gt ht : (t : ℝ) ≠ 0)]
      ring
    rw [havg_eq]
    have hlt : ε < 1 / 2 - (hammingDist (samp x) r : ℝ) / (t : ℝ) := by
      have h1 : (hammingDist (samp x) r : ℝ) / (t : ℝ) < 1 / 2 - ε :=
        (div_lt_iff₀ (by exact_mod_cast ht)).mpr hx
      linarith
    exact hlt.trans_le (le_abs_self _)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hbad

/-- **Binary Code Sampler (`lem:code_sampler`)**: for every constant `α > 0`, there exist constants
`C_r ≥ 2` and `C_t > 0` such that for all `0 < δ ≤ ε < 1`, there exists a strong `(δ, ε)`
averaging sampler for the binary domain `BitString 1` with
`t ≤ C_t * (1 / ε ^ (2 + α)) * max 1 (log₂(1 / δ))` samples and
`n ≤ C_r * max 1 (log₂(1 / δ))` random bits. -/
theorem code_sampler {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 2 ≤ C_r ∧ 0 < C_t ∧
      ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString 1),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (1 / ε ^ (2 + α)) * max 1 (Real.logb 2 (1 / δ)) ∧
          (n : ℝ) ≤ C_r * max 1 (Real.logb 2 (1 / δ)) ∧
          IsStrongAveragingSampler samp δ ε := by
  obtain ⟨Ct0, Cn0, hCt0, hCn0, hell⟩ := general_ell_wise_sampler (η := 1) zero_lt_one
  set C_r : ℝ := max 12 (14 * (1 + 1 / α) + 3 + Cn0)
  set C_t : ℝ := max (2 * Ct0) 4
  refine ⟨C_r, C_t, by linarith [le_max_left 12 (14 * (1 + 1 / α) + 3 + Cn0)], by positivity, ?_⟩
  intro δ ε hδ hδε hε1
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  set L : ℝ := max 1 (Real.logb 2 (1 / δ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : Real.logb 2 (1 / δ) ≤ L := le_max_right _ _
  set s : ℝ := max 2 (1 / ε ^ α)
  have hs2 : 2 ≤ s := le_max_left _ _
  by_cases hlt : s < 1 / δ
  · -- Main regime: `2 ≤ s < 1 / δ`, call `general_ell_wise_sampler` at `m = 1`!
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ :=
      hell (m := 1) le_rfl hδ hδε hε1 hs2 hlt
    have hlog_δ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
      exact hs2.trans hlt.le
    have hL_eq : L = Real.logb 2 (1 / δ) := max_eq_right hlog_δ_ge1
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · have hs_le : s ≤ 2 * (1 / ε ^ α) := by
        have h1 : 1 ≤ 1 / ε ^ α := by
          rw [show (1 : ℝ) / ε ^ α = (1 / ε) ^ α by
            rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]]
          exact Real.one_le_rpow ((one_le_div hε).mpr hε1.le) hα.le
        exact max_le (by linarith) (by linarith)
      have hdiv_eq : (1 / ε ^ α) / ε ^ 2 = 1 / ε ^ (2 + α) := by
        rw [Real.rpow_add hε, Real.rpow_two]; field_simp [hε.ne', (Real.rpow_pos_of_pos hε α).ne']
      have hct : 2 * Ct0 ≤ C_t := le_max_left _ _
      calc (t : ℝ) ≤ Ct0 * (s / ε ^ 2) * L := by rw [hL_eq]; exact ht_le
        _ ≤ Ct0 * ((2 * (1 / ε ^ α)) / ε ^ 2) * L := by gcongr
        _ = (2 * Ct0) * (1 / ε ^ (2 + α)) * L := by rw [mul_div_assoc, hdiv_eq]; ring
        _ ≤ C_t * (1 / ε ^ (2 + α)) * L := by gcongr
    · have hlog_s1 : 1 ≤ Real.logb 2 s := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hs2
      have hlog_s_α : α * Real.logb 2 (1 / ε) ≤ Real.logb 2 s := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
          (le_max_right 2 (1 / ε ^ α))
        have hrew : Real.logb 2 (1 / ε ^ α) = α * Real.logb 2 (1 / ε) := by
          rw [show (1 : ℝ) / ε ^ α = (1 / ε) ^ α by
            rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow],
            Real.logb, Real.logb, Real.log_rpow (by positivity), mul_div_assoc]
        rwa [hrew] at h1
      have hfrac : (((1 : ℕ) : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s ≤ 1 + 1 / α := by
        rw [Nat.cast_one, add_div]
        have h1 : 1 / Real.logb 2 s ≤ 1 := div_le_one_of_le₀ hlog_s1 (by linarith)
        have h2 : Real.logb 2 (1 / ε) / Real.logb 2 s ≤ 1 / α := by
          rw [div_le_div_iff₀ (by linarith) hα]; linarith
        linarith
      have hcr : 14 * (1 + 1 / α) + 3 + Cn0 ≤ C_r := le_max_right _ _
      rw [← hL_eq] at hn_le
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 14))
        (by positivity : 0 ≤ L)
      nlinarith
  · -- Boundary regime: `1 / δ ≤ s = max 2 (1 / ε ^ α)`, use `pairwise_independence_sampler`!
    push Not at hlt
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ :=
      pairwise_independence_sampler (m := 1) le_rfl hδ hε
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · have h1δ_le : 1 / δ ≤ 2 * (1 / ε ^ α) := by
        refine hlt.trans (max_le ?_ ?_)
        · have h1 : 1 ≤ 1 / ε ^ α := by
            rw [show (1 : ℝ) / ε ^ α = (1 / ε) ^ α by
              rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]]
            exact Real.one_le_rpow ((one_le_div hε).mpr hε1.le) hα.le
          linarith
        · linarith [show 0 < 1 / ε ^ α by positivity]
      have hrew : 1 / (4 * δ * ε ^ 2) = (1 / 4) * ((1 / δ) * (1 / ε ^ 2)) := by ring
      have hdiv_eq : (1 / ε ^ α) * (1 / ε ^ 2) = 1 / ε ^ (2 + α) := by
        rw [Real.rpow_add hε, Real.rpow_two]; field_simp [hε.ne', (Real.rpow_pos_of_pos hε α).ne']
      have h1_le : 1 ≤ 1 / ε ^ (2 + α) := by
        rw [show (1 : ℝ) / ε ^ (2 + α) = (1 / ε) ^ (2 + α) by
          rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]]
        exact Real.one_le_rpow ((one_le_div hε).mpr hε1.le) (by positivity)
      have hct : 4 ≤ C_t := le_max_right _ _
      rw [hrew] at ht_le
      have hprod : (1 / δ) * (1 / ε ^ 2) ≤ 2 * (1 / ε ^ (2 + α)) := by
        calc (1 / δ) * (1 / ε ^ 2) ≤ (2 * (1 / ε ^ α)) * (1 / ε ^ 2) :=
              mul_le_mul_of_nonneg_right h1δ_le (by positivity)
          _ = 2 * (1 / ε ^ (2 + α)) := by rw [mul_assoc, hdiv_eq]
      have ht4 : (t : ℝ) ≤ 4 * (1 / ε ^ (2 + α)) := by linarith only [ht_le, hprod, h1_le]
      have htC : 4 * (1 / ε ^ (2 + α)) ≤ C_t * (1 / ε ^ (2 + α)) :=
        mul_le_mul_of_nonneg_right hct (by positivity)
      exact (ht4.trans htC).trans (le_mul_of_one_le_right (by positivity) hL1)
    · have hlog_pi : max 0 (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1)) ≤ 3 * L + 1 := by
        have h1 : 1 / (4 * δ * ε ^ 2) + 1 ≤ 2 * (1 / δ) ^ 3 := by
          have hrew : 1 / (4 * δ * ε ^ 2) = (1 / 4) * (1 / δ) * (1 / ε) ^ 2 := by ring
          rw [hrew]
          have hinv : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ hδε
          have hsq : (1 / ε) ^ 2 ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
          have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1.le
          have hcube : 1 ≤ (1 / δ) ^ 3 := one_le_pow₀ h1δ
          nlinarith [show (0 : ℝ) < 1 / δ by positivity]
        refine max_le (by linarith) ?_
        calc Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1) ≤ Real.logb 2 (2 * (1 / δ) ^ 3) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
          _ = 1 + 3 * Real.logb 2 (1 / δ) := by
              rw [Real.logb_mul two_ne_zero (by positivity),
                Real.logb_self_eq_one (by norm_num), Real.logb_pow]; norm_num
          _ ≤ 3 * L + 1 := by linarith
      have hcr : 12 ≤ C_r := le_max_left _ _
      push_cast at hn_le
      nlinarith only [hn_le, hlog_pi, hcr, hL1]

/-- **Main Theorem 7 (`thm:our_code`)**: for every constant `α > 0`, there exist constants
`c ∈ (0, 1)`, `R₀ > 0`, and `C_r ≥ 2` such that for all `0 < ε < 1 / 2` and all message lengths
`n ≥ C_r * max 1 (log₂(2 / ε))`, there exists a binary `(1 / 2 - ε, 2 ^ ((1 - c) * n))`
list-decodable code `ecc : BitString n → Fin t → BitString 1` of rate
`(n : ℝ) / (t : ℝ) ≥ R₀ * ε ^ (2 + α)` (holding for the literal closed Hamming ball
`≤ (1 / 2 - ε) * t`). -/
theorem our_code {α : ℝ} (hα : 0 < α) :
    ∃ (c R₀ C_r : ℝ), 0 < c ∧ c < 1 ∧ 0 < R₀ ∧ 2 ≤ C_r ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ {n : ℕ}, C_r * max 1 (Real.logb 2 (2 / ε)) ≤ (n : ℝ) →
          ∃ (t : ℕ) (ecc : BitString n → Fin t → BitString 1),
            1 ≤ t ∧
            R₀ * ε ^ (2 + α) ≤ (n : ℝ) / (t : ℝ) ∧
            IsListDecodableCode ecc (1 / 2 - ε) ((2 : ℝ) ^ ((1 - c) * (n : ℝ))) := by
  obtain ⟨C_r, C_t, hCr2, hCt, hcs⟩ := code_sampler hα
  have hCr_pos : 0 < C_r := by linarith
  set c : ℝ := 1 / C_r
  set R₀ : ℝ := C_r / (C_t * (2 : ℝ) ^ (2 + α))
  refine ⟨c, R₀, C_r, by positivity, ?_, by positivity, hCr2, ?_⟩
  · dsimp only [c]; rw [div_lt_one (by positivity)]; linarith
  intro ε hε hε_half n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ max 1 (Real.logb 2 (2 / ε)) := le_max_left _ _
    nlinarith
  set δ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / C_r)
  have hδ_pos : 0 < δ := by positivity
  have hlog_δ : Real.logb 2 (1 / δ) = (n : ℝ) / C_r := by
    dsimp only [δ]
    rw [one_div, ← Real.rpow_neg zero_le_two, neg_div, neg_neg,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_δ_ge1 : 1 ≤ (n : ℝ) / C_r := by
    rw [one_le_div (by positivity)]
    have : 1 ≤ max 1 (Real.logb 2 (2 / ε)) := le_max_left _ _
    nlinarith
  have hδ_le_ε2 : δ ≤ ε / 2 := by
    have h1 : Real.logb 2 (2 / ε) ≤ (n : ℝ) / C_r := by
      rw [le_div_iff₀ hCr_pos]
      have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.logb 2 (2 / ε))) hCr_pos.le
      linarith
    have h2 : 2 / ε ≤ 1 / δ := by
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity : 0 < 2 / ε),
        ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity : 0 < 1 / δ),
        hlog_δ]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h3 := one_div_le_one_div_of_le (show 0 < 2 / ε by positivity) h2
    simpa [one_div_div] using h3
  obtain ⟨n₀, t, samp0, ht1, ht_le, hn₀_le, hsamp0⟩ :=
    hcs hδ_pos hδ_le_ε2 (by linarith)
  have hmax_δ : max 1 (Real.logb 2 (1 / δ)) = (n : ℝ) / C_r := by
    rw [hlog_δ]; exact max_eq_right hlog_δ_ge1
  have hn₀_le_n : n₀ ≤ n := by
    rw [hmax_δ] at hn₀_le
    have h1 : C_r * ((n : ℝ) / C_r) = (n : ℝ) := mul_div_cancel₀ _ (by positivity)
    exact_mod_cast (hn₀_le.trans_eq h1)
  let ecc : BitString n → Fin t → BitString 1 :=
    fun x => samp0 (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hn₀_le_n⟩)
  have hecc_samp : IsStrongAveragingSampler ecc δ (ε / 2) :=
    padSeed_isStrongAveragingSampler hn₀_le_n hsamp0
  have hecc_strict : IsStrictListDecodableCode ecc (1 / 2 - ε / 2) (δ * (2 : ℝ) ^ n) :=
    sampler_implies_codes_strict ht1 hecc_samp
  refine ⟨t, ecc, ht1, ?_, ?_⟩
  · -- Code rate bound: `(n : ℝ) / (t : ℝ) ≥ R₀ * ε ^ (2 + α)`.
    rw [hmax_δ] at ht_le
    have hpow_half : 1 / (ε / 2) ^ (2 + α) = (2 : ℝ) ^ (2 + α) / ε ^ (2 + α) := by
      rw [Real.div_rpow hε.le zero_le_two, one_div_div]
    rw [hpow_half] at ht_le
    have ht_bd : (t : ℝ) ≤ ((C_t * (2 : ℝ) ^ (2 + α)) / (C_r * ε ^ (2 + α))) * (n : ℝ) := by
      refine ht_le.trans_eq ?_; ring
    rw [le_div_iff₀ (by exact_mod_cast ht1 : (0 : ℝ) < (t : ℝ))]
    calc R₀ * ε ^ (2 + α) * (t : ℝ)
        ≤ R₀ * ε ^ (2 + α) * (((C_t * (2 : ℝ) ^ (2 + α)) / (C_r * ε ^ (2 + α))) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_bd (by positivity)
      _ = (n : ℝ) := by
          dsimp only [R₀]
          field_simp [hCt.ne', (show (0 : ℝ) < C_r by positivity).ne',
            (Real.rpow_pos_of_pos zero_lt_two (2 + α)).ne',
            (Real.rpow_pos_of_pos hε (2 + α)).ne']
  · -- Literal closed-ball list-decodability `IsListDecodableCode ecc (1/2 - ε) (2 ^ ((1 - c) n))`.
    intro r
    have hlist_eq : δ * (2 : ℝ) ^ n = (2 : ℝ) ^ ((1 - c) * (n : ℝ)) := by
      dsimp only [δ, c]
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    rw [← hlist_eq]
    have hsub :
        (univ.filter fun x : BitString n => (hammingDist (ecc x) r : ℝ) ≤ (1 / 2 - ε) * (t : ℝ)) ⊆
          univ.filter fun x : BitString n =>
            (hammingDist (ecc x) r : ℝ) < (1 / 2 - ε / 2) * (t : ℝ) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hecc_strict r)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses for Headline Theorems -/

/-- Joint non-vacuity witness for `domain_sampler` (`cor:domain_sampler`),
`optimal_sample_sampler` (`lem:optimal_sample_sampler`), `polydSampler` (`thm:polydSampler`),
`sampler_with_replacement` (`thm:sampler_with_replacement`), and
`non_explicit_matrix_sampler` (`prop:non_explicit`) at a non-degenerate intended-domain parameter
tuple (`m = 10`, `d = 4`, `δ = 1 / 16`, `ε = 1 / 8`, `α = 1 / 4`). -/
theorem headline_samplers_nonvacuity :
    ∃ (n₁ t₁ n₂ t₂ n₃ t₃ n₄ t₄ n₅ t₅ : ℕ)
      (s₁ : BitString n₁ → Fin t₁ → BitString 10)
      (s₂ : BitString n₂ → Fin t₂ → BitString 10)
      (s₃ : BitString n₃ → Fin t₃ → BitString 10)
      (s₄ : BitString n₄ → Fin t₄ → BitString 10)
      (s₅ : BitString n₅ → Fin t₅ → BitString 10),
      1 ≤ t₁ ∧ IsStrongAveragingSampler s₁ (1 / 16) (1 / 8) ∧
      1 ≤ t₂ ∧ IsStrongAveragingSampler s₂ (1 / 16) (1 / 8) ∧
      1 ≤ t₃ ∧ IsMatrixSampler 4 s₃ (1 / 16) (1 / 8) ∧
      1 ≤ t₄ ∧ IsMatrixSampler 4 s₄ (1 / 16) (1 / 8) ∧
      1 ≤ t₅ ∧ IsMatrixSampler 4 s₅ (1 / 16) (1 / 8) := by
  obtain ⟨_, _, _, _, h1⟩ := domain_sampler (α := 1 / 4) (by norm_num)
  obtain ⟨n₁, t₁, s₁, ht₁, _, _, hs₁⟩ :=
    h1 (m := 10) (by omega) (δ := 1 / 16) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, h2⟩ := optimal_sample_sampler
  obtain ⟨n₂, t₂, s₂, ht₂, _, _, hs₂⟩ :=
    h2 (m := 10) (by omega) (δ := 1 / 16) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, h3⟩ := sampler_with_replacement (α := 1 / 4) (by norm_num)
  obtain ⟨n₃, t₃, s₃, ht₃, _, _, hs₃⟩ :=
    h3 (m := 10) (d := 4) (by omega) (by omega) (δ := 1 / 16) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, h4⟩ := polydSampler (α := 1 / 4) (by norm_num)
  obtain ⟨n₄, t₄, s₄, ht₄, _, _, hs₄⟩ :=
    h4 (m := 10) (d := 4) (by omega) (by omega) (δ := 1 / 16) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₅, t₅, s₅, ht₅, _, _, hs₅⟩ :=
    non_explicit_matrix_sampler (d := 4) (m := 10) (by omega) (δ := 1 / 16) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨n₁, t₁, n₂, t₂, n₃, t₃, n₄, t₄, n₅, t₅, s₁, s₂, s₃, s₄, s₅,
    ht₁, hs₁, ht₂, hs₂, ht₃, hs₃, ht₄, hs₄, ht₅, hs₅⟩

/-- Joint non-vacuity witness for `our_extractor` (`thm:our_extractor`),
`our_optimal_extractor` (`thm:our_optimal_extractor`), and `our_code` (`thm:our_code`) producing
nontrivial positive-output extractors (`m ≥ 1`) and a nontrivial binary list-decodable code
(`n ≥ 2, t ≥ 1`). -/
theorem headline_applications_nonvacuity :
    (∃ (n d m : ℕ) (ext : BitString n → BitString d → BitString m),
        1 ≤ m ∧ IsStrongExtractor ext ((n : ℝ) - 1) (1 / 8)) ∧
    (∃ (n d m : ℕ) (ext : BitString n → BitString d → BitString m),
        1 ≤ m ∧ IsStrongExtractor ext ((n : ℝ) - 1) (1 / 8)) ∧
    (∃ (n t : ℕ) (ecc : BitString n → Fin t → BitString 1) (c : ℝ),
        2 ≤ n ∧ 1 ≤ t ∧ 0 < c ∧ c < 1 ∧
        IsListDecodableCode ecc (1 / 2 - 1 / 8) ((2 : ℝ) ^ ((1 - c) * (n : ℝ)))) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨β, c_m, _, hβ0, hβ1, hcm, _, hE⟩ := our_extractor (α := 1 / 2) (by norm_num)
    set n : ℕ := max 2 (max ⌈1 / (1 - β)⌉₊ (⌈10 / c_m⌉₊ + 1))
    have hn1 : 1 ≤ n := by omega
    have hβn : β * (n : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : 1 / (1 - β) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _))
      have h2 := (div_le_iff₀ (show 0 < 1 - β by linarith)).mp h1
      linarith
    obtain ⟨d, m, ext, hm_lb, _, hext⟩ :=
      hE hn1 hβn (by linarith) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    have hlog8 : Real.logb 2 (1 / (1 / 8 : ℝ)) = 3 := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hcm_n : 10 ≤ c_m * ((n : ℝ) - 1) := by
      have h1 : 10 / c_m + 1 ≤ (n : ℝ) := by
        have hceil : 10 / c_m ≤ (⌈10 / c_m⌉₊ : ℝ) := Nat.le_ceil _
        have hle : ((⌈10 / c_m⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans (le_max_right 2 _)
        push_cast at hle; linarith
      have h2 := (div_le_iff₀ hcm).mp (show 10 / c_m ≤ (n : ℝ) - 1 by linarith)
      linarith
    have hm1 : 1 ≤ m := by
      rw [hlog8] at hm_lb
      have hpos : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast hpos
    exact ⟨n, d, m, ext, hm1, hext⟩
  · obtain ⟨β, c_m, C_m, _, hβ0, hβ1, hcm, hCm, _, hE⟩ := our_optimal_extractor
    set c_lin : ℝ := (β / 2) * Real.log 2
    have hc_lin : 0 < c_lin := by positivity
    set K_lin : ℝ := max 0 ((-1 - Real.log c_lin) / Real.log 2)
    have hK_lin : 0 ≤ K_lin := le_max_left _ _
    set n : ℕ := max 2 (max ⌈(C_m + 20) / c_m + 1⌉₊ ⌈2 * (K_lin + 5) / β⌉₊)
    have hn1 : 1 ≤ n := by omega
    have hkn : (1 - β / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / (1 / 8 : ℝ)) + 1)) * (n : ℝ) ≤
        (n : ℝ) - 1 := by
      have hlog8 : Real.logb 2 (1 / (1 / 8 : ℝ)) = 3 := by
        rw [show (1 : ℝ) / (1 / 8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [hlog8]
      have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      have hden_pos : 0 < Real.logb 2 (n : ℝ) + 3 + 1 := by linarith
      have hlog_le : Real.logb 2 (n : ℝ) ≤ (β / 2) * (n : ℝ) + K_lin := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h1 : Real.log (c_lin * (n : ℝ)) ≤ c_lin * (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_mul hc_lin.ne' hn_pos.ne'] at h1
        have h2 : Real.log (n : ℝ) ≤ c_lin * (n : ℝ) + (-1 - Real.log c_lin) := by linarith
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        calc Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
          _ ≤ (c_lin * (n : ℝ) + (-1 - Real.log c_lin)) / Real.log 2 :=
              div_le_div_of_nonneg_right h2 hlog2.le
          _ = (β / 2) * (n : ℝ) + (-1 - Real.log c_lin) / Real.log 2 := by
              dsimp only [c_lin]; rw [add_div]; field_simp [hlog2.ne']
          _ ≤ (β / 2) * (n : ℝ) + K_lin := by
            linarith [le_max_right 0 ((-1 - Real.log c_lin) / Real.log 2)]
      have hn_big : 2 * (K_lin + 5) / β ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 2 _)))
      have hβn : 2 * (K_lin + 5) ≤ β * (n : ℝ) := by
        have := (div_le_iff₀ hβ0).mp hn_big; linarith
      have hden_le : Real.logb 2 (n : ℝ) + 3 + 1 ≤ β * (n : ℝ) := by linarith
      have hge1 : 1 ≤ β * (n : ℝ) / (Real.logb 2 (n : ℝ) + 3 + 1) :=
        (one_le_div hden_pos).mpr hden_le
      have hrew : (1 - β / (Real.logb 2 (n : ℝ) + 3 + 1)) * (n : ℝ) =
          (n : ℝ) - β * (n : ℝ) / (Real.logb 2 (n : ℝ) + 3 + 1) := by ring
      linarith
    obtain ⟨d, m, ext, hm_lb, _, hext⟩ :=
      hE hn1 hkn (by linarith) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    have hlog8 : Real.logb 2 (1 / (1 / 8 : ℝ)) = 3 := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hcm_n : C_m + 20 ≤ c_m * ((n : ℝ) - 1) := by
      have h1 : (C_m + 20) / c_m + 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 2 _)))
      have h2 : (C_m + 20) / c_m ≤ (n : ℝ) - 1 := by linarith
      have h3 := (div_le_iff₀ hcm).mp h2; linarith
    have hm1 : 1 ≤ m := by
      rw [hlog8] at hm_lb
      have hpos : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast hpos
    exact ⟨n, d, m, ext, hm1, hext⟩
  · obtain ⟨c, _, C_r, hc0, hc1, _, hCr2, hC⟩ := our_code (α := 1 / 2) (by norm_num)
    set n : ℕ := max 2 ⌈C_r * max 1 (Real.logb 2 (2 / (1 / 8 : ℝ)))⌉₊
    have hn_ge : C_r * max 1 (Real.logb 2 (2 / (1 / 8 : ℝ))) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    obtain ⟨t, ecc, ht1, _, hcode⟩ :=
      hC (ε := 1 / 8) (by norm_num) (by norm_num) hn_ge
    exact ⟨n, t, ecc, c, le_max_left 2 _, ht1, hc0, hc1, hcode⟩

end Papers.arxiv_2411_10870
