module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Case-2 Algebraic Analysis

This module proves the pure algebraic and analytic inequalities behind the Case 2 proof roadmap
of `arXiv:2408.04620` (Figure 1, `main.tex:842-1155`):

* `prod_le_pow_avg` and `one_sub_prod_ge`: the AM-GM product inequality `eq:prodsum`
  (`main.tex:1051`).
* `pow_one_sub_div_le_exp_neg`: `(1 - c / m)^m ≤ exp (-c)` (`main.tex:1068`).
* `single_cost_le_of_marginal_gain`, `single_cost_mul_le_of_marginal_gain`: abstract versions of
  Claim `claim:single-cost` (`main.tex:1001-1004`).
* `claim_cost_St_le`, `claim_cost_St_strict`: Claim `claim:cost-St` (`main.tex:1008-1011`).
* `product_recurrence_bound`: abstract Lemma `lem:f-Si` (`main.tex:913-921`, correcting the index
  typo `c(v_i)` to `c(v_s)`).
* `h_upper_bound_abstract`: abstract Lemma `lem:h-upper-bound` (`main.tex:1024-1032`, covering
  both `j = 0` and `j ≥ 1`).
* `lower_opt_of_h_upper_bound`: abstract Corollary `col:lower-opt` (`main.tex:1075-1082`, with the
  case-split hypothesis from `main.tex:1086` made explicit).
* `case2_approx_bound`: unified Case 2.1 / Case 2.2 assembly used by both Modified ROI
  (`th:modified-roi`, arbitrary `γ ∈ (0, 1]`) and submodular `UP` (`γ = 1`).
-/

public section

namespace Papers.arxiv_2408_04620

/-! ## AM-GM Product Inequality (`eq:prodsum`, `main.tex:1051`) and Exponential Bound -/

/-- Arithmetic-geometric mean inequality in product form on a nonempty finite set:
`∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card` for nonnegative `z`. -/
theorem prod_le_pow_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hgm := Real.geom_mean_le_arith_mean_weighted s
    (fun _ => (s.card : ℝ)⁻¹) z
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne])
    hz
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, z i ^ (s.card : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _
  have hpow := pow_le_pow_left₀ hprod_nonneg hgm s.card
  have hlhs : (∏ i ∈ s, z i ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i hi), inv_mul_cancel₀ hcard_ne, Real.rpow_one]
  have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ * z i = (∑ i ∈ s, z i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rwa [hlhs, hrhs] at hpow

/-- Equation (`eq:prodsum`, `main.tex:1051`): for `0 < y` and `x i ≤ y` on a nonempty `Finset`,
`1 - (1 - (∑ i ∈ s, x i) / (s.card * y)) ^ s.card ≤ 1 - ∏ i ∈ s, (1 - x i / y)`. -/
theorem one_sub_prod_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) {y : ℝ}
    (hy : 0 < y) (hxy : ∀ i ∈ s, x i ≤ y) :
    1 - (1 - (∑ i ∈ s, x i) / ((s.card : ℝ) * y)) ^ s.card ≤
      1 - ∏ i ∈ s, (1 - x i / y) := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  have hz : ∀ i ∈ s, 0 ≤ 1 - x i / y := fun i hi => by
    rw [sub_nonneg, div_le_one hy]
    exact hxy i hi
  have havg : (∑ i ∈ s, (1 - x i / y)) / (s.card : ℝ) =
      1 - (∑ i ∈ s, x i) / ((s.card : ℝ) * y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    field_simp [hcard_ne, hy.ne']
  have hprod := prod_le_pow_avg s hs (fun i => 1 - x i / y) hz
  rw [havg] at hprod
  linarith

/-- Standard exponential upper bound `(1 - c / m)^m ≤ exp (-c)` when `0 < m` and `0 ≤ 1 - c / m`
(`main.tex:1068`). -/
theorem pow_one_sub_div_le_exp_neg {m : ℕ} (hm : 0 < m) {c : ℝ}
    (hnonneg : 0 ≤ 1 - c / (m : ℝ)) :
    (1 - c / (m : ℝ)) ^ m ≤ Real.exp (-c) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have h1 : 1 - c / (m : ℝ) ≤ Real.exp (-c / (m : ℝ)) := by
    have h := Real.add_one_le_exp (-c / (m : ℝ))
    rw [neg_div] at h ⊢
    linarith
  calc
    (1 - c / (m : ℝ)) ^ m ≤ (Real.exp (-c / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ hnonneg h1 m
    _ = Real.exp ((m : ℝ) * (-c / (m : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-c) := by
      congr 1
      field_simp [hm_ne]

/-! ## Abstract Single-Step, Threshold, and Recurrence Lemmas -/

/-- Abstract Claim `claim:single-cost` (`main.tex:1001-1004`), scaled form: if `val < F`,
`val' < F`, and `val' - val ≥ α * (stepCost / cOpt) * (F - val)`, then `α * stepCost ≤ cOpt`. -/
theorem single_cost_mul_le_of_marginal_gain {α stepCost cOpt F val val' : ℝ}
    (hcOpt : 0 < cOpt) (hval : val < F) (hval' : val' < F)
    (hmg : α * (stepCost / cOpt) * (F - val) ≤ val' - val) :
    α * stepCost ≤ cOpt := by
  by_contra hlt
  push Not at hlt
  have hratio : 1 < α * (stepCost / cOpt) := by
    rw [← mul_div_assoc]
    exact (one_lt_div hcOpt).mpr hlt
  have hdiff : 0 < F - val := sub_pos.mpr hval
  have hstep : F - val < α * (stepCost / cOpt) * (F - val) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio hdiff
  linarith

/-- Literal Claim `claim:single-cost` (`main.tex:1001-1004`) under a valid marginal-gain recurrence:
if `0 ≤ val`, `val < α * F`, `val' < α * F`, `0 < α ≤ 1`, and the marginal-gain inequality holds,
then `stepCost ≤ cOpt`. -/
theorem single_cost_le_of_marginal_gain {α stepCost cOpt F val val' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hcOpt : 0 < cOpt)
    (hval0 : 0 ≤ val) (hval : val < α * F) (hval' : val' < α * F)
    (hmg : α * (stepCost / cOpt) * (F - val) ≤ val' - val) :
    stepCost ≤ cOpt := by
  by_contra hlt
  push Not at hlt
  have hF_pos : 0 < F := by
    have : 0 < α * F := lt_of_le_of_lt hval0 hval
    nlinarith
  have hval_lt_F : val < F := lt_of_lt_of_le hval (mul_le_of_le_one_left hF_pos.le hα1)
  have hdiff : 0 < F - val := sub_pos.mpr hval_lt_F
  have hratio : 1 < stepCost / cOpt := (one_lt_div hcOpt).mpr hlt
  have hmul : α * (F - val) < α * (stepCost / cOpt) * (F - val) := by
    have h1 : α < α * (stepCost / cOpt) := lt_mul_of_one_lt_right hα0 hratio
    exact mul_lt_mul_of_pos_right h1 hdiff
  have h1 : α * F ≤ val + α * (F - val) := by
    nlinarith
  linarith

/-- Claim `claim:cost-St` (`main.tex:1008-1011`), non-strict form valid for all `α ∈ (0, 1]`:
if `cumPrev < A / α ≤ cumPrev + stepCost`, then `B := A - α * cumPrev` satisfies `0 < B` and
`B ≤ stepCost`. -/
theorem claim_cost_St_le {α A cumPrev stepCost : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hprev : cumPrev < A / α) (hcurr : A / α ≤ cumPrev + stepCost) :
    0 < A - α * cumPrev ∧ A - α * cumPrev ≤ stepCost := by
  have hBpos : 0 < A - α * cumPrev := by
    have h1 : α * cumPrev < A := by
      have := (lt_div_iff₀ hα0).mp hprev
      linarith
    linarith
  have hdiv : (A - α * cumPrev) / α ≤ stepCost := by
    have h1 : (A - α * cumPrev) / α = A / α - cumPrev := by
      field_simp [hα0.ne']
    linarith
  have hle : A - α * cumPrev ≤ (A - α * cumPrev) / α := by
    rw [le_div_iff₀ hα0]
    exact mul_le_of_le_one_right hBpos.le hα1
  exact ⟨hBpos, hle.trans hdiv⟩

/-- Claim `claim:cost-St` (`main.tex:1008-1011`), strict form valid for all `α ∈ (0, 1)`:
`A - α * cumPrev < stepCost`. -/
theorem claim_cost_St_strict {α A cumPrev stepCost : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hprev : cumPrev < A / α) (hcurr : A / α ≤ cumPrev + stepCost) :
    0 < A - α * cumPrev ∧ A - α * cumPrev < stepCost := by
  have hBpos : 0 < A - α * cumPrev := by
    have h1 : α * cumPrev < A := by
      have := (lt_div_iff₀ hα0).mp hprev
      linarith
    linarith
  have hdiv : (A - α * cumPrev) / α ≤ stepCost := by
    have h1 : (A - α * cumPrev) / α = A / α - cumPrev := by
      field_simp [hα0.ne']
    linarith
  have hlt : A - α * cumPrev < (A - α * cumPrev) / α := by
    rw [lt_div_iff₀ hα0]
    exact mul_lt_of_lt_one_right hBpos hα1
  exact ⟨hBpos, lt_of_lt_of_le hlt hdiv⟩

/-- Abstract Lemma `lem:f-Si` (`main.tex:913-921`, correcting the source index typo `c(v_i)` to
`c(v_s)` and allowing an arbitrary initial lower bound `v0 ≤ val 0`):
if each step `s < j` satisfies `val (s + 1) - val s ≥ α * (stepCost s / cOpt) * (F - val s)` with
`α * stepCost s ≤ cOpt`, then
`val j ≥ (1 - ∏ s ∈ range j, (1 - α * stepCost s / cOpt)) * F + (∏ ...) * v0`. -/
theorem product_recurrence_bound {α cOpt F v0 : ℝ} {val stepCost : ℕ → ℝ}
    (hcOpt : 0 < cOpt) (hv0 : v0 ≤ val 0) :
    ∀ j : ℕ,
      (∀ s < j, α * stepCost s ≤ cOpt) →
      (∀ s < j, α * (stepCost s / cOpt) * (F - val s) ≤ val (s + 1) - val s) →
      (1 - ∏ s ∈ Finset.range j, (1 - α * stepCost s / cOpt)) * F +
        (∏ s ∈ Finset.range j, (1 - α * stepCost s / cOpt)) * v0 ≤ val j := by
  intro j
  induction j with
  | zero =>
    intro _ _
    simpa only [Finset.range_zero, Finset.prod_empty, sub_self, zero_mul, one_mul, zero_add]
      using hv0
  | succ j ih =>
    intro hcap hmg
    have hih := ih (fun s hs => hcap s (Nat.lt_succ_of_lt hs))
      (fun s hs => hmg s (Nat.lt_succ_of_lt hs))
    have hstep := hmg j (Nat.lt_succ_self j)
    have hcoef_nonneg : 0 ≤ 1 - α * stepCost j / cOpt := by
      rw [sub_nonneg, div_le_one hcOpt]
      exact hcap j (Nat.lt_succ_self j)
    have hprod_succ :
        ∏ s ∈ Finset.range (j + 1), (1 - α * stepCost s / cOpt) =
          (1 - α * stepCost j / cOpt) * ∏ s ∈ Finset.range j, (1 - α * stepCost s / cOpt) := by
      rw [Finset.prod_range_succ, mul_comm]
    have hstep' : (1 - α * stepCost j / cOpt) * val j + (α * stepCost j / cOpt) * F ≤
        val (j + 1) := by
      have heq : α * (stepCost j / cOpt) = α * stepCost j / cOpt := by rw [mul_div_assoc]
      rw [heq] at hstep
      linarith
    have hmul := mul_le_mul_of_nonneg_left hih hcoef_nonneg
    rw [hprod_succ]
    linarith

/-- Abstract Lemma `lem:h-upper-bound` (`main.tex:1024-1032`, valid for all `j ≥ 0` including
`j = 0`): under the product recurrence bound at step `j`,
`(1 - cOpt / fOpt) * F + v0 ≤ B * (F - val j) / cOpt + val j`,
where `B = A - α * ∑ s ∈ range j, stepCost s` and `A = cOpt * log (fOpt / cOpt)`. -/
theorem h_upper_bound_abstract {α cOpt fOpt F v0 : ℝ} {val stepCost : ℕ → ℝ}
    (hα0 : 0 < α) (hcOpt : 0 < cOpt) (hfOpt : cOpt ≤ fOpt)
    (hF : 0 ≤ F) (hv0 : v0 ≤ 0) (hv0_le : v0 ≤ val 0)
    (j : ℕ) (hval_le : val j ≤ F)
    (hstep_nonneg : ∀ s < j, 0 ≤ stepCost s)
    (hcap : ∀ s < j, α * stepCost s ≤ cOpt)
    (hmg : ∀ s < j, α * (stepCost s / cOpt) * (F - val s) ≤ val (s + 1) - val s)
    (hBpos : 0 < cOpt * Real.log (fOpt / cOpt) - α * ∑ s ∈ Finset.range j, stepCost s) :
    (1 - cOpt / fOpt) * F + v0 ≤
      (cOpt * Real.log (fOpt / cOpt) - α * ∑ s ∈ Finset.range j, stepCost s) *
        (F - val j) / cOpt + val j := by
  set A := cOpt * Real.log (fOpt / cOpt)
  set B := A - α * ∑ s ∈ Finset.range j, stepCost s
  have hfOpt_pos : 0 < fOpt := lt_of_lt_of_le hcOpt hfOpt
  by_cases hBc : cOpt < B
  · have h1 : 1 ≤ B / cOpt := (one_le_div hcOpt).mpr hBc.le
    have hdiff : 0 ≤ F - val j := sub_nonneg.mpr hval_le
    have h2 : F - val j ≤ B * (F - val j) / cOpt := by
      rw [mul_div_right_comm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hdiff
    have h3 : 0 ≤ (cOpt / fOpt) * F := mul_nonneg (div_nonneg hcOpt.le hfOpt_pos.le) hF
    linarith
  · push Not at hBc
    have hB_le : 0 ≤ 1 - B / cOpt := by
      rw [sub_nonneg, div_le_one hcOpt]; exact hBc
    have hprod_bd := product_recurrence_bound hcOpt hv0_le j hcap hmg
    set P := ∏ s ∈ Finset.range j, (1 - α * stepCost s / cOpt)
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun s hs => by
      rw [sub_nonneg, div_le_one hcOpt]
      exact hcap s (Finset.mem_range.mp hs)
    have hP_le_one : P ≤ 1 := by
      refine Finset.prod_le_one₀ (fun s hs => ?_) (fun s hs => ?_)
      · rw [sub_nonneg, div_le_one hcOpt]
        exact hcap s (Finset.mem_range.mp hs)
      · have hsn := hstep_nonneg s (Finset.mem_range.mp hs)
        have : 0 ≤ α * stepCost s / cOpt := div_nonneg (mul_nonneg hα0.le hsn) hcOpt.le
        linarith
    have hsplit : B * (F - val j) / cOpt + val j =
        (1 - B / cOpt) * val j + (B / cOpt) * F := by
      ring
    rw [hsplit]
    have hstep1 : (1 - (1 - B / cOpt) * P) * F + ((1 - B / cOpt) * P) * v0 ≤
        (1 - B / cOpt) * val j + (B / cOpt) * F := by
      have hmul := mul_le_mul_of_nonneg_left hprod_bd hB_le
      linarith
    have hv0_term : v0 ≤ ((1 - B / cOpt) * P) * v0 := by
      have hprod_le : (1 - B / cOpt) * P ≤ 1 := by
        have h1 : 1 - B / cOpt ≤ 1 := by
          have : 0 ≤ B / cOpt := div_nonneg hBpos.le hcOpt.le
          linarith
        nlinarith
      nlinarith
    -- Apply AM-GM to the `j + 1` factors `1 - B / cOpt` and `1 - α * stepCost s / cOpt`.
    let z : Fin (j + 1) → ℝ := fun k =>
      if hk : k.val < j then 1 - α * stepCost k.val / cOpt else 1 - B / cOpt
    have hz_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (j + 1))), 0 ≤ z k := fun k _ => by
      dsimp only [z]
      split_ifs with hk
      · rw [sub_nonneg, div_le_one hcOpt]; exact hcap k.val hk
      · exact hB_le
    have hprod_z : ∏ k : Fin (j + 1), z k = (1 - B / cOpt) * P := by
      rw [Fin.prod_univ_castSucc]
      have hlast : z (Fin.last j) = 1 - B / cOpt := by simp [z]
      have hinit : ∏ k : Fin j, z k.castSucc = P := by
        dsimp only [P]
        rw [← Fin.prod_univ_eq_prod_range (fun s => 1 - α * stepCost s / cOpt) j]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [z, k.isLt]
      rw [hlast, hinit, mul_comm]
    have hsum_z : ∑ k : Fin (j + 1), z k = (j + 1 : ℝ) - Real.log (fOpt / cOpt) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : z (Fin.last j) = 1 - B / cOpt := by simp [z]
      have hinit : ∑ k : Fin j, z k.castSucc =
          (j : ℝ) - (α * ∑ s ∈ Finset.range j, stepCost s) / cOpt := by
        have hcongr : ∑ k : Fin j, z k.castSucc =
            ∑ s ∈ Finset.range j, (1 - α * stepCost s / cOpt) := by
          rw [← Fin.sum_univ_eq_sum_range (fun s => 1 - α * stepCost s / cOpt) j]
          exact Finset.sum_congr rfl fun k _ => by simp [z, k.isLt]
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, ← Finset.sum_div, ← Finset.mul_sum]
      rw [hlast, hinit]
      have hB_eq : B + α * ∑ s ∈ Finset.range j, stepCost s = A := by simp [B]
      have hA_div : A / cOpt = Real.log (fOpt / cOpt) := by
        simp only [A]
        field_simp [hcOpt.ne']
      calc
        ((j : ℝ) - (α * ∑ s ∈ Finset.range j, stepCost s) / cOpt) + (1 - B / cOpt)
            = (j + 1 : ℝ) - (B + α * ∑ s ∈ Finset.range j, stepCost s) / cOpt := by ring
        _ = (j + 1 : ℝ) - A / cOpt := by rw [hB_eq]
        _ = (j + 1 : ℝ) - Real.log (fOpt / cOpt) := by rw [hA_div]
    have hamgm := prod_le_pow_avg (Finset.univ : Finset (Fin (j + 1))) Finset.univ_nonempty
      z hz_nonneg
    rw [hprod_z, hsum_z, Finset.card_univ, Fintype.card_fin] at hamgm
    have hm_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have havg_eq :
        ((j + 1 : ℝ) - Real.log (fOpt / cOpt)) / ((j + 1 : ℕ) : ℝ) =
          1 - Real.log (fOpt / cOpt) / ((j + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hm_ne]
    rw [havg_eq] at hamgm
    have havg_nonneg : 0 ≤ 1 - Real.log (fOpt / cOpt) / ((j + 1 : ℕ) : ℝ) := by
      rw [← havg_eq, ← hsum_z]
      exact div_nonneg (Finset.sum_nonneg hz_nonneg) (by positivity)
    have hexp := pow_one_sub_div_le_exp_neg (Nat.succ_pos j) havg_nonneg
    have hexp_eq : Real.exp (-Real.log (fOpt / cOpt)) = cOpt / fOpt := by
      rw [Real.exp_neg, Real.exp_log (div_pos hfOpt_pos hcOpt), inv_div]
    rw [hexp_eq] at hexp
    have hprod_le_ratio : (1 - B / cOpt) * P ≤ cOpt / fOpt := hamgm.trans hexp
    have hF_term : (1 - cOpt / fOpt) * F ≤ (1 - (1 - B / cOpt) * P) * F :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hprod_le_ratio 1) hF
    linarith

/-- Abstract Corollary `col:lower-opt` (`main.tex:1075-1082`), making explicit the case-split
hypothesis from `main.tex:1086`: if `valPrev - cumPrev < bound - A / α` where
`bound ≤ B * (F - valPrev) / cOpt + valPrev` and `B = A - α * cumPrev > 0`, then
`cOpt / α ≤ F - valPrev`. -/
theorem lower_opt_of_h_upper_bound {α A cOpt F valPrev cumPrev bound : ℝ}
    (hα0 : 0 < α) (hcOpt : 0 < cOpt)
    (hBpos : 0 < A - α * cumPrev)
    (hupper : bound ≤ (A - α * cumPrev) * (F - valPrev) / cOpt + valPrev)
    (hbelow : valPrev - cumPrev ≤ bound - A / α) :
    cOpt / α ≤ F - valPrev := by
  set B := A - α * cumPrev
  have hdecomp : A / α = cumPrev + B / α := by
    simp only [B]
    field_simp [hα0.ne']
    ring
  have h1 : B / α ≤ B * (F - valPrev) / cOpt := by
    linarith
  have h2 : 1 / α ≤ (F - valPrev) / cOpt := by
    have hmul : B * (1 / α) ≤ B * ((F - valPrev) / cOpt) := by
      simpa only [mul_one_div, mul_div_assoc] using h1
    exact le_of_mul_le_mul_left hmul hBpos
  rwa [div_le_div_iff₀ hα0 hcOpt, one_mul, ← div_le_iff₀ hα0] at h2

/-! ## Unified Case 2 Assembly (`main.tex:979-1155`) -/

/-- Unified Case 2 theorem (covering Cases 2.1 and 2.2 in `main.tex:979-1155` for both Modified
ROI and submodular `UP`):
if `cumCost ℓ ≥ A / α` (with `cumCost 0 = 0`, `cumCost (s+1) = cumCost s + stepCost s`), and every
step satisfies the marginal-gain recurrence towards ceiling `F ≥ 0` with lower bound `v0 ≤ 0`, then
some prefix index `j ≤ ℓ` achieves
`α * (1 - cOpt / fOpt) * F + v0 - A / α ≤ val j - cumCost j`. -/
theorem case2_approx_bound {α cOpt fOpt F v0 : ℝ} {val stepCost cumCost : ℕ → ℝ} {ℓ : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hcOpt : 0 < cOpt) (hfOpt : cOpt ≤ fOpt)
    (hF : 0 ≤ F) (hv0 : v0 ≤ 0)
    (hval_ge : ∀ k ≤ ℓ, v0 ≤ val k)
    (hcum0 : cumCost 0 = 0)
    (hcum_succ : ∀ s < ℓ, cumCost (s + 1) = cumCost s + stepCost s)
    (hstep_nonneg : ∀ s < ℓ, 0 ≤ stepCost s)
    (hmg : ∀ s < ℓ, α * (stepCost s / cOpt) * (F - val s) ≤ val (s + 1) - val s)
    (hcase2 : cOpt * Real.log (fOpt / cOpt) / α ≤ cumCost ℓ) :
    ∃ j ≤ ℓ,
      α * (1 - cOpt / fOpt) * F + v0 - cOpt * Real.log (fOpt / cOpt) / α ≤
        val j - cumCost j := by
  set A := cOpt * Real.log (fOpt / cOpt)
  have hfOpt_pos : 0 < fOpt := lt_of_lt_of_le hcOpt hfOpt
  have hA_nonneg : 0 ≤ A := mul_nonneg hcOpt.le (Real.log_nonneg ((one_le_div hcOpt).mpr hfOpt))
  -- Trivial subcase: `A = 0` (`fOpt = cOpt`), where `j = 0` already suffices.
  by_cases hA0 : A ≤ 0
  · have hAeq : A = 0 := le_antisymm hA0 hA_nonneg
    have hlog0 : Real.log (fOpt / cOpt) = 0 := by
      have : cOpt * Real.log (fOpt / cOpt) = 0 := hAeq
      exact (mul_eq_zero.mp this).resolve_left hcOpt.ne'
    have hratio1 : fOpt / cOpt = 1 :=
      (Real.log_eq_zero.mp hlog0).resolve_left (div_pos hfOpt_pos hcOpt).ne' |>.resolve_right
        (by linarith [div_pos hfOpt_pos hcOpt])
    have hcf : cOpt / fOpt = 1 := by
      have hfc : fOpt = cOpt := (div_eq_one_iff_eq hcOpt.ne').mp hratio1
      rw [hfc, div_self hcOpt.ne']
    refine ⟨0, Nat.zero_le ℓ, ?_⟩
    rw [hcf, sub_self, mul_zero, zero_mul, hAeq, zero_div, sub_zero, zero_add, hcum0, sub_zero]
    exact hval_ge 0 (Nat.zero_le ℓ)
  push Not at hA0
  -- Find minimal `t ∈ [1, ℓ]` with `A / α ≤ cumCost t`.
  have hex_t : ∃ k, k ≤ ℓ ∧ A / α ≤ cumCost k := ⟨ℓ, le_rfl, hcase2⟩
  classical
  let t := Nat.find hex_t
  have ht_spec : t ≤ ℓ ∧ A / α ≤ cumCost t := Nat.find_spec hex_t
  have ht_pos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    have hle : A / α ≤ 0 := by simpa only [h0, hcum0] using ht_spec.2
    have : 0 < A / α := div_pos hA0 hα0
    linarith
  have ht_prev_lt : cumCost (t - 1) < A / α := by
    have hmin := Nat.find_min hex_t (m := t - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)
  have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht_pos
  have hcum_t : cumCost t = cumCost (t - 1) + stepCost (t - 1) := by
    simpa only [ht_eq] using hcum_succ (t - 1) (by omega)
  -- Check Case 2.1: `∃ j ≤ t - 1, F ≤ val j`.
  by_cases h21 : ∃ j ≤ t - 1, F ≤ val j
  · obtain ⟨j, hj, hvalj⟩ := h21
    have hcum_mono : ∀ a b, a ≤ b → b ≤ ℓ → cumCost a ≤ cumCost b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        rw [ha]
      | succ b ihb =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have h1 := ihb (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)
          rw [hcum_succ b (by omega)]
          linarith [hstep_nonneg b (by omega)]
    have hcumj : cumCost j < A / α :=
      lt_of_le_of_lt (hcum_mono j (t - 1) hj (by omega)) ht_prev_lt
    refine ⟨j, by omega, ?_⟩
    have h1 : α * (1 - cOpt / fOpt) * F ≤ F := by
      have hcf_nonneg : 0 ≤ cOpt / fOpt := div_nonneg hcOpt.le hfOpt_pos.le
      have hcf_le : cOpt / fOpt ≤ 1 := (div_le_one hfOpt_pos).mpr hfOpt
      have hprod_le : α * (1 - cOpt / fOpt) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left hF hprod_le
    linarith
  -- Case 2.2: `∀ j ≤ t - 1, val j < F`.
  push Not at h21
  have hcap : ∀ s < t - 1, α * stepCost s ≤ cOpt := fun s hs =>
    single_cost_mul_le_of_marginal_gain hcOpt (h21 s (by omega)) (h21 (s + 1) (by omega))
      (hmg s (by omega))
  -- Cumulative cost equals `∑ s ∈ range j, stepCost s`.
  have hcum_sum : ∀ k ≤ ℓ, cumCost k = ∑ s ∈ Finset.range k, stepCost s := by
    intro k hk
    induction k with
    | zero => simp [hcum0]
    | succ k ihk =>
      rw [hcum_succ k (by omega), Finset.sum_range_succ, ihk (by omega)]
  set B := A - α * cumCost (t - 1)
  have hcost_St := claim_cost_St_le hα0 hα1 ht_prev_lt (hcum_t ▸ ht_spec.2)
  have hBpos : 0 < B := hcost_St.1
  have hB_le_step : B ≤ stepCost (t - 1) := hcost_St.2
  have hupper : (1 - cOpt / fOpt) * F + v0 ≤
      B * (F - val (t - 1)) / cOpt + val (t - 1) := by
    have hsum_eq := hcum_sum (t - 1) (by omega)
    simpa only [B, A, hsum_eq] using h_upper_bound_abstract hα0 hcOpt hfOpt hF hv0
      (hval_ge 0 (Nat.zero_le ℓ)) (t - 1) (h21 (t - 1) le_rfl).le
      (fun s hs => hstep_nonneg s (by omega))
      hcap (fun s hs => hmg s (by omega))
      (by simpa only [B, A, hsum_eq] using hBpos)
  -- Either `t - 1` already beats the target bound, or Corollary `col:lower-opt` applies at `t - 1`.
  by_cases hprev_ok :
      (1 - cOpt / fOpt) * F + v0 - A / α ≤ val (t - 1) - cumCost (t - 1)
  · refine ⟨t - 1, by omega, ?_⟩
    have h1 : 0 ≤ (1 - cOpt / fOpt) * F :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hfOpt_pos).mpr hfOpt)) hF
    have h2 : α * ((1 - cOpt / fOpt) * F) ≤ (1 - cOpt / fOpt) * F :=
      mul_le_of_le_one_left h1 hα1
    linarith
  · push Not at hprev_ok
    have hlower : cOpt / α ≤ F - val (t - 1) :=
      lower_opt_of_h_upper_bound hα0 hcOpt hBpos hupper hprev_ok.le
    -- Apply Lemma `lem:unconstrained-h_St` at step `t`.
    refine ⟨t, ht_spec.1, ?_⟩
    have hmg_t : α * (stepCost (t - 1) / cOpt) * (F - val (t - 1)) ≤ val t - val (t - 1) := by
      simpa only [ht_eq] using hmg (t - 1) (by omega)
    have hresid : 0 ≤ (stepCost (t - 1) - B) * (α * (F - val (t - 1)) / cOpt - 1) := by
      refine mul_nonneg (sub_nonneg.mpr hB_le_step) ?_
      rw [sub_nonneg, one_le_div hcOpt]
      have := (div_le_iff₀ hα0).mp hlower
      linarith
    have hcum_rewrite : cumCost (t - 1) = (A - B) / α := by
      simp only [B]
      field_simp [hα0.ne']
      ring
    have hB_div_ge : B ≤ B / α := by
      rw [le_div_iff₀ hα0]
      exact mul_le_of_le_one_right hBpos.le hα1
    have hval_prev_ge : v0 ≤ val (t - 1) := hval_ge (t - 1) (by omega)
    have hval_split : α * val (t - 1) + (1 - α) * v0 ≤ val (t - 1) := by nlinarith
    have hident :
        α * (stepCost (t - 1) / cOpt) * (F - val (t - 1)) + val (t - 1) -
          (cumCost (t - 1) + stepCost (t - 1)) =
        α * (B * (F - val (t - 1)) / cOpt + val (t - 1)) +
          (1 - α) * val (t - 1) +
          (stepCost (t - 1) - B) * (α * (F - val (t - 1)) / cOpt - 1) -
          A / α + (B / α - B) := by
      rw [hcum_rewrite]
      field_simp [hα0.ne', hcOpt.ne']
      ring
    have hupper_mul : α * ((1 - cOpt / fOpt) * F + v0) ≤
        α * (B * (F - val (t - 1)) / cOpt + val (t - 1)) :=
      mul_le_mul_of_nonneg_left hupper hα0.le
    rw [hcum_t]
    linarith

end Papers.arxiv_2408_04620
