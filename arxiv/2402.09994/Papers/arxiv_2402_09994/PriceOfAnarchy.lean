module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market

import Papers.arxiv_2402_09994.GaleDuality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Efficiency and Price of Anarchy of Competitive Equilibria (`arxiv-2402.09994`, Section 3)

Formalization of the price of anarchy bound showing that every competitive equilibrium in a
Fisher market with concave, continuous, monotone utilities achieves at least
$(1/\mathrm{e})^{1/\mathrm{e}}$ times the maximum weighted Nash welfare, together with the
matching two-agent, two-good uniqueness and tightness construction showing that both the price of
anarchy and the price of stability equal $(1/\mathrm{e})^{1/\mathrm{e}}$.

## Main declarations

- **Elementary and log-sum inequalities**: `one_div_exp_rpow_one_div_exp_eq`,
  `neg_mul_log_le_exp_neg_one`, `mul_log_div_le_mul_exp_neg_one`, `sum_mul_log_div_le`.
- **Competitive equilibrium positivity and budget bound**: `IsCompetitiveEquilibrium.u_pos`,
  `IsCompetitiveEquilibrium.sum_price_le_sum_budget`.
- **Price of anarchy main theorem**: `nashWelfare_ce_ge_inv_exp_inv_exp_mul_max`,
  `nashWelfare_ce_ge_rpow_mul_max`.
- **Tightness and uniqueness benchmark (`ex:poa`)**: `poaUtility0`, `poaUtility0_def`,
  `poaUtility0_apply`, `isUtilityFun_poaUtility0`, `poaUtility1`, `poaUtility1_def`,
  `poaUtility1_apply`, `isUtilityFun_poaUtility1`, `poaMarket`, `poaCEPrice`, `poaCEPrice_def`,
  `poaCEPrice_apply`, `poaCEAlloc`, `poaCEAlloc_def`, `poaCEAlloc_apply`,
  `poaMarket_isCompetitiveEquilibrium`, `poaMarket_ce_unique`, `poaBenchAlloc`,
  `poaBenchAlloc_def`, `poaBenchAlloc_apply`, `poaBenchAlloc_feasible`,
  `poaMarket_nashWelfare_benchAlloc`, `poaMarket_max_nashWelfare_ge`, `poaMarket_nashWelfare_ce`,
  `tendsto_poaMarket_nashWelfare_ce`, `poa_bound_tight`, `pos_bound_tight`.

## Source correspondence

- `setting.tex`, Section 3 (`\label{sec:poa}`, lines 227--273;
  note `ce-efficiency.tex` is uncompiled in `v3`):
  - Theorem `\label{thm::nsw-bound-2}` (restatement of Theorem `\label{thm:4}`, lines 230--254):
    `nashWelfare_ce_ge_inv_exp_inv_exp_mul_max`, `nashWelfare_ce_ge_rpow_mul_max`.
  - Example `\label{ex:poa}` (lines 258--270): `poaUtility0`, `poaUtility1`, `poaMarket`,
    `poaCEPrice`, `poaCEAlloc`, `poaMarket_isCompetitiveEquilibrium`, `poaMarket_ce_unique`,
    `poaBenchAlloc`, `poaMarket_nashWelfare_benchAlloc`, `poaMarket_max_nashWelfare_ge`,
    `poaMarket_nashWelfare_ce`, `tendsto_poaMarket_nashWelfare_ce`, `poa_bound_tight`.
  - Price of stability remark (line 272): `pos_bound_tight`.

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### Elementary real and log-sum helper inequalities -/

section Helpers

/-- Algebraic identity `(1 / exp 1) ^ (1 / exp 1) = exp (-exp (-1))`. -/
theorem one_div_exp_rpow_one_div_exp_eq :
    (1 / Real.exp 1) ^ (1 / Real.exp 1) = Real.exp (-Real.exp (-1)) := by
  rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
  ring_nf

/-- For every nonnegative real number `t`, `-t * log t ≤ exp (-1)`. -/
theorem neg_mul_log_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    -t * Real.log t ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [(Real.exp_pos (-1)).le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) ht_pos)
    rw [Real.log_div (Real.exp_ne_zero (-1)) ht_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left (show -Real.log t ≤ Real.exp (-1) / t by linarith) ht
    rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
    linarith

/-- For nonnegative real numbers `B` and `B_tot`, `B * log (B_tot / B) ≤ B_tot * exp (-1)`. -/
theorem mul_log_div_le_mul_exp_neg_one {B B_tot : ℝ} (hB : 0 ≤ B) (hB_tot : 0 ≤ B_tot) :
    B * Real.log (B_tot / B) ≤ B_tot * Real.exp (-1) := by
  rcases eq_or_lt_of_le hB_tot with rfl | hB_tot_pos
  · simp
  · have hle := mul_le_mul_of_nonneg_left
      (neg_mul_log_le_exp_neg_one (div_nonneg hB hB_tot_pos.le)) hB_tot_pos.le
    rw [← inv_div B_tot B, Real.log_inv, inv_div] at hle
    have heq : B_tot * (-(B / B_tot) * -Real.log (B_tot / B)) = B * Real.log (B_tot / B) := by
      field_simp [hB_tot_pos.ne']
    linarith

/-- Weighted log-sum inequality on a nonempty finite index set `s`: for positive weights `w` and
positive values `a`,
`∑ i ∈ s, w i * log (a i / w i) ≤ (∑ i ∈ s, w i) * log ((∑ i ∈ s, a i) / (∑ i ∈ s, w i))`. -/
theorem sum_mul_log_div_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, w i * Real.log (a i / w i) ≤
      (∑ i ∈ s, w i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, w i)) := by
  set W : ℝ := ∑ i ∈ s, w i
  set A : ℝ := ∑ i ∈ s, a i
  have hW : 0 < W := Finset.sum_pos hw hs
  have hA : 0 < A := Finset.sum_pos ha hs
  have hterm : ∀ i ∈ s,
      w i * Real.log (a i / w i) + w i * Real.log (W / A) ≤ a i * (W / A) - w i := by
    intro i hi
    have hlog := Real.log_le_sub_one_of_pos
      (mul_pos (div_pos (ha i hi) (hw i hi)) (div_pos hW hA))
    rw [Real.log_mul (div_pos (ha i hi) (hw i hi)).ne' (div_pos hW hA).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hw i hi).le
    have hcancel : w i * ((a i / w i) * (W / A) - 1) = a i * (W / A) - w i := by
      field_simp [(hw i hi).ne']
    linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hWA : A * (W / A) - W = 0 := by field_simp [hA.ne']; ring
  rw [hWA, ← inv_div A W, Real.log_inv] at hsum
  linarith

end Helpers

/-! ### Competitive equilibrium positivity and total price bound -/

section EquilibriumBounds

/-- In any competitive equilibrium, every agent achieves strictly positive utility. -/
theorem FisherMarket.IsCompetitiveEquilibrium.u_pos {A M : Type*} [Fintype A] [Fintype M]
    {FM : FisherMarket A M} {x : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (i : A) :
    0 < FM.u i (x i) := by
  obtain ⟨z, hz_nn, hz_pos⟩ := (FM.u_util i).exists_pos
  have hx_dem := (isCompetitiveEquilibrium_iff.mp hce).2.1 i
  rcases le_or_gt (p ⬝ᵥ z) (FM.b i) with hpz | hpz
  · exact lt_of_lt_of_le hz_pos ((mem_demandSet_iff.mp hx_dem).2.2 z hz_nn hpz)
  · have hpz_pos : 0 < p ⬝ᵥ z := lt_trans (FM.b_pos i) hpz
    set t : ℝ := FM.b i / (p ⬝ᵥ z)
    have ht_pos : 0 < t := div_pos (FM.b_pos i) hpz_pos
    have htz_nn : t • z ∈ nonnegOrthant M := smul_mem_nonnegOrthant ht_pos.le hz_nn
    have htz_b : p ⬝ᵥ (t • z) ≤ FM.b i := by
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpz_pos.ne']
    exact lt_of_lt_of_le
      ((FM.u_util i).pos_of_pos_smul hz_nn ht_pos hz_pos)
      ((mem_demandSet_iff.mp hx_dem).2.2 (t • z) htz_nn htz_b)

/-- In any competitive equilibrium, the sum of good prices does not exceed the total budget. -/
theorem FisherMarket.IsCompetitiveEquilibrium.sum_price_le_sum_budget {A M : Type*}
    [Fintype A] [Fintype M] {FM : FisherMarket A M} {x : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) :
    ∑ j : M, p j ≤ ∑ i : A, FM.b i := by
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hx_dem, _, hp_clear⟩
  have hsum_eq : ∑ j : M, p j = ∑ i : A, p ⬝ᵥ x i := by
    have hterm : ∀ j : M, p j = p j * ∑ i : A, x i j := by
      intro j
      rcases eq_or_lt_of_le (mem_nonnegOrthant_iff.mp hp_nn j) with hp0 | hp_pos
      · simp [← hp0]
      · rw [hp_clear j hp_pos, mul_one]
    calc ∑ j : M, p j = ∑ j : M, p j * ∑ i : A, x i j :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = ∑ j : M, ∑ i : A, p j * x i j :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ i : A, ∑ j : M, p j * x i j := Finset.sum_comm
      _ = ∑ i : A, p ⬝ᵥ x i := rfl
  rw [hsum_eq]
  exact Finset.sum_le_sum fun i _ => (mem_demandSet_iff.mp (hx_dem i)).2.1

end EquilibriumBounds

/-! ### Price of anarchy main theorem -/

section PriceOfAnarchyTheorem

private lemma log_nashWelfare_eq_of_pos {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {z : A → M → ℝ} (hz : ∀ i, 0 < FM.u i (z i)) :
    Real.log (FM.nashWelfare z) =
      (1 / ∑ i, FM.b i) * ∑ i, FM.b i * Real.log (FM.u i (z i)) := by
  have hprod_pos : 0 < ∏ i, FM.u i (z i) ^ FM.b i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hz i) _
  rw [nashWelfare_def, Real.log_rpow hprod_pos,
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hz i) _).ne']
  congr 1
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (hz i) (FM.b i)

private lemma agent_log_ratio_le {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {x y : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hy_feas : IsFeasibleAllocation y)
    (hy_pos : ∀ i, 0 < FM.u i (y i)) (i : A) :
    Real.log (FM.u i (y i) / FM.u i (x i)) ≤
      if FM.b i < p ⬝ᵥ y i then Real.log ((p ⬝ᵥ y i) / FM.b i) else 0 := by
  have hx_pos := hce.u_pos i
  have hx_dem := (isCompetitiveEquilibrium_iff.mp hce).2.1 i
  have hy_nn := (isFeasibleAllocation_iff.mp hy_feas).1 i
  split_ifs with hlt
  · have hpy_pos : 0 < p ⬝ᵥ y i := lt_trans (FM.b_pos i) hlt
    set t : ℝ := FM.b i / (p ⬝ᵥ y i)
    have ht_pos : 0 < t := div_pos (FM.b_pos i) hpy_pos
    have ht_le : t ≤ 1 := (div_le_one hpy_pos).mpr hlt.le
    have hty_b : p ⬝ᵥ (t • y i) ≤ FM.b i := by
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpy_pos.ne']
    have hdem_le : FM.u i (t • y i) ≤ FM.u i (x i) :=
      (mem_demandSet_iff.mp hx_dem).2.2 (t • y i)
        (smul_mem_nonnegOrthant ht_pos.le hy_nn) hty_b
    have hsmul_le : t * FM.u i (y i) ≤ FM.u i (t • y i) :=
      (FM.u_util i).smul_le_of_le_one hy_nn ht_pos.le ht_le
    have hratio : FM.u i (y i) / FM.u i (x i) ≤ (p ⬝ᵥ y i) / FM.b i := by
      rw [div_le_div_iff₀ hx_pos (FM.b_pos i)]
      have h1 : FM.b i * FM.u i (y i) / (p ⬝ᵥ y i) ≤ FM.u i (x i) := by
        simpa [t, div_mul_eq_mul_div] using le_trans hsmul_le hdem_le
      have h2 := (div_le_iff₀' hpy_pos).mp h1
      linarith
    exact Real.log_le_log (div_pos (hy_pos i) hx_pos) hratio
  · push Not at hlt
    have hle : FM.u i (y i) ≤ FM.u i (x i) :=
      (mem_demandSet_iff.mp hx_dem).2.2 (y i) hy_nn hlt
    exact Real.log_nonpos (div_pos (hy_pos i) hx_pos).le (div_le_one_of_le₀ hle hx_pos.le)

/-- Price of anarchy bound for competitive equilibria in Fisher markets (exponential form):
for any competitive equilibrium `(x, p)` and any Nash welfare maximizing allocation `y`,
`exp (-exp (-1)) * nashWelfare FM y ≤ nashWelfare FM x`. -/
theorem nashWelfare_ce_ge_inv_exp_inv_exp_mul_max {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {x y : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hy : FM.IsMaxNashWelfare y) :
    Real.exp (-Real.exp (-1)) * FM.nashWelfare y ≤ FM.nashWelfare x := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨hy_feas, hy_pos, _⟩ := (isMaxNashWelfare_iff_isEGOptimal FM).mp hy
    have hx_pos : ∀ i, 0 < FM.u i (x i) := hce.u_pos
    set B_tot : ℝ := ∑ i : A, FM.b i
    have hB_tot : 0 < B_tot := Finset.sum_pos (fun i _ => FM.b_pos i) Finset.univ_nonempty
    set s : Finset A := Finset.univ.filter (fun i : A => FM.b i < p ⬝ᵥ y i)
    have hsum_le_filter :
        ∑ i : A, FM.b i * Real.log (FM.u i (y i) / FM.u i (x i)) ≤
          ∑ i ∈ s, FM.b i * Real.log ((p ⬝ᵥ y i) / FM.b i) := by
      have hterm : ∀ i : A,
          FM.b i * Real.log (FM.u i (y i) / FM.u i (x i)) ≤
            if i ∈ s then FM.b i * Real.log ((p ⬝ᵥ y i) / FM.b i) else 0 := by
        intro i
        have hagent := mul_le_mul_of_nonneg_left
          (agent_log_ratio_le FM hce hy_feas hy_pos i) (FM.b_pos i).le
        by_cases hi : FM.b i < p ⬝ᵥ y i
        · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simpa [hi, his] using hagent
        · have his : i ∉ s := fun h => hi (Finset.mem_filter.mp h).2
          simpa [hi, his] using hagent
      calc ∑ i : A, FM.b i * Real.log (FM.u i (y i) / FM.u i (x i))
          ≤ ∑ i : A, (if i ∈ s then FM.b i * Real.log ((p ⬝ᵥ y i) / FM.b i) else 0) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ i ∈ s, FM.b i * Real.log ((p ⬝ᵥ y i) / FM.b i) := by
            simp [Finset.sum_ite_mem]
    have hfilter_bound :
        ∑ i ∈ s, FM.b i * Real.log ((p ⬝ᵥ y i) / FM.b i) ≤ B_tot * Real.exp (-1) := by
      rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
      · simp only [hs_empty, Finset.sum_empty]
        exact mul_nonneg hB_tot.le (Real.exp_pos (-1)).le
      · have hlogsum := sum_mul_log_div_le s hs_ne FM.b (fun i => p ⬝ᵥ y i)
          (fun i _ => FM.b_pos i)
          (fun i hi => lt_trans (FM.b_pos i) (Finset.mem_filter.mp hi).2)
        set B : ℝ := ∑ i ∈ s, FM.b i
        set B' : ℝ := ∑ i ∈ s, p ⬝ᵥ y i
        have hB : 0 < B := Finset.sum_pos (fun i _ => FM.b_pos i) hs_ne
        have hB' : 0 < B' := Finset.sum_pos
          (fun i hi => lt_trans (FM.b_pos i) (Finset.mem_filter.mp hi).2) hs_ne
        have hp_nn := (isCompetitiveEquilibrium_iff.mp hce).1
        have hB'_le : B' ≤ B_tot := by
          have h1 : B' ≤ ∑ i : A, p ⬝ᵥ y i :=
            Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ =>
              mul_nonneg (mem_nonnegOrthant_iff.mp hp_nn j)
                (mem_nonnegOrthant_iff.mp ((isFeasibleAllocation_iff.mp hy_feas).1 i) j)
          have h2 : ∑ i : A, p ⬝ᵥ y i ≤ ∑ j : M, p j := by
            calc ∑ i : A, p ⬝ᵥ y i = ∑ i : A, ∑ j : M, p j * y i j := rfl
              _ = ∑ j : M, ∑ i : A, p j * y i j := Finset.sum_comm
              _ = ∑ j : M, p j * ∑ i : A, y i j :=
                  Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
              _ ≤ ∑ j : M, p j * 1 := Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left ((isFeasibleAllocation_iff.mp hy_feas).2 j)
                    (mem_nonnegOrthant_iff.mp hp_nn j)
              _ = ∑ j : M, p j := by simp
          exact le_trans h1 (le_trans h2 hce.sum_price_le_sum_budget)
        have hlog_le : Real.log (B' / B) ≤ Real.log (B_tot / B) :=
          Real.log_le_log (div_pos hB' hB) (div_le_div_of_nonneg_right hB'_le hB.le)
        exact le_trans hlogsum (le_trans (mul_le_mul_of_nonneg_left hlog_le hB.le)
          (mul_log_div_le_mul_exp_neg_one hB.le hB_tot.le))
    have hlog_diff :
        Real.log (FM.nashWelfare y) - Real.log (FM.nashWelfare x) ≤ Real.exp (-1) := by
      rw [log_nashWelfare_eq_of_pos FM hy_pos, log_nashWelfare_eq_of_pos FM hx_pos,
        ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_eq :
          ∑ i : A, (FM.b i * Real.log (FM.u i (y i)) - FM.b i * Real.log (FM.u i (x i))) =
            ∑ i : A, FM.b i * Real.log (FM.u i (y i) / FM.u i (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, Real.log_div (hy_pos i).ne' (hx_pos i).ne']
      rw [hsum_eq]
      calc (1 / B_tot) * ∑ i : A, FM.b i * Real.log (FM.u i (y i) / FM.u i (x i))
          ≤ (1 / B_tot) * (B_tot * Real.exp (-1)) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_le_filter hfilter_bound)
              (one_div_nonneg.mpr hB_tot.le)
        _ = Real.exp (-1) := by field_simp [hB_tot.ne']
    have hlog_final :
        Real.log (Real.exp (-Real.exp (-1)) * FM.nashWelfare y) ≤
          Real.log (FM.nashWelfare x) := by
      rw [Real.log_mul (Real.exp_ne_zero _) (nashWelfare_pos FM hy_pos).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff
      (mul_pos (Real.exp_pos _) (nashWelfare_pos FM hy_pos))
      (nashWelfare_pos FM hx_pos)).mp hlog_final
  · rw [not_nonempty_iff] at hA
    simp only [nashWelfare_def, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
      div_zero, Real.rpow_zero, mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos (-1)).le)

/-- Price of anarchy bound for competitive equilibria in Fisher markets (`(1 / exp 1) ^ (1 / exp 1)`
form): for any competitive equilibrium `(x, p)` and any Nash welfare maximizing allocation `y`,
`(1 / exp 1) ^ (1 / exp 1) * nashWelfare FM y ≤ nashWelfare FM x`. -/
theorem nashWelfare_ce_ge_rpow_mul_max {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {x y : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hy : FM.IsMaxNashWelfare y) :
    (1 / Real.exp 1) ^ (1 / Real.exp 1) * FM.nashWelfare y ≤ FM.nashWelfare x := by
  rw [one_div_exp_rpow_one_div_exp_eq]
  exact nashWelfare_ce_ge_inv_exp_inv_exp_mul_max FM hce hy

end PriceOfAnarchyTheorem

/-! ### Tightness benchmark (`ex:poa`) -/

section TightnessBenchmark

/-- Utility function `z ↦ z 0 + ε * z 1` of the first agent in the price of anarchy tightness
benchmark (`ex:poa`). -/
def poaUtility0 (ε : ℝ) (z : Fin 2 → ℝ) : ℝ := z 0 + ε * z 1

theorem poaUtility0_def (ε : ℝ) (z : Fin 2 → ℝ) : poaUtility0 ε z = z 0 + ε * z 1 := rfl

@[simp, grind =]
theorem poaUtility0_apply (ε : ℝ) (z : Fin 2 → ℝ) : poaUtility0 ε z = z 0 + ε * z 1 := rfl

/-- For `0 ≤ ε`, `poaUtility0 ε` is a valid utility function. -/
theorem isUtilityFun_poaUtility0 {ε : ℝ} (hε : 0 ≤ ε) : IsUtilityFun (poaUtility0 ε) where
  map_zero := by simp
  concaveOn := ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a b _ _ _ => by
    simp only [poaUtility0_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)⟩
  continuousOn :=
    ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn
  monotoneOn := fun _ _ _ _ hxy =>
    add_le_add (hxy 0) (mul_le_mul_of_nonneg_left (hxy 1) hε)
  exists_pos := ⟨fun _ => 1, fun _ => zero_le_one, by simp; linarith⟩

/-- Utility function `z ↦ ε * z 0 + min (z 1) (1 - ε)` of the second agent in the price of
anarchy tightness benchmark (`ex:poa`). -/
def poaUtility1 (ε : ℝ) (z : Fin 2 → ℝ) : ℝ := ε * z 0 + min (z 1) (1 - ε)

theorem poaUtility1_def (ε : ℝ) (z : Fin 2 → ℝ) :
    poaUtility1 ε z = ε * z 0 + min (z 1) (1 - ε) := rfl

@[simp, grind =]
theorem poaUtility1_apply (ε : ℝ) (z : Fin 2 → ℝ) :
    poaUtility1 ε z = ε * z 0 + min (z 1) (1 - ε) := rfl

/-- For `0 ≤ ε < 1`, `poaUtility1 ε` is a valid utility function. -/
theorem isUtilityFun_poaUtility1 {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    IsUtilityFun (poaUtility1 ε) where
  map_zero := by simp [min_eq_left (sub_nonneg.mpr hε1.le)]
  concaveOn := by
    refine ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a b ha hb hab => ?_⟩
    simp only [poaUtility1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmin1 : a * min (x 1) (1 - ε) + b * min (y 1) (1 - ε) ≤ a * x 1 + b * y 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    have hmin2 : a * min (x 1) (1 - ε) + b * min (y 1) (1 - ε) ≤ 1 - ε := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (x 1) (1 - ε)) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (y 1) (1 - ε)) hb
      have hc : a * (1 - ε) + b * (1 - ε) = 1 - ε := by rw [← add_mul, hab, one_mul]
      linarith
    have hmin := le_min hmin1 hmin2
    have hlin : a * (ε * x 0) + b * (ε * y 0) = ε * (a * x 0 + b * y 0) := by ring
    linarith
  continuousOn :=
    ((continuous_const.mul (continuous_apply 0)).add
      ((continuous_apply 1).min continuous_const)).continuousOn
  monotoneOn := fun _ _ _ _ hxy =>
    add_le_add (mul_le_mul_of_nonneg_left (hxy 0) hε) (min_le_min_right (1 - ε) (hxy 1))
  exists_pos := ⟨fun _ => 1, fun _ => zero_le_one, by
    simp only [poaUtility1_apply, mul_one, min_eq_right (sub_le_self 1 hε)]
    linarith⟩

/-- Two-agent, two-good Fisher market instance witnessing tightness of the price of anarchy and
price of stability bounds (`ex:poa`), parameterized by `0 < ε < 1`. -/
noncomputable def poaMarket (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : FisherMarket (Fin 2) (Fin 2) where
  u i := if i = 0 then poaUtility0 ε else poaUtility1 ε
  b i := if i = 0 then 1 else Real.exp 1 - 1
  u_util i := by
    fin_cases i
    · simpa using isUtilityFun_poaUtility0 hε.le
    · simpa using isUtilityFun_poaUtility1 hε.le hε1
  b_pos i := by
    fin_cases i
    · norm_num
    · have h : 1 + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      simp only [Fin.isValue]
      split_ifs <;> linarith

@[simp]
theorem poaMarket_u {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (i : Fin 2) :
    (poaMarket ε hε hε1).u i = if i = 0 then poaUtility0 ε else poaUtility1 ε := rfl

@[simp]
theorem poaMarket_b {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (i : Fin 2) :
    (poaMarket ε hε hε1).b i = if i = 0 then 1 else Real.exp 1 - 1 := rfl

/-- Competitive equilibrium price vector `(exp 1 / (1 + ε), exp 1 * ε / (1 + ε))` for
`poaMarket`. -/
noncomputable def poaCEPrice (ε : ℝ) : Fin 2 → ℝ :=
  fun j => if j = 0 then Real.exp 1 / (1 + ε) else Real.exp 1 * ε / (1 + ε)

theorem poaCEPrice_def (ε : ℝ) :
    poaCEPrice ε = fun j : Fin 2 =>
      if j = 0 then Real.exp 1 / (1 + ε) else Real.exp 1 * ε / (1 + ε) := rfl

@[simp, grind =]
theorem poaCEPrice_apply (ε : ℝ) (j : Fin 2) :
    poaCEPrice ε j =
      if j = 0 then Real.exp 1 / (1 + ε) else Real.exp 1 * ε / (1 + ε) := rfl

/-- Competitive equilibrium allocation
`(((1 + ε - exp 1 * ε ^ 2) / exp 1, ε), (1 - (1 + ε - exp 1 * ε ^ 2) / exp 1, 1 - ε))` for
`poaMarket`. -/
noncomputable def poaCEAlloc (ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i = 0 then (if j = 0 then (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else ε)
    else (if j = 0 then 1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else 1 - ε)

theorem poaCEAlloc_def (ε : ℝ) :
    poaCEAlloc ε = fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else ε)
      else (if j = 0 then 1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else 1 - ε) := rfl

@[simp, grind =]
theorem poaCEAlloc_apply (ε : ℝ) (i j : Fin 2) :
    poaCEAlloc ε i j =
      if i = 0 then (if j = 0 then (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else ε)
      else (if j = 0 then 1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 else 1 - ε) := rfl

private lemma poa_exp_bounds : (2 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 3 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact ⟨h1, h2⟩

private lemma poa_alloc_pos {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    0 < 1 + ε - Real.exp 1 * ε ^ 2 ∧ 1 + ε - Real.exp 1 * ε ^ 2 < Real.exp 1 := by
  obtain ⟨he_gt, he_lt⟩ := poa_exp_bounds
  have hsq : ε ^ 2 ≤ 1 / 9 := by nlinarith
  have he_sq : Real.exp 1 * ε ^ 2 < 1 / 3 := by nlinarith
  have he_pos : 0 < Real.exp 1 * ε ^ 2 := mul_pos (Real.exp_pos 1) (sq_pos_of_pos hε)
  exact ⟨by linarith, by linarith⟩

/-- `(poaCEAlloc ε, poaCEPrice ε)` is a competitive equilibrium of `poaMarket ε hε hε1` when
`0 < ε` and `ε ≤ 1 / 3`. -/
theorem poaMarket_isCompetitiveEquilibrium {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hε3 : ε ≤ 1 / 3) :
    (poaMarket ε hε hε1).IsCompetitiveEquilibrium (poaCEAlloc ε) (poaCEPrice ε) := by
  obtain ⟨hx0_pos, hx0_lt⟩ := poa_alloc_pos hε hε3
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hx10_nn : 0 ≤ 1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 :=
    sub_nonneg.mpr ((div_le_one he_pos).mpr hx0_lt.le)
  have hsum0 : ∑ i : Fin 2, poaCEAlloc ε i 0 = 1 := by
    simp only [Fin.sum_univ_two, poaCEAlloc_apply, ↓reduceIte, Fin.reduceEq]
    ring
  have hsum1 : ∑ i : Fin 2, poaCEAlloc ε i 1 = 1 := by
    simp only [Fin.sum_univ_two, poaCEAlloc_apply, ↓reduceIte, Fin.reduceEq]
    ring
  rw [isCompetitiveEquilibrium_iff]
  refine ⟨fun j => by
      by_cases hj : j = 0 <;> simp only [poaCEPrice_apply, hj, ↓reduceIte] <;> positivity,
    ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor
    · refine ⟨fun j => by
          fin_cases j <;> simp [poaCEAlloc_apply, div_nonneg hx0_pos.le he_pos.le, hε.le],
        ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, poaCEPrice_apply, ↓reduceIte,
          Fin.reduceEq, poaCEAlloc_apply, poaMarket_b]
        exact le_of_eq (by field_simp [he_pos.ne', h1ε_pos.ne']; ring)
      · intro z _ hz_b
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, poaCEPrice_apply, ↓reduceIte,
          Fin.reduceEq, poaMarket_b] at hz_b
        simp only [poaMarket_u, ↓reduceIte, Fin.reduceEq, poaUtility0_apply, poaCEAlloc_apply]
        have hu_eq : z 0 + ε * z 1 =
            ((1 + ε) / Real.exp 1) *
              (Real.exp 1 / (1 + ε) * z 0 + Real.exp 1 * ε / (1 + ε) * z 1) := by
          field_simp [he_pos.ne', h1ε_pos.ne']
        have hce_eq : (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 + ε * ε =
            (1 + ε) / Real.exp 1 := by
          field_simp [he_pos.ne']
          ring
        rw [hu_eq, hce_eq]
        exact mul_le_of_le_one_right (by positivity) hz_b
    · refine ⟨fun j => by
          fin_cases j <;> simp [poaCEAlloc_apply, hx10_nn, sub_nonneg.mpr hε1.le], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, poaCEPrice_apply, ↓reduceIte,
          Fin.reduceEq, poaCEAlloc_apply, poaMarket_b]
        exact le_of_eq (by field_simp [he_pos.ne', h1ε_pos.ne']; ring)
      · intro z _ hz_b
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, poaCEPrice_apply, ↓reduceIte,
          Fin.reduceEq, poaMarket_b] at hz_b
        simp only [poaMarket_u, Fin.reduceEq, ↓reduceIte, poaUtility1_apply,
          poaCEAlloc_apply, min_self]
        set p0 : ℝ := Real.exp 1 / (1 + ε)
        set p1 : ℝ := Real.exp 1 * ε / (1 + ε)
        set t : ℝ := min (z 1) (1 - ε)
        have hp0_pos : 0 < p0 := div_pos he_pos h1ε_pos
        have hp1_nn : 0 ≤ p1 := by dsimp [p1]; positivity
        have hdiff_nn : 0 ≤ p0 - ε * p1 := by
          have heq : p0 - ε * p1 = Real.exp 1 * (1 - ε ^ 2) / (1 + ε) := by
            dsimp [p0, p1]; field_simp [h1ε_pos.ne']
          rw [heq]
          have h1ε2 : 0 ≤ 1 - ε ^ 2 := by nlinarith
          positivity
        have hcost_t : p0 * z 0 + p1 * t ≤ Real.exp 1 - 1 := by
          have ht1 : t ≤ z 1 := min_le_left _ _
          nlinarith [mul_le_mul_of_nonneg_left ht1 hp1_nn]
        have hcost_x1 : p0 * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) + p1 * (1 - ε) =
            Real.exp 1 - 1 := by
          dsimp [p0, p1]
          field_simp [he_pos.ne', h1ε_pos.ne']
          ring
        have ht_le : t ≤ 1 - ε := min_le_right _ _
        have hmul_le : p0 * (ε * z 0 + t) ≤
            p0 * (ε * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) + (1 - ε)) := by
          have hid1 : p0 * (ε * z 0 + t) = ε * (p0 * z 0 + p1 * t) + (p0 - ε * p1) * t := by
            ring
          have hid2 : p0 * (ε * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) + (1 - ε)) =
              ε * (p0 * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) + p1 * (1 - ε)) +
                (p0 - ε * p1) * (1 - ε) := by
            ring
          rw [hid1, hid2, hcost_x1]
          exact add_le_add (mul_le_mul_of_nonneg_left hcost_t hε.le)
            (mul_le_mul_of_nonneg_left ht_le hdiff_nn)
        exact (mul_le_mul_iff_right₀ hp0_pos).mp hmul_le
  · rw [Fin.forall_fin_two]
    exact ⟨hsum0.le, hsum1.le⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun _ => hsum0, fun _ => hsum1⟩

/-- Uniqueness of the competitive equilibrium in `poaMarket ε hε hε1` for `0 < ε ≤ 1 / 3`. -/
theorem poaMarket_ce_unique {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hε3 : ε ≤ 1 / 3)
    {x' : Fin 2 → Fin 2 → ℝ} {p' : Fin 2 → ℝ}
    (hce : (poaMarket ε hε hε1).IsCompetitiveEquilibrium x' p') :
    p' = poaCEPrice ε ∧ x' = poaCEAlloc ε := by
  obtain ⟨he_gt, he_lt⟩ := poa_exp_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1ε_pos : 0 < 1 + ε := by linarith
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hx_dem, _, hp_clear⟩
  have hns0 : IsNonSatiable ((poaMarket ε hε hε1).u 0) := by
    intro z hz_nn
    refine ⟨fun j => z j + if j = 0 then 1 else 0, fun j => by
      have := hz_nn j; dsimp only; split_ifs <;> linarith, ?_⟩
    simp only [poaMarket_u, ↓reduceIte, poaUtility0_apply, Fin.reduceEq, add_zero]
    linarith
  have hns1 : IsNonSatiable ((poaMarket ε hε hε1).u 1) := by
    intro z hz_nn
    refine ⟨fun j => z j + if j = 0 then 1 else 0, fun j => by
      have := hz_nn j; dsimp only; split_ifs <;> linarith, ?_⟩
    simp only [poaMarket_u, Fin.reduceEq, ↓reduceIte, poaUtility1_apply, add_zero]
    linarith
  have hbud0 : p' ⬝ᵥ x' 0 = 1 :=
    hns0.dotProduct_eq_of_mem_demandSet (hx_dem 0)
  have hbud1 : p' ⬝ᵥ x' 1 = Real.exp 1 - 1 :=
    hns1.dotProduct_eq_of_mem_demandSet (hx_dem 1)
  have hp0_pos : 0 < p' 0 := by
    refine lt_of_le_of_ne (hp_nn 0) fun h0 => ?_
    let z : Fin 2 → ℝ := fun j => x' 0 j + if j = 0 then 1 else 0
    have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
      have := (hx_dem 0).1 j; dsimp [z]; split_ifs <;> linarith
    have hz_b : p' ⬝ᵥ z ≤ 1 := by
      simp only [z, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero,
        ← h0, zero_mul]
      simpa [dotProduct, Fin.sum_univ_two, ← h0] using (hx_dem 0).2.1
    have hopt := (hx_dem 0).2.2 z hz_nn hz_b
    simp only [poaMarket_u, ↓reduceIte, poaUtility0_apply, z, Fin.reduceEq, add_zero] at hopt
    linarith
  have hp1_pos : 0 < p' 1 := by
    refine lt_of_le_of_ne (hp_nn 1) fun h1 => ?_
    let z : Fin 2 → ℝ := fun j => x' 0 j + if j = 1 then 1 else 0
    have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
      have := (hx_dem 0).1 j; dsimp [z]; split_ifs <;> linarith
    have hz_b : p' ⬝ᵥ z ≤ 1 := by
      simp only [z, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
        ← h1, zero_mul]
      simpa [dotProduct, Fin.sum_univ_two, ← h1] using (hx_dem 0).2.1
    have hopt := (hx_dem 0).2.2 z hz_nn hz_b
    simp only [poaMarket_u, ↓reduceIte, poaUtility0_apply, z, Fin.reduceEq, add_zero] at hopt
    linarith
  have hcl0 : x' 0 0 + x' 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using hp_clear 0 hp0_pos
  have hcl1 : x' 0 1 + x' 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using hp_clear 1 hp1_pos
  have hsum_p : p' 0 + p' 1 = Real.exp 1 := by
    have hdot0 : p' 0 * x' 0 0 + p' 1 * x' 0 1 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hbud0
    have hdot1 : p' 0 * x' 1 0 + p' 1 * x' 1 1 = Real.exp 1 - 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hbud1
    calc p' 0 + p' 1
        = p' 0 * (x' 0 0 + x' 1 0) + p' 1 * (x' 0 1 + x' 1 1) := by rw [hcl0, hcl1]; ring
      _ = (p' 0 * x' 0 0 + p' 1 * x' 0 1) + (p' 0 * x' 1 0 + p' 1 * x' 1 1) := by ring
      _ = 1 + (Real.exp 1 - 1) := by rw [hdot0, hdot1]
      _ = Real.exp 1 := by ring
  have hp_ratio : p' 1 = ε * p' 0 := by
    rcases lt_trichotomy (p' 1) (ε * p' 0) with hp_lt | hp_eq | hp_gt
    · exfalso
      have hx00 : x' 0 0 = 0 := by
        refine le_antisymm ?_ ((hx_dem 0).1 0)
        by_contra hlt_0; push Not at hlt_0
        let z : Fin 2 → ℝ := fun j => if j = 0 then 0 else x' 0 1 + (p' 0 / p' 1) * x' 0 0
        have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
          by_cases hj : j = 0 <;> simp only [z, hj, ↓reduceIte]
          · exact le_rfl
          · have := (hx_dem 0).1 1; positivity
        have hz_b : p' ⬝ᵥ z ≤ 1 := by
          have hz_cost : p' ⬝ᵥ z = p' ⬝ᵥ x' 0 := by
            simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, z, ↓reduceIte, Fin.reduceEq]
            field_simp [hp1_pos.ne']
            ring
          rw [hz_cost, hbud0]
        have hopt := (hx_dem 0).2.2 z hz_nn hz_b
        simp only [poaMarket_u, ↓reduceIte, poaUtility0_apply, z, Fin.reduceEq, zero_add] at hopt
        have hdiff : 0 < x' 0 0 * (ε * p' 0 - p' 1) / p' 1 :=
          div_pos (mul_pos hlt_0 (sub_pos.mpr hp_lt)) hp1_pos
        have hcalc : ε * (x' 0 1 + p' 0 / p' 1 * x' 0 0) - (x' 0 0 + ε * x' 0 1) =
            x' 0 0 * (ε * p' 0 - p' 1) / p' 1 := by
          field_simp [hp1_pos.ne']
          ring
        linarith
      have hx01_le : x' 0 1 ≤ 1 := by linarith [(hx_dem 1).1 1]
      have hdot0 : p' 1 * x' 0 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, hx00] using hbud0
      have hp1_ge1 : 1 ≤ p' 1 := by nlinarith
      have hp0_gt3 : 3 < p' 0 := by nlinarith
      linarith
    · exact hp_eq
    · exfalso
      have hx01 : x' 0 1 = 0 := by
        refine le_antisymm ?_ ((hx_dem 0).1 1)
        by_contra hlt_0; push Not at hlt_0
        let z : Fin 2 → ℝ := fun j => if j = 0 then x' 0 0 + (p' 1 / p' 0) * x' 0 1 else 0
        have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
          by_cases hj : j = 0 <;> simp only [z, hj, ↓reduceIte]
          · have := (hx_dem 0).1 0; positivity
          · exact le_rfl
        have hz_b : p' ⬝ᵥ z ≤ 1 := by
          have hz_cost : p' ⬝ᵥ z = p' ⬝ᵥ x' 0 := by
            simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, z, ↓reduceIte, Fin.reduceEq]
            field_simp [hp0_pos.ne']
            ring
          rw [hz_cost, hbud0]
        have hopt := (hx_dem 0).2.2 z hz_nn hz_b
        simp only [poaMarket_u, ↓reduceIte, poaUtility0_apply, z, Fin.reduceEq, mul_zero,
          add_zero] at hopt
        have hdiff : 0 < x' 0 1 * (p' 1 - ε * p' 0) / p' 0 :=
          div_pos (mul_pos hlt_0 (sub_pos.mpr hp_gt)) hp0_pos
        have hcalc : (x' 0 0 + p' 1 / p' 0 * x' 0 1) - (x' 0 0 + ε * x' 0 1) =
            x' 0 1 * (p' 1 - ε * p' 0) / p' 0 := by
          field_simp [hp0_pos.ne']
          ring
        linarith
      have hx11_eq : x' 1 1 = 1 := by linarith
      let z : Fin 2 → ℝ := fun j => if j = 0 then x' 1 0 + (p' 1 / p' 0) * ε else 1 - ε
      have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
        by_cases hj : j = 0 <;> simp only [z, hj, ↓reduceIte]
        · have := (hx_dem 1).1 0; positivity
        · linarith
      have hz_b : p' ⬝ᵥ z ≤ Real.exp 1 - 1 := by
        have hz_cost : p' ⬝ᵥ z = p' ⬝ᵥ x' 1 := by
          simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, z, ↓reduceIte, Fin.reduceEq,
            hx11_eq]
          field_simp [hp0_pos.ne']
          ring
        rw [hz_cost, hbud1]
      have hopt := (hx_dem 1).2.2 z hz_nn hz_b
      simp only [poaMarket_u, Fin.reduceEq, ↓reduceIte, poaUtility1_apply, z, min_self,
        hx11_eq, min_eq_right (sub_le_self 1 hε.le)] at hopt
      have hinc : 0 < ε * (p' 1 / p' 0 * ε) := by positivity
      linarith
  have hp0_eq : p' 0 = Real.exp 1 / (1 + ε) := by
    have hmul : p' 0 * (1 + ε) = Real.exp 1 := by linarith
    exact (eq_div_iff h1ε_pos.ne').mpr hmul
  have hp1_eq : p' 1 = Real.exp 1 * ε / (1 + ε) := by
    rw [hp_ratio, hp0_eq]
    ring
  have hp_eq : p' = poaCEPrice ε := by
    ext j
    fin_cases j <;> simp [poaCEPrice_apply, hp0_eq, hp1_eq]
  have hx11_le : x' 1 1 ≤ 1 - ε := by
    by_contra hlt_11; push Not at hlt_11
    set δ : ℝ := x' 1 1 - (1 - ε)
    have hδ : 0 < δ := sub_pos.mpr hlt_11
    let z : Fin 2 → ℝ := fun j => if j = 0 then x' 1 0 + (p' 1 / p' 0) * δ else 1 - ε
    have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
      by_cases hj : j = 0 <;> simp only [z, hj, ↓reduceIte]
      · have := (hx_dem 1).1 0; positivity
      · linarith
    have hz_b : p' ⬝ᵥ z ≤ Real.exp 1 - 1 := by
      have hz_cost : p' ⬝ᵥ z = p' ⬝ᵥ x' 1 := by
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, z, ↓reduceIte, Fin.reduceEq, δ]
        field_simp [hp0_pos.ne']
        ring
      rw [hz_cost, hbud1]
    have hopt := (hx_dem 1).2.2 z hz_nn hz_b
    simp only [poaMarket_u, Fin.reduceEq, ↓reduceIte, poaUtility1_apply, z, min_self,
      min_eq_right hlt_11.le] at hopt
    have hinc : 0 < ε * (p' 1 / p' 0 * δ) := by positivity
    linarith
  have hx11_ge : 1 - ε ≤ x' 1 1 := by
    by_contra hlt_11; push Not at hlt_11
    have hx10_pos : 0 < x' 1 0 := by
      refine lt_of_le_of_ne ((hx_dem 1).1 0) fun h0 => ?_
      have hdot1 : p' 1 * x' 1 1 = Real.exp 1 - 1 := by
        simpa [dotProduct, Fin.sum_univ_two, ← h0] using hbud1
      have hlt_b : Real.exp 1 - 1 < p' 1 * (1 - ε) := by
        rw [← hdot1]
        exact mul_lt_mul_of_pos_left hlt_11 hp1_pos
      rw [hp1_eq] at hlt_b
      have hmul_b : (Real.exp 1 - 1) * (1 + ε) < Real.exp 1 * ε * (1 - ε) := by
        have := (mul_lt_mul_iff_of_pos_right h1ε_pos).mpr hlt_b
        rwa [show Real.exp 1 * ε / (1 + ε) * (1 - ε) * (1 + ε) =
          Real.exp 1 * ε * (1 - ε) by field_simp [h1ε_pos.ne']] at this
      have h_lhs : 1 < (Real.exp 1 - 1) * (1 + ε) := by nlinarith
      have h_rhs : Real.exp 1 * ε * (1 - ε) < 1 := by nlinarith
      linarith
    set δ : ℝ := min (1 - ε - x' 1 1) ((p' 0 / p' 1) * x' 1 0)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt_11) (by positivity)
    have hδ_1 : δ ≤ 1 - ε - x' 1 1 := min_le_left _ _
    have hδ_0 : δ ≤ (p' 0 / p' 1) * x' 1 0 := min_le_right _ _
    let z : Fin 2 → ℝ := fun j => if j = 0 then x' 1 0 - (p' 1 / p' 0) * δ else x' 1 1 + δ
    have hz_nn : z ∈ nonnegOrthant (Fin 2) := fun j => by
      by_cases hj : j = 0 <;> simp only [z, hj, ↓reduceIte]
      · have hmul : (p' 1 / p' 0) * δ ≤ x' 1 0 := by
          calc (p' 1 / p' 0) * δ
              ≤ (p' 1 / p' 0) * ((p' 0 / p' 1) * x' 1 0) :=
                mul_le_mul_of_nonneg_left hδ_0 (div_nonneg hp1_pos.le hp0_pos.le)
            _ = x' 1 0 := by field_simp [hp0_pos.ne', hp1_pos.ne']
        linarith
      · have := (hx_dem 1).1 1; linarith
    have hz_b : p' ⬝ᵥ z ≤ Real.exp 1 - 1 := by
      have hz_cost : p' ⬝ᵥ z = p' ⬝ᵥ x' 1 := by
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, z, ↓reduceIte, Fin.reduceEq]
        field_simp [hp0_pos.ne']
        ring
      rw [hz_cost, hbud1]
    have hopt := (hx_dem 1).2.2 z hz_nn hz_b
    simp only [poaMarket_u, Fin.reduceEq, ↓reduceIte, poaUtility1_apply, z,
      min_eq_left hx11_le, min_eq_left (by linarith : x' 1 1 + δ ≤ 1 - ε)] at hopt
    have hpr : p' 1 / p' 0 = ε := by rw [hp_ratio, mul_div_cancel_right₀ _ hp0_pos.ne']
    rw [hpr] at hopt
    have hpos : 0 < δ * (1 - ε ^ 2) := mul_pos hδ_pos (by nlinarith)
    linarith
  have hx11 : x' 1 1 = 1 - ε := le_antisymm hx11_le hx11_ge
  have hx10 : x' 1 0 = 1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 := by
    have hdot1 : p' 0 * x' 1 0 + p' 1 * (1 - ε) = Real.exp 1 - 1 := by
      simpa [dotProduct, Fin.sum_univ_two, hx11] using hbud1
    rw [hp0_eq, hp1_eq] at hdot1
    have hmul : Real.exp 1 / (1 + ε) * x' 1 0 =
        Real.exp 1 / (1 + ε) * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) := by
      have hcalc : Real.exp 1 / (1 + ε) * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1) =
          Real.exp 1 - 1 - Real.exp 1 * ε / (1 + ε) * (1 - ε) := by
        field_simp [he_pos.ne', h1ε_pos.ne']
        ring
      linarith
    exact mul_left_cancel₀ (div_pos he_pos h1ε_pos).ne' hmul
  have hx00 : x' 0 0 = (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 := by linarith
  have hx01 : x' 0 1 = ε := by linarith
  have hx_eq : x' = poaCEAlloc ε := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [poaCEAlloc_apply, hx00, hx01, hx10, hx11]
  exact ⟨hp_eq, hx_eq⟩

/-- Benchmark allocation `((1, 0), (0, 1))` witnessing the Nash welfare lower bound in `ex:poa`. -/
def poaBenchAlloc : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

theorem poaBenchAlloc_def : poaBenchAlloc = fun i j : Fin 2 => if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem poaBenchAlloc_apply (i j : Fin 2) : poaBenchAlloc i j = if i = j then 1 else 0 := rfl

/-- `poaBenchAlloc` is a feasible allocation. -/
theorem poaBenchAlloc_feasible : IsFeasibleAllocation poaBenchAlloc :=
  ⟨fun i j => by dsimp only [poaBenchAlloc]; split_ifs <;> norm_num,
    fun j => by fin_cases j <;> simp⟩

/-- Closed-form weighted Nash welfare of `poaBenchAlloc` in `poaMarket ε hε hε1`. -/
theorem poaMarket_nashWelfare_benchAlloc {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (poaMarket ε hε hε1).nashWelfare poaBenchAlloc =
      (1 - ε) ^ ((Real.exp 1 - 1) / Real.exp 1) := by
  have hmin : min (1 : ℝ) (1 - ε) = 1 - ε := min_eq_right (sub_le_self 1 hε.le)
  rw [nashWelfare_def]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, poaMarket_u, poaMarket_b, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, poaUtility0_apply, poaUtility1_apply, poaBenchAlloc_apply,
    mul_zero, add_zero, zero_add, hmin, Real.one_rpow, one_mul, add_sub_cancel]
  rw [← Real.rpow_mul (sub_nonneg.mpr hε1.le), mul_one_div]

/-- Every maximum Nash welfare allocation `y` in `poaMarket ε hε hε1` has weighted Nash welfare
at least `(1 - ε) ^ ((Real.exp 1 - 1) / Real.exp 1)`. -/
theorem poaMarket_max_nashWelfare_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {y : Fin 2 → Fin 2 → ℝ} (hy : (poaMarket ε hε hε1).IsMaxNashWelfare y) :
    (1 - ε) ^ ((Real.exp 1 - 1) / Real.exp 1) ≤ (poaMarket ε hε hε1).nashWelfare y := by
  rw [← poaMarket_nashWelfare_benchAlloc hε hε1]
  exact hy.2 poaBenchAlloc poaBenchAlloc_feasible

/-- Closed-form weighted Nash welfare of `poaCEAlloc ε` in `poaMarket ε hε hε1`. -/
theorem poaMarket_nashWelfare_ce {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (poaMarket ε hε hε1).nashWelfare (poaCEAlloc ε) =
      (((1 + ε) / Real.exp 1) *
        (1 - ε + ε * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1)) ^ (Real.exp 1 - 1)) ^
          (1 / Real.exp 1) := by
  rw [nashWelfare_def]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, poaMarket_u, poaMarket_b, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, poaUtility0_apply, poaUtility1_apply, poaCEAlloc_apply,
    min_self, Real.rpow_one, add_sub_cancel]
  have hu0 : (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1 + ε * ε = (1 + ε) / Real.exp 1 := by
    field_simp [(Real.exp_pos 1).ne']
    ring
  rw [hu0, add_comm (ε * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1)) (1 - ε)]

/-- As `ε → 0⁺`, the weighted Nash welfare of `poaCEAlloc ε` converges to
`(1 / exp 1) ^ (1 / exp 1)`. -/
theorem tendsto_poaMarket_nashWelfare_ce :
    Tendsto
      (fun ε : ℝ =>
        if h : 0 < ε ∧ ε < 1 then (poaMarket ε h.1 h.2).nashWelfare (poaCEAlloc ε) else 0)
      (𝓝[>] 0)
      (𝓝 ((1 / Real.exp 1) ^ (1 / Real.exp 1))) := by
  let g : ℝ → ℝ := fun ε =>
    1 - ε + ε * (1 - (1 + ε - Real.exp 1 * ε ^ 2) / Real.exp 1)
  let f : ℝ → ℝ := fun ε =>
    (((1 + ε) / Real.exp 1) * g ε ^ (Real.exp 1 - 1)) ^ (1 / Real.exp 1)
  have hg0 : g 0 = 1 := by simp [g]
  have hg_cont : ContinuousAt g 0 := by fun_prop
  have hpow1 : ContinuousAt (fun ε : ℝ => g ε ^ (Real.exp 1 - 1)) 0 :=
    hg_cont.rpow_const (Or.inl (by simp [hg0]))
  have hmul : ContinuousAt (fun ε : ℝ => ((1 + ε) / Real.exp 1) * g ε ^ (Real.exp 1 - 1)) 0 :=
    (show ContinuousAt (fun ε : ℝ => (1 + ε) / Real.exp 1) 0 by fun_prop).mul hpow1
  have hcont : ContinuousAt f 0 :=
    hmul.rpow_const (Or.inl (by simp [hg0, (Real.exp_pos 1).ne']))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 ((1 / Real.exp 1) ^ (1 / Real.exp 1))) := by
    have h0 : f 0 = (1 / Real.exp 1) ^ (1 / Real.exp 1) := by simp [f, hg0]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  simp [f, g, hε.1, hε.2, poaMarket_nashWelfare_ce hε.1 hε.2]

private lemma exists_poaMarket_ce_lt_mul_max {c : ℝ}
    (hc_gt : (1 / Real.exp 1) ^ (1 / Real.exp 1) < c) :
    ∃ (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1), ε ≤ 1 / 3 ∧
      (poaMarket ε hε hε1).nashWelfare (poaCEAlloc ε) <
        c * (1 - ε) ^ ((Real.exp 1 - 1) / Real.exp 1) := by
  let bnd : ℝ → ℝ := fun ε => c * (1 - ε) ^ ((Real.exp 1 - 1) / Real.exp 1)
  have hb_cont : ContinuousAt bnd 0 :=
    continuousAt_const.mul
      ((show ContinuousAt (fun ε : ℝ => 1 - ε) 0 by fun_prop).rpow_const (Or.inl (by norm_num)))
  have hb_tend : Tendsto bnd (𝓝[>] 0) (𝓝 c) := by
    have h0 : bnd 0 = c := by simp [bnd]
    rw [← h0]
    exact hb_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto
      (fun ε : ℝ => bnd ε -
        if h : 0 < ε ∧ ε < 1 then (poaMarket ε h.1 h.2).nashWelfare (poaCEAlloc ε) else 0)
      (𝓝[>] 0)
      (𝓝 (c - (1 / Real.exp 1) ^ (1 / Real.exp 1))) :=
    hb_tend.sub tendsto_poaMarket_nashWelfare_ce
  have hev1 := hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hc_gt))
  have hev2 := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨ε, hpos_diff, hε_mem⟩ := (hev1.and hev2).exists
  have hε : 0 < ε := hε_mem.1
  have hε3 : ε ≤ 1 / 3 := hε_mem.2.le
  have hε1 : ε < 1 := by linarith
  simp only [hε, hε1, and_self, ↓reduceDIte] at hpos_diff
  exact ⟨ε, hε, hε1, hε3, by linarith⟩

/-- Tightness of the price of anarchy constant `(1 / exp 1) ^ (1 / exp 1)`: any constant `c`
satisfying `c * FM.nashWelfare y ≤ FM.nashWelfare x` for all two-agent, two-good markets,
competitive equilibria `(x, p)`, and Nash welfare maximizers `y` satisfies
`c ≤ (1 / exp 1) ^ (1 / exp 1)`. -/
theorem poa_bound_tight {c : ℝ}
    (hc : ∀ (FM : FisherMarket (Fin 2) (Fin 2)) {x y : Fin 2 → Fin 2 → ℝ} {p : Fin 2 → ℝ},
      FM.IsCompetitiveEquilibrium x p → FM.IsMaxNashWelfare y →
      c * FM.nashWelfare y ≤ FM.nashWelfare x) :
    c ≤ (1 / Real.exp 1) ^ (1 / Real.exp 1) := by
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < c :=
    lt_trans (Real.rpow_pos_of_pos (one_div_pos.mpr (Real.exp_pos 1)) _) hlt
  obtain ⟨ε, hε, hε1, hε3, hlt_nw⟩ := exists_poaMarket_ce_lt_mul_max hlt
  obtain ⟨y, hy⟩ := exists_isMaxNashWelfare (poaMarket ε hε hε1)
  have hge := poaMarket_max_nashWelfare_ge hε hε1 hy
  have hbound := hc (poaMarket ε hε hε1)
    (poaMarket_isCompetitiveEquilibrium hε hε1 hε3) hy
  have hmul := mul_le_mul_of_nonneg_left hge hc_pos.le
  linarith

/-- Price of stability equals price of anarchy (`setting.tex` line 272): because the competitive
equilibrium in `poaMarket ε hε hε1` is unique for `0 < ε ≤ 1 / 3`, any constant `c` satisfying
`∃ x p, FM.IsCompetitiveEquilibrium x p ∧ ∀ y, FM.IsMaxNashWelfare y →
c * FM.nashWelfare y ≤ FM.nashWelfare x` for all two-agent, two-good markets satisfies
`c ≤ (1 / exp 1) ^ (1 / exp 1)`. -/
theorem pos_bound_tight {c : ℝ}
    (hc : ∀ (FM : FisherMarket (Fin 2) (Fin 2)),
      ∃ x p, FM.IsCompetitiveEquilibrium x p ∧
        ∀ y, FM.IsMaxNashWelfare y → c * FM.nashWelfare y ≤ FM.nashWelfare x) :
    c ≤ (1 / Real.exp 1) ^ (1 / Real.exp 1) := by
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < c :=
    lt_trans (Real.rpow_pos_of_pos (one_div_pos.mpr (Real.exp_pos 1)) _) hlt
  obtain ⟨ε, hε, hε1, hε3, hlt_nw⟩ := exists_poaMarket_ce_lt_mul_max hlt
  obtain ⟨x, p, hce, hbound⟩ := hc (poaMarket ε hε hε1)
  obtain ⟨_, rfl⟩ := poaMarket_ce_unique hε hε1 hε3 hce
  obtain ⟨y, hy⟩ := exists_isMaxNashWelfare (poaMarket ε hε hε1)
  have hge := poaMarket_max_nashWelfare_ge hε hε1 hy
  have hmul := mul_le_mul_of_nonneg_left hge hc_pos.le
  linarith [hbound y hy]

end TightnessBenchmark

end Papers.arxiv_2402_09994
