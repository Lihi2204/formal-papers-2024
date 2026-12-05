module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.Defs

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Orthonormality and Completeness of the Real Walsh System

Proves `L^2([0, 1])` orthonormality and completeness (`L^1([0, 1])` and `L^2([0, 1])`) of the
real `1`-periodic base-`2` Walsh system `walshFn` defined in `Papers.«arxiv-2412.03164».Defs`.

## Main declarations

- `Papers.«arxiv-2412.03164».walshFn_orthonormal`: orthonormality on `[0, 1]`.
- `Papers.«arxiv-2412.03164».walshFn_complete`: completeness in `L^1([0, 1])`.
- `Papers.«arxiv-2412.03164».walshFn_complete_memLp_two`: completeness in `L^2([0, 1])`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), paragraph
  "Walsh functions" (L66).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set Filter
open scoped BigOperators Topology

private lemma continuousOn_extend_Icc_unit (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (Function.extend Subtype.val g (fun _ ↦ 0)) (Set.Icc (0 : ℝ) 1) := by
  refine ContinuousOn.congr (f := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then g ⟨x, hx⟩ else 0)
    ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc (0 : ℝ) 1).domRestrict
        (fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then g ⟨x, hx⟩ else 0) = g := by
      ext ⟨x, hx⟩
      dsimp only [Set.domRestrict_apply]
      split_ifs
      rfl
    rw [heq]
    exact g.continuous
  · intro x hx
    change Function.extend Subtype.val (⇑g) (fun _ ↦ 0) (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1).1 =
      if hx' : x ∈ Set.Icc (0 : ℝ) 1 then g ⟨x, hx'⟩ else 0
    rw [Subtype.val_injective.extend_apply]
    split_ifs
    rfl

/-- Orthonormality of the Walsh system `{wal_k}` on `[0, 1]`. -/
theorem walshFn_orthonormal (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, walshFn k x * walshFn l x = if k = l then 1 else 0 := by
  have hortho := QMC.walsh_orthonormal (by norm_num : 1 < 2) k l
  have hre := congrArg Complex.re hortho
  have hcongr : ∫ x in (0 : ℝ)..1, walshFn k x * walshFn l x =
      (∫ x in (0 : ℝ)..1, QMC.walsh 2 k x * star (QMC.walsh 2 l x)).re := by
    have hmul : ∀ x ∈ Set.Ico (0 : ℝ) 1, walshFn k x * walshFn l x =
        (QMC.walsh 2 k x * star (QMC.walsh 2 l x)).re := fun x hx ↦ by
      rw [walshFn_eq_of_mem_Ico k hx, walshFn_eq_of_mem_Ico l hx, qmcWalsh_two_real k x,
        qmcWalsh_two_real l x]
      simp
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico hmul]
    have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (QMC.intervalIntegrable_walsh (b := 2) (k := k) (by norm_num))
    have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (QMC.intervalIntegrable_walsh (b := 2) (k := l) (by norm_num))
    have hint_c : IntegrableOn (fun x ↦ QMC.walsh 2 k x * star (QMC.walsh 2 l x))
        (Set.Ico (0 : ℝ) 1) volume := by
      have hstar_meas : AEStronglyMeasurable (fun x ↦ star (QMC.walsh 2 l x))
          (volume.restrict (Set.Icc 0 1)) :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable hl.aestronglyMeasurable
      have hcomm : IntegrableOn (fun x ↦ star (QMC.walsh 2 l x) * QMC.walsh 2 k x)
          (Set.Icc 0 1) volume :=
        hk.bdd_mul (c := 1) hstar_meas (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_star, QMC.norm_walsh])
      exact IntegrableOn.mono_set
        (hcomm.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
        Set.Ico_subset_Icc_self
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c
  rw [hcongr, hre]
  split_ifs <;> simp

/-- Completeness of the Walsh system in `L^1([0, 1])` (and hence `L^2([0, 1])`): any integrable
function on `[0, 1]` whose Walsh Fourier coefficients all vanish is `0` a.e. on `[0, 1]`. -/
theorem walshFn_complete {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc 0 1) volume)
    (hcoeff : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, f x * walshFn k x = 0) :
    f =ᵐ[volume.restrict (Set.Icc 0 1)] 0 := by
  have hdyad : ∀ (M c : ℕ), c < 2 ^ M →
      ∫ x in ((c : ℝ) / (2 : ℝ) ^ M)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M), f x = 0 := by
    intro M c hc
    let x₀ : ℝ := ((c : ℝ) + 1 / 2) / (2 : ℝ) ^ M
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hx₀_mem : x₀ ∈ Set.Ico (0 : ℝ) 1 := by
      have hc1 : (c : ℝ) + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast hc
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one h2M]
      linarith
    have hcell₀ : (c : ℝ) / (2 : ℝ) ^ M ≤ x₀ ∧ x₀ < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      constructor
      · exact div_le_div_of_nonneg_right (by linarith) h2M.le
      · exact div_lt_div_of_pos_right (by push_cast; linarith) h2M
    have hker_sum : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        ∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀ =
          if x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
          then ((2 ^ M : ℕ) : ℝ) else 0 := by
      intro x hx
      have hdk := congrArg Complex.re
        (QMC.sum_walsh_dirichletKernel (by norm_num : 1 < 2) M x x₀)
      have hre_sum : ∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀ =
          (∑ k ∈ Finset.range (2 ^ M), QMC.walsh 2 k x * star (QMC.walsh 2 k x₀)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [walshFn_eq_of_mem_Ico k hx, walshFn_eq_of_mem_Ico k hx₀_mem, qmcWalsh_two_real k x,
          qmcWalsh_two_real k x₀]
        simp
      rw [hre_sum, hdk]
      have hiff : (∀ a < M, QMC.realDigit 2 x a = QMC.realDigit 2 x₀ a) ↔
          x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
        constructor
        · intro hall
          have hdig : ∀ a < M, QMC.realDigit 2 x₀ a = QMC.digit 2 c (M - 1 - a) := fun a ha ↦
            QMC.realDigit_of_mem_cell (by norm_num) ha (by simpa using hcell₀.1)
              (by simpa using hcell₀.2)
          let m : ℕ := Nat.floor (x * (2 : ℝ) ^ M)
          have hm_lt : m < 2 ^ M := by
            rw [Nat.floor_lt (mul_nonneg hx.1 (by positivity))]
            exact_mod_cast (mul_lt_of_lt_one_left h2M hx.2)
          have hx_lo : (m : ℝ) / (2 : ℝ) ^ M ≤ x := by
            rw [div_le_iff₀ h2M]
            exact Nat.floor_le (mul_nonneg hx.1 (by positivity))
          have hx_hi : x < ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
            rw [lt_div_iff₀ h2M]
            push_cast
            exact Nat.lt_floor_add_one _
          have hm_eq : m = c := by
            refine QMC.nat_eq_of_digit_eq (b := 2) (by norm_num) fun j ↦ ?_
            by_cases hj : j < M
            · have h1 : QMC.realDigit 2 x (M - 1 - j) = QMC.digit 2 m j := by
                have h := QMC.realDigit_of_mem_cell (b := 2) (M := M) (c := m) (a := M - 1 - j)
                  (by norm_num) (by omega) (by simpa using hx_lo) (by simpa using hx_hi)
                simpa [show M - 1 - (M - 1 - j) = j by omega] using h
              have h2 : QMC.realDigit 2 x₀ (M - 1 - j) = QMC.digit 2 c j := by
                simpa [show M - 1 - (M - 1 - j) = j by omega] using hdig (M - 1 - j) (by omega)
              rw [← h1, ← h2, hall (M - 1 - j) (by omega)]
            · push Not at hj
              rw [QMC.digit_eq_zero_of_lt (hm_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hj)),
                QMC.digit_eq_zero_of_lt (hc.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]
          subst hm_eq
          exact ⟨hx_lo, hx_hi⟩
        · intro hxc a ha
          rw [QMC.realDigit_of_mem_cell (by norm_num) ha (by simpa using hxc.1)
              (by simpa using hxc.2),
            QMC.realDigit_of_mem_cell (by norm_num) ha (by simpa using hcell₀.1)
              (by simpa using hcell₀.2)]
      split_ifs with h1 h2 h2
      · rw [show ((2 ^ M : ℕ) : ℂ) = (((2 ^ M : ℕ) : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · simp
    have hint_k : ∀ k ∈ Finset.range (2 ^ M),
        IntervalIntegrable (fun x ↦ (f x * walshFn k x) * walshFn k x₀) volume 0 1 := by
      intro k _
      have hfk_comm : IntegrableOn (fun x ↦ walshFn k x * f x) (Set.Icc 0 1) volume :=
        hf.bdd_mul ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
          (intervalIntegrable_walshFn k)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_walshFn])
      have hfk : IntegrableOn (fun x ↦ f x * walshFn k x) (Set.Icc 0 1) volume :=
        hfk_comm.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hfk).mul_const _
    have hzero_sum : ∫ x in (0 : ℝ)..1,
        f x * (∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀) = 0 := by
      have hrew : (fun x ↦ f x * ∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀) =
          fun x ↦ ∑ k ∈ Finset.range (2 ^ M), (f x * walshFn k x) * walshFn k x₀ := by
        ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum hint_k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [intervalIntegral.integral_mul_const, hcoeff k, zero_mul]
    have hcell_sub : Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ⊆
        Set.Ico (0 : ℝ) 1 := by
      intro x hx
      have hc1 : (c : ℝ) + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast hc
      refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
      rw [div_le_one h2M]
      push_cast; exact hc1
    have hlo_le : (c : ℝ) / (2 : ℝ) ^ M ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      gcongr; omega
    have h2M_pos : ((2 ^ M : ℕ) : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at hzero_sum
    have hcongr_int : ∫ x in Set.Ico (0 : ℝ) 1,
        f x * (∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀) =
        ((2 ^ M : ℕ) : ℝ) * ∫ x in Set.Ico ((c : ℝ) / (2 : ℝ) ^ M)
          (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M), f x := by
      have hset : Set.EqOn
          (fun x ↦ f x * ∑ k ∈ Finset.range (2 ^ M), walshFn k x * walshFn k x₀)
          ((Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)).indicator
            (fun x ↦ ((2 ^ M : ℕ) : ℝ) * f x))
          (Set.Ico (0 : ℝ) 1) := by
        intro x hx
        dsimp only
        rw [hker_sum x hx]
        split_ifs with hxc
        · rw [Set.indicator_of_mem hxc, mul_comm]
        · rw [Set.indicator_of_notMem hxc, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ico hset,
        setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hcell_sub,
        integral_const_mul]
    rw [hcongr_int] at hzero_sum
    have hval := (mul_eq_zero.mp hzero_sum).resolve_left h2M_pos
    rwa [intervalIntegral.integral_of_le hlo_le, ← integral_Ico_eq_integral_Ioc]
  have hcont : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∫ x in (0 : ℝ)..1, f x * Function.extend Subtype.val g (fun _ ↦ 0) x = 0 := by
    intro g
    let gExt : ℝ → ℝ := Function.extend Subtype.val g (fun _ ↦ 0)
    have hfg_int : IntervalIntegrable (fun x ↦ f x * gExt x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      refine (hf.bdd_mul (c := ‖g‖)
        ((continuousOn_extend_Icc_unit g).aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hgx : gExt x = g ⟨x, hx⟩ :=
        Subtype.val_injective.extend_apply g (fun _ ↦ 0) ⟨x, hx⟩
      change ‖gExt x‖ ≤ ‖g‖
      rw [hgx]
      exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
    have hzero : |∫ x in (0 : ℝ)..1, f x * gExt x| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
      let C₁ : ℝ := (∫ x in (0 : ℝ)..1, |f x|) + 1
      have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _) zero_lt_one
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / C₁) (div_pos hε hC₁)
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have h2M_inv : 1 / (2 : ℝ) ^ M < δ := by
        rw [one_div_lt h2M_pos hδ_pos]
        simpa [one_div] using hM
      let valAt (c : ℕ) : ℝ :=
        if hc : (c : ℝ) / (2 : ℝ) ^ M ∈ Set.Icc (0 : ℝ) 1
        then g ⟨(c : ℝ) / (2 : ℝ) ^ M, hc⟩ else 0
      let step : ℝ → ℝ := fun x ↦
        ∑ c ∈ Finset.range (2 ^ M),
          (Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)).indicator
            (fun _ ↦ valAt c) x
      have hstep_rew : (fun x ↦ f x * step x) =
          ∑ c ∈ Finset.range (2 ^ M), fun x ↦
            (Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)).indicator
              (fun y ↦ valAt c * f y) x := by
        ext x
        simp only [step, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hx : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_comm]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      have hstep_rew_fn : (fun x ↦ f x * step x) = fun x ↦
          ∑ c ∈ Finset.range (2 ^ M),
            (Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)).indicator
              (fun y ↦ valAt c * f y) x := by
        ext x; rw [congrFun hstep_rew x, Finset.sum_apply]
      have hstep_int : IntervalIntegrable (fun x ↦ f x * step x) volume 0 1 := by
        rw [hstep_rew]
        refine IntervalIntegrable.sum (Finset.range (2 ^ M)) fun c _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact (hf.const_mul (valAt c)).indicator measurableSet_Ico
      have hstep_zero : ∫ x in (0 : ℝ)..1, f x * step x = 0 := by
        rw [hstep_rew_fn, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun c hc ↦ ?_
          have hc_lt : c < 2 ^ M := Finset.mem_range.1 hc
          have hsub : Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ⊆
              Set.Ico (0 : ℝ) 1 := fun x hx ↦ by
            have hc1 : (c : ℝ) + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast hc_lt
            refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
            rw [div_le_one h2M_pos]; push_cast; exact hc1
          have hle : (c : ℝ) / (2 : ℝ) ^ M ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
            gcongr; omega
          rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
            setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hsub,
            integral_const_mul]
          have hdy := hdyad M c hc_lt
          rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc] at hdy
          rw [hdy, mul_zero]
        · intro c _
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
          exact (hf.const_mul (valAt c)).indicator measurableSet_Ico
      have hdiff_bound : ∀ x ∈ Set.Ico (0 : ℝ) 1, |gExt x - step x| < ε / C₁ := by
        intro x hx
        let c : ℕ := Nat.floor (x * (2 : ℝ) ^ M)
        have hc_lt : c < 2 ^ M := by
          rw [Nat.floor_lt (mul_nonneg hx.1 h2M_pos.le)]
          exact_mod_cast mul_lt_of_lt_one_left h2M_pos hx.2
        have hxc : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
          refine ⟨(div_le_iff₀ h2M_pos).2 (Nat.floor_le (mul_nonneg hx.1 h2M_pos.le)),
            (lt_div_iff₀ h2M_pos).2 ?_⟩
          push_cast; exact Nat.lt_floor_add_one _
        have hstep_val : step x = valAt c := by
          dsimp only [step]
          rw [Finset.sum_eq_single c]
          · exact Set.indicator_of_mem hxc _
          · intro c' _ hne
            have hdisj : ¬ x ∈ Set.Ico ((c' : ℝ) / (2 : ℝ) ^ M)
                (((c' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
              intro hxc'
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle : ((c' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ (c : ℝ) / (2 : ℝ) ^ M := by
                  gcongr; exact hlt
                linarith [hxc.1, hxc'.2]
              · have hle : ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ (c' : ℝ) / (2 : ℝ) ^ M := by
                  gcongr; exact hgt
                linarith [hxc.2, hxc'.1]
            exact Set.indicator_of_notMem hdisj _
          · intro hc_not; exact absurd (Finset.mem_range.2 hc_lt) hc_not
        have hc_mem : (c : ℝ) / (2 : ℝ) ^ M ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, (div_le_one h2M_pos).2 (by exact_mod_cast hc_lt.le)⟩
        have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hx
        have hdist_x : dist (⟨x, hx_mem⟩ : Set.Icc (0 : ℝ) 1) ⟨(c : ℝ) / (2 : ℝ) ^ M, hc_mem⟩ <
            δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxc.1)]
          have hsub_lt : x - (c : ℝ) / (2 : ℝ) ^ M < 1 / (2 : ℝ) ^ M := by
            have := hxc.2
            have h1 : (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) =
                (c : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by
              push_cast; ring
            linarith
          exact hsub_lt.trans h2M_inv
        have hgd := hδ hdist_x
        rw [Real.dist_eq] at hgd
        have hgx : gExt x = g ⟨x, hx_mem⟩ :=
          Subtype.val_injective.extend_apply g (fun _ ↦ 0) ⟨x, hx_mem⟩
        have hvalAt : valAt c = g ⟨(c : ℝ) / (2 : ℝ) ^ M, hc_mem⟩ := by
          dsimp only [valAt]; split_ifs; rfl
        rw [hgx, hstep_val, hvalAt]
        exact hgd
      have hsub_int : ∫ x in (0 : ℝ)..1, f x * gExt x =
          ∫ x in (0 : ℝ)..1, f x * (gExt x - step x) := by
        have heq : (fun x ↦ f x * (gExt x - step x)) = fun x ↦ f x * gExt x - f x * step x := by
          ext x; ring
        rw [heq, intervalIntegral.integral_sub hfg_int hstep_int, hstep_zero, sub_zero]
      have hfg_abs_int : IntervalIntegrable (fun x ↦ |f x * (gExt x - step x)|) volume 0 1 := by
        have heq : (fun x ↦ |f x * (gExt x - step x)|) =
            fun x ↦ |f x * gExt x - f x * step x| := by
          ext x; rw [mul_sub]
        rw [heq]
        exact (hfg_int.sub hstep_int).abs
      have hf_abs_int : IntervalIntegrable (fun x ↦ (ε / C₁) * |f x|) volume 0 1 :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hf.norm).const_mul _
      rw [hsub_int]
      have hnorm_le : |∫ x in (0 : ℝ)..1, f x * (gExt x - step x)| ≤
          ∫ x in (0 : ℝ)..1, |f x * (gExt x - step x)| := by
        have h := intervalIntegral.norm_integral_le_integral_norm
          (f := fun x ↦ f x * (gExt x - step x)) (μ := volume) zero_le_one
        simpa only [Real.norm_eq_abs] using h
      calc |∫ x in (0 : ℝ)..1, f x * (gExt x - step x)|
          ≤ ∫ x in (0 : ℝ)..1, |f x * (gExt x - step x)| := hnorm_le
        _ ≤ ∫ x in (0 : ℝ)..1, (ε / C₁) * |f x| := by
            rw [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
              ← integral_Ico_eq_integral_Ioc]
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ico fun x hx ↦ ?_
            · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).1 hfg_abs_int)
            · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).1 hf_abs_int)
            · rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hdiff_bound x hx).le (abs_nonneg _)
        _ = (ε / C₁) * ∫ x in (0 : ℝ)..1, |f x| := intervalIntegral.integral_const_mul _ _
        _ ≤ (ε / C₁) * C₁ := by
            gcongr; linarith
        _ = ε := by field_simp [hC₁.ne']
    exact abs_eq_zero.mp hzero
  have hint_abs_zero : ∫ x in (0 : ℝ)..1, |f x| = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, _, hlow⟩ := exists_continuous_norm_le_one_integral_abs_sub_le zero_le_one hf hε
    rw [hcont g, abs_zero] at hlow
    linarith
  have hset_zero : ∫ x in Set.Icc (0 : ℝ) 1, |f x| = 0 := by
    rwa [intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hint_abs_zero
  have hae : (fun x ↦ |f x|) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hf.abs).1 hset_zero
  filter_upwards [hae] with x hx
  simpa using hx

/-- Completeness of the Walsh system in `L^2([0, 1])`: any function `f ∈ L^2([0, 1])` whose
Walsh Fourier coefficients all vanish is `0` a.e. on `[0, 1]`. -/
theorem walshFn_complete_memLp_two {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hcoeff : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, f x * walshFn k x = 0) :
    f =ᵐ[volume.restrict (Set.Icc 0 1)] 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact walshFn_complete (hf.integrable one_le_two) hcoeff

end Papers.arxiv_2412_03164
