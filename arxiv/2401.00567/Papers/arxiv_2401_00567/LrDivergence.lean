module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.RokhlinNoninvertible
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Probability.Distributions.Uniform.AddCircle

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Irrational-Rotation Divergence and Baire-Category $L^p$ Divergence (`arXiv:2401.00567`, §2)

Formalizes Conze's irrational-rotation divergence example on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
together with the del Junco–Rosenblatt Baire-category theorem for operators continuous in measure
on $L^p(\mu)$ and its application to weighted Koopman orbits $n^{-r} |f(\theta^n x)|$.

## Main declarations

- `exists_integrable_rpow_limsup_infinite_irrational`: Conze's $L^1(\mathbb{T})$ example for
  irrational rotations.
- `delJunco_rosenblatt_dense_gdelta`: abstract Baire-category divergence theorem for linear
  operators continuous in measure on $L^p(X, \mu)$.
- `lpWeightedKoopman`, `lpWeightedKoopman_coeFn`, `lpWeightedKoopman_continuous_in_measure`,
  `rokhlinSeries_lp_element`: weighted Koopman $L^p$-operators and $L^p$ Rokhlin series.
- `dense_gdelta_rpow_limsup_infinite`: dense $G_\delta$ set in $L^p(\mu)$ ($1 \le p < 1/r$) with
  $\limsup_{n \to \infty} n^{-r} |f(\theta^n x)| = \infty$ a.e.

## Source correspondence

`arXiv:2401.00567`, Section 2:
- `exists_integrable_rpow_limsup_infinite_irrational`: `Proposition \ref{conze}` (J.-P. Conze).
- `delJunco_rosenblatt_dense_gdelta`: `Theorem \ref{LJB}` (del Junco–Rosenblatt 1979, Thm. 1.1).
- `dense_gdelta_rpow_limsup_infinite`: `Proposition \ref{delB}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_00567

section ConzeIrrational

private local instance fact_zero_lt_one_real : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma exists_convergent_hit_Ico {α : ℝ} {n : ℕ}
    (hq4 : 4 ≤ (α.convergent n).den) (u : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (α.convergent n).den ∧
      (AddCircle.equivIco (1 : ℝ) 0
        (((u + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) : ℝ) ≤ 3 / ((α.convergent n).den : ℝ) := by
  let q : ℕ := (α.convergent n).den; let p : ℤ := (α.convergent n).num
  have hq_pos : (0 : ℝ) < q := by positivity
  have hcop : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [p, q, Int.gcd] using (α.convergent n).reduced)
  obtain ⟨a, b, hab⟩ := hcop
  let m : ℤ := ⌊(1 - u) * (q : ℝ)⌋ + 2; let k₀ : ℤ := (m * a) % (q : ℤ)
  have hq_int : (0 : ℤ) < q := Int.natCast_pos.mpr (by omega)
  have hk₀_nn : 0 ≤ k₀ := Int.emod_nonneg _ hq_int.ne'
  have hk₀_lt : k₀ < q := Int.emod_lt_of_pos _ hq_int
  let k : ℕ := if k₀ = 0 then q else k₀.toNat
  have ⟨hk1, hkq⟩ : 1 ≤ k ∧ k ≤ q := by dsimp only [k]; split_ifs <;> omega
  have hk_mod : (k : ℤ) ≡ k₀ [ZMOD q] := by
    dsimp only [k]; split_ifs with h0
    · rw [h0]; exact Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩
    · rw [Int.ofNat_toNat, max_eq_left hk₀_nn]
  have hkp_mod : (k : ℤ) * p ≡ m [ZMOD q] := by
    calc (k : ℤ) * p ≡ k₀ * p [ZMOD q] := hk_mod.mul_right p
      _ ≡ (m * a) * p [ZMOD q] := (Int.mod_modEq (m * a) q).mul_right p
      _ = m * (1 - b * (q : ℤ)) := by linear_combination m * hab
      _ ≡ m * 1 [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨m * b, by ring⟩
      _ = m := mul_one m
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hkp_mod.symm
  have hkp_eq : (k : ℝ) * (p : ℝ) = (m : ℝ) + (t : ℝ) * (q : ℝ) := by
    have : (k : ℤ) * p = m + t * (q : ℤ) := by linarith
    exact_mod_cast this
  have hm_lo : (1 - u) * (q : ℝ) + 1 < (m : ℝ) := by
    have := Int.sub_one_lt_floor ((1 - u) * (q : ℝ)); simp only [m, Int.cast_add, Int.cast_ofNat]
    linarith
  have hm_hi : (m : ℝ) ≤ (1 - u) * (q : ℝ) + 2 := by
    have := Int.floor_le ((1 - u) * (q : ℝ)); simp only [m, Int.cast_add, Int.cast_ofNat]; linarith
  have herr : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have h1 := Real.abs_sub_convergent_le α n; rw [Rat.cast_def] at h1
    have hmono : (q : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α (Nat.le_succ n)
    refine h1.trans ?_; rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmono hq_pos.le)
  have hk_err : |(k : ℝ) * α - (k : ℝ) * ((p : ℝ) / (q : ℝ))| ≤ 1 / (q : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * |α - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
          mul_le_mul (Nat.cast_le.mpr hkq) herr (abs_nonneg _) hq_pos.le
      _ = 1 / (q : ℝ) := by field_simp
  let y : ℝ := u + (k : ℝ) * α - ((t + 1 : ℤ) : ℝ)
  have hy_eq : y = ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) +
      ((k : ℝ) * α - (k : ℝ) * ((p : ℝ) / (q : ℝ))) := by
    have hkp_div : (k : ℝ) * ((p : ℝ) / (q : ℝ)) = ((m : ℝ) + (t : ℝ) * (q : ℝ)) / (q : ℝ) := by
      rw [← mul_div_assoc, hkp_eq]
    dsimp only [y]; rw [hkp_div]; push_cast; field_simp; ring
  have hy_pos : 0 < y := by
    have : 1 / (q : ℝ) < ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) :=
      (div_lt_div_iff_of_pos_right hq_pos).mpr (by linarith)
    linarith [(abs_le.mp hk_err).1, hy_eq]
  have hy_le : y ≤ 3 / (q : ℝ) := by
    have : ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) ≤ 2 / (q : ℝ) :=
      (div_le_div_iff_of_pos_right hq_pos).mpr (by linarith)
    have h3 : (3 : ℝ) / (q : ℝ) = 2 / (q : ℝ) + 1 / (q : ℝ) := by ring
    linarith [(abs_le.mp hk_err).2, hy_eq]
  have hy_lt1 : y < 1 :=
    lt_of_le_of_lt hy_le (by rw [div_lt_one hq_pos]; exact_mod_cast (by omega : 3 < q))
  have hcoe : ((u + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    rw [show u + (k : ℝ) * α = y + ((t + 1 : ℤ) : ℝ) * (1 : ℝ) by simp [y], AddCircle.coe_add,
      ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  refine ⟨k, hk1, hkq, ?_⟩
  rw [hcoe, AddCircle.equivIco_coe_eq (by simp [hy_pos.le, hy_lt1])]; exact hy_le

private lemma two_pow_half_le_fib_succ : ∀ n : ℕ, 2 ^ (n / 2) ≤ Nat.fib (n + 1)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := two_pow_half_le_fib_succ m
    have hfib : Nat.fib (m + 1) ≤ Nat.fib (m + 1 + 1) := Nat.fib_mono (by omega)
    rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ, Nat.fib_add_two]; omega

private noncomputable def conzeInterval (α : ℝ) (n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {x | (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ≤ 3 / ((α.convergent n).den : ℝ)}

private noncomputable def conzeTerm (α : ℝ) (n : ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((α.convergent n).den : ℝ) *
    ((conzeInterval α n).indicator (fun _ ↦ (1 : ℝ)) x)

private noncomputable def conzeFunc (α : ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  ∑' n : ℕ, conzeTerm α n x

private def conzeRot (α : ℝ) (y : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  y + (α : AddCircle (1 : ℝ))

private lemma conze_fib_growth {α : ℝ} (hα : Irrational α) {r : ℝ} (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-2 : ℝ)) * (((α.convergent n).den : ℝ) ^ (1 - r)))
      atTop atTop := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; set c : ℝ := (1 - r) * Real.log 2
  have hc : 0 < c := mul_pos h1r (Real.log_pos one_lt_two)
  have hscale : Tendsto (fun n : ℕ ↦ (((n / 2 : ℕ) : ℝ) * c)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)).atTop_mul_const hc
  have hbase : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((2 : ℝ) ^ ((n / 2 : ℕ) * (1 - r)))) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      ((tendsto_exp_mul_rpow_neg_two.comp hscale).const_mul_atTop
        (by positivity : 0 < (c / 4) ^ (2 : ℝ)))
    have hn2 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_4 : (n + 1 : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 4 * (n / 2))
    have hrp_le : (16 : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) := by
      rw [Real.rpow_neg hn2.le, Real.rpow_neg (by positivity),
        show (16 : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ =
          ((4 * ((n / 2 : ℕ) : ℝ)) ^ (2 : ℝ))⁻¹ by
          rw [Real.mul_rpow (by norm_num) hn2.le, mul_inv]; norm_num,
        ← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) hle_4 (by norm_num))
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow hn2.le hc.le, Real.rpow_neg hc.le, Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * (((n / 2 : ℕ) : ℝ) * (1 - r)) = ((n / 2 : ℕ) : ℝ) * c by dsimp [c]; ring,
      show (c / 4) ^ (2 : ℝ) = (16 : ℝ)⁻¹ * c ^ (2 : ℝ) by
        rw [Real.div_rpow hc.le (by norm_num)]; ring]
    calc (16 : ℝ)⁻¹ * c ^ (2 : ℝ) * (Real.exp (((n / 2 : ℕ) : ℝ) * c) *
          ((((n / 2 : ℕ) : ℝ) ^ (-2 : ℝ)) * (c ^ (2 : ℝ))⁻¹))
        = ((16 : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) ^ (-2 : ℝ))) * Real.exp (((n / 2 : ℕ) : ℝ) * c) := by
          field_simp
      _ ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * Real.exp (((n / 2 : ℕ) : ℝ) * c) :=
          mul_le_mul_of_nonneg_right hrp_le (Real.exp_nonneg _)
  refine tendsto_atTop_mono (fun n ↦ ?_) hbase
  have h2f : (2 : ℝ) ^ (n / 2) ≤ ((α.convergent n).den : ℝ) := by
    exact_mod_cast (two_pow_half_le_fib_succ n).trans (Real.fib_succ_le_den_convergent hα n)
  have hrp := Real.rpow_le_rpow (by positivity) h2f h1r.le
  rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two] at hrp
  exact mul_le_mul_of_nonneg_left hrp (by positivity)

/-- For any irrational rotation `θ(x) = x + α` on `𝕋 = ℝ / ℤ` equipped with normalized Haar
measure, there exists `0 ≤ h ∈ L¹` such that `limsup_{n → ∞} n^{-r} h(θ^n x) = ∞` a.e. for
every `0 < r < 1`. -/
theorem exists_integrable_rpow_limsup_infinite_irrational {α : ℝ} (hα : Irrational α) :
    ∃ h : AddCircle (1 : ℝ) → ℝ,
      (∀ x, 0 ≤ h x) ∧
      Integrable h (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))),
          Filter.limsup (fun n : ℕ ↦
            ENNReal.ofReal ((n : ℝ) ^ (-r) *
              h ((fun y : AddCircle (1 : ℝ) ↦ y + (α : AddCircle (1 : ℝ)))^[n] x)))
            atTop = ⊤ := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hchart : Measurable (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hterm_meas : ∀ n, Measurable (conzeTerm α n) := fun n ↦
    (measurable_const.indicator (hchart measurableSet_Iic)).const_mul _
  have hterm_nn : ∀ n x, 0 ≤ conzeTerm α n x := fun _ _ ↦
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hterm_int : ∀ n, Integrable (conzeTerm α n) μ ∧
      ∫ x, conzeTerm α n x ∂μ ≤ 3 * ((n + 1 : ℝ) ^ (-2 : ℝ)) := by
    intro n; have hI : MeasurableSet (conzeInterval α n) := hchart measurableSet_Iic
    refine ⟨((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hI).const_mul _,
      ?_⟩
    dsimp only [conzeTerm]
    rw [integral_const_mul, integral_indicator_const _ hI, smul_eq_mul, mul_one]
    have hμI : μ.real (conzeInterval α n) ≤ 3 / ((α.convergent n).den : ℝ) := by
      rw [Measure.real, show conzeInterval α n =
        (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) ⁻¹'
          Set.Iic (3 / ((α.convergent n).den : ℝ)) from rfl,
        ← Measure.map_apply hchart measurableSet_Iic,
        TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := (1 : ℝ)) 0, zero_add,
        TauCeti.Probability.uniformMeasure_eq_smul, smul_apply,
        Measure.restrict_apply measurableSet_Iic, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
      have hle : volume (Set.Iic (3 / ((α.convergent n).den : ℝ)) ∩ Set.Ioc (0 : ℝ) 1) ≤
          ENNReal.ofReal (3 / ((α.convergent n).den : ℝ)) :=
        calc volume (Set.Iic (3 / ((α.convergent n).den : ℝ)) ∩ Set.Ioc (0 : ℝ) 1)
            ≤ volume (Set.Ioc (0 : ℝ) (3 / ((α.convergent n).den : ℝ))) :=
              measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩
          _ = ENNReal.ofReal (3 / ((α.convergent n).den : ℝ)) := by rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hq_pos : (0 : ℝ) < ((α.convergent n).den : ℝ) := by positivity
    calc ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((α.convergent n).den : ℝ) * μ.real (conzeInterval α n)
        ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((α.convergent n).den : ℝ) *
            (3 / ((α.convergent n).den : ℝ)) := by gcongr
      _ = 3 * ((n + 1 : ℝ) ^ (-2 : ℝ)) := by field_simp
  have hfunc := integrable_tsum_of_nonneg hterm_meas hterm_nn (fun n ↦ (hterm_int n).1)
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (hterm_nn n))
      (fun n ↦ (hterm_int n).2) (summable_inv_sq_succ.mul_left 3))
  have hae_rot : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (∑' n : ℕ, ENNReal.ofReal (conzeTerm α n ((conzeRot α)^[k] x))) < ⊤ := by
    let S : Set (AddCircle (1 : ℝ)) := {x | ¬ (∑' n : ℕ, ENNReal.ofReal (conzeTerm α n x)) < ⊤}
    have hS_meas : MeasurableSet S :=
      ((Measurable.tsum fun n ↦ (hterm_meas n).ennreal_ofReal) measurableSet_Iio).compl
    have hmp : MeasurePreserving (conzeRot α) μ μ := by
      have h1 := measurePreserving_add_left μ (α : AddCircle (1 : ℝ))
      rwa [show (fun y : AddCircle (1 : ℝ) ↦ (α : AddCircle (1 : ℝ)) + y) = conzeRot α by
        ext y; exact add_comm _ _] at h1
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun k ↦ by
      rw [(hmp.iterate k).measure_preimage hS_meas.nullMeasurableSet, ae_iff.mp hfunc.2])
    simp only [Set.mem_ofPred_eq, not_forall] at hx; exact mem_iUnion.mpr hx
  refine ⟨conzeFunc α, fun x ↦ tsum_nonneg (hterm_nn · x), hfunc.1, fun r hr ↦ ?_⟩
  filter_upwards [hae_rot] with x hx_sum
  refine limsup_eq_top_of_frequently_gt fun M ↦ ?_
  have hgrowth := conze_fib_growth hα hr.2
  have hhit : ∀ {n : ℕ}, 4 ≤ (α.convergent n).den →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (α.convergent n).den ∧
        ((n + 1 : ℝ) ^ (-2 : ℝ)) * (((α.convergent n).den : ℝ) ^ (1 - r)) ≤
          (k : ℝ) ^ (-r) * conzeFunc α ((conzeRot α)^[k] x) := by
    intro n hq4
    obtain ⟨k, hk1, hkq, hk_hit⟩ :=
      exists_convergent_hit_Ico hq4 (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
    have hiter : ∀ m : ℕ, (conzeRot α)^[m] x = x + (m : ℕ) • (α : AddCircle (1 : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]; rfl
    have hθk : (conzeRot α)^[k] x =
        (((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hiter k, ← AddCircle.coe_nsmul, AddCircle.coe_add, AddCircle.coe_equivIco]
      simp [nsmul_eq_mul]
    have hmem : (conzeRot α)^[k] x ∈ conzeInterval α n := by
      change (AddCircle.equivIco (1 : ℝ) 0 ((conzeRot α)^[k] x) : ℝ) ≤ _; rw [hθk]; exact hk_hit
    have hsumm : Summable (fun m : ℕ ↦ conzeTerm α m ((conzeRot α)^[k] x)) :=
      (ENNReal.summable_toReal (hx_sum k).ne).congr fun m ↦ ENNReal.toReal_ofReal (hterm_nn m _)
    have hkr : ((α.convergent n).den : ℝ) ^ (-r) ≤ (k : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hkq) (neg_nonpos.mpr hr.1.le)
    refine ⟨k, hk1, hkq, ?_⟩
    calc ((n + 1 : ℝ) ^ (-2 : ℝ)) * (((α.convergent n).den : ℝ) ^ (1 - r))
        = ((α.convergent n).den : ℝ) ^ (-r) *
            (((n + 1 : ℝ) ^ (-2 : ℝ)) * ((α.convergent n).den : ℝ)) := by
          rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg _)]; ring
      _ ≤ (k : ℝ) ^ (-r) * conzeFunc α ((conzeRot α)^[k] x) :=
          mul_le_mul hkr (by
            simpa [conzeFunc, conzeTerm, hmem] using hsumm.le_tsum n (fun m _ ↦ hterm_nn m _))
            (by positivity) (by positivity)
  have hk_ne : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j : ℕ, 1 ≤ j → j ≤ (α.convergent n).den →
        ((n + 1 : ℝ) ^ (-2 : ℝ)) * (((α.convergent n).den : ℝ) ^ (1 - r)) ≤
          (j : ℝ) ^ (-r) * conzeFunc α ((conzeRot α)^[j] x) → j ≠ k := fun k ↦ by
    obtain ⟨N₂, hN₂⟩ := (hgrowth.eventually_gt_atTop
      ((k : ℝ) ^ (-r) * conzeFunc α ((conzeRot α)^[k] x) + 1)).exists_forall_of_atTop
    exact ⟨N₂, fun n hn j _ _ hj_ge hjk ↦ by
      subst hjk; exact (hN₂ n hn).not_ge (hj_ge.trans (lt_add_one _).le)⟩
  refine Filter.frequently_atTop.mpr fun K ↦ ?_
  choose! N₀ hN₀ using hk_ne
  obtain ⟨N_q, hN_q⟩ :=
    ((Real.tendsto_den_convergent hα).eventually_ge_atTop 4).exists_forall_of_atTop
  obtain ⟨N_M, hN_M⟩ := (hgrowth.eventually_gt_atTop (M : ℝ)).exists_forall_of_atTop
  set n : ℕ := max (max ((Finset.range (K + 1)).sup N₀) N_q) N_M
  obtain ⟨k, hk1, hkq, hk_ge⟩ := hhit (hN_q n (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hk_gt_K : K < k := by
    by_contra! hkK
    exact hN₀ k n ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK))).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))) k hk1 hkq hk_ge rfl
  refine ⟨k, hk_gt_K.le, ?_⟩; rw [ENNReal.coe_lt_ofReal]
  exact (hN_M n (le_max_right _ _)).trans_le hk_ge

end ConzeIrrational

section BaireCategoryAndDelB

/-- del Junco–Rosenblatt Baire-category theorem: if `(T_n)` is a sequence of linear operators on
`L^p(X, μ)` (`1 ≤ p ≤ ∞`) continuous in measure such that for every `ε > 0` and `K > 0` there is
`h ∈ L^p` with `‖h‖ ≤ 1` and `μ{sup_{n ≥ 1} ‖T_n h‖ > K} > 1 - ε`, then
`{h ∈ L^p : sup_{n ≥ 1} ‖T_n h‖ = ∞ a.e.}` contains a dense `G_δ` subset of `L^p(X, μ)`. -/
theorem delJunco_rosenblatt_dense_gdelta {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℕ → Lp E p μ →ₗ[ℝ] Lp E p μ)
    (hT_meas : ∀ (n : ℕ) (f₀ : Lp E p μ) {δ : ℝ}, 0 < δ → ∀ {η : ℝ≥0∞}, 0 < η →
      ∀ᶠ f in nhds f₀, μ {x | δ ≤ ‖(T n f : X → E) x - (T n f₀ : X → E) x‖} < η)
    (hT_large : ∀ {ε : ℝ≥0∞}, 0 < ε → ∀ {K : ℝ}, 0 < K →
      ∃ h : Lp E p μ, ‖h‖ ≤ 1 ∧
        1 - ε < μ {x | ∃ n ≥ 1, K < ‖(T n h : X → E) x‖}) :
    ∃ ℱ : Set (Lp E p μ), IsGδ ℱ ∧ Dense ℱ ∧
      ∀ f ∈ ℱ, ∀ᵐ x ∂μ, ⨆ n ≥ 1, ENNReal.ofReal ‖(T n f : X → E) x‖ = ⊤ := by
  classical
  let V : ℕ → ℕ → ℕ → Set (Lp E p μ) := fun K m N ↦
    {f : Lp E p μ | 1 - ((m + 1 : ℝ≥0∞)⁻¹) <
      μ {x | ∃ n ∈ Finset.Icc 1 N, (K + 1 : ℝ) < ‖(T n f : X → E) x‖}}
  let G : ℕ → ℕ → Set (Lp E p μ) := fun K m ↦ ⋃ N : ℕ, V K m (N + 1)
  have hV_open : ∀ K m N, IsOpen (V K m (N + 1)) := by
    intro K m N; rw [isOpen_iff_mem_nhds]; intro f₀ hf₀
    let A₀ : Set X := {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n f₀ : X → E) x‖}
    let A_step : ℕ → Set X := fun j ↦
      {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) + ((j + 1 : ℝ)⁻¹) < ‖(T n f₀ : X → E) x‖}
    have hA_eq : A₀ = ⋃ j : ℕ, A_step j := by
      ext x; simp only [A₀, A_step, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨n, hn, hlt⟩ ↦ ?_, fun ⟨j, n, hn, hlt⟩ ↦
        ⟨n, hn, lt_trans (lt_add_of_pos_right _ (by positivity)) hlt⟩⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨j, n, hn, ?_⟩; rw [one_div] at hj; linarith
    have hmono_A : Monotone A_step := fun j₁ j₂ hj x ⟨n, hn, hlt⟩ ↦
      ⟨n, hn, lt_of_le_of_lt (add_le_add_right
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)) _) hlt⟩
    have ht_A : Tendsto (fun j ↦ μ (A_step j)) atTop (nhds (μ (⋃ j, A_step j))) :=
      tendsto_measure_iUnion_atTop hmono_A
    rw [← hA_eq] at ht_A
    obtain ⟨j, hj⟩ := (ht_A.eventually (Ioi_mem_nhds hf₀)).exists
    let δ : ℝ := ((j + 1 : ℝ)⁻¹) / 2
    let η : ℝ≥0∞ := (μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹))) / (2 * ((N + 1 : ℕ) : ℝ≥0∞))
    have hη : 0 < η := ENNReal.div_pos (tsub_pos_of_lt hj).ne'
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
    filter_upwards [(eventually_all_finset (Finset.Icc 1 (N + 1))).mpr fun n _ ↦
      hT_meas n f₀ (by positivity : 0 < δ) hη] with f hf
    have hsub : A_step j ⊆
        {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n f : X → E) x‖} ∪
          ⋃ n ∈ Finset.Icc 1 (N + 1), {x | δ ≤ ‖(T n f : X → E) x - (T n f₀ : X → E) x‖} := by
      rintro x ⟨n, hn, hlt⟩
      by_cases hdiff : δ ≤ ‖(T n f : X → E) x - (T n f₀ : X → E) x‖
      · exact Or.inr (mem_biUnion hn hdiff)
      · push Not at hdiff; refine Or.inl ⟨n, hn, ?_⟩
        have htri := norm_sub_norm_le ((T n f₀ : X → E) x) ((T n f : X → E) x)
        have hj_pos : (0 : ℝ) < (j + 1 : ℝ)⁻¹ := by positivity
        rw [norm_sub_rev] at htri; dsimp only [δ] at hdiff; linarith
    have hle_sum : μ (A_step j) ≤
        μ {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n f : X → E) x‖} +
          ((N + 1 : ℕ) : ℝ≥0∞) * η :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ (hf n hn).le).trans
          (by simp [Nat.card_Icc])))))
    have hpart : ((N + 1 : ℕ) : ℝ≥0∞) * η < μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹)) := by
      have hN_ne : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_top : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have heq : ((N + 1 : ℕ) : ℝ≥0∞) * η = (μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹))) / 2 := by
        dsimp only [η]
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          show ((N + 1 : ℕ) : ℝ≥0∞) * ((μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹))) *
            ((2 : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹)) = (((N + 1 : ℕ) : ℝ≥0∞) *
              ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) * (μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹))) *
                (2 : ℝ≥0∞)⁻¹ by ring,
          ENNReal.mul_inv_cancel hN_ne hN_top, one_mul, ← div_eq_mul_inv]
      exact heq ▸ ENNReal.half_lt_self (tsub_pos_of_lt hj).ne'
        (ne_top_of_le_ne_top (measure_ne_top _ _) tsub_le_self)
    refine lt_of_add_lt_add_right (lt_of_lt_of_le ?_ hle_sum)
    calc (1 - ((m + 1 : ℝ≥0∞)⁻¹)) + ((N + 1 : ℕ) : ℝ≥0∞) * η
        < (1 - ((m + 1 : ℝ≥0∞)⁻¹)) + (μ (A_step j) - (1 - ((m + 1 : ℝ≥0∞)⁻¹))) :=
          ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hpart
      _ = μ (A_step j) := add_tsub_cancel_of_le hj.le
  have hG_dense : ∀ K m, Dense (G K m) := by
    intro K m; rw [Metric.dense_iff]; intro f₀ r₀ hr₀
    let ε : ℝ≥0∞ := (((m + 1 : ℕ) : ℝ≥0∞)⁻¹); let L : ℕ := 2 * (m + 1) + 1
    let c : ℝ := min (r₀ / 2) 1; have hc : 0 < c := lt_min (half_pos hr₀) zero_lt_one
    obtain ⟨h, hh_norm, hh_large⟩ :=
      hT_large (ENNReal.half_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (m + 1))))
        (by positivity : 0 < 2 * (K + 1 : ℝ) * (L : ℝ) / c)
    let f_cand : ℕ → Lp E p μ := fun j ↦ f₀ + (((j + 1 : ℝ) * (c / (L : ℝ))) • h)
    let E_hit : Set X := {x | ∃ n ≥ 1, 2 * (K + 1 : ℝ) * (L : ℝ) / c < ‖(T n h : X → E) x‖}
    let A_cand : ℕ → Set X := fun j ↦
      {x | ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n (f_cand j) : X → E) x‖}
    have hpigeon : ∃ j ∈ Finset.range L, 1 - ε < μ (A_cand j) := by
      by_contra! hall
      have hae_add : ∀ᵐ x ∂μ, ∀ (n : ℕ), ∀ j ∈ Finset.range L,
          (T n (f_cand j) : X → E) x =
            (T n f₀ : X → E) x + ((j + 1 : ℝ) * (c / (L : ℝ))) • (T n h : X → E) x := by
        rw [ae_all_iff]; intro n; refine (eventually_all_finset (Finset.range L)).mpr fun j _ ↦ ?_
        have hlin : T n (f_cand j) = T n f₀ + ((j + 1 : ℝ) * (c / (L : ℝ))) • T n h := by
          simp [f_cand, map_add, map_smul]
        filter_upwards [Lp.coeFn_add (T n f₀) (((j + 1 : ℝ) * (c / (L : ℝ))) • T n h),
          Lp.coeFn_smul ((j + 1 : ℝ) * (c / (L : ℝ))) (T n h)] with x h1 h2
        rw [hlin, h1, Pi.add_apply, h2, Pi.smul_apply]
      have hcard_ae : ∀ᵐ x ∂μ, x ∈ E_hit →
          L - 1 ≤ (Finset.filter (fun j ↦ x ∈ A_cand j) (Finset.range L)).card := by
        filter_upwards [hae_add] with x hx ⟨n, hn1, hnh⟩
        by_contra! hlt_card
        have hcompl_ge : 2 ≤ (Finset.filter (fun j ↦ x ∉ A_cand j) (Finset.range L)).card := by
          have hsum : (Finset.filter (fun j ↦ x ∈ A_cand j) (Finset.range L)).card +
              (Finset.filter (fun j ↦ x ∉ A_cand j) (Finset.range L)).card = L := by
            simp only [Finset.card_filter, ← Finset.sum_add_distrib]
            trans ∑ _j ∈ Finset.range L, 1
            · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : x ∈ A_cand j <;> simp [hj]
            · simp
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hcompl_ge
        rw [Finset.mem_filter] at hj₁ hj₂
        have hn₁ : ‖(T n (f_cand j₁) : X → E) x‖ ≤ (K + 1 : ℝ) := by
          by_contra! hgt; exact hj₁.2 ⟨n, hn1, hgt⟩
        have hn₂ : ‖(T n (f_cand j₂) : X → E) x‖ ≤ (K + 1 : ℝ) := by
          by_contra! hgt; exact hj₂.2 ⟨n, hn1, hgt⟩
        have hdiff : ‖(T n (f_cand j₁) : X → E) x - (T n (f_cand j₂) : X → E) x‖ ≤
            2 * (K + 1 : ℝ) := (norm_sub_le _ _).trans (by linarith)
        rw [hx n j₁ hj₁.1, hx n j₂ hj₂.1, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_eq_abs] at hdiff
        have hj_ge1 : (1 : ℝ) ≤ |(j₁ + 1 : ℝ) - (j₂ + 1 : ℝ)| := by
          rcases lt_or_gt_of_ne hjne with h | h
          · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]; linarith
          · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast h
            rw [abs_of_nonneg (by linarith)]; linarith
        have hstep_pos : 0 < c / (L : ℝ) := by positivity
        have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [L]; omega)
        have hlow : 2 * (K + 1 : ℝ) <
            |(j₁ + 1 : ℝ) - (j₂ + 1 : ℝ)| * (c / (L : ℝ)) * ‖(T n h : X → E) x‖ := by
          calc 2 * (K + 1 : ℝ) = (c / (L : ℝ)) * (2 * (K + 1 : ℝ) * (L : ℝ) / c) := by
                field_simp [hc.ne', hL_ne]
            _ < (c / (L : ℝ)) * ‖(T n h : X → E) x‖ := mul_lt_mul_of_pos_left hnh hstep_pos
            _ ≤ |(j₁ + 1 : ℝ) - (j₂ + 1 : ℝ)| * ((c / (L : ℝ)) * ‖(T n h : X → E) x‖) :=
                le_mul_of_one_le_left (by positivity) hj_ge1
            _ = _ := by ring
        rw [show |(j₁ + 1 : ℝ) * (c / (L : ℝ)) - (j₂ + 1 : ℝ) * (c / (L : ℝ))| =
          |(j₁ + 1 : ℝ) - (j₂ + 1 : ℝ)| * (c / (L : ℝ)) by
          rw [← sub_mul, abs_mul, abs_of_pos hstep_pos]] at hdiff
        linarith
      have hA_meas : ∀ j, MeasurableSet (A_cand j) := fun j ↦ by
        rw [show A_cand j = ⋃ n : ℕ, ⋃ (_ : n ≥ 1),
            {x | (K + 1 : ℝ) < ‖(T n (f_cand j) : X → E) x‖} by ext; simp [A_cand]]
        exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_lt measurable_const (Lp.stronglyMeasurable _).norm.measurable
      have hE_meas : MeasurableSet E_hit := by
        rw [show E_hit = ⋃ n : ℕ, ⋃ (_ : n ≥ 1),
            {x | 2 * (K + 1 : ℝ) * (L : ℝ) / c < ‖(T n h : X → E) x‖} by ext; simp [E_hit]]
        exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_lt measurable_const (Lp.stronglyMeasurable _).norm.measurable
      have hsum_ge : ((L - 1 : ℕ) : ℝ≥0∞) * μ E_hit ≤ ∑ j ∈ Finset.range L, μ (A_cand j) := by
        have hlin_ind : (fun x ↦ ((L - 1 : ℕ) : ℝ≥0∞) * E_hit.indicator (fun _ ↦ 1) x) ≤ᵐ[μ]
            (fun x ↦ ∑ j ∈ Finset.range L, (A_cand j).indicator (fun _ ↦ 1) x) := by
          filter_upwards [hcard_ae] with x hx
          by_cases hxE : x ∈ E_hit
          · simp only [hxE, indicator_of_mem, mul_one]
            have hsum_c : ∑ j ∈ Finset.range L, (A_cand j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
                ((Finset.filter (fun j ↦ x ∈ A_cand j) (Finset.range L)).card : ℝ≥0∞) := by
              rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjA : x ∈ A_cand j <;> simp [hjA]
            exact hsum_c ▸ Nat.cast_le.mpr (hx hxE)
          · simp [hxE]
        calc ((L - 1 : ℕ) : ℝ≥0∞) * μ E_hit
            = ∫⁻ x, ((L - 1 : ℕ) : ℝ≥0∞) * E_hit.indicator (fun _ ↦ 1) x ∂μ := by
              rw [lintegral_const_mul _ (measurable_const.indicator hE_meas),
                lintegral_indicator_const hE_meas 1, one_mul]
          _ ≤ ∫⁻ x, ∑ j ∈ Finset.range L, (A_cand j).indicator (fun _ ↦ 1) x ∂μ :=
              lintegral_mono_ae hlin_ind
          _ = ∑ j ∈ Finset.range L, μ (A_cand j) := by
              rw [lintegral_finsetSum (Finset.range L) fun j _ ↦
                measurable_const.indicator (hA_meas j)]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [lintegral_indicator_const (hA_meas j) 1, one_mul]
      have hnum : ((L - 1 : ℕ) : ℝ≥0∞) * (1 - ε / 2) ≤ (L : ℝ≥0∞) * (1 - ε) :=
        (mul_le_mul_right hh_large.le _).trans (hsum_ge.trans
          ((Finset.sum_le_sum fun j hj ↦ hall j hj).trans (by simp)))
      have hnum_r := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) hnum
      have hε_le1 : ε ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hε_real : ε.toReal = ((m : ℝ) + 1)⁻¹ := by
        dsimp only [ε]; rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_sub_of_le (ENNReal.half_le_self.trans hε_le1) ENNReal.one_ne_top,
        ENNReal.toReal_sub_of_le hε_le1 ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_div, ENNReal.toReal_ofNat, hε_real,
        show ((L - 1 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) by dsimp [L]; push_cast; ring,
        show (L : ℝ) = 2 * ((m : ℝ) + 1) + 1 by dsimp [L]; push_cast; ring] at hnum_r
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hdiff_alg : (2 * ((m : ℝ) + 1) + 1) * (1 - ((m : ℝ) + 1)⁻¹) -
          2 * ((m : ℝ) + 1) * (1 - ((m : ℝ) + 1)⁻¹ / 2) = -((m : ℝ) + 1)⁻¹ := by field_simp; ring
      linarith [(by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]
    obtain ⟨j, hjL, hj_large⟩ := hpigeon; have hj_lt : j < L := Finset.mem_range.mp hjL
    let S_N : ℕ → Set X := fun N ↦
      {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n (f_cand j) : X → E) x‖}
    have hA_eq : A_cand j = ⋃ N : ℕ, S_N N := by
      ext x; simp only [A_cand, S_N, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨fun ⟨n, hn1, hlt⟩ ↦ ⟨n - 1, n, ⟨hn1, by omega⟩, hlt⟩,
        fun ⟨_, n, ⟨hn1, _⟩, hlt⟩ ↦ ⟨n, hn1, hlt⟩⟩
    have ht_N : Tendsto (fun N : ℕ ↦ μ (S_N N)) atTop (nhds (μ (⋃ N : ℕ, S_N N))) :=
      tendsto_measure_iUnion_atTop fun N₁ N₂ hN x ⟨n, hn, hlt⟩ ↦ ⟨n, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Nat.add_le_add_right hN 1)⟩,
        hlt⟩
    rw [← hA_eq] at ht_N; obtain ⟨N, hN⟩ := (ht_N.eventually (Ioi_mem_nhds hj_large)).exists
    refine ⟨f_cand j, ?_, Set.mem_iUnion.mpr ⟨N, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, show f_cand j - f₀ = ((j + 1 : ℝ) * (c / (L : ℝ))) • h by
        dsimp [f_cand]; abel, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcoeff_le : (j + 1 : ℝ) * (c / (L : ℝ)) ≤ c := by
        rw [show (j + 1 : ℝ) * (c / (L : ℝ)) = c * ((j + 1 : ℝ) / (L : ℝ)) by ring]
        exact mul_le_of_le_one_right hc.le
          ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : j + 1 ≤ L)))
      calc (j + 1 : ℝ) * (c / (L : ℝ)) * ‖h‖ ≤ c * 1 :=
            mul_le_mul hcoeff_le hh_norm (norm_nonneg _) hc.le
        _ ≤ r₀ / 2 := by rw [mul_one]; exact min_le_left _ _
        _ < r₀ := half_lt_self hr₀
    · change 1 - ((m + 1 : ℝ≥0∞)⁻¹) <
        μ {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n (f_cand j) : X → E) x‖}
      dsimp only [ε] at hN; rwa [show (m + 1 : ℝ≥0∞) = ((m + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl]
  let ℱ : Set (Lp E p μ) := ⋂ p_idx : ℕ × ℕ, G p_idx.1 p_idx.2
  refine ⟨ℱ, IsGδ.iInter_of_isOpen fun p_idx ↦ isOpen_iUnion fun N ↦ hV_open p_idx.1 p_idx.2 N,
    dense_iInter_of_Gδ (fun p_idx ↦ (isOpen_iUnion fun N ↦ hV_open p_idx.1 p_idx.2 N).isGδ)
      (fun p_idx ↦ hG_dense p_idx.1 p_idx.2), fun f hf ↦ ?_⟩
  have hK_ae : ∀ K : ℕ, ∀ᵐ x ∂μ, ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖ := by
    intro K; rw [ae_iff]; by_contra hne
    have hpos : 0 < μ {x | ¬ ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖} := pos_iff_ne_zero.mpr hne
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hf ⟨K, m⟩); dsimp only at hN
    let S := {x | ∃ n ∈ Finset.Icc 1 (N + 1), (K + 1 : ℝ) < ‖(T n f : X → E) x‖}
    have hmeas_S : MeasurableSet S := by
      rw [show S = ⋃ n : ℕ, ⋃ (_ : n ∈ Finset.Icc 1 (N + 1)),
          {x | (K + 1 : ℝ) < ‖(T n f : X → E) x‖} by ext; simp [S]]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_lt measurable_const (Lp.stronglyMeasurable _).norm.measurable
    have hlt_self : μ {x | ¬ ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖} <
        μ {x | ¬ ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖} :=
      calc μ {x | ¬ ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖}
          ≤ μ (Set.univ \ S) := measure_mono fun x hx ↦
            ⟨trivial, fun ⟨n, hn, hlt⟩ ↦ hx ⟨n, (Finset.mem_Icc.mp hn).1, hlt⟩⟩
        _ = 1 - μ S := by
            rw [measure_sdiff (subset_univ _) hmeas_S.nullMeasurableSet (measure_ne_top _ _),
              measure_univ]
        _ < μ {x | ¬ ∃ n ≥ 1, (K + 1 : ℝ) < ‖(T n f : X → E) x‖} :=
            (tsub_le_tsub_left hN.le 1).trans_lt (by
              rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top
                (ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ m + 1)))]
              exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hm)
    exact hlt_self.false
  rw [← ae_all_iff] at hK_ae; filter_upwards [hK_ae] with x hx
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt c.toReal; obtain ⟨n, hn1, hnK⟩ := hx K
  calc c ≤ ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm.le
    _ < ENNReal.ofReal (K + 1 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    _ < ENNReal.ofReal ‖(T n f : X → E) x‖ :=
        (ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) < K + 1).trans hnK)).mpr hnK
    _ ≤ ⨆ n ≥ 1, ENNReal.ofReal ‖(T n f : X → E) x‖ := le_iSup₂_of_le n hn1 le_rfl

/-- Weighted Koopman linear operator `f ↦ w n • (f ∘ θ^[n])` on `Lp ℝ p μ`. -/
noncomputable def lpWeightedKoopman {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} (hθ : MeasurePreserving θ μ μ) (p : ℝ≥0∞)
    (w : ℕ → ℝ) (n : ℕ) : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ :=
  (w n) • (Lp.compMeasurePreservingₗ (E := ℝ) (p := p) ℝ (θ^[n]) (hθ.iterate n))

/-- Almost everywhere pointwise formula for `lpWeightedKoopman`. -/
theorem lpWeightedKoopman_coeFn {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} (hθ : MeasurePreserving θ μ μ) (p : ℝ≥0∞)
    (w : ℕ → ℝ) (n : ℕ) (f : Lp ℝ p μ) :
    (lpWeightedKoopman hθ p w n f : X → ℝ) =ᵐ[μ] fun x ↦ w n * (f : X → ℝ) (θ^[n] x) := by
  filter_upwards [Lp.coeFn_smul (w n) (Lp.compMeasurePreserving (E := ℝ) (p := p)
    (θ^[n]) (hθ.iterate n) f), Lp.coeFn_compMeasurePreserving f (hθ.iterate n)] with x h1 h2
  dsimp only [lpWeightedKoopman, LinearMap.smul_apply]
  rw [show (Lp.compMeasurePreservingₗ (E := ℝ) (p := p) ℝ (θ^[n]) (hθ.iterate n) f) =
    Lp.compMeasurePreserving (E := ℝ) (p := p) (θ^[n]) (hθ.iterate n) f from rfl,
    h1, Pi.smul_apply, h2, Function.comp_apply, smul_eq_mul]

/-- Continuity in measure of `lpWeightedKoopman` on `Lp ℝ p μ` (`1 ≤ p < ∞`). -/
theorem lpWeightedKoopman_continuous_in_measure {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} (hθ : MeasurePreserving θ μ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℕ → ℝ)
    (n : ℕ) (f₀ : Lp ℝ p μ) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ f in nhds f₀,
      μ {x | δ ≤ ‖(lpWeightedKoopman hθ p w n f : X → ℝ) x -
        (lpWeightedKoopman hθ p w n f₀ : X → ℝ) x‖} < η := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let C : ℝ := |w n| + 1; have hC : 0 < C := by positivity
  let η₁ : ℝ≥0∞ := min η 1; have hη₁_pos : 0 < η₁ := lt_min hη zero_lt_one
  have hη₁_top : η₁ ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  let rad : ℝ := ((δ / C) ^ p.toReal * (η₁ / 2).toReal) ^ p.toReal⁻¹
  have hrad : 0 < rad := by
    have : 0 < (η₁ / 2).toReal := ENNReal.toReal_pos (ENNReal.half_pos hη₁_pos.ne').ne'
      (ENNReal.div_ne_top hη₁_top two_ne_zero)
    positivity
  filter_upwards [Metric.ball_mem_nhds f₀ hrad] with f hf
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hmarkov := Lp.mul_meas_ge_le_pow_eNorm' (f - f₀) hp0 hp_top (ENNReal.ofReal (δ / C))
  have hnorm_sub : ENNReal.ofReal ‖f - f₀‖ ^ p.toReal ≤
      ENNReal.ofReal ((δ / C) ^ p.toReal * (η₁ / 2).toReal) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
    calc ‖f - f₀‖ ^ p.toReal ≤ rad ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) hf.le hp_pos.le
      _ = (δ / C) ^ p.toReal * (η₁ / 2).toReal := by
          dsimp only [rad]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne',
            Real.rpow_one]
  let S_pre := {x | ENNReal.ofReal (δ / C) ≤ ‖((f - f₀ : Lp ℝ p μ) : X → ℝ) x‖ₑ}
  have hpre_meas : MeasurableSet S_pre :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable _).eNorm
  have hpre_lt : μ S_pre < η₁ := by
    have hδC_pos : 0 < ENNReal.ofReal (δ / C) ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    have hδC_top : ENNReal.ofReal (δ / C) ^ p.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
    have h1 : ENNReal.ofReal (δ / C) ^ p.toReal * μ S_pre <
        ENNReal.ofReal (δ / C) ^ p.toReal * η₁ :=
      calc ENNReal.ofReal (δ / C) ^ p.toReal * μ S_pre
          ≤ ENNReal.ofReal ((δ / C) ^ p.toReal * (η₁ / 2).toReal) := hmarkov.trans hnorm_sub
        _ = ENNReal.ofReal (δ / C) ^ p.toReal * ENNReal.ofReal ((η₁ / 2).toReal) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
        _ ≤ ENNReal.ofReal (δ / C) ^ p.toReal * (η₁ / 2) :=
            mul_le_mul_right ENNReal.ofReal_toReal_le _
        _ < ENNReal.ofReal (δ / C) ^ p.toReal * η₁ :=
            ENNReal.mul_lt_mul_right hδC_pos.ne' hδC_top (ENNReal.half_lt_self hη₁_pos.ne' hη₁_top)
    exact (ENNReal.mul_lt_mul_iff_right hδC_pos.ne' hδC_top).mp h1
  have hae_sub : {x | δ ≤ ‖(lpWeightedKoopman hθ p w n f : X → ℝ) x -
      (lpWeightedKoopman hθ p w n f₀ : X → ℝ) x‖} ≤ᵐ[μ] (θ^[n] ⁻¹' S_pre) := by
    filter_upwards [lpWeightedKoopman_coeFn hθ p w n f, lpWeightedKoopman_coeFn hθ p w n f₀,
      (hθ.iterate n).quasiMeasurePreserving.ae (Lp.coeFn_sub f f₀)] with x h1 h2 h3 hx
    change δ ≤ ‖(lpWeightedKoopman hθ p w n f : X → ℝ) x -
      (lpWeightedKoopman hθ p w n f₀ : X → ℝ) x‖ at hx
    rw [h1, h2, ← mul_sub, Real.norm_eq_abs, abs_mul] at hx
    simp only [S_pre, Set.mem_preimage, Set.mem_ofPred_eq, h3, Pi.sub_apply,
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hC).mpr (hx.trans ?_))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (abs_nonneg _)
  exact ((measure_mono_ae hae_sub).trans_eq
    ((hθ.iterate n).measure_preimage hpre_meas.nullMeasurableSet)).trans_lt
    (hpre_lt.trans_le (min_le_left _ _))

/-- Realize `rokhlinSeries μ B p.toReal` as an element of `Lp ℝ p μ` with `‖H‖ ≤ 2`. -/
theorem rokhlinSeries_lp_element {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {B : ℕ → Set X} (hB_meas : ∀ n, MeasurableSet (B n)) (hB_pos : ∀ n, 0 < μ.real (B n)) :
    ∃ H : Lp ℝ p μ, ‖H‖ ≤ 2 ∧
      (H : X → ℝ) =ᵐ[μ] rokhlinSeries μ B p.toReal ∧
      ∀ᵐ x ∂μ, Summable (fun n ↦ rokhlinTerm μ B p.toReal n x) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let f : ℕ → Lp ℝ p μ := fun n ↦
    (((n + 1 : ℝ) ^ (-2 : ℝ)) * (μ.real (B n)) ^ (-p.toReal⁻¹)) •
      indicatorConstLp p (hB_meas n) (measure_ne_top μ _) (1 : ℝ)
  have hfn_norm : ∀ n, ‖f n‖ = ((n + 1 : ℝ) ^ (-2 : ℝ)) := fun n ↦ by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      MeasureTheory.norm_indicatorConstLp hp0 hp_top, norm_one, one_mul, one_div,
      mul_assoc, Real.rpow_neg (hB_pos n).le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (hB_pos n) _).ne', mul_one]
  have hsum_norm : Summable (fun n ↦ ‖f n‖) := summable_inv_sq_succ.congr fun n ↦ (hfn_norm n).symm
  let H : Lp ℝ p μ := ∑' n, f n
  obtain ⟨φ, hφ_mono, hae_φ⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp
      (hsum_norm.of_norm.hasSum.tendsto_sum_nat)).exists_seq_tendsto_ae
  have hae_term : ∀ n, (f n : X → ℝ) =ᵐ[μ] rokhlinTerm μ B p.toReal n := fun n ↦ by
    filter_upwards [Lp.coeFn_smul (((n + 1 : ℝ) ^ (-2 : ℝ)) * (μ.real (B n)) ^ (-p.toReal⁻¹))
      (indicatorConstLp p (hB_meas n) (measure_ne_top μ _) (1 : ℝ)),
      indicatorConstLp_coeFn (p := p) (hs := hB_meas n) (hμs := measure_ne_top μ _) (c := (1 : ℝ))]
      with x h1 h2
    dsimp only [f]; rw [rokhlinTerm_apply, h1, Pi.smul_apply, h2, smul_eq_mul]
  have hae_psum : ∀ m, ∀ᵐ x ∂μ, ((∑ n ∈ Finset.range (φ m), f n : Lp ℝ p μ) : X → ℝ) x =
      ∑ n ∈ Finset.range (φ m), rokhlinTerm μ B p.toReal n x := by
    intro m; induction φ m with
    | zero => filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
              rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range k, f n) (f k), ih, hae_term k]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
  rw [← ae_all_iff] at hae_psum
  have hae_both : ∀ᵐ x ∂μ, (H : X → ℝ) x = rokhlinSeries μ B p.toReal x ∧
      Summable (fun n ↦ rokhlinTerm μ B p.toReal n x) := by
    filter_upwards [hae_φ, hae_psum] with x hx_lim hx_sum
    have hterm_nn : ∀ n, 0 ≤ rokhlinTerm μ B p.toReal n x := fun n ↦ by
      rw [rokhlinTerm_apply]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hsum_enn : Tendsto (fun m ↦ ∑ n ∈ Finset.range (φ m),
        ENNReal.ofReal (rokhlinTerm μ B p.toReal n x)) atTop
        (nhds (∑' n, ENNReal.ofReal (rokhlinTerm μ B p.toReal n x))) :=
      (ENNReal.tendsto_nat_tsum _).comp hφ_mono.tendsto_atTop
    have hsum_enn2 : Tendsto (fun m ↦ ∑ n ∈ Finset.range (φ m),
        ENNReal.ofReal (rokhlinTerm μ B p.toReal n x)) atTop
        (nhds (ENNReal.ofReal ((H : X → ℝ) x))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx_lim).congr fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [hx_sum m, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hterm_nn n)]
    have hsumm : Summable (fun n ↦ rokhlinTerm μ B p.toReal n x) :=
      (ENNReal.summable_toReal (by
        rw [tendsto_nhds_unique hsum_enn hsum_enn2]; exact ENNReal.ofReal_ne_top)).congr
        fun n ↦ ENNReal.toReal_ofReal (hterm_nn n)
    refine ⟨?_, hsumm⟩; rw [rokhlinSeries_apply]
    exact tendsto_nhds_unique (hx_lim.congr fun m ↦ hx_sum m)
      (hsumm.hasSum.tendsto_sum_nat.comp hφ_mono.tendsto_atTop)
  refine ⟨H, (norm_tsum_le_tsum_norm hsum_norm).trans (by
    rw [tsum_congr hfn_norm]; exact tsum_inv_sq_succ_le_two),
    hae_both.mono fun _ h ↦ h.1, hae_both.mono fun _ h ↦ h.2⟩

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)`, `0 < r < 1`, and `1 ≤ p < 1 / r`, the set of `f ∈ L^p(X, μ)` with
`limsup_{n → ∞} n^{-r} |f(θ^n x)| = ∞` a.e. contains a dense `G_δ` subset of `L^p(X, μ)`. -/
theorem dense_gdelta_rpow_limsup_infinite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpr : p < ENNReal.ofReal r⁻¹) :
    ∃ ℱ : Set (Lp ℝ p μ), IsGδ ℱ ∧ Dense ℱ ∧
      ∀ f ∈ ℱ, ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (-r) * |(f : X → ℝ) (θ^[n] x)|)) atTop = ⊤ := by
  have hp_top : p ≠ ⊤ := ne_top_of_lt hpr
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hpr_real : p.toReal < r⁻¹ := by
    simpa [ENNReal.toReal_ofReal (inv_nonneg.mpr hr0.le)] using
      (ENNReal.toReal_lt_toReal hp_top ENNReal.ofReal_ne_top).mpr hpr
  have hexp_pos : 0 < p.toReal⁻¹ - r := sub_pos.mpr ((lt_inv_comm₀ hp_pos hr0).mp hpr_real)
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-r); let T := lpWeightedKoopman hθ.toMeasurePreserving p w
  have hT_large : ∀ {ε : ℝ≥0∞}, 0 < ε → ∀ {K : ℝ}, 0 < K →
      ∃ h : Lp ℝ p μ, ‖h‖ ≤ 1 ∧ 1 - ε < μ {x | ∃ n ≥ 1, K < ‖(T n h : X → ℝ) x‖} := by
    intro ε hε K _; let k : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
    have hk : ∀ n, 1 ≤ k n := fun _ ↦ Nat.one_le_two_pow
    obtain ⟨B, hB_meas, _, hB_err, hB_bnds⟩ := rokhlin_tower_sequence hθ hk (by omega : 2 ≤ 2)
    obtain ⟨H, hH_norm, hH_ae, hH_summ⟩ :=
      rokhlinSeries_lp_element hp_top hB_meas (fun n ↦ (hB_bnds n).1)
    let H' : Lp ℝ p μ := (2 : ℝ)⁻¹ • H
    refine ⟨H', by dsimp [H']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith, ?_⟩
    have hk_top : Tendsto k atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    have hae_hit : ∀ᵐ x ∂μ,
        ∃ j : ℕ, 1 ≤ j ∧ 2 * K < (j : ℝ) ^ (-r) * rokhlinSeries μ B p.toReal (θ^[j] x) := by
      refine rokhlinSeries_ae_gt hθ.toMeasurePreserving hk hk_top (fun n ↦ (hB_bnds n).1)
        (fun n ↦ (hB_bnds n).2) hB_err hp_pos EventuallyEq.rfl hH_summ (fun _ ↦ by positivity) ?_
      filter_upwards [(tendsto_two_pow_rpow_sub_inv_sq hexp_pos).eventually_gt_atTop (2 * K)]
        with n hn j hj
      have hjb := Finset.mem_Ico.mp hj
      have hkr : (k n : ℝ) ^ (-r) ≤ (j : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hjb.1) (Nat.cast_le.mpr hjb.2.le)
          (neg_nonpos.mpr hr0.le)
      calc 2 * K < ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ (p.toReal⁻¹ - r)) := hn
        _ = ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p.toReal⁻¹) * ((k n : ℝ) ^ (-r)) := by
            rw [Real.rpow_sub (Nat.cast_pos.mpr (hk n)), div_eq_mul_inv,
              ← Real.rpow_neg (Nat.cast_nonneg (k n))]; ring
        _ ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p.toReal⁻¹) * ((j : ℝ) ^ (-r)) :=
            mul_le_mul_of_nonneg_left hkr (by positivity)
    have hae_H' : ∀ n, ∀ᵐ x ∂μ, (T n H' : X → ℝ) x =
        (2 : ℝ)⁻¹ * ((n : ℝ) ^ (-r) * rokhlinSeries μ B p.toReal (θ^[n] x)) := fun n ↦ by
      filter_upwards [lpWeightedKoopman_coeFn hθ.toMeasurePreserving p w n H',
        (hθ.iterate n).quasiMeasurePreserving.ae (Lp.coeFn_smul (2 : ℝ)⁻¹ H),
        (hθ.iterate n).quasiMeasurePreserving.ae hH_ae] with x h1 h2 h3
      dsimp only [H', w] at h1 ⊢; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; ring
    rw [← ae_all_iff] at hae_H'
    have hfull : μ {x | ∃ n ≥ 1, K < ‖(T n H' : X → ℝ) x‖} = 1 := by
      conv_rhs => rw [← measure_univ (μ := μ)]
      refine measure_congr (eventuallyEqSet_univ.mpr ?_)
      filter_upwards [hae_hit, hae_H'] with x ⟨j, hj1, hjK⟩ hxT
      refine ⟨j, hj1, ?_⟩
      rw [hxT j, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (rokhlinSeries_nonneg μ B p.toReal (θ^[j] x))))]; linarith
    rw [hfull]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨ℱ, hℱ_gd, hℱ_dense, hℱ_sup⟩ := delJunco_rosenblatt_dense_gdelta T
    (lpWeightedKoopman_continuous_in_measure hθ.toMeasurePreserving hp_top w) hT_large
  refine ⟨ℱ, hℱ_gd, hℱ_dense, fun f hf ↦ ?_⟩
  have hae_T : ∀ n, ∀ᵐ x ∂μ, (T n f : X → ℝ) x = (n : ℝ) ^ (-r) * (f : X → ℝ) (θ^[n] x) :=
    fun n ↦ lpWeightedKoopman_coeFn hθ.toMeasurePreserving p w n f
  rw [← ae_all_iff] at hae_T
  filter_upwards [hℱ_sup f hf, hae_T] with x hx_sup hx_T
  refine limsup_eq_top_of_iSup_eq_top (fun _ ↦ ENNReal.ofReal_lt_top) (eq_top_iff.mpr ?_)
  rw [← hx_sup]; refine iSup_le fun n ↦ iSup_le fun _ ↦ le_iSup_of_le n (le_of_eq ?_)
  rw [hx_T n, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

end BaireCategoryAndDelB

end Papers.arxiv_2401_00567
