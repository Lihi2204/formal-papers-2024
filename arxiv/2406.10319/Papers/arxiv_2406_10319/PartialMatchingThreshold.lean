module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.IntegralFormulas
public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.EdgeSplit
import Papers.arxiv_2406_10319.ExpectedCountBounds
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.PartialMatchingBounds
import Papers.arxiv_2406_10319.SpacingSecondMoment
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Unmatched-Agent Threshold and Erratum 2 Witnesses (Theorem 3)

Formalizes Theorem 3 (`\label{thm3}`, `arXiv:2406.10319`, Section 1.3, lines 608–653) with the
repaired threshold `c > (1 + 1 / (2 Δ))^2`, together with the `HasConstrainedModelLaw`
distribution transfers and the Erratum 2 witnesses at `Δ = 1, c = 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators

/-! ### 1. Elementary Helpers -/

private noncomputable abbrev Lsize {n : ℕ} (z : ModelSpace n) : ℕ :=
  partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)

private abbrev unitCube (ℓ : ℕ) : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

private lemma isCompact_unitCube (ℓ : ℕ) : IsCompact (unitCube ℓ) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_unitCube (ℓ : ℕ) : MeasurableSet (unitCube ℓ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

private lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _; rw [Real.sqrt_eq_rpow])

private lemma tendsto_log_div_id : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero

private lemma tendsto_mul_exp_neg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha

private lemma integral_Icc_zero_one_comp_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, f (c * t) = c⁻¹ * ∫ η in Set.Ioc (0 : ℝ) c, f η := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le hc.le]
  exact (eq_inv_mul_iff_mul_eq₀ hc.ne').mpr <| by
    simpa only [mul_zero, mul_one, smul_eq_mul] using
      intervalIntegral.smul_integral_comp_mul_left f c (a := 0) (b := 1)

private lemma swap_prod_erase {ℓ : ℕ} (f : Fin ℓ → Fin ℓ → ℝ) :
    (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ j : Fin ℓ, ∏ i ∈ Finset.univ.erase j, f i j := by
  have hL (i : Fin ℓ) : ∏ j ∈ Finset.univ.erase i, f i j = ∏ j, if j ≠ i then f i j else 1 := by
    rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  have hR (j : Fin ℓ) : ∏ i ∈ Finset.univ.erase j, f i j = ∏ i, if j ≠ i then f i j else 1 := by
    rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext; simp [ne_comm]) fun _ _ ↦ rfl
  simp_rw [hL, hR]; exact Finset.prod_comm

private lemma factorial_div_pred_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹) = (ℓ : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]

private lemma sum_exp_neg_one_le_two (m : ℕ) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ ≤ m) :
    ∑ ℓ ∈ S, (Real.exp (-1)) ^ (m - ℓ) ≤ 2 := by
  have h1 : ∑ ℓ ∈ S, (Real.exp (-1)) ^ (m - ℓ) ≤
      ∑ k ∈ Finset.range (m + 1), (Real.exp (-1)) ^ k := by
    rw [← Finset.sum_image (f := fun k ↦ (Real.exp (-1)) ^ k)
      fun a ha b hb _ ↦ by have := hS a ha; have := hS b hb; omega]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun ℓ hℓ ↦
      Finset.mem_range.mpr (by have := hS ℓ hℓ; omega)) fun _ _ _ ↦ by positivity
  have hr : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  nlinarith only [h1, hr, geom_sum_mul (Real.exp (-1)) (m + 1),
    (by positivity : 0 ≤ ∑ k ∈ Finset.range (m + 1), (Real.exp (-1)) ^ k),
    (by positivity : 0 ≤ (Real.exp (-1)) ^ (m + 1))]

private lemma partialDiagKernel_nonneg {n ℓ : ℕ} {p : unitInterval} {x y : Fin ℓ → ℝ}
    (hx : x ∈ unitCube ℓ) (hy : y ∈ unitCube ℓ) : 0 ≤ partialDiagKernel n ℓ (p : ℝ) x y := by
  rw [partialDiagKernel_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg p.2.1 _)
    (pow_nonneg (sub_nonneg.mpr p.2.2) _)) (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg
      fun j _ ↦ sub_nonneg.mpr (mul_mem_Icc (mul_mem_Icc p.2 (hx i trivial)) (hy j trivial)).2))
    (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (sub_nonneg.mpr (mul_mem_Icc p.2 (hx i trivial)).2) _))
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sub_nonneg.mpr (mul_mem_Icc p.2 (hy j trivial)).2) _)

private lemma partialDiagIntegral_nonneg (n ℓ : ℕ) (p : unitInterval) :
    0 ≤ partialDiagIntegral n ℓ (p : ℝ) := by
  rw [partialDiagIntegral_def]
  exact setIntegral_nonneg (measurableSet_unitCube ℓ) fun _ hx ↦
    setIntegral_nonneg (measurableSet_unitCube ℓ) fun _ hy ↦ partialDiagKernel_nonneg hx hy

private lemma prod_one_sub_mul_ge_exp {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ S, x i ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-(a * ∑ i ∈ S, x i) - (1 / 2 + a) * a ^ 2 * ∑ i ∈ S, (x i) ^ 2) ≤
      ∏ i ∈ S, (1 - a * x i) := by
  refine (Real.exp_le_exp.mpr ?_).trans (Real.exp_sum .. ▸ Finset.prod_le_prod₀
    (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ exp_sub_sq_sub_cube_le_one_sub
    ⟨mul_nonneg ha.1 (hx i hi).1, (mul_le_of_le_one_right ha.1 (hx i hi).2).trans ha.2⟩)
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h3 := mul_le_mul_of_nonneg_left (show (x i) ^ 3 ≤ (x i) ^ 2 by
    simpa [pow_succ] using mul_le_of_le_one_right (sq_nonneg _) (hx i hi).2) (pow_nonneg ha.1 3)
  linarith only [h3, show -(a * x i) + -((1 / 2 + a) * a ^ 2 * (x i) ^ 2) =
    -(a * x i) - a ^ 2 * (x i) ^ 2 / 2 - a ^ 3 * (x i) ^ 2 by ring,
    show -(a * x i) + -((a * x i) ^ 2 / 2) + -(a * x i) ^ 3 =
    -(a * x i) - a ^ 2 * (x i) ^ 2 / 2 - a ^ 3 * (x i) ^ 3 by ring]

/-! ### 2. Laplace Upper Bound on `partialDiagIntegral` and Theorem 3 -/

private lemma partialDiagIntegral_le_laplace {n ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ < n)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hnp1 : 1 ≤ (n : ℝ) * (p : ℝ))
    (hpj : (p : ℝ) * ((n - ℓ : ℕ) : ℝ) ≤ Real.sqrt ((p : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) / 2) :
    partialDiagIntegral n ℓ (p : ℝ) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * Real.exp 2 *
      (Real.exp (-2 * ((n - ℓ : ℕ) : ℝ) * (Real.sqrt ((p : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) -
        (p : ℝ) * ((n - ℓ : ℕ) : ℝ) / 2)) * (24 * Real.sqrt ((n : ℝ) * (p : ℝ)))) := by
  let j : ℕ := n - ℓ; have hj1 : 1 ≤ j := Nat.sub_pos_of_lt hℓn; have hℓ1 : 1 ≤ ℓ := by omega
  let a : ℝ := (p : ℝ) * ((ℓ - 1 : ℕ) : ℝ); let b : ℝ := (p : ℝ) * (j : ℝ)
  have ha_pos : 0 < a := mul_pos hp (by exact_mod_cast (by omega : 0 < ℓ - 1))
  have hb_pos : 0 < b := mul_pos hp (by positivity)
  have hcontK : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
      partialDiagKernel n ℓ (p : ℝ) xy.1 xy.2 := by simp_rw [partialDiagKernel_def]; fun_prop
  have hinner_le : ∀ x ∈ unitCube ℓ, (∫ y in unitCube ℓ, partialDiagKernel n ℓ (p : ℝ) x y) ≤
      (p : ℝ) ^ ℓ * Real.exp 2 * (Real.exp (-(b * ∑ i : Fin ℓ, x i)) *
        (kernelF ((p : ℝ) * (∑ i : Fin ℓ, x i) + b)) ^ ℓ) := fun x hx ↦ by
    set s : ℝ := ∑ i : Fin ℓ, x i
    let g : Fin ℓ → ℝ → ℝ := fun j' t ↦ Real.exp (-(t * ((p : ℝ) * (s - x j') + b)))
    have hpt : ∀ y ∈ unitCube ℓ, partialDiagKernel n ℓ (p : ℝ) x y ≤
        (p : ℝ) ^ ℓ * Real.exp (-(b * s)) * ∏ j' : Fin ℓ, g j' (y j') := fun y hy ↦ by
      have hx1 (i) : 0 ≤ 1 - (p : ℝ) * x i := sub_nonneg.mpr (mul_mem_Icc p.2 (hx i trivial)).2
      have hy1 (j') : 0 ≤ 1 - (p : ℝ) * y j' := sub_nonneg.mpr (mul_mem_Icc p.2 (hy j' trivial)).2
      have hxy1 (i j') : 0 ≤ 1 - (p : ℝ) * x i * y j' :=
        sub_nonneg.mpr (mul_mem_Icc (mul_mem_Icc p.2 (hx i trivial)) (hy j' trivial)).2
      have hX : ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ j ≤ Real.exp (-(b * s)) :=
        (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx1 i) _) fun i _ ↦
          pow_le_pow_left₀ (hx1 i) (Real.one_sub_le_exp_neg _) j).trans_eq <| by
          simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum]; congr 1
          simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; dsimp [b, s]; ring
      have hY : (∏ i : Fin ℓ, ∏ j' ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j')) *
          (∏ j' : Fin ℓ, (1 - (p : ℝ) * y j') ^ j) ≤ ∏ j' : Fin ℓ, g j' (y j') := by
        rw [swap_prod_erase, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j' _ ↦
            mul_nonneg (Finset.prod_nonneg fun i _ ↦ hxy1 i j') (pow_nonneg (hy1 j') _)) fun j' _ ↦
          (mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ hxy1 i j') fun _ _ ↦
            Real.one_sub_le_exp_neg _) (pow_le_pow_left₀ (hy1 j') (Real.one_sub_le_exp_neg _) j)
            (pow_nonneg (hy1 j') _) (by positivity)).trans_eq <| by
            rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]; dsimp [g, b]; congr 1
            have hsj := eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ x (Finset.mem_univ j'))
            rw [Finset.sum_neg_distrib]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsj]; ring
      rw [partialDiagKernel_def, show ∀ A B C D E : ℝ,
        A * B * C * D * E = (A * B * D) * (C * E) by intros; ring]
      exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀
        (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))) hX
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx1 i) _) (by positivity)) hY
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j' _ ↦ hxy1 i j')
          (Finset.prod_nonneg fun j' _ ↦ pow_nonneg (hy1 j') _)) (by positivity)
    refine (setIntegral_mono_on ((hcontK.comp (continuous_const.prodMk
      continuous_id)).continuousOn.integrableOn_compact (isCompact_unitCube ℓ))
      ((by fun_prop : Continuous fun y : Fin ℓ → ℝ ↦ (p : ℝ) ^ ℓ * Real.exp (-(b * s)) *
        ∏ j' : Fin ℓ, g j' (y j')).continuousOn.integrableOn_compact (isCompact_unitCube ℓ))
      (measurableSet_unitCube ℓ) hpt).trans ?_
    rw [integral_const_mul, integral_cube_prod_eq_prod g, Finset.prod_congr rfl fun j' _ ↦ by
      rw [integral_Icc_eq_integral_Ioc, integral_exp_neg_mul_Ioc_zero_one]]
    exact (mul_le_mul_of_nonneg_left (prod_kernelF_le_exp_mul_pow (fun i ↦ (hx i trivial).1) hp
      hb_pos.le fun i ↦ (mul_mem_Icc p.2 (hx i trivial)).2) (by positivity)).trans_eq (by ring)
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(b * s)) * (kernelF ((p : ℝ) * s + b)) ^ ℓ
  have hf_cont : Continuous f := (Real.continuous_exp.comp (by fun_prop)).mul
    ((continuous_kernelF.comp (by fun_prop)).pow ℓ)
  have hdiag_feller : partialDiagIntegral n ℓ (p : ℝ) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * Real.exp 2 *
      ((p : ℝ) ^ ℓ * ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * f s) := by
    rw [partialDiagIntegral_def]
    refine (setIntegral_mono_on (integrableOn_integral_cube hcontK)
      (((hf_cont.comp (by fun_prop : Continuous fun x : Fin ℓ → ℝ ↦ ∑ i, x i)).const_mul
        ((p : ℝ) ^ ℓ * Real.exp 2)).continuousOn.integrableOn_compact (isCompact_unitCube ℓ))
      (measurableSet_unitCube ℓ) hinner_le).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_cube_comp_sum_le hℓ1 hf_cont.measurable
      (fun s ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (kernelF_pos _).le _))
      (((continuousOn_pow (ℓ - 1)).mul hf_cont.continuousOn).integrableOn_Icc.mono
        Ioo_subset_Icc_self le_rfl)) (by positivity)).trans_eq (by ring)
  let G : ℝ → ℝ := fun u ↦ u ^ (ℓ - 1) * Real.exp (-((j : ℝ) * u)) * (kernelF (u + b)) ^ ℓ
  have hcv : (p : ℝ) ^ ℓ * ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * f s =
      ∫ u in Set.Ioo (0 : ℝ) ((p : ℝ) * (ℓ : ℝ)), G u := by
    have hp_pow : (p : ℝ) ^ ℓ = (p : ℝ) * (p : ℝ) ^ (ℓ - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hℓ1]; rw [pow_succ']
    rw [← integral_const_mul, show ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), (p : ℝ) ^ ℓ *
        (s ^ (ℓ - 1) * f s) = (p : ℝ) * ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), G ((p : ℝ) * s) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp [G, f]; rw [hp_pow, show b * s = (j : ℝ) * ((p : ℝ) * s) by dsimp [b]; ring,
        mul_pow]; ring, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg ℓ),
      ← intervalIntegral.integral_of_le (mul_nonneg p.2.1 (Nat.cast_nonneg ℓ))]
    simpa only [smul_eq_mul, mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left G (p : ℝ) (a := 0) (b := (ℓ : ℝ))
  let H : ℝ → ℝ := fun u ↦ -(j : ℝ) * (u + a / (u + b))
  have hub_pos {u} (hu : 0 < u) : 0 < u + b := by linarith only [hb_pos, hu]
  have hH_c2 : ContDiffOn ℝ 2 H (Set.Ioi 0) := contDiffOn_const.mul (contDiffOn_id.add
    (contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) fun _ hu ↦ (hub_pos hu).ne'))
  have hH_d1 (u) (hu : u ∈ Set.Ioi (0 : ℝ)) : HasDerivAt H (-(j : ℝ) * (1 - a / (u + b) ^ 2)) u :=
    (((hasDerivAt_id' u).add ((hasDerivAt_const u a).fun_div ((hasDerivAt_id' u).add_const b)
      (hub_pos hu).ne')).const_mul (-(j : ℝ))).congr_deriv (by ring)
  have hH_d2 (u) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      HasDerivAt (deriv H) (-(j : ℝ) * (2 * a / (u + b) ^ 3)) u :=
    ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_const u a).fun_div
      (((hasDerivAt_id' u).add_const b).fun_pow 2) (pow_ne_zero 2 (hub_pos hu).ne'))).const_mul
      (-(j : ℝ))).congr_deriv (by simp only [Nat.cast_ofNat]; field_simp [(hub_pos hu).ne']; ring)
      ).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hu) fun t ht ↦
        (hH_d1 t ht).deriv)
  let u₀ : ℝ := Real.sqrt a - b
  have hu₀_ge : Real.sqrt a / 2 ≤ u₀ := by dsimp [u₀]; linarith only [hpj]
  have hu₀_pos : 0 < u₀ := (half_pos (Real.sqrt_pos.mpr ha_pos)).trans_le hu₀_ge
  have hH'0 : deriv H u₀ = 0 := by
    rw [(hH_d1 u₀ hu₀_pos).deriv]; dsimp [u₀]
    rw [sub_add_cancel, Real.sq_sqrt ha_pos.le, div_self ha_pos.ne', sub_self, mul_zero]
  let κ : ℝ := (j : ℝ) / (4 * Real.sqrt a)
  have hκ_pos : 0 < κ := div_pos (by positivity) (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha_pos))
  have hH''_κ : ∀ u ∈ Set.Ioc 0 (2 * u₀), deriv (deriv H) u ≤ -κ := fun u hu ↦ by
    rw [(hH_d2 u hu.1).deriv]
    have hcube : (u + b) ^ 3 ≤ (2 * Real.sqrt a) ^ 3 :=
      pow_le_pow_left₀ (hub_pos hu.1).le (by dsimp [u₀] at hu; linarith only [hu.2, hb_pos]) 3
    have h8 : (2 * Real.sqrt a) ^ 3 = 8 * a * Real.sqrt a := by
      rw [mul_pow, pow_succ (Real.sqrt a), Real.sq_sqrt ha_pos.le]; ring
    have hdiv : 1 / (4 * Real.sqrt a) ≤ 2 * a / (u + b) ^ 3 :=
      (div_le_div_iff₀ (by positivity) (pow_pos (hub_pos hu.1) 3)).mpr (by linarith only [hcube,
        h8])
    nlinarith only [hdiv, (by positivity : (0 : ℝ) ≤ j),
      show κ = (j : ℝ) * (1 / (4 * Real.sqrt a)) by dsimp [κ]; ring]
  have hH''_np : ∀ u ∈ Set.Ioi 0, deriv (deriv H) u ≤ 0 := fun u hu ↦
    (hH_d2 u hu).deriv ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (div_nonneg (by positivity) (pow_nonneg (hub_pos hu).le 3))
  have hint_H := integrableOn_exp_concave hH_c2 hu₀_pos hH'0 hκ_pos hH''_κ hH''_np
  have hInt_G_le : ∫ u in Set.Ioo (0 : ℝ) ((p : ℝ) * (ℓ : ℝ)), G u ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (H u) := by
    refine (setIntegral_mono_on ((((continuous_pow (ℓ - 1)).mul (Real.continuous_exp.comp
      (by fun_prop))).mul ((continuous_kernelF.comp
      (by fun_prop)).pow ℓ)).continuousOn.integrableOn_Icc.mono
      Ioo_subset_Icc_self le_rfl) (hint_H.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
      fun u hu ↦ ?_).trans (setIntegral_mono_set hint_H (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hu ↦ hu.1))
    have hub := hub_pos hu.1
    have hk1 : kernelF (u + b) ≤ 1 / (u + b) := by
      rw [kernelF_of_ne_zero hub.ne']
      exact div_le_div_of_nonneg_right (by linarith only [Real.exp_pos (-(u + b))]) hub.le
    have hpow_k : (kernelF (u + b)) ^ ℓ ≤ (1 / (u + b)) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ']
      exact (mul_le_mul (kernelF_le_one hub.le) (pow_le_pow_left₀ (kernelF_pos _).le hk1 _)
        (pow_nonneg (kernelF_pos _).le _) zero_le_one).trans_eq (one_mul _)
    have h2 : u ^ (ℓ - 1) * (kernelF (u + b)) ^ ℓ ≤ Real.exp (-((j : ℝ) * (a / (u + b)))) :=
      (mul_le_mul_of_nonneg_left hpow_k (pow_nonneg hu.1.le _)).trans <| by
        rw [← mul_pow, mul_one_div]
        exact (pow_le_pow_left₀ (div_nonneg hu.1.le hub.le) ((show u / (u + b) = 1 - b / (u + b)
          by field_simp [hub.ne']; ring) ▸ Real.one_sub_le_exp_neg _) _).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; dsimp [a, b]; ring)
    exact (by dsimp [G]; ring : G u = Real.exp (-((j : ℝ) * u)) *
      (u ^ (ℓ - 1) * (kernelF (u + b)) ^ ℓ)).trans_le ((mul_le_mul_of_nonneg_left h2
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; dsimp [H]; ring))
  have hHu₀ : H u₀ = -2 * (j : ℝ) * (Real.sqrt a - b / 2) := by
    have := (div_eq_iff (Real.sqrt_pos.mpr ha_pos).ne').mpr (Real.mul_self_sqrt ha_pos.le).symm
    dsimp [H, u₀]; rw [sub_add_cancel, this]; ring
  have hconst_le :
      Real.sqrt (2 * Real.pi / κ) + (κ * u₀)⁻¹ ≤ 24 * Real.sqrt ((n : ℝ) * (p : ℝ)) := by
    have hsqrt_np1 : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ)) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hnp1
    have ha_le : a ≤ (n : ℝ) * (p : ℝ) := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by omega : ℓ - 1 ≤ n)) p.2.1).trans_eq (mul_comm _ _)
    have hku : 1 / 8 ≤ κ * u₀ := by
      dsimp [κ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [hu₀_ge, hu₀_pos, (by exact_mod_cast hj1 : (1 : ℝ) ≤ j)]
    have hinv : (κ * u₀)⁻¹ ≤ 8 * Real.sqrt ((n : ℝ) * (p : ℝ)) :=
      ((inv_anti₀ (by norm_num) hku).trans_eq (by norm_num)).trans
        (le_mul_of_one_le_right (by norm_num) hsqrt_np1)
    have hd : 2 * Real.pi / κ ≤ (16 * Real.sqrt ((n : ℝ) * (p : ℝ))) ^ 2 := by
      have hd1 : 2 * Real.pi / κ ≤ 8 * Real.pi * Real.sqrt a := by
        dsimp [κ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        have hpi_sq : 0 ≤ Real.pi * Real.sqrt a := by positivity
        nlinarith only [(by exact_mod_cast hj1 : (1 : ℝ) ≤ j), hpi_sq]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hd1, Real.pi_le_four, Real.sqrt_le_sqrt ha_le, Real.sqrt_nonneg a,
        hsqrt_np1, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * (p : ℝ))]
    linarith only [hinv, (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq (by positivity))]
  have h_top := (hInt_G_le.trans (integral_exp_concave_le hH_c2 hu₀_pos hH'0 hκ_pos hH''_κ
    hH''_np)).trans (mul_le_mul_of_nonneg_left hconst_le (Real.exp_pos _).le)
  refine (hcv ▸ hdiag_feller).trans ?_
  rw [← hHu₀]; exact mul_le_mul_of_nonneg_left h_top (by positivity)

/-- **Theorem 3** (`\label{thm3}`, sharp threshold for fixed deficit `Δ : ℕ`):
for `Δ ≥ 1`, `c > (1 + 1/(2Δ))^2`, and `p(n) ≥ c log^2 n / n`, `P(L_n ≤ n - Δ) → 0`. -/
theorem partialStableSize_threshold_le_sub {Δ : ℕ} (hΔ : 1 ≤ Δ) {c : ℝ}
    (hc : (1 + 1 / (2 * (Δ : ℝ))) ^ 2 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ≤ n - Δ}) atTop (𝓝 0) := by
  have hc1 : 1 < c := (one_lt_pow₀ (lt_add_of_pos_right 1 (by positivity)) (by norm_num)).trans hc
  let η : ℝ := 2 * (Δ : ℝ) * (Real.sqrt c - 1) - 1
  have hη : 0 < η := by
    have hm := mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt hc) (by positivity : 0 < 2 * (Δ : ℝ))
    rw [mul_add, mul_one, mul_one_div_cancel (by positivity)] at hm; dsimp [η]; linarith only [hm]
  let δ : ℝ := min (1 / 8 : ℝ) (η / (2 * (4 * (Δ : ℝ) * Real.sqrt c + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  let γ₀ : ℝ := (1 - 2 * δ) * Real.sqrt c - 1
  have hδ_gap : 1 + δ ≤ 2 * (Δ : ℝ) * γ₀ := by
    have h1 : δ * (4 * (Δ : ℝ) * Real.sqrt c + 1) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hη])
    dsimp [γ₀, η] at *; linarith only [h1, hη,
      show δ * (4 * (Δ : ℝ) * Real.sqrt c + 1) = 4 * (Δ : ℝ) * Real.sqrt c * δ + δ by ring,
      show 2 * (Δ : ℝ) * ((1 - 2 * δ) * Real.sqrt c - 1) =
        2 * (Δ : ℝ) * (Real.sqrt c - 1) - 4 * (Δ : ℝ) * Real.sqrt c * δ by ring]
  have hγ₀_pos : 0 < γ₀ := by nlinarith only [hδ_pos, hδ_gap, (by positivity : (0 : ℝ) ≤ 2 * Δ)]
  have hlog_n_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnp_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1, hp] with n _ hpn
      exact (mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg n)).trans_eq'
        (mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)))
      (Tendsto.const_mul_atTop (by linarith only [hc1])
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_n_top))
  have hlower_tend : Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (Lsize z : ℝ) ≤ (n : ℝ) - 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      partialStableSize_lowerTail_superPoly (by norm_num : (2 : ℝ) < 3) hnp_top 0
  have hsmall_tail : Tendsto (fun n : ℕ ↦
      3 * (Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ))) + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_log_div_id.comp hnp_top).const_mul 3).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hexp_abs_tend : Tendsto (fun n : ℕ ↦ 24 * Real.sqrt ((n : ℝ) * (p n : ℝ)) *
      Real.exp (-2 * (Δ : ℝ) * δ * Real.sqrt ((n : ℝ) * (p n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_assoc] using ((tendsto_mul_exp_neg_atTop
      (by positivity : 0 < 2 * (Δ : ℝ) * δ)).comp
      (Real.tendsto_sqrt_atTop.comp hnp_top)).const_mul 24
  have hub : ∀ᶠ n : ℕ in atTop,
      (constrainedModelLaw n (p n)).real {z : ModelSpace n | Lsize z ≤ n - Δ} ≤
        (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          (Lsize z : ℝ) ≤ (n : ℝ) - 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} +
        2 * Real.exp 2 * (n : ℝ) ^ (-δ) := by
    filter_upwards [eventually_ge_atTop (max Δ 8), hp, hnp_top.eventually_ge_atTop 1,
      hlog_n_top.eventually_ge_atTop (1 / (2 * γ₀)), hlog_n_top.eventually_ge_atTop 1,
      hsmall_tail.eventually_le_const (by nlinarith only [hδ_pos, hδ_le8] :
        0 < 1 - (1 - δ / 2) ^ 2),
      (tendsto_log_div_sqrt.comp hnp_top).eventually_le_const (by positivity : 0 < δ / 3),
      hexp_abs_tend.eventually_le_const one_pos] with
      n hn_big hpn hnp1 hlog_γ hlog1 hsm hsqrt_rat h24_le
    dsimp only [Function.comp_def] at hlog_γ hlog1 hsqrt_rat
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := le_max_right Δ 8; omega : 0 < n)
    have hnp_pos : 0 < (n : ℝ) * (p n : ℝ) := by linarith only [hnp1]
    have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
    set Snp : ℝ := Real.sqrt ((n : ℝ) * (p n : ℝ))
    have hsqrt_np_ge : Real.sqrt c * Real.log n ≤ Snp := by
      rw [← Real.sqrt_sq (by linarith only [hlog1] : 0 ≤ Real.log n),
        ← Real.sqrt_mul (by linarith only [hc1] : 0 ≤ c)]
      exact Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_left hpn hn_pos.le).trans_eq'
        (mul_div_cancel₀ _ hn_pos.ne')
    have hnpow : (n : ℝ) * Real.exp (-(1 + δ) * Real.log n) = (n : ℝ) ^ (-δ) := by
      nth_rw 1 [← Real.exp_log hn_pos]; rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    have h12 : 1 ≤ 2 * γ₀ * Real.log n := (mul_le_mul_of_nonneg_left hlog_γ
      (by positivity : 0 ≤ 2 * γ₀)).trans_eq' (by field_simp)
    let jStar : ℝ := 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)
    let S : Finset ℕ :=
      (Finset.range (n + 1)).filter fun ℓ ↦ (n : ℝ) - jStar < (ℓ : ℝ) ∧ ℓ ≤ n - Δ
    have hcover : {z : ModelSpace n | Lsize z ≤ n - Δ} ⊆
        {z : ModelSpace n | (Lsize z : ℝ) ≤ (n : ℝ) - jStar} ∪
        ⋃ ℓ ∈ S, {z : ModelSpace n | Lsize z = ℓ} := fun z hz ↦ by
      by_cases hle : (Lsize z : ℝ) ≤ (n : ℝ) - jStar
      · exact Or.inl hle
      · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hz.trans (Nat.sub_le n Δ))), not_le.mp hle, hz⟩) rfl)
    have hterm_le (ℓ : ℕ) (hℓS : ℓ ∈ S) :
        (constrainedModelLaw n (p n)).real {z : ModelSpace n | Lsize z = ℓ} ≤
          Real.exp 2 * (n : ℝ) ^ (-δ) * (Real.exp (-1)) ^ (n - Δ - ℓ) := by
      have hm := (Finset.mem_filter.mp hℓS).2
      have hℓ_lt : ℓ < n := hm.2.trans_lt (Nat.sub_lt (by have := le_max_left Δ 8; omega) hΔ)
      have hℓn : ℓ ≤ n := hℓ_lt.le; let j : ℕ := n - ℓ
      have hj_lt : (j : ℝ) < jStar := by dsimp [j]; rw [Nat.cast_sub hℓn]; linarith only [hm.1]
      let Elap : ℝ := Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) - (p n : ℝ) * (j : ℝ) / 2
      have hj_div_le : ((j : ℝ) + 1) / (n : ℝ) ≤ 1 - (1 - δ / 2) ^ 2 := by
        have h1 : (j : ℝ) / n ≤ 3 * (Real.log ((n : ℝ) * p n) / ((n : ℝ) * p n)) :=
          (div_le_div_of_nonneg_right hj_lt.le hn_pos.le).trans_eq (by
            dsimp [jStar]; field_simp [hn_pos.ne', hp_pos.ne'])
        linarith only [h1, hsm, show ((j : ℝ) + 1) / n = j / n + (n : ℝ)⁻¹ by ring]
      have hℓ2 : 2 ≤ ℓ := by
        have h4 := (div_le_iff₀ hn_pos).mp (by nlinarith only [hj_div_le, hδ_pos, hδ_le8] :
          ((j : ℝ) + 1) / (n : ℝ) ≤ 1 / 4)
        have hjn : 4 * (n - ℓ + 1) ≤ n := by
          exact_mod_cast (by dsimp [j] at h4; linarith only [h4] :
            (4 : ℝ) * (((n - ℓ : ℕ) : ℝ) + 1) ≤ (n : ℝ))
        omega
      have hpj_bound : (p n : ℝ) * (j : ℝ) ≤ δ * Snp := by
        have h1 := mul_le_mul_of_nonneg_right hsqrt_rat (Real.sqrt_nonneg ((n : ℝ) * (p n : ℝ)))
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hnp_pos).ne'] at h1
        linarith only [h1, (mul_le_mul_of_nonneg_left hj_lt.le (p n).2.1).trans_eq
          (mul_div_cancel₀ _ hp_pos.ne')]
      have hsqrt_pℓ1 : (1 - δ / 2) * Snp ≤ Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) := by
        have hℓ1_eq : ((ℓ - 1 : ℕ) : ℝ) = (n : ℝ) * (1 - ((j : ℝ) + 1) / (n : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, Nat.cast_sub hℓn]
          field_simp [hn_pos.ne']; ring
        rw [← Real.sqrt_sq (by linarith only [hδ_le8] : 0 ≤ 1 - δ / 2),
          ← Real.sqrt_mul (sq_nonneg _), hℓ1_eq]
        exact Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_right
          (by linarith only [hj_div_le] : (1 - δ / 2) ^ 2 ≤ 1 - ((j : ℝ) + 1) / (n : ℝ))
          hnp_pos.le).trans_eq (by ring)
      have hpj_half : (p n : ℝ) * (j : ℝ) ≤ Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) / 2 := by
        have hdm := mul_le_mul_of_nonneg_right (by linarith only [hδ_le8] : δ ≤ (1 - δ / 2) / 2)
          (Real.sqrt_nonneg ((n : ℝ) * (p n : ℝ)))
        linarith only [hpj_bound, hsqrt_pℓ1, hdm]
      have hch_le : (n.choose ℓ : ℝ) ^ 2 ≤ Real.exp (2 * (j : ℝ) * Real.log n) := by
        rw [← Nat.choose_symm hℓn]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_le_pow n j :
          (n.choose j : ℝ) ≤ (n : ℝ) ^ j) 2).trans_eq (by
          rw [← pow_mul, ← Real.rpow_natCast,
            Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring)
      have hexp_main : 2 * (j : ℝ) * Real.log n - 2 * (j : ℝ) * Elap ≤
          -(1 + δ) * Real.log n - ((n - Δ - ℓ : ℕ) : ℝ) - 2 * (Δ : ℝ) * δ * Snp := by
        have h1 : 2 * (j : ℝ) * ((1 - δ) * Snp) ≤ 2 * (j : ℝ) * Elap := by
          dsimp [Elap]; gcongr; linarith only [hsqrt_pℓ1, hpj_bound]
        have h2 : 2 * (Δ : ℝ) * δ * Snp ≤ 2 * (j : ℝ) * δ * Snp := by
          gcongr; dsimp [j]; exact_mod_cast (by omega : Δ ≤ n - ℓ)
        have h3 : 2 * (j : ℝ) * (γ₀ * Real.log n) ≤
            2 * (j : ℝ) * ((1 - 2 * δ) * Snp - Real.log n) := by
          dsimp [γ₀]; gcongr
          nlinarith only [hsqrt_np_ge, show 0 ≤ 1 - 2 * δ by linarith only [hδ_le8]]
        have hj_split : (j : ℝ) = (Δ : ℝ) + ((n - Δ - ℓ : ℕ) : ℝ) := by
          dsimp [j]; exact_mod_cast (by omega : n - ℓ = Δ + (n - Δ - ℓ))
        linarith only [h1, h2, h3,
          (by nlinarith only [h12, Nat.cast_nonneg (α := ℝ) (n - Δ - ℓ)] :
            ((n - Δ - ℓ : ℕ) : ℝ) ≤ 2 * ((n - Δ - ℓ : ℕ) : ℝ) * (γ₀ * Real.log n)),
          (by nlinarith only [hδ_gap, hlog1] :
            (1 + δ) * Real.log n ≤ 2 * (Δ : ℝ) * (γ₀ * Real.log n)),
          show 2 * (j : ℝ) * (γ₀ * Real.log n) = 2 * (Δ : ℝ) * (γ₀ * Real.log n) +
            2 * ((n - Δ - ℓ : ℕ) : ℝ) * (γ₀ * Real.log n) by rw [hj_split]; ring]
      have hstep1 : (constrainedModelLaw n (p n)).real {z : ModelSpace n | Lsize z = ℓ} ≤
          (ℓ : ℝ) * Real.exp 2 * (24 * Snp) *
            Real.exp (2 * (j : ℝ) * Real.log n - 2 * (j : ℝ) * Elap) := by
        refine (prob_partialStableSize_eq_le hℓn (p n)).trans <| (mul_le_mul
          (mul_le_mul_of_nonneg_right hch_le (by positivity))
          (partialDiagIntegral_le_laplace hℓ2 hℓ_lt (p n) hp_pos hnp1 hpj_half)
          (partialDiagIntegral_nonneg n ℓ (p n)) (by positivity)).trans_eq ?_
        rw [← factorial_div_pred_eq (by omega : 1 ≤ ℓ), show Real.exp (2 * (j : ℝ) * Real.log n -
          2 * (j : ℝ) * Elap) = Real.exp (2 * (j : ℝ) * Real.log n) * Real.exp (-2 * (j : ℝ) *
          Elap) by rw [← Real.exp_add]; congr 1; ring]
        dsimp [j, Elap]; ring
      have hstep2 : (constrainedModelLaw n (p n)).real {z : ModelSpace n | Lsize z = ℓ} ≤
          (Real.exp 2 * (n : ℝ) ^ (-δ)) * (24 * Snp * Real.exp (-2 * (Δ : ℝ) * δ * Snp)) *
            (Real.exp (-1)) ^ (n - Δ - ℓ) :=
        hstep1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hℓn) (by positivity))
          (by positivity)) (Real.exp_le_exp.mpr hexp_main) (Real.exp_pos _).le
          (by positivity)).trans_eq (by
          rw [show -(1 + δ) * Real.log n - ((n - Δ - ℓ : ℕ) : ℝ) - 2 * (Δ : ℝ) * δ * Snp =
            -(1 + δ) * Real.log n + (((n - Δ - ℓ : ℕ) : ℝ) * (-1) + -2 * (Δ : ℝ) * δ * Snp) by
              ring, Real.exp_add, Real.exp_add, Real.exp_nat_mul, ← hnpow]; ring)
      exact hstep2.trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h24_le (by positivity)) (pow_nonneg (Real.exp_pos _).le _)
    exact ((measureReal_mono hcover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_biUnion_finset_le S _) _))).trans (add_le_add le_rfl <|
      (((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum ..).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_exp_neg_one_le_two (n - Δ) S fun ℓ hℓS ↦
          (Finset.mem_filter.mp hℓS).2.2) (by positivity)).trans_eq (by ring))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa using hlower_tend.add (((tendsto_rpow_neg_atTop hδ_pos).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * Real.exp 2)))
    (.of_forall fun _ ↦ measureReal_nonneg) hub

/-- Transfer of `partialStableSize_threshold_le_sub` to `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_threshold_le_sub {Δ : ℕ} (hΔ : 1 ≤ Δ) {c : ℝ}
    (hc : (1 + 1 / (2 * (Δ : ℝ))) ^ 2 < c) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω | partialStableSize (fun i j ↦ X n i j ω)
      (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤ n - Δ}) atTop (𝓝 0) :=
  (Papers.arxiv_2406_10319.partialStableSize_threshold_le_sub hΔ hc hp).congr fun n ↦
    ((hmodel n).measureReal_partialStableSize_eq {k : ℕ | k ≤ n - Δ}).symm

/-- **Theorem 3** (`\label{thm3}`, real deficit `Δ : ℝ`): for `Δ ≥ 1`, `c > (1 + 1/(2Δ))^2`,
and `p(n) ≥ c log^2 n / n`, `P(L_n ≤ n - Δ) → 0`. -/
theorem partialStableSize_threshold_le_sub_real {Δ : ℝ} (hΔ : 1 ≤ Δ) {c : ℝ}
    (hc : (1 + 1 / (2 * Δ)) ^ 2 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤ (n : ℝ) - Δ}) atTop (𝓝 0) := by
  let Δ₀ : ℕ := Nat.ceil Δ
  refine (partialStableSize_threshold_le_sub (Nat.one_le_ceil_iff.mpr (by linarith only [hΔ]))
    ((by gcongr; exact Nat.le_ceil Δ :
      (1 + 1 / (2 * (Δ₀ : ℝ))) ^ 2 ≤ (1 + 1 / (2 * Δ)) ^ 2).trans_lt hc) hp).congr' ?_
  filter_upwards [eventually_ge_atTop Δ₀] with n _; congr 1; ext z
  simp only [Set.mem_ofPred_eq]; change (Lsize z ≤ n - Δ₀) ↔ ((Lsize z : ℝ) ≤ (n : ℝ) - Δ)
  have hLn : Lsize z ≤ n := partialStableSize_le _ _ _
  refine ⟨fun hL ↦ by linarith only [Nat.le_ceil Δ, (by exact_mod_cast (by omega :
    Lsize z + Δ₀ ≤ n) : (Lsize z : ℝ) + (Δ₀ : ℝ) ≤ (n : ℝ))], fun hL ↦ ?_⟩
  have := Nat.ceil_le.mpr (by rw [Nat.cast_sub hLn]; linarith only [hL] :
    Δ ≤ ((n - Lsize z : ℕ) : ℝ)); omega

/-- Transfer of `partialStableSize_threshold_le_sub_real` to `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_threshold_le_sub_real {Δ : ℝ} (hΔ : 1 ≤ Δ)
    {c : ℝ} (hc : (1 + 1 / (2 * Δ)) ^ 2 < c) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω | (partialStableSize (fun i j ↦ X n i j ω)
      (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) : ℝ) ≤ (n : ℝ) - Δ}) atTop (𝓝 0) :=
  (Papers.arxiv_2406_10319.partialStableSize_threshold_le_sub_real hΔ hc hp).congr fun n ↦
    ((hmodel n).measureReal_partialStableSize_eq {k : ℕ | (k : ℝ) ≤ (n : ℝ) - Δ}).symm

/-- **Theorem 3** (`\label{thm3}`, whp complete stable matching): for `c > 9 / 4` and
`p(n) ≥ c log^2 n / n`, `P(L_n = n) → 1`. -/
theorem partialStableSize_eq_n_tendsto_one {c : ℝ} (hc : 9 / 4 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) = n}) atTop (𝓝 1) := by
  have h1m : Tendsto (fun n ↦ 1 - (constrainedModelLaw n (p n)).real
      {z : ModelSpace n | Lsize z ≤ n - 1}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (partialStableSize_threshold_le_sub (by norm_num : 1 ≤ 1) (by norm_num; exact hc) hp)
  refine h1m.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have _ := isProbabilityMeasure_constrainedModelLaw n (p n)
  have hcompl := measureReal_compl (μ := constrainedModelLaw n (p n))
    (measurable_partialStableSize n (measurableSet_singleton n))
  have hset : {z : ModelSpace n | Lsize z = n}ᶜ = {z : ModelSpace n | Lsize z ≤ n - 1} := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    have : Lsize z ≤ n := partialStableSize_le _ _ _; omega
  rw [probReal_univ] at hcompl; change (constrainedModelLaw n (p n)).real
    {z : ModelSpace n | Lsize z = n}ᶜ = 1 - (constrainedModelLaw n (p n)).real
    {z : ModelSpace n | Lsize z = n} at hcompl
  rw [hset] at hcompl
  change _ = (constrainedModelLaw n (p n)).real {z : ModelSpace n | Lsize z = n}
  linarith only [hcompl]

/-- Transfer of `partialStableSize_eq_n_tendsto_one` to `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_eq_n_tendsto_one {c : ℝ} (hc : 9 / 4 < c)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval} (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω | partialStableSize (fun i j ↦ X n i j ω)
      (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) = n}) atTop (𝓝 1) :=
  (Papers.arxiv_2406_10319.partialStableSize_eq_n_tendsto_one hc hp).congr fun n ↦
    ((hmodel n).measureReal_partialStableSize_eq {k : ℕ | k = n}).symm

/-- **Theorem 3** (`\label{thm3}`, tightness of `n - L_n`, vanishing tail form): for `c > 1`
and `p(n) ≥ c log^2 n / n`, there exists `Δ ≥ 1` with `P(L_n ≤ n - Δ) → 0`. -/
theorem partialStableSize_unmatched_tight_tendsto_zero {c : ℝ} (hc : 1 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ≤ n - Δ}) atTop (𝓝 0) := by
  have hsqrt : 1 < Real.sqrt c := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hc
  let Δ : ℕ := Nat.ceil (1 / (2 * (Real.sqrt c - 1))) + 1
  have hlt : 1 / (2 * (Real.sqrt c - 1)) < (Δ : ℝ) := by
    have := Nat.le_ceil (1 / (2 * (Real.sqrt c - 1))); push_cast [Δ]; linarith only [this]
  have h1 : 1 / (2 * (Δ : ℝ)) < Real.sqrt c - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by linarith only [hsqrt] : 0 < 2 * (Real.sqrt c - 1))).mp hlt]
  have hcΔ : (1 + 1 / (2 * (Δ : ℝ))) ^ 2 < c := by
    rw [← Real.sq_sqrt (by linarith only [hc] : 0 ≤ c)]
    nlinarith only [h1, show 0 ≤ 1 + 1 / (2 * (Δ : ℝ)) by positivity]
  exact ⟨Δ, Nat.le_add_left 1 _, partialStableSize_threshold_le_sub (Nat.le_add_left 1 _) hcΔ hp⟩

/-- Transfer of `partialStableSize_unmatched_tight_tendsto_zero` to `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_unmatched_tight_tendsto_zero {c : ℝ} (hc : 1 < c)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval} (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ Tendsto (fun n ↦ (P n).real {ω | partialStableSize (fun i j ↦ X n i j ω)
      (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤ n - Δ}) atTop (𝓝 0) := by
  obtain ⟨Δ, hΔ, ht⟩ :=
    Papers.arxiv_2406_10319.partialStableSize_unmatched_tight_tendsto_zero hc hp
  exact ⟨Δ, hΔ, ht.congr fun n ↦ ((hmodel n).measureReal_partialStableSize_eq {k | k ≤ n - Δ}).symm⟩

/-- **Theorem 3** (`\label{thm3}`, boundedness in probability of `n - L_n`): for `c > 1` and
`p(n) ≥ c log^2 n / n`, `∀ ε > 0, ∃ Δ ≥ 1, ∀ᶠ n, P(Δ ≤ n - L_n) ≤ ε`. -/
theorem partialStableSize_unmatched_tight {c : ℝ} (hc : 1 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    ∀ ε > 0, ∃ Δ : ℕ, 1 ≤ Δ ∧ ∀ᶠ n : ℕ in atTop,
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        Δ ≤ n - partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2)} ≤ ε := by
  obtain ⟨Δ, hΔ, htend⟩ := partialStableSize_unmatched_tight_tendsto_zero hc hp
  refine fun ε hε ↦ ⟨Δ, hΔ, ?_⟩
  filter_upwards [eventually_ge_atTop Δ, htend.eventually_le_const hε] with n _ hprob
  have hset : {z : ModelSpace n | Δ ≤ n - Lsize z} = {z : ModelSpace n | Lsize z ≤ n - Δ} := by
    ext z; simp only [Set.mem_ofPred_eq]; have : Lsize z ≤ n := partialStableSize_le _ _ _; omega
  rwa [hset]

/-- Transfer of `partialStableSize_unmatched_tight` to `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_unmatched_tight {c : ℝ} (hc : 1 < c)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval} (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    ∀ ε > 0, ∃ Δ : ℕ, 1 ≤ Δ ∧ ∀ᶠ n : ℕ in atTop, (P n).real {ω |
      Δ ≤ n - partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
        (fun i j ↦ A n i j ω)} ≤ ε := fun ε hε ↦ by
  obtain ⟨Δ, hΔ, hev⟩ := Papers.arxiv_2406_10319.partialStableSize_unmatched_tight hc hp ε hε
  exact ⟨Δ, hΔ, hev.mono fun n hn ↦
    (hmodel n).measureReal_partialStableSize_eq {k | Δ ≤ n - k} ▸ hn⟩

/-! ### 3. Erratum 2 Witnesses (`Δ = 1, c = 2`) -/

/-- **Erratum 2 numeric witness**: at `Δ = 1` and `c = 2`, the source's stated thresholds
`1 + 1/(2Δ)` and `(1 + 1/(2Δ))^{1/2}` are both strictly below `2`, whereas `2 < (1 + 1/(2Δ))^2`
and the line-650 exponent coefficient `2Δ + 1 - 2Δ √2 = 3 - 2√2` is strictly positive. -/
theorem theorem3_threshold_discrepancy :
    (1 : ℝ) + 1 / (2 * (1 : ℝ)) < 2 ∧ Real.sqrt (1 + 1 / (2 * (1 : ℝ))) < 2 ∧
      (2 : ℝ) < (1 + 1 / (2 * (1 : ℝ))) ^ 2 ∧
      0 < 2 * (1 : ℝ) + 1 - 2 * (1 : ℝ) * Real.sqrt 2 :=
  ⟨by norm_num, Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num), by norm_num,
    by linarith only [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)]⟩

/-- **Erratum 2 line-650 bound divergence**: at `Δ = 1, c = 2`, the heuristic bound
`n * exp (2 * (log n - √2 * log n))` from line 650 of the source proof diverges to `∞`. -/
theorem theorem3_line650_bound_tendsto_atTop :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Real.exp (2 * (1 : ℝ) * (Real.log n - Real.sqrt 2 * Real.log n)))
      atTop atTop := by
  let α : ℝ := 3 - 2 * Real.sqrt 2
  have hα_pos : 0 < α := by linarith only [theorem3_threshold_discrepancy.2.2.2]
  refine (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα_pos
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  dsimp only [Function.comp_def]
  rw [show α * Real.log n = Real.log n + 2 * (1 : ℝ) * (Real.log n - Real.sqrt 2 * Real.log n) by
    dsimp only [α]; ring, Real.exp_add, Real.exp_log hn_pos]

private lemma partialDiagKernel_pred_y_integral_ge {n : ℕ} (hn2 : 2 ≤ n) (p : unitInterval)
    (hp_pos : 0 < (p : ℝ)) (hp_sixth : (p : ℝ) ≤ 1 / 6) {sLo sHi : ℝ} (hsLo_pos : 0 < sLo)
    (hsLo_sq : ((n - 1 : ℕ) : ℝ) ≤ sLo ^ 2)
    (hquad : 2 / ((n - 1 : ℕ) : ℝ) * ((p : ℝ) * sHi) ^ 2 ≤ 1)
    (hpsLo_ge : Real.log n ≤ (p : ℝ) * sLo)
    (hpsHi_le : (p : ℝ) * sHi ≤ Real.sqrt 2 * Real.log n + 1)
    (hℓsLo_le : ((n - 1 : ℕ) : ℝ) / sLo ≤ Real.sqrt 2 * Real.log n)
    {x : Fin (n - 1) → ℝ} (hx : x ∈ unitCube (n - 1))
    (hs_lo : sLo ≤ ∑ i, x i) (hs_hi : ∑ i, x i ≤ sHi)
    (hssq : sumSqSpacing (fun i ↦ x i / ∑ j, x j) ≤ 3 / ((n - 1 : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) * ((∑ i, x i) ^ (n - 1))⁻¹ ≤
      ∫ y in unitCube (n - 1), partialDiagKernel n (n - 1) (p : ℝ) x y := by
  let ℓ : ℕ := n - 1; have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; omega
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set s : ℝ := ∑ i : Fin ℓ, x i; have hs_pos : 0 < s := hsLo_pos.trans_le hs_lo
  have hs1_pos : 0 < s + 1 := by linarith only [hs_pos]
  have hp_half : (p : ℝ) ≤ 1 / 2 := by linarith only [hp_sixth]
  have hssq_x : ∑ i : Fin ℓ, (x i) ^ 2 ≤ 3 / (ℓ : ℝ) * s ^ 2 := by
    rw [sumSqSpacing_def] at hssq; simp_rw [div_pow, ← Finset.sum_div] at hssq
    rwa [div_le_iff₀ (sq_pos_of_pos hs_pos)] at hssq
  have hX_lb_n : Real.exp (-2) * (n : ℝ) ^ (-Real.sqrt 2) ≤ ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) := by
    have hcomb : (1 / 2 + (p : ℝ)) * (p : ℝ) ^ 2 * ∑ i : Fin ℓ, (x i) ^ 2 ≤ 1 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hp_sixth]) (sq_nonneg _)) hssq_x
        (by positivity) (by positivity)).trans <| (show (1 / 2 + 1 / 6 : ℝ) * (p : ℝ) ^ 2 *
          (3 / (ℓ : ℝ) * s ^ 2) = 2 / (ℓ : ℝ) * ((p : ℝ) * s) ^ 2 by ring).trans_le <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hs_hi p.2.1) 2) (by positivity)).trans hquad
    refine le_trans ?_ (prod_one_sub_mul_ge_exp Finset.univ (fun i _ ↦ hx i trivial)
      ⟨p.2.1, hp_half⟩)
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr <| by
      linarith only [hpsHi_le, mul_le_mul_of_nonneg_left hs_hi p.2.1, hcomb]
  let FY : (Fin ℓ → ℝ) → ℝ := fun y ↦ (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i,
    (1 - (p : ℝ) * x i * y j)) * ∏ j : Fin ℓ, (1 - (p : ℝ) * y j)
  let g : Fin ℓ → ℝ → ℝ := fun _j t ↦
    Real.exp (-((p : ℝ) * (s + 1) * t) - 3 / (ℓ : ℝ) * ((p : ℝ) * (s + 1) * t) ^ 2)
  have hprod_y : ∀ y ∈ unitCube ℓ, ∏ j : Fin ℓ, g j (y j) ≤ FY y := fun y hy ↦ by
    dsimp [FY]; rw [swap_prod_erase, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    have hyj := hy j trivial; set ay : ℝ := (p : ℝ) * y j
    have hay : ay ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨mul_nonneg p.2.1 hyj.1, (mul_le_of_le_one_right p.2.1 hyj.2).trans hp_half⟩
    have hpy : Real.exp (-ay - (1 / 2 + ay) * ay ^ 2) ≤ 1 - ay :=
      (by ring : -ay - (1 / 2 + ay) * ay ^ 2 = -ay - ay ^ 2 / 2 - ay ^ 3) ▸
        exp_sub_sq_sub_cube_le_one_sub hay
    have hoff : Real.exp (-(ay * ∑ i ∈ Finset.univ.erase j, x i) -
        (1 / 2 + ay) * ay ^ 2 * ∑ i ∈ Finset.univ.erase j, (x i) ^ 2) ≤
        ∏ i ∈ Finset.univ.erase j, (1 - (p : ℝ) * x i * y j) :=
      (prod_one_sub_mul_ge_exp (Finset.univ.erase j) (fun i _ ↦ hx i trivial)
        hay).trans_eq (Finset.prod_congr rfl fun i _ ↦ by dsimp [ay]; ring)
    have h1s : 1 ≤ s ^ 2 / (ℓ : ℝ) := (le_div_iff₀ hℓ_pos).mpr
      (by simpa only [one_mul] using hsLo_sq.trans (pow_le_pow_left₀ hsLo_pos.le hs_lo 2))
    have hx2 : ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 ≤ ∑ i : Fin ℓ, (x i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
        fun i _ _ ↦ sq_nonneg (x i)
    have h1_sum : 1 + ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 ≤ 4 / (ℓ : ℝ) * (s + 1) ^ 2 := by
      linarith only [h1s, hssq_x, hx2, mul_le_mul_of_nonneg_left
        (by nlinarith only [hs_pos] : s ^ 2 ≤ (s + 1) ^ 2) (by positivity : (0 : ℝ) ≤ 4 / ℓ),
        show s ^ 2 / (ℓ : ℝ) + 3 / (ℓ : ℝ) * s ^ 2 = 4 / (ℓ : ℝ) * s ^ 2 by ring]
    have hquad_y : (1 / 2 + ay) * ay ^ 2 * (1 + ∑ i ∈ Finset.univ.erase j, (x i) ^ 2) ≤
        3 / (ℓ : ℝ) * ((p : ℝ) * (s + 1) * y j) ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only
        [(mul_le_of_le_one_right p.2.1 hyj.2).trans hp_sixth] : 1 / 2 + ay ≤ 2 / 3)
        (sq_nonneg _)) h1_sum (by positivity) (by positivity)).trans <|
        ((show (2 / 3 : ℝ) * ay ^ 2 * (4 / (ℓ : ℝ) * (s + 1) ^ 2) =
          (8 / 3 : ℝ) / (ℓ : ℝ) * ((p : ℝ) * (s + 1) * y j) ^ 2 by dsimp [ay]; ring).trans_le
          (mul_le_mul_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)))
    refine le_trans ?_ (mul_le_mul hoff hpy (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦
      sub_nonneg.mpr (mul_mem_Icc (mul_mem_Icc p.2 (hx i trivial)) hyj).2))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsum_x : ∑ i ∈ Finset.univ.erase j, x i ≤ s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦ (hx i trivial).1
    linarith only [mul_le_mul_of_nonneg_left hsum_x hay.1, hquad_y,
      show (p : ℝ) * (s + 1) * y j = ay * s + ay by dsimp [ay]; ring,
      show (1 / 2 + ay) * ay ^ 2 * (1 + ∑ i ∈ Finset.univ.erase j, (x i) ^ 2) =
        (1 / 2 + ay) * ay ^ 2 * ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 +
          (1 / 2 + ay) * ay ^ 2 by ring]
  have he_n_inv : Real.exp (-((p : ℝ) * (s + 1))) ≤ (n : ℝ)⁻¹ :=
    (Real.exp_le_exp.mpr (neg_le_neg (hpsLo_ge.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hs_lo]) p.2.1)))).trans_eq (by rw [Real.exp_neg, Real.exp_log hn_pos])
  have hn_mem : (n : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨inv_nonneg.mpr hn_pos.le, by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)⟩
  have hint_1d (j : Fin ℓ) : ((p : ℝ) * (s + 1))⁻¹ *
      (Real.exp (-2 / (n : ℝ)) * Real.exp (-12 / (ℓ : ℝ))) ≤ ∫ t in Set.Icc (0 : ℝ) 1, g j t := by
    have hps1_pos : 0 < (p : ℝ) * (s + 1) := mul_pos hp_pos hs1_pos
    have h1e_half : (1 / 2 : ℝ) ≤ 1 - Real.exp (-((p : ℝ) * (s + 1))) := by
      linarith only [he_n_inv, hn_mem.2]
    have h1e_lb : Real.exp (-2 / (n : ℝ)) ≤ 1 - Real.exp (-((p : ℝ) * (s + 1))) := by
      linarith only [show Real.exp (-2 / (n : ℝ)) ≤ 1 - (n : ℝ)⁻¹ by
        simpa [div_eq_mul_inv] using exp_neg_two_mul_le_one_sub hn_mem, he_n_inv]
    have hexp_ge : Real.exp (-12 / (ℓ : ℝ)) ≤
        Real.exp (-2 * (3 / (ℓ : ℝ)) / (1 - Real.exp (-((p : ℝ) * (s + 1))))) :=
      Real.exp_le_exp.mpr <| by
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6 / (ℓ : ℝ))
          (by norm_num) h1e_half
        linarith only [hdiv, show -12 / (ℓ : ℝ) = -(12 / (ℓ : ℝ)) by ring,
          show -2 * (3 / (ℓ : ℝ)) / (1 - Real.exp (-((p : ℝ) * (s + 1)))) =
            -(6 / (ℓ : ℝ) / (1 - Real.exp (-((p : ℝ) * (s + 1))))) by ring,
          show 6 / (ℓ : ℝ) / (1 / 2 : ℝ) = 12 / (ℓ : ℝ) by ring]
    dsimp [g]
    rw [integral_Icc_zero_one_comp_mul hps1_pos fun η ↦ Real.exp (-η - 3 / (ℓ : ℝ) * η ^ 2)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul h1e_lb hexp_ge (Real.exp_pos _).le
      (by linarith only [h1e_half])).trans (integral_exp_neg_sub_sq_Ioc_ge hps1_pos
        (by positivity))) (inv_nonneg.mpr hps1_pos.le)
  have hs_shift : Real.exp (-((ℓ : ℝ) / sLo)) * (s ^ ℓ)⁻¹ ≤ ((s + 1) ^ ℓ)⁻¹ := by
    have h2 : ((s + 1) / s) ^ ℓ ≤ Real.exp ((ℓ : ℝ) / sLo) :=
      ((pow_le_pow_left₀ (by positivity) ((show (s + 1) / s = s⁻¹ + 1 by
        field_simp [hs_pos.ne']; ring) ▸ Real.add_one_le_exp _) _).trans_eq
        (by rw [← Real.exp_nat_mul, ← div_eq_mul_inv])).trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left hℓ_pos.le hsLo_pos hs_lo))
    rw [Real.exp_neg, show ((s + 1) ^ ℓ)⁻¹ = (s / (s + 1)) ^ ℓ * (s ^ ℓ)⁻¹ by
      rw [div_pow]; field_simp [hs_pos.ne', hs1_pos.ne']]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ (pow_pos (div_pos hs1_pos hs_pos) _)
      h2).trans_eq (by rw [← inv_pow, inv_div])) (by positivity)
  have hpow_y : Real.exp (-14) * (n : ℝ) ^ (-Real.sqrt 2) * (s ^ ℓ)⁻¹ ≤ (p : ℝ) ^ ℓ *
      (((p : ℝ) * (s + 1))⁻¹ * (Real.exp (-2 / (n : ℝ)) * Real.exp (-12 / (ℓ : ℝ)))) ^ ℓ := by
    have h1 : Real.exp (-14) ≤ (Real.exp (-2 / (n : ℝ)) * Real.exp (-12 / (ℓ : ℝ))) ^ ℓ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have hℓn : (ℓ : ℝ) ≤ (n : ℝ) := by dsimp [ℓ]; exact_mod_cast Nat.sub_le n 1
      have h2n := (show (-2 : ℝ) = (n : ℝ) * (-2 / (n : ℝ)) by
        field_simp [hn_pos.ne']).trans_le (mul_le_mul_of_nonpos_right hℓn
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le))
      exact Real.exp_le_exp.mpr <| by
        linarith only [h2n, show (ℓ : ℝ) * (-12 / (ℓ : ℝ)) = -12 by field_simp [hℓ_pos.ne']]
    have h3 : (n : ℝ) ^ (-Real.sqrt 2) ≤ Real.exp (-((ℓ : ℝ) / sLo)) := by
      rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith only [hℓsLo_le])
    rw [mul_pow, ← mul_assoc ((p : ℝ) ^ ℓ), show (p : ℝ) ^ ℓ * ((p : ℝ) * (s + 1))⁻¹ ^ ℓ =
      ((s + 1) ^ ℓ)⁻¹ by rw [inv_pow, mul_pow]; field_simp [hp_pos.ne']]
    exact ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans
      hs_shift) (Real.exp_pos _).le).trans_eq' (by ring)).trans ((mul_le_mul_of_nonneg_right h1
      (by positivity)).trans_eq (by ring))
  have hLHS_eq : ∫ y in unitCube ℓ, partialDiagKernel n ℓ (p : ℝ) x y =
      (1 - (p : ℝ)) * (∏ i : Fin ℓ, (1 -
        (p : ℝ) * x i)) * ((p : ℝ) ^ ℓ * ∫ y in unitCube ℓ, FY y) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitCube ℓ) fun y _ ↦ ?_
    rw [partialDiagKernel_def, show n - ℓ = 1 by dsimp [ℓ]; omega]
    simp_rw [one_pow, pow_one]; dsimp [FY]; ring
  have hmono : ∫ y in unitCube ℓ, (∏ j : Fin ℓ, g j (y j)) ≤ ∫ y in unitCube ℓ, FY y :=
    setIntegral_mono_on ((by fun_prop : Continuous fun y : Fin ℓ → ℝ ↦
      ∏ j : Fin ℓ, g j (y j)).continuousOn.integrableOn_compact (isCompact_unitCube ℓ))
      ((by dsimp [FY]; fun_prop : Continuous FY).continuousOn.integrableOn_compact
        (isCompact_unitCube ℓ)) (measurableSet_unitCube ℓ) hprod_y
  rw [integral_cube_prod_eq_prod g] at hmono
  have hy_lb : Real.exp (-14) * (n : ℝ) ^ (-Real.sqrt 2) * (s ^ ℓ)⁻¹ ≤
      (p : ℝ) ^ ℓ * ∫ y in unitCube ℓ, FY y :=
    hpow_y.trans (mul_le_mul_of_nonneg_left (((show (((p : ℝ) * (s + 1))⁻¹ *
      (Real.exp (-2 / (n : ℝ)) * Real.exp (-12 / (ℓ : ℝ)))) ^ ℓ = ∏ _j : Fin ℓ,
      ((p : ℝ) * (s + 1))⁻¹ * (Real.exp (-2 / (n : ℝ)) * Real.exp (-12 / (ℓ : ℝ))) by
      simp).trans_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      hint_1d j)).trans hmono) (pow_nonneg p.2.1 _))
  rw [hLHS_eq, show (1 / 2 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) * (s ^ ℓ)⁻¹ =
      (1 / 2 : ℝ) * (Real.exp (-2) * (n : ℝ) ^ (-Real.sqrt 2)) *
        (Real.exp (-14) * (n : ℝ) ^ (-Real.sqrt 2) * (s ^ ℓ)⁻¹) by
    rw [show Real.exp (-16) = Real.exp (-2) * Real.exp (-14) by rw [← Real.exp_add]; norm_num,
      show (n : ℝ) ^ (-2 * Real.sqrt 2) = (n : ℝ) ^ (-Real.sqrt 2) * (n : ℝ) ^ (-Real.sqrt 2) by
        rw [← Real.rpow_add hn_pos]; congr 1; ring]
    ring]
  exact mul_le_mul (mul_le_mul (by linarith only [hp_sixth]) hX_lb_n (by positivity)
    (by linarith only [hp_sixth])) hy_lb (by positivity) (mul_nonneg (by linarith only [hp_sixth])
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (mul_mem_Icc p.2 (hx i trivial)).2))

/-- **Erratum 2 first-moment divergence at `ℓ = n - 1`, `c = 2`**: the sequence
`p₂ n = max 0 (min 1 (2 log^2 n / n))` eventually equals `2 log^2 n / n`, and the
`(6.5)`/`(15.01)` union-bound term at `ℓ = n - 1` diverges to `∞`. -/
theorem theorem3_firstMoment_ell_pred_tendsto_atTop :
    let p₂ : ℕ → unitInterval := fun n ↦
      ⟨max 0 (min 1 (2 * (Real.log n) ^ 2 / (n : ℝ))),
        le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    (∀ᶠ n : ℕ in atTop, 2 * (Real.log n) ^ 2 / (n : ℝ) = (p₂ n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n.choose (n - 1) : ℝ) ^ 2 * ((n - 1).factorial : ℝ) *
        partialDiagIntegral n (n - 1) (p₂ n : ℝ)) atTop atTop := by
  let p₂ : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 (2 * (Real.log n) ^ 2 / (n : ℝ))),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hp2_tend : Tendsto (fun n : ℕ ↦ 2 * (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_log_pow_div_nat 2).const_mul 2
  have hp2_eq : ∀ᶠ n : ℕ in atTop, 2 * (Real.log n) ^ 2 / (n : ℝ) = (p₂ n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hp2_tend.eventually_le_const one_pos] with n _ hle1
    change 2 * (Real.log n) ^ 2 / (n : ℝ) = max 0 (min 1 (2 * (Real.log n) ^ 2 / (n : ℝ)))
    rw [min_eq_right hle1, max_eq_right (by positivity)]
  refine ⟨hp2_eq, ?_⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpred_top : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ hn ↦ by omega⟩
  have hinter_prob_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (uniformSpacingsLaw (n - 1)).real
      {v | maxSpacing v ≤ ((n - 1 : ℕ) : ℝ)⁻¹ *
          Real.log (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ)) ∧
        sumSqSpacing v ≤ 3 / ((n - 1 : ℕ) : ℝ)} := by
    have hsum1 : Tendsto (fun n : ℕ ↦
        (1 - (uniformSpacingsLaw (n - 1)).real {v | maxSpacing v ≤ ((n - 1 : ℕ) : ℝ)⁻¹ *
          Real.log (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ))}) +
        (1 - (uniformSpacingsLaw (n - 1)).real {v | sumSqSpacing v ≤ 3 / ((n - 1 : ℕ) : ℝ)}))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((maxSpacing_upperTail_tendsto_one
        hlog_top).1.comp hpred_top)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (prob_sumSqSpacing_le_three_div_tendsto_one.comp hpred_top))
    filter_upwards [eventually_ge_atTop 2,
      hsum1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hsub
    have _ := isProbabilityMeasure_uniformSpacingsLaw (by omega : 1 ≤ n - 1)
    let A : Set (Fin (n - 1) → ℝ) := {v | maxSpacing v ≤ ((n - 1 : ℕ) : ℝ)⁻¹ *
      Real.log (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ))}
    let B : Set (Fin (n - 1) → ℝ) := {v | sumSqSpacing v ≤ 3 / ((n - 1 : ℕ) : ℝ)}
    have hA : MeasurableSet A := measurableSet_le measurable_maxSpacing measurable_const
    have hB : MeasurableSet B := measurableSet_le measurable_sumSqSpacing measurable_const
    have h1 := measureReal_compl (μ := uniformSpacingsLaw (n - 1)) hA
    have h2 := measureReal_compl (μ := uniformSpacingsLaw (n - 1)) hB
    have h12 := measureReal_compl (μ := uniformSpacingsLaw (n - 1)) (hA.inter hB)
    have hu := Set.compl_inter A B ▸ measureReal_union_le (μ := uniformSpacingsLaw (n - 1)) Aᶜ Bᶜ
    rw [probReal_univ] at h1 h2 h12; change (1 / 2 : ℝ) ≤ (uniformSpacingsLaw (n - 1)).real (A ∩ B)
    linarith only [h1, h2, h12, hu, hsub]
  have hquad_tend : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (tendsto_log_pow_div_nat 2).const_mul 2) (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1r : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith only [h1r] : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ))).trans_eq (by ring)
  let α : ℝ := 3 - 2 * Real.sqrt 2
  have hα_pos : 0 < α := by linarith only [theorem3_threshold_discrepancy.2.2.2]
  let C_const : ℝ := Real.exp (-16) / (16 * Real.sqrt 2)
  have hgrow : Tendsto (fun n : ℕ ↦ C_const * ((n : ℝ) ^ α / Real.log n)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ α) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(isLittleO_log_rpow_atTop hα_pos).tendsto_div_nhds_zero,
        eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦
          div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)⟩
    exact Tendsto.const_mul_atTop (by positivity) (((tendsto_inv_nhdsGT_zero.comp h1).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp [inv_div])
  have hlb_ev : ∀ᶠ n : ℕ in atTop, C_const * ((n : ℝ) ^ α / Real.log n) ≤
      (n.choose (n - 1) : ℝ) ^ 2 * ((n - 1).factorial : ℝ) *
        partialDiagIntegral n (n - 1) (p₂ n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10, hp2_eq,
      hp2_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 6),
      hlog_top.eventually_ge_atTop 10,
      (tendsto_log_div_id.comp hlog_top).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 10),
      hquad_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
      (tendsto_log_pow_div_nat 2).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hinter_prob_ge] with n hn10 hp2 hpn6 hlog10 hlog_rat hquad_le hlog2_le hinter_p
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith
    let ℓ : ℕ := n - 1; have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; omega
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hn10_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hℓ_ge9 : (9 / 10 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
      dsimp [ℓ]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith only [hn10_r]
    have hℓ_le_n : (ℓ : ℝ) ≤ (n : ℝ) := by dsimp [ℓ]; exact_mod_cast Nat.sub_le n 1
    have hp_eq : (p₂ n : ℝ) = 2 * (Real.log n) ^ 2 / (n : ℝ) := hp2.symm
    have hp_pos : 0 < (p₂ n : ℝ) := by rw [hp_eq]; positivity
    let sLo : ℝ := (n : ℝ) / (Real.sqrt 2 * Real.log n)
    let sHi : ℝ := sLo + (n : ℝ) / (2 * (Real.log n) ^ 2)
    have hsLo_pos : 0 < sLo := by positivity
    have hsLo_lt_sHi : sLo < sHi := lt_add_of_pos_right sLo (by positivity)
    have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsHi_ub : sHi ≤ (107 / 140 : ℝ) * ((n : ℝ) / Real.log n) := by
      have h1 : 1 / Real.sqrt 2 ≤ 5 / 7 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hsqrt2_gt])
      have h2 : 1 / (2 * Real.log n) ≤ 1 / 20 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog10])
      have heq : sHi = ((n : ℝ) / Real.log n) * (1 / Real.sqrt 2 + 1 / (2 * Real.log n)) := by
        dsimp [sHi, sLo]; field_simp [hlog_pos.ne', hsqrt2_ne]
      rw [heq]; nlinarith only [h1, h2, div_nonneg hn_pos.le hlog_pos.le]
    have hlog_ℓ_ge1 : 1 ≤ Real.log ℓ := Real.log_exp 1 ▸ (Real.log_lt_log (Real.exp_pos 1)
      (by linarith only [Real.exp_one_lt_d9, hℓ_ge9, hn10_r])).le
    have hlog_ω₂_gt1 : 1 < Real.log ((ℓ : ℝ) * Real.log ℓ) := Real.log_exp 1 ▸
      Real.log_lt_log (Real.exp_pos 1) (by
        nlinarith only [Real.exp_one_lt_d9, hℓ_ge9, hn10_r, hlog_ℓ_ge1])
    have hsHi_le_max : sHi ≤ (ℓ : ℝ) / Real.log ((ℓ : ℝ) * Real.log ℓ) := by
      have hω_ub : Real.log ((ℓ : ℝ) * Real.log ℓ) ≤ (11 / 10 : ℝ) * Real.log n := by
        have h1 := Real.log_le_log (mul_pos hℓ_pos (by linarith only [hlog_ℓ_ge1]))
          (mul_le_mul hℓ_le_n (Real.log_le_log hℓ_pos hℓ_le_n)
            (by linarith only [hlog_ℓ_ge1]) hn_pos.le)
        rw [Real.log_mul hn_pos.ne' hlog_pos.ne'] at h1
        linarith only [h1, (div_le_iff₀ hlog_pos).mp hlog_rat]
      exact hsHi_ub.trans ((mul_le_mul_of_nonneg_right (by norm_num : (107 / 140 : ℝ) ≤ 9 / 11)
        (by positivity)).trans ((le_div_iff₀ (by linarith only [hlog_ω₂_gt1])).mpr
        (((mul_le_mul_of_nonneg_left hω_ub (by positivity)).trans_eq
          (by field_simp [hlog_pos.ne'])).trans hℓ_ge9)))
    have hsLo_sq : (ℓ : ℝ) ≤ sLo ^ 2 := hℓ_le_n.trans <| by
      dsimp [sLo]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith only [(div_le_iff₀ hn_pos).mp hlog2_le, hn_pos]
    have hpsLo_eq : (p₂ n : ℝ) * sLo = Real.sqrt 2 * Real.log n := by
      rw [hp_eq]; dsimp [sLo]; field_simp [hn_pos.ne', hlog_pos.ne', hsqrt2_ne]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpsHi_eq : (p₂ n : ℝ) * sHi = Real.sqrt 2 * Real.log n + 1 := by
      dsimp [sHi]; rw [mul_add, hpsLo_eq, show (p₂ n : ℝ) * ((n : ℝ) / (2 * (Real.log n) ^ 2)) = 1
        by rw [hp_eq]; field_simp [hn_pos.ne', hlog_pos.ne']]
    have hquad : 2 / (ℓ : ℝ) * ((p₂ n : ℝ) * sHi) ^ 2 ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
        rw [hpsHi_eq]; nlinarith only [hsqrt2_lt, hlog10] : (p₂ n : ℝ) * sHi ≤ 2 * Real.log n) 2)
        (by positivity)).trans_eq (show 2 / (ℓ : ℝ) * (2 * Real.log n) ^ 2 =
        8 * ((Real.log n) ^ 2 / ((n - 1 : ℕ) : ℝ)) by dsimp [ℓ]; ring)).trans
        ((mul_le_mul_of_nonneg_left hquad_le (by norm_num)).trans_eq (by norm_num))
    have hℓsLo_le : (ℓ : ℝ) / sLo ≤ Real.sqrt 2 * Real.log n := (div_le_div_of_nonneg_right
      hℓ_le_n hsLo_pos.le).trans_eq (by dsimp [sLo]; field_simp [hlog_pos.ne'])
    let E : Set (Fin ℓ → ℝ) := {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * Real.log ℓ) ∧
      sumSqSpacing v ≤ 3 / (ℓ : ℝ)}
    have hmE : MeasurableSet E := (measurableSet_le measurable_maxSpacing measurable_const).inter
      (measurableSet_le measurable_sumSqSpacing measurable_const)
    let C_n : ℝ := (1 / 2 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2)
    let h : ℝ → (Fin ℓ → ℝ) → ℝ := fun s v ↦ if sLo ≤ s ∧ s ≤ sHi ∧ v ∈ E then (s ^ ℓ)⁻¹ else 0
    have hh_meas : Measurable (fun q : ℝ × (Fin ℓ → ℝ) ↦ h q.1 q.2) :=
      Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter (hmE.preimage measurable_snd)))
        (measurable_fst.pow_const ℓ).inv measurable_const
    have hh_nn (s v) : 0 ≤ h s v := by
      dsimp [h]; split_ifs with hc
      exacts [inv_nonneg.mpr (pow_nonneg (hsLo_pos.trans_le hc.1).le _), le_rfl]
    have hint_h :
        IntegrableOn (fun x : Fin ℓ → ℝ ↦ h (∑ i, x i) (fun j ↦ x j / ∑ i, x i)) (unitCube ℓ) := by
      have hms : Measurable fun x : Fin ℓ → ℝ ↦ ∑ i, x i :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      refine (integrableOn_const (C := (sLo ^ ℓ)⁻¹)
        (isCompact_unitCube ℓ).measure_lt_top.ne).mono' (hh_meas.comp (hms.prodMk
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).div hms))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube ℓ)] with x _
      rw [Real.norm_of_nonneg (hh_nn _ _)]; dsimp [h]; split_ifs with hc
      exacts [inv_anti₀ (pow_pos hsLo_pos _) (pow_le_pow_left₀ hsLo_pos.le hc.1 _), by positivity]
    have hdiag_ge : C_n * ∫ x in unitCube ℓ, h (∑ i, x i) (fun j ↦ x j / ∑ i, x i) ≤
        partialDiagIntegral n ℓ (p₂ n : ℝ) := by
      rw [partialDiagIntegral_def, ← integral_const_mul]
      refine setIntegral_mono_on (hint_h.const_mul C_n) (integrableOn_integral_cube
        (by simp_rw [partialDiagKernel_def]; fun_prop)) (measurableSet_unitCube ℓ) fun x hx ↦ ?_
      dsimp [h]; split_ifs with hc
      · exact partialDiagKernel_pred_y_integral_ge (by omega) (p₂ n) hp_pos
          (by rw [hp_eq]; exact hpn6) hsLo_pos hsLo_sq hquad
          (by rw [hpsLo_eq]; exact le_mul_of_one_le_left hlog_pos.le (by linarith only [hsqrt2_gt]))
          hpsHi_eq.le hℓsLo_le hx hc.1 hc.2.1 hc.2.2.2
      · rw [mul_zero]; exact setIntegral_nonneg (measurableSet_unitCube ℓ) fun _ hy ↦
          partialDiagKernel_nonneg hx hy
    let φ : ℝ → ℝ := fun s ↦
      s ^ (ℓ - 1) * ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ)
    have hrhs_eq : ∀ s ∈ Set.Ioo sLo sHi, φ s = s⁻¹ * (uniformSpacingsLaw ℓ).real E :=
        fun s hs ↦ by
      have hs_pos : 0 < s := hsLo_pos.trans hs.1
      have hs_inv_le : (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * Real.log ℓ) ≤ s⁻¹ := by
        have := (le_div_iff₀ (by linarith only [hlog_ω₂_gt1])).mp (hs.2.le.trans hsHi_le_max)
        rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ hℓ_pos hs_pos]; linarith only [this]
      have hcongr_v : (fun v : Fin ℓ → ℝ ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) =
          E.indicator (fun _ ↦ (s ^ ℓ)⁻¹) := by
        ext v; dsimp [h]; by_cases hv : v ∈ E
        · simp [hv, hv.1.trans hs_inv_le, hs.1.le, hs.2.le]
        · simp [hv]
      dsimp [φ]; rw [hcongr_v, integral_indicator hmE, setIntegral_const, smul_eq_mul,
        show s ^ ℓ = s ^ (ℓ - 1) * s by conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ]]
      field_simp [hs_pos.ne']
    have hrhs_int : IntegrableOn φ (Set.Ioo (0 : ℝ) (ℓ : ℝ)) := by
      refine (integrableOn_const (C := sLo⁻¹) measure_Ioo_lt_top.ne).mono'
        ((continuous_pow (ℓ - 1)).measurable.stronglyMeasurable.mul
          (StronglyMeasurable.integral_prod_right (Measurable.ite (measurableSet_le
            (measurable_maxSpacing.comp measurable_snd) measurable_fst.inv) hh_meas
            measurable_const).stronglyMeasurable)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; dsimp [φ]
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hs.1.le _)
        (integral_nonneg fun v ↦ by split_ifs; exacts [hh_nn s v, le_rfl]))]
      by_cases hs_lo : sLo ≤ s
      · have hint_v : ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) ≤
            (s ^ ℓ)⁻¹ := (integral_mono_of_nonneg (ae_of_all _ fun v ↦ by
            split_ifs; exacts [hh_nn s v, le_rfl]) (integrable_const ((s ^ ℓ)⁻¹))
            (ae_of_all _ fun v ↦ by dsimp [h]; split_ifs <;>
              first | exact le_rfl | exact inv_nonneg.mpr (pow_nonneg hs.1.le _))).trans_eq
            (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
        refine (mul_le_mul_of_nonneg_left hint_v (pow_nonneg hs.1.le _)).trans ((by
          rw [show s ^ ℓ = s ^ (ℓ - 1) * s by conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ]]
          field_simp [hs.1.ne'] : s ^ (ℓ - 1) * (s ^ ℓ)⁻¹ = s⁻¹).trans_le
            (inv_anti₀ hsLo_pos hs_lo))
      · have : (fun v ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) = fun _ ↦ 0 := by
          ext v; dsimp [h]; split_ifs <;> simp_all
        rw [this, integral_zero, mul_zero]; exact inv_nonneg.mpr hsLo_pos.le
    have hIoo_ge : (1 / 2 : ℝ) * Real.log (sHi / sLo) ≤ ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), φ s :=
      (mul_le_mul_of_nonneg_right hinter_p (Real.log_nonneg ((one_le_div hsLo_pos).mpr
        hsLo_lt_sHi.le))).trans ((by rw [setIntegral_congr_fun measurableSet_Ioo hrhs_eq,
          integral_mul_const, integral_Ioo_inv_eq_log hsLo_pos hsLo_lt_sHi.le, mul_comm] :
          (uniformSpacingsLaw ℓ).real E * Real.log (sHi / sLo) =
            ∫ s in Set.Ioo sLo sHi, φ s).trans_le (setIntegral_mono_set hrhs_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; dsimp [φ]
        exact mul_nonneg (pow_nonneg hs.1.le _) (integral_nonneg fun v ↦ by
          split_ifs; exacts [hh_nn s v, le_rfl])) (.of_forall fun s hs ↦
        ⟨hsLo_pos.trans hs.1, hs.2.trans (hsHi_le_max.trans_lt (div_lt_self hℓ_pos hlog_ω₂_gt1))⟩)))
    have hdiag : ((n - 2).factorial : ℝ)⁻¹ *
          ((1 / 4 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) * Real.log (sHi / sLo)) ≤
        partialDiagIntegral n ℓ (p₂ n : ℝ) :=
      ((by dsimp [C_n]; rw [show ℓ - 1 = n - 2 by dsimp [ℓ]; omega]; ring : _ = C_n *
        (((ℓ - 1).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) * Real.log (sHi / sLo)))).trans_le
        (by gcongr)).trans <| (congrArg (C_n * ·) (integral_cube_comp_sum_normalize_eq hℓ1
          hh_meas hh_nn hint_h).symm).trans_le hdiag_ge
    have hlog_ratio : 1 / (2 * Real.sqrt 2 * Real.log n) ≤ Real.log (sHi / sLo) := by
      have hrat : sHi / sLo = 1 + 1 / (Real.sqrt 2 * Real.log n) := by
        dsimp [sHi, sLo]; field_simp [hn_pos.ne', hlog_pos.ne', hsqrt2_ne]
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact ((one_div_le_one_div_of_le (by positivity) (by nlinarith only [hsqrt2_gt, hlog10] :
        1 + Real.sqrt 2 * Real.log n ≤ 2 * Real.sqrt 2 * Real.log n)).trans_eq (by
        rw [hrat]; field_simp [(by positivity : 0 < Real.sqrt 2 * Real.log n)]; ring)).trans
        (Real.one_sub_inv_le_log_of_pos (div_pos (hsLo_pos.trans hsLo_lt_sHi) hsLo_pos))
    have hch_eq : (n.choose (n - 1) : ℝ) = (n : ℝ) := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]
    have hfac_eq : ((n - 1).factorial : ℝ) * (((n - 2).factorial : ℝ)⁻¹) = ((n - 1 : ℕ) : ℝ) := by
      have h := factorial_div_pred_eq (by omega : 1 ≤ n - 1)
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith only [hn10_r]
    have hrpow_eq : (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (-2 * Real.sqrt 2) = (n : ℝ) ^ α := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]; congr 1
      dsimp [α]; ring
    have hmid : (n : ℝ) ^ 2 * ((n : ℝ) / 2) *
        ((1 / 4 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) *
          (1 / (2 * Real.sqrt 2 * Real.log n))) ≤
        (n.choose (n - 1) : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) *
          ((1 / 4 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) *
            Real.log (sHi / sLo)) := by
      rw [hch_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn_half (by positivity))
        (mul_le_mul_of_nonneg_left hlog_ratio (by positivity)) (by positivity) (by positivity)
    exact (by dsimp [C_const]; rw [← hrpow_eq]; ring : C_const * ((n : ℝ) ^ α / Real.log n) =
      (n : ℝ) ^ 2 * ((n : ℝ) / 2) * ((1 / 4 : ℝ) * Real.exp (-16) * (n : ℝ) ^ (-2 * Real.sqrt 2) *
        (1 / (2 * Real.sqrt 2 * Real.log n)))).trans_le <|
      (hmid.trans_eq (by rw [← hfac_eq]; ring)).trans
        (mul_le_mul_of_nonneg_left hdiag (by positivity))
  exact tendsto_atTop_mono' atTop hlb_ev hgrow

end Papers.arxiv_2406_10319
