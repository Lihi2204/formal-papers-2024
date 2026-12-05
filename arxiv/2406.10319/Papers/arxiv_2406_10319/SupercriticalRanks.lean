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

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.PartialMatchingThreshold
import Papers.arxiv_2406_10319.RankGenerating
import Papers.arxiv_2406_10319.RankTailBounds
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Lower Total-Rank Bound (Theorem 5 (i))

Formalizes Theorem 5 Part (i) of Boris Pittel, `arXiv:2406.10319`
(`main.tex`, lines 902–927): in the supercritical regime
`p(n) ≥ c log^2 n / n` with `c > 9 / 4`, for every `0 < ε < 1`,
`Q_n^{(-)} ≥ (1 - ε) n log n` and `R_n^{(-)} ≥ (1 - ε) n log n` with high probability,
together with `HasConstrainedModelLaw` distribution transfers.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

/-! ### 1. Deterministic `ℓ = n` Lower-Tail Integral Bounds -/

private lemma supercritical_small_u_integral_le {n : ℕ} (hn : 1 ≤ n) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∫ u in Set.Ioc 0 u₀, u ^ (n - 1) * (Real.exp 2 * (kernelF u) ^ n) ≤
      Real.exp 2 * u₀ * (1 - Real.exp (-u₀)) ^ (n - 1) := by
  have hcont : Continuous fun u : ℝ ↦ u ^ (n - 1) * (Real.exp 2 * (kernelF u) ^ n) :=
    (continuous_id.pow (n - 1)).mul (continuous_const.mul (continuous_kernelF.pow n))
  have hpt : ∀ u ∈ Set.Ioc 0 u₀,
      u ^ (n - 1) * (Real.exp 2 * (kernelF u) ^ n) ≤
        Real.exp 2 * (1 - Real.exp (-u₀)) ^ (n - 1) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hpow : u ^ (n - 1) * (kernelF u) ^ n ≤ (1 - Real.exp (-u₀)) ^ (n - 1) := by
      nth_rw 2 [show n = (n - 1) + 1 by omega]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have hkf : u * kernelF u = 1 - Real.exp (-u) := by
        rw [kernelF_of_ne_zero hu_pos.ne', mul_div_cancel₀ _ hu_pos.ne']
      rw [hkf]
      have h1e_nn : 0 ≤ 1 - Real.exp (-u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le))
      have h1e_le : 1 - Real.exp (-u) ≤ 1 - Real.exp (-u₀) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hu.2)) 1
      have hpow_le : (1 - Real.exp (-u)) ^ (n - 1) ≤ (1 - Real.exp (-u₀)) ^ (n - 1) :=
        pow_le_pow_left₀ h1e_nn h1e_le (n - 1)
      exact (mul_le_of_le_one_right (pow_nonneg h1e_nn _) (kernelF_le_one hu_pos.le)).trans
        hpow_le
    calc u ^ (n - 1) * (Real.exp 2 * (kernelF u) ^ n)
        = Real.exp 2 * (u ^ (n - 1) * (kernelF u) ^ n) := by ring
      _ ≤ Real.exp 2 * (1 - Real.exp (-u₀)) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos 2).le
  have hmono := setIntegral_mono_on (hcont.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne)
    measurableSet_Ioc hpt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₀.le, sub_zero, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

private theorem supercritical_tail_term_le {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (p : unitInterval) (hp_pos : 0 < (p : ℝ)) (hu₀_lt : (k : ℝ) / (n : ℝ) < (p : ℝ) * (n : ℝ))
    (hkn : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n) :
    (n.choose n : ℝ) ^ 2 * (n.factorial : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ ((n - n) ^ 2) *
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ Finset.Icc n k, (rankGenPoly n (p : ℝ) x y).coeff (m - n)) *
            (∏ i : Fin n, (1 - (p : ℝ) * x i) ^ (n - n)) *
            (∏ j : Fin n, (1 - (p : ℝ) * y j) ^ (n - n)) ≤
      (Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 3 *
        (1 - Real.exp (-((k : ℝ) / (n : ℝ)))) ^ (n - 1) := by
  let p₀ : ℝ := p; let u₀ : ℝ := (k : ℝ) / (n : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := hn1.trans hnk
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hp₀_pos : 0 < p₀ := hp_pos
  have hu₀_pos : 0 < u₀ := div_pos hk_pos hn_pos
  let B₁ (u : ℝ) := Real.exp 2 * (kernelF u) ^ n
  let B₂ (u : ℝ) := Real.exp 2 * (kernelF u₀) ^ n * u₀ ^ ((n : ℤ) - (k : ℤ)) *
    Real.exp ((k : ℝ) * ((n : ℝ) - 1) / (n : ℝ)) * u ^ (k - n) *
    Real.exp (-((n : ℝ) - 1) * u)
  let gTail (u : ℝ) := if u ≤ u₀ then B₁ u else B₂ u
  let Cube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let Iy (x : Fin n → ℝ) := ∫ y in Cube,
    (∑ m ∈ Finset.Icc n k, (rankGenPoly n p₀ x y).coeff (m - n)) *
      (∏ i : Fin n, (1 - p₀ * x i) ^ (n - n)) * (∏ j : Fin n, (1 - p₀ * y j) ^ (n - n))
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB1_cont : Continuous B₁ := continuous_const.mul (continuous_kernelF.pow n)
  have hB2_cont : Continuous B₂ := by dsimp only [B₂]; fun_prop
  have hgTail_meas : Measurable gTail :=
    Measurable.ite measurableSet_Iic hB1_cont.measurable hB2_cont.measurable
  have hB1_nn (u : ℝ) : 0 ≤ B₁ u := mul_nonneg (by positivity) (pow_nonneg (kernelF_pos _).le _)
  have hB2_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ B₂ u := by
    have := kernelF_pos u₀; dsimp only [B₂]; positivity
  have hgTail_nn (u : ℝ) : 0 ≤ gTail u := by
    dsimp only [gTail]; split_ifs with h
    exacts [hB1_nn u, hB2_nn (lt_trans hu₀_pos (not_le.mp h)).le]
  have hgTail_le_sum {u : ℝ} (hu : 0 ≤ u) : gTail u ≤ B₁ u + B₂ u := by
    dsimp only [gTail]; split_ifs <;> [linarith only [hB2_nn hu]; linarith only [hB1_nn u]]
  have hpt : ∀ x ∈ Cube, Iy x ≤ gTail (p₀ * ∑ i : Fin n, x i) := fun x hx ↦ by
    set u : ℝ := p₀ * ∑ i : Fin n, x i; dsimp only [gTail]; split_ifs with hu
    · refine (rankTail_lower_inner_y_le le_rfl hnk p hp_pos hx zero_lt_one le_rfl).trans_eq ?_
      dsimp only [B₁, u, p₀]
      rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, one_zpow]
      simp only [one_mul, mul_one, sub_self, neg_zero, zero_mul, Real.exp_zero]
    · have hu_pos : 0 < u := hu₀_pos.trans (not_le.mp hu)
      refine (rankTail_lower_inner_y_le le_rfl hnk p hp_pos hx (div_pos hu₀_pos hu_pos)
        ((div_le_one hu_pos).mpr (not_le.mp hu).le)).trans_eq ?_
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_sub, ← Nat.cast_sub hnk, zpow_natCast,
        show -((n : ℝ) - 1 - u₀ / u * ((n : ℝ) - 1)) * (p : ℝ) * ∑ i, x i =
          (k : ℝ) * ((n : ℝ) - 1) / (n : ℝ) + -((n : ℝ) - 1) * u by
            rw [mul_assoc, show (p : ℝ) * ∑ i, x i = u from rfl]
            dsimp only [u₀]; field_simp [hu_pos.ne', hn_pos.ne']; ring,
        Real.exp_add, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
        show (p : ℝ) * (u₀ / u) * ∑ i, x i = u₀ by
          rw [show (p : ℝ) * (u₀ / u) * ∑ i, x i = (u₀ / u) * u by dsimp only [u]; ring,
            div_mul_cancel₀ _ hu_pos.ne']]
      dsimp only [B₂, p₀]; ring
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (n - 1) * gTail u) (Set.Ioo 0 (p₀ * n)) := by
    refine (((continuous_id.pow (n - 1)).mul (hB1_cont.add
        hB2_cont)).continuousOn.integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl).mono'
      ((measurable_id.pow_const (n - 1)).mul hgTail_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (hgTail_nn u))]
    exact mul_le_mul_of_nonneg_left (hgTail_le_sum hu.1.le) (pow_nonneg hu.1.le _)
  have hint_cube_rhs : IntegrableOn (fun x : Fin n → ℝ ↦ gTail (p₀ * ∑ i, x i)) Cube := by
    have hsum_cont : Continuous fun x : Fin n → ℝ ↦ ∑ i, x i := by fun_prop
    have hdom_c : Continuous fun x : Fin n → ℝ ↦ B₁ (p₀ * ∑ i, x i) + B₂ (p₀ * ∑ i, x i) :=
      (hB1_cont.comp (continuous_const.mul hsum_cont)).add
        (hB2_cont.comp (continuous_const.mul hsum_cont))
    refine (hdom_c.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono' (hgTail_meas.comp
      (measurable_const.mul hsum_cont.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x hx
    rw [Real.norm_of_nonneg (hgTail_nn _)]
    exact hgTail_le_sum (mul_nonneg p.2.1 (Finset.sum_nonneg fun i _ ↦ (hx i trivial).1))
  have hx_int_le : ∫ x in Cube, Iy x ≤ ((n - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(n : ℤ)) *
      ∫ u in Set.Ioo 0 (p₀ * n), u ^ (n - 1) * gTail u :=
    (setIntegral_mono_on (integrableOn_rankTail_lower_cube n k n p₀) hint_cube_rhs
      hmeasCube hpt).trans ((integral_cube_comp_sum_le (f := fun s ↦ gTail (p₀ * s)) hn1
      (hgTail_meas.comp (measurable_const.mul measurable_id)) (fun s ↦ hgTail_nn _)
      (integrableOn_Ioo_scale_mul_left hn1 hp_pos hint_u)).trans_eq
      (by rw [integral_Ioo_scale_mul_left hn1 hp_pos hint_u]; ring))
  have hi₁ : IntegrableOn (fun u ↦ u ^ (n - 1) * gTail u) (Set.Ioc 0 u₀) :=
    hint_u.mono_set fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_lt hu₀_lt⟩
  have hsplit_int : ∫ u in Set.Ioo 0 (p₀ * n), u ^ (n - 1) * gTail u =
      (∫ u in Set.Ioc 0 u₀, u ^ (n - 1) * B₁ u) +
      (∫ u in Set.Ioo u₀ (p₀ * n), u ^ (n - 1) * B₂ u) := by
    have hdisj : Disjoint (Set.Ioc 0 u₀) (Set.Ioo u₀ (p₀ * n)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
    rw [show Set.Ioo 0 (p₀ * n) = Set.Ioc 0 u₀ ∪ Set.Ioo u₀ (p₀ * n) by
          ext u; exact ⟨fun h ↦ (le_or_gt u u₀).imp (fun h1 ↦ ⟨h.1, h1⟩) (fun h1 ↦ ⟨h1, h.2⟩),
            fun h ↦ h.elim (fun a ↦ ⟨a.1, a.2.trans_lt hu₀_lt⟩)
              (fun a ↦ ⟨hu₀_pos.trans a.1, a.2⟩)⟩,
        setIntegral_union hdisj measurableSet_Ioo hi₁
          (hint_u.mono_set fun _ h ↦ ⟨hu₀_pos.trans h.1, h.2⟩)]
    exact congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by dsimp only [gTail]; simp [hu.2])
      (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [gTail]; simp [not_le.mpr hu.1])
  have h1e_nn : 0 ≤ 1 - Real.exp (-u₀) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu₀_pos.le))
  have hI₁_le : ∫ u in Set.Ioc 0 u₀, u ^ (n - 1) * B₁ u ≤
      Real.exp 2 * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1) := by
    have hu₀_le_n2 : u₀ ≤ (n : ℝ) ^ 2 := hu₀_lt.le.trans (by nlinarith only [p.2.2,
      (by exact_mod_cast hn1 : (1 : ℝ) ≤ n), hn_pos])
    refine (supercritical_small_u_integral_le hn1 hu₀_pos).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀_le_n2 (Real.exp_pos 2).le)
      (pow_nonneg h1e_nn _)).trans_eq (by ring)
  have hI₂_le : ∫ u in Set.Ioo u₀ (p₀ * n), u ^ (n - 1) * B₂ u ≤
      2 * Real.exp 3 * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1) := by
    have heq_B2 : ∫ u in Set.Ioo u₀ (p₀ * n), u ^ (n - 1) * B₂ u = Real.exp 2 *
        (((kernelF ((k : ℝ) / (n : ℝ))) ^ n * ((k : ℝ) / (n : ℝ)) ^ ((n : ℤ) - (k : ℤ)) *
          Real.exp ((k : ℝ) * ((n : ℝ) - 1) / (n : ℝ))) *
          ∫ u in Set.Ioo ((k : ℝ) / (n : ℝ)) (p₀ * n),
            u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_; dsimp only [B₂, u₀]
      rw [show k - 1 = (n - 1) + (k - n) by omega, pow_add]; ring
    have hgam := rankTail_gamma_piece_le (j := 0) (p := p₀) (a := u₀) (b := p₀ * n)
      hn1 hnk hn rfl p.2.1 hu₀_pos.le
    dsimp only [u₀] at hgam
    rw [Nat.cast_zero, mul_zero, add_zero, zero_div, add_zero, one_zpow, mul_one] at hgam
    have hpow_n : (1 - Real.exp (-u₀)) ^ n ≤ (1 - Real.exp (-u₀)) ^ (n - 1) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]; rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h1e_nn _) (by linarith [Real.exp_pos (-u₀)])
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
    have hratio_le : ((n : ℝ) / ((n : ℝ) - 1)) ^ k ≤ (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
        rw [show (n : ℝ) / ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) + 1 by
          field_simp [hn1_pos.ne']; ring]
        exact Real.add_one_le_exp _
      refine ((pow_le_pow_left₀ (by positivity) h1 k).trans_eq (by
        rw [← Real.exp_nat_mul]; congr 1; ring)).trans ((Real.exp_le_exp.mpr hkn).trans_eq ?_)
      rw [show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have hstep : 2 * Real.exp 1 * (1 - Real.exp (-u₀)) ^ n * ((n : ℝ) / ((n : ℝ) - 1)) ^ k ≤
        2 * Real.exp 1 * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1) := by
      calc 2 * Real.exp 1 * (1 - Real.exp (-u₀)) ^ n * ((n : ℝ) / ((n : ℝ) - 1)) ^ k
          ≤ 2 * Real.exp 1 * (1 - Real.exp (-u₀)) ^ (n - 1) * (n : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_n (by positivity)) hratio_le
              (by positivity) (by positivity)
        _ = 2 * Real.exp 1 * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1) := by ring
    refine (heq_B2.le.trans (mul_le_mul_of_nonneg_left (hgam.trans hstep)
      (Real.exp_pos 2).le)).trans_eq ?_
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]; ring
  have hfac_eq : (n.factorial : ℝ) * (((n - 1).factorial : ℝ)⁻¹) = n := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
  have hp_pow : p₀ ^ n * p₀ ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_natCast p₀ n, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero]
  have hint_nn : 0 ≤ ∫ x in Cube, Iy x := setIntegral_nonneg hmeasCube fun x hx ↦
    setIntegral_nonneg hmeasCube fun y hy ↦ mul_nonneg (mul_nonneg (Finset.sum_nonneg fun m _ ↦
      coeff_rankGenPoly_nonneg p.2 (fun i ↦ hx i trivial) (fun j ↦ hy j trivial) (m - n))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr (by
        nlinarith [p.2.1, p.2.2, (hx i trivial).1, (hx i trivial).2])) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sub_nonneg.mpr (by
        nlinarith [p.2.1, p.2.2, (hy j trivial).1, (hy j trivial).2])) _)
  have hint_comb : ∫ x in Cube, Iy x ≤ ((n - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(n : ℤ)) *
      ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1)) :=
    hx_int_le.trans (mul_le_mul_of_nonneg_left
      (by rw [hsplit_int]; linarith only [hI₁_le, hI₂_le]) (by positivity))
  have hpre_eq : (n.choose n : ℝ) ^ 2 * (n.factorial : ℝ) * p₀ ^ n *
      (1 - p₀) ^ ((n - n) ^ 2) = (n.factorial : ℝ) * p₀ ^ n := by
    rw [Nat.choose_self, Nat.sub_self]; simp
  rw [hpre_eq]
  refine (mul_le_mul_of_nonneg_left hint_comb (by positivity)).trans_eq ?_
  rw [show (n.factorial : ℝ) * p₀ ^ n * (((n - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(n : ℤ)) *
        ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1))) =
      ((n.factorial : ℝ) * ((n - 1).factorial : ℝ)⁻¹) * (p₀ ^ n * p₀ ^ (-(n : ℤ))) *
        ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * (1 - Real.exp (-u₀)) ^ (n - 1)) by ring,
    hfac_eq, hp_pow, mul_one]
  dsimp only [u₀]; ring

/-! ### 2. Asymptotic Decay Helpers -/

private lemma one_sub_exp_neg_div_pow_le {n k : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hk : (k : ℝ) ≤ (1 - ε) * (n : ℝ) * Real.log n) :
    (1 - Real.exp (-((k : ℝ) / (n : ℝ)))) ^ (n - 1) ≤ Real.exp (-(1 / 2) * (n : ℝ) ^ ε) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hkn_le : (k : ℝ) / (n : ℝ) ≤ (1 - ε) * Real.log n :=
    (div_le_iff₀ hn_pos).mpr (by linarith only [hk])
  have hexp_lb : (n : ℝ) ^ (-(1 - ε)) ≤ Real.exp (-((k : ℝ) / (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hkn_le])
  have h1e_nn : 0 ≤ 1 - Real.exp (-((k : ℝ) / (n : ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hpow : (1 - Real.exp (-((k : ℝ) / (n : ℝ)))) ^ (n - 1) ≤
      Real.exp (-((n - 1 : ℕ) : ℝ) * Real.exp (-((k : ℝ) / (n : ℝ)))) := by
    refine (pow_le_pow_left₀ h1e_nn (Real.one_sub_le_exp_neg _) (n - 1)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith only [hn2']
  have hmul_lb : (1 / 2) * (n : ℝ) ^ ε ≤ ((n - 1 : ℕ) : ℝ) * Real.exp (-((k : ℝ) / (n : ℝ))) := by
    have hrpow : (n : ℝ) * (n : ℝ) ^ (-(1 - ε)) = (n : ℝ) ^ ε := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (1 / 2) * (n : ℝ) ^ ε
        = ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 - ε)) := by rw [← hrpow]; ring
      _ ≤ ((n - 1 : ℕ) : ℝ) * Real.exp (-((k : ℝ) / (n : ℝ))) :=
          mul_le_mul hn_half hexp_lb (Real.rpow_pos_of_pos hn_pos _).le (Nat.cast_nonneg _)
  exact hpow.trans (Real.exp_le_exp.mpr (by linarith only [hmul_lb]))

private lemma tendsto_nat_pow_three_mul_exp_neg_half_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.exp (-(1 / 2) * (n : ℝ) ^ ε)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / ε) (1 / 2) (by norm_num)).comp
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hn_pos.le, show ε * (3 / ε) = ((3 : ℕ) : ℝ) by
    rw [Nat.cast_ofNat]; field_simp [hε.ne'], Real.rpow_natCast]

/-! ### 3. Theorem 5 Part (i): Supercritical Lower Total-Rank Bounds -/

/-- Lower-tail bound for `minTotalRankLeft` in the supercritical regime `p(n) ≥ c log^2 n / n`
with `c > 9 / 4`: for every `0 < ε < 1`, `P(Q_n^{(-)} ≤ ⌊(1 - ε) n log n⌋) → 0`. -/
theorem minTotalRankLeft_supercritical_lowerTail {c ε : ℝ} (hc : 9 / 4 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ≤
          Nat.floor ((1 - ε) * (n : ℝ) * Real.log n)}) atTop (𝓝 0) := by
  let C₀ : ℝ := Real.exp 2 + 2 * Real.exp 3
  let Ev (n : ℕ) : Set (ModelSpace n) := {z | minTotalRankLeft (Function.curry z.1)
    (Function.curry z.2.1) (Function.curry z.2.2) ≤
      Nat.floor ((1 - ε) * (n : ℝ) * Real.log n)}
  let tailTerm (n : ℕ) : ℝ :=
    (1 - (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) = n}) +
      C₀ * (n : ℝ) ^ 3 * Real.exp (-(1 / 2) * (n : ℝ) ^ ε)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ (constrainedModelLaw n (p n)).real (Ev n) ∧
      (constrainedModelLaw n (p n)).real (Ev n) ≤ tailTerm n := by
    filter_upwards [eventually_ge_atTop 2, hp, hlog_top.eventually_gt_atTop 1,
      hlog_top.eventually_ge_atTop (1 / (1 - ε))] with n hn2 hpn hlog1 hlog_eps
    have _ := isProbabilityMeasure_constrainedModelLaw n (p n)
    refine ⟨measureReal_nonneg, ?_⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog1
    have hc_pos : 0 < c := by linarith only [hc]
    have hp_pos : 0 < (p n : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos hc_pos (sq_pos_of_pos hlog_pos)) hn_pos) hpn
    have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    set k := Nat.floor ((1 - ε) * (n : ℝ) * Real.log n)
    have hnk : n ≤ k := by
      refine Nat.le_floor ?_
      have h1 : 1 ≤ (1 - ε) * Real.log n := (div_le_iff₀' h1mε_pos).mp hlog_eps
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * ((1 - ε) * Real.log n) := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = (1 - ε) * (n : ℝ) * Real.log n := by ring
    have hk_ub : (k : ℝ) ≤ (1 - ε) * (n : ℝ) * Real.log n :=
      Nat.floor_le (by positivity)
    have hu₀_lt : (k : ℝ) / (n : ℝ) < (p n : ℝ) * (n : ℝ) := by
      have hkn_le : (k : ℝ) / (n : ℝ) ≤ (1 - ε) * Real.log n :=
        (div_le_iff₀ hn_pos).mpr (by linarith only [hk_ub])
      have h1 : (1 - ε) * Real.log n < Real.log n := by nlinarith only [hε0, hlog_pos]
      have h2 : Real.log n < c * (Real.log n) ^ 2 := by
        have hsq : Real.log n < (Real.log n) ^ 2 := by
          rw [sq]; exact lt_mul_of_one_lt_right hlog_pos hlog1
        nlinarith only [hc, hsq, sq_pos_of_pos hlog_pos]
      have h3 : c * (Real.log n) ^ 2 ≤ (p n : ℝ) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp hpn
      linarith only [hkn_le, h1, h2, h3]
    have hkn_ub : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
      have hn_div2 : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn1_pos]
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
        linarith only [hn2']
      calc (k : ℝ) / ((n : ℝ) - 1)
          ≤ ((1 - ε) * (n : ℝ) * Real.log n) / ((n : ℝ) - 1) :=
            div_le_div_of_nonneg_right hk_ub hn1_pos.le
        _ ≤ ((n : ℝ) * Real.log n) / ((n : ℝ) - 1) := by
            gcongr; nlinarith only [hε0, hn_pos, hlog_pos]
        _ = ((n : ℝ) / ((n : ℝ) - 1)) * Real.log n := by ring
        _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_right hn_div2 hlog_pos.le
    have hprob_le := prob_minTotalRankLeft_le_bound (n := n) (p n) k {n} (by simp)
    rw [Finset.sum_singleton] at hprob_le
    split_ifs at hprob_le
    have hcompl_eq : (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) ∉ ({n} : Finset ℕ)} =
        1 - (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = n} := by
      have hcompl := measureReal_compl (μ := constrainedModelLaw n (p n))
        (measurable_partialStableSize n (measurableSet_singleton n))
      rw [probReal_univ] at hcompl
      have hset : {z : ModelSpace n | partialStableSize (Function.curry z.1)
          (Function.curry z.2.1) (Function.curry z.2.2) ∉ ({n} : Finset ℕ)} =
          {z : ModelSpace n | partialStableSize (Function.curry z.1)
            (Function.curry z.2.1) (Function.curry z.2.2) = n}ᶜ := by
        ext z; simp
      rw [hset]; exact hcompl
    have hterm_le : (n.choose n : ℝ) ^ 2 * (n.factorial : ℝ) * (p n : ℝ) ^ n *
        (1 - (p n : ℝ)) ^ ((n - n) ^ 2) *
        ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            (∑ m ∈ Finset.Icc n k, (rankGenPoly n (p n : ℝ) x y).coeff (m - n)) *
              (∏ i : Fin n, (1 - (p n : ℝ) * x i) ^ (n - n)) *
              (∏ j : Fin n, (1 - (p n : ℝ) * y j) ^ (n - n)) ≤
        C₀ * (n : ℝ) ^ 3 * Real.exp (-(1 / 2) * (n : ℝ) ^ ε) :=
      (supercritical_tail_term_le hn2 hnk (p n) hp_pos hu₀_lt hkn_ub).trans
        (mul_le_mul_of_nonneg_left (one_sub_exp_neg_div_pow_le hn2 hk_ub) (by positivity))
    dsimp only [Ev, tailTerm]
    linarith only [hprob_le, hcompl_eq, hterm_le]
  have htail_tend : Tendsto tailTerm atTop (𝓝 0) := by
    dsimp only [tailTerm]
    simpa only [sub_self, add_zero, mul_zero, mul_assoc] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (partialStableSize_eq_n_tendsto_one hc hp)).add
        ((tendsto_nat_pow_three_mul_exp_neg_half_rpow hε0).const_mul C₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Theorem 5 (i)** for left total ranks: in the supercritical regime `p(n) ≥ c log^2 n / n`
with `c > 9 / 4`, for every `0 < ε < 1`, `P(Q_n^{(-)} ≥ (1 - ε) n log n) → 1`. -/
theorem minTotalRankLeft_supercritical_lowerBound {c ε : ℝ} (hc : 9 / 4 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (1 - ε) * (n : ℝ) * Real.log n ≤
        (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}) atTop (𝓝 1) := by
  let E (n : ℕ) : Set (ModelSpace n) := {z | (1 - ε) * (n : ℝ) * Real.log n ≤
    (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
      (Function.curry z.2.2) : ℝ)}
  have hcompl : Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real (E n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (minTotalRankLeft_supercritical_lowerTail hc hε0 hε1 hp) (fun _ ↦ measureReal_nonneg)
      fun n ↦ measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hz ⊢
    have hlt := hz.trans (Nat.lt_floor_add_one ((1 - ε) * (n : ℝ) * Real.log n))
    rw [← Nat.cast_add_one] at hlt
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  refine (sub_zero (1 : ℝ) ▸ tendsto_const_nhds.sub hcompl).congr fun n ↦ ?_
  have _ := isProbabilityMeasure_constrainedModelLaw n (p n)
  have hE_meas : MeasurableSet (E n) := (measurable_minTotalRankLeft n)
    (MeasurableSet.of_discrete (s := {m : ℕ | (1 - ε) * (n : ℝ) * Real.log n ≤ (m : ℝ)}))
  rw [measureReal_compl hE_meas, probReal_univ, sub_sub_cancel]

/-- **Theorem 5 (i)** for right total ranks: in the supercritical regime `p(n) ≥ c log^2 n / n`
with `c > 9 / 4`, for every `0 < ε < 1`, `P(R_n^{(-)} ≥ (1 - ε) n log n) → 1`. -/
theorem minTotalRankRight_supercritical_lowerBound {c ε : ℝ} (hc : 9 / 4 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (1 - ε) * (n : ℝ) * Real.log n ≤
        (minTotalRankRight (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}) atTop (𝓝 1) :=
  (minTotalRankLeft_supercritical_lowerBound hc hε0 hε1 hp).congr fun n ↦
    congrArg ENNReal.toReal ((identDistrib_totalRankLeft_right n (p n)).measure_mem_eq
      (s := {q : ℕ × ℕ | (1 - ε) * (n : ℝ) * Real.log n ≤ (q.1 : ℝ)})
      MeasurableSet.of_discrete)

/-! ### 4. `HasConstrainedModelLaw` Distribution Transfers -/

/-- `HasConstrainedModelLaw` transfer of `minTotalRankLeft_supercritical_lowerTail`. -/
theorem HasConstrainedModelLaw.minTotalRankLeft_supercritical_lowerTail {c ε : ℝ}
    (hc : 9 / 4 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
        (fun i j ↦ A n i j ω) ≤
          Nat.floor ((1 - ε) * (n : ℝ) * Real.log n)}) atTop (𝓝 0) :=
  (Papers.arxiv_2406_10319.minTotalRankLeft_supercritical_lowerTail hc hε0 hε1
    hp).congr fun n ↦ ((hmodel n).measureReal_minTotalRankLeft_eq
      {m : ℕ | m ≤ Nat.floor ((1 - ε) * (n : ℝ) * Real.log n)}).symm

/-- `HasConstrainedModelLaw` transfer of `minTotalRankLeft_supercritical_lowerBound`. -/
theorem HasConstrainedModelLaw.minTotalRankLeft_supercritical_lowerBound {c ε : ℝ}
    (hc : 9 / 4 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * (n : ℝ) * Real.log n ≤
        (minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
          (fun i j ↦ A n i j ω) : ℝ)}) atTop (𝓝 1) :=
  (Papers.arxiv_2406_10319.minTotalRankLeft_supercritical_lowerBound hc hε0 hε1
    hp).congr fun n ↦ ((hmodel n).measureReal_minTotalRankLeft_eq
      {m : ℕ | (1 - ε) * (n : ℝ) * Real.log n ≤ (m : ℝ)}).symm

/-- `HasConstrainedModelLaw` transfer of `minTotalRankRight_supercritical_lowerBound`. -/
theorem HasConstrainedModelLaw.minTotalRankRight_supercritical_lowerBound {c ε : ℝ}
    (hc : 9 / 4 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * (n : ℝ) * Real.log n ≤
        (minTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
          (fun i j ↦ A n i j ω) : ℝ)}) atTop (𝓝 1) :=
  (Papers.arxiv_2406_10319.minTotalRankLeft_supercritical_lowerBound hc hε0 hε1
    hp).congr fun n ↦ ((hmodel n).measureReal_totalRankRight_pair_eq
      {q : ℕ × ℕ | (1 - ε) * (n : ℝ) * Real.log n ≤ (q.1 : ℝ)}).symm

end Papers.arxiv_2406_10319
