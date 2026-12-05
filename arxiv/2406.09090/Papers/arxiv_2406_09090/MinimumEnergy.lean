module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.VariationalApproach
public import Papers.arxiv_2406_09090.StripSteklov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Minimum Energy Solutions for Singular $\phi$-Laplacian Potential Systems

First eigenvalue-like constant $\lambda_1$, global minimization and Palais–Smale compactness when
$\lambda_1 > 0$ (Theorem 4.1), conical-hull Poincaré inequality and universal solvability
(Corollary 4.2, Remark 4.3), bounded-mean reduction (Theorem 4.4), bounded-projection solvability
(Corollary 4.5), coordinate-periodic potentials with strip–Steklov boundary conditions
(Corollary 4.6, Example 4.8), and Ahmad–Lazer–Paul anti-coercive potentials (Corollary 4.9,
Example 4.10) from Section 4 of Petru Jebelean, *Potential systems with singular
$\phi$-Laplacian*, `arXiv:2406.09090v1` (`main.tex`, lines 602–940).
All declarations are proved under standard Lean axioms.

## Main declarations

- **First eigenvalue constant & Theorem 4.1 (`\label{feig}`, `\label{l1poz}`, `\label{overl1}`)**:
  `firstEigenvalueConst`, `firstEigenvalueConst_def`, `thm_4_1_l1poz_bound`, `thm_4_1_l1poz_ps`,
  `thm_4_1_l1poz`.
- **Conical hull & Corollary 4.2 (`\label{corl1}`, `\label{remark4}`, `\label{nconape}`)**:
  `poincare_l2_of_closure_conicalHull_inter_diag_eq_zero`,
  `firstEigenvalueConst_pos_of_closure_conicalHull_inter_diag_eq_zero`, `cor_4_2_corl1`,
  `remark_4_3_dirichlet_solvable`, `remark_4_3_antiperiodic_solvable`,
  `remark_4_3_linear_bc_solvable`.
- **Bounded-mean subdomain, Theorem 4.4 (`\label{minlem}`), & Corollary 4.5 (`\label{boundproj}`)**:
  `boundedMeanSubdomain`, `boundedMeanSubdomain_def`, `mem_boundedMeanSubdomain_iff`,
  `thm_4_4_minlem`, `cor_4_5_boundproj`.
- **Periodic potentials & Example 4.8 (`\label{Fperiodic}`, `\label{primex}`)**:
  `IsCoordPeriodic`, `isCoordPeriodic_def`, `cor_4_6_Fperiodic`, `example_4_8_primex`,
  `example_4_8_exp_norm_sq`.
- **Anti-coercive potentials & Example 4.10 (`\label{talp1}`, `\label{secex}`)**:
  `cor_4_9_talp1`, `example_4_10_secex`, `example_4_10_pendulum`.

## Source correspondence

- `\label{feig}` & Theorem 4.1 `\label{l1poz}`, `\label{overl1}` (`main.tex` lines 604–639):
  `firstEigenvalueConst`, `thm_4_1_l1poz_bound`, `thm_4_1_l1poz_ps`, `thm_4_1_l1poz`.
- Corollary 4.2 `\label{corl1}` & Remark 4.3 (ii) `\label{remark4}`, `\label{nconape}`
  (`main.tex` lines 644–674): `poincare_l2_of_closure_conicalHull_inter_diag_eq_zero`,
  `firstEigenvalueConst_pos_of_closure_conicalHull_inter_diag_eq_zero`, `cor_4_2_corl1`,
  `remark_4_3_dirichlet_solvable`, `remark_4_3_antiperiodic_solvable`,
  `remark_4_3_linear_bc_solvable`.
- Theorem 4.4 `\label{minlem}`, `\label{infeq}` & Corollary 4.5 `\label{boundproj}`
  (`main.tex` lines 685–727): `boundedMeanSubdomain`, `thm_4_4_minlem`, `cor_4_5_boundproj`.
- Corollary 4.6 `\label{Fperiodic}`, `\label{sysper1}` & Example 4.8 `\label{primex}`,
  `\label{neumfxy}`, `\label{bcondsigmafxy}` (`main.tex` lines 732–766, 864–898):
  `IsCoordPeriodic`, `cor_4_6_Fperiodic`, `example_4_8_primex`, `example_4_8_exp_norm_sq`.
- Corollary 4.9 `\label{talp1}`, `\label{ALP1}` & Example 4.10 `\label{secex}`,
  `\label{exsysALP}` (`main.tex` lines 902–940): `cor_4_9_talp1`, `example_4_10_secex`,
  `example_4_10_pendulum`.
-/

public section

namespace Papers.arxiv_2406_09090

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Shared Cauchy–Schwarz and Direct-Method Minimization Helpers -/
private lemma integral_le_sqrt_mul_sqrt_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume a b)
    (hf2_int : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ≤ Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, f t ^ 2) := by
  let A : ℝ := Real.sqrt (b - a); let I₂ : ℝ := ∫ t in a..b, f t ^ 2
  have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  let B : ℝ := Real.sqrt I₂
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _; have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = b - a := Real.sq_sqrt (sub_nonneg.mpr hab)
  have hB_sq : B ^ 2 = I₂ := Real.sq_sqrt hI₂_nn
  have hnonneg : 0 ≤ ∫ t in a..b, (A * f t - B) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexpand : (∫ t in a..b, (A * f t - B) ^ 2) =
      A ^ 2 * I₂ - 2 * A * B * (∫ t in a..b, f t) + B ^ 2 * (b - a) := by
    have hrew : (fun t ↦ (A * f t - B) ^ 2) =
        fun t ↦ (A ^ 2 * f t ^ 2 - 2 * A * B * f t) + B ^ 2 := funext fun _ ↦ by ring
    rw [hrew, intervalIntegral.integral_add
      ((hf2_int.const_mul (A ^ 2)).sub (hf_int.const_mul (2 * A * B))) intervalIntegrable_const,
      intervalIntegral.integral_sub (hf2_int.const_mul (A ^ 2)) (hf_int.const_mul (2 * A * B)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hexpand, hA_sq, hB_sq] at hnonneg
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0, sq, zero_mul] at hB_sq; have hI₂_zero : I₂ = 0 := hB_sq.symm
    change (∫ t in a..b, f t) ≤ Real.sqrt (b - a) * Real.sqrt I₂
    rw [hI₂_zero, Real.sqrt_zero, mul_zero, intervalIntegral.integral_of_le hab]
    have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), f t = 0 := by
      have h_ae_sq : (fun t ↦ f t ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
        dsimp only [I₂] at hI₂_zero; rw [intervalIntegral.integral_of_le hab] at hI₂_zero
        exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2_int)).mp hI₂_zero
      filter_upwards [h_ae_sq] with t ht using sq_eq_zero_iff.mp ht
    exact ((MeasureTheory.integral_congr_ae hae0).trans (MeasureTheory.integral_zero _ _)).le
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, sq, zero_mul] at hA_sq
    rw [sub_eq_zero.mp hA_sq.symm, intervalIntegral.integral_same]; positivity
  · have : A ^ 2 * I₂ = (A * B) ^ 2 := by rw [← hB_sq]; ring
    have h1 : 2 * B * (A * (∫ t in a..b, f t) - A ^ 2 * B) ≤ 0 := by nlinarith [hB_sq]
    have h2 : A * (∫ t in a..b, f t) ≤ A * (A * B) := by nlinarith
    exact le_of_mul_le_mul_left h2 hA_pos
private lemma nonneg_of_mem_admissibleSet_pos {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {v : PathSpace T N} (hv : v ∈ admissibleSet T a) : 0 ≤ a := by
  obtain ⟨dv, _, hdv_ae, _⟩ := (isAdmissiblePath_def T a v).mp (mem_admissibleSet_iff.mp hv)
  have : (ae (volume.restrict (Set.Ioc 0 T))).NeBot := MeasureTheory.ae_neBot.mpr (by
    simp [Measure.restrict_eq_zero, not_le.mpr hT])
  obtain ⟨t, ht⟩ := hdv_ae.exists
  exact (norm_nonneg (dv t)).trans ht
private lemma sup_norm_le_of_l2_and_osc {N : ℕ} {T : ℝ} (hT : 0 < T) (v : PathSpace T N)
    {C : ℝ} (hosc : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖extIcc T v t - extIcc T v s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T v t‖ ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) + C := by
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
    (continuous_extIcc hT.le v).norm.continuousOn
  have hint_ge : T * ‖extIcc T v t₀‖ ≤ ∫ s in (0 : ℝ)..T, ‖extIcc T v s‖ := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_const (μ := volume))
      ((continuous_extIcc hT.le v).norm.intervalIntegrable 0 T) fun s hs ↦ ht₀_min hs
  have hcs := integral_le_sqrt_mul_sqrt_sq hT.le
    ((continuous_extIcc hT.le v).norm.intervalIntegrable 0 T)
    (((continuous_extIcc hT.le v).norm.pow 2).intervalIntegrable 0 T)
  rw [sub_zero, ← l2NormSq_def] at hcs
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hvt₀ : ‖extIcc T v t₀‖ ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) := by
    have hle : (Real.sqrt T * Real.sqrt T) * ‖extIcc T v t₀‖ ≤
        Real.sqrt T * Real.sqrt (l2NormSq T v) := by
      rw [Real.mul_self_sqrt hT.le]; exact hint_ge.trans hcs
    exact (le_inv_mul_iff₀ hsqrtT_pos).mpr (le_of_mul_le_mul_left (by nlinarith) hsqrtT_pos)
  have htri := norm_add_le (extIcc T v t₀) (extIcc T v t - extIcc T v t₀)
  rw [add_sub_cancel] at htri
  linarith [hosc t₀ ht₀_mem t ht]
private lemma w1infty_bound_of_mem_admissibleSet {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {v : PathSpace T N} (hv : v ∈ admissibleSet T a) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T v t‖ ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) + T * a := by
  have ha : 0 ≤ a := nonneg_of_mem_admissibleSet_pos hT hv
  refine sup_norm_le_of_l2_and_osc hT v (fun s hs t' ht' ↦ ?_) ht
  calc ‖extIcc T v t' - extIcc T v s‖ ≤ a * |t' - s| := norm_sub_le_of_mem_admissibleSet hv hs ht'
    _ ≤ a * T := mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [ht'.1, hs.2], by linarith [ht'.2, hs.1]⟩) ha
    _ = T * a := mul_comm a T
private lemma potentialFunctional_abs_le_of_norm_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : PathSpace T N, ‖v‖ ≤ R → |potentialFunctional T F v| ≤ T * M := by
  let K : Set (ℝ × VecN N) := Set.Icc 0 T ×ˢ Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : VecN N) R)
  have hK_ne : K.Nonempty := ⟨(0, 0), Set.left_mem_Icc.mpr hT, Metric.mem_closedBall_self hR⟩
  have hF_cont : ContinuousOn (fun p : ℝ × VecN N ↦ ‖F p.1 p.2‖) K :=
    (hF.1.mono (Set.prod_mono_right fun _ _ ↦ trivial)).norm
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne hF_cont
  refine ⟨‖F p₀.1 p₀.2‖, norm_nonneg _, fun v hv ↦ ?_⟩
  rw [potentialFunctional_apply, abs_neg, ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ F t (extIcc T v t)) (a := 0) (b := T) (C := ‖F p₀.1 p₀.2‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hT] at ht
      have hmem : (t, extIcc T v t) ∈ K := ⟨⟨ht.1.le, ht.2⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_extIcc_le_norm hT v t).trans hv⟩
      exact hp₀ hmem
  rwa [sub_zero, abs_of_nonneg hT, mul_comm] at hb
private lemma continuous_meanVal {N : ℕ} {T : ℝ} (hT : 0 < T) :
    Continuous (meanVal T : PathSpace T N → VecN N) := by
  rw [Metric.continuous_iff]
  refine fun u₀ ε hε ↦ ⟨ε, hε, fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  rw [meanVal_def, meanVal_def, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le),
    ← intervalIntegral.integral_sub ((continuous_extIcc hT.le u).intervalIntegrable 0 T)
      ((continuous_extIcc hT.le u₀).intervalIntegrable 0 T),
    show (fun t ↦ extIcc T u t - extIcc T u₀ t) = fun t ↦ extIcc T (u - u₀) t from
      funext fun t ↦ (extIcc_sub T u u₀ t).symm]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (C := ‖u - u₀‖) fun t _ ↦ norm_extIcc_le_norm hT.le (u - u₀) t
  rw [sub_zero, abs_of_nonneg hT.le, mul_comm] at hb
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, extIcc T (u - u₀) t‖
      ≤ T⁻¹ * (T * ‖u - u₀‖) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT.le)
    _ = ‖u - u₀‖ := by field_simp [hT.ne']
    _ < ε := hu
private lemma exists_minimizer_of_bdd_sublevel {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j)
    {C₀ : Set (PathSpace T N)} (hC₀_closed : IsClosed C₀) (h0_mem : (0 : PathSpace T N) ∈ C₀)
    {R : ℝ} (hR : 0 ≤ R)
    (hR_bdd : ∀ v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} ∩ C₀,
      ‖v‖ ≤ R)
    (hinf : ∀ v : PathSpace T N,
      sInf (energyFunctional hT.le a Φ j F ''
        ({w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} ∩ C₀)) ≤
        energyFunctional hT.le a Φ j F v) :
    BddBelow (Set.range (energyFunctional hT.le a Φ j F)) ∧
      ∃ u ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} ∩ C₀,
        IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u ∧
          IsEnergyCriticalPoint hT.le a Φ j F u ∧ IsProblemSolution T a ϕ F j u := by
  let D : Set (PathSpace T N) :=
    {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤}
  let S : Set (PathSpace T N) := D ∩ C₀
  have h0S : (0 : PathSpace T N) ∈ S := ⟨by
    rw [Set.mem_ofPred_eq, psiFunctional_zero hT.le hΦ.1.le Φ,
      jFunctional_zero hT.le hj.2.2.2.1, zero_add]; exact EReal.zero_ne_top, h0_mem⟩
  obtain ⟨M, _, hM⟩ := potentialFunctional_abs_le_of_norm_le hT.le hF hR
  have hm_ge : ((- (T * M) : ℝ) : EReal) ≤ sInf (energyFunctional hT.le a Φ j F '' S) := by
    refine le_sInf fun y ⟨v, hv, hy⟩ ↦ hy ▸ ?_
    rw [energyFunctional_apply]
    calc ((- (T * M) : ℝ) : EReal) = 0 + ((- (T * M) : ℝ) : EReal) := (zero_add _).symm
      _ ≤ (psiFunctional T a Φ v + jFunctional hT.le j v) + (potentialFunctional T F v : EReal) :=
          add_le_add (add_nonneg (psiFunctional_nonneg hT.le hΦ v) (jFunctional_nonneg hT.le hj v))
            (EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp (hM v (hR_bdd v hv))).1]))
  have hE0 : energyFunctional hT.le a Φ j F 0 = 0 := by
    rw [energyFunctional_apply, psiFunctional_zero hT.le hΦ.1.le Φ,
      jFunctional_zero hT.le hj.2.2.2.1, potentialFunctional_zero hT.le hF.2.2.2]; simp
  have hm_le0 : sInf (energyFunctional hT.le a Φ j F '' S) ≤ 0 := hE0 ▸ sInf_le ⟨0, h0S, rfl⟩
  let m : ℝ := (sInf (energyFunctional hT.le a Φ j F '' S)).toReal
  have hm_coe : (m : EReal) = sInf (energyFunctional hT.le a Φ j F '' S) :=
    EReal.coe_toReal (hm_le0.trans_lt (EReal.coe_lt_top 0)).ne
      (((EReal.bot_lt_coe (-(T * M))).trans_le hm_ge).ne')
  have hex_seq : ∀ n : ℕ, ∃ u : PathSpace T N,
      u ∈ S ∧ energyFunctional hT.le a Φ j F u < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt_inf : sInf (energyFunctional hT.le a Φ j F '' S) <
        ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hm_coe, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨y, ⟨u, huS, rfl⟩, hy⟩ := sInf_lt_iff.mp hlt_inf
    exact ⟨u, huS, hy⟩
  choose u huS hu_lt using hex_seq
  obtain ⟨u₀, φ, hφ, htend, _⟩ := exists_subseq_tendsto_of_mem_admissibleSet_bdd hT.le
    (fun n ↦ ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) (u n)).mp (huS n).1).1)
    (fun n ↦ hR_bdd (u n) (huS n))
  have hu₀_le_m : energyFunctional hT.le a Φ j F u₀ ≤ (m : EReal) := by
    refine EReal.le_of_forall_lt_iff_le.mp fun r hz ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hz
    have hpos : 0 < r - m := sub_pos.mpr hz
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (r - m))
    have hcl := (lowerSemicontinuous_energyFunctional hT.le hΦ hF hj).isClosed_preimage r
    refine hcl.mem_of_tendsto (htend.comp (tendsto_add_atTop_nat N₀))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_Iic, Function.comp_apply]
    have hk_ge : (N₀ : ℝ) ≤ (φ (k + N₀) : ℝ) :=
      Nat.cast_le.mpr ((le_add_left le_rfl).trans (hφ.id_le (k + N₀)))
    have hstep : 1 / (((φ (k + N₀) : ℕ) : ℝ) + 1) ≤ r - m := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (N₀ : ℝ) * (r - m) := (div_lt_iff₀ hpos).mp hN₀
      nlinarith
    exact (hu_lt (φ (k + N₀))).le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hu₀_D : u₀ ∈ D := by
    dsimp only [D]; rw [← effectiveDomain_energyFunctional hT.le a Φ j F]
    exact ((hu₀_le_m.trans_lt (EReal.coe_lt_top m))).ne
  have hmin : IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u₀ := by
    rw [isMinOn_iff]; intro v _; exact hu₀_le_m.trans (hm_coe ▸ hinf v)
  have hcrit : IsEnergyCriticalPoint hT.le a Φ j F u₀ :=
    isEnergyCriticalPoint_of_isMinOn_energyFunctional hT.le hΦ hF hj hmin
  exact ⟨⟨(m : EReal), by rintro _ ⟨v, rfl⟩; rw [hm_coe]; exact hinf v⟩,
    u₀, ⟨hu₀_D, hC₀_closed.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n ↦ (huS (φ n)).2)⟩,
    hmin, hcrit, thm_3_2_critpoint hΦ hF hj hT hcrit⟩

/-! ### 2. First Eigenvalue Constant and Theorem 4.1 (`\label{feig}`, `\label{l1poz}`) -/

/-- First eigenvalue-like constant $\lambda_1 = \lambda_1(a, j)$ (`\label{feig}`,
`main.tex` line 606). -/
noncomputable def firstEigenvalueConst {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) : ℝ :=
  sInf {r : ℝ | ∃ v : PathSpace T N,
    v ∈ {w | psiFunctional T a Φ w + jFunctional hT j w ≠ ⊤} ∧ v ≠ 0 ∧
      r = (∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a v t‖ ^ 2) / l2NormSq T v}
theorem firstEigenvalueConst_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) :
    firstEigenvalueConst hT a Φ j =
      sInf {r : ℝ | ∃ v : PathSpace T N,
        v ∈ {w | psiFunctional T a Φ w + jFunctional hT j w ≠ ⊤} ∧ v ≠ 0 ∧
          r = (∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a v t‖ ^ 2) / l2NormSq T v} := by
  unfold firstEigenvalueConst; rfl
private lemma bddBelow_rayleighSet {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) :
    BddBelow {r : ℝ | ∃ v : PathSpace T N,
      v ∈ {w | psiFunctional T a Φ w + jFunctional hT j w ≠ ⊤} ∧ v ≠ 0 ∧
        r = (∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a v t‖ ^ 2) / l2NormSq T v} :=
  ⟨0, by
    rintro r ⟨v, _, _, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
      (l2NormSq_nonneg hT v)⟩
private lemma firstEigenvalueConst_mul_l2NormSq_le {N : ℕ} {T a : ℝ} (hT : 0 < T)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) {v : PathSpace T N}
    (hv : v ∈ {w | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤}) :
    firstEigenvalueConst hT.le a Φ j * l2NormSq T v ≤
      ∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a v t‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · rw [l2NormSq_zero, mul_zero]; exact intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  · have hl2_pos : 0 < l2NormSq T v :=
      lt_of_le_of_ne (l2NormSq_nonneg hT.le v) (Ne.symm (mt (l2NormSq_eq_zero_iff hT).mp hv_ne))
    exact (le_div_iff₀ hl2_pos).mp (csInf_le (bddBelow_rayleighSet hT.le a Φ j) ⟨v, hv, hv_ne, rfl⟩)

/-- **Theorem 4.1 (i)** (`\label{l1poz}`, `\label{overl1}`, `main.tex` lines 612–615): when
$\lambda_1 > 0$, every $v \in D(\Psi + J)$ satisfies
$|v(t)| \le a(\lambda_1^{-1/2} + T)$ for all $t \in [0, T]$. -/
theorem thm_4_1_l1poz_bound {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hl1 : 0 < firstEigenvalueConst hT.le a Φ j) {v : PathSpace T N}
    (hv : v ∈ {w | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T v t‖ ≤ a * (1 / Real.sqrt (firstEigenvalueConst hT.le a Φ j) + T) := by
  have hv_adm : v ∈ admissibleSet T a :=
    ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv).1
  have ha : 0 ≤ a := nonneg_of_mem_admissibleSet_pos hT hv_adm
  have hderiv_sq_le : (∫ s in (0 : ℝ)..T, ‖pathWeakDeriv T a v s‖ ^ 2) ≤ T * a ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le]
    have h_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ‖pathWeakDeriv T a v s‖ ^ 2 ≤ a ^ 2 := by
      filter_upwards [norm_pathWeakDeriv_ae_le ha v] with s hs
      exact sq_le_sq' (by linarith [norm_nonneg (pathWeakDeriv T a v s)]) hs
    have hint_lhs : IntegrableOn (fun s ↦ ‖pathWeakDeriv T a v s‖ ^ 2) (Set.Ioc 0 T) volume :=
      Integrable.mono' (g := fun _ ↦ a ^ 2) (integrableOn_const (by simp))
        ((intervalIntegrable_pathWeakDeriv T a v).1.aestronglyMeasurable.norm.pow 2)
        (by filter_upwards [h_ae] with s hs; simpa [Real.norm_of_nonneg (sq_nonneg _)] using hs)
    calc ∫ s in Set.Ioc 0 T, ‖pathWeakDeriv T a v s‖ ^ 2
        ≤ ∫ _ in Set.Ioc 0 T, a ^ 2 :=
          MeasureTheory.integral_mono_ae hint_lhs (integrableOn_const (by simp)) h_ae
      _ = T * a ^ 2 := by simp [sub_zero, hT.le]
  have hl2_le : l2NormSq T v ≤ T * a ^ 2 / firstEigenvalueConst hT.le a Φ j := by
    rw [le_div_iff₀ hl1, mul_comm]
    exact (firstEigenvalueConst_mul_l2NormSq_le hT Φ j hv).trans hderiv_sq_le
  have hsqrt_le : Real.sqrt (l2NormSq T v) ≤
      Real.sqrt T * (a / Real.sqrt (firstEigenvalueConst hT.le a Φ j)) := by
    calc Real.sqrt (l2NormSq T v)
        ≤ Real.sqrt (T * a ^ 2 / firstEigenvalueConst hT.le a Φ j) := Real.sqrt_le_sqrt hl2_le
      _ = Real.sqrt T * (a / Real.sqrt (firstEigenvalueConst hT.le a Φ j)) := by
          rw [Real.sqrt_div (mul_nonneg hT.le (sq_nonneg a)), Real.sqrt_mul hT.le,
            Real.sqrt_sq ha, mul_div_assoc]
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  calc ‖extIcc T v t‖
      ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) + T * a :=
        w1infty_bound_of_mem_admissibleSet hT hv_adm ht
    _ ≤ (Real.sqrt T)⁻¹ * (Real.sqrt T * (a / Real.sqrt (firstEigenvalueConst hT.le a Φ j))) +
          T * a := by gcongr
    _ = a * (1 / Real.sqrt (firstEigenvalueConst hT.le a Φ j) + T) := by field_simp [hsqrtT_ne]

/-- **Theorem 4.1 (ii)** (`\label{l1poz}`, `main.tex` lines 618, 629–633): when $\lambda_1 > 0$,
the energy functional $\mathcal{E}$ satisfies the Palais–Smale `(PS)`-condition on
$C([0, T]; \mathbb{R}^N)$. -/
theorem thm_4_1_l1poz_ps {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (F : ℝ → VecN N → ℝ)
    (hT : 0 < T) (hl1 : 0 < firstEigenvalueConst hT.le a Φ j) :
    IsEnergyPSCondition hT.le a Φ j F := by
  rw [isEnergyPSCondition_def]; intro u hu
  obtain ⟨hdom, _, _, _, _⟩ := isEnergyPSSeq_def hT.le a Φ j F u ▸ hu
  have hu_adm : ∀ n, u n ∈ admissibleSet T a := fun n ↦
    ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) (u n)).mp (hdom n)).1
  have ha : 0 ≤ a := nonneg_of_mem_admissibleSet_pos hT (hu_adm 0)
  let R : ℝ := a * (1 / Real.sqrt (firstEigenvalueConst hT.le a Φ j) + T)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨v, φ, hφ, htend, _⟩ := exists_subseq_tendsto_of_mem_admissibleSet_bdd hT.le hu_adm
    fun n ↦ (ContinuousMap.norm_le _ hR_nn).mpr fun t ↦ by
      rw [← extIcc_coe hT.le (u n) t]; exact thm_4_1_l1poz_bound hj hT hl1 (hdom n) t.2
  exact ⟨v, φ, hφ, htend⟩

/-- **Theorem 4.1 (iii)** (`\label{l1poz}`, `main.tex` lines 621–623, 635–639): when
$\lambda_1 > 0$, $\mathcal{E}$ is bounded from below and attains its global minimum at some
$u \in D(\Psi + J)$, which is a Szulkin critical point of $\mathcal{E}$ and solves problem
(1.1)–(1.2). -/
theorem thm_4_1_l1poz {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (hl1 : 0 < firstEigenvalueConst hT.le a Φ j) :
    BddBelow (Set.range (energyFunctional hT.le a Φ j F)) ∧
      ∃ u : PathSpace T N,
        u ∈ {w | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} ∧
          IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u ∧
            IsEnergyCriticalPoint hT.le a Φ j F u ∧ IsProblemSolution T a ϕ F j u := by
  let R : ℝ := a * (1 / Real.sqrt (firstEigenvalueConst hT.le a Φ j) + T)
  have hR_nn : 0 ≤ R := by dsimp [R]; have := hΦ.1; positivity
  obtain ⟨hbdd, u, hu_mem, hmin, hcrit, hsol⟩ := exists_minimizer_of_bdd_sublevel hT hΦ hF hj
    isClosed_univ (Set.mem_univ 0) hR_nn
    (fun v hv ↦ (ContinuousMap.norm_le _ hR_nn).mpr fun t ↦ by
      rw [← extIcc_coe hT.le v t]; exact thm_4_1_l1poz_bound hj hT hl1 hv.1 t.2)
    (fun v ↦ by
      by_cases hv : v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤}
      · exact sInf_le ⟨v, ⟨hv, Set.mem_univ v⟩, rfl⟩
      · simp only [Set.mem_ofPred_eq, not_not] at hv
        rw [energyFunctional_apply (hT := hT.le) (v := v), hv, EReal.top_add_coe]; exact le_top)
  exact ⟨hbdd, u, hu_mem.1, hmin, hcrit, hsol⟩

/-! ### 3. Conical-Hull Poincaré Inequality, Corollary 4.2, and Remark 4.3 (ii) -/

/-- Poincaré-type $L^2$ coercivity on $D(\Psi + J)$ when
$\overline{\mathrm{cone}\, D(j)} \cap d_N^1 = \{0\}$ (`[JePr1, Theorem 3.1]`,
`main.tex` lines 652–656). -/
theorem poincare_l2_of_closure_conicalHull_inter_diag_eq_zero {N : ℕ} {T a : ℝ} (hT : 0 < T)
    (ha : 0 < a) (Φ : VecN N → ℝ) {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j)
    (hcone : closure (conicalHull {z : EndpointSpace N | j z ≠ ⊤}) ∩ diagSubspace N = {0}) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤},
        c₀ * l2NormSq T v ≤ ∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a v t‖ ^ 2 := by
  by_contra hno
  push Not at hno
  choose v hv_dom hv_lt using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hl2_pos : ∀ n : ℕ, 0 < l2NormSq T (v n) := fun n ↦ by
    by_contra hle
    push Not at hle
    have h0 : l2NormSq T (v n) = 0 := le_antisymm hle (l2NormSq_nonneg hT.le (v n))
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a (v n) t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
    have hlt_n := hv_lt n; rw [h0, mul_zero] at hlt_n; linarith
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (l2NormSq T (v n))
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ Real.sqrt_pos.mpr (hl2_pos n)
  let w : ℕ → PathSpace T N := fun n ↦ (s n)⁻¹ • v n
  have hw_l2 : ∀ n : ℕ, l2NormSq T (w n) = 1 := fun n ↦ by
    rw [l2NormSq_def, show (fun t ↦ ‖extIcc T (w n) t‖ ^ 2) =
        fun t ↦ ((s n)⁻¹) ^ 2 * ‖extIcc T (v n) t‖ ^ 2 from funext fun t ↦ by
      dsimp [w]; rw [extIcc_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le),
        mul_pow], intervalIntegral.integral_const_mul, ← l2NormSq_def]
    have hsq : s n ^ 2 = l2NormSq T (v n) := Real.sq_sqrt (hl2_pos n).le
    rw [← hsq]; field_simp [(hs_pos n).ne']
  let dw : ℕ → ℝ → VecN N := fun n t ↦ (s n)⁻¹ • pathWeakDeriv T a (v n) t
  have hdw_int : ∀ n, IntervalIntegrable (dw n) volume 0 T := fun n ↦
    (intervalIntegrable_pathWeakDeriv T a (v n)).smul (s n)⁻¹
  have hdw_sq_int : ∀ n, IntervalIntegrable (fun t ↦ ‖dw n t‖ ^ 2) volume 0 T := fun n ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dw n t‖ ^ 2 ≤ ((s n)⁻¹ * a) ^ 2 := by
      filter_upwards [norm_pathWeakDeriv_ae_le ha.le (v n)] with t ht
      dsimp [dw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le)]
      have hnn1 : 0 ≤ (s n)⁻¹ * ‖pathWeakDeriv T a (v n) t‖ :=
        mul_nonneg (inv_nonneg.mpr (hs_pos n).le) (norm_nonneg _)
      have hnn2 : 0 ≤ (s n)⁻¹ * a := mul_nonneg (inv_nonneg.mpr (hs_pos n).le) ha.le
      exact sq_le_sq' (by linarith) (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (hs_pos n).le))
    exact Integrable.mono' (g := fun _ ↦ ((s n)⁻¹ * a) ^ 2) (integrableOn_const (by simp))
      ((hdw_int n).1.aestronglyMeasurable.norm.pow 2)
      (by filter_upwards [h_ae] with t ht; simpa [Real.norm_of_nonneg (sq_nonneg _)] using ht)
  have hdw_sq_lt : ∀ n : ℕ, (∫ t in (0 : ℝ)..T, ‖dw n t‖ ^ 2) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [show (fun t ↦ ‖dw n t‖ ^ 2) =
        fun t ↦ ((s n)⁻¹) ^ 2 * ‖pathWeakDeriv T a (v n) t‖ ^ 2 from funext fun t ↦ by
      dsimp [dw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le), mul_pow],
      intervalIntegral.integral_const_mul]
    have hsq : s n ^ 2 = l2NormSq T (v n) := Real.sq_sqrt (hl2_pos n).le
    calc ((s n)⁻¹) ^ 2 * (∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a (v n) t‖ ^ 2)
        < ((s n)⁻¹) ^ 2 * ((1 / ((n : ℝ) + 1)) * l2NormSq T (v n)) :=
          mul_lt_mul_of_pos_left (hv_lt n) (sq_pos_of_pos (inv_pos.mpr (hs_pos n)))
      _ = 1 / ((n : ℝ) + 1) := by rw [← hsq]; field_simp [(hs_pos n).ne']
  have hw_holder_abs : ∀ (n : ℕ) {p q : ℝ}, p ∈ Set.Icc 0 T → q ∈ Set.Icc 0 T →
      ‖extIcc T (w n) q - extIcc T (w n) p‖ ≤
        Real.sqrt |q - p| * Real.sqrt (1 / ((n : ℝ) + 1)) := by
    have hle_case : ∀ (n : ℕ) {p q : ℝ}, p ∈ Set.Icc 0 T → q ∈ Set.Icc 0 T → p ≤ q →
        ‖extIcc T (w n) q - extIcc T (w n) p‖ ≤
          Real.sqrt (q - p) * Real.sqrt (1 / ((n : ℝ) + 1)) := fun n p q hp hq hpq ↦ by
      have hv_adm : v n ∈ admissibleSet T a :=
        ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) (v n)).mp (hv_dom n)).1
      have hsub0p : Set.uIcc 0 p ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le hp.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hp.2
      have hsubpq : Set.uIcc p q ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hp.1 hq.2
      have hsub_Ioc : Set.Ioc p q ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hp.1 hq.2
      have hftc : extIcc T (w n) q - extIcc T (w n) p = ∫ t in p..q, dw n t := by
        dsimp [w, dw]
        rw [extIcc_smul, extIcc_smul, ← smul_sub,
          show extIcc T (v n) q - extIcc T (v n) p =
            (extIcc T (v n) q - extIcc T (v n) 0) - (extIcc T (v n) p - extIcc T (v n) 0) by abel,
          extIcc_sub_eq_integral_pathWeakDeriv hv_adm hq,
          extIcc_sub_eq_integral_pathWeakDeriv hv_adm hp,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_pathWeakDeriv T a (v n)).mono_set hsub0p)
            ((intervalIntegrable_pathWeakDeriv T a (v n)).mono_set hsubpq),
          add_sub_cancel_left]
        exact (intervalIntegral.integral_smul (s n)⁻¹ _).symm
      have hint_le : (∫ t in p..q, ‖dw n t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..T, ‖dw n t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hT.le]
        exact MeasureTheory.setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hdw_sq_int n))
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx ↦ hsub_Ioc hx)
      rw [hftc]
      calc ‖∫ t in p..q, dw n t‖
          ≤ ∫ t in p..q, ‖dw n t‖ := intervalIntegral.norm_integral_le_integral_norm hpq
        _ ≤ Real.sqrt (q - p) * Real.sqrt (∫ t in p..q, ‖dw n t‖ ^ 2) :=
            integral_le_sqrt_mul_sqrt_sq hpq ((hdw_int n).norm.mono_set hsubpq)
              ((hdw_sq_int n).mono_set hsubpq)
        _ ≤ Real.sqrt (q - p) * Real.sqrt (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (hint_le.trans (hdw_sq_lt n).le)) (Real.sqrt_nonneg _)
    intro n p q hp hq
    rcases le_total p q with hpq | hqp
    · rw [abs_of_nonneg (sub_nonneg.mpr hpq)]; exact hle_case n hp hq hpq
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqp)]
      exact hle_case n hq hp hqp
  have h1_le : ∀ n : ℕ, Real.sqrt (1 / ((n : ℝ) + 1)) ≤ 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using Real.sqrt_le_sqrt h1
  have hequi : Equicontinuous fun n ↦ ⇑(w n) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr ?_)
    refine fun ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun t₁ t₂ ht₁₂ n ↦ ?_⟩
    rw [dist_eq_norm, ← extIcc_coe hT.le (w n) t₁, ← extIcc_coe hT.le (w n) t₂]
    have hdist_lt : |(t₁ : ℝ) - (t₂ : ℝ)| < ε ^ 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht₁₂
    calc ‖extIcc T (w n) t₁ - extIcc T (w n) t₂‖
        ≤ Real.sqrt |(t₁ : ℝ) - (t₂ : ℝ)| * Real.sqrt (1 / ((n : ℝ) + 1)) :=
          hw_holder_abs n t₂.2 t₁.2
      _ ≤ Real.sqrt |(t₁ : ℝ) - (t₂ : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left (h1_le n) (Real.sqrt_nonneg _)
      _ < Real.sqrt (ε ^ 2) := by
          rw [mul_one]; exact Real.sqrt_lt_sqrt (abs_nonneg _) hdist_lt
      _ = ε := Real.sqrt_sq hε.le
  have hw_bdd : ∀ n : ℕ, ‖w n‖ ≤ (Real.sqrt T)⁻¹ + Real.sqrt T := fun n ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [← extIcc_coe hT.le (w n) t]
    have hosc : ∀ p ∈ Set.Icc 0 T, ∀ q ∈ Set.Icc 0 T,
        ‖extIcc T (w n) q - extIcc T (w n) p‖ ≤ Real.sqrt T := fun p hp q hq ↦ by
      calc ‖extIcc T (w n) q - extIcc T (w n) p‖
          ≤ Real.sqrt |q - p| * Real.sqrt (1 / ((n : ℝ) + 1)) := hw_holder_abs n hp hq
        _ ≤ Real.sqrt T * 1 := mul_le_mul
            (Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith [hq.1, hp.2], by linarith [hq.2, hp.1]⟩))
            (h1_le n) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt T := mul_one _
    have hb := sup_norm_le_of_l2_and_osc hT (w n) hosc t.2
    rwa [hw_l2 n, Real.sqrt_one, mul_one] at hb
  have hcomp : IsCompact (closure (Set.range w)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Metric.closedBall 0 ((Real.sqrt T)⁻¹ + Real.sqrt T), isCompact_closedBall _ _, fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (ContinuousMap.norm_coe_le_norm (w n) t).trans (hw_bdd n)⟩
  obtain ⟨w₀, _, φ, hφ, htend⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hw₀_const : ∀ p ∈ Set.Icc 0 T, ∀ q ∈ Set.Icc 0 T, extIcc T w₀ q = extIcc T w₀ p := by
    intro p hp q hq
    have hp_t : Tendsto (fun k ↦ extIcc T (w (φ k)) p) atTop (𝓝 (extIcc T w₀ p)) := by
      simpa [Function.comp_def, extIcc_of_mem hT.le _ hp] using
        (continuous_eval_const ⟨p, hp⟩).continuousAt.tendsto.comp htend
    have hq_t : Tendsto (fun k ↦ extIcc T (w (φ k)) q) atTop (𝓝 (extIcc T w₀ q)) := by
      simpa [Function.comp_def, extIcc_of_mem hT.le _ hq] using
        (continuous_eval_const ⟨q, hq⟩).continuousAt.tendsto.comp htend
    have hrhs_tend : Tendsto (fun k ↦ Real.sqrt |q - p| * Real.sqrt (1 / ((φ k : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [Real.sqrt_zero] at hsqrt; simpa using tendsto_const_nhds.mul hsqrt
    have hnorm0 : ‖extIcc T w₀ q - extIcc T w₀ p‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hq_t.sub hp_t).norm hrhs_tend
        (Filter.Eventually.of_forall fun k ↦ hw_holder_abs (φ k) hp hq)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))
  have hw₀_l2 : l2NormSq T w₀ = 1 := by
    have hcont_l2 : Continuous (l2NormSq T : PathSpace T N → ℝ) := by
      rw [Metric.continuous_iff]
      intro u₀ ε hε
      let B : ℝ := 2 * ‖u₀‖ + 1
      refine ⟨min 1 (ε / (T * B + 1)), lt_min zero_lt_one (by positivity), fun u hu ↦ ?_⟩
      rw [dist_eq_norm] at hu ⊢
      have hu_lt1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
      have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at this; linarith
      simp only [l2NormSq_def]
      have hu_int : IntervalIntegrable (fun t ↦ ‖extIcc T u t‖ ^ 2) volume 0 T :=
        ((continuous_extIcc hT.le u).norm.pow 2).intervalIntegrable 0 T
      have hu₀_int : IntervalIntegrable (fun t ↦ ‖extIcc T u₀ t‖ ^ 2) volume 0 T :=
        ((continuous_extIcc hT.le u₀).norm.pow 2).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_sub hu_int hu₀_int]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ ‖extIcc T u t‖ ^ 2 - ‖extIcc T u₀ t‖ ^ 2) (a := 0) (b := T)
        (C := ‖u - u₀‖ * B) fun t _ ↦ by
          rw [Real.norm_eq_abs, show ‖extIcc T u t‖ ^ 2 - ‖extIcc T u₀ t‖ ^ 2 =
            (‖extIcc T u t‖ - ‖extIcc T u₀ t‖) * (‖extIcc T u t‖ + ‖extIcc T u₀ t‖) by ring,
            abs_mul]
          refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans
            (by rw [← extIcc_sub]; exact norm_extIcc_le_norm hT.le (u - u₀) t)) ?_
            (abs_nonneg _) (norm_nonneg _)
          rw [abs_of_nonneg (by positivity)]
          have := norm_extIcc_le_norm hT.le u t; have := norm_extIcc_le_norm hT.le u₀ t
          dsimp [B]; linarith
      rw [sub_zero, abs_of_nonneg hT.le] at hb
      have hu_lt2 : ‖u - u₀‖ < ε / (T * B + 1) := hu.trans_le (min_le_right _ _)
      calc ‖∫ t in (0 : ℝ)..T, (‖extIcc T u t‖ ^ 2 - ‖extIcc T u₀ t‖ ^ 2)‖
          ≤ (‖u - u₀‖ * B) * T := hb
        _ < (ε / (T * B + 1)) * (T * B + 1) := by
            rw [show (‖u - u₀‖ * B) * T = ‖u - u₀‖ * (T * B) by ring]
            exact mul_lt_mul'' hu_lt2 (by linarith) (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    exact tendsto_nhds_unique (hcont_l2.continuousAt.tendsto.comp htend)
      (tendsto_const_nhds.congr fun k ↦ (hw_l2 (φ k)).symm)
  have htrace_mem : endpointTrace hT.le w₀ ∈
      closure (conicalHull {z : EndpointSpace N | j z ≠ ⊤}) ∩ diagSubspace N := by
    have hcont_tr := (continuous_endpointTrace hT.le).continuousAt.tendsto.comp htend
    refine ⟨mem_closure_of_tendsto hcont_tr (Filter.Eventually.of_forall fun k ↦ ?_), ?_⟩
    · exact mem_conicalHull_iff.mpr ⟨(s (φ k))⁻¹, inv_nonneg.mpr (hs_pos (φ k)).le,
        endpointTrace hT.le (v (φ k)),
        ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) (v (φ k))).mp (hv_dom (φ k))).2,
        endpointTrace_smul hT.le _ _⟩
    · rw [mem_diagSubspace_iff, fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, endLeft_def,
        endRight_def, ← extIcc_of_mem hT.le w₀ (Set.left_mem_Icc.mpr hT.le),
        ← extIcc_of_mem hT.le w₀ (Set.right_mem_Icc.mpr hT.le)]
      exact hw₀_const T (Set.right_mem_Icc.mpr hT.le) 0 (Set.left_mem_Icc.mpr hT.le)
  rw [hcone, Set.mem_singleton_iff] at htrace_mem
  have hw₀_zero : w₀ = 0 := by
    ext t i
    rw [← extIcc_coe hT.le w₀ t, hw₀_const 0 (Set.left_mem_Icc.mpr hT.le) t t.2,
      extIcc_of_mem hT.le w₀ (Set.left_mem_Icc.mpr hT.le)]
    have h0 : endLeft hT.le w₀ = 0 := congrArg (fun z : EndpointSpace N ↦ z.ofLp.1) htrace_mem
    simp at h0; simp [h0]
  rw [hw₀_zero, l2NormSq_zero] at hw₀_l2
  exact zero_ne_one hw₀_l2

/-- Positivity of $\lambda_1(a, j)$ in dimension $N \ge 1$ under
$\overline{\mathrm{cone}\, D(j)} \cap d_N^1 = \{0\}$ (Corollary 4.2, `main.tex` line 656). -/
theorem firstEigenvalueConst_pos_of_closure_conicalHull_inter_diag_eq_zero {N : ℕ} (hN : 0 < N)
    {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (Φ : VecN N → ℝ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j)
    (hcone : closure (conicalHull {z : EndpointSpace N | j z ≠ ⊤}) ∩ diagSubspace N = {0}) :
    0 < firstEigenvalueConst hT.le a Φ j := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    poincare_l2_of_closure_conicalHull_inter_diag_eq_zero hT ha Φ hj hcone
  let e₀ : VecN N := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ := a * T / (2 * Real.pi)
  have hc_pos : 0 < c := div_pos (mul_pos ha hT) (mul_pos two_pos Real.pi_pos)
  let f : ℝ → ℝ := fun t ↦ c * Real.sin (Real.pi * t / T)
  let df : ℝ → ℝ := fun t ↦ (a / 2) * Real.cos (Real.pi * t / T)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (df t) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        ((hasDerivAt_id t).const_mul Real.pi).div_const T
    refine (((Real.hasDerivAt_sin (Real.pi * t / T)).comp t harg).const_mul c).congr_deriv ?_
    dsimp [c, df]; field_simp [hT.ne', Real.pi_ne_zero]
  let u : PathSpace T N :=
    ⟨fun t : Set.Icc (0 : ℝ) T ↦ f (t : ℝ) • e₀,
      ((continuous_const.mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T))).comp
        continuous_subtype_val).smul continuous_const⟩
  have hu_ext : ∀ t : ℝ, extIcc T u t = f (Set.projIcc 0 T hT.le t : ℝ) • e₀ := fun t ↦ by
    simp [extIcc_def, hT.le, u]
  have hu_dw : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (extIcc T u) (df t • e₀) (Set.Icc 0 T) t := fun t ht ↦
    ((hf_deriv t).smul_const e₀).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [hu_ext, Set.projIcc_of_mem hT.le hs])
      (by rw [hu_ext, Set.projIcc_of_mem hT.le ht])
  have hu_c1 : IsC1Path T u := ⟨fun t ht ↦ (hu_dw t ht).differentiableWithinAt,
    ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const T))).smul continuous_const).continuousOn.congr
      fun t ht ↦ (hu_dw t ht).derivWithin (uniqueDiffOn_Icc hT t ht)⟩
  have hu_adm : u ∈ admissibleSet T a := hu_c1.mem_admissibleSet hT.le fun t ht ↦ by
    rw [pathDeriv_def, (hu_dw t ht).derivWithin (uniqueDiffOn_Icc hT t ht), norm_smul, he₀_norm,
      mul_one, Real.norm_eq_abs]
    dsimp [df]; rw [abs_mul, abs_of_pos (half_pos ha)]
    calc (a / 2) * |Real.cos (Real.pi * t / T)|
        ≤ (a / 2) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ a := by linarith
  have hu_trace0 : endpointTrace hT.le u = 0 := by
    rw [endpointTrace_def, ← endpointPair_zero, endpointPair_inj]
    exact ⟨by simp [u, f], by simp [u, f, mul_div_cancel_right₀ _ hT.ne']⟩
  have hu_dom : u ∈ {w | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} := by
    rw [domain_psi_add_j_eq hT.le Φ hj]; exact ⟨hu_adm, by simp [hu_trace0, hj.2.2.2.1]⟩
  have hu_ne0 : u ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun p : PathSpace T N ↦ p ⟨T / 2, ⟨by positivity, by linarith⟩⟩) h0
    have hsin : Real.sin (Real.pi * (T / 2) / T) = 1 := by
      rw [show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp [hT.ne'], Real.sin_pi_div_two]
    apply smul_ne_zero hc_pos.ne' (by simp [e₀] : e₀ ≠ 0)
    simpa [u, f, hsin] using hval
  have hS_ne : {r : ℝ | ∃ w : PathSpace T N,
      w ∈ {z | psiFunctional T a Φ z + jFunctional hT.le j z ≠ ⊤} ∧ w ≠ 0 ∧
        r = (∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a w t‖ ^ 2) / l2NormSq T w}.Nonempty :=
    ⟨(∫ t in (0 : ℝ)..T, ‖pathWeakDeriv T a u t‖ ^ 2) / l2NormSq T u, u, hu_dom, hu_ne0, rfl⟩
  refine lt_of_lt_of_le hc₀_pos (le_csInf hS_ne ?_)
  rintro r ⟨w, hw_dom, hw_ne0, rfl⟩
  exact (le_div_iff₀ (lt_of_le_of_ne (l2NormSq_nonneg hT.le w)
    (Ne.symm (mt (l2NormSq_eq_zero_iff hT).mp hw_ne0)))).mpr (hc₀ w hw_dom)

/-- **Corollary 4.2** (`\label{corl1}`, `main.tex` lines 649–657): if
$\overline{\mathrm{cone}\, D(j)} \cap d_N^1 = \{0\}$, then problem (1.1)–(1.2) admits at least
one solution $u$, which is a global minimizer of $\mathcal{E}$ on $C([0, T]; \mathbb{R}^N)$. -/
theorem cor_4_2_corl1 {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hcone : closure (conicalHull {z : EndpointSpace N | j z ≠ ⊤}) ∩ diagSubspace N = {0}) :
    ∃ u : PathSpace T N,
      IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u ∧ IsProblemSolution T a ϕ F j u := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : Subsingleton (PathSpace T 0) := ⟨fun u v ↦ by ext t i; exact Fin.elim0 i⟩
    have hmin : IsMinOn (energyFunctional hT.le a Φ j F) Set.univ (0 : PathSpace T 0) :=
      fun v _ ↦ by rw [Set.mem_ofPred_eq, Subsingleton.elim v 0]
    exact ⟨0, hmin, thm_3_2_critpoint hΦ hF hj hT
      (isEnergyCriticalPoint_of_isMinOn_energyFunctional hT.le hΦ hF hj hmin)⟩
  · obtain ⟨_, u, _, hmin, _, hsol⟩ := thm_4_1_l1poz hΦ hF hj hT
      (firstEigenvalueConst_pos_of_closure_conicalHull_inter_diag_eq_zero hN hT hΦ.1 Φ hj hcone)
    exact ⟨u, hmin, hsol⟩
private lemma dom_indicatorEReal {α : Type*} (C : Set α) :
    {z : α | MonotoneOperator.indicatorEReal C z ≠ ⊤} = C := by
  ext z; exact ⟨fun hz ↦ by_contra fun hnot ↦ hz (MonotoneOperator.indicatorEReal_of_notMem hnot),
    fun hz ↦ by simp [MonotoneOperator.indicatorEReal_of_mem hz]⟩

/-- **Remark 4.3 (ii)** (`\label{remark4}`, `main.tex` line 664): universal solvability of the
homogeneous Dirichlet problem ($j = I_{\{0\}}$). -/
theorem remark_4_3_dirichlet_solvable {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) (hT : 0 < T) :
    ∃ u : PathSpace T N,
      IsMinOn (energyFunctional hT.le a Φ
        (MonotoneOperator.indicatorEReal {(0 : EndpointSpace N)}) F) Set.univ u ∧
      IsProblemSolution T a ϕ F (MonotoneOperator.indicatorEReal {(0 : EndpointSpace N)}) u := by
  have hj := isBoundaryPotential_indicatorEReal (N := N) isClosed_singleton (convex_singleton 0) rfl
  have hcone : closure (conicalHull
      {z : EndpointSpace N | MonotoneOperator.indicatorEReal {(0 : EndpointSpace N)} z ≠ ⊤}) ∩
      diagSubspace N = {0} := by
    rw [dom_indicatorEReal, show conicalHull ({0} : Set (EndpointSpace N)) = {0} by
      ext z; simp only [mem_conicalHull_iff, Set.mem_singleton_iff, exists_eq_left, smul_zero]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, le_rfl, h⟩⟩, closure_singleton]
    ext z; simp
  exact cor_4_2_corl1 hΦ hF hj hT hcone

/-- **Remark 4.3 (ii)** (`\label{remark4}`, `main.tex` line 664): universal solvability of the
antiperiodic problem ($j = I_{d_N^2}$). -/
theorem remark_4_3_antiperiodic_solvable {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) (hT : 0 < T) :
    ∃ u : PathSpace T N,
      IsMinOn (energyFunctional hT.le a Φ
        (MonotoneOperator.indicatorEReal (antidiagSubspace N)) F) Set.univ u ∧
      IsProblemSolution T a ϕ F (MonotoneOperator.indicatorEReal (antidiagSubspace N)) u := by
  have hj := isBoundaryPotential_indicatorEReal (isClosed_antidiagSubspace N)
    (convex_antidiagSubspace N) (zero_mem_antidiagSubspace N)
  have hcone_eq : conicalHull (antidiagSubspace N) = antidiagSubspace N := by
    refine Subset.antisymm (fun _ ⟨α, _, z, hz, h⟩ ↦ ?_) (subset_conicalHull _)
    subst h; rw [mem_antidiagSubspace_iff] at hz ⊢
    change α • z.ofLp.2 = -(α • z.ofLp.1); rw [hz, smul_neg]
  have hcone : closure (conicalHull
      {z : EndpointSpace N | MonotoneOperator.indicatorEReal (antidiagSubspace N) z ≠ ⊤}) ∩
      diagSubspace N = {0} := by
    rw [dom_indicatorEReal, hcone_eq, (isClosed_antidiagSubspace N).closure_eq]
    ext z; simp only [Set.mem_inter_iff, mem_antidiagSubspace_iff, mem_diagSubspace_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have htwo : (2 : ℝ) • z.ofLp.1 = 0 := by
      calc (2 : ℝ) • z.ofLp.1 = z.ofLp.1 + z.ofLp.1 := two_smul ℝ _
        _ = z.ofLp.1 + z.ofLp.2 := by rw [← h2]
        _ = z.ofLp.1 + (-z.ofLp.1) := by rw [h1]
        _ = 0 := add_neg_cancel _
    have hz1 : z.ofLp.1 = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    rw [← endpointPair_eta z, ← h2, hz1, endpointPair_zero]
  exact cor_4_2_corl1 hΦ hF hj hT hcone

/-- **Remark 4.3 (ii)** (`\label{remark4}`, `\label{nconape}`, `main.tex` lines 665–672):
universal solvability for linear boundary subspace $Y = \{(x, y) : \alpha x = \beta y\}$ whenever
$\alpha \ne \beta$. -/
theorem remark_4_3_linear_bc_solvable {N : ℕ} {T a α β : ℝ} (hαβ : α ≠ β)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (hT : 0 < T) :
    ∃ u : PathSpace T N,
      IsMinOn (energyFunctional hT.le a Φ
        (MonotoneOperator.indicatorEReal (linearBCSubspace N α β : Set (EndpointSpace N))) F)
        Set.univ u ∧
      IsProblemSolution T a ϕ F
        (MonotoneOperator.indicatorEReal (linearBCSubspace N α β : Set (EndpointSpace N))) u := by
  have hj := isBoundaryPotential_indicatorEReal_linearBCSubspace N α β
  have hcone_eq : conicalHull (linearBCSubspace N α β : Set (EndpointSpace N)) =
      (linearBCSubspace N α β : Set (EndpointSpace N)) := by
    refine Subset.antisymm (fun _ ⟨c, _, z, hz, h⟩ ↦ ?_) (subset_conicalHull _)
    subst h; exact (linearBCSubspace N α β).smul_mem c hz
  have hcone : closure (conicalHull {z : EndpointSpace N |
      MonotoneOperator.indicatorEReal (linearBCSubspace N α β : Set (EndpointSpace N)) z ≠ ⊤}) ∩
      diagSubspace N = {0} := by
    rw [dom_indicatorEReal, hcone_eq, (isClosed_linearBCSubspace N α β).closure_eq]
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_linearBCSubspace_iff,
      mem_diagSubspace_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hz1 : z.ofLp.1 = 0 := (smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero, h1, h2] :
      (α - β) • z.ofLp.1 = 0)).resolve_left (sub_ne_zero.mpr hαβ)
    rw [← endpointPair_eta z, ← h2, hz1, endpointPair_zero]
  exact cor_4_2_corl1 hΦ hF hj hT hcone

/-! ### 4. Bounded-Mean Subdomain, Theorem 4.4, and Corollary 4.5 -/

/-- Bounded-mean subdomain $D_\delta(\Psi + J) = \{v \in D(\Psi + J) : |\overline{v}| \le \delta\}$
(`main.tex` line 686). -/
noncomputable def boundedMeanSubdomain {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (δ : ℝ) : Set (PathSpace T N) :=
  {v | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤ ∧ ‖meanVal T v‖ ≤ δ}
theorem boundedMeanSubdomain_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (δ : ℝ) :
    boundedMeanSubdomain hT a Φ j δ =
      {v | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤ ∧ ‖meanVal T v‖ ≤ δ} := by
  unfold boundedMeanSubdomain; rfl

@[simp, grind =] theorem mem_boundedMeanSubdomain_iff {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) (δ : ℝ) {v : PathSpace T N} :
    v ∈ boundedMeanSubdomain hT a Φ j δ ↔
      psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤ ∧ ‖meanVal T v‖ ≤ δ := by
  unfold boundedMeanSubdomain; exact Iff.rfl

/-- **Theorem 4.4** (`\label{minlem}`, `\label{infeq}`, `main.tex` lines 688–712): if
$\inf_{D_\delta(\Psi + J)} \mathcal{E} = \inf_{D(\Psi + J)} \mathcal{E}$ for some $\delta > 0$,
then $\mathcal{E}$ is bounded from below and attains its global minimum at some
$u \in D_\delta(\Psi + J)$, which solves problem (1.1)–(1.2). -/
theorem thm_4_4_minlem {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (hinf_eq : sInf (energyFunctional hT.le a Φ j F '' boundedMeanSubdomain hT.le a Φ j δ) =
      sInf (energyFunctional hT.le a Φ j F ''
        {v | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤})) :
    BddBelow (Set.range (energyFunctional hT.le a Φ j F)) ∧
      ∃ u ∈ boundedMeanSubdomain hT.le a Φ j δ,
        IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u ∧ IsProblemSolution T a ϕ F j u := by
  let R : ℝ := δ + T * Real.sqrt N * a
  have ha : 0 ≤ a := hΦ.1.le
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hS_eq : {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} ∩
      {v : PathSpace T N | ‖meanVal T v‖ ≤ δ} = boundedMeanSubdomain hT.le a Φ j δ := by
    ext v; simp [boundedMeanSubdomain_def]
  obtain ⟨hbdd, u, hu_mem, hmin, _, hsol⟩ := exists_minimizer_of_bdd_sublevel hT hΦ hF hj
    (isClosed_le (continuous_meanVal hT).norm (continuous_const (y := δ)))
    (by simp [hδ.le] : (0 : PathSpace T N) ∈ {v : PathSpace T N | ‖meanVal T v‖ ≤ δ}) hR_nn
    (fun v hv ↦ (ContinuousMap.norm_le _ hR_nn).mpr fun t ↦ by
      have hv_adm := ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv.1).1
      rw [← extIcc_coe hT.le v t, ← add_oscPart T v, extIcc_add, extIcc_const hT.le]
      exact (norm_add_le _ _).trans (add_le_add hv.2
        (oscPart_norm_le_of_mem_admissibleSet hT hv_adm t.2)))
    (fun v ↦ by
      rw [hS_eq, hinf_eq]
      by_cases hv : v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤}
      · exact sInf_le ⟨v, hv, rfl⟩
      · simp only [Set.mem_ofPred_eq, not_not] at hv
        rw [energyFunctional_apply (hT := hT.le) (v := v), hv, EReal.top_add_coe]; exact le_top)
  rw [hS_eq] at hu_mem
  exact ⟨hbdd, u, hu_mem, hmin, hsol⟩

/-- **Corollary 4.5** (`\label{boundproj}`, `main.tex` lines 718–727): if at least one of the
coordinate projections $\Pi_1 D(j)$ or $\Pi_2 D(j)$ is bounded in $\mathbb{R}^N$, then problem
(1.1)–(1.2) admits at least one solution. -/
theorem cor_4_5_boundproj {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hproj : IsBounded (proj1 {z : EndpointSpace N | j z ≠ ⊤}) ∨
      IsBounded (proj2 {z : EndpointSpace N | j z ≠ ⊤})) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  have ha : 0 ≤ a := hΦ.1.le
  have hex_end : ∃ (t₀ : ℝ) (c : ℝ), t₀ ∈ Set.Icc 0 T ∧ 0 ≤ c ∧
      ∀ v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤},
        ‖extIcc T v t₀‖ ≤ c := by
    rcases hproj with hp1 | hp2
    · obtain ⟨c, hc⟩ := hp1.exists_pos_norm_le
      refine ⟨0, c, Set.left_mem_Icc.mpr hT.le, hc.1.le, fun v hv ↦ ?_⟩
      rw [extIcc_of_mem hT.le v (Set.left_mem_Icc.mpr hT.le)]
      exact hc.2 _ ⟨endpointTrace hT.le v,
        ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv).2, rfl⟩
    · obtain ⟨c, hc⟩ := hp2.exists_pos_norm_le
      refine ⟨T, c, Set.right_mem_Icc.mpr hT.le, hc.1.le, fun v hv ↦ ?_⟩
      rw [extIcc_of_mem hT.le v (Set.right_mem_Icc.mpr hT.le)]
      exact hc.2 _ ⟨endpointTrace hT.le v,
        ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv).2, rfl⟩
  obtain ⟨t₀, c, ht₀, hc_nn, hc⟩ := hex_end
  let δ : ℝ := c + T * a + 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdom_eq : boundedMeanSubdomain hT.le a Φ j δ =
      {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤} := by
    ext v
    simp only [mem_boundedMeanSubdomain_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hv
    have hv_adm := ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv).1
    have h0 := hc v hv
    rw [meanVal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := c + T * a)
      (a := 0) (b := T) fun t ht ↦ by
        rw [Set.uIoc_of_le hT.le] at ht
        have hdiff : ‖extIcc T v t - extIcc T v t₀‖ ≤ T * a := by
          calc ‖extIcc T v t - extIcc T v t₀‖ ≤ a * |t - t₀| :=
                norm_sub_le_of_mem_admissibleSet hv_adm ht₀ ⟨ht.1.le, ht.2⟩
            _ ≤ a * T := mul_le_mul_of_nonneg_left
                (abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩) ha
            _ = T * a := mul_comm a T
        have htri := norm_add_le (extIcc T v t₀) (extIcc T v t - extIcc T v t₀)
        rw [add_sub_cancel] at htri; linarith
    rw [sub_zero, abs_of_nonneg hT.le] at hint_le
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, extIcc T v t‖
        ≤ T⁻¹ * ((c + T * a) * T) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)
      _ = c + T * a := by field_simp [hT.ne']
      _ ≤ δ := by dsimp [δ]; linarith
  obtain ⟨_, u, _, _, hsol⟩ := thm_4_4_minlem hΦ hF hj hT hδ (by rw [hdom_eq])
  exact ⟨u, hsol⟩

/-! ### 5. Coordinate-Periodic Potentials, Corollary 4.6, and Example 4.8 -/

/-- Coordinatewise periodicity of $f : \mathbb{R}^N \to \mathbb{R}$ with positive periods
$\omega_1, \dots, \omega_N > 0$ (`main.tex` line 736). -/
def IsCoordPeriodic (N : ℕ) (ω : Fin N → ℝ) (f : VecN N → ℝ) : Prop :=
  (∀ i, 0 < ω i) ∧ ∀ (x : VecN N) (i : Fin N), f (x + ω i • EuclideanSpace.single i 1) = f x

theorem isCoordPeriodic_def (N : ℕ) (ω : Fin N → ℝ) (f : VecN N → ℝ) :
    IsCoordPeriodic N ω f =
      ((∀ i, 0 < ω i) ∧ ∀ (x : VecN N) (i : Fin N),
        f (x + ω i • EuclideanSpace.single i 1) = f x) := by
  unfold IsCoordPeriodic; rfl

private lemma coordPeriodic_add_zsmul {N : ℕ} {ω : Fin N → ℝ} {f : VecN N → ℝ}
    (hf : IsCoordPeriodic N ω f) (x : VecN N) (i : Fin N) (k : ℤ) :
    f (x + ((k : ℝ) * ω i) • EuclideanSpace.single i 1) = f x := by
  have hnat : ∀ (y : VecN N) (n : ℕ),
      f (y + ((n : ℝ) * ω i) • EuclideanSpace.single i 1) = f y := fun y n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show y + (((n + 1 : ℕ) : ℝ) * ω i) • EuclideanSpace.single i 1 =
          (y + ((n : ℝ) * ω i) • EuclideanSpace.single i 1) + ω i • EuclideanSpace.single i 1 by
        push_cast; rw [add_mul, one_mul, add_smul, add_assoc], hf.2, ih]
  cases k with
  | ofNat n => exact hnat x n
  | negSucc n =>
    let y : VecN N := x + ((Int.negSucc n : ℝ) * ω i) • EuclideanSpace.single i 1
    have hx : x = y + (((n + 1 : ℕ) : ℝ) * ω i) • EuclideanSpace.single i 1 := by
      dsimp [y]; rw [add_assoc, ← add_smul, Int.cast_negSucc]; push_cast
      rw [show -(↑n + (1 : ℝ)) * ω i + (↑n + 1) * ω i = 0 by ring, zero_smul, add_zero]
    have h1 := hnat y (n + 1); rw [← hx] at h1; exact h1.symm

private lemma coordPeriodic_add_sum {N : ℕ} {ω : Fin N → ℝ} {f : VecN N → ℝ}
    (hf : IsCoordPeriodic N ω f) (s : Finset (Fin N)) (x : VecN N) (k : Fin N → ℤ) :
    f (x + ∑ i ∈ s, ((k i : ℝ) * ω i) • EuclideanSpace.single i 1) = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, coordPeriodic_add_zsmul hf, ih]

private lemma psiFunctional_add_constPath {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (Φ : VecN N → ℝ)
    (u : PathSpace T N) (y : VecN N) :
    psiFunctional T a Φ (u + constPath T y) = psiFunctional T a Φ u := by
  by_cases hu : u ∈ admissibleSet T a
  · obtain ⟨du, hdu_int, hdu_ae, hdu_ftc⟩ :=
      (isAdmissiblePath_def T a u).mp (mem_admissibleSet_iff.mp hu)
    rw [psiFunctional_eq_of_mem hT hdu_int hdu_ae (fun t ht ↦ by
      simp only [extIcc_add, extIcc_const hT, add_sub_add_right_eq_sub]; exact hdu_ftc t ht),
      psiFunctional_eq_of_mem hT hdu_int hdu_ae hdu_ftc]
  · refine (psiFunctional_of_not_mem fun hmem ↦ hu ?_).trans (psiFunctional_of_not_mem hu).symm
    obtain ⟨du, hdu_int, hdu_ae, hdu_ftc⟩ :=
      (isAdmissiblePath_def T a _).mp (mem_admissibleSet_iff.mp hmem)
    refine mem_admissibleSet_iff.mpr ((isAdmissiblePath_def T a u).mpr
      ⟨du, hdu_int, hdu_ae, fun t ht ↦ ?_⟩)
    have h1 := hdu_ftc t ht
    simp only [extIcc_add, extIcc_const hT, add_sub_add_right_eq_sub] at h1; exact h1

private lemma jFunctional_add_constPath {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {j : EndpointSpace N → EReal}
    (hj_shift : ∀ z ∈ {w : EndpointSpace N | j w ≠ ⊤},
      ∀ ζ ∈ diagSubspace N, z + ζ ∈ {w : EndpointSpace N | j w ≠ ⊤} ∧ j (z + ζ) = j z)
    (u : PathSpace T N) (y : VecN N) :
    jFunctional hT j (u + constPath T y) = jFunctional hT j u := by
  have htr : endpointTrace hT (u + constPath T y) = endpointTrace hT u + endpointPair y y := by
    rw [endpointTrace_add, endpointTrace_def hT (constPath T y), endLeft_const, endRight_const]
  rw [jFunctional_apply, jFunctional_apply, htr]
  by_cases hju : j (endpointTrace hT u) = ⊤
  · rw [hju]; by_contra hne
    have hback := (hj_shift (endpointTrace hT u + endpointPair y y) hne
      (endpointPair (-y) (-y)) (by simp)).1
    rw [add_assoc, ← endpointPair_add, add_neg_cancel, endpointPair_zero, add_zero] at hback
    exact hback hju
  · exact (hj_shift (endpointTrace hT u) hju (endpointPair y y) (by simp)).2

private lemma integral_inner_extIcc_eq_zero_of_meanVal_zero {N : ℕ} {T : ℝ} (hT : 0 < T)
    {h : PathSpace T N} (hh_mean : meanVal T h = 0) (y : VecN N) :
    (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, y⟫_ℝ) = 0 := by
  have hint_h : (∫ t in (0 : ℝ)..T, extIcc T h t) = 0 := by
    rw [meanVal_def, smul_eq_zero] at hh_mean; exact hh_mean.resolve_left (inv_ne_zero hT.ne')
  have hcomm : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, y⟫_ℝ) =
      ⟪∫ t in (0 : ℝ)..T, extIcc T h t, y⟫_ℝ := by
    simpa [real_inner_comm] using (innerSL ℝ y).intervalIntegral_comp_comm
      ((continuous_extIcc hT.le h).intervalIntegrable 0 T)
  rw [hcomm, hint_h, inner_zero_left]

private lemma energyFunctional_forced_add_lattice {N : ℕ} {T a : ℝ} (hT : 0 < T)
    (Φ : VecN N → ℝ) {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) {ω : Fin N → ℝ}
    (hF_per : ∀ t ∈ Set.Icc 0 T, IsCoordPeriodic N ω (F t))
    {j : EndpointSpace N → EReal}
    (hj_shift : ∀ z ∈ {w : EndpointSpace N | j w ≠ ⊤},
      ∀ ζ ∈ diagSubspace N, z + ζ ∈ {w : EndpointSpace N | j w ≠ ⊤} ∧ j (z + ζ) = j z)
    {h : PathSpace T N} (hh_mean : meanVal T h = 0)
    (u : PathSpace T N) (k : Fin N → ℤ) :
    energyFunctional hT.le a Φ j (forcedPotential T F h)
        (u + constPath T (∑ i : Fin N, ((k i : ℝ) * ω i) • EuclideanSpace.single i 1)) =
      energyFunctional hT.le a Φ j (forcedPotential T F h) u := by
  let y : VecN N := ∑ i : Fin N, ((k i : ℝ) * ω i) • EuclideanSpace.single i 1
  have hpot_eq : potentialFunctional T (forcedPotential T F h) (u + constPath T y) =
      potentialFunctional T (forcedPotential T F h) u := by
    rw [potentialFunctional_apply, potentialFunctional_apply]; congr 1
    have hcont1 : ContinuousOn (fun t ↦ forcedPotential T F h t (extIcc T u t)) (Set.Icc 0 T) := by
      simp only [forcedPotential_apply]
      exact (hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le u).continuousOn)
        fun _ ht ↦ ⟨ht, trivial⟩).add
        ((continuous_extIcc hT.le h).inner (continuous_extIcc hT.le u)).continuousOn
    have hint2 : IntervalIntegrable (fun t ↦ ⟪extIcc T h t, y⟫_ℝ) volume 0 T :=
      ((continuous_extIcc hT.le h).inner continuous_const).intervalIntegrable 0 T
    have hcongr : Set.EqOn
        (fun t ↦ forcedPotential T F h t (extIcc T (u + constPath T y) t))
        (fun t ↦ forcedPotential T F h t (extIcc T u t) + ⟪extIcc T h t, y⟫_ℝ)
        (Set.uIcc 0 T) := fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; dsimp only
      rw [forcedPotential_apply, forcedPotential_apply, extIcc_add, extIcc_const hT.le,
        coordPeriodic_add_sum (hF_per t ht) Finset.univ (extIcc T u t) k, inner_add_right]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hT.le) hint2,
      integral_inner_extIcc_eq_zero_of_meanVal_zero hT hh_mean y, add_zero]
  rw [energyFunctional_apply, energyFunctional_apply, psiFunctional_add_constPath hT.le Φ u y,
    jFunctional_add_constPath hT.le hj_shift u y, hpot_eq]

/-- **Corollary 4.6** (`\label{Fperiodic}`, `\label{sysper1}`, `main.tex` lines 732–766):
if $j$ is invariant under diagonal shifts and $F(t, \cdot)$ is coordinatewise periodic with
periods $\omega_1, \dots, \omega_N > 0$, then for every $h \in C([0, T]; \mathbb{R}^N)$ with
$\overline{h} = 0$, the forced system $-\left[\phi(u')\right]' = \nabla_u F(t, u) + h(t)$ subject
to (1.2) admits at least one solution. -/
theorem cor_4_6_Fperiodic {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j)
    (hj_shift : ∀ z ∈ {w : EndpointSpace N | j w ≠ ⊤},
      ∀ ζ ∈ diagSubspace N, z + ζ ∈ {w : EndpointSpace N | j w ≠ ⊤} ∧ j (z + ζ) = j z)
    {ω : Fin N → ℝ} (hF_per : ∀ t ∈ Set.Icc 0 T, IsCoordPeriodic N ω (F t))
    {h : PathSpace T N} (hh_mean : meanVal T h = 0) (hT : 0 < T) :
    ∃ u : PathSpace T N, IsForcedProblemSolution T a ϕ F h j u := by
  have hω_pos : ∀ i : Fin N, 0 < ω i := (hF_per 0 (Set.left_mem_Icc.mpr hT.le)).1
  let δ : ℝ := (∑ i : Fin N, ω i) + 1
  have hδ : 0 < δ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hω_pos i).le) zero_lt_one
  let Fh : ℝ → VecN N → ℝ := forcedPotential T F h
  have hFh : IsPotentialNonlinearity T Fh := hF.forcedPotential hT.le h
  have hsub : boundedMeanSubdomain hT.le a Φ j δ ⊆
      {v | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} :=
    fun v hv ↦ ((mem_boundedMeanSubdomain_iff hT.le a Φ j δ).mp hv).1
  have hinf_eq : sInf (energyFunctional hT.le a Φ j Fh '' boundedMeanSubdomain hT.le a Φ j δ) =
      sInf (energyFunctional hT.le a Φ j Fh ''
        {v | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤}) := by
    refine le_antisymm (le_sInf ?_) (sInf_le_sInf (Set.image_mono hsub))
    rintro _ ⟨u, hu_dom, rfl⟩
    let k : Fin N → ℤ := fun i ↦ ⌊(meanVal T u).ofLp i / ω i⌋
    let y : VecN N := ∑ i : Fin N, (((-k i : ℤ) : ℝ) * ω i) • EuclideanSpace.single i 1
    let v : PathSpace T N := u + constPath T y
    have hv_dom : psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤ := by
      dsimp [v]
      rw [psiFunctional_add_constPath hT.le Φ u y, jFunctional_add_constPath hT.le hj_shift u y]
      exact hu_dom
    have hmean_v : meanVal T v = meanVal T u + y := by
      dsimp [v]; rw [meanVal_def, meanVal_def]
      have hint_add : (∫ t in (0 : ℝ)..T, extIcc T (u + constPath T y) t) =
          (∫ t in (0 : ℝ)..T, extIcc T u t) + T • y := by
        rw [show (fun t ↦ extIcc T (u + constPath T y) t) = fun t ↦ extIcc T u t + y from
          funext fun t ↦ by rw [extIcc_add, extIcc_const hT.le],
          intervalIntegral.integral_add ((continuous_extIcc hT.le u).intervalIntegrable 0 T)
            intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
      rw [hint_add, smul_add, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    have hy_coord : ∀ i : Fin N, y.ofLp i = -((k i : ℝ) * ω i) := fun i ↦ by
      classical
      dsimp [y]; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hv_coord : ∀ i : Fin N, |(meanVal T v).ofLp i| ≤ ω i := fun i ↦ by
      rw [hmean_v, WithLp.ofLp_add, Pi.add_apply, hy_coord i, abs_le]
      have hfl_le := (le_div_iff₀ (hω_pos i)).mp (Int.floor_le ((meanVal T u).ofLp i / ω i))
      have hlt_fl := (div_lt_iff₀ (hω_pos i)).mp (Int.lt_floor_add_one ((meanVal T u).ofLp i / ω i))
      exact ⟨by linarith [(hω_pos i).le], by linarith⟩
    have hv_mean_le : ‖meanVal T v‖ ≤ δ := by
      have hsq : ‖meanVal T v‖ ^ 2 ≤ (∑ i : Fin N, ω i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin N, ‖(meanVal T v).ofLp i‖ ^ 2
            ≤ ∑ i : Fin N, ω i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact sq_le_sq'
                (by linarith [abs_nonneg ((meanVal T v).ofLp i), hv_coord i]) (hv_coord i)
          _ ≤ (∑ i : Fin N, ω i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ (hω_pos i).le
      have hnorm_le : ‖meanVal T v‖ ≤ ∑ i : Fin N, ω i := by
        nlinarith [norm_nonneg (meanVal T v),
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hω_pos i).le]
      exact hnorm_le.trans (by dsimp [δ]; linarith)
    exact sInf_le ⟨v, (mem_boundedMeanSubdomain_iff hT.le a Φ j δ).mpr ⟨hv_dom, hv_mean_le⟩,
      energyFunctional_forced_add_lattice hT Φ hF hF_per hj_shift hh_mean u fun i ↦ -k i⟩
  obtain ⟨_, u, _, _, hsol⟩ := thm_4_4_minlem hΦ hFh hj hT hδ hinf_eq
  exact ⟨u, (isForcedProblemSolution_iff_isProblemSolution hF.2.1 h j u).mpr hsol⟩

/-- **Example 4.8** (`\label{primex}`, `\label{neumfxy}`, `\label{bcondsigmafxy}`,
`main.tex` lines 864–887): for $g(x, y) = f(x - y)$ with convex $C^1$ potential
$f : \mathbb{R}^N \to \mathbb{R}$ satisfying $f(0) = 0$ and $\nabla f(0) = 0$, and boundary
potential $j = g + I_{S_\sigma}$ ($\sigma \in [0, \infty]$), under the periodicity and zero-mean
hypotheses of Corollary 4.6, there exists a solution $u$ of the forced system satisfying both
`IsStripSteklovBC` and the explicit difference-potential conditions (1.5), (4.16), and (4.17)
(`IsDiffStripSteklovBC`). -/
theorem example_4_8_primex {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {ω : Fin N → ℝ}
    (hF_per : ∀ t ∈ Set.Icc 0 T, IsCoordPeriodic N ω (F t))
    {h : PathSpace T N} (hh_mean : meanVal T h = 0)
    {f : VecN N → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hf0 : f 0 = 0) (hgrad0 : gradient f 0 = 0) (σ : ℝ≥0∞) (hT : 0 < T) :
    ∃ u : PathSpace T N,
      IsForcedProblemSolution T a ϕ F h
        (fun z ↦ (f (z.ofLp.1 - z.ofLp.2) : EReal) +
          MonotoneOperator.indicatorEReal (stripSet N σ) z) u ∧
      IsStripSteklovBC hT a ϕ (fun z ↦ f (z.ofLp.1 - z.ofLp.2)) σ u ∧
      IsDiffStripSteklovBC hT a ϕ (gradient f) σ u := by
  let diffL : EndpointSpace N →L[ℝ] VecN N :=
    (WithLp.fstL 2 ℝ (VecN N) (VecN N)) - (WithLp.sndL 2 ℝ (VecN N) (VecN N))
  let g : EndpointSpace N → ℝ := fun z ↦ f (z.ofLp.1 - z.ofLp.2)
  have hg_conv : ConvexOn ℝ Set.univ g := hf_conv.comp_linearMap diffL.toLinearMap
  have hg_diff : Differentiable ℝ g := hf_diff.comp diffL.differentiable
  have hgradg0 : gradient g 0 = 0 := by
    change gradient (fun z : EndpointSpace N ↦ f (z.ofLp.1 - z.ofLp.2)) 0 = 0
    rw [gradient_comp_sub_endpoint hf_diff 0]; simp [hgrad0]
  let j : EndpointSpace N → EReal :=
    fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) z
  have hj :=
    isBoundaryPotential_add_indicatorEReal_stripSet hg_conv hg_diff (by simp [g, hf0]) hgradg0 σ
  have hj_shift : ∀ z ∈ {w : EndpointSpace N | j w ≠ ⊤},
      ∀ ζ ∈ diagSubspace N, z + ζ ∈ {w : EndpointSpace N | j w ≠ ⊤} ∧ j (z + ζ) = j z := by
    intro z hz ζ hζ; rw [mem_diagSubspace_iff] at hζ
    have hdiff : (z + ζ).ofLp.1 - (z + ζ).ofLp.2 = z.ofLp.1 - z.ofLp.2 := by
      change (z.ofLp.1 + ζ.ofLp.1) - (z.ofLp.2 + ζ.ofLp.2) = z.ofLp.1 - z.ofLp.2; rw [hζ]; abel
    have hj_eq : j (z + ζ) = j z := by
      dsimp only [j, g]; rw [hdiff]; congr 1
      by_cases hmem_strip : z ∈ stripSet N σ
      · rw [MonotoneOperator.indicatorEReal_of_mem
          (by rwa [stripSet_def, Set.mem_ofPred_eq, hdiff]),
          MonotoneOperator.indicatorEReal_of_mem hmem_strip]
      · rw [MonotoneOperator.indicatorEReal_of_notMem
          (by rwa [stripSet_def, Set.mem_ofPred_eq, hdiff]),
          MonotoneOperator.indicatorEReal_of_notMem hmem_strip]
    exact ⟨by rw [Set.mem_ofPred_eq, hj_eq]; exact hz, hj_eq⟩
  obtain ⟨u, hu_sol⟩ := cor_4_6_Fperiodic hΦ hF hj hj_shift hF_per hh_mean hT
  have hbc := prop_4_7_condsigma_forced hT hg_conv hg_diff hu_sol
  exact ⟨u, hu_sol, hbc, hbc.to_isDiffStripSteklovBC hT hf_diff (fun _ ↦ rfl) hgrad0⟩

/-- **Example 4.8** (Exponential potential specialization, `main.tex` lines 888–892):
solvability and explicit strip–Steklov boundary conditions for
$f(x) = \frac{1}{2}(e^{\|x\|^2} - 1)$ with gradient $\nabla f(x) = e^{\|x\|^2} x$. -/
theorem example_4_8_exp_norm_sq {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {ω : Fin N → ℝ}
    (hF_per : ∀ t ∈ Set.Icc 0 T, IsCoordPeriodic N ω (F t))
    {h : PathSpace T N} (hh_mean : meanVal T h = 0) (σ : ℝ≥0∞) (hT : 0 < T) :
    ∃ u : PathSpace T N,
      IsForcedProblemSolution T a ϕ F h
        (fun z ↦ (((Real.exp (‖z.ofLp.1 - z.ofLp.2‖ ^ 2) - 1) / 2 : ℝ) : EReal) +
          MonotoneOperator.indicatorEReal (stripSet N σ) z) u ∧
      IsStripSteklovBC hT a ϕ (fun z ↦ (Real.exp (‖z.ofLp.1 - z.ofLp.2‖ ^ 2) - 1) / 2) σ u ∧
      IsDiffStripSteklovBC hT a ϕ (fun x ↦ Real.exp (‖x‖ ^ 2) • x) σ u := by
  let f : VecN N → ℝ := fun x ↦ (Real.exp (‖x‖ ^ 2) - 1) / 2
  have hf_grad : ∀ x : VecN N, HasGradientAt f (Real.exp (‖x‖ ^ 2) • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).exp.sub_const (1 : ℝ)).const_smul (2⁻¹ : ℝ)
    have hfeq : (2⁻¹ : ℝ) • (fun y : VecN N ↦ Real.exp (‖id y‖ ^ 2) - 1) = f :=
      funext fun y ↦ by simp [f, div_eq_inv_mul]
    rw [hfeq] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [id_eq, ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ by
    dsimp only [f, smul_eq_mul]
    have hnorm_le : ‖α • x + β • y‖ ≤ α * ‖x‖ + β * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
    have hsq1 := sq_le_sq' (by linarith [norm_nonneg (α • x + β • y)]) hnorm_le
    have hsq2 : (α * ‖x‖ + β * ‖y‖) ^ 2 ≤ α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 := by
      have hβ_eq : β = 1 - α := by linarith
      rw [hβ_eq]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg hα (sub_nonneg.mpr (by linarith : α ≤ 1))]
    have hexp_conv := convexOn_exp.2 (Set.mem_univ (‖x‖ ^ 2)) (Set.mem_univ (‖y‖ ^ 2)) hα hβ hαβ
    simp only [smul_eq_mul] at hexp_conv
    linarith [Real.exp_le_exp.mpr (hsq1.trans hsq2)]⟩
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_grad x).differentiableAt
  obtain ⟨u, hu_sol, hbc, -⟩ := example_4_8_primex hΦ hF hF_per hh_mean hf_conv hf_diff
    (by simp [f]) (by rw [(hf_grad 0).gradient, smul_zero]) σ hT
  exact ⟨u, hu_sol, hbc,
    hbc.to_isDiffStripSteklovBC hT hf_diff (fun x ↦ (hf_grad x).gradient) (smul_zero _)⟩

/-! ### 6. Anti-Coercive Potentials, Corollary 4.9, and Example 4.10 -/

/-- **Corollary 4.9** (`\label{talp1}`, `\label{ALP1}`, `main.tex` lines 902–922): if
$\nabla_u F$ is uniformly bounded on $[0, T] \times \mathbb{R}^N$ and
$\int_0^T F(t, x)\,dt \to -\infty$ as $|x| \to \infty$, then problem (1.1)–(1.2) admits at least
one solution. -/
theorem cor_4_9_talp1 {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hgrad_bdd : ∃ c₁ : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (F t) x‖ ≤ c₁)
    (hco : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, F t x) (cobounded (VecN N)) atBot) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  obtain ⟨c₁₀, hc₁₀⟩ := hgrad_bdd
  let c₁ : ℝ := max c₁₀ 0
  have hc₁_nn : 0 ≤ c₁ := le_max_right _ _
  have hc₁ : ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (F t) x‖ ≤ c₁ := fun t ht x ↦
    (hc₁₀ t ht x).trans (le_max_left _ _)
  let Cosc : ℝ := c₁ * (T * Real.sqrt N * a)
  have hCosc_nn : 0 ≤ Cosc := by dsimp [Cosc]; have := hΦ.1; positivity
  let B : ℝ := -T * Cosc - 1
  obtain ⟨R, hR⟩ := (isBounded_compl_iff.mpr ((tendsto_atBot.mp hco) B)).subset_closedBall
    (0 : VecN N)
  let δ : ℝ := max R 1; have hδ : 0 < δ := zero_lt_one.trans_le (le_max_right _ _)
  have hsub : boundedMeanSubdomain hT.le a Φ j δ ⊆
      {v | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} :=
    fun v hv ↦ ((mem_boundedMeanSubdomain_iff hT.le a Φ j δ).mp hv).1
  have hinf_eq : sInf (energyFunctional hT.le a Φ j F '' boundedMeanSubdomain hT.le a Φ j δ) =
      sInf (energyFunctional hT.le a Φ j F ''
        {v | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤}) := by
    refine le_antisymm (le_sInf ?_) (sInf_le_sInf (Set.image_mono hsub))
    rintro _ ⟨u, hu_dom, rfl⟩
    by_cases hmean : ‖meanVal T u‖ ≤ δ
    · exact sInf_le ⟨u, (mem_boundedMeanSubdomain_iff hT.le a Φ j δ).mpr ⟨hu_dom, hmean⟩, rfl⟩
    · push Not at hmean
      have hnot_ball : meanVal T u ∉ Metric.closedBall (0 : VecN N) R := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact (le_max_left R 1).trans_lt hmean
      have hco_le : (∫ t in (0 : ℝ)..T, F t (meanVal T u)) ≤ B := by
        by_contra hnot; exact hnot_ball (hR hnot)
      have hu_adm := ((Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) u).mp hu_dom).1
      have hmvt : ∀ t ∈ Set.Icc 0 T, F t (extIcc T u t) ≤ F t (meanVal T u) + Cosc := fun t ht ↦ by
        let x₀ := meanVal T u; let w₀ := extIcc T (oscPart T u) t
        let φ : ℝ → ℝ := fun s ↦ F t (x₀ + s • w₀)
        have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ x₀ + r • w₀) w₀ s := fun s ↦ by
          have hd : HasDerivAt (fun r : ℝ ↦ r • w₀) ((1 : ℝ) • w₀) s :=
            HasDerivAt.smul_const (hasDerivAt_id (𝕜 := ℝ) s) w₀
          rw [one_smul] at hd; exact hd.const_add x₀
        have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun s ↦ ⟪gradient (F t) (x₀ + s • w₀), w₀⟫_ℝ)
          (fun (s : ℝ) _ ↦ by
            let xs : VecN N := x₀ + s • w₀
            have hgf : HasFDerivAt (F t) (InnerProductSpace.toDual ℝ (VecN N) (gradient (F t) xs))
                xs := (hF.2.1 t ht xs).hasGradientAt
            exact (hgf.comp_hasDerivAt s (hline s)).hasDerivWithinAt.congr_deriv (by simp [xs]))
          (fun (s : ℝ) _ ↦ (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hc₁ t ht _) (oscPart_norm_le_of_mem_admissibleSet hT hu_adm ht)
              (norm_nonneg _) hc₁_nn)))
          (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        have hφ10 : φ 1 - φ 0 = F t (extIcc T u t) - F t x₀ := by
          dsimp [φ, x₀, w₀]
          rw [one_smul, zero_smul, add_zero, ← extIcc_const hT.le (meanVal T u) t,
            ← extIcc_add, add_oscPart T u]
        rw [Real.norm_eq_abs, hφ10, sub_zero, norm_one, mul_one] at hbound
        linarith [(abs_le.mp hbound).2]
      have hint_F_le : (∫ t in (0 : ℝ)..T, F t (extIcc T u t)) ≤ -1 := by
        have hintc : IntervalIntegrable (fun t ↦ F t (meanVal T u)) volume 0 T :=
          (hF.1.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc hT.le
        have hmono : (∫ t in (0 : ℝ)..T, F t (extIcc T u t)) ≤
            ∫ t in (0 : ℝ)..T, (F t (meanVal T u) + Cosc) :=
          intervalIntegral.integral_mono_on hT.le
            ((hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le u).continuousOn)
              fun _ ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc hT.le)
            (hintc.add (continuousOn_const.intervalIntegrable_of_Icc hT.le)) hmvt
        rw [intervalIntegral.integral_add hintc
            (continuousOn_const.intervalIntegrable_of_Icc hT.le),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        dsimp [B] at hco_le; linarith
      have h0_mem : (0 : PathSpace T N) ∈ boundedMeanSubdomain hT.le a Φ j δ := by
        rw [mem_boundedMeanSubdomain_iff, psiFunctional_zero hT.le hΦ.1.le Φ,
          jFunctional_zero hT.le hj.2.2.2.1, zero_add, meanVal_zero, norm_zero]
        exact ⟨EReal.zero_ne_top, hδ.le⟩
      have hE0 : energyFunctional hT.le a Φ j F 0 = 0 := by
        rw [energyFunctional_apply, psiFunctional_zero hT.le hΦ.1.le Φ,
          jFunctional_zero hT.le hj.2.2.2.1, potentialFunctional_zero hT.le hF.2.2.2]; simp
      have hinf_le0 : sInf (energyFunctional hT.le a Φ j F '' boundedMeanSubdomain hT.le a Φ j δ) ≤
          (0 : EReal) := hE0 ▸ sInf_le ⟨0, h0_mem, rfl⟩
      refine hinf_le0.trans ((EReal.coe_le_coe_iff.mpr zero_le_one).trans ?_)
      rw [energyFunctional_apply]
      calc ((1 : ℝ) : EReal) = 0 + ((1 : ℝ) : EReal) := (zero_add _).symm
        _ ≤ (psiFunctional T a Φ u + jFunctional hT.le j u) + (potentialFunctional T F u : EReal) :=
            add_le_add
              (add_nonneg (psiFunctional_nonneg hT.le hΦ u) (jFunctional_nonneg hT.le hj u))
              (EReal.coe_le_coe_iff.mpr (by rw [potentialFunctional_apply]; linarith))
  obtain ⟨_, u, _, _, hsol⟩ := thm_4_4_minlem hΦ hF hj hT hδ hinf_eq; exact ⟨u, hsol⟩

/-- **Example 4.10** (`\label{secex}`, `\label{exsysALP}`, `main.tex` lines 925–935):
for $\rho > 0$, $0 < \beta < \pi$, and $h \in C([0, T]; \mathbb{R}^N)$ with $\overline{h} = 0$,
the singular potential system (4.18) with
$F(t, u) = \rho[\cos(|u| - \beta) - \cos \beta - (\sin \beta)|u|] + \langle h(t) \mid u \rangle$
admits at least one solution under any boundary condition $(H_j)$. -/
theorem example_4_10_secex {N : ℕ} {T a ρ β : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    {h : PathSpace T N} (hh_mean : meanVal T h = 0) :
    ∃ u : PathSpace T N,
      IsProblemSolution T a ϕ
        (fun t x ↦ ρ * (Real.cos (‖x‖ - β) - Real.cos β - Real.sin β * ‖x‖) +
          ⟪extIcc T h t, x⟫_ℝ) j u ∧
      (∀ t ∈ Set.Icc 0 T, -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
        (if extIcc T u t = 0 then 0
          else ((ρ * (Real.sin (β - ‖extIcc T u t‖) - Real.sin β)) * ‖extIcc T u t‖⁻¹) •
            extIcc T u t) + extIcc T h t) := by
  let g₁ : ℝ → ℝ := fun r ↦ ρ * (Real.cos (r - β) - Real.cos β - Real.sin β * r)
  let dg₁ : ℝ → ℝ := fun r ↦ ρ * (Real.sin (β - r) - Real.sin β)
  have hg₁_deriv : ∀ r : ℝ, HasDerivAt g₁ (dg₁ r) r := fun r ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - β) 1 r := (hasDerivAt_id (𝕜 := ℝ) r).sub_const β
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s - β)) (-Real.sin (r - β)) r :=
      hsub.cos.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin β * s) (Real.sin β) r := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) r).const_mul (Real.sin β)
    refine (((hd1.sub_const (Real.cos β)).sub hd2).const_mul ρ).congr_deriv ?_
    dsimp [dg₁]; rw [← Real.sin_neg, neg_sub]
  let V : VecN N → ℝ := fun x ↦ g₁ ‖x‖
  let dV : VecN N → VecN N := fun x ↦ if x = 0 then 0 else (dg₁ ‖x‖ * ‖x‖⁻¹) • x
  have hV_grad : ∀ x : VecN N, HasGradientAt V (dV x) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; dsimp [dV]; rw [ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 rfl),
        hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc; have hdg0 : dg₁ 0 = 0 := by simp [dg₁]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (hg₁_deriv 0)) hc)
      filter_upwards [Metric.ball_mem_nhds (0 : VecN N) hδ_pos] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simpa [V, hdg0] using hδ (by simpa [Real.dist_eq] using hy : dist ‖y‖ (0 : ℝ) < δ)
    · dsimp [dV]
      rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hx h0), hasGradientAt_iff_hasFDerivAt]
      have hnorm_eq : (fun y : VecN N ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) :=
        funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
      have hn : HasFDerivAt (fun y : VecN N ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
        rw [hnorm_eq]; refine (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).sqrt
          (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne').congr_fderiv ?_
        ext y; simp only [id_eq, ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Real.sqrt_sq (norm_nonneg x)]
        field_simp [(norm_pos_iff.mpr hx).ne']
      refine ((hg₁_deriv ‖x‖).comp_hasFDerivAt x hn).congr_fderiv ?_
      ext y; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; ring
  have hdV_cont : Continuous dV := by
    rw [continuous_iff_continuousAt]; intro x₀
    by_cases hx₀ : x₀ = 0
    · subst hx₀; rw [Metric.continuousAt_iff]; intro ε hε
      have hdg0 : dg₁ 0 = 0 := by simp [dg₁]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((by dsimp [dg₁]; fun_prop : Continuous dg₁).continuousAt) ε hε
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩; rw [dist_eq_norm] at hx ⊢
      dsimp [dV]; rw [ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 rfl), sub_zero]
      split_ifs with hx0
      · simpa using hε
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
        have h1 := hδ (by simpa [Real.dist_eq] using hx : dist ‖x‖ (0 : ℝ) < δ)
        rwa [hdg0, Real.dist_eq, sub_zero] at h1
    · have hopen : IsOpen ({0}ᶜ : Set (VecN N)) := isOpen_compl_singleton
      have hcont_on : ContinuousOn (fun x : VecN N ↦ (dg₁ ‖x‖ * ‖x‖⁻¹) • x) ({0}ᶜ) := by
        have hinv : ContinuousOn (fun x : VecN N ↦ ‖x‖⁻¹) ({0}ᶜ) :=
          continuousOn_iff_continuous_domRestrict.mpr (Continuous.inv₀
            (continuous_norm.comp continuous_subtype_val) fun x ↦ norm_ne_zero_iff.mpr x.2)
        exact (((by dsimp [dg₁]; fun_prop : Continuous fun x : VecN N ↦ dg₁ ‖x‖).continuousOn).mul
          hinv).smul continuousOn_id
      have hev : dV =ᶠ[𝓝 x₀] fun x : VecN N ↦ (dg₁ ‖x‖ * ‖x‖⁻¹) • x :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hx₀) fun x hx ↦ by
          dsimp [dV]; exact ite_eq_right_iff.mpr fun h0 ↦ False.elim (hx h0)
      exact (hcont_on.continuousAt (hopen.mem_nhds hx₀)).congr_of_eventuallyEq hev
  let F₀ : ℝ → VecN N → ℝ := fun _ x ↦ V x
  have hF₀ : IsPotentialNonlinearity T F₀ := by
    have hV_diff : Differentiable ℝ V := fun x ↦ (hV_grad x).differentiableAt
    refine ⟨(hV_diff.continuous.comp continuous_snd).continuousOn,
      fun _ _ ↦ hV_diff, ?_, fun _ _ ↦ by simp [F₀, V, g₁]⟩
    have hrew : (fun p : ℝ × VecN N ↦ gradient (F₀ p.1) p.2) = fun p ↦ dV p.2 :=
      funext fun p ↦ (hV_grad p.2).gradient
    rw [hrew]; exact (hdV_cont.comp continuous_snd).continuousOn
  let F : ℝ → VecN N → ℝ := forcedPotential T F₀ h
  have hF : IsPotentialNonlinearity T F := hF₀.forcedPotential hT.le h
  have hgrad_F : ∀ (t : ℝ) (x : VecN N), gradient (F t) x = dV x + extIcc T h t := fun t x ↦ by
    refine HasGradientAt.gradient ?_
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hV_grad x)
    have h2 : HasFDerivAt (fun y : VecN N ↦ ⟪extIcc T h t, y⟫_ℝ)
        (innerSL ℝ (extIcc T h t)) x := (innerSL ℝ (extIcc T h t)).hasFDerivAt
    have hfeq : F t = fun y ↦ V y + ⟪extIcc T h t, y⟫_ℝ :=
      funext fun y ↦ forcedPotential_def T F₀ h t y
    rw [hfeq, hasGradientAt_iff_hasFDerivAt, map_add]
    convert h1.add h2 using 1; ext y; simp
  have hgrad_bdd : ∃ c₁ : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (F t) x‖ ≤ c₁ := by
    refine ⟨2 * ρ + ‖h‖, fun t _ x ↦ ?_⟩
    have hdV_le : ‖dV x‖ ≤ 2 * ρ := by
      dsimp [dV]; split_ifs with hx
      · rw [norm_zero]; positivity
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]
        dsimp [dg₁]; rw [abs_mul, abs_of_pos hρ]
        have hsin_le : |Real.sin (β - ‖x‖) - Real.sin β| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (β - ‖x‖), Real.abs_sin_le_one β])
        nlinarith [hρ, hsin_le]
    rw [hgrad_F]; exact (norm_add_le _ _).trans (add_le_add hdV_le (norm_extIcc_le_norm hT.le h t))
  have hco : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, F t x) (cobounded (VecN N)) atBot := by
    rw [tendsto_atBot]; intro B; change IsCobounded {x : VecN N | ∫ t in (0 : ℝ)..T, F t x ≤ B}
    rw [← isBounded_compl_iff]
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
    refine (Metric.isBounded_closedBall (x := (0 : VecN N))
      (r := max 0 ((1 - Real.cos β - B / (T * ρ)) / Real.sin β + 1))).subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hint_F : (∫ t in (0 : ℝ)..T, F t x) = T * V x := by
      dsimp [F]; simp only [forcedPotential_apply]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((continuous_extIcc hT.le h).inner continuous_const).intervalIntegrable 0 T),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        integral_inner_extIcc_eq_zero_of_meanVal_zero hT hh_mean x, add_zero]
    rw [hint_F] at hx
    have hV_le : V x ≤ ρ * (1 - Real.cos β - Real.sin β * ‖x‖) := by
      dsimp [V, g₁]; have hcos := Real.cos_le_one (‖x‖ - β); nlinarith
    have h1 : B / (T * ρ) < 1 - Real.cos β - Real.sin β * ‖x‖ := by
      rw [div_lt_iff₀ (mul_pos hT hρ)]; nlinarith
    have h2 : ‖x‖ < (1 - Real.cos β - B / (T * ρ)) / Real.sin β := by
      rw [lt_div_iff₀ hsin_pos]; linarith
    exact (by linarith : ‖x‖ ≤ (1 - Real.cos β - B / (T * ρ)) / Real.sin β + 1).trans
      (le_max_right _ _)
  obtain ⟨u, hsol⟩ := cor_4_9_talp1 hΦ hF hj hT hgrad_bdd hco
  have hode : ∀ t ∈ Set.Icc 0 T, -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
      (if extIcc T u t = 0 then 0
        else ((ρ * (Real.sin (β - ‖extIcc T u t‖) - Real.sin β)) * ‖extIcc T u t‖⁻¹) •
          extIcc T u t) + extIcc T h t := fun t ht ↦ by
    have heq := ((isProblemSolution_iff_of_pos hT).mp hsol).2.2.2.2.1 t ht
    rw [hgrad_F] at heq; exact heq
  have hFeq : F = fun t x ↦
      ρ * (Real.cos (‖x‖ - β) - Real.cos β - Real.sin β * ‖x‖) + ⟪extIcc T h t, x⟫_ℝ :=
    funext fun t ↦ funext fun x ↦ forcedPotential_def T F₀ h t x
  rw [hFeq] at hsol; exact ⟨u, hsol, hode⟩

/-- **Example 4.10** (Scalar pendulum specialization $N = 1$, $\beta = 0$,
`main.tex` lines 936–938): solvability of the forced singular pendulum equation
$\left[\phi(u')\right]' = \rho \sin u - h(t)$ via Corollary 4.6. -/
theorem example_4_10_pendulum {T a ρ : ℝ} {Φ : VecN 1 → ℝ} {ϕ : VecN 1 → VecN 1}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace 1 → EReal}
    (hj : IsBoundaryPotential j)
    (hj_shift : ∀ z ∈ {w : EndpointSpace 1 | j w ≠ ⊤},
      ∀ ζ ∈ diagSubspace 1, z + ζ ∈ {w : EndpointSpace 1 | j w ≠ ⊤} ∧ j (z + ζ) = j z)
    (hT : 0 < T) {h : PathSpace T 1} (hh_mean : meanVal T h = 0) :
    ∃ u : PathSpace T 1,
      IsForcedProblemSolution T a ϕ (fun _ x ↦ ρ * (Real.cos (x.ofLp 0) - 1)) h j u ∧
      IsProblemSolution T a ϕ
        (fun t x ↦ ρ * (Real.cos (x.ofLp 0) - 1) + ⟪extIcc T h t, x⟫_ℝ) j u ∧
      (∀ t ∈ Set.Icc 0 T, derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
        (ρ * Real.sin ((extIcc T u t).ofLp 0)) • EuclideanSpace.single 0 1 -
          extIcc T h t) := by
  let F₀ : ℝ → VecN 1 → ℝ := fun _ x ↦ ρ * (Real.cos (x.ofLp 0) - 1)
  have hF₀_grad : ∀ (t : ℝ) (x : VecN 1),
      HasGradientAt (F₀ t) ((-ρ * Real.sin (x.ofLp 0)) • EuclideanSpace.single 0 1) x :=
    fun _ x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      let p₀ : VecN 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
      refine (((Real.hasDerivAt_cos (x.ofLp 0)).comp_hasFDerivAt x
        (by simpa [p₀] using p₀.hasFDerivAt)).sub_const (1 : ℝ)).const_mul ρ |>.congr_fderiv ?_
      ext y; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left]
      have hp0 : p₀ y = y.ofLp 0 := rfl
      have hinner : ⟪(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : VecN 1), y⟫_ℝ = y.ofLp 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [hp0, hinner]; ring
  have hF₀ : IsPotentialNonlinearity T F₀ := by
    have hp₀_cont : Continuous (fun x : VecN 1 ↦ x.ofLp 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    refine ⟨((continuous_const.mul ((Real.continuous_cos.comp hp₀_cont).sub
        continuous_const)).comp continuous_snd).continuousOn,
      fun t _ x ↦ (hF₀_grad t x).differentiableAt, ?_, fun _ _ ↦ by simp [F₀]⟩
    rw [show (fun p : ℝ × VecN 1 ↦ gradient (F₀ p.1) p.2) =
        fun p ↦ (-ρ * Real.sin (p.2.ofLp 0)) • EuclideanSpace.single 0 1 from
      funext fun p ↦ (hF₀_grad p.1 p.2).gradient]
    exact ((continuous_const.mul (Real.continuous_sin.comp hp₀_cont)).smul
      continuous_const).comp continuous_snd |>.continuousOn
  have hF₀_per : ∀ t ∈ Set.Icc 0 T, IsCoordPeriodic 1 (fun _ ↦ 2 * Real.pi) (F₀ t) := by
    intro _ _; refine ⟨fun _ ↦ mul_pos two_pos Real.pi_pos, fun x i ↦ ?_⟩; fin_cases i
    dsimp [F₀]; simp [Real.cos_add_two_pi]
  obtain ⟨u, hu⟩ := cor_4_6_Fperiodic hΦ hF₀ hj hj_shift hF₀_per hh_mean hT
  have hpend : ∀ t ∈ Set.Icc 0 T, derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
      (ρ * Real.sin ((extIcc T u t).ofLp 0)) • EuclideanSpace.single 0 1 - extIcc T h t :=
    fun t ht ↦ by
      have hsol_f := hu; rw [isForcedProblemSolution_def] at hsol_f
      have h1 := hsol_f.choose_spec.2.2.2.2.1 t ht
      rw [(hF₀_grad t (extIcc T u t)).gradient] at h1
      have h2 := congrArg Neg.neg h1; rw [neg_neg] at h2; rw [h2]; module
  have hsol := (isForcedProblemSolution_iff_isProblemSolution hF₀.2.1 h j u).mp hu
  have hFeq : forcedPotential T F₀ h = fun t x ↦
      ρ * (Real.cos (x.ofLp 0) - 1) + ⟪extIcc T h t, x⟫_ℝ :=
    funext fun t ↦ funext fun x ↦ forcedPotential_def T F₀ h t x
  rw [hFeq] at hsol; exact ⟨u, hu, hsol, hpend⟩

end Papers.arxiv_2406_09090
