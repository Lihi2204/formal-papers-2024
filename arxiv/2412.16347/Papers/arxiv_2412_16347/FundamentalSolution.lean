module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.AppendixODE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Appendix A (Part 2): Carathéodory Linear ODEs, LTV Solutions, and Fundamental Matrices

This module completes the formalization of Appendix A of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`),
under standard Lean axioms:

* Existence, uniqueness, and compact-interval causality for Carathéodory linear ODEs
  (`solution_L1_unique_on_Icc`, `solution_L1_unique`, `solution_L1_exists`,
  `solution_L1_existsUnique`, Theorem A.2),
* Well-posedness and causality for LTV state-input-output solutions (`solution_tv_exists`,
  `solution_tv_unique`, `solution_tv_causal`, Corollary A.3),
* Linearity of the LTV solution space (`IsStateInputOutputSol.{zero,add,smul,sub}`, Lemma A.4),
* Fundamental solution matrix existence, uniqueness, homogeneous representation, invertibility,
  local absolute continuity of the inverse, and variation of constants
  (`fundamentalSolution_exists`, `fundamentalSolution_unique`, `fundamentalSolution_hom_eq`,
  `fundamentalSolution_isUnit`, `fundamentalSolution_inv_W11Loc`,
  `fundamentalSolution_variationOfConstants`, Theorem A.7).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

/-! ### Section A.4: Carathéodory linear ODEs (Theorem A.2) -/

private theorem integrableOn_mulVec_of_continuousOn {n : ℕ} {a b : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {x : ℝ → Fin n → ℂ}
    (hA : IntegrableOn A (Icc a b) volume) (hx : ContinuousOn x (Icc a b)) :
    IntegrableOn (fun s => A s *ᵥ x s) (Icc a b) volume := by
  have hA_mem : MemLp A 1 (volume.restrict (Icc a b)) := memLp_one_iff_integrable.mpr hA
  have hx_mem : MemLp x ⊤ (volume.restrict (Icc a b)) :=
    (TauCeti.memLpLocReal_iff.mp (hx.memLpLocReal (p := ⊤))) (Icc a b) Subset.rfl isCompact_Icc
  exact memLp_one_iff_integrable.mp <|
    MemLp.of_bilin (r := 1) (fun M v => M *ᵥ v) (n : ℝ≥0) hA_mem hx_mem continuous_matrix_mulVec
      (Filter.Eventually.of_forall fun t => by
        rw [← NNReal.coe_le_coe]
        simpa using norm_mulVec_le_card_mul (A t) (x t))

private theorem ode_Icc_eq_integral {n : ℕ} {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g x : ℝ → Fin n → ℂ} {x₀ : Fin n → ℂ}
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv x t = A t *ᵥ x t + g t)
    (hx₀ : x t₀ = x₀) :
    ∀ t ∈ Icc a b, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s) := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc ht₀ ht
  have hftc : ∫ s in t₀..t, deriv x s = x t - x t₀ :=
    (hx_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hcongr : ∫ s in t₀..t, deriv x s = ∫ s in t₀..t, (A s *ᵥ x s + g s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hs_mem
    have hs_Icc : s ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact hsub (uIoc_subset_uIcc hs_mem)
    exact hs hs_Icc
  rw [hcongr, hx₀] at hftc
  exact eq_add_of_sub_eq' hftc.symm

private theorem ode_Icc_of_eq_integral {n : ℕ} {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g x : ℝ → Fin n → ℂ} {x₀ : Fin n → ℂ}
    (hA : IntegrableOn A (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume)
    (hx_cont : ContinuousOn x (Icc a b))
    (heq : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s)) :
    AbsolutelyContinuousOnInterval x a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), deriv x t = A t *ᵥ x t + g t) ∧ x t₀ = x₀ := by
  have hf : IntegrableOn (fun s => A s *ᵥ x s + g s) (Icc a b) volume :=
    (integrableOn_mulVec_of_continuousOn hA hx_cont).add hg
  obtain ⟨hac_int, hderiv_int⟩ := integralIsAC_Icc_vec hab ht₀ hf
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => x₀) a b :=
    (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_x : AbsolutelyContinuousOnInterval x a b :=
    (hconst.add hac_int).congr fun t ht => (heq t (by rwa [uIcc_of_le hab] at ht)).symm
  have hderiv_x : ∀ᵐ t ∂volume.restrict (Icc a b), deriv x t = A t *ᵥ x t + g t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_int] with t ht ht_oo
    have hev : x =ᶠ[𝓝 t] fun s => x₀ + ∫ u in t₀..s, (A u *ᵥ x u + g u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs
      exact heq s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, deriv_const_add, ht (Ioo_subset_Icc_self ht_oo)]
  have hx₀ : x t₀ = x₀ := by simp [heq t₀ ht₀]
  exact ⟨hac_x, hderiv_x, hx₀⟩

private theorem bielecki_exp_integral {t₀ b : ℝ} (htb : t₀ ≤ b) {α : ℝ → ℝ}
    (hα : IntegrableOn α (Icc t₀ b) volume) :
    ∀ t ∈ Icc t₀ b, ∫ s in t₀..t, α s * Real.exp (∫ u in t₀..s, α u) =
      Real.exp (∫ u in t₀..t, α u) - 1 := by
  intro t ht
  let L : ℝ → ℝ := fun s => ∫ u in t₀..s, α u
  have hα_ii : IntervalIntegrable α volume t₀ b := by
    rw [← uIcc_of_le htb] at hα
    exact hα.intervalIntegrable
  have ht₀_mem : t₀ ∈ uIcc t₀ b := by rw [uIcc_of_le htb]; exact left_mem_Icc.mpr htb
  have hsub : uIcc t₀ t ⊆ uIcc t₀ b := by
    rw [uIcc_of_le ht.1, uIcc_of_le htb]
    exact Icc_subset_Icc_right ht.2
  have hL_ac : AbsolutelyContinuousOnInterval L t₀ t :=
    (hα_ii.absolutelyContinuousOnInterval_intervalIntegral' ht₀_mem).mono hsub
  have hL_deriv : ∀ᵐ s, s ∈ uIoc t₀ t → HasDerivAt L (α s) s := by
    filter_upwards [hα_ii.ae_hasDerivAt_integral] with s hs hs_mem
    exact hs (hsub (uIoc_subset_uIcc hs_mem)) t₀ ht₀_mem
  have hchain := hL_ac.integral_fderiv_apply_eq_sub hL_deriv (Real.contDiff_exp.of_le le_top)
  have hfderiv : ∀ s, fderiv ℝ Real.exp (L s) (α s) = α s * Real.exp (L s) := by
    intro s
    rw [(Real.hasDerivAt_exp (L s)).hasFDerivAt.fderiv]
    simp
  simp_rw [hfderiv] at hchain
  simpa [L] using hchain

private theorem ode_fwd_existsUnique_integral {n : ℕ} {t₀ b : ℝ} (htb : t₀ ≤ b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ} (x₀ : Fin n → ℂ)
    (hA : IntegrableOn A (Icc t₀ b) volume) (hg : IntegrableOn g (Icc t₀ b) volume) :
    (∃ x : ℝ → Fin n → ℂ, ContinuousOn x (Icc t₀ b) ∧
      ∀ t ∈ Icc t₀ b, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s)) ∧
    (∀ x₁ x₂ : ℝ → Fin n → ℂ, ContinuousOn x₁ (Icc t₀ b) → ContinuousOn x₂ (Icc t₀ b) →
      (∀ t ∈ Icc t₀ b, x₁ t = x₀ + ∫ s in t₀..t, (A s *ᵥ x₁ s + g s)) →
      (∀ t ∈ Icc t₀ b, x₂ t = x₀ + ∫ s in t₀..t, (A s *ᵥ x₂ s + g s)) →
      Set.EqOn x₁ x₂ (Icc t₀ b)) := by
  let K : ℝ := 2 * ((n : ℝ) + 1)
  have hK_pos : 0 < K := by positivity
  let α : ℝ → ℝ := fun s => K * ‖A s‖
  have hα_int : IntegrableOn α (Icc t₀ b) volume := hA.norm.const_mul K
  let L : ℝ → ℝ := fun s => ∫ u in t₀..s, α u
  have hL_ac : AbsolutelyContinuousOnInterval L t₀ b := by
    have hα_ii : IntervalIntegrable α volume t₀ b := by
      rw [← uIcc_of_le htb] at hα_int; exact hα_int.intervalIntegrable
    exact hα_ii.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le htb]; exact left_mem_Icc.mpr htb)
  have hL_cont : ContinuousOn L (Icc t₀ b) := by
    rw [← uIcc_of_le htb]; exact hL_ac.continuousOn
  let xOf : C(Icc t₀ b, Fin n → ℂ) → ℝ → Fin n → ℂ :=
    fun z s => Real.exp (L s) • z (Set.projIcc t₀ b htb s)
  have hxOf_cont : ∀ z : C(Icc t₀ b, Fin n → ℂ), ContinuousOn (xOf z) (Icc t₀ b) := fun z =>
    (Real.continuous_exp.comp_continuousOn hL_cont).smul
      (z.continuous.comp continuous_projIcc).continuousOn
  have hint_z : ∀ z : C(Icc t₀ b, Fin n → ℂ),
      IntegrableOn (fun s => A s *ᵥ xOf z s + g s) (Icc t₀ b) volume :=
    fun z => (integrableOn_mulVec_of_continuousOn hA (hxOf_cont z)).add hg
  let Φ : C(Icc t₀ b, Fin n → ℂ) → C(Icc t₀ b, Fin n → ℂ) := fun z =>
    { toFun := fun t =>
        Real.exp (-L t.1) • (x₀ + ∫ s in t₀..t.1, (A s *ᵥ xOf z s + g s))
      continuous_toFun := by
        have h1 : ContinuousOn (fun t => Real.exp (-L t)) (Icc t₀ b) :=
          Real.continuous_exp.comp_continuousOn hL_cont.neg
        have h2 : ContinuousOn (fun t => x₀ + ∫ s in t₀..t, (A s *ᵥ xOf z s + g s)) (Icc t₀ b) := by
          have hac := (integralIsAC_Icc_vec htb (left_mem_Icc.mpr htb) (hint_z z)).1
          have hc : ContinuousOn (fun t => ∫ s in t₀..t, (A s *ᵥ xOf z s + g s)) (Icc t₀ b) := by
            rw [← uIcc_of_le htb]; exact hac.continuousOn
          exact continuousOn_const.add hc
        exact (h1.smul h2).domRestrict }
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hdiff : Φ z₁ t - Φ z₂ t =
        Real.exp (-L t.1) • ∫ s in t₀..t.1,
          (A s *ᵥ (Real.exp (L s) •
            (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))) := by
      have hi1 : IntervalIntegrable (fun s => A s *ᵥ xOf z₁ s + g s) volume t₀ t.1 := by
        have hsub : uIcc t₀ t.1 ⊆ Icc t₀ b := by
          rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
        exact ((hint_z z₁).mono_set hsub).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => A s *ᵥ xOf z₂ s + g s) volume t₀ t.1 := by
        have hsub : uIcc t₀ t.1 ⊆ Icc t₀ b := by
          rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
        exact ((hint_z z₂).mono_set hsub).intervalIntegrable
      change Real.exp (-L t.1) • (x₀ + ∫ s in t₀..t.1, (A s *ᵥ xOf z₁ s + g s)) -
          Real.exp (-L t.1) • (x₀ + ∫ s in t₀..t.1, (A s *ᵥ xOf z₂ s + g s)) = _
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [xOf, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
    rw [ContinuousMap.sub_apply, hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd_int : ∀ s ∈ uIcc t₀ t.1,
        ‖A s *ᵥ (Real.exp (L s) •
          (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖ ≤
          ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (α s * Real.exp (L s)) := by
      intro s _
      rw [Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hz : ‖z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)‖ ≤ ‖z₁ - z₂‖ :=
        ContinuousMap.norm_coe_le_norm (z₁ - z₂) _
      calc
        Real.exp (L s) * ‖A s *ᵥ (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s))‖
            ≤ Real.exp (L s) * ((n : ℝ) * ‖A s‖ * ‖z₁ (Set.projIcc t₀ b htb s) -
              z₂ (Set.projIcc t₀ b htb s)‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_card_mul _ _) (Real.exp_pos _).le
        _ ≤ Real.exp (L s) * (((n : ℝ) + 1) * ‖A s‖ * ‖z₁ - z₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hz
            (norm_nonneg _) (by positivity)
        _ = ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (α s * Real.exp (L s)) := by
          simp only [α, K]; ring
    have hnorm_ii : IntervalIntegrable
        (fun s => ‖A s *ᵥ (Real.exp (L s) •
          (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖) volume t₀ t.1 := by
      have hsub : uIcc t₀ t.1 ⊆ Icc t₀ b := by
        rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
      have hc : ContinuousOn (fun s => Real.exp (L s) •
          (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s))) (Icc t₀ b) :=
        (Real.continuous_exp.comp_continuousOn hL_cont).smul
          ((z₁ - z₂).continuous.comp continuous_projIcc).continuousOn
      exact (IntegrableOn.mono_set (integrableOn_mulVec_of_continuousOn hA hc).norm
        hsub).intervalIntegrable
    have hrhs_ii : IntervalIntegrable
        (fun s => ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (α s * Real.exp (L s))) volume t₀ t.1 := by
      have hsub : uIcc t₀ t.1 ⊆ Icc t₀ b := by
        rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
      have hα_exp : IntegrableOn (fun s => α s * Real.exp (L s)) (Icc t₀ b) volume := by
        have h1 : MemLp α 1 (volume.restrict (Icc t₀ b)) := memLp_one_iff_integrable.mpr hα_int
        have h2 : MemLp (fun s => Real.exp (L s)) ⊤ (volume.restrict (Icc t₀ b)) :=
          (TauCeti.memLpLocReal_iff.mp
            ((Real.continuous_exp.comp_continuousOn hL_cont).memLpLocReal (p := ⊤)))
            (Icc t₀ b) Subset.rfl isCompact_Icc
        exact memLp_one_iff_integrable.mp <|
          MemLp.of_bilin (r := 1) (fun x y : ℝ => x * y) (1 : ℝ≥0) h1 h2 continuous_mul
            (Filter.Eventually.of_forall fun _ => by simp)
      exact (IntegrableOn.mono_set (hα_exp.const_mul _) hsub).intervalIntegrable
    have hint_le : ‖∫ s in t₀..t.1, A s *ᵥ (Real.exp (L s) •
        (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖ ≤
        ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (Real.exp (L t.1) - 1) := by
      calc
        ‖∫ s in t₀..t.1, A s *ᵥ (Real.exp (L s) •
            (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖
            ≤ ∫ s in t₀..t.1, ‖A s *ᵥ (Real.exp (L s) •
              (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in t₀..t.1, ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (α s * Real.exp (L s)) :=
          intervalIntegral.integral_mono_on t.2.1 hnorm_ii hrhs_ii
            fun s hs => hbd_int s (by rwa [uIcc_of_le t.2.1])
        _ = ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * ∫ s in t₀..t.1, α s * Real.exp (L s) :=
          intervalIntegral.integral_const_mul _ _
        _ = ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (Real.exp (L t.1) - 1) := by
          rw [bielecki_exp_integral htb hα_int t.1 t.2]
    have hexp_le : Real.exp (-L t.1) * (Real.exp (L t.1) - 1) ≤ 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [Real.exp_pos (-L t.1)]
    calc
      Real.exp (-L t.1) * ‖∫ s in t₀..t.1, A s *ᵥ (Real.exp (L s) •
          (z₁ (Set.projIcc t₀ b htb s) - z₂ (Set.projIcc t₀ b htb s)))‖
          ≤ Real.exp (-L t.1) * (((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (Real.exp (L t.1) - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * (Real.exp (-L t.1) * (Real.exp (L t.1) - 1)) := by ring
      _ ≤ ((1 / 2 : ℝ) * ‖z₁ - z₂‖) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by norm_num
  have hfix : ∀ x : ℝ → Fin n → ℂ, ContinuousOn x (Icc t₀ b) →
      (∀ t ∈ Icc t₀ b, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s)) →
      ∃ z : C(Icc t₀ b, Fin n → ℂ), Function.IsFixedPt Φ z ∧
        ∀ t, ∀ ht : t ∈ Icc t₀ b, x t = Real.exp (L t) • z ⟨t, ht⟩ := by
    intro x hx_cont hx_eq
    let z : C(Icc t₀ b, Fin n → ℂ) :=
      ⟨fun t => Real.exp (-L t.1) • x t.1,
        ((Real.continuous_exp.comp_continuousOn hL_cont.neg).smul hx_cont).domRestrict⟩
    refine ⟨z, ?_, fun t ht => ?_⟩
    · refine ContinuousMap.ext fun ⟨t, ht⟩ => ?_
      change Real.exp (-L t) • (x₀ + ∫ s in t₀..t, (A s *ᵥ xOf z s + g s)) =
        Real.exp (-L t) • x t
      have hcongr : ∫ s in t₀..t, (A s *ᵥ xOf z s + g s) = ∫ s in t₀..t, (A s *ᵥ x s + g s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        have hs' : s ∈ Icc t₀ b := ⟨hs.1, hs.2.trans ht.2⟩
        have hxs : xOf z s = x s := by
          change Real.exp (L s) • (Real.exp (-L (Set.projIcc t₀ b htb s).1) •
            x (Set.projIcc t₀ b htb s).1) = x s
          rw [Set.projIcc_of_mem htb hs', smul_smul, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_smul]
        rw [hxs]
      rw [hcongr, ← hx_eq t ht]
    · change x t = Real.exp (L t) • (Real.exp (-L t) • x t)
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz_fp, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨xOf z, hxOf_cont z, fun t ht => ?_⟩
    have hzt := congrArg (fun f : C(Icc t₀ b, Fin n → ℂ) => f ⟨t, ht⟩) hz_fp
    change Real.exp (-L t) • (x₀ + ∫ s in t₀..t, (A s *ᵥ xOf z s + g s)) = z ⟨t, ht⟩ at hzt
    calc
      xOf z t = Real.exp (L t) • z ⟨t, ht⟩ := by simp [xOf, Set.projIcc_of_mem htb ht]
      _ = Real.exp (L t) • (Real.exp (-L t) • (x₀ + ∫ s in t₀..t, (A s *ᵥ xOf z s + g s))) := by
        rw [← hzt]
      _ = x₀ + ∫ s in t₀..t, (A s *ᵥ xOf z s + g s) := by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · intro x₁ x₂ h1c h2c h1eq h2eq
    obtain ⟨z₁, hz₁, hx₁⟩ := hfix x₁ h1c h1eq
    obtain ⟨z₂, hz₂, hx₂⟩ := hfix x₂ h2c h2eq
    have hz : z₁ = z₂ := (hcontr.fixedPoint_unique hz₁).trans (hcontr.fixedPoint_unique hz₂).symm
    intro t ht
    rw [hx₁ t ht, hx₂ t ht, hz]

private theorem integrableOn_comp_neg {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Icc a b) volume) :
    IntegrableOn (fun s => f (-s)) (Icc (-b) (-a)) volume := by
  have hii : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab] at hf
    exact hf.intervalIntegrable
  have hii_neg : IntervalIntegrable (fun s => f (-s)) volume (-b) (-a) :=
    ((IntervalIntegrable.iff_comp_neg (f := f) (a := a) (b := b)).mp hii).symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hab)).mp hii_neg

private theorem ode_bwd_existsUnique_integral {n : ℕ} {a t₀ : ℝ} (hat₀ : a ≤ t₀)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ} (x₀ : Fin n → ℂ)
    (hA : IntegrableOn A (Icc a t₀) volume) (hg : IntegrableOn g (Icc a t₀) volume) :
    (∃ x : ℝ → Fin n → ℂ, ContinuousOn x (Icc a t₀) ∧
      ∀ t ∈ Icc a t₀, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s)) ∧
    (∀ x₁ x₂ : ℝ → Fin n → ℂ, ContinuousOn x₁ (Icc a t₀) → ContinuousOn x₂ (Icc a t₀) →
      (∀ t ∈ Icc a t₀, x₁ t = x₀ + ∫ s in t₀..t, (A s *ᵥ x₁ s + g s)) →
      (∀ t ∈ Icc a t₀, x₂ t = x₀ + ∫ s in t₀..t, (A s *ᵥ x₂ s + g s)) →
      Set.EqOn x₁ x₂ (Icc a t₀)) := by
  have hneg_le : -t₀ ≤ -a := neg_le_neg hat₀
  have hA' : IntegrableOn (fun s => -(A (-s))) (Icc (-t₀) (-a)) volume :=
    (integrableOn_comp_neg hat₀ hA).neg
  have hg' : IntegrableOn (fun s => -(g (-s))) (Icc (-t₀) (-a)) volume :=
    (integrableOn_comp_neg hat₀ hg).neg
  obtain ⟨⟨y, hy_cont, hy_eq⟩, hy_uniq⟩ := ode_fwd_existsUnique_integral hneg_le x₀ hA' hg'
  have hrev : ∀ (f : ℝ → Fin n → ℂ) (t : ℝ),
      ∫ s in (-t₀)..(-t), ((-(A (-s))) *ᵥ f s + (-(g (-s)))) =
        ∫ u in t₀..t, (A u *ᵥ f (-u) + g u) := by
    intro f t
    have h1 : ∀ s, (-(A (-s))) *ᵥ f s + (-(g (-s))) = -(A (-s) *ᵥ f (-(-s)) + g (-s)) := by
      intro s
      rw [neg_neg, Matrix.neg_mulVec, neg_add]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_neg (fun u => -(A u *ᵥ f (-u) + g u)),
      intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg, neg_neg, neg_neg]
  refine ⟨⟨fun t => y (-t), hy_cont.comp continuous_neg.continuousOn (fun t ht => by
    simp [ht.1, ht.2]), fun t ht => ?_⟩, ?_⟩
  · dsimp only
    have ht' : -t ∈ Icc (-t₀) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    rw [hy_eq (-t) ht', hrev y t]
  · intro x₁ x₂ h1c h2c h1eq h2eq
    have hmap : MapsTo Neg.neg (Icc (-t₀) (-a)) (Icc a t₀) := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hy12 := hy_uniq (fun u => x₁ (-u)) (fun u => x₂ (-u))
      (h1c.comp continuous_neg.continuousOn hmap) (h2c.comp continuous_neg.continuousOn hmap)
      (fun u hu => by
        have h' := h1eq (-u) (hmap hu)
        have hr := hrev (fun s => x₁ (-s)) (-u)
        simp only [neg_neg] at hr
        rw [h', hr])
      (fun u hu => by
        have h' := h2eq (-u) (hmap hu)
        have hr := hrev (fun s => x₂ (-s)) (-u)
        simp only [neg_neg] at hr
        rw [h', hr])
    intro t ht
    have ht' : -t ∈ Icc (-t₀) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    simpa using hy12 ht'

/-- Local uniqueness and causality on a compact interval `[a, b]` for Carathéodory linear
ODEs. -/
theorem solution_L1_unique_on_Icc {n : ℕ} {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g x₁ x₂ : ℝ → Fin n → ℂ}
    (hA : IntegrableOn A (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume)
    (h1_ac : AbsolutelyContinuousOnInterval x₁ a b)
    (h2_ac : AbsolutelyContinuousOnInterval x₂ a b)
    (h1_ode : ∀ᵐ t ∂volume.restrict (Icc a b), deriv x₁ t = A t *ᵥ x₁ t + g t)
    (h2_ode : ∀ᵐ t ∂volume.restrict (Icc a b), deriv x₂ t = A t *ᵥ x₂ t + g t)
    (hinit : x₁ t₀ = x₂ t₀) :
    Set.EqOn x₁ x₂ (Icc a b) := by
  have h1_int := ode_Icc_eq_integral hab ht₀ h1_ac h1_ode rfl
  have h2_int := ode_Icc_eq_integral hab ht₀ h2_ac h2_ode hinit.symm
  have h1_cont : ContinuousOn x₁ (Icc a b) := by rw [← uIcc_of_le hab]; exact h1_ac.continuousOn
  have h2_cont : ContinuousOn x₂ (Icc a b) := by rw [← uIcc_of_le hab]; exact h2_ac.continuousOn
  intro t ht
  rcases le_total t t₀ with hle | hge
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    exact (ode_bwd_existsUnique_integral ht₀.1 (x₁ t₀) (hA.mono_set hsub) (hg.mono_set hsub)).2
      x₁ x₂ (h1_cont.mono hsub) (h2_cont.mono hsub)
      (fun s hs => h1_int s (hsub hs)) (fun s hs => h2_int s (hsub hs)) ⟨ht.1, hle⟩
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    exact (ode_fwd_existsUnique_integral ht₀.2 (x₁ t₀) (hA.mono_set hsub) (hg.mono_set hsub)).2
      x₁ x₂ (h1_cont.mono hsub) (h2_cont.mono hsub)
      (fun s hs => h1_int s (hsub hs)) (fun s hs => h2_int s (hsub hs)) ⟨hge, ht.2⟩

private theorem solution_L1_exists_on_Icc {n : ℕ} {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ} (x₀ : Fin n → ℂ)
    (hA : IntegrableOn A (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume) :
    ∃ x : ℝ → Fin n → ℂ, AbsolutelyContinuousOnInterval x a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), deriv x t = A t *ᵥ x t + g t) ∧ x t₀ = x₀ := by
  have hsub_L : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hsub_R : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  obtain ⟨xL, hxL_cont, hxL_eq⟩ :=
    (ode_bwd_existsUnique_integral ht₀.1 x₀ (hA.mono_set hsub_L) (hg.mono_set hsub_L)).1
  obtain ⟨xR, hxR_cont, hxR_eq⟩ :=
    (ode_fwd_existsUnique_integral ht₀.2 x₀ (hA.mono_set hsub_R) (hg.mono_set hsub_R)).1
  let x : ℝ → Fin n → ℂ := fun t => if t ≤ t₀ then xL t else xR t
  have hxL_t₀ : xL t₀ = x₀ := by simp [hxL_eq t₀ ⟨ht₀.1, le_rfl⟩]
  have hxR_t₀ : xR t₀ = x₀ := by simp [hxR_eq t₀ ⟨le_rfl, ht₀.2⟩]
  have hx_cont : ContinuousOn x (Icc a b) := by
    have hcov : Icc a b = Icc a t₀ ∪ Icc t₀ b := (Icc_union_Icc_eq_Icc ht₀.1 ht₀.2).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hxL_cont.congr fun t ht => by simp [x, ht.2]
    · refine hxR_cont.congr fun t ht => ?_
      by_cases h : t ≤ t₀
      · have heq : t = t₀ := le_antisymm h ht.1
        subst heq; simp [x, hxL_t₀, hxR_t₀]
      · simp [x, h]
  have hx_eq : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in t₀..t, (A s *ᵥ x s + g s) := by
    intro t ht
    by_cases h : t ≤ t₀
    · simp only [x, ite_eq_left_iff.mpr fun hc => absurd h hc]
      rw [hxL_eq t ⟨ht.1, h⟩]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_ge h] at hs
      simp [hs.2]
    · push Not at h
      simp only [x, ite_eq_right_iff.mpr fun hc => absurd hc (not_le.mpr h)]
      rw [hxR_eq t ⟨h.le, ht.2⟩]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h.le] at hs
      by_cases hs' : s ≤ t₀
      · have heq : s = t₀ := le_antisymm hs' hs.1
        subst heq; simp [hxL_t₀, hxR_t₀]
      · simp [hs']
  exact ⟨x, ode_Icc_of_eq_integral hab ht₀ hA hg hx_cont hx_eq⟩

/-- Uniqueness of locally absolutely continuous solutions to Carathéodory linear ODEs on an
open interval `T`. -/
theorem solution_L1_unique {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g x₁ x₂ : ℝ → Fin n → ℂ}
    (hA : TauCeti.MemLpLocReal 1 T A) (hg : TauCeti.MemLpLocReal 1 T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h1_ac : LocallyAbsolutelyContinuousOn x₁ T)
    (h2_ac : LocallyAbsolutelyContinuousOn x₂ T)
    (h1_ode : ∀ᵐ t ∂volume.restrict T, deriv x₁ t = A t *ᵥ x₁ t + g t)
    (h2_ode : ∀ᵐ t ∂volume.restrict T, deriv x₂ t = A t *ᵥ x₂ t + g t)
    (hinit : x₁ t₀ = x₂ t₀) :
    Set.EqOn x₁ x₂ T := by
  intro t ht
  set a := min t₀ t
  set b := max t₀ t
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have ha : a ∈ T := by
    rcases le_total t₀ t with h | h
    · simpa [a, min_eq_left h] using ht₀
    · simpa [a, min_eq_right h] using ht
  have hb : b ∈ T := by
    rcases le_total t₀ t with h | h
    · simpa [b, max_eq_right h] using ht
    · simpa [b, max_eq_left h] using ht₀
  have habT : Icc a b ⊆ T := hT.Icc_subset ha hb
  have hA_ab : IntegrableOn A (Icc a b) volume :=
    memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hA) (Icc a b) habT isCompact_Icc)
  have hg_ab : IntegrableOn g (Icc a b) volume :=
    memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hg) (Icc a b) habT isCompact_Icc)
  exact solution_L1_unique_on_Icc hab ⟨min_le_left _ _, le_max_left _ _⟩ hA_ab hg_ab
    (locallyAbsolutelyContinuousOn_iff.mp h1_ac hab habT)
    (locallyAbsolutelyContinuousOn_iff.mp h2_ac hab habT)
    (ae_restrict_of_ae_restrict_of_subset habT h1_ode)
    (ae_restrict_of_ae_restrict_of_subset habT h2_ode)
    hinit ⟨min_le_right _ _, le_max_right _ _⟩

private theorem solution_L1_exists_zero_ext {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ}
    (hA : TauCeti.MemLpLocReal 1 T A) (hg : TauCeti.MemLpLocReal 1 T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : Fin n → ℂ) :
    ∃ x : ℝ → Fin n → ℂ, (∀ t ∉ T, x t = 0) ∧ LocallyAbsolutelyContinuousOn x T ∧
      (∀ᵐ t ∂volume.restrict T, deriv x t = A t *ᵥ x t + g t) ∧ x t₀ = x₀ := by
  have hloc : ∀ t ∈ T, ∃ y : ℝ → Fin n → ℂ,
      AbsolutelyContinuousOnInterval y (min t₀ t) (max t₀ t) ∧
      (∀ᵐ s ∂volume.restrict (Icc (min t₀ t) (max t₀ t)), deriv y s = A s *ᵥ y s + g s) ∧
      y t₀ = x₀ := by
    intro t ht
    have hab : min t₀ t ≤ max t₀ t := le_trans (min_le_left _ _) (le_max_left _ _)
    have ha : min t₀ t ∈ T := by
      rcases le_total t₀ t with h | h
      · simpa [min_eq_left h] using ht₀
      · simpa [min_eq_right h] using ht
    have hb : max t₀ t ∈ T := by
      rcases le_total t₀ t with h | h
      · simpa [max_eq_right h] using ht
      · simpa [max_eq_left h] using ht₀
    have habT : Icc (min t₀ t) (max t₀ t) ⊆ T := hT.Icc_subset ha hb
    have hA_ab : IntegrableOn A (Icc (min t₀ t) (max t₀ t)) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hA) _ habT isCompact_Icc)
    have hg_ab : IntegrableOn g (Icc (min t₀ t) (max t₀ t)) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hg) _ habT isCompact_Icc)
    exact solution_L1_exists_on_Icc hab ⟨min_le_left _ _, le_max_left _ _⟩ x₀ hA_ab hg_ab
  classical
  let x : ℝ → Fin n → ℂ := fun t => if ht : t ∈ T then (hloc t ht).choose t else 0
  have hagree : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ T → t₀ ∈ Icc c d →
      ∀ y : ℝ → Fin n → ℂ, AbsolutelyContinuousOnInterval y c d →
      (∀ᵐ s ∂volume.restrict (Icc c d), deriv y s = A s *ᵥ y s + g s) →
      y t₀ = x₀ → Set.EqOn x y (Icc c d) := by
    intro c d hcd hcdT ht₀_cd y hy_ac hy_ode hy₀ t ht
    have htT : t ∈ T := hcdT ht
    dsimp only [x]
    split_ifs
    have hspec := (hloc t htT).choose_spec
    have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc c d :=
      Icc_subset_Icc (le_min ht₀_cd.1 ht.1) (max_le ht₀_cd.2 ht.2)
    have hsubT : Icc (min t₀ t) (max t₀ t) ⊆ T := hsub.trans hcdT
    have hab : min t₀ t ≤ max t₀ t := le_trans (min_le_left _ _) (le_max_left _ _)
    have hA_sub : IntegrableOn A (Icc (min t₀ t) (max t₀ t)) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hA) _ hsubT isCompact_Icc)
    have hg_sub : IntegrableOn g (Icc (min t₀ t) (max t₀ t)) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hg) _ hsubT isCompact_Icc)
    have hy_ac' : AbsolutelyContinuousOnInterval y (min t₀ t) (max t₀ t) :=
      hy_ac.mono (by rwa [uIcc_of_le hab, uIcc_of_le hcd])
    exact solution_L1_unique_on_Icc hab ⟨min_le_left _ _, le_max_left _ _⟩ hA_sub hg_sub
      hspec.1 hy_ac' hspec.2.1 (ae_restrict_of_ae_restrict_of_subset hsub hy_ode)
      (hspec.2.2.trans hy₀.symm) ⟨min_le_right _ _, le_max_right _ _⟩
  have hIcc : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
      AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv x t = A t *ᵥ x t + g t := by
    intro a b hab habT
    have hc₀ : min a t₀ ∈ T := by
      rcases le_total a t₀ with h | h
      · simpa [min_eq_left h] using habT ⟨le_rfl, hab⟩
      · simpa [min_eq_right h] using ht₀
    have hd₀ : max b t₀ ∈ T := by
      rcases le_total t₀ b with h | h
      · simpa [max_eq_left h] using habT ⟨hab, le_rfl⟩
      · simpa [max_eq_right h] using ht₀
    obtain ⟨c, hcT, hclt⟩ := hT.exists_lt_mem hc₀
    obtain ⟨d, hdT, hdgt⟩ := hT.exists_gt_mem hd₀
    have hcd : c ≤ d :=
      le_trans hclt.le (le_trans (min_le_right a t₀) (le_trans (le_max_right b t₀) hdgt.le))
    have hcdT : Icc c d ⊆ T := hT.Icc_subset hcT hdT
    have ht₀_cd : t₀ ∈ Icc c d :=
      ⟨le_trans hclt.le (min_le_right _ _), le_trans (le_max_right _ _) hdgt.le⟩
    have hA_cd : IntegrableOn A (Icc c d) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hA) _ hcdT isCompact_Icc)
    have hg_cd : IntegrableOn g (Icc c d) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hg) _ hcdT isCompact_Icc)
    obtain ⟨y, hy_ac, hy_ode, hy₀⟩ := solution_L1_exists_on_Icc hcd ht₀_cd x₀ hA_cd hg_cd
    have heq : Set.EqOn x y (Icc c d) := hagree c d hcd hcdT ht₀_cd y hy_ac hy_ode hy₀
    have hab_oo : Icc a b ⊆ Ioo c d := fun t ht =>
      ⟨lt_of_lt_of_le hclt (le_trans (min_le_left _ _) ht.1),
       lt_of_le_of_lt (le_trans ht.2 (le_max_left _ _)) hdgt⟩
    have hab_cd : Icc a b ⊆ Icc c d := hab_oo.trans Ioo_subset_Icc_self
    refine ⟨(hy_ac.mono (by rwa [uIcc_of_le hab, uIcc_of_le hcd])).congr
      (fun t ht => (heq (hab_cd (by rwa [uIcc_of_le hab] at ht))).symm), ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ode] with t ht ht_ab
    have hev : x =ᶠ[𝓝 t] y := by
      filter_upwards [isOpen_Ioo.mem_nhds (hab_oo ht_ab)] with s hs
      exact heq (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, ht (hab_cd ht_ab), heq (hab_cd ht_ab)]
  refine ⟨x, fun t ht => by simp [x, ht],
    locallyAbsolutelyContinuousOn_iff.mpr fun a b hab habT => (hIcc a b hab habT).1,
    ae_restrict_of_forall_Icc_subset hT.isOpen fun a b hab habT => (hIcc a b hab habT).2, ?_⟩
  dsimp only [x]
  split_ifs
  exact (hloc t₀ ht₀).choose_spec.2.2

/-- Existence of a locally absolutely continuous solution to a Carathéodory linear ODE on an
open interval `T`. -/
theorem solution_L1_exists {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ}
    (hA : TauCeti.MemLpLocReal 1 T A) (hg : TauCeti.MemLpLocReal 1 T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : Fin n → ℂ) :
    ∃ x : ℝ → Fin n → ℂ, LocallyAbsolutelyContinuousOn x T ∧
      (∀ᵐ t ∂volume.restrict T, deriv x t = A t *ᵥ x t + g t) ∧ x t₀ = x₀ := by
  obtain ⟨x, _, hx_ac, hx_ode, hx_init⟩ := solution_L1_exists_zero_ext hT hA hg ht₀ x₀
  exact ⟨x, hx_ac, hx_ode, hx_init⟩

/-- Existence and uniqueness of the globally zero-extended Carathéodory solution to a linear
ODE on an open interval `T`. -/
theorem solution_L1_existsUnique {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → Fin n → ℂ}
    (hA : TauCeti.MemLpLocReal 1 T A) (hg : TauCeti.MemLpLocReal 1 T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : Fin n → ℂ) :
    ∃! x : ℝ → Fin n → ℂ, (∀ t ∉ T, x t = 0) ∧ LocallyAbsolutelyContinuousOn x T ∧
      (∀ᵐ t ∂volume.restrict T, deriv x t = A t *ᵥ x t + g t) ∧ x t₀ = x₀ := by
  obtain ⟨x, hx0, hx_ac, hx_ode, hx_init⟩ := solution_L1_exists_zero_ext hT hA hg ht₀ x₀
  refine ⟨x, ⟨hx0, hx_ac, hx_ode, hx_init⟩, ?_⟩
  intro y ⟨hy0, hy_ac, hy_ode, hy_init⟩
  funext t
  by_cases ht : t ∈ T
  · exact solution_L1_unique hT hA hg ht₀ hy_ac hx_ac hy_ode hx_ode (hy_init.trans hx_init.symm) ht
  · rw [hy0 t ht, hx0 t ht]

/-! ### Section A.5: LTV well-posedness, causality, and linearity (Corollary A.3, Lemma A.4) -/

/-- Existence of a state-input-output solution for any initial state and locally `L^2` input. -/
theorem solution_tv_exists {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : Fin n → ℂ)
    {u : ℝ → Fin m → ℂ} (hu : TauCeti.MemLpLocReal 2 T u) :
    ∃ x y, IsStateInputOutputSol sys x u y ∧ x t₀ = x₀ := by
  have hBu : TauCeti.MemLpLocReal 1 T (fun t => sys.B t *ᵥ u t) :=
    memLpLocReal_mulVec (p := 2) (q := 2) (r := 1) sys.hB hu
  obtain ⟨x, hx_ac, hx_ode, hx_init⟩ := solution_L1_exists hT sys.hA hBu ht₀ x₀
  have hx_inf : TauCeti.MemLpLocReal ⊤ T x :=
    memLpLocReal_of_continuousOn (hx_ac.continuousOn hT.isOpen)
  have hCx : TauCeti.MemLpLocReal 2 T (fun t => sys.C t *ᵥ x t) :=
    memLpLocReal_mulVec (p := 2) (q := ⊤) (r := 2) sys.hC hx_inf
  have hDu : TauCeti.MemLpLocReal 2 T (fun t => sys.D t *ᵥ u t) :=
    memLpLocReal_mulVec (p := ⊤) (q := 2) (r := 2) sys.hD hu
  refine ⟨x, fun t => sys.C t *ᵥ x t + sys.D t *ᵥ u t, ?_, hx_init⟩
  rw [isStateInputOutputSol_iff]
  exact ⟨hx_ac, hu, hCx.add hDu, hx_ode, Filter.Eventually.of_forall fun _ => rfl⟩

/-- Uniqueness of the state trajectory (everywhere on `T`) and output trajectory (a.e. on `T`)
for a given initial state and input. -/
theorem solution_tv_unique {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {sys : LTVSystem n m T} {x₁ x₂ : ℝ → Fin n → ℂ} {u y₁ y₂ : ℝ → Fin m → ℂ}
    (h1 : IsStateInputOutputSol sys x₁ u y₁) (h2 : IsStateInputOutputSol sys x₂ u y₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hinit : x₁ t₀ = x₂ t₀) :
    Set.EqOn x₁ x₂ T ∧ y₁ =ᵐ[volume.restrict T] y₂ := by
  rw [isStateInputOutputSol_iff] at h1 h2
  have hBu : TauCeti.MemLpLocReal 1 T (fun t => sys.B t *ᵥ u t) :=
    memLpLocReal_mulVec (p := 2) (q := 2) (r := 1) sys.hB h1.2.1
  have hx_eq : Set.EqOn x₁ x₂ T :=
    solution_L1_unique hT sys.hA hBu ht₀ h1.1 h2.1 h1.2.2.2.1 h2.2.2.2.1 hinit
  refine ⟨hx_eq, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hT.isOpen.measurableSet]
  filter_upwards [(ae_restrict_iff' hT.isOpen.measurableSet).mp h1.2.2.2.2,
    (ae_restrict_iff' hT.isOpen.measurableSet).mp h2.2.2.2.2] with t hy1 hy2 ht
  rw [hy1 ht, hy2 ht, hx_eq ht]

/-- Causality of LTV state-input-output solutions on compact subintervals `[t₀, t₁] ⊆ T`. -/
theorem solution_tv_causal {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {sys : LTVSystem n m T} {x₁ x₂ : ℝ → Fin n → ℂ} {u₁ u₂ y₁ y₂ : ℝ → Fin m → ℂ}
    (h1 : IsStateInputOutputSol sys x₁ u₁ y₁) (h2 : IsStateInputOutputSol sys x₂ u₂ y₂)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (hle : t₀ ≤ t₁) (hinit : x₁ t₀ = x₂ t₀)
    (hu_eq : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    Set.EqOn x₁ x₂ (Icc t₀ t₁) ∧ y₁ =ᵐ[volume.restrict (Icc t₀ t₁)] y₂ := by
  rw [isStateInputOutputSol_iff] at h1 h2
  have hsub : Icc t₀ t₁ ⊆ T := hT.Icc_subset ht₀ ht₁
  have hA_int : IntegrableOn sys.A (Icc t₀ t₁) volume :=
    memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp sys.hA) _ hsub isCompact_Icc)
  have hBu1 : TauCeti.MemLpLocReal 1 T (fun t => sys.B t *ᵥ u₁ t) :=
    memLpLocReal_mulVec (p := 2) (q := 2) (r := 1) sys.hB h1.2.1
  have hBu1_int : IntegrableOn (fun t => sys.B t *ᵥ u₁ t) (Icc t₀ t₁) volume :=
    memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hBu1) _ hsub isCompact_Icc)
  have h2_ode' : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      deriv x₂ t = sys.A t *ᵥ x₂ t + sys.B t *ᵥ u₁ t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2.2.2.2.1, hu_eq] with t hode hu
    rw [hode, hu]
  have hx_eq : Set.EqOn x₁ x₂ (Icc t₀ t₁) :=
    solution_L1_unique_on_Icc hle (left_mem_Icc.mpr hle) hA_int hBu1_int
      (locallyAbsolutelyContinuousOn_iff.mp h1.1 hle hsub)
      (locallyAbsolutelyContinuousOn_iff.mp h2.1 hle hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub h1.2.2.2.1) h2_ode' hinit
  refine ⟨hx_eq, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1.2.2.2.2,
    ae_restrict_of_ae_restrict_of_subset hsub h2.2.2.2.2,
    hu_eq, ae_restrict_mem measurableSet_Icc] with t hy1 hy2 hu ht
  rw [hy1, hy2, hx_eq ht, hu]

/-- The zero triple `(0, 0, 0)` is a state-input-output solution of any LTV system. -/
theorem IsStateInputOutputSol.zero {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T) :
    IsStateInputOutputSol sys 0 0 0 := by
  rw [isStateInputOutputSol_iff]
  refine ⟨locallyAbsolutelyContinuousOn_iff.mpr fun _ _ _ _ =>
      (LipschitzWith.const (0 : Fin n → ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    TauCeti.memLpLocReal_zero, TauCeti.memLpLocReal_zero, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => by simp
  · exact Filter.Eventually.of_forall fun _ => by simp

/-- Sum of two state-input-output solutions is a state-input-output solution. -/
theorem IsStateInputOutputSol.add {n m : ℕ} {T : Set ℝ} (hT : IsOpen T)
    {sys : LTVSystem n m T} {x₁ x₂ : ℝ → Fin n → ℂ} {u₁ u₂ y₁ y₂ : ℝ → Fin m → ℂ}
    (h1 : IsStateInputOutputSol sys x₁ u₁ y₁) (h2 : IsStateInputOutputSol sys x₂ u₂ y₂) :
    IsStateInputOutputSol sys (x₁ + x₂) (u₁ + u₂) (y₁ + y₂) := by
  rw [isStateInputOutputSol_iff] at h1 h2 ⊢
  refine ⟨LocallyAbsolutelyContinuousOn.add h1.1 h2.1, h1.2.1.add h2.2.1, h1.2.2.1.add h2.2.2.1,
    ?_, ?_⟩
  · filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT h1.1,
      LocallyAbsolutelyContinuousOn.ae_differentiableAt hT h2.1,
      h1.2.2.2.1, h2.2.2.2.1] with t hd1 hd2 ho1 ho2
    rw [(hd1.hasDerivAt.add hd2.hasDerivAt).deriv, ho1, ho2]
    simp [Matrix.mulVec_add, add_assoc, add_left_comm]
  · filter_upwards [h1.2.2.2.2, h2.2.2.2.2] with t hy1 hy2
    simp only [Pi.add_apply, hy1, hy2, Matrix.mulVec_add]
    abel

/-- Complex scalar multiple of a state-input-output solution is a state-input-output solution. -/
theorem IsStateInputOutputSol.smul {n m : ℕ} {T : Set ℝ} (hT : IsOpen T)
    {sys : LTVSystem n m T} {x : ℝ → Fin n → ℂ} {u y : ℝ → Fin m → ℂ} (c : ℂ)
    (h : IsStateInputOutputSol sys x u y) :
    IsStateInputOutputSol sys (fun t => c • x t) (fun t => c • u t) (fun t => c • y t) := by
  rw [isStateInputOutputSol_iff] at h ⊢
  have hsmul_lp : ∀ {k : ℕ} {f : ℝ → Fin k → ℂ},
      TauCeti.MemLpLocReal 2 T f → TauCeti.MemLpLocReal 2 T (fun t => c • f t) := by
    intro k f hf
    rw [TauCeti.memLpLocReal_iff] at hf ⊢
    exact fun K hKT hK => (hf K hKT hK).const_smul c
  refine ⟨LocallyAbsolutelyContinuousOn.const_smul c h.1, hsmul_lp h.2.1, hsmul_lp h.2.2.1, ?_, ?_⟩
  · filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT h.1,
      h.2.2.2.1] with t hd ho
    have hsmul : HasDerivAt (fun s => c • x s) (c • deriv x t) t := hd.hasDerivAt.const_smul c
    rw [hsmul.deriv, ho]
    simp [Matrix.mulVec_smul, smul_add]
  · filter_upwards [h.2.2.2.2] with t hy
    rw [hy]
    simp [Matrix.mulVec_smul, smul_add]

/-- Difference of two state-input-output solutions is a state-input-output solution. -/
theorem IsStateInputOutputSol.sub {n m : ℕ} {T : Set ℝ} (hT : IsOpen T)
    {sys : LTVSystem n m T} {x₁ x₂ : ℝ → Fin n → ℂ} {u₁ u₂ y₁ y₂ : ℝ → Fin m → ℂ}
    (h1 : IsStateInputOutputSol sys x₁ u₁ y₁) (h2 : IsStateInputOutputSol sys x₂ u₂ y₂) :
    IsStateInputOutputSol sys (x₁ - x₂) (u₁ - u₂) (y₁ - y₂) := by
  have hneg := IsStateInputOutputSol.smul hT (-1 : ℂ) h2
  have hsum := IsStateInputOutputSol.add hT h1 hneg
  have hx : (x₁ + fun t => (-1 : ℂ) • x₂ t) = x₁ - x₂ := by ext t i; simp [sub_eq_add_neg]
  have hu : (u₁ + fun t => (-1 : ℂ) • u₂ t) = u₁ - u₂ := by ext t i; simp [sub_eq_add_neg]
  have hy : (y₁ + fun t => (-1 : ℂ) • y₂ t) = y₁ - y₂ := by ext t i; simp [sub_eq_add_neg]
  rwa [hx, hu, hy] at hsum

/-! ### Section A.6: Fundamental solution matrix (Theorem A.7) -/

private def colCLM {n : ℕ} (j : Fin n) : (Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i k => if k = j then v i else 0
      map_add' := fun v w => by
        ext i k; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
      map_smul' := fun c v => by
        ext i k; simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
        split_ifs <;> simp }

private def evalMulVecCLM {n : ℕ} (x₀ : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ x₀
      map_add' := fun M N => Matrix.add_mulVec M N x₀
      map_smul' := fun c M => Matrix.smul_mulVec c M x₀ }

private theorem locallyAbsolutelyContinuousOn_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    {T : Set ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, LocallyAbsolutelyContinuousOn (f i) T) :
    LocallyAbsolutelyContinuousOn (fun t => ∑ i ∈ s, f i t) T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine locallyAbsolutelyContinuousOn_iff.mpr fun _ _ _ _ => ?_
    simpa using (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun t => ∑ i ∈ insert a s, f i t) = f a + fun t => ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hsum]
    exact LocallyAbsolutelyContinuousOn.add h1 h2

/-- Existence of the fundamental solution matrix `X` solving `Ẋ = A X` with `X(t₀) = 1`. -/
theorem fundamentalSolution_exists {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℂ, IsFundamentalMatrix T A t₀ X := by
  have hcol : ∀ j : Fin n, ∃ x : ℝ → Fin n → ℂ, LocallyAbsolutelyContinuousOn x T ∧
      (∀ᵐ t ∂volume.restrict T, deriv x t = A t *ᵥ x t) ∧ x t₀ = Pi.single j 1 := by
    intro j
    obtain ⟨x, hx_ac, hx_ode, hx_init⟩ :=
      solution_L1_exists hT hA TauCeti.memLpLocReal_zero ht₀ (Pi.single j (1 : ℂ))
    exact ⟨x, hx_ac, by filter_upwards [hx_ode] with t ht; simpa using ht, hx_init⟩
  choose cols hcols_ac hcols_ode hcols_init using hcol
  let X : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => ∑ j : Fin n, colCLM j (cols j t)
  have hcol_entry : ∀ (j : Fin n) (v : Fin n → ℂ) (i k : Fin n),
      colCLM j v i k = if k = j then v i else 0 := fun _ _ _ _ => rfl
  have hX_entry : ∀ (t : ℝ) (i k : Fin n), X t i k = cols k t i := by
    intro t i k
    simp only [X, Matrix.sum_apply, hcol_entry, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hX_ac : LocallyAbsolutelyContinuousOn X T := by
    refine locallyAbsolutelyContinuousOn_finset_sum Finset.univ fun j _ => ?_
    exact locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
      (colCLM j).lipschitzWith.comp_absolutelyContinuousOnInterval
        (locallyAbsolutelyContinuousOn_iff.mp (hcols_ac j) hab habT)
  have hX_ode : ∀ᵐ t ∂volume.restrict T, deriv X t = A t * X t := by
    have hall_diff : ∀ᵐ t ∂volume.restrict T, ∀ j : Fin n, DifferentiableAt ℝ (cols j) t :=
      ae_all_iff.mpr fun j =>
        LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen (hcols_ac j)
    have hall_ode : ∀ᵐ t ∂volume.restrict T, ∀ j : Fin n, deriv (cols j) t = A t *ᵥ cols j t :=
      ae_all_iff.mpr hcols_ode
    filter_upwards [hall_diff, hall_ode] with t hdiff hode
    have hderiv_sum : HasDerivAt X (∑ j : Fin n, colCLM j (A t *ᵥ cols j t)) t := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s => colCLM j (cols j s)) (colCLM j (A t *ᵥ cols j t)) t := by
        intro j _
        have hd : HasDerivAt (cols j) (A t *ᵥ cols j t) t := by
          rw [← hode j]; exact (hdiff j).hasDerivAt
        exact (colCLM j).hasFDerivAt.comp_hasDerivAt t hd
      simpa [X] using HasDerivAt.fun_sum hterm
    rw [hderiv_sum.deriv]
    ext i k
    rw [Matrix.sum_apply]
    simp only [hcol_entry, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, hX_entry]
  have hX_init : X t₀ = 1 := by
    ext i k
    rw [hX_entry, hcols_init, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact ⟨X, isFundamentalMatrix_iff.mpr ⟨hX_ac, hX_ode, hX_init⟩⟩

/-- Every homogeneous solution `y` of `ẏ = A y` with `y(t₀) = x₀` equals `t ↦ X(t) x₀` on `T`. -/
theorem fundamentalSolution_hom_eq {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T A t₀ X) (x₀ : Fin n → ℂ) :
    (LocallyAbsolutelyContinuousOn (fun t => X t *ᵥ x₀) T ∧
      (∀ᵐ t ∂volume.restrict T, deriv (fun s => X s *ᵥ x₀) t = A t *ᵥ (X t *ᵥ x₀)) ∧
      X t₀ *ᵥ x₀ = x₀) ∧
    ∀ y : ℝ → Fin n → ℂ, LocallyAbsolutelyContinuousOn y T →
      (∀ᵐ t ∂volume.restrict T, deriv y t = A t *ᵥ y t) → y t₀ = x₀ →
      Set.EqOn y (fun t => X t *ᵥ x₀) T := by
  rw [isFundamentalMatrix_iff] at hX
  have hXx_ac : LocallyAbsolutelyContinuousOn (fun t => X t *ᵥ x₀) T :=
    locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
      (evalMulVecCLM x₀).lipschitzWith.comp_absolutelyContinuousOnInterval
        (locallyAbsolutelyContinuousOn_iff.mp hX.1 hab habT)
  have hXx_ode : ∀ᵐ t ∂volume.restrict T,
      deriv (fun s => X s *ᵥ x₀) t = A t *ᵥ (X t *ᵥ x₀) := by
    filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen hX.1,
      hX.2.1] with t hdiff hode
    have hd : HasDerivAt (fun s => evalMulVecCLM x₀ (X s)) (evalMulVecCLM x₀ (A t * X t)) t := by
      have hdX : HasDerivAt X (A t * X t) t := by rw [← hode]; exact hdiff.hasDerivAt
      exact (evalMulVecCLM x₀).hasFDerivAt.comp_hasDerivAt t hdX
    simpa [evalMulVecCLM, Matrix.mulVec_mulVec] using hd.deriv
  have hXx_init : X t₀ *ᵥ x₀ = x₀ := by rw [hX.2.2, Matrix.one_mulVec]
  refine ⟨⟨hXx_ac, hXx_ode, hXx_init⟩, fun y hy_ac hy_ode hy_init => ?_⟩
  exact solution_L1_unique hT hA TauCeti.memLpLocReal_zero ht₀ hy_ac hXx_ac
    (by filter_upwards [hy_ode] with t ht; simpa using ht)
    (by filter_upwards [hXx_ode] with t ht; simpa using ht)
    (hy_init.trans hXx_init.symm)

/-- Uniqueness of the fundamental solution matrix on `T`. -/
theorem fundamentalSolution_unique {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X₁ X₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX₁ : IsFundamentalMatrix T A t₀ X₁) (hX₂ : IsFundamentalMatrix T A t₀ X₂) :
    Set.EqOn X₁ X₂ T := by
  intro t ht
  ext i j
  have hcol1 := (fundamentalSolution_hom_eq hT hA ht₀ hX₁ (Pi.single j 1)).1
  have hcol2 := (fundamentalSolution_hom_eq hT hA ht₀ hX₂ (Pi.single j 1)).2
    (fun s => X₁ s *ᵥ Pi.single j 1) hcol1.1 hcol1.2.1 hcol1.2.2 ht
  simpa [Matrix.mulVec_single] using congrFun hcol2 i

/-- Every fundamental solution matrix `X(t)` is invertible for all `t ∈ T`. -/
theorem fundamentalSolution_isUnit {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T A t₀ X) :
    ∀ t ∈ T, IsUnit (X t) := by
  intro t₁ ht₁
  by_contra hnu
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
  obtain ⟨x₁, hx₁_ne, hx₁_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hnu
  have hsol := (fundamentalSolution_hom_eq hT hA ht₀ hX x₁).1
  have hzero_ac : LocallyAbsolutelyContinuousOn (0 : ℝ → Fin n → ℂ) T :=
    locallyAbsolutelyContinuousOn_iff.mpr fun _ _ _ _ =>
      (LipschitzWith.const (0 : Fin n → ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have heq := solution_L1_unique hT hA TauCeti.memLpLocReal_zero ht₁ hsol.1 hzero_ac
    (by filter_upwards [hsol.2.1] with t ht; simpa using ht)
    (Filter.Eventually.of_forall fun _ => by simp)
    (by simpa using hx₁_zero) ht₀
  exact hx₁_ne (by simpa [hsol.2.2] using heq)

/-- The pointwise inverse `X⁻¹` of a fundamental solution matrix is locally absolutely continuous
on `T` with a.e. derivative `-X⁻¹ A`. -/
theorem fundamentalSolution_inv_W11Loc {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T A t₀ X) :
    LocallyAbsolutelyContinuousOn (fun t => (X t)⁻¹) T ∧
      ∀ᵐ t ∂volume.restrict T, deriv (fun s => (X s)⁻¹) t = -((X t)⁻¹ * A t) := by
  have hunit := fundamentalSolution_isUnit hT hA ht₀ hX
  rw [isFundamentalMatrix_iff] at hX
  obtain ⟨hinv_ac, hinv_deriv⟩ := inverseContinuous_W11Loc hT hunit hX.1
  refine ⟨hinv_ac, ?_⟩
  filter_upwards [hinv_deriv, hX.2.1, ae_restrict_mem hT.isOpen.measurableSet] with t hd hode ht
  have hdet : IsUnit (X t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)
  rw [hd, hode, ← Matrix.mul_assoc (X t)⁻¹ (A t) (X t), Matrix.mul_assoc ((X t)⁻¹ * A t),
    Matrix.mul_nonsing_inv (X t) hdet, Matrix.mul_one]

/-- Variation-of-constants formula for Carathéodory linear ODEs in terms of the fundamental
solution matrix. -/
theorem fundamentalSolution_variationOfConstants {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {g x : ℝ → Fin n → ℂ}
    (hA : TauCeti.MemLpLocReal 1 T A) (hg : TauCeti.MemLpLocReal 1 T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T A t₀ X) (x₀ : Fin n → ℂ)
    (hx_ac : LocallyAbsolutelyContinuousOn x T)
    (hx_ode : ∀ᵐ t ∂volume.restrict T, deriv x t = A t *ᵥ x t + g t)
    (hx_init : x t₀ = x₀) :
    ∀ t ∈ T, x t = X t *ᵥ (x₀ + ∫ s in t₀..t, (X s)⁻¹ *ᵥ g s) := by
  have hunit := fundamentalSolution_isUnit hT hA ht₀ hX
  have hXinv_ac := (fundamentalSolution_inv_W11Loc hT hA ht₀ hX).1
  have hXinv_inf : TauCeti.MemLpLocReal ⊤ T (fun t => (X t)⁻¹) :=
    memLpLocReal_of_continuousOn (hXinv_ac.continuousOn hT.isOpen)
  have hXinvg : TauCeti.MemLpLocReal 1 T (fun t => (X t)⁻¹ *ᵥ g t) :=
    memLpLocReal_mulVec (p := ⊤) (q := 1) (r := 1) hXinv_inf hg
  let f : ℝ → Fin n → ℂ := fun t => ∫ s in t₀..t, (X s)⁻¹ *ᵥ g s
  obtain ⟨hf_ac, hf_deriv⟩ := integralIsAC_vec hT hXinvg ht₀
  have hX_prop := isFundamentalMatrix_iff.mp hX
  have hXf_ac : LocallyAbsolutelyContinuousOn (fun t => X t *ᵥ f t) T :=
    LocallyAbsolutelyContinuousOn.mulVec hX_prop.1 hf_ac
  let xtilde : ℝ → Fin n → ℂ := fun t => x t - X t *ᵥ f t
  have hxtilde_ac : LocallyAbsolutelyContinuousOn xtilde T :=
    LocallyAbsolutelyContinuousOn.sub hx_ac hXf_ac
  have hxtilde_ode : ∀ᵐ t ∂volume.restrict T, deriv xtilde t = A t *ᵥ xtilde t := by
    filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen hx_ac,
      LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen hXf_ac,
      hx_ode, deriv_mulVec_ae hT.isOpen hX_prop.1 hf_ac, hX_prop.2.1, hf_deriv,
      ae_restrict_mem hT.isOpen.measurableSet] with t hdx hdXf hx' hprod hX' hf' ht
    have hdet : IsUnit (X t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)
    have hsub_deriv : deriv xtilde t = deriv x t - deriv (fun s => X s *ᵥ f s) t :=
      (hdx.hasDerivAt.sub hdXf.hasDerivAt).deriv
    rw [hsub_deriv, hx', hprod, hX', hf', Matrix.mulVec_mulVec (g t) (X t) (X t)⁻¹,
      Matrix.mul_nonsing_inv (X t) hdet, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    simp [xtilde, f, Matrix.mulVec_sub]
  have hxtilde_init : xtilde t₀ = x₀ := by
    simp [xtilde, f, hx_init]
  have hhom := (fundamentalSolution_hom_eq hT hA ht₀ hX x₀).2 xtilde hxtilde_ac
    hxtilde_ode hxtilde_init
  intro t ht
  have heq := hhom ht
  dsimp only [xtilde] at heq
  rw [Matrix.mulVec_add, ← heq]
  abel

end Papers.arxiv_2412_16347
