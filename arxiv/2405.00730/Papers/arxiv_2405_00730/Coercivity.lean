module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2405_00730.Defs

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Coercivity, Weak Lower Semicontinuity, and First-Step Existence

This module formalizes the first part of Section 5 (`\label{sec:pm}`) of *Two-step minimization
approach to an $L^\infty$-constrained variational problem with a generalized potential*
(`arXiv:2405.00730`):

1. Coercivity bound `h1_norm_sq_le_energy_add_sup_sq` (`\eqref{L1}`) and sequential weak lower
   semicontinuity `isWeakSeqLowerSemicontinuous_energy` of $I(\cdot; V)$ on $H^1(\mathbb{R})$ under
   $V = V_0 + V_1 \in L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$ with
   $\mathrm{ess\,inf}\, V_0 > 0$ (Lemma `\ref{newlem}`).
2. Existence of a minimizer $u_a \in K_a$ attaining $F(a; V) = I(u_a; V)$ for all
   $a \in \mathbb{R}$ (Theorem `\ref{fms1}`).

## Main declarations

* `Papers.«arxiv-2405.00730».h1_norm_sq_le_energy_add_sup_sq`: Lemma `\ref{newlem}` (1).
* `Papers.«arxiv-2405.00730».isWeakSeqLowerSemicontinuous_energy`: Lemma `\ref{newlem}` (2).
* `Papers.«arxiv-2405.00730».exists_firstStepMin_attained`: Theorem `\ref{fms1}`.

## Source correspondence

* Section 5 (`\label{newlem}`, `\eqref{L1}`, `\label{fms1}`, `\eqref{Iua}`) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma ae_essInf_le_ofLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) ≤ (V₀ : ℝ → ℝ) x := by
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V₀ : ℝ → ℝ) x| ≤ ‖V₀‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rwa [← Real.norm_eq_abs]
  have hbd_lo : IsBoundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨-‖V₀‖, eventually_map.mpr (hae_bd.mono fun x hx ↦ (abs_le.mp hx).1)⟩
  exact ae_essInf_le hbd_lo

private lemma integral_realLineEval_sq_eq_norm_sq (u : H1R) :
    ∫ x, (realLineEval u x) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
  refine integral_congr_ae ?_
  filter_upwards [h1ValueL_ae_eq_realLineEval u] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private lemma essInf_mul_norm_h1ValueL_sq_le_ofLp (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) * ‖h1ValueL u‖ ^ 2 ≤ (ofLp ⊤ V₀).val u u := by
  set α : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  rw [← integral_realLineEval_sq_eq_norm_sq u, ← integral_const_mul, ofLp_apply]
  refine integral_mono_ae ((integrable_realLineEval_mul u u).congr
    (Eventually.of_forall fun x ↦ by simp [sq]) |>.const_mul α)
    (integrable_lp_mul_realLineEval V₀ u u) ?_
  filter_upwards [ae_essInf_le_ofLp_top V₀] with x hx
  have hsq_nn : 0 ≤ (realLineEval u x) ^ 2 := sq_nonneg _
  calc α * (realLineEval u x) ^ 2
      ≤ (V₀ : ℝ → ℝ) x * (realLineEval u x) ^ 2 := mul_le_mul_of_nonneg_right hx hsq_nn
    _ = (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x := by ring

/-- Lemma `\ref{newlem}` (1), inequality `\eqref{L1}`: for $V = V_0 + V_1$ with bounded positive
$V_0 \in L^\infty(\mathbb{R})$ and $V_1 \in \mathcal{M}_1(\mathbb{R})$, there exist $C_1, C_2 > 0$
such that $\|u\|_{H^1(\mathbb{R})}^2 \le C_1 I(u; V) + C_2 \|u\|_\infty^2$ for all
$u \in H^1(\mathbb{R})$. -/
theorem h1_norm_sq_le_energy_add_sup_sq {V : PotentialSpace} (hV : IsSplitPotential V) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : H1R,
      ‖u‖ ^ 2 ≤ C₁ * energy u V + C₂ * (TauCeti.W1p.realLineSupNorm u) ^ 2 := by
  obtain ⟨V₀, V₁, hV₀, rfl⟩ := isSplitPotential_iff.mp hV
  let α : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hα_pos : 0 < α := isBoundedPositive_iff.mp hV₀
  let m : ℝ := min 1 α
  have hm_pos : 0 < m := lt_min zero_lt_one hα_pos
  refine ⟨m⁻¹, (‖V₁‖ + 1) * m⁻¹, inv_pos.mpr hm_pos,
    mul_pos (by linarith [norm_nonneg V₁]) (inv_pos.mpr hm_pos), fun u ↦ ?_⟩
  have hm_sq : m * ‖u‖ ^ 2 ≤ energy u (ofLp ⊤ V₀) := by
    rw [norm_sq_h1_eq u, mul_add, energy_def]
    have h1 : m * ‖h1ValueL u‖ ^ 2 ≤ (ofLp ⊤ V₀).val u u :=
      (mul_le_mul_of_nonneg_right (min_le_right 1 α) (sq_nonneg _)).trans
        (essInf_mul_norm_h1ValueL_sq_le_ofLp V₀ u)
    have h2 : m * ‖h1DerivL u‖ ^ 2 ≤ ‖h1DerivL u‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 α) (sq_nonneg _)
    linarith
  have hV₁_le : -(ofSignedMeasure V₁).val u u ≤ (‖V₁‖ + 1) * (realLineSupNorm u) ^ 2 := by
    have habs := abs_ofSignedMeasure_apply_le V₁ u u
    have hneg : -(ofSignedMeasure V₁).val u u ≤ |(ofSignedMeasure V₁).val u u| := neg_le_abs _
    have hmul : realLineSupNorm u * realLineSupNorm u * ‖V₁‖ =
        ‖V₁‖ * (realLineSupNorm u) ^ 2 := by ring
    have hsup_nn : 0 ≤ (realLineSupNorm u) ^ 2 := sq_nonneg _
    nlinarith
  have hsplit : energy u (ofLp ⊤ V₀ + ofSignedMeasure V₁) =
      energy u (ofLp ⊤ V₀) + (ofSignedMeasure V₁).val u u :=
    energy_add_potential u (ofLp ⊤ V₀) (ofSignedMeasure V₁)
  have hmul_le : m * ‖u‖ ^ 2 ≤
      energy u (ofLp ⊤ V₀ + ofSignedMeasure V₁) + (‖V₁‖ + 1) * (realLineSupNorm u) ^ 2 := by
    linarith
  calc ‖u‖ ^ 2 = m⁻¹ * (m * ‖u‖ ^ 2) := (inv_mul_cancel_left₀ hm_pos.ne' _).symm
    _ ≤ m⁻¹ * (energy u (ofLp ⊤ V₀ + ofSignedMeasure V₁) +
          (‖V₁‖ + 1) * (realLineSupNorm u) ^ 2) :=
        mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hm_pos.le)
    _ = m⁻¹ * energy u (ofLp ⊤ V₀ + ofSignedMeasure V₁) +
          (‖V₁‖ + 1) * m⁻¹ * (realLineSupNorm u) ^ 2 := by ring

private lemma convexOn_energy_ofLp_top {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) :
    ConvexOn ℝ univ (fun u : H1R ↦ energy u (ofLp ⊤ V₀)) := by
  have hα_nn : 0 ≤ essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) :=
    (isBoundedPositive_iff.mp hV₀).le
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [energy_def, ofLp_apply, smul_eq_mul]
  have hsq_conv : ∀ X Y : ℝ, (a * X + b * Y) ^ 2 ≤ a * X ^ 2 + b * Y ^ 2 := fun X Y ↦ by
    have hnn : 0 ≤ a * b * (X - Y) ^ 2 := by positivity
    have hid : a * X ^ 2 + b * Y ^ 2 - (a * X + b * Y) ^ 2 =
        (a + b) * (a * X ^ 2 + b * Y ^ 2) - (a * X + b * Y) ^ 2 := by rw [hab, one_mul]
    linarith [show (a + b) * (a * X ^ 2 + b * Y ^ 2) - (a * X + b * Y) ^ 2 =
      a * b * (X - Y) ^ 2 by ring]
  have hderiv_conv : ‖h1DerivL (a • u + b • v)‖ ^ 2 ≤
      a * ‖h1DerivL u‖ ^ 2 + b * ‖h1DerivL v‖ ^ 2 := by
    have h1 : ‖h1DerivL (a • u + b • v)‖ ≤ a * ‖h1DerivL u‖ + b * ‖h1DerivL v‖ := by
      rw [map_add, map_smul, map_smul]
      calc ‖a • h1DerivL u + b • h1DerivL v‖
          ≤ ‖a • h1DerivL u‖ + ‖b • h1DerivL v‖ := norm_add_le _ _
        _ = a * ‖h1DerivL u‖ + b * ‖h1DerivL v‖ := by
            simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq_conv _ _)
  have hpot_conv : ∫ x, (V₀ : ℝ → ℝ) x * realLineEval (a • u + b • v) x *
      realLineEval (a • u + b • v) x ≤
      a * (∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x) +
        b * (∫ x, (V₀ : ℝ → ℝ) x * realLineEval v x * realLineEval v x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_lp_mul_realLineEval V₀ u u).const_mul a)
      ((integrable_lp_mul_realLineEval V₀ v v).const_mul b)]
    refine integral_mono_ae (integrable_lp_mul_realLineEval V₀ (a • u + b • v) (a • u + b • v))
      (((integrable_lp_mul_realLineEval V₀ u u).const_mul a).add
        ((integrable_lp_mul_realLineEval V₀ v v).const_mul b)) ?_
    filter_upwards [ae_essInf_le_ofLp_top V₀] with x hx
    have hv_nn : 0 ≤ (V₀ : ℝ → ℝ) x := hα_nn.trans hx
    simp only [realLineEval_add, realLineEval_smul]
    calc (V₀ : ℝ → ℝ) x * (a * realLineEval u x + b * realLineEval v x) *
          (a * realLineEval u x + b * realLineEval v x)
        = (V₀ : ℝ → ℝ) x * (a * realLineEval u x + b * realLineEval v x) ^ 2 := by ring
      _ ≤ (V₀ : ℝ → ℝ) x * (a * (realLineEval u x) ^ 2 + b * (realLineEval v x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq_conv _ _) hv_nn
      _ = a * ((V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x) +
            b * ((V₀ : ℝ → ℝ) x * realLineEval v x * realLineEval v x) := by ring
  linarith

private lemma continuous_energy_ofLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    Continuous (fun u : H1R ↦ energy u (ofLp ⊤ V₀)) := by
  have h1 : Continuous (fun u : H1R ↦ ‖h1DerivL u‖ ^ 2) :=
    (h1DerivL.continuous.norm).pow 2
  have h2 : Continuous (fun u : H1R ↦ (ofLp ⊤ V₀).val u u) :=
    (ofLp ⊤ V₀).val.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  have hsum : Continuous (fun u : H1R ↦ ‖h1DerivL u‖ ^ 2 + (ofLp ⊤ V₀).val u u) := h1.add h2
  simpa only [energy_def] using hsum

private lemma isWeakSeqLowerSemicontinuous_energy_ofLp_top {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun u : H1R ↦ (energy u (ofLp ⊤ V₀) : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
    ((convexOn_energy_ofLp_top hV₀).isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      ((continuous_energy_ofLp_top V₀).lowerSemicontinuous.lowerSemicontinuousOn univ))

private lemma integrable_signedMeasure_mul_self (μ : SignedMeasureBV) (u : H1R) :
    μ.toSignedMeasure.Integrable (fun x ↦ realLineEval u x * realLineEval u x) := by
  have hf_meas : AEStronglyMeasurable (fun x ↦ realLineEval u x * realLineEval u x)
      μ.toSignedMeasure.variation :=
    ((continuous_realLineEval u).mul (continuous_realLineEval u)).aestronglyMeasurable
  refine Integrable.of_bound hf_meas (realLineSupNorm u * realLineSupNorm u)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_realLineEval_le_realLineSupNorm u x)
    (abs_realLineEval_le_realLineSupNorm u x) (abs_nonneg _) (realLineSupNorm_nonneg u)

private lemma tendsto_ofSignedMeasure_self_of_tendsto_toWeakSpace (V₁ : SignedMeasureBV)
    {u : ℕ → H1R} {u₀ : H1R}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H1R (u n)) atTop (𝓝 (toWeakSpace ℝ H1R u₀))) :
    Tendsto (fun n ↦ (ofSignedMeasure V₁).val (u n) (u n)) atTop
      (𝓝 ((ofSignedMeasure V₁).val u₀ u₀)) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hnorm_le : ∀ n : ℕ, ‖u n‖ ≤ B' := fun n ↦
    (hB (u n) (mem_range_self n)).trans (le_max_left B 0)
  have heval_le : ∀ n : ℕ, ∀ x : ℝ, |realLineEval (u n) x| ≤ B' := fun n x ↦ by
    have h1 := abs_realLineEval_le_inv_sqrt_two_mul_norm (u n) x
    have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; norm_num)
    calc |realLineEval (u n) x|
        ≤ (Real.sqrt 2)⁻¹ * ‖u n‖ := h1
      _ ≤ 1 * B' := mul_le_mul hinv (hnorm_le n) (norm_nonneg _) zero_le_one
      _ = B' := one_mul B'
  have hsq_le : ∀ n : ℕ, ∀ x : ℝ, ‖realLineEval (u n) x * realLineEval (u n) x‖ ≤ B' ^ 2 :=
    fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (heval_le n x) 2
  have hpt : ∀ x : ℝ, Tendsto (fun n ↦ realLineEval (u n) x * realLineEval (u n) x) atTop
      (𝓝 (realLineEval u₀ x * realLineEval u₀ x)) := fun x ↦ by
    have hx := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (realLineEvalCLM x)
    simp only [realLineEvalCLM_apply] at hx
    exact hx.mul hx
  have hvar := SignedMeasure.totalVariation_eq_variation V₁.toSignedMeasure
  have hfin_var : IsFiniteMeasure V₁.toSignedMeasure.variation := inferInstance
  have hfin_tot : IsFiniteMeasure (SignedMeasure.totalVariation V₁.toSignedMeasure) := by
    rwa [hvar]
  have hfin_p : IsFiniteMeasure V₁.toSignedMeasure.toJordanDecomposition.posPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation V₁.toSignedMeasure)
      (Measure.le_add_right le_rfl)
  have hfin_n : IsFiniteMeasure V₁.toSignedMeasure.toJordanDecomposition.negPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation V₁.toSignedMeasure)
      (Measure.le_add_left le_rfl)
  have haesm : ∀ n : ℕ, Continuous (fun x ↦ realLineEval (u n) x * realLineEval (u n) x) :=
    fun n ↦ (continuous_realLineEval (u n)).mul (continuous_realLineEval (u n))
  have hlim_p := tendsto_integral_of_dominated_convergence
    (μ := V₁.toSignedMeasure.toJordanDecomposition.posPart) (fun _ ↦ B' ^ 2)
    (fun n ↦ (haesm n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (hsq_le n)) (Eventually.of_forall hpt)
  have hlim_n := tendsto_integral_of_dominated_convergence
    (μ := V₁.toSignedMeasure.toJordanDecomposition.negPart) (fun _ ↦ B' ^ 2)
    (fun n ↦ (haesm n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (hsq_le n)) (Eventually.of_forall hpt)
  have hsplit_eq : ∀ v : H1R, (ofSignedMeasure V₁).val v v =
      ∫ x, realLineEval v x * realLineEval v x
        ∂V₁.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ x, realLineEval v x * realLineEval v x
        ∂V₁.toSignedMeasure.toJordanDecomposition.negPart := fun v ↦ by
    rw [ofSignedMeasure_apply]
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart V₁.toSignedMeasure
      (integrable_signedMeasure_mul_self V₁ v)
  simp_rw [hsplit_eq]
  exact hlim_p.sub hlim_n

/-- Lemma `\ref{newlem}` (2): under $V = V_0 + V_1$ with bounded positive
$V_0 \in L^\infty(\mathbb{R})$ and $V_1 \in \mathcal{M}_1(\mathbb{R})$, $I(\cdot; V)$ is
sequentially weakly lower semicontinuous on $H^1(\mathbb{R})$. -/
theorem isWeakSeqLowerSemicontinuous_energy {V : PotentialSpace} (hV : IsSplitPotential V) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun u : H1R ↦ (energy u V : EReal)) := by
  obtain ⟨V₀, V₁, hV₀, rfl⟩ := isSplitPotential_iff.mp hV
  have hV₁_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : H1R ↦ ((ofSignedMeasure V₁).val u u : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun u₀ u hlim ↦ by
      have ht := (continuous_coe_real_ereal.tendsto _).comp
        (tendsto_ofSignedMeasure_self_of_tendsto_toWeakSpace V₁ hlim)
      exact ht.liminf_eq.ge
  have hsum := (isWeakSeqLowerSemicontinuous_energy_ofLp_top hV₀).add hV₁_lsc
  have hfun : (fun u : H1R ↦ (energy u (ofLp ⊤ V₀) : EReal) +
        ((ofSignedMeasure V₁).val u u : EReal)) =
      fun u : H1R ↦ (energy u (ofLp ⊤ V₀ + ofSignedMeasure V₁) : EReal) := by
    ext u
    rw [← EReal.coe_add, energy_add_potential]
  rwa [hfun] at hsum

private lemma isWeakSeqClosed_constraintSet_aux (a : ℝ) :
    TauCeti.IsWeakSeqClosed (constraintSet a) := by
  rw [TauCeti.isWeakSeqClosed_iff]
  intro u x hu hlim
  rw [mem_constraintSet_iff]
  refine ⟨?_, ?_⟩
  · have ha := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (realLineEvalCLM a)
    simp only [realLineEvalCLM_apply] at ha
    have hconst : (fun n ↦ realLineEval (u n) a) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ (mem_constraintSet_iff.mp (hu n)).1
    rw [hconst] at ha
    exact tendsto_nhds_unique ha tendsto_const_nhds
  · refine le_antisymm ?_ ?_
    · rw [realLineSupNorm_le_iff]
      intro y
      have hy := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (realLineEvalCLM y)
      simp only [realLineEvalCLM_apply] at hy
      refine le_of_tendsto' hy.abs fun n ↦ ?_
      calc |realLineEval (u n) y|
          ≤ realLineSupNorm (u n) := abs_realLineEval_le_realLineSupNorm (u n) y
        _ = 1 := (mem_constraintSet_iff.mp (hu n)).2
    · calc (1 : ℝ) = |realLineEval x a| := by
            have ha := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
              (realLineEvalCLM a)
            simp only [realLineEvalCLM_apply] at ha
            have hconst : (fun n ↦ realLineEval (u n) a) = fun _ ↦ (1 : ℝ) :=
              funext fun n ↦ (mem_constraintSet_iff.mp (hu n)).1
            rw [hconst] at ha
            rw [tendsto_nhds_unique ha tendsto_const_nhds, abs_one]
        _ ≤ realLineSupNorm x := abs_realLineEval_le_realLineSupNorm x a

/-- Theorem `\ref{fms1}`, `\eqref{Iua}`: under $V = V_0 + V_1$ with bounded positive
$V_0 \in L^\infty(\mathbb{R})$ and $V_1 \in \mathcal{M}_1(\mathbb{R})$, for every
$a \in \mathbb{R}$ there exists $u_a \in K_a$ attaining $F(a; V) = I(u_a; V) = \min_{u \in K_a}
I(u; V)$. -/
theorem exists_firstStepMin_attained {V : PotentialSpace} (hV : IsSplitPotential V) (a : ℝ) :
    ∃ u_a ∈ constraintSet a, firstStepMin a V = (energy u_a V : EReal) ∧
      ∀ u ∈ constraintSet a, energy u_a V ≤ energy u V := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := h1_norm_sq_le_energy_add_sup_sq hV
  have hcoerc : TauCeti.IsNormCoerciveOn (fun u : H1R ↦ (energy u V : EReal))
      (constraintSet a) := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (inv_pos.mpr hC₁) (by norm_num : (1 : ℝ) ≤ 2)
      (β := C₂ / C₁) fun u hu ↦ ?_
    rw [EReal.coe_le_coe_iff, Real.rpow_two]
    have hb := hbound u
    rw [(mem_constraintSet_iff.mp hu).2, one_pow, mul_one] at hb
    calc C₁⁻¹ * ‖u‖ ^ 2 - C₂ / C₁
        = C₁⁻¹ * (‖u‖ ^ 2 - C₂) := by ring
      _ ≤ C₁⁻¹ * (C₁ * energy u V) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hC₁.le)
      _ = energy u V := inv_mul_cancel_left₀ hC₁.ne' _
  obtain ⟨u_a, hu_mem, hmin, hatt⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    ⟨realLineExp a 1 zero_lt_one, realLineExp_mem_constraintSet a 1 zero_lt_one⟩
    (isWeakSeqClosed_constraintSet_aux a)
    ((isWeakSeqLowerSemicontinuous_energy hV).isWeakSeqLowerSemicontinuousOn (constraintSet a))
    (Or.inr hcoerc)
  refine ⟨u_a, hu_mem, ?_, fun u hu ↦ EReal.coe_le_coe_iff.mp (hmin hu)⟩
  rw [firstStepMin_def, sInf_image]
  exact hatt

end Papers.arxiv_2405_00730
