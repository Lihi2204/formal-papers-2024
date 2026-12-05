module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unconditional `C([0, b]; H¹)` Uniqueness for 2D Quadratic-Lipschitz Reaction-Diffusion Systems

This module establishes unconditional trajectory and witness uniqueness on `[0, b]` for 2D
homogeneous Neumann `m`-compartment reaction-diffusion systems whose reaction vector fields satisfy
a quadratic local-Lipschitz bound, using the 2D trilinear `L² × H¹ × H¹` estimate and a
Gronwall/exponential-rescaling energy argument under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip`:
  unconditional `H¹(𝒰)` trajectory uniqueness on `Icc 0 b` for 2D quadratic-Lipschitz systems.
- `Papers.«arxiv-2405.15532».eq_of_isStrongReactionDiffusionSolution_of_quadratic_lip`:
  full witness uniqueness `(U_sp₁, U_tm₁, u_cyl₁, v_dt₁) = (U_sp₂, U_tm₂, u_cyl₂, v_dt₂)`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (`\label{S3}`, Theorems 1 and 2) and Section 7.1 (Theorem 5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_uq (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma sq_sum_le_card_mul_sum_sq_fin {m : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, a i ^ 2 := by
  have h1 : 2 * (∑ i : Fin m, a i) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, 2 * (a i * a j) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * (a i * a j) ≤
      ∑ i : Fin m, ∑ j : Fin m, (a i ^ 2 + a j ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (a i - a j)]
  have h3 : ∑ i : Fin m, ∑ j : Fin m, (a i ^ 2 + a j ^ 2) =
      2 * ((m : ℝ) * ∑ i : Fin m, a i ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma continuousOn_sum_uq {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (S : Finset ι) {f : ι → X → E}
    {s : Set X} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a r)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_le_sum_uq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {g : ι → X → ℝ} {B : ι → ℝ}
    (hg : ∀ a ∈ S, Integrable (g a) μ ∧ ∫ x, g a x ∂μ ≤ B a) :
    Integrable (fun x ↦ ∑ a ∈ S, g a x) μ ∧ ∫ x, (∑ a ∈ S, g a x) ∂μ ≤ ∑ a ∈ S, B a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a r ha ih =>
    have h1 := hg a (Finset.mem_insert_self a r)
    have h2 := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    exact ⟨h1.1.add h2.1, by rw [integral_add h1.1 h2.1]; exact add_le_add h1.2 h2.2⟩

private lemma intervalIntegral_sum_uq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i ∈ S, f i s) volume a b ∧
      (∫ s in a..b, ∑ i ∈ S, f i s) = ∑ i ∈ S, ∫ s in a..b, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j r hj ih =>
    have h1 := hf j (Finset.mem_insert_self j r)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    exact ⟨h1.add h2.1, by rw [intervalIntegral.integral_add h1 h2.1, h2.2]⟩

private lemma eq_zero_on_Icc_of_integral_le {E : ℝ → ℝ} {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hE_cont : ContinuousOn E (Icc 0 b)) (hE_nn : ∀ t ∈ Icc 0 b, 0 ≤ E t)
    (hE_int : ∀ t ∈ Icc 0 b, E t ≤ K * ∫ s in (0 : ℝ)..t, E s) :
    ∀ t ∈ Icc 0 b, E t = 0 := by
  let α : ℝ := K + 1
  have hα : 0 < α := by positivity
  let g : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * E t
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
  obtain ⟨t_m, ht_m, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hg_cont
  have hexp_int : ∫ s in (0 : ℝ)..t_m, Real.exp (α * s) = (Real.exp (α * t_m) - 1) / α := by
    have hd : ∀ s ∈ uIcc 0 t_m, HasDerivAt (fun r ↦ Real.exp (α * r) / α) (Real.exp (α * s)) s :=
      fun s _ ↦ ((((hasDerivAt_id' s).const_mul α).exp).div_const α).congr_deriv
        (by rw [mul_one, mul_div_cancel_right₀ _ hα.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t_m),
      mul_zero, Real.exp_zero, sub_div]
  have hint_le : ∫ s in (0 : ℝ)..t_m, E s ≤ g t_m * (Real.exp (α * t_m) / α) := by
    have hmono : ∫ s in (0 : ℝ)..t_m, E s ≤ ∫ s in (0 : ℝ)..t_m, g t_m * Real.exp (α * s) := by
      refine intervalIntegral.integral_mono_on ht_m.1
        ((hE_cont.mono (Icc_subset_Icc_right ht_m.2)).intervalIntegrable_of_Icc ht_m.1)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t_m) fun s hs ↦ ?_
      have hm := mul_le_mul_of_nonneg_right
        (isMaxOn_iff.mp hmax s ⟨hs.1, hs.2.trans ht_m.2⟩) (Real.exp_pos (α * s)).le
      have hcancel : g s * Real.exp (α * s) = E s := by
        dsimp only [g]
        rw [mul_right_comm, ← Real.exp_add, show -α * s + α * s = 0 by ring, Real.exp_zero,
          one_mul]
      rwa [hcancel] at hm
    rw [intervalIntegral.integral_const_mul, hexp_int] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hα.le)
      (mul_nonneg (Real.exp_pos _).le (hE_nn t_m ht_m)))
  have hS_le : g t_m ≤ (K / α) * g t_m := by
    have h1 := mul_le_mul_of_nonneg_left
      ((hE_int t_m ht_m).trans (mul_le_mul_of_nonneg_left hint_le hK)) (Real.exp_pos (-α * t_m)).le
    have hc : Real.exp (-α * t_m) * (K * (g t_m * (Real.exp (α * t_m) / α))) =
        (K / α) * g t_m * (Real.exp (-α * t_m) * Real.exp (α * t_m)) := by ring
    rwa [hc, ← Real.exp_add, show -α * t_m + α * t_m = 0 by ring, Real.exp_zero, mul_one] at h1
  have hS0 : g t_m = 0 := by
    have hm := (mul_le_mul_of_nonneg_left hS_le hα.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hα.ne'])
    have hg_nn : 0 ≤ g t_m := mul_nonneg (Real.exp_pos (-α * t_m)).le (hE_nn t_m ht_m)
    dsimp only [α] at hm
    linarith
  intro t ht
  exact (mul_eq_zero.mp (le_antisymm ((isMaxOn_iff.mp hmax t ht).trans_eq hS0)
    (mul_nonneg (Real.exp_pos _).le (hE_nn t ht)))).resolve_left (Real.exp_pos _).ne'

private lemma linear_diff_energy_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {u₀ : W1p volume 𝒰 2}
    {h₁ h₂ u'₁ u'₂ : ℝ → SpatialL2 𝒰} {u₁ u₂ : ℝ → W1p volume 𝒰 2}
    (hsol₁ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ u₀ (fun s ↦ d⁻¹ • h₁ s) u₁ u'₁)
    (hsol₂ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ u₀ (fun s ↦ d⁻¹ • h₂ s) u₂ u'₂)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖W1p.value (u₁ t - u₂ t)‖ ^ 2 +
      2 * d * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (u₁ s - u₂ s)‖ ^ 2 =
      2 * ∫ s in (0 : ℝ)..t, ⟪h₁ s - h₂ s, W1p.value (u₁ s - u₂ s)⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_uq b
  let δu : ℝ → W1p volume 𝒰 2 := fun s ↦ u₁ s - u₂ s
  rcases isLinearNeumannParabolicSolution_iff.mp hsol₁ with ⟨hc₁, h0₁, hm₁, hftc₁, hpde₁⟩
  rcases isLinearNeumannParabolicSolution_iff.mp hsol₂ with ⟨hc₂, h0₂, hm₂, hftc₂, hpde₂⟩
  have hv0 : W1p.value (0 : W1p volume 𝒰 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hδ_sol : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ 0
      (fun s ↦ d⁻¹ • (h₁ s - h₂ s)) δu (fun s ↦ u'₁ s - u'₂ s) := by
    refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨hc₁.sub hc₂, by simp [δu, h0₁, h0₂], hm₁.sub hm₂, fun s hs ↦ ?_, ?_⟩
    · have hi : ∀ {w : ℝ → SpatialL2 𝒰}, MemLp w 2 (volume.restrict (Ioo 0 b)) →
          IntervalIntegrable w volume 0 s := fun hw ↦
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          (IntegrableOn.mono_set (hw.integrable one_le_two) (Ioo_subset_Ioo_right hs.2))
      have hvsub : W1p.value (δu s) = W1p.value (u₁ s) - W1p.value (u₂ s) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      rw [hvsub, hv0, zero_add, hftc₁ s hs, hftc₂ s hs, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hi hm₁) (hi hm₂)]
    · filter_upwards [hpde₁, hpde₂] with s hs₁ hs₂ v
      have hgv : W1p.gradient (δu s) = W1p.gradient (u₁ s) - W1p.gradient (u₂ s) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
      rw [smul_sub, inner_sub_left, inner_sub_left, hgv, inner_sub_left]
      linarith [hs₁ v, hs₂ v]
  have hen := linearNeumannParabolic_l2_energy_identity hb.le hδ_sol ht
  rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hen
  have hin_eq : ∫ s in (0 : ℝ)..t, ⟪d⁻¹ • (h₁ s - h₂ s), W1p.value (δu s)⟫_ℝ =
      d⁻¹ * ∫ s in (0 : ℝ)..t, ⟪h₁ s - h₂ s, W1p.value (δu s)⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ by
      rw [inner_smul_left, conj_trivial])
  rw [hin_eq] at hen
  have hm := congrArg ((2 * d) * ·) hen
  field_simp [hd.ne'] at hm
  linarith

private lemma integrable_abs_mul_spatialL2 {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (u v : SpatialL2 𝒰) :
    Integrable (fun x ↦ |u x| * |v x|) (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), |u x| * |v x|) ≤ ‖u‖ * ‖v‖ := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hu_m := (Lp.memLp u).norm
  have hv_m := (Lp.memLp v).norm
  let u' := hu_m.toLp _
  let v' := hv_m.toLp _
  have hle : ∀ (w : SpatialL2 𝒰) (hm : MemLp (fun x ↦ ‖w x‖) 2 μ), ‖hm.toLp _‖ ≤ ‖w‖ := fun w hm ↦
    Lp.norm_le_norm_of_ae_le (hm.coeFn_toLp.mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, abs_norm])
  have hae : (fun x ↦ u' x * v' x) =ᵐ[μ] fun x ↦ |u x| * |v x| := by
    filter_upwards [hu_m.coeFn_toLp, hv_m.coeFn_toLp] with x h1 h2
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
  refine ⟨((Lp.memLp u').integrable_mul (Lp.memLp v')).congr hae, ?_⟩
  rw [show (∫ x, |u x| * |v x| ∂μ) = ⟪u', v'⟫_ℝ from by
    rw [L2.inner_def]
    exact integral_congr_ae (hae.symm.mono fun x hx ↦ by
      dsimp only at hx
      change |u x| * |v x| = ⟪u' x, v' x⟫_ℝ
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])]
  exact (real_inner_le_norm u' v').trans
    (mul_le_mul (hle u hu_m) (hle v hv_m) (norm_nonneg _) (norm_nonneg _))

private lemma sum_quad_lip_algebra {m : ℕ} (L₀ K_tri : ℝ) (nv ng : Fin m → ℝ) :
    ∑ i : Fin m, (L₀ * (∑ j, nv j) * nv i + K_tri * (∑ j, nv j) * (nv i + ng i)) =
      (L₀ + K_tri) * (∑ j, nv j) ^ 2 + K_tri * (∑ j, nv j) * ∑ i, ng i := by
  simp only [mul_add, ← add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma quad_pointwise_le {m : ℕ} (L₀ L₁ : ℝ) (a y z : Fin m → ℝ) {di vi : ℝ}
    (hdi : |di| ≤ (L₀ + L₁ * (∑ k, |y k| + ∑ k, |z k|)) * ∑ j, |a j|) :
    di * vi ≤ ∑ j : Fin m,
      (L₀ * (|a j| * |vi|) + ∑ k : Fin m, L₁ * (|a j * y k * vi| + |a j * z k * vi|)) := by
  refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
  refine (mul_le_mul_of_nonneg_right hdi (abs_nonneg _)).trans_eq ?_
  simp only [abs_mul, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trilinear_quad_pair_le {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} {L₀ L₁ C_tri M : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hC : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    {w₁ w₂ v : Fin m → W1p volume 𝒰 2}
    (hM : ∑ k : Fin m, (‖w₁ k‖ + ‖w₂ k‖) ≤ M) (i j : Fin m) :
    let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
    Integrable (fun x ↦ L₀ * (|W1p.value (v j) x| * |W1p.value (v i) x|) +
      ∑ k : Fin m, L₁ * (|W1p.value (v j) x * W1p.value (w₁ k) x * W1p.value (v i) x| +
        |W1p.value (v j) x * W1p.value (w₂ k) x * W1p.value (v i) x|)) μ ∧
    (∫ x, (L₀ * (|W1p.value (v j) x| * |W1p.value (v i) x|) +
      ∑ k : Fin m, L₁ * (|W1p.value (v j) x * W1p.value (w₁ k) x * W1p.value (v i) x| +
        |W1p.value (v j) x * W1p.value (w₂ k) x * W1p.value (v i) x|)) ∂μ) ≤
      L₀ * (‖W1p.value (v j)‖ * ‖W1p.value (v i)‖) +
        (L₁ * C_tri * M) * ‖W1p.value (v j)‖ * ‖v i‖ := by
  have hl2 := integrable_abs_mul_spatialL2 (W1p.value (v j)) (W1p.value (v i))
  have hk := integral_le_sum_uq Finset.univ
    (g := fun k x ↦ L₁ * (|W1p.value (v j) x * W1p.value (w₁ k) x * W1p.value (v i) x| +
      |W1p.value (v j) x * W1p.value (w₂ k) x * W1p.value (v i) x|))
    (B := fun k ↦ (L₁ * C_tri * ‖W1p.value (v j)‖ * ‖v i‖) * (‖w₁ k‖ + ‖w₂ k‖)) fun k _ ↦ by
      have ht1 := hTri (W1p.value (v j)) (w₁ k) (v i)
      have ht2 := hTri (W1p.value (v j)) (w₂ k) (v i)
      refine ⟨(ht1.1.add ht2.1).const_mul L₁, ?_⟩
      rw [integral_const_mul, integral_add ht1.1 ht2.1]
      exact (mul_le_mul_of_nonneg_left (add_le_add ht1.2 ht2.2) hL₁).trans_eq (by ring)
  refine ⟨(hl2.1.const_mul L₀).add hk.1, ?_⟩
  rw [integral_add (hl2.1.const_mul L₀) hk.1, integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl2.2 hL₀) (hk.2.trans ?_)
  rw [← Finset.mul_sum]
  have hc : 0 ≤ L₁ * C_tri * ‖W1p.value (v j)‖ * ‖v i‖ := by positivity
  exact (mul_le_mul_of_nonneg_left hM hc).trans_eq (by ring)

private lemma inner_diff_le_of_quadratic_lip {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ} {L₀ L₁ C_tri M : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hC : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    (hQuad : ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    {w₁ w₂ : Fin m → W1p volume 𝒰 2} {δh : Fin m → SpatialL2 𝒰}
    (hM : ∑ k : Fin m, (‖w₁ k‖ + ‖w₂ k‖) ≤ M)
    (hδh : ∀ i : Fin m, (δh i : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ F (fun j ↦ W1p.value (w₁ j) x) i - F (fun j ↦ W1p.value (w₂ j) x) i) :
    ∑ i : Fin m, ⟪δh i, W1p.value (w₁ i - w₂ i)⟫_ℝ ≤
      (L₀ + L₁ * C_tri * M) * (∑ j : Fin m, ‖W1p.value (w₁ j - w₂ j)‖) ^ 2 +
      (L₁ * C_tri * M) * (∑ j : Fin m, ‖W1p.value (w₁ j - w₂ j)‖) *
        (∑ i : Fin m, ‖W1p.gradient (w₁ i - w₂ i)‖) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let v : Fin m → W1p volume 𝒰 2 := fun i ↦ w₁ i - w₂ i
  have hv_sub : ∀ j : Fin m, (W1p.value (v j) : _ → ℝ) =ᵐ[μ]
      fun x ↦ W1p.value (w₁ j) x - W1p.value (w₂ j) x := fun j ↦ by
    dsimp only [v]
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    exact (Lp.coeFn_sub (W1p.value (w₁ j)) (W1p.value (w₂ j))).mono fun x hx ↦ by
      rw [hx, Pi.sub_apply]
  let nv : Fin m → ℝ := fun i ↦ ‖W1p.value (v i)‖
  let ng : Fin m → ℝ := fun i ↦ ‖W1p.gradient (v i)‖
  let A : ℝ := ∑ j : Fin m, nv j
  have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun k _ ↦ by positivity).trans hM
  have hi_bound : ∀ i : Fin m, ⟪δh i, W1p.value (v i)⟫_ℝ ≤
      L₀ * A * nv i + (L₁ * C_tri * M) * A * ‖v i‖ := fun i ↦ by
    rw [L2.inner_def, show (∫ x in (𝒰 : Set _), ⟪δh i x, W1p.value (v i) x⟫_ℝ) =
      ∫ x, δh i x * W1p.value (v i) x ∂μ from
      integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm])]
    have hsum_j := integral_le_sum_uq Finset.univ
      fun j (_ : j ∈ Finset.univ) ↦ trilinear_quad_pair_le hL₀ hL₁ hC hTri (v := v) hM i j
    have hae_le : (fun x ↦ δh i x * W1p.value (v i) x) ≤ᵐ[μ] fun x ↦ ∑ j : Fin m,
        (L₀ * (|W1p.value (v j) x| * |W1p.value (v i) x|) +
          ∑ k : Fin m, L₁ * (|W1p.value (v j) x * W1p.value (w₁ k) x * W1p.value (v i) x| +
            |W1p.value (v j) x * W1p.value (w₂ k) x * W1p.value (v i) x|)) := by
      filter_upwards [hδh i, ae_all_iff.mpr hv_sub] with x hx hsub
      have hq := hQuad (fun j ↦ W1p.value (w₁ j) x) (fun j ↦ W1p.value (w₂ j) x) i
      have hsum_eq : (∑ j : Fin m, |W1p.value (v j) x|) =
          ∑ j : Fin m, |W1p.value (w₁ j) x - W1p.value (w₂ j) x| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hsub j]
      rw [← hx, ← hsum_eq] at hq
      exact quad_pointwise_le L₀ L₁ (fun j ↦ W1p.value (v j) x)
        (fun k ↦ W1p.value (w₁ k) x) (fun k ↦ W1p.value (w₂ k) x) hq
    refine (integral_mono_ae ((Lp.memLp (δh i)).integrable_mul
      (Lp.memLp (W1p.value (v i)))) hsum_j.1 hae_le).trans (hsum_j.2.trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hmul_c : ∀ j : Fin m, (L₁ * C_tri * M) * nv j * ‖v i‖ =
        ((L₁ * C_tri * M) * ‖v i‖) * nv j := fun _ ↦ by ring
    change L₀ * ((∑ j, nv j) * nv i) + ∑ j, (L₁ * C_tri * M) * nv j * ‖v i‖ = _
    simp_rw [hmul_c, ← Finset.mul_sum]
    dsimp only [A]
    ring
  exact (Finset.sum_le_sum fun i _ ↦ (hi_bound i).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (W1p.norm_le_norm_value_add_norm_gradient (v i))
      (mul_nonneg (mul_nonneg (mul_nonneg hL₁ hC.le) hM_nn)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))).trans_eq
    (sum_quad_lip_algebra L₀ (L₁ * C_tri * M) nv ng)

/-- Unconditional trajectory uniqueness on `Icc 0 b` for 2D homogeneous Neumann `m`-compartment
reaction-diffusion systems with quadratic-Lipschitz reaction vector fields. -/
theorem eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp₁ U_sp₂ : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂) :
    ∀ i : Fin m, EqOn (u₁ i) (u₂ i) (Icc 0 b) := by
  have := isFiniteMeasure_restrict_Ioo_uq b
  obtain ⟨L₀, L₁, hL₀, hL₁, hQuad⟩ := hQuadLip
  obtain ⟨C_tri, hC_tri, hTri⟩ := exists_trilinear_l2_w1p_dim2 h𝒰
  obtain ⟨h₁_f, u₁', hh₁, hsol₁, hF₁, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd h₁
  obtain ⟨h₂_f, u₂', hh₂, hsol₂, hF₂, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd h₂
  have hc₁ : ∀ i, ContinuousOn (u₁ i) (Icc 0 b) :=
    fun i ↦ (isLinearNeumannParabolicSolution_iff.mp (hsol₁ i)).1
  have hc₂ : ∀ i, ContinuousOn (u₂ i) (Icc 0 b) :=
    fun i ↦ (isLinearNeumannParabolicSolution_iff.mp (hsol₂ i)).1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_sum_uq Finset.univ fun k _ ↦ (hc₁ k).norm.add (hc₂ k).norm)
  let M : ℝ := max M₀ 0
  have hM_bd : ∀ s ∈ Icc 0 b, ∑ k : Fin m, (‖u₁ k s‖ + ‖u₂ k s‖) ≤ M := fun s hs ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ s hs)).trans (le_max_left M₀ 0)
  let δu : Fin m → ℝ → W1p volume 𝒰 2 := fun i s ↦ u₁ i s - u₂ i s
  let δh : Fin m → ℝ → SpatialL2 𝒰 := fun i s ↦ h₁_f i s - h₂_f i s
  let E : ℝ → ℝ := fun s ↦ ∑ i : Fin m, ‖W1p.value (δu i s)‖ ^ 2
  let D : ℝ → ℝ := fun s ↦ ∑ i : Fin m, ‖W1p.gradient (δu i s)‖ ^ 2
  have hδv_cont : ∀ i, ContinuousOn (fun s ↦ W1p.value (δu i s)) (Icc 0 b) := fun i ↦
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      ((hc₁ i).sub (hc₂ i))).congr fun s _ ↦ (W1p.valueL_apply (δu i s)).symm
  have hδg_cont : ∀ i, ContinuousOn (fun s ↦ W1p.gradient (δu i s)) (Icc 0 b) := fun i ↦
    ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      ((hc₁ i).sub (hc₂ i))).congr fun s _ ↦ (W1p.gradientL_apply (δu i s)).symm
  have hE_cont : ContinuousOn E (Icc 0 b) :=
    continuousOn_sum_uq Finset.univ fun i _ ↦ (hδv_cont i).norm.pow 2
  have hD_cont : ContinuousOn D (Icc 0 b) :=
    continuousOn_sum_uq Finset.univ fun i _ ↦ (hδg_cont i).norm.pow 2
  let B : ℝ := 2 * (L₁ * C_tri * M)
  let d' : ℝ := 2 * d / ((m : ℝ) + 1)
  have hd'_pos : 0 < d' := div_pos (by positivity) (by positivity)
  let K : ℝ := (2 * (L₀ + L₁ * C_tri * M) + B ^ 2 / (4 * d')) * (m : ℝ)
  have hE0 := eq_zero_on_Icc_of_integral_le hb (by positivity : 0 ≤ K) hE_cont
    (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t ht ↦ by
      have hi_D : ∀ i : Fin m,
          IntervalIntegrable (fun s ↦ ‖W1p.gradient (δu i s)‖ ^ 2) volume 0 t := fun i ↦
        (((hδg_cont i).norm.pow 2).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hi_in : ∀ i : Fin m, IntervalIntegrable (fun s ↦ ⟪δh i s, W1p.value (δu i s)⟫_ℝ)
          volume 0 t := fun i ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (((hh₁ i).sub (hh₂ i)).integrable_inner
          ((hδv_cont i).memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2)) (Ioo_subset_Ioo_right ht.2))
      have hsum_D := intervalIntegral_sum_uq Finset.univ fun i _ ↦ hi_D i
      have hsum_in := intervalIntegral_sum_uq Finset.univ fun i _ ↦ hi_in i
      have hsum_en : E t + 2 * d * (∫ s in (0 : ℝ)..t, D s) =
          2 * ∫ s in (0 : ℝ)..t, ∑ i : Fin m, ⟪δh i s, W1p.value (δu i s)⟫_ℝ := by
        dsimp only [E, D]
        rw [hsum_D.2, hsum_in.2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ linear_diff_energy_eq hb hd (hsol₁ i) (hsol₂ i) ht
      have hF_diff : ∀ᵐ s ∂volume.restrict (Ioo 0 b), ∀ i : Fin m,
          (δh i s : _ → ℝ) =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            fun x ↦ F (fun j ↦ W1p.value (u₁ j s) x) i - F (fun j ↦ W1p.value (u₂ j s) x) i :=
        ae_all_iff.mpr fun i ↦ by
          filter_upwards [hF₁ i, hF₂ i] with s hs₁ hs₂
          filter_upwards [Lp.coeFn_sub (h₁_f i s) (h₂_f i s), hs₁, hs₂] with x hsub hx₁ hx₂
          dsimp only [δh]
          rw [hsub, Pi.sub_apply, hx₁, hx₂]
      have hi_KE : IntervalIntegrable (fun s ↦ K * E s) volume 0 t :=
        ((continuousOn_const.mul hE_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hi_2dD : IntervalIntegrable (fun s ↦ (2 * d) * D s) volume 0 t :=
        ((continuousOn_const.mul hD_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hmono : 2 * (∫ s in (0 : ℝ)..t, ∑ i : Fin m, ⟪δh i s, W1p.value (δu i s)⟫_ℝ) ≤
          ∫ s in (0 : ℝ)..t, (K * E s + 2 * d * D s) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (hsum_in.1.const_mul 2))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (hi_KE.add hi_2dD)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hF_diff,
          ae_restrict_mem measurableSet_Ioo] with s hs_F hs_Ioo
        have hin := inner_diff_le_of_quadratic_lip hL₀ hL₁ hC_tri hTri hQuad
          (hM_bd s ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans ht.2⟩) hs_F
        let A_s := ∑ j : Fin m, ‖W1p.value (δu j s)‖
        let G_s := ∑ i : Fin m, ‖W1p.gradient (δu i s)‖
        have hA_sq : A_s ^ 2 ≤ (m : ℝ) * E s := sq_sum_le_card_mul_sum_sq_fin _
        have hG_sq : G_s ^ 2 ≤ ((m : ℝ) + 1) * D s := (sq_sum_le_card_mul_sum_sq_fin _).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hyoung : B * A_s * G_s ≤ (B ^ 2 / (4 * d')) * A_s ^ 2 + d' * G_s ^ 2 := by
          have hsq := div_nonneg (sq_nonneg (B * A_s - 2 * d' * G_s)) (by positivity : 0 ≤ 4 * d')
          have heq : (B * A_s - 2 * d' * G_s) ^ 2 / (4 * d') =
              (B ^ 2 / (4 * d')) * A_s ^ 2 + d' * G_s ^ 2 - B * A_s * G_s := by
            field_simp [hd'_pos.ne']
            ring
          linarith
        have hd'_mul : d' * (((m : ℝ) + 1) * D s) = 2 * d * D s := by
          dsimp only [d']
          field_simp
        have h2in := mul_le_mul_of_nonneg_left hin zero_le_two
        have h1 := mul_le_mul_of_nonneg_left hA_sq
          (by positivity : 0 ≤ 2 * (L₀ + L₁ * C_tri * M) + B ^ 2 / (4 * d'))
        have h2 := mul_le_mul_of_nonneg_left hG_sq hd'_pos.le
        have h_id : (2 * (L₀ + L₁ * C_tri * M) + B ^ 2 / (4 * d')) * ((m : ℝ) * E s) +
            d' * (((m : ℝ) + 1) * D s) = K * E s + 2 * d * D s := by
          rw [hd'_mul]
          dsimp only [K]
          ring
        dsimp only [B] at hyoung h1 h2 h_id ⊢
        linarith
      rw [intervalIntegral.integral_add hi_KE hi_2dD, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
      dsimp only [E, D] at hmono hsum_en ⊢
      linarith
  intro i t ht
  have hv0 : W1p.value (u₁ i t) - W1p.value (u₂ i t) = 0 := by
    have h1 : W1p.value (δu i t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖W1p.value (δu j t)‖)
        (Finset.mem_univ i)).trans_eq (hE0 t ht)) (sq_nonneg _)))
    rwa [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply] at h1
  exact W1p.ext_value (sub_eq_zero.mp hv0)

/-- Full witness uniqueness `(U_sp₁, U_tm₁, u_cyl₁, v_dt₁) = (U_sp₂, U_tm₂, u_cyl₂, v_dt₂)` on
`[0, b]` for 2D reaction-diffusion systems with quadratic-Lipschitz reactions. -/
theorem eq_of_isStrongReactionDiffusionSolution_of_quadratic_lip
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp₁ U_sp₂ : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂) :
    U_sp₁ = U_sp₂ ∧ U_tm₁ = U_tm₂ ∧ u_cyl₁ = u_cyl₂ ∧ v_dt₁ = v_dt₂ :=
  eq_of_isStrongReactionDiffusionSolution_of_eqOn h₁ h₂
    (eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb hd hQuadLip h₁ h₂)

end Papers.arxiv_2405_15532
