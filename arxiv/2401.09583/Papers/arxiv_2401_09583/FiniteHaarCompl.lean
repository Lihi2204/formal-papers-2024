module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.FutureLevelStabilization
public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor
public import PaperLib.Probability.Martingale.SharpBurkholder.Inequality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Dimensional `L_p^{m,0}` Orthogonal Complementation and Burkholder Bounds

This module proves orthogonal complementation of `L_p^{m,0}` (`1 ≤ p < ∞`), the explicit Haar
expansion of the orthogonal projection onto any distributional copy of `L_p^{m,0}`, contractivity on
`L_p^0([0, 1])`, the Paley–Burkholder diagonal multiplier bound `(p^* - 1)`, the finite subset
average set `diagEntryAvgFin`, and the `m ≤ M` counterexample for Section 6 of `arXiv:2401.09583`.

## Source correspondence

Supports Section 6 of
`arXiv:2401.09583` (`R_omega_p.tex`, lines 1235–1512).

## Formalization Notes

See `memonomeno_counterexample` for the omitted `m ≤ M` hypothesis in Theorem
`\label{memonomeno theorem}` (`arXiv:2401.09583`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.unitInterval
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2401_09583.BRS

/-! ### Local definitional bridge and `Lᵖ` sum helpers -/

theorem haarDiagEntryFinTotal_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℕ} (hM : 1 ≤ M)
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) {J : DyadicIdx} (hJ : J ∈ dyadicUpTo (M - 1)) :
    haarDiagEntryFinTotal hM T J = haarDiagEntryFin p hM T J hJ := dite_eq_left hJ

theorem abs_haarFun_le_one (I : DyadicIdx) (t : unitInterval) : |I.haarFun t| ≤ 1 := by
  rw [DyadicIdx.haarFun_def]; exact norm_haarFun_le _ t

theorem coeFn_finsetSum_smul {p : ℝ≥0∞} {ι : Type*} [Countable ι]
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ p (volume : Measure unitInterval))
    {g : ι → unitInterval → ℝ} (hg : ∀ i, (f i : unitInterval → ℝ) =ᵐ[volume] g i) :
    ((∑ i ∈ s, c i • f i : Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ)
      =ᵐ[volume] fun t ↦ ∑ i ∈ s, c i * g i t := by
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ c i • f i,
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (c i) (f i), ae_all_iff.mpr hg] with t h1 h2 h3
  rw [h1, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i, Pi.smul_apply, smul_eq_mul, h3 i]

private theorem integral_mul_eq_of_isDistributional {p : ℝ≥0∞}
    {X : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (T : X →ₗ[ℝ] Lp ℝ p (volume : Measure unitInterval)) (hT : IsDistributionalMap T)
    (x₁ x₂ : X) :
    ∫ t, (x₁.1 : unitInterval → ℝ) t * (x₂.1 : unitInterval → ℝ) t =
      ∫ t, (T x₁ : unitInterval → ℝ) t * (T x₂ : unitInterval → ℝ) t := by
  let pair : Bool → X := fun s ↦ if s then x₁ else x₂
  have h := ((identDistrib_pi_of_isDistributional T hT pair).comp
    (by fun_prop : Measurable fun v : Bool → ℝ ↦ v true * v false)).integral_eq
  simpa [Function.comp_def, pair] using h

private theorem ae_abs_le_one_of_distributional {p : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m)
    {Y : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (j : DistributionalEmbedding p (lpFinZero p m) Y) (I : dyadicUpTo (m - 1)) :
    ∀ᵐ t ∂volume, |((j (haarLpFinZero p hm I.1 I.2)).1 : unitInterval → ℝ) t| ≤ 1 :=
  ((IdentDistrib.of_ae_eq (measurable_haarFun _).aemeasurable
    (I.1.coeFn_haarLp p).symm).trans (j.identDistrib (haarLpFinZero p hm I.1 I.2))).ae_snd
    (isClosed_le continuous_abs continuous_const).measurableSet (ae_of_all _ (abs_haarFun_le_one _))

/-! ### Part 1: Orthogonal complementation, Haar projection, and Burkholder bound -/

private theorem dyadicProj_two_pow_eq_condExpLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    dyadicProj ℝ p (2 ^ m) = condExpLpCLM ℝ p (dyadicFiltration (2 ^ m)) volume :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext
    ((dyadicProj_ae_eq (Nat.two_pow_pos m).ne' f).trans (coeFn_condExpLpCLM f).symm)

private theorem lpFin_eq_lpMeas (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℕ) :
    lpFin p m = lpMeas ℝ ℝ (dyadicFiltration (2 ^ m)) p volume := by
  rw [lpFin_eq_range_dyadicProj p hp m, dyadicProj_two_pow_eq_condExpLpCLM]
  ext f; refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ mem_lpMeas_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_condExpLpCLM g), fun hf ↦ ⟨f, condExpLpCLM_of_aestronglyMeasurable'
      (dyadicFiltration.le (2 ^ m)) (mem_lpMeas_iff_aestronglyMeasurable.mp hf)⟩⟩

private theorem isOrthogComplemented_lpFinZero_aux (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : ℕ) :
    ∃ hY : IsOrthogComplemented p 2 (lpFinZero p m), hY.orthogProjLp =
      (ContinuousLinearMap.id ℝ (Lp ℝ p (volume : Measure unitInterval)) -
        condExpLpCLM ℝ p ⊥ volume).comp (dyadicProj ℝ p (2 ^ m)) := by
  obtain ⟨hM, hM_proj⟩ := isOrthogComplemented_lpMeas (μ := (volume : Measure unitInterval))
    (dyadicFiltration (2 ^ m)) hp (dyadicFiltration.le (2 ^ m))
  have hFin_eq := lpFin_eq_lpMeas p hp m
  have hFin : IsOrthogComplemented p 1 (lpFin p m) := hFin_eq ▸ hM
  have hFin_proj : hFin.orthogProjLp = dyadicProj ℝ p (2 ^ m) := by
    rw [hFin.orthogProjLp_eq_extendLp hM.isLpBoundedOrthogProj_orthogProjL2
      (by rw [← hM.orthogProjLp_def, hM.range_orthogProjLp, ← hFin_eq]),
      ← hM.orthogProjLp_def, hM_proj, dyadicProj_two_pow_eq_condExpLpCLM]
  have h1c : (memLp_const (1 : ℝ)).toLp (fun _ : unitInterval ↦ (1 : ℝ)) = haarConstLp p :=
    Lp.ext <| by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (memLp_haarFun p 0).coeFn_toLp] with
        t h1 h2
      change _ = ((memLp_haarFun p 0).toLp (TauCeti.unitInterval.haarFun 0) : unitInterval → ℝ) t
      rw [h1, h2, TauCeti.unitInterval.haarFun_zero, Pi.one_apply]
  have h1 : (memLp_const (1 : ℝ)).toLp (fun _ : unitInterval ↦ (1 : ℝ)) ∈ lpFin p m := by
    rw [h1c]; rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [lpFin_zero]; exact Submodule.subset_span (Set.mem_singleton _)
    · rw [lpFin_of_ne_zero p hm.ne']
      exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _))
  obtain ⟨hFin0, hFin0_proj⟩ := hFin.inf_lpMeanZero h1
  have hEq : lpFin p m ⊓ lpMeanZero p volume = lpFinZero p m := by
    have hmz : lpZero p = lpMeanZero p volume := by ext f; rw [mem_lpZero, mem_lpMeanZero]
    rw [← hmz, ← lpFinZero_eq_lpFin_inf_lpZero p hp m]
  refine ⟨hEq ▸ ((by norm_num : (2 : ℝ) = 2 * 1) ▸ hFin0), ?_⟩
  rw [IsOrthogComplemented.orthogProjLp_eq_extendLp _ hFin0.isLpBoundedOrthogProj_orthogProjL2
    (by rw [← hFin0.orthogProjLp_def, hFin0.range_orthogProjLp, hEq]),
    ← hFin0.orthogProjLp_def, hFin0_proj, hFin_proj]

/-- For `1 ≤ p < ∞` and any `m : ℕ`, `L_p^{m,0}` is `2`-orthogonally complemented in
`Lᵖ([0, 1])`. -/
theorem isOrthogComplemented_lpFinZero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℕ) :
    IsOrthogComplemented p 2 (lpFinZero p m) :=
  (isOrthogComplemented_lpFinZero_aux p hp m).1

/-- Finite Haar basis `(h_I)_{I ∈ 𝒟_{m-1}}` of the finite-dimensional mean-zero space
`L_p^{m,0}`. -/
def haarFinZeroBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : ℕ} (hm : 1 ≤ m) :
    Module.Basis (dyadicUpTo (m - 1)) ℝ (lpFinZero p m) :=
  Module.Basis.mk (v := fun I : dyadicUpTo (m - 1) ↦ haarLpFinZero p hm I.1 I.2)
    (LinearIndependent.of_comp (lpFinZero p m).subtype ((linearIndependent_haarLp p hp).comp
      (fun I : dyadicUpTo (m - 1) ↦ I.1) Subtype.val_injective))
    (fun x _ ↦ by
      have hx : (x : Lp ℝ p (volume : Measure unitInterval)) ∈ Submodule.span ℝ
          ((fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (m - 1) : Set DyadicIdx)) := by
        rw [← lpFinZero_of_ne_zero p (by omega)]; exact x.2
      have himg : (fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (m - 1) : Set DyadicIdx) =
          (lpFinZero p m).subtype '' Set.range fun I : dyadicUpTo (m - 1) ↦
            haarLpFinZero p hm I.1 I.2 := by
        ext z; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Submodule.coe_subtype]
        exact ⟨fun ⟨I, hI, hz⟩ ↦ ⟨_, ⟨⟨I, hI⟩, rfl⟩, hz⟩,
          fun ⟨_, ⟨⟨I, hI⟩, rfl⟩, hz⟩ ↦ ⟨I, hI, hz⟩⟩
      rw [himg, ← Submodule.map_span] at hx
      obtain ⟨z, hz, hzx⟩ := hx; exact Subtype.ext hzx ▸ hz)

theorem haarFinZeroBasis_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : ℕ}
    (hm : 1 ≤ m) (I : dyadicUpTo (m - 1)) :
    haarFinZeroBasis p hp hm I = haarLpFinZero p hm I.1 I.2 :=
  Module.Basis.mk_apply _ _ I

theorem bdd_mul_integrable_and_abs_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {b : unitInterval → ℝ} (hb_meas : AEStronglyMeasurable b volume)
    (hb_bdd : ∀ᵐ t ∂volume, |b t| ≤ 1) (f : Lp ℝ p (volume : Measure unitInterval)) :
    Integrable (fun t ↦ b t * f t) volume ∧ |∫ t, b t * f t| ≤ ‖f‖ := by
  have hf_int : Integrable (f : unitInterval → ℝ) volume := (Lp.memLp f).integrable Fact.out
  have hmul_int : Integrable (fun t ↦ b t * f t) volume :=
    hf_int.norm.mono' (hb_meas.mul (Lp.aestronglyMeasurable f)) (hb_bdd.mono fun t ht ↦ by
      simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  have hnorm_int : ∫ t, ‖f t‖ ≤ ‖f‖ := by
    have h2 : ∫ t, ‖f t‖ = (eLpNorm f 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Lp.aestronglyMeasurable f).norm]
      exact congrArg ENNReal.toReal (lintegral_congr_ae (ae_of_all _ fun x ↦ by
        change ENNReal.ofReal ‖f x‖ = ‖f x‖ₑ; rw [ofReal_norm]))
    rw [Lp.norm_def]; exact h2.le.trans (ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (by
      simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure unitInterval))
        (f := f) (Fact.out : 1 ≤ p)))
  refine ⟨hmul_int, ?_⟩
  calc |∫ t, b t * f t| = ‖∫ t, b t * f t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, ‖b t * f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖f t‖ := integral_mono_ae hmul_int.norm hf_int.norm (hb_bdd.mono fun t ht ↦ by
        simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
    _ ≤ ‖f‖ := hnorm_int

theorem integral_haarFun_mul_sum (p : ℝ≥0∞) {ι : Type*} [Countable ι] (s : Finset ι)
    (a : ι → DyadicIdx) (c : ι → ℝ) (J : DyadicIdx) :
    ∫ t, J.haarFun t * (((∑ i ∈ s, c i • (a i).haarLp p :
        Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) t) =
      ∑ i ∈ s, c i * (if J = a i then J.measure else 0) := by
  have hsum_ae : (fun t ↦ J.haarFun t * (((∑ i ∈ s, c i • (a i).haarLp p :
        Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) t)) =ᵐ[volume]
      fun t ↦ ∑ i ∈ s, c i * (J.haarFun t * (a i).haarFun t) :=
    (coeFn_finsetSum_smul s c (fun i ↦ (a i).haarLp p) fun i ↦ (a i).coeFn_haarLp p).mono
      fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae hsum_ae, integral_finsetSum _ fun i _ ↦ (Integrable.of_bound
      (show Measurable (fun t ↦ J.haarFun t * (a i).haarFun t) from
        (measurable_haarFun _).mul (measurable_haarFun _)).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_haarFun_le_one _ t) (abs_haarFun_le_one _ t)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, DyadicIdx.integral_haarFun_mul_haarFun]

/-- Explicit Haar expansion of the orthogonal projection onto any distributional copy `j(L_p^{m,0})`
(`1 ≤ p < ∞`, `m ≥ 1`). -/
theorem orthogProjLp_distributionalEmbedding_eq_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m : ℕ} (hm : 1 ≤ m) {Y : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (j : DistributionalEmbedding p (lpFinZero p m) Y)
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    (isOrthogComplemented_lpFinZero p hp m |>.of_distributionalIso j.isoRange).orthogProjLp f =
      ∑ I : dyadicUpTo (m - 1),
        (I.1.measure⁻¹ *
          ∫ t, ((j (haarLpFinZero p hm I.1 I.2) : Y) :
            Lp ℝ p (volume : Measure unitInterval)) t * f t) •
          ((j (haarLpFinZero p hm I.1 I.2) : Y) : Lp ℝ p (volume : Measure unitInterval)) := by
  let hZj := (isOrthogComplemented_lpFinZero p hp m).of_distributionalIso j.isoRange
  let bLp : dyadicUpTo (m - 1) → Lp ℝ p (volume : Measure unitInterval) :=
    fun I ↦ (j (haarLpFinZero p hm I.1 I.2)).1
  have hb_bdd (I : dyadicUpTo (m - 1)) : ∀ᵐ t ∂volume, |(bLp I : unitInterval → ℝ) t| ≤ 1 :=
    ae_abs_le_one_of_distributional hm j I
  have hb_int (I K : dyadicUpTo (m - 1)) :
      ∫ t, (bLp I : unitInterval → ℝ) t * (bLp K : unitInterval → ℝ) t =
        if I = K then I.1.measure else 0 := by
    have heq : ∫ t, ((haarLpFinZero p hm I.1 I.2).1 : unitInterval → ℝ) t *
        ((haarLpFinZero p hm K.1 K.2).1 : unitInterval → ℝ) t =
        ∫ t, (bLp I : unitInterval → ℝ) t * (bLp K : unitInterval → ℝ) t :=
      integral_mul_eq_of_isDistributional (Y.subtype.comp j.toLinearMap) j.isDistributionalMap _ _
    rw [← heq, integral_congr_ae (by
      filter_upwards [I.1.coeFn_haarLp p, K.1.coeFn_haarLp p] with t h1 h2
      rw [coe_haarLpFinZero, coe_haarLpFinZero, h1, h2]), DyadicIdx.integral_haarFun_mul_haarFun]
    simp only [Subtype.ext_iff]
  have hb2_mem (I : dyadicUpTo (m - 1)) : MemLp (bLp I : unitInterval → ℝ) 2 volume :=
    MemLp.of_bound (Lp.aestronglyMeasurable _) 1 (hb_bdd I)
  let bL2 : dyadicUpTo (m - 1) → Lp ℝ 2 (volume : Measure unitInterval) :=
    fun I ↦ (hb2_mem I).toLp (bLp I : unitInterval → ℝ)
  have hbL2_inner (I K : dyadicUpTo (m - 1)) :
      ⟪bL2 I, bL2 K⟫_ℝ = if I = K then I.1.measure else 0 := by
    rw [L2.inner_def]; refine (integral_congr_ae ?_).trans (hb_int I K)
    filter_upwards [(hb2_mem I).coeFn_toLp, (hb2_mem K).coeFn_toLp] with t hI hK
    change (bL2 K : unitInterval → ℝ) t * (bL2 I : unitInterval → ℝ) t =
      (bLp I : unitInterval → ℝ) t * (bLp K : unitInterval → ℝ) t
    rw [hI, hK, mul_comm]
  let Q : Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval) :=
    ∑ I : dyadicUpTo (m - 1), (I.1.measure⁻¹ • innerSL ℝ (bL2 I)).smulRight (bL2 I)
  have hQ_apply (g : Lp ℝ 2 (volume : Measure unitInterval)) :
      Q g = ∑ I : dyadicUpTo (m - 1), (I.1.measure⁻¹ * ⟪bL2 I, g⟫_ℝ) • bL2 I := by
    simp [Q, mul_smul]
  have hQ_orth : IsOrthogProj Q := ⟨ContinuousLinearMap.ext fun g ↦ by
      rw [ContinuousLinearMap.comp_apply, hQ_apply, hQ_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      rw [inner_sum, Finset.sum_eq_single I (fun K _ hKI ↦ by
          rw [real_inner_smul_right, hbL2_inner I K, ite_eq_right hKI.symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ I) h), real_inner_smul_right, hbL2_inner I I,
        ite_eq_left rfl]; congr 1
      rw [mul_right_comm, inv_mul_cancel₀ I.1.measure_pos.ne', one_mul],
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun g₁ g₂ ↦ by
      change ⟪Q g₁, g₂⟫_ℝ = ⟪g₁, Q g₂⟫_ℝ
      simp only [hQ_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun I _ ↦ by
        rw [real_inner_comm (bL2 I) g₁, real_inner_comm g₂ (bL2 I)]; ring⟩
  let Ej : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] Lp ℝ p (volume : Measure unitInterval) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∑ I : dyadicUpTo (m - 1),
          (I.1.measure⁻¹ * ∫ t, (bLp I : unitInterval → ℝ) t * g t) • bLp I
        map_add' := fun g₁ g₂ ↦ by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← add_smul, ← mul_add, ← integral_add
            (bdd_mul_integrable_and_abs_le (Lp.aestronglyMeasurable _) (hb_bdd I) g₁).1
            (bdd_mul_integrable_and_abs_le (Lp.aestronglyMeasurable _) (hb_bdd I) g₂).1]
          congr 2; exact integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun t ht ↦ by
            simp only [ht, Pi.add_apply, mul_add])
        map_smul' := fun c g ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [smul_smul]; congr 1; rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
          exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun t ht ↦ by
            dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul]; ring) }
      (∑ I : dyadicUpTo (m - 1), I.1.measure⁻¹ * ‖bLp I‖) fun g ↦ (norm_sum_le _ _).trans <| by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 I.1.measure_pos)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (bdd_mul_integrable_and_abs_le (Lp.aestronglyMeasurable _) (hb_bdd I) g).2
          (inv_nonneg.2 I.1.measure_pos.le)) (norm_nonneg (bLp I))).trans_eq
          (mul_right_comm _ _ _)
  have hEj_agree (g : Lp ℝ 2 (volume : Measure unitInterval))
      (hg : MemLp (g : unitInterval → ℝ) p volume) :
      ((Ej (hg.toLp g) : Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
        (Q g : unitInterval → ℝ) := by
    have hcoeff (I : dyadicUpTo (m - 1)) :
        ∫ t, (bLp I : unitInterval → ℝ) t * (hg.toLp g : unitInterval → ℝ) t = ⟪bL2 I, g⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, (hb2_mem I).coeFn_toLp] with t htg htI
      change (bLp I : unitInterval → ℝ) t * (hg.toLp g : unitInterval → ℝ) t =
        (g : unitInterval → ℝ) t * (bL2 I : unitInterval → ℝ) t; rw [htg, htI, mul_comm]
    change ((∑ I : dyadicUpTo (m - 1), (I.1.measure⁻¹ *
        ∫ t, (bLp I : unitInterval → ℝ) t * (hg.toLp g : unitInterval → ℝ) t) • bLp I :
      Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume] _
    rw [hQ_apply]; simp_rw [hcoeff]
    exact (coeFn_finsetSum_smul Finset.univ (fun I ↦ I.1.measure⁻¹ * ⟪bL2 I, g⟫_ℝ) bLp
      fun _ ↦ EventuallyEq.rfl).trans (coeFn_finsetSum_smul Finset.univ
        (fun I ↦ I.1.measure⁻¹ * ⟪bL2 I, g⟫_ℝ) bL2 fun I ↦ (hb2_mem I).coeFn_toLp).symm
  let D : ℝ := max ‖Ej‖ 1; have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQ_bdd : IsLpBoundedOrthogProj p D Q := ⟨hQ_orth, hD_pos, fun g hg ↦ by
    rw [eLpNorm_congr_ae (hEj_agree g hg).symm,
      show eLpNorm (Ej (hg.toLp g) : unitInterval → ℝ) p volume = ENNReal.ofReal ‖Ej (hg.toLp g)‖
        by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)],
      show eLpNorm (g : unitInterval → ℝ) p volume = ENNReal.ofReal ‖hg.toLp g‖ by
        rw [Lp.norm_toLp, ENNReal.ofReal_toReal hg.eLpNorm_ne_top], ← ENNReal.ofReal_mul hD_pos.le]
    exact ENNReal.ofReal_le_ofReal ((Ej.le_opNorm (hg.toLp g)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))⟩
  have hExt : hQ_bdd.extendLp hp = Ej :=
    (ContinuousLinearMap.strongTypeExtension_unique_of_ae Q ⟨D, hD_pos.le⟩ hQ_bdd.strongTypeBound
      hp Ej hEj_agree).symm
  have hrange : LinearMap.range Ej.toLinearMap = j.range := by
    ext y; rw [LinearMap.mem_range, j.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩; exact j.range.sum_mem fun I _ ↦
        j.range.smul_mem _ (j.mem_range.mpr ⟨haarLpFinZero p hm I.1 I.2, rfl⟩)
    · rintro ⟨x, rfl⟩; refine ⟨(j x).1, ?_⟩; let b := haarFinZeroBasis p hp hm
      have hjx : (j x).1 = ∑ I : dyadicUpTo (m - 1), b.repr x I • bLp I := by
        have hx : x = ∑ I : dyadicUpTo (m - 1), b.repr x I • haarLpFinZero p hm I.1 I.2 :=
          (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun I _ ↦ by rw [haarFinZeroBasis_apply])
        conv_lhs => rw [hx, map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, SetLike.val_smul]
      have hint_sum (I : dyadicUpTo (m - 1)) :
          ∫ t, (bLp I : unitInterval → ℝ) t * ((j x).1 : unitInterval → ℝ) t =
            ∑ K : dyadicUpTo (m - 1), b.repr x K * (if I = K then I.1.measure else 0) := by
        have hae : (fun t ↦ (bLp I : unitInterval → ℝ) t * ((j x).1 : unitInterval → ℝ) t)
            =ᵐ[volume] fun t ↦ ∑ K, b.repr x K * ((bLp I : unitInterval → ℝ) t *
              (bLp K : unitInterval → ℝ) t) :=
          (hjx ▸ coeFn_finsetSum_smul Finset.univ (b.repr x) bLp fun _ ↦ EventuallyEq.rfl).mono
            fun t ht ↦ by
              dsimp only at ht ⊢; rw [ht, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [integral_congr_ae hae, integral_finsetSum _ fun K _ ↦
          (bdd_mul_integrable_and_abs_le
            (Lp.aestronglyMeasurable _) (hb_bdd I) (bLp K)).1.const_mul _]
        exact Finset.sum_congr rfl fun K _ ↦ by rw [integral_const_mul, hb_int I K]
      change ∑ I : dyadicUpTo (m - 1), (I.1.measure⁻¹ *
          ∫ t, (bLp I : unitInterval → ℝ) t * ((j x).1 : unitInterval → ℝ) t) • bLp I = (j x).1
      conv_rhs => rw [hjx]
      refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      rw [hint_sum I, Finset.sum_eq_single I (fun K _ hKI ↦ by
          rw [ite_eq_right hKI.symm, mul_zero]) (fun h ↦ absurd (Finset.mem_univ I) h),
        ite_eq_left rfl, mul_left_comm, inv_mul_cancel₀ I.1.measure_pos.ne', mul_one]
  rw [← hExt] at hrange; rw [hZj.orthogProjLp_eq_extendLp hQ_bdd hrange, hExt]; rfl

/-- On `lpMeanZero p volume` (hence on `lpFinZero p M`), the orthogonal projection onto any
distributional copy of `lpFinZero p m` (`1 ≤ p < ∞`) has norm at most `‖f‖`. -/
theorem norm_orthogProjLp_le_of_mem_lpMeanZero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : ℕ) {Y : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (j : DistributionalEmbedding p (lpFinZero p m) Y)
    {f : Lp ℝ p (volume : Measure unitInterval)} (hf : f ∈ lpMeanZero p volume) :
    ‖(isOrthogComplemented_lpFinZero p hp m |>.of_distributionalIso j.isoRange).orthogProjLp f‖ ≤
      ‖f‖ := by
  let hFin0 := isOrthogComplemented_lpFinZero p hp m
  let hZj := hFin0.of_distributionalIso j.isoRange
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : j.range = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
      obtain ⟨x, rfl⟩ := j.mem_range.1 hy
      have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 (lpFinZero_zero p ▸ x.2))
      rw [hx0, map_zero, ZeroMemClass.coe_zero, Submodule.mem_bot]
    have h0 : hZj.orthogProjLp f = 0 := (Submodule.mem_bot ℝ).1 (hbot ▸ hZj.orthogProjLp_mem f)
    rw [h0, norm_zero]; exact norm_nonneg _
  obtain ⟨B, B', hXle, _, jp, _, hjp_id, _, hjp_ext, _⟩ :=
    exists_distributional_extension_sigma hp j.isoRange
  let EpB' : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] Lp ℝ p (volume : Measure unitInterval) :=
    condExpLpCLM ℝ p B'.1 (volume : Measure unitInterval)
  let fB' : lpMeas ℝ ℝ B'.1 p volume :=
    ⟨EpB' f, mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_condExpLpCLM f)⟩
  let g := jp.symm fB'
  have hg_zero : g.1 ∈ lpZero p := by
    rw [mem_lpZero, (hjp_id g).integral_eq, jp.apply_symm_apply fB',
      integral_congr_ae (coeFn_condExpLpCLM f), integral_condExp B'.2]; exact mem_lpMeanZero.mp hf
  let jid := DistributionalEmbedding.id p (lpFinZero p m)
  have hFin0_eq : hFin0.orthogProjLp = (hFin0.of_distributionalIso jid.isoRange).orthogProjLp := by
    have hjid_range : jid.range = lpFinZero p m := by
      ext y; simp only [DistributionalEmbedding.mem_range, jid, DistributionalEmbedding.id_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    have h0 : IsOrthogComplemented p 2 jid.range := hjid_range.symm ▸ hFin0
    rw [hFin0.orthogProjLp_eq_extendLp h0.isLpBoundedOrthogProj_orthogProjL2
      (by rw [← h0.orthogProjLp_def, h0.range_orthogProjLp, hjid_range]), ← h0.orthogProjLp_def]
  have hfin0_sum : (⟨hFin0.orthogProjLp g.1, hXle (hFin0.orthogProjLp_mem g.1)⟩ :
        lpMeas ℝ ℝ B.1 p volume) =
      ∑ I : dyadicUpTo (m - 1), (I.1.measure⁻¹ * ∫ t, ((haarLpFinZero p hm I.1 I.2 :
          lpFinZero p m) : Lp ℝ p (volume : Measure unitInterval)) t * (g.1 : unitInterval → ℝ) t) •
        ⟨(haarLpFinZero p hm I.1 I.2).1, hXle (haarLpFinZero p hm I.1 I.2).2⟩ := by
    ext1; dsimp only
    rw [Submodule.coe_sum, hFin0_eq, orthogProjLp_distributionalEmbedding_eq_sum hp hm jid g.1]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [SetLike.val_smul]; rfl
  have hproj_eq : hZj.orthogProjLp f =
      (jp ⟨hFin0.orthogProjLp g.1, hXle (hFin0.orthogProjLp_mem g.1)⟩).1 := by
    rw [orthogProjLp_distributionalEmbedding_eq_sum hp hm j f, hfin0_sum, map_sum,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [map_smul, SetLike.val_smul]
    have hI_ext : (jp ⟨(haarLpFinZero p hm I.1 I.2).1, hXle (haarLpFinZero p hm I.1 I.2).2⟩).1 =
        (j (haarLpFinZero p hm I.1 I.2)).1 := by simpa using hjp_ext (haarLpFinZero p hm I.1 I.2)
    rw [hI_ext]; congr 2
    have hprod : ∫ t, ((haarLpFinZero p hm I.1 I.2).1 : unitInterval → ℝ) t *
          (g.1 : unitInterval → ℝ) t =
        ∫ t, ((j (haarLpFinZero p hm I.1 I.2)).1 : unitInterval → ℝ) t *
          (EpB' f : unitInterval → ℝ) t := by
      have h0 := integral_mul_eq_of_isDistributional
        ((lpMeas ℝ ℝ B'.1 p volume).subtype.comp jp.toLinearMap) hjp_id
        ⟨(haarLpFinZero p hm I.1 I.2).1, hXle (haarLpFinZero p hm I.1 I.2).2⟩ g
      change _ = ∫ t, ((jp ⟨(haarLpFinZero p hm I.1 I.2).1,
        hXle (haarLpFinZero p hm I.1 I.2).2⟩).1 : unitInterval → ℝ) t *
        ((jp g).1 : unitInterval → ℝ) t at h0
      rwa [hI_ext, show jp g = fB' from jp.apply_symm_apply fB'] at h0
    have hb_meas : AEStronglyMeasurable[B'.1]
        ((j (haarLpFinZero p hm I.1 I.2)).1 : unitInterval → ℝ) volume :=
      (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
        (hI_ext ▸ (jp ⟨(haarLpFinZero p hm I.1 I.2).1, hXle (haarLpFinZero p hm I.1 I.2).2⟩).2)
    have hpull := condExp_mul_of_aestronglyMeasurable_left hb_meas (bdd_mul_integrable_and_abs_le
      (hb_meas.mono B'.2) (ae_abs_le_one_of_distributional hm j I) f).1
      ((Lp.memLp f).integrable Fact.out)
    have hEp_int : ∫ t, ((j (haarLpFinZero p hm I.1 I.2)).1 : unitInterval → ℝ) t *
          (EpB' f : unitInterval → ℝ) t =
        ∫ t, ((j (haarLpFinZero p hm I.1 I.2)).1 : unitInterval → ℝ) t *
          (f : unitInterval → ℝ) t := by
      refine (integral_congr_ae ?_).trans (integral_condExp B'.2)
      filter_upwards [hpull,
        coeFn_condExpLpCLM (𝕜 := ℝ) (p := p) (m := B'.1) (μ := volume) f] with t h1 h2
      rw [h2]; exact h1.symm
    exact (hprod.trans hEp_int).symm
  rw [hproj_eq]; change ‖jp ⟨hFin0.orthogProjLp g.1, hXle (hFin0.orthogProjLp_mem g.1)⟩‖ ≤ ‖f‖
  rw [jp.norm_map]; obtain ⟨hY', hY'_proj⟩ := isOrthogComplemented_lpFinZero_aux p hp m
  change ‖hFin0.orthogProjLp g.1‖ ≤ ‖f‖
  rw [hFin0.orthogProjLp_eq_of_eq hY', hY'_proj, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply,
    show condExpLpCLM ℝ p ⊥ volume (dyadicProj ℝ p (2 ^ m) g.1) = 0 from Lp.ext (by
      filter_upwards [coeFn_condExpLpCLM (𝕜 := ℝ) (dyadicProj ℝ p (2 ^ m) g.1),
        Lp.coeFn_zero ℝ p (volume : Measure unitInterval)] with t ht1 ht2
      rw [ht1, condExp_bot,
        (mem_lpZero p).mp (dyadicProj_mem_lpZero p Nat.one_le_two_pow hg_zero), ht2]; rfl),
    sub_zero]
  exact (((dyadicProj ℝ p (2 ^ m)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (norm_dyadicProj_le ℝ p (2 ^ m)) (norm_nonneg _))).trans (by
      rw [one_mul]; change ‖jp.symm fB'‖ ≤ ‖f‖; rw [jp.symm.norm_map fB']
      exact (EpB'.le_opNorm f).trans ((mul_le_mul_of_nonneg_right
        (norm_condExpLpCLM_le : ‖EpB'‖ ≤ 1) (norm_nonneg f)).trans_eq (one_mul _)))

/-- Almost-everywhere pointwise expansion of a finite linear combination of Haar functions in
`L_p^{m,0}` on `[0, 1]`. -/
theorem coeFn_sum_haarLpFinZero {p : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m) (w : DyadicIdx → ℝ) :
    (((∑ I : dyadicUpTo (m - 1), w I.1 • haarLpFinZero p hm I.1 I.2 : lpFinZero p m) :
        Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ ∑ k ∈ Finset.range (2 ^ m),
        if hk : 0 < k then w (DyadicIdx.ofBreadthFirst k hk) *
          TauCeti.unitInterval.haarFun k t else 0 := by
  rw [show (∑ I : dyadicUpTo (m - 1), w I.1 • haarLpFinZero p hm I.1 I.2 : lpFinZero p m).1 =
        ∑ I : dyadicUpTo (m - 1), w I.1 • I.1.haarLp p by
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [SetLike.val_smul, coe_haarLpFinZero]]
  refine (coeFn_finsetSum_smul Finset.univ (fun I : dyadicUpTo (m - 1) ↦ w I.1)
    (fun I ↦ I.1.haarLp p) fun I ↦ I.1.coeFn_haarLp p).trans (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (Nat.two_pow_pos m)),
    show (Finset.range (2 ^ m)).erase 0 = Finset.Ico 1 (2 ^ m) by
      ext k; simp [Finset.mem_Ico]; omega, dite_eq_right (lt_irrefl 0), add_zero]
  exact Finset.sum_bij (fun I _ ↦ I.1.toBreadthFirst)
    (fun I _ ↦ Finset.mem_Ico.mpr ⟨I.1.one_le_toBreadthFirst, by
      have hlt := mem_dyadicUpTo_iff_toBreadthFirst_lt.1 I.2; rwa [Nat.sub_add_cancel hm] at hlt⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (DyadicIdx.toBreadthFirst_injective h))
    (fun k hk ↦ let hk1 := (Finset.mem_Ico.mp hk).1
      ⟨⟨DyadicIdx.ofBreadthFirst k hk1, by
        rw [mem_dyadicUpTo_iff_toBreadthFirst_lt, DyadicIdx.toBreadthFirst_ofBreadthFirst,
          Nat.sub_add_cancel hm]; exact (Finset.mem_Ico.mp hk).2⟩, Finset.mem_univ _,
        DyadicIdx.toBreadthFirst_ofBreadthFirst k hk1⟩)
    (fun I _ ↦ by rw [dite_eq_left (by have := I.1.one_le_toBreadthFirst; omega),
      DyadicIdx.ofBreadthFirst_toBreadthFirst, DyadicIdx.haarFun_def])

/-- **Paley–Burkholder diagonal multiplier bound on `L_p^{m,0}`**: if `S : L_p^{m,0} → L_p^{m,0}`
acts diagonally on `{h_I : I ∈ 𝒟_{m-1}}` with multipliers `|c_I| ≤ δ`, then
`‖S‖ ≤ (p^* - 1) * δ`. -/
theorem opNorm_diag_le_burkholder_of_lpFinZero {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {m : ℕ} (hm : 1 ≤ m)
    (S : lpFinZero (ENNReal.ofReal p) m →L[ℝ] lpFinZero (ENNReal.ofReal p) m)
    (c : DyadicIdx → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hc : ∀ I ∈ dyadicUpTo (m - 1), |c I| ≤ δ)
    (hS : ∀ (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)),
      S (haarLpFinZero (ENNReal.ofReal p) hm I hI) =
        c I • haarLpFinZero (ENNReal.ofReal p) hm I hI) :
    ‖S‖ ≤ (burkholderPStar p - 1) * δ := by
  let pE : ℝ≥0∞ := ENNReal.ofReal p; have hp_ne : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hconst_nn : 0 ≤ (burkholderPStar p - 1) * δ :=
    mul_nonneg (by linarith [one_le_burkholderPStar_sub_one hp]) hδ
  refine ContinuousLinearMap.opNorm_le_bound S hconst_nn fun f ↦ ?_
  let b := haarFinZeroBasis pE hp_ne hm
  let a : DyadicIdx → ℝ := fun I ↦ if hI : I ∈ dyadicUpTo (m - 1) then b.repr f ⟨I, hI⟩ else 0
  have hf_sum : f = ∑ I : dyadicUpTo (m - 1), a I.1 • haarLpFinZero pE hm I.1 I.2 :=
    (b.sum_repr f).symm.trans (Finset.sum_congr rfl fun I _ ↦ by
      rw [haarFinZeroBasis_apply]; simp only [a, dite_eq_left I.2])
  have hSf_sum : S f = ∑ I : dyadicUpTo (m - 1), (c I.1 * a I.1) • haarLpFinZero pE hm I.1 I.2 :=
    by conv_lhs => rw [hf_sum, map_sum]
       exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, hS I.1 I.2, smul_smul, mul_comm]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace unitInterval) :=
    ⟨fun k ↦ dyadicFiltration (k + 1), fun _ _ h ↦ dyadicFiltration.mono (by omega),
      fun k ↦ dyadicFiltration.le (k + 1)⟩
  let d : ℕ → unitInterval → ℝ := fun k t ↦
    if hk : 0 < k then a (DyadicIdx.ofBreadthFirst k hk) * TauCeti.unitInterval.haarFun k t else 0
  have hd_eq {k : ℕ} (hk : 0 < k) : d k =
      a (DyadicIdx.ofBreadthFirst k hk) • TauCeti.unitInterval.haarFun k :=
    funext fun _ ↦ dite_eq_left hk
  let v : ℕ → ℝ := fun k ↦ if hk : 0 < k then c (DyadicIdx.ofBreadthFirst k hk) else 0
  have hd_meas (k : ℕ) (_ : k < 2 ^ m) : StronglyMeasurable[ℱ k] (d k) := by
    by_cases hk : 0 < k
    · rw [hd_eq hk]; exact ((measurable_haarFun_dyadicFiltration k).const_smul _).stronglyMeasurable
    · rw [show d k = 0 from funext fun _ ↦ dite_eq_right hk]; exact stronglyMeasurable_zero
  have hd_lp (k : ℕ) (_ : k < 2 ^ m) : MemLp (d k) pE volume := by
    by_cases hk : 0 < k
    · rw [hd_eq hk]; exact (memLp_haarFun pE k).const_smul _
    · rw [show d k = 0 from funext fun _ ↦ dite_eq_right hk]; exact MemLp.zero
  have hd_diff (k : ℕ) (hk : 0 < k) (_ : k < 2 ^ m) : volume[d k | ℱ (k - 1)] =ᵐ[volume] 0 := by
    rw [hd_eq hk, show ℱ (k - 1) = dyadicFiltration k by
      change dyadicFiltration ((k - 1) + 1) = _; rw [Nat.sub_add_cancel hk]]
    filter_upwards [condExp_smul (μ := (volume : Measure unitInterval))
      (a (DyadicIdx.ofBreadthFirst k hk)) (TauCeti.unitInterval.haarFun k) (dyadicFiltration k),
      condExp_haarFun hk] with t h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hv_bdd (k : ℕ) (hkN : k < 2 ^ m) : |v k| ≤ δ := by
    by_cases hk : 0 < k
    · simpa only [v, dite_eq_left hk] using hc _ (by
        rw [mem_dyadicUpTo_iff_toBreadthFirst_lt, DyadicIdx.toBreadthFirst_ofBreadthFirst,
          Nat.sub_add_cancel hm]; exact hkN)
    · simpa only [v, dite_eq_right hk, abs_zero] using hδ
  have hsum_f := hf_sum ▸ coeFn_sum_haarLpFinZero hm a
  have hsum_Sf : ((S f).1 : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ ∑ k ∈ Finset.range (2 ^ m), v k * d k t :=
    (hSf_sum ▸ coeFn_sum_haarLpFinZero hm fun I ↦ c I * a I).trans (ae_of_all _ fun t ↦
      Finset.sum_congr rfl fun k _ ↦ by by_cases hk : 0 < k <;> simp [v, d, hk, mul_assoc])
  change ‖(S f).1‖ ≤ (burkholderPStar p - 1) * δ * ‖f.1‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsum_Sf, eLpNorm_congr_ae hsum_f]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [← eLpNorm_congr_ae hsum_f]; exact (Lp.memLp f.1).eLpNorm_ne_top))
    (eLpNorm_sum_mul_le_burkholder (μ := (volume : Measure unitInterval))
      (ℱ := ℱ) hp hδ hd_meas hd_lp hd_diff hv_bdd)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn] at htr

/-! ### Part 2: Finite subset averages `𝒜(𝒟(T))` -/

/-- The collection `𝒜(𝒟(T))` of arithmetic means over finite nonempty subcollections of
`𝒟_{M-1}` of the diagonal entries of `T : L_p^{M,0} → L_p^{M,0}`. -/
def diagEntryAvgFin {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℕ} (hM : 1 ≤ M)
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) : Set ℝ :=
  {r : ℝ | ∃ s : Finset DyadicIdx, s.Nonempty ∧ s ⊆ dyadicUpTo (M - 1) ∧
    r = (s.card : ℝ)⁻¹ * ∑ J ∈ s, haarDiagEntryFinTotal hM T J}

theorem mem_diagEntryAvgFin_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℕ} (hM : 1 ≤ M)
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) {r : ℝ} :
    r ∈ diagEntryAvgFin hM T ↔ ∃ s : Finset DyadicIdx, s.Nonempty ∧ s ⊆ dyadicUpTo (M - 1) ∧
      r = (s.card : ℝ)⁻¹ * ∑ J ∈ s, haarDiagEntryFinTotal hM T J := Iff.rfl

theorem diagEntryAvgFin_subset_convexHull {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℕ} (hM : 1 ≤ M)
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) :
    diagEntryAvgFin hM T ⊆
      convexHull ℝ (Set.range fun J : dyadicUpTo (M - 1) ↦ haarDiagEntryFin p hM T J.1 J.2) := by
  rintro r ⟨s, hsne, hs_sub, rfl⟩
  rw [show ((s.card : ℝ)⁻¹ * ∑ J ∈ s, haarDiagEntryFinTotal hM T J) =
      s.centerMass (fun _ ↦ (1 : ℝ)) (haarDiagEntryFinTotal hM T) by simp [Finset.centerMass]]
  exact Finset.centerMass_mem_convexHull s (fun _ _ ↦ zero_le_one)
    (by simp [hsne.card_pos]) fun J hJs ↦
      ⟨⟨J, hs_sub hJs⟩, (haarDiagEntryFinTotal_eq hM T (hs_sub hJs)).symm⟩

/-! ### Part 3: Counterexample demonstrating the necessity of `m ≤ M` -/

/-- For `m = 2, M = 1, Γ = 1, ε = 1000, p = 2`, all explicit hypotheses of Theorem
`\label{memonomeno theorem}` in `arXiv:2401.09583` hold (under both `Real.logb 2` and `Real.log`),
yet `T = 0` is not an orthogonal factor of `lam₀ • id` on `L_2^{2,0}` with error `(2^* - 1) * ε`
because `dim L_2^{2,0} = 3 > 1 = dim L_2^{1,0}` forbids any injective distributional embedding. -/
theorem memonomeno_counterexample :
    let m : ℕ := 2; let M : ℕ := 1; let Γ : ℝ := 1; let ε : ℝ := 1000; let p : ℝ := 2
    let instFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let T : lpFinZero (ENNReal.ofReal p) M →L[ℝ] lpFinZero (ENNReal.ofReal p) M := 0
    (1 < p ∧ 1 ≤ m ∧ 1 ≤ M ∧ 0 < Γ ∧ 0 < ε ∧
      (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.logb 2 m + 2 * Real.logb 2 (Γ / ε) < M ∧
      (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.log m + 2 * Real.log (Γ / ε) < M ∧
      IsHaarDiagonalFin (ENNReal.ofReal p) (by norm_num : 1 ≤ M) T ∧ ‖T‖ ≤ Γ) ∧
      ∀ lam₀ : ℝ, ¬ IsOrthogFactorWithError
        (isOrthogComplemented_lpFinZero (ENNReal.ofReal p) ENNReal.ofReal_ne_top m)
        ((burkholderPStar p - 1) * ε) T
        (lam₀ • ContinuousLinearMap.id ℝ (lpFinZero (ENNReal.ofReal p) m)) := by
  intro m M Γ ε p instFact T; have hlogb_1000 : (9 : ℝ) < Real.logb 2 1000 :=
    (Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)).2 (by norm_num)
  have hlogb_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hlog_2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith [Real.exp_one_gt_d9])
  have hlog_1000 : (6 : ℝ) < Real.log 1000 := (Real.lt_log_iff_exp_lt (by norm_num)).2 <| by
    have : Real.exp 6 < (3 : ℝ) ^ 6 :=
      (by rw [← Real.exp_nat_mul 1 6]; norm_num : Real.exp 6 = Real.exp 1 ^ 6) ▸
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp only [m, M, Γ, ε, Nat.cast_ofNat, one_div, Real.logb_inv, hlogb_2]; linarith,
      by simp only [m, M, Γ, ε, Nat.cast_ofNat, one_div, Real.log_inv]; linarith,
      fun I _ ↦ ⟨0, by simp [T]⟩, by norm_num [T, Γ]⟩, fun lam₀ ⟨j, _⟩ ↦ ?_⟩
  have : Module.Finite ℝ (lpFinZero (ENNReal.ofReal p) M) := by
    rw [lpFinZero_of_ne_zero _ (by norm_num : M ≠ 0)]
    exact Module.Finite.span_of_finite ℝ ((Finset.finite_toSet _).image _)
  have hfin := LinearMap.finrank_le_finrank_of_injective (R := ℝ) (f := j.toLinearMap) j.injective
  change Module.finrank ℝ (lpFinZero (ENNReal.ofReal p) 2) ≤
    Module.finrank ℝ (lpFinZero (ENNReal.ofReal p) 1) at hfin
  rw [finrank_lpFinZero _ ENNReal.ofReal_ne_top 2,
    finrank_lpFinZero _ ENNReal.ofReal_ne_top 1] at hfin; norm_num at hfin

end Papers.arxiv_2401_09583.BRS
