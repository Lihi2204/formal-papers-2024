module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.LorentzianCausality
public import Papers.arxiv_2407_07379.Defs
public import Papers.arxiv_2407_07379.FirstProblem
public import Papers.arxiv_2407_07379.SecondExtremals
public import Papers.arxiv_2407_07379.SecondReachability

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Arc-Length Reparametrization, PMP Scaling, Causality Bridges, and Non-Vacuity Witnesses

Complementary results for Sections 1–3 of Galyaev–Sachkov, `arXiv:2407.07379`, under standard Lean
axioms: PMP scaling (`ν < 0` to `ν = -1`), Lorentzian arc-length reparametrization (both for smooth
everywhere-timelike curves and for general Lipschitz curves with a.e. future-timelike velocity),
causality bridges, and non-vacuity witnesses.

## Formalization Notes

* Section 1, line 87 (`arXiv:2407.07379`): defines a timelike curve as a Lipschitz curve with
  timelike velocity almost everywhere and asserts that any future-directed timelike curve can be
  parametrized by Lorentzian arc length (`g(γ', γ') = -1`), analogously to Riemannian geometry.
  Any Lipschitz curve on `[a, b]` (`a < b`) with future-directed timelike velocity almost
  everywhere admits a strictly monotone, continuous arc-length reparametrization `γ₀ = γ ∘ φ`
  satisfying `g(γ₀', γ₀') = -1` a.e. and `lorentzianLength g γ₀ L = L`
  (`exists_lorentzianArcLength_reparam_ae`), and `γ₀` remains Lipschitz under a uniform positive
  Lorentzian speed lower bound (`exists_lorentzianArcLength_reparam_of_speed_ge`, specialized to
  smooth curves in `exists_lorentzianArcLength_reparam`), whereas without a uniform positive speed
  bound `γ₀` need not remain Lipschitz (`not_lipschitz_lorentzianArcLength_reparam_witness`).
-/
public section
noncomputable section
namespace Papers.arxiv_2407_07379

open Bundle Filter Heisenberg MeasureTheory PaperLib Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Pontryagin Maximum Principle Scaling Reduction (`ν < 0` to `ν = -1`) -/
private lemma isGreatest_smul_iff {U : Set (ℝ × ℝ × ℝ)} {f g : (ℝ × ℝ × ℝ) → ℝ}
    {c : ℝ} (hc : 0 < c) (hfg : ∀ u, f u = c * g u) {u₀ : ℝ × ℝ × ℝ} (hu₀ : u₀ ∈ U) :
    IsGreatest (f '' U) (f u₀) ↔ IsGreatest (g '' U) (g u₀) := by
  refine ⟨fun ⟨_, hm⟩ ↦ ⟨⟨u₀, hu₀, rfl⟩, ?_⟩, fun ⟨_, hm⟩ ↦ ⟨⟨u₀, hu₀, rfl⟩, ?_⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; have hle := hm ⟨u, hu, rfl⟩
    rw [hfg u, hfg u₀] at hle; exact le_of_mul_le_mul_left hle hc
  · rintro _ ⟨u, hu, rfl⟩; rw [hfg u, hfg u₀]
    exact mul_le_mul_of_nonneg_left (hm ⟨u, hu, rfl⟩) hc.le

/-- Scaling identity reducing `pontryagin1 ν h u` for `ν < 0` to `(-ν) * pontryagin1Norm ...`. -/
theorem pontryagin1_neg_eq_mul_norm {ν : ℝ} (hν : ν < 0) (h u : ℝ × ℝ × ℝ) :
    pontryagin1 ν h u = (-ν) * pontryagin1Norm ((-ν)⁻¹ • h) u := by
  have hne : -ν ≠ 0 := (neg_pos.mpr hν).ne'
  rw [pontryagin1_def, pontryagin1Norm_eq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination u.1 * (mul_inv_cancel_left₀ hne h.1).symm +
    u.2.1 * (mul_inv_cancel_left₀ hne h.2.1).symm + u.2.2 * (mul_inv_cancel_left₀ hne h.2.2).symm

/-- Equivalence of PMP maximization over `controlSet1` for `ν < 0` and `ν = -1`. -/
theorem isGreatest_pontryagin1_neg_iff {ν : ℝ} (hν : ν < 0) (h u₀ : ℝ × ℝ × ℝ)
    (hu₀ : u₀ ∈ controlSet1) :
    IsGreatest ((pontryagin1 ν h) '' controlSet1) (pontryagin1 ν h u₀) ↔
      IsGreatest ((pontryagin1Norm ((-ν)⁻¹ • h)) '' controlSet1)
        (pontryagin1Norm ((-ν)⁻¹ • h) u₀) :=
  isGreatest_smul_iff (neg_pos.mpr hν) (pontryagin1_neg_eq_mul_norm hν h) hu₀

/-- Linearity of `leftInvHam1 q` under scalar multiplication `c • p`. -/
theorem leftInvHam1_smul (c : ℝ) (q p : ℝ × ℝ × ℝ) :
    leftInvHam1 q (c • p) = c • leftInvHam1 q p := by
  rw [← leftInvHam1Equiv_apply, ← leftInvHam1Equiv_apply]
  exact (leftInvHam1Equiv q).map_smul c p

/-- Scaling identity reducing `pontryagin2 ν h u` for `ν < 0` to `(-ν) * pontryagin2Norm ...`. -/
theorem pontryagin2_neg_eq_mul_norm {ν : ℝ} (hν : ν < 0) (h u : ℝ × ℝ × ℝ) :
    pontryagin2 ν h u = (-ν) * pontryagin2Norm ((-ν)⁻¹ • h) u := by
  have hne : -ν ≠ 0 := (neg_pos.mpr hν).ne'
  rw [pontryagin2_def, pontryagin2Norm_eq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination u.1 * (mul_inv_cancel_left₀ hne h.1).symm +
    u.2.1 * (mul_inv_cancel_left₀ hne h.2.1).symm + u.2.2 * (mul_inv_cancel_left₀ hne h.2.2).symm

/-- Equivalence of PMP maximization over `controlSet2` for `ν < 0` and `ν = -1`. -/
theorem isGreatest_pontryagin2_neg_iff {ν : ℝ} (hν : ν < 0) (h u₀ : ℝ × ℝ × ℝ)
    (hu₀ : u₀ ∈ controlSet2) :
    IsGreatest ((pontryagin2 ν h) '' controlSet2) (pontryagin2 ν h u₀) ↔
      IsGreatest ((pontryagin2Norm ((-ν)⁻¹ • h)) '' controlSet2)
        (pontryagin2Norm ((-ν)⁻¹ • h) u₀) :=
  isGreatest_smul_iff (neg_pos.mpr hν) (pontryagin2_neg_eq_mul_norm hν h) hu₀

/-- Linearity of `leftInvHam2 q` under scalar multiplication `c • p`. -/
theorem leftInvHam2_smul (c : ℝ) (q p : ℝ × ℝ × ℝ) :
    leftInvHam2 q (c • p) = c • leftInvHam2 q p := by ext <;> simp [leftInvHam2_def] <;> ring

/-! ### 2. Lorentzian Arc-Length Reparametrization -/
private lemma trivializationAt_prod3_symm' (p₀ p u : ℝ × ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).symm p u = u := by
  have h := (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).symm_apply_apply_mk
    (by simp : p ∈ (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).baseSet)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)
  rwa [trivializationAt_model_space_apply] at h
private lemma continuous_inCoordinates_self'
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ g.inCoordinates p p) :=
  continuous_iff_continuousAt.mpr fun p₀ ↦
    (continuousAt_tangentBilinFormInCoordinates (g.contMDiff.continuous.continuousAt
      (x := p₀))).congr (Filter.Eventually.of_forall fun p ↦ ContinuousLinearMap.ext fun v ↦
        ContinuousLinearMap.ext fun w ↦ by
          change tangentBilinFormInCoordinates p₀ p (g p) v w = g.inCoordinates p p v w
          rw [tangentBilinFormInCoordinates_apply p₀ (by simp), g.inCoordinates_apply p (by simp),
            trivializationAt_prod3_symm', trivializationAt_prod3_symm',
            trivializationAt_prod3_symm', trivializationAt_prod3_symm'])
private lemma inCoordinates_self_apply'
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
    (p v w : ℝ × ℝ × ℝ) : g.inCoordinates p p v w = g p v w := by
  rw [g.inCoordinates_apply p (by simp), trivializationAt_prod3_symm', trivializationAt_prod3_symm']
private lemma metric_curveVelocity_eq
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    g (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) =
      g (γ t) (deriv γ t) (deriv γ t) :=
  congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) ↦ g (γ t) u u)
    (curveVelocity_eq_deriv : curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t =
      (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)))
private lemma isFutureCausalVector_timeOrientation1_mem {p : ℝ × ℝ × ℝ}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} (hv : IsFutureCausalVector timeOrientation1 p v) :
    (frameEquiv12 p).symm v ∈ controlSet1 := by
  rcases (isFutureCausalVector_iff timeOrientation1 p v).mp hv with ⟨h1, h2⟩
  rw [lorentzMetric1_apply, lorentzBilin1_self, lorentzQuad1_def] at h1
  rw [lorentzMetric1_apply, timeOrientation1_apply, lorentzBilin1_def,
    show (frameEquiv12 p).symm (vecT p) = (0, 0, 1) by ext <;> simp [vecT_def]] at h2
  exact mem_controlSet1_iff.mpr ⟨h1, by linarith⟩
private lemma isFutureCausalVector_timeOrientation2_mem {p : ℝ × ℝ × ℝ}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} (hv : IsFutureCausalVector timeOrientation2 p v) :
    (frameEquiv12 p).symm v ∈ controlSet2 := by
  rcases (isFutureCausalVector_iff timeOrientation2 p v).mp hv with ⟨h1, h2⟩
  rw [lorentzMetric2_apply, lorentzBilin23_self, lorentzQuad23_def] at h1
  rw [lorentzMetric2_apply, timeOrientation2_apply, lorentzBilin23_def,
    show (frameEquiv12 p).symm (vecX p) = (1, 0, 0) by ext <;> simp [vecX_def]; ring] at h2
  exact mem_controlSet2_iff.mpr ⟨h1, by linarith⟩
private lemma isFutureCausalVector_timeOrientation3_mem {p : ℝ × ℝ × ℝ}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} (hv : IsFutureCausalVector timeOrientation3 p v) :
    (frameEquiv3 p).symm v ∈ controlSet3 := by
  rcases (isFutureCausalVector_iff timeOrientation3 p v).mp hv with ⟨h1, h2⟩
  rw [lorentzMetric3_apply, lorentzBilin23_self, lorentzQuad23_def] at h1
  rw [lorentzMetric3_apply, timeOrientation3_apply, lorentzBilin23_def,
    show (frameEquiv3 p).symm (vecY1 p) = (1, 0, 0) by ext <;> simp [vecY1_def] <;> ring] at h2
  exact mem_controlSet3_iff.mpr ⟨by linarith, by linarith⟩

/-- Every smooth future-directed timelike curve `γ` on `[a, b]` (`a < b`) admits a monotone
arc-length reparametrization `γ₀ = γ ∘ φ` on `[0, L]` with `g(γ₀', γ₀') = -1` (Section 1). -/
theorem exists_lorentzianArcLength_reparam
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    (τ : TimeOrientation g) {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : IsFutureTimelikeCurve τ γ) :
    ∃ L γ₀ φ, 0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      γ₀ 0 = γ a ∧ γ₀ L = γ b ∧ L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) ∧
      (∃ K : NNReal, LipschitzOnWith K γ₀ (Icc 0 L)) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)), g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      lorentzianLength g γ₀ L = L := by
  rcases (isFutureTimelikeCurve_iff τ γ).mp hγ with ⟨hγ_sm, hγ_ft⟩
  have hγ_cd : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp hγ_sm
  have hγ_diff : ∀ t, DifferentiableAt ℝ γ t :=
    fun t ↦ (hγ_cd.differentiable (by simp)).differentiableAt
  have hγ'_cont : Continuous (deriv γ) := hγ_cd.continuous_deriv (by simp)
  have hγ_tl : ∀ t, g (γ t) (deriv γ t) (deriv γ t) < 0 ∧ g (γ t) (τ (γ t)) (deriv γ t) < 0 :=
    fun t ↦ by
    have h := hγ_ft t; rwa [isFutureTimelikeVector_iff, (curveVelocity_eq_deriv :
      curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t = (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)))] at h
  let v : ℝ → ℝ := fun r ↦ √(-(g (γ r) (deriv γ r) (deriv γ r)))
  have hv_pos : ∀ r, 0 < v r := fun r ↦ Real.sqrt_pos.mpr (neg_pos.mpr (hγ_tl r).1)
  have hv_cont : Continuous v := by
    rw [show v = fun r ↦ √(-(g.inCoordinates (γ r) (γ r) (deriv γ r) (deriv γ r))) from
      funext fun r ↦ congrArg (fun x ↦ √(-x)) (inCoordinates_self_apply' g _ _ _).symm]
    exact Real.continuous_sqrt.comp ((isBoundedBilinearMap_apply.continuous.comp
      ((isBoundedBilinearMap_apply.continuous.comp (((continuous_inCoordinates_self' g).comp
        hγ_cd.continuous).prodMk hγ'_cont)).prodMk hγ'_cont)).neg)
  let σ : ℝ → ℝ := fun t ↦ ∫ r in a..t, v r
  have hσ_deriv : ∀ t, HasDerivAt σ (v t) t :=
    fun t ↦ (intervalIntegral.integral_hasStrictDerivAt_right
    (hv_cont.intervalIntegrable a t) hv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hv_cont.continuousAt).hasDerivAt
  have hσ_strict : StrictMono σ :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hσ_deriv t).deriv]; exact hv_pos t
  have hσa : σ a = 0 := intervalIntegral.integral_same
  let L : ℝ := σ b; have hL_pos : 0 < L := hσa ▸ hσ_strict hab
  have hL_len : L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) := by
    rw [lorentzianLength_def, show L = ∫ t in (0 : ℝ)..(b - a), v (t + a) by
      simp [L, σ, intervalIntegral.integral_comp_add_right]]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : deriv (fun s ↦ γ (s + a)) t = deriv γ (t + a) := by simp [deriv_comp_add_const]
    have hgm : g (γ (t + a)) (deriv γ (t + a)) (deriv γ (t + a)) =
        g (γ (t + a)) (deriv (fun s ↦ γ (s + a)) t) (deriv (fun s ↦ γ (s + a)) t) :=
      congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a)) ↦ g (γ (t + a)) u u)
        (hd.symm : (deriv γ (t + a) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a))) = _)
    dsimp only [v]; rw [← hgm, abs_of_neg (hγ_tl (t + a)).1]
  have hiv : ∀ s ∈ Icc 0 L, ∃ t ∈ Icc a b, σ t = s := fun s hs ↦ intermediate_value_Icc hab.le
    (continuous_iff_continuousAt.mpr fun t ↦ (hσ_deriv t).continuousAt).continuousOn (by rwa [hσa])
  let φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 L then Classical.choose (hiv s hs) else a
  have hφ_mem : ∀ s ∈ Icc 0 L, φ s ∈ Icc a b :=
    fun s hs ↦ by dsimp [φ]; split_ifs; exact (Classical.choose_spec (hiv s hs)).1
  have hσ_φ : ∀ s ∈ Icc 0 L, σ (φ s) = s :=
    fun s hs ↦ by dsimp [φ]; split_ifs; exact (Classical.choose_spec (hiv s hs)).2
  have hφ_mono : MonotoneOn φ (Icc 0 L) := fun s₁ hs₁ s₂ hs₂ _ ↦ by
    by_contra hgt; push Not at hgt; have :=
      hσ_strict hgt; rw [hσ_φ s₁ hs₁, hσ_φ s₂ hs₂] at this; linarith
  have hφ0 : φ 0 = a := hσ_strict.injective ((hσ_φ 0 ⟨le_rfl, hL_pos.le⟩).trans hσa.symm)
  have hφL : φ L = b := hσ_strict.injective (hσ_φ L ⟨hL_pos.le, le_rfl⟩)
  obtain ⟨r₀, _, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hv_cont.continuousOn
  let Km : NNReal := ⟨(v r₀)⁻¹, (inv_pos.mpr (hv_pos r₀)).le⟩
  have hφ_lip : LipschitzOnWith Km φ (Icc 0 L) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
    have hφle : φ s₁ ≤ φ s₂ := hφ_mono hs₁ hs₂ hle
    have hsub : s₂ - s₁ = ∫ r in φ s₁..φ s₂, v r := by
      conv_lhs => rw [← hσ_φ s₁ hs₁, ← hσ_φ s₂ hs₂]
      exact intervalIntegral.integral_interval_sub_left (hv_cont.intervalIntegrable _ _)
        (hv_cont.intervalIntegrable _ _)
    have hlow : v r₀ * (φ s₂ - φ s₁) ≤ s₂ - s₁ := by
      rw [hsub, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const (v r₀)]
      exact intervalIntegral.integral_mono_on hφle intervalIntegrable_const
        (hv_cont.intervalIntegrable _ _) fun r hr ↦
          hr₀_min ⟨(hφ_mem s₁ hs₁).1.trans hr.1, hr.2.trans (hφ_mem s₂ hs₂).2⟩
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ s₁), abs_sub_comm s₁,
      abs_of_nonneg (sub_nonneg.mpr hφle), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (le_inv_mul_iff₀ (hv_pos r₀)).mpr (by linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont.continuousOn
  let Kγ : NNReal := Real.toNNReal (max M 0)
  have hγ_lip : LipschitzOnWith Kγ γ (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hγ_diff t).hasDerivAt.hasDerivWithinAt) fun t ht ↦ by
        change ‖deriv γ t‖ ≤ (Kγ : ℝ)
        rw [Real.coe_toNNReal _ (le_max_right M 0)]; exact (hM t ht).trans (le_max_left M 0)
  let γ₀ : ℝ → ℝ × ℝ × ℝ := γ ∘ φ
  have h_Ioo : ∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
      IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 := by
    intro s hs
    have hφ_deriv : HasDerivAt φ (v (φ s))⁻¹ s := (hσ_deriv (φ s)).of_local_left_inverse
      (hφ_lip.continuousOn.continuousAt (Icc_mem_nhds hs.1 hs.2)) (hv_pos (φ s)).ne'
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun y hy ↦ hσ_φ y (Ioo_subset_Icc_self hy))
    have hγ₀_sm : HasDerivAt γ₀ ((v (φ s))⁻¹ • deriv γ (φ s)) s :=
      (hγ_diff (φ s)).hasDerivAt.scomp s hφ_deriv
    have hder_t : (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) =
        (v (φ s))⁻¹ • (deriv γ (φ s) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) := hγ₀_sm.deriv
    have hg_eq : g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 := by
      change g (γ (φ s)) (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s)))
        (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) = -1
      have hsq : v (φ s) ^ 2 = -(g (γ (φ s)) (deriv γ (φ s)) (deriv γ (φ s))) :=
        Real.sq_sqrt (neg_pos.mpr (hγ_tl (φ s)).1).le
      simp only [hder_t, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [(hv_pos (φ s)).ne']; linarith
    have htime_neg : g (γ₀ s) (τ (γ₀ s)) (deriv γ₀ s) < 0 := by
      change g (γ (φ s)) (τ (γ (φ s))) (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) < 0
      rw [hder_t, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (hv_pos (φ s))) (hγ_tl (φ s)).2
    exact ⟨hγ₀_sm.deriv ▸ hγ₀_sm, (isFutureTimelikeVector_iff τ _ _).mpr ⟨by linarith, htime_neg⟩,
      hg_eq⟩
  have h_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 L)), g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs ↦ (h_Ioo s hs).2.2
  exact ⟨L, γ₀, φ, hL_pos, hφ_mono, hφ0, hφL, fun _ _ ↦ rfl, by simp [γ₀, hφ0], by simp [γ₀, hφL],
    hL_len, ⟨_, hγ_lip.comp hφ_lip hφ_mem⟩, h_Ioo, h_ae,
    lorentzianLength_eq_of_arcLength g hL_pos.le h_ae⟩

private lemma isAdmissible_of_reparam {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)}
    {U : Set (ℝ × ℝ × ℝ)} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    (τ : TimeOrientation g) (hU : ∀ p (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p),
      IsFutureTimelikeVector τ p v → (F p).symm v ∈ U)
    {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b) (hγ : IsFutureTimelikeCurve τ γ) :
    ∃ L γ₀ φ, 0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      IsAdmissibleTraj F U γ₀ (γ a) (γ b) L ∧ (∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      lorentzianLength g γ₀ L = L := by
  obtain ⟨L, γ₀, φ, hL, hmono, h0, hLφ, heq, hγ0, hγL, _, hLip, hIoo, _, hlen⟩ :=
    exists_lorentzianArcLength_reparam τ hab hγ
  refine ⟨L, γ₀, φ, hL, hmono, h0, hLφ, heq,
    (isAdmissibleTraj_def _ _ _ _ _ _).mpr ⟨hL.le, hLip, hγ0, hγL, ?_⟩, hIoo, hlen⟩
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun s hs ↦ hU _ _ (hIoo s hs).2.1

/-- Arc-length reparametrization specialized to `timeOrientation1` and `IsAdmissible1`. -/
theorem exists_lorentzianArcLength_reparam1 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : IsFutureTimelikeCurve timeOrientation1 γ) :
    ∃ L γ₀ φ, 0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      IsAdmissible1 γ₀ (γ a) (γ b) L ∧ (∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector timeOrientation1 (γ₀ s) (deriv γ₀ s) ∧
        lorentzMetric1 (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧ lorentzianLength1 γ₀ L = L :=
  isAdmissible_of_reparam timeOrientation1
    (fun _ _ hv ↦ isFutureCausalVector_timeOrientation1_mem hv.isFutureCausalVector) hab hγ

/-- Arc-length reparametrization specialized to `timeOrientation2` and `IsAdmissible2`. -/
theorem exists_lorentzianArcLength_reparam2 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : IsFutureTimelikeCurve timeOrientation2 γ) :
    ∃ L γ₀ φ, 0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      IsAdmissible2 γ₀ (γ a) (γ b) L ∧ (∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector timeOrientation2 (γ₀ s) (deriv γ₀ s) ∧
        lorentzMetric2 (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧ lorentzianLength2 γ₀ L = L :=
  isAdmissible_of_reparam timeOrientation2
    (fun _ _ hv ↦ isFutureCausalVector_timeOrientation2_mem hv.isFutureCausalVector) hab hγ

/-- Arc-length reparametrization specialized to `timeOrientation3` and `IsAdmissible3`. -/
theorem exists_lorentzianArcLength_reparam3 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : IsFutureTimelikeCurve timeOrientation3 γ) :
    ∃ L γ₀ φ, 0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      IsAdmissible3 γ₀ (γ a) (γ b) L ∧ (∀ s ∈ Ioo 0 L, HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector timeOrientation3 (γ₀ s) (deriv γ₀ s) ∧
        lorentzMetric3 (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧ lorentzianLength3 γ₀ L = L :=
  isAdmissible_of_reparam timeOrientation3
    (fun _ _ hv ↦ isFutureCausalVector_timeOrientation3_mem hv.isFutureCausalVector) hab hγ

private lemma intervalIntegrable_sqrt_abs_metric_Icc
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
    {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} {K : NNReal} (hab : a ≤ b)
    (hLip : LipschitzOnWith K γ (Icc a b)) :
    IntervalIntegrable (fun r ↦ √|g (γ r) (deriv γ r) (deriv γ r)|) volume a b := by
  have hLip_shift : LipschitzOnWith K (fun t ↦ γ (t + a)) (Icc 0 (b - a)) := by
    intro x hx y hy
    have h1 : x + a ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : y + a ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa [edist_add_right] using hLip h1 h2
  have h0 := intervalIntegrable_sqrt_abs_metric g (sub_nonneg.mpr hab) hLip_shift
  have heq : (fun t ↦ √|g (γ (t + a)) (deriv (fun s ↦ γ (s + a)) t)
      (deriv (fun s ↦ γ (s + a)) t)|) =
      fun t ↦ √|g (γ (t + a)) (deriv γ (t + a)) (deriv γ (t + a))| := by
    funext t
    have hd : deriv (fun s ↦ γ (s + a)) t = deriv γ (t + a) := by
      simp [deriv_comp_add_const]
    have hgm : g (γ (t + a)) (deriv (fun s ↦ γ (s + a)) t)
        (deriv (fun s ↦ γ (s + a)) t) =
        g (γ (t + a)) (deriv γ (t + a)) (deriv γ (t + a)) :=
      congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a)) ↦ g (γ (t + a)) u u)
        (hd : (deriv (fun s ↦ γ (s + a)) t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a))) = _)
    rw [hgm]
  rw [heq] at h0
  have hsub := h0.comp_sub_right a
  have heq2 : (fun x ↦ √|g (γ (x - a + a)) (deriv γ (x - a + a)) (deriv γ (x - a + a))|) =
      fun r ↦ √|g (γ r) (deriv γ r) (deriv γ r)| := by
    funext x; rw [sub_add_cancel]
  rwa [heq2, zero_add, sub_add_cancel] at hsub

private lemma lorentzianArcLength_reparam_core
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    (τ : TimeOrientation g) {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} {K : NNReal} (hab : a < b)
    (hLip : LipschitzOnWith K γ (Icc a b))
    (hft : ∀ᵐ t ∂(volume.restrict (Icc a b)), IsFutureTimelikeVector τ (γ t) (deriv γ t)) :
    ∃ L γ₀ φ, 0 < L ∧ StrictMonoOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧
      φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ ContinuousOn γ₀ (Icc 0 L) ∧
      γ₀ 0 = γ a ∧ γ₀ L = γ b ∧ L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)), HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      lorentzianLength g γ₀ L = L ∧
      (∀ s₁ ∈ Icc 0 L, ∀ s₂ ∈ Icc 0 L, s₁ ≤ s₂ →
        s₂ - s₁ = ∫ r in φ s₁..φ s₂, √|g (γ r) (deriv γ r) (deriv γ r)|) := by
  let v : ℝ → ℝ := fun r ↦ √|g (γ r) (deriv γ r) (deriv γ r)|
  have hv_nonneg : ∀ r, 0 ≤ v r := fun _ ↦ Real.sqrt_nonneg _
  have hint_ab : IntervalIntegrable v volume a b :=
    intervalIntegrable_sqrt_abs_metric_Icc g hab.le hLip
  have hac : AbsolutelyContinuousOnInterval γ a b := by
    rw [← uIcc_of_le hab.le] at hLip; exact hLip.absolutelyContinuousOnInterval
  have hdiff_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ γ t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htmem
    exact ht (uIcc_of_le hab.le ▸ htmem)
  have hv_pos : ∀ᵐ r ∂(volume.restrict (Icc a b)), 0 < v r := by
    filter_upwards [hft] with r hr
    have hneg : g (γ r) (deriv γ r) (deriv γ r) < 0 :=
      (isTimelikeVector_iff g (γ r) (deriv γ r)).mp hr.isTimelikeVector
    exact Real.sqrt_pos.mpr (abs_pos.mpr hneg.ne)
  let ℓ : ℝ → ℝ := fun t ↦ ∫ r in a..t, v r
  let L : ℝ := ℓ b
  have hint_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable v volume x y :=
    fun hx hy ↦ hint_ab.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hx) (uIcc_of_le hab.le ▸ hy))
  have hℓ_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → ℓ y - ℓ x = ∫ r in x..y, v r := by
    intro x y hx hy
    have hx' : IntervalIntegrable v volume a x := hint_sub (left_mem_Icc.mpr hab.le) hx
    have hxy' : IntervalIntegrable v volume x y := hint_sub hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals hx' hxy'
    dsimp only [ℓ]; linarith
  have hℓ_strictMono : StrictMonoOn ℓ (Icc a b) := by
    intro x hx y hy hxy
    rw [← sub_pos, hℓ_sub hx hy, intervalIntegral.integral_of_le hxy.le,
      setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hv_nonneg) (hint_sub hx hy).1]
    have hsub_occ : Ioc x y ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)
    have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc x y)), r ∈ Function.support v := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_occ le_rfl) hv_pos] with r hr
      exact hr.ne'
    have hdiff_null : volume (Ioc x y \ Function.support v) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hae_pos
      exact measure_mono_null (fun r hr ↦ fun hnot ↦ hr.2 (hnot hr.1)) (ae_iff.mp hae_pos)
    rw [pos_iff_ne_zero]
    intro hsupp0
    have hle1 : volume (Ioc x y) ≤
        volume (Function.support v ∩ Ioc x y) + volume (Ioc x y \ Function.support v) :=
      (measure_mono (fun r hr ↦ by
        by_cases h : r ∈ Function.support v <;> simp [hr, h])).trans (measure_union_le _ _)
    rw [hsupp0, hdiff_null, add_zero, Real.volume_Ioc] at hle1
    exact absurd hle1 (not_le.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)))
  have hℓ_mono : MonotoneOn ℓ (Icc a b) := hℓ_strictMono.monotoneOn
  let gB : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ g.inCoordinates p p
  have hgB_eq (p v₁ v₂ : ℝ × ℝ × ℝ) : gB p v₁ v₂ = g p v₁ v₂ :=
    inCoordinates_self_apply' g p v₁ v₂
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_inCoordinates_self' g).comp_continuousOn hLip.continuousOn)
  let M₀ : ℝ := max M 0
  let Kℓ : NNReal := ⟨√(M₀ * (K : ℝ) ^ 2), Real.sqrt_nonneg _⟩
  have hℓ_lip : LipschitzOnWith Kℓ ℓ (Icc a b) := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [edist_comm (ℓ x) (ℓ y), edist_comm x y]; exact this hy hx (le_of_not_ge hxy)
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)],
      show |ℓ x - ℓ y| = ℓ y - ℓ x by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hℓ_mono hx hy hxy))],
      hℓ_sub hx hy, intervalIntegral.integral_of_le hxy, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul Kℓ.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)), v r ≤ (Kℓ : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun r hr ↦ ?_
      have hr_ab : r ∈ Icc a b := ⟨hx.1.trans hr.1.le, hr.2.le.trans hy.2⟩
      have hdn : ‖deriv γ r‖ ≤ K :=
        norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (hx.1.trans_lt hr.1) (hr.2.trans_le hy.2)) hLip
      have hg_norm : ‖gB (γ r)‖ ≤ M₀ := (hM r hr_ab).trans (le_max_left M 0)
      have hbilin : |g (γ r) (deriv γ r) (deriv γ r)| ≤ M₀ * (K : ℝ) ^ 2 := by
        have hgm : g (γ r) (deriv γ r) (deriv γ r) = gB (γ r) (deriv γ r) (deriv γ r) :=
          (hgB_eq _ _ _).symm
        rw [hgm, ← Real.norm_eq_abs]
        calc ‖gB (γ r) (deriv γ r) (deriv γ r)‖
            ≤ ‖gB (γ r)‖ * ‖deriv γ r‖ * ‖deriv γ r‖ :=
              (gB (γ r)).le_opNorm₂ (deriv γ r) (deriv γ r)
          _ ≤ M₀ * (K : ℝ) * (K : ℝ) := by gcongr
          _ = M₀ * (K : ℝ) ^ 2 := by ring
      exact Real.sqrt_le_sqrt hbilin
    calc ∫ r in Ioc x y, v r
        ≤ ∫ r in Ioc x y, (Kℓ : ℝ) :=
          setIntegral_mono_ae_restrict (hint_sub hx hy).1 (integrableOn_const (by simp)) hae_le
      _ = (Kℓ : ℝ) * (y - x) := by simp [max_eq_left (sub_nonneg.mpr hxy), mul_comm]
  have hℓa : ℓ a = 0 := intervalIntegral.integral_same
  have hL_pos : 0 < L :=
    hℓa ▸ hℓ_strictMono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hL_len : L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) := by
    rw [lorentzianLength_def, show L = ∫ t in (0 : ℝ)..(b - a), v (t + a) by
      simp [L, ℓ, intervalIntegral.integral_comp_add_right]]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : deriv (fun s ↦ γ (s + a)) t = deriv γ (t + a) := by simp [deriv_comp_add_const]
    have hgm : g (γ (t + a)) (deriv γ (t + a)) (deriv γ (t + a)) =
        g (γ (t + a)) (deriv (fun s ↦ γ (s + a)) t) (deriv (fun s ↦ γ (s + a)) t) :=
      congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a)) ↦ g (γ (t + a)) u u)
        (hd.symm : (deriv γ (t + a) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (t + a))) = _)
    dsimp only [v]; rw [← hgm]
  have hℓ_cont : ContinuousOn ℓ (Icc a b) := hℓ_lip.continuousOn
  have hℓ_image : ℓ '' Icc a b = Icc 0 L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hℓa ▸ hℓ_mono (left_mem_Icc.mpr hab.le) ht ht.1,
        hℓ_mono ht (right_mem_Icc.mpr hab.le) ht.2⟩
    · intro s hs
      have hs' : s ∈ Icc (ℓ a) (ℓ b) := by rwa [hℓa]
      exact intermediate_value_Icc hab.le hℓ_cont hs'
  let φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 L then
    Classical.choose (hℓ_image.symm.subset hs) else if s < 0 then a else b
  have hφ_mem : ∀ {s : ℝ}, s ∈ Icc 0 L → φ s ∈ Icc a b := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs; exact (Classical.choose_spec (hℓ_image.symm.subset hs)).1
  have hℓφ : ∀ {s : ℝ}, s ∈ Icc 0 L → ℓ (φ s) = s := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs; exact (Classical.choose_spec (hℓ_image.symm.subset hs)).2
  have hφℓ : ∀ {t : ℝ}, t ∈ Icc a b → φ (ℓ t) = t := fun {t} ht ↦ by
    have hlt_mem : ℓ t ∈ Icc 0 L := hℓ_image ▸ mem_image_of_mem ℓ ht
    exact hℓ_strictMono.injOn (hφ_mem hlt_mem) ht (hℓφ hlt_mem)
  have hφ_strict : StrictMonoOn φ (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂ h12
    by_contra! hle
    have hle' := hℓ_mono (hφ_mem hs₂) (hφ_mem hs₁) hle
    rw [hℓφ hs₁, hℓφ hs₂] at hle'; linarith
  have hφ0 : φ 0 = a := by rw [← hℓa]; exact hφℓ (left_mem_Icc.mpr hab.le)
  have hφL : φ L = b := hφℓ (right_mem_Icc.mpr hab.le)
  have hφ_cont : ContinuousOn φ (Icc 0 L) := by
    intro s hs
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    set t := φ s
    have ht : t ∈ Icc a b := hφ_mem hs
    have hbelow : ∃ δ₁ > 0, ∀ s' ∈ Icc 0 L, s - δ₁ < s' → t - ε < φ s' := by
      rcases lt_or_ge a (t - ε) with hta | hta
      · have hmem_l : t - ε ∈ Icc a b := ⟨hta.le, (sub_lt_self t hε).le.trans ht.2⟩
        refine ⟨s - ℓ (t - ε), sub_pos.mpr ?_, fun s' hs' hs'gt ↦ ?_⟩
        · rw [← hℓφ hs]; exact hℓ_strictMono hmem_l ht (sub_lt_self t hε)
        · by_contra! hle
          have := hℓ_mono (hφ_mem hs') hmem_l hle
          rw [hℓφ hs'] at this; linarith
      · rcases eq_or_lt_of_le hs.1 with hs0 | hspos
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = a := by dsimp only [t]; rw [← hs0, hφ0]
          exact (by linarith : t - ε < a).trans_le (hφ_mem hs').1
        · refine ⟨s, hspos, fun s' hs' hs'gt ↦ ?_⟩
          have hφ_gt : a < φ s' := hφ0 ▸ hφ_strict (left_mem_Icc.mpr hL_pos.le) hs' (by linarith)
          linarith
    have habove : ∃ δ₂ > 0, ∀ s' ∈ Icc 0 L, s' < s + δ₂ → φ s' < t + ε := by
      rcases lt_or_ge (t + ε) b with htb | htb
      · have hmem_r : t + ε ∈ Icc a b := ⟨ht.1.trans (lt_add_of_pos_right t hε).le, htb.le⟩
        refine ⟨ℓ (t + ε) - s, sub_pos.mpr ?_, fun s' hs' hs'lt ↦ ?_⟩
        · rw [← hℓφ hs]; exact hℓ_strictMono ht hmem_r (lt_add_of_pos_right t hε)
        · by_contra! hle
          have := hℓ_mono hmem_r (hφ_mem hs') hle
          rw [hℓφ hs'] at this; linarith
      · rcases eq_or_lt_of_le hs.2 with hsL | hslt
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = b := by dsimp only [t]; rw [hsL, hφL]
          exact (hφ_mem hs').2.trans_lt (by linarith : b < t + ε)
        · refine ⟨L - s, sub_pos.mpr hslt, fun s' hs' hs'lt ↦ ?_⟩
          have hφ_lt : φ s' < b := hφL ▸ hφ_strict hs' (right_mem_Icc.mpr hL_pos.le) (by linarith)
          linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hbelow
    obtain ⟨δ₂, hδ₂, h2⟩ := habove
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [h1 s' hs' (by linarith [min_le_left δ₁ δ₂])],
      by linarith [h2 s' hs' (by linarith [min_le_right δ₁ δ₂])]⟩
  let γ₀ : ℝ → ℝ × ℝ × ℝ := γ ∘ φ
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 L) :=
    hLip.continuousOn.comp hφ_cont (fun _ hs ↦ hφ_mem hs)
  have hae_deriv_ℓ : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt ℓ (v t) t := by
    have hftc := hint_ab.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hftc] with t ht htmem
    exact ht ((uIcc_of_le hab.le).symm ▸ htmem) a
      ((uIcc_of_le hab.le).symm ▸ left_mem_Icc.mpr hab.le)
  let Z₀ : Set ℝ := {t ∈ Icc a b | ¬ (DifferentiableAt ℝ γ t ∧ HasDerivAt ℓ (v t) t ∧
      0 < v t ∧ IsFutureTimelikeVector τ (γ t) (deriv γ t))}
  have hZ₀_null : volume Z₀ = 0 := by
    have hae_good : ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ γ t ∧
        HasDerivAt ℓ (v t) t ∧ 0 < v t ∧ IsFutureTimelikeVector τ (γ t) (deriv γ t) := by
      filter_upwards [hdiff_ae, hae_deriv_ℓ, hv_pos, hft] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hae_good
    exact measure_mono_null (fun t ht ↦ by simp only [not_imp]; exact ⟨ht.1, ht.2⟩)
      (ae_iff.mp hae_good)
  have hℓ_Z₀_null : volume (ℓ '' Z₀) = 0 :=
    (hℓ_lip.mono (Set.sep_subset (Icc a b) _)).addHaar_image_eq_zero volume volume le_rfl hZ₀_null
  have hae_s : ∀ᵐ s ∂(volume.restrict (Icc 0 L)), HasDerivAt γ₀ (deriv γ₀ s) s ∧
      IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae_notZ : ∀ᵐ s ∂(volume.restrict (Ioo 0 L)), s ∉ ℓ '' Z₀ :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hℓ_Z₀_null)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notZ] with s hs_oo hs_notZ
    have hs_cc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs_oo
    have hnotZ : φ s ∉ Z₀ := fun hmem ↦ hs_notZ ⟨φ s, hmem, hℓφ hs_cc⟩
    have hgood : DifferentiableAt ℝ γ (φ s) ∧ HasDerivAt ℓ (v (φ s)) (φ s) ∧ 0 < v (φ s) ∧
        IsFutureTimelikeVector τ (γ (φ s)) (deriv γ (φ s)) := by
      by_contra hbad; exact hnotZ ⟨hφ_mem hs_cc, hbad⟩
    obtain ⟨hγ_diff, hℓ_deriv, hv_s_pos, hft_s⟩ := hgood
    have hφ_deriv : HasDerivAt φ (v (φ s))⁻¹ s := hℓ_deriv.of_local_left_inverse
      (hφ_cont.continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2)) hv_s_pos.ne'
      (Filter.eventually_of_mem (Ioo_mem_nhds hs_oo.1 hs_oo.2) fun y hy ↦
        hℓφ (Ioo_subset_Icc_self hy))
    have hγ₀_sm : HasDerivAt γ₀ ((v (φ s))⁻¹ • deriv γ (φ s)) s :=
      hγ_diff.hasDerivAt.scomp s hφ_deriv
    have hder_t : (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) =
        (v (φ s))⁻¹ • (deriv γ (φ s) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) := hγ₀_sm.deriv
    have htl : g (γ (φ s)) (deriv γ (φ s)) (deriv γ (φ s)) < 0 ∧
        g (γ (φ s)) (τ (γ (φ s))) (deriv γ (φ s)) < 0 := by
      have h := hft_s; rwa [isFutureTimelikeVector_iff] at h
    have hg_eq : g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 := by
      change g (γ (φ s)) (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s)))
        (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) = -1
      have hsq : v (φ s) ^ 2 = -(g (γ (φ s)) (deriv γ (φ s)) (deriv γ (φ s))) := by
        dsimp only [v]; rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg htl.1]
      simp only [hder_t, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hv_s_pos.ne']; linarith
    have htime_neg : g (γ₀ s) (τ (γ₀ s)) (deriv γ₀ s) < 0 := by
      change g (γ (φ s)) (τ (γ (φ s))) (deriv γ₀ s : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) < 0
      rw [hder_t, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_s_pos) htl.2
    exact ⟨hγ₀_sm.deriv ▸ hγ₀_sm, (isFutureTimelikeVector_iff τ _ _).mpr ⟨by linarith, htime_neg⟩,
      hg_eq⟩
  have hae_arc : ∀ᵐ s ∂(volume.restrict (Icc 0 L)), g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1 :=
    hae_s.mono fun _ h ↦ h.2.2
  refine ⟨L, γ₀, φ, hL_pos, hφ_strict, hφ_cont, hφ0, hφL, fun _ _ ↦ rfl, hγ₀_cont,
    by simp [γ₀, hφ0], by simp [γ₀, hφL], hL_len, hae_s,
    lorentzianLength_eq_of_arcLength g hL_pos.le hae_arc, fun s₁ hs₁ s₂ hs₂ _ ↦ ?_⟩
  conv_lhs => rw [← hℓφ hs₁, ← hℓφ hs₂]
  exact hℓ_sub (hφ_mem hs₁) (hφ_mem hs₂)

/-- Every Lipschitz curve `γ` on `[a, b]` (`a < b`) whose velocity is almost everywhere
future-directed timelike admits a strictly monotone, continuous Lorentzian arc-length
reparametrization `γ₀ = γ ∘ φ` on `[0, L]` satisfying `g(γ₀', γ₀') = -1` almost everywhere and
`lorentzianLength g γ₀ L = L` (Section 1, line 87). -/
theorem exists_lorentzianArcLength_reparam_ae
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    (τ : TimeOrientation g) {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} {K : NNReal} (hab : a < b)
    (hLip : LipschitzOnWith K γ (Icc a b))
    (hft : ∀ᵐ t ∂(volume.restrict (Icc a b)), IsFutureTimelikeVector τ (γ t) (deriv γ t)) :
    ∃ L γ₀ φ, 0 < L ∧ StrictMonoOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧
      φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ ContinuousOn γ₀ (Icc 0 L) ∧
      γ₀ 0 = γ a ∧ γ₀ L = γ b ∧ L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)), HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      lorentzianLength g γ₀ L = L := by
  obtain ⟨L, γ₀, φ, hL, hst, hcφ, h0, hLφ, heq, hcγ, hγ0, hγL, hlen, hae, hlen₀, _⟩ :=
    lorentzianArcLength_reparam_core τ hab hLip hft
  exact ⟨L, γ₀, φ, hL, hst, hcφ, h0, hLφ, heq, hcγ, hγ0, hγL, hlen, hae, hlen₀⟩

/-- Under a uniform positive lower bound `0 < c ≤ √|g(γ', γ')|` a.e. on `[a, b]`, the Lorentzian
arc-length reparametrization `γ₀ = γ ∘ φ` of a Lipschitz future-timelike curve remains Lipschitz on
`[0, L]` (Section 1, line 87). -/
theorem exists_lorentzianArcLength_reparam_of_speed_ge
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    (τ : TimeOrientation g) {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} {K : NNReal} {c : ℝ} (hab : a < b)
    (hLip : LipschitzOnWith K γ (Icc a b))
    (hft : ∀ᵐ t ∂(volume.restrict (Icc a b)), IsFutureTimelikeVector τ (γ t) (deriv γ t))
    (hc : 0 < c)
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc a b)), c ≤ √|g (γ t) (deriv γ t) (deriv γ t)|) :
    ∃ L γ₀ φ, 0 < L ∧ StrictMonoOn φ (Icc 0 L) ∧ (∃ Kφ : NNReal, LipschitzOnWith Kφ φ (Icc 0 L)) ∧
      φ 0 = a ∧ φ L = b ∧ EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧
      (∃ K₀ : NNReal, LipschitzOnWith K₀ γ₀ (Icc 0 L)) ∧
      γ₀ 0 = γ a ∧ γ₀ L = γ b ∧ L = lorentzianLength g (fun t ↦ γ (t + a)) (b - a) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)), HasDerivAt γ₀ (deriv γ₀ s) s ∧
        IsFutureTimelikeVector τ (γ₀ s) (deriv γ₀ s) ∧ g (γ₀ s) (deriv γ₀ s) (deriv γ₀ s) = -1) ∧
      lorentzianLength g γ₀ L = L := by
  obtain ⟨L, γ₀, φ, hL, hst, _, h0, hLφ, heq, _, hγ0, hγL, hlen, hae, hlen₀, hsub⟩ :=
    lorentzianArcLength_reparam_core τ hab hLip hft
  have hφ_mem : ∀ s ∈ Icc 0 L, φ s ∈ Icc a b := fun s hs ↦
    ⟨h0 ▸ hst.monotoneOn (left_mem_Icc.mpr hL.le) hs hs.1,
     hLφ ▸ hst.monotoneOn hs (right_mem_Icc.mpr hL.le) hs.2⟩
  let Kφ : NNReal := ⟨c⁻¹, (inv_pos.mpr hc).le⟩
  have hφ_lip : LipschitzOnWith Kφ φ (Icc 0 L) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
    have hφle : φ s₁ ≤ φ s₂ := hst.monotoneOn hs₁ hs₂ hle
    have hsub' := hsub s₁ hs₁ s₂ hs₂ hle
    rw [intervalIntegral.integral_of_le hφle] at hsub'
    have hint_sub :
        IntegrableOn (fun r ↦ √|g (γ r) (deriv γ r) (deriv γ r)|) (Ioc (φ s₁) (φ s₂)) := by
      have hi_ab := intervalIntegrable_sqrt_abs_metric_Icc g hab.le hLip
      exact (hi_ab.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hφ_mem s₁ hs₁)
        (uIcc_of_le hab.le ▸ hφ_mem s₂ hs₂))).1
    have hlow : c * (φ s₂ - φ s₁) ≤ s₂ - s₁ := by
      have hocc : Ioc (φ s₁) (φ s₂) ⊆ Icc a b :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc (hφ_mem s₁ hs₁).1 (hφ_mem s₂ hs₂).2)
      have hae_c := ae_mono (Measure.restrict_mono hocc le_rfl) hspeed
      calc c * (φ s₂ - φ s₁)
          = ∫ _ in Ioc (φ s₁) (φ s₂), c := by
            simp [max_eq_left (sub_nonneg.mpr hφle), mul_comm]
        _ ≤ ∫ r in Ioc (φ s₁) (φ s₂), √|g (γ r) (deriv γ r) (deriv γ r)| :=
            setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint_sub hae_c
        _ = s₂ - s₁ := hsub'.symm
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ s₁), abs_sub_comm s₁,
      abs_of_nonneg (sub_nonneg.mpr hφle), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (le_inv_mul_iff₀ hc).mpr (by linarith)
  have hγ₀_lip : LipschitzOnWith (K * Kφ) γ₀ (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂
    rw [heq hs₁, heq hs₂]
    exact (hLip.comp hφ_lip hφ_mem) hs₁ hs₂
  exact ⟨L, γ₀, φ, hL, hst, ⟨Kφ, hφ_lip⟩, h0, hLφ, heq, ⟨K * Kφ, hγ₀_lip⟩, hγ0, hγL, hlen,
    hae, hlen₀⟩

/-- Counterexample for `main.tex:87`: the smooth Lipschitz curve `γ(t) = (t - t³ / 3, 0, t)` on
`[0, 1]` has future-directed timelike velocity for `lorentzMetric1` almost everywhere on `[0, 1]`
(in fact on all of `(0, 1]`), yet no monotone Lorentzian arc-length reparametrization `γ ∘ φ` on
`[0, L]` (`φ 0 = 0`, `φ L = 1`) can be Lipschitz. -/
theorem not_lipschitz_lorentzianArcLength_reparam_witness :
    let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t - t ^ 3 / 3, 0, t)
    ContDiff ℝ ∞ γ ∧ (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 1)),
        IsFutureTimelikeVector timeOrientation1 (γ t) (deriv γ t)) ∧
      ∀ (L : ℝ) (φ : ℝ → ℝ), 0 < L → MonotoneOn φ (Icc 0 L) → φ 0 = 0 → φ L = 1 →
        (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
          lorentzMetric1 (γ (φ s)) (deriv (γ ∘ φ) s) (deriv (γ ∘ φ) s) = -1) →
        ¬ ∃ K₀ : NNReal, LipschitzOnWith K₀ (γ ∘ φ) (Icc 0 L) := by
  intro γ
  have hγ_cd : ContDiff ℝ ∞ γ := by dsimp [γ]; fun_prop
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (1 - t ^ 2, 0, 1) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - t ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
      exact (HasDerivAt.sub (hasDerivAt_id t) hp).congr_deriv (by ring)
    exact h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  have hγ_lip : ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1) := by
    refine ⟨1, (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) fun t ht ↦ ?_⟩
    have h1 : ‖(1 - t ^ 2, (0 : ℝ), (1 : ℝ))‖ ≤ (1 : ℝ) := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]),
        norm_zero, norm_one, max_eq_right zero_le_one]
      exact max_le (by nlinarith [ht.1, ht.2]) le_rfl
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact h1
  have hγ_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 1)),
      IsFutureTimelikeVector timeOrientation1 (γ t) (deriv γ t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hcf : (frameEquiv12 (γ t)).symm (1 - t ^ 2, 0, 1) = (1 - t ^ 2, 0, 1) := by
      ext <;> simp [γ]
    have hft1 : lorentzMetric1 (γ t) (deriv γ t) (deriv γ t) < 0 := by
      calc lorentzMetric1 (γ t) (deriv γ t) (deriv γ t)
          = lorentzQuad1 ((frameEquiv12 (γ t)).symm (deriv γ t)) :=
            (lorentzMetric1_apply _ _ _).trans (lorentzBilin1_self _)
        _ = lorentzQuad1 ((frameEquiv12 (γ t)).symm (1 - t ^ 2, 0, 1)) :=
            congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) ↦
              lorentzQuad1 ((frameEquiv12 (γ t)).symm u))
              ((hγ_deriv t).deriv : (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) = _)
        _ = lorentzQuad1 (1 - t ^ 2, 0, 1) := congrArg lorentzQuad1 hcf
        _ < 0 := by
            simp only [lorentzQuad1_def]
            have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
            have ht2' : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
            nlinarith
    have hft2 : lorentzMetric1 (γ t) (timeOrientation1 (γ t)) (deriv γ t) < 0 := by
      have htv : (frameEquiv12 (γ t)).symm (timeOrientation1 (γ t)) = (0, 0, 1) := by
        have hte : (timeOrientation1 (γ t) : ℝ × ℝ × ℝ) = vecT (γ t) :=
          timeOrientation1_apply (γ t)
        rw [hte]; ext <;> simp [vecT_def]
      calc lorentzMetric1 (γ t) (timeOrientation1 (γ t)) (deriv γ t)
          = lorentzBilin1 ((frameEquiv12 (γ t)).symm (timeOrientation1 (γ t)))
              ((frameEquiv12 (γ t)).symm (deriv γ t)) := lorentzMetric1_apply _ _ _
        _ = lorentzBilin1 (0, 0, 1) ((frameEquiv12 (γ t)).symm (1 - t ^ 2, 0, 1)) := by
            rw [htv]
            exact congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) ↦
              lorentzBilin1 (0, 0, 1) ((frameEquiv12 (γ t)).symm u))
              ((hγ_deriv t).deriv : (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) = _)
        _ = lorentzBilin1 (0, 0, 1) (1 - t ^ 2, 0, 1) := by rw [hcf]
        _ < 0 := by simp only [lorentzBilin1_def]; norm_num
    exact (isFutureTimelikeVector_iff timeOrientation1 (γ t) (deriv γ t)).mpr ⟨hft1, hft2⟩
  refine ⟨hγ_cd, hγ_lip, hγ_ae, fun L φ hL hmono h0 h1 hunit ⟨K₀, hLip₀⟩ ↦ ?_⟩
  have hLip_φ : LipschitzOnWith K₀ φ (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂
    have h12 := hLip₀ hs₁ hs₂
    have hproj : edist (φ s₁) (φ s₂) ≤ edist ((γ ∘ φ) s₁) ((γ ∘ φ) s₂) := by
      rw [edist_dist, edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖((γ ∘ φ) s₁ - (γ ∘ φ) s₂).2.2‖ ≤ ‖(γ ∘ φ) s₁ - (γ ∘ φ) s₂‖
      exact (norm_snd_le _).trans (norm_snd_le _)
    exact hproj.trans h12
  have hK₀_pos : 0 < (K₀ : ℝ) := by
    by_contra! hle
    have hK₀_0 : (K₀ : ℝ) = 0 := le_antisymm hle K₀.coe_nonneg
    have hd := hLip_φ.dist_le_mul 0 (left_mem_Icc.mpr hL.le) L (right_mem_Icc.mpr hL.le)
    rw [h0, h1, hK₀_0, zero_mul, Real.dist_eq, zero_sub, abs_neg, abs_one] at hd
    linarith
  let s₀ : ℝ := min L (1 / (2 * (√2 * (K₀ : ℝ) ^ 2 + 1)))
  have hs₀_pos : 0 < s₀ := lt_min hL (by positivity)
  have hs₀_le : s₀ ≤ L := min_le_left _ _
  have hLip_φ₀ : LipschitzOnWith K₀ φ (Icc 0 s₀) := hLip_φ.mono (Icc_subset_Icc_right hs₀_le)
  have hac_φ : AbsolutelyContinuousOnInterval φ 0 s₀ := by
    rw [← uIcc_of_le hs₀_pos.le] at hLip_φ₀; exact hLip_φ₀.absolutelyContinuousOnInterval
  have hdiff_φ : ∀ᵐ s ∂(volume.restrict (Icc 0 s₀)), HasDerivAt φ (deriv φ s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hac_φ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hs_mem
    exact (hs (uIcc_of_le hs₀_pos.le ▸ hs_mem)).hasDerivAt
  have hunit_s₀ : ∀ᵐ s ∂(volume.restrict (Icc 0 s₀)),
      lorentzMetric1 (γ (φ s)) (deriv (γ ∘ φ) s) (deriv (γ ∘ φ) s) = -1 :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hs₀_le) le_rfl) hunit
  have hint_φ' : IntervalIntegrable (deriv φ) volume 0 s₀ :=
    hac_φ.intervalIntegrable_deriv
  have hftc_φ : ∫ s in (0 : ℝ)..s₀, deriv φ s = φ s₀ := by
    have hsub := hac_φ.integral_deriv_eq_sub
    rwa [h0, sub_zero] at hsub
  have hφ_s₀_le : φ s₀ ≤ (K₀ : ℝ) * s₀ := by
    have hd := hLip_φ.dist_le_mul 0 (left_mem_Icc.mpr hL.le) s₀ ⟨hs₀_pos.le, hs₀_le⟩
    have hnn : 0 ≤ φ s₀ := h0 ▸ hmono (left_mem_Icc.mpr hL.le) ⟨hs₀_pos.le, hs₀_le⟩ hs₀_pos.le
    rw [h0, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_nonneg hnn, abs_of_nonneg hs₀_pos.le] at hd
    exact hd
  have hae_ineq : ∀ᵐ s ∂(volume.restrict (Ioc 0 s₀)),
      (1 : ℝ) ≤ (√2 * (K₀ : ℝ) * s₀) * deriv φ s := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have h1' := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hdiff_φ
    have h2' := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hunit_s₀
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h1', h2'] with s hs_oo hd_φ hu_s
    have hs_L : s ∈ Icc 0 L := ⟨hs_oo.1.le, hs_oo.2.le.trans hs₀_le⟩
    have hφ_bounds : 0 ≤ φ s ∧ φ s ≤ 1 :=
      ⟨h0 ▸ hmono (left_mem_Icc.mpr hL.le) hs_L hs_oo.1.le,
       h1 ▸ hmono hs_L (right_mem_Icc.mpr hL.le) (hs_oo.2.le.trans hs₀_le)⟩
    have hφ_s_le : φ s ≤ (K₀ : ℝ) * s₀ :=
      (hmono hs_L ⟨hs₀_pos.le, hs₀_le⟩ hs_oo.2.le).trans hφ_s₀_le
    have hderiv_nonneg : 0 ≤ deriv φ s := by
      have htend : Tendsto (slope φ s) (𝓝[>] s) (𝓝 (deriv φ s)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hd_φ.hasDerivWithinAt).mono_left
          (nhdsWithin_mono s fun _ (hx : _ ∈ Ioi s) ↦ ⟨mem_univ _, ne_of_gt hx⟩)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hs_oo.2] with t ht
      have ht_L : t ∈ Icc 0 L := ⟨hs_oo.1.le.trans ht.1.le, ht.2.le.trans hs₀_le⟩
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono hs_L ht_L ht.1.le)) (sub_pos.mpr ht.1).le
    have hcomp : HasDerivAt (γ ∘ φ) (deriv φ s • (1 - (φ s) ^ 2, 0, 1)) s :=
      (hγ_deriv (φ s)).scomp s hd_φ
    have hu_s' : lorentzQuad1 (deriv φ s • (1 - (φ s) ^ 2, 0, 1)) = -1 := by
      have hcf1 : (frameEquiv12 (γ (φ s))).symm (deriv φ s • (1 - (φ s) ^ 2, 0, 1)) =
          deriv φ s • (1 - (φ s) ^ 2, 0, 1) := by
        rw [map_smul]; congr 1; ext <;> simp [γ]
      calc lorentzQuad1 (deriv φ s • (1 - (φ s) ^ 2, 0, 1))
          = lorentzQuad1 ((frameEquiv12 (γ (φ s))).symm
              (deriv φ s • (1 - (φ s) ^ 2, 0, 1))) := (congrArg lorentzQuad1 hcf1).symm
        _ = lorentzQuad1 ((frameEquiv12 (γ (φ s))).symm (deriv (γ ∘ φ) s)) :=
            congrArg (fun u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s)) ↦
              lorentzQuad1 ((frameEquiv12 (γ (φ s))).symm u))
              (hcomp.deriv.symm : (_ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ (φ s))) = _)
        _ = lorentzMetric1 (γ (φ s)) (deriv (γ ∘ φ) s) (deriv (γ ∘ φ) s) :=
            ((lorentzMetric1_apply _ _ _).trans (lorentzBilin1_self _)).symm
        _ = -1 := hu_s
    rw [lorentzQuad1_def] at hu_s'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hu_s'
    have hsq_ge : 1 ≤ 2 * (deriv φ s * φ s) ^ 2 := by
      have h2ge : 2 - (φ s) ^ 2 ≤ 2 := by linarith [sq_nonneg (φ s)]
      have heq1 : (deriv φ s * φ s) ^ 2 * (2 - (φ s) ^ 2) = 1 := by
        have : (deriv φ s * (1 - (φ s) ^ 2)) ^ 2 + (deriv φ s * 0) ^ 2 - (deriv φ s * 1) ^ 2 =
            -(deriv φ s * φ s) ^ 2 * (2 - (φ s) ^ 2) := by ring
        linarith
      nlinarith [sq_nonneg (deriv φ s * φ s)]
    have hprod_le : deriv φ s * φ s ≤ (K₀ : ℝ) * s₀ * deriv φ s := by
      rw [mul_comm (deriv φ s)]; exact mul_le_mul_of_nonneg_right hφ_s_le hderiv_nonneg
    have hsq_le : 1 ≤ (√2 * (K₀ : ℝ) * s₀ * deriv φ s) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * (deriv φ s * φ s) ^ 2 := hsq_ge
        _ ≤ 2 * ((K₀ : ℝ) * s₀ * deriv φ s) ^ 2 := by
            gcongr; exact mul_nonneg hderiv_nonneg hφ_bounds.1
        _ = (√2 * (K₀ : ℝ) * s₀ * deriv φ s) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hnonneg : 0 ≤ √2 * (K₀ : ℝ) * s₀ * deriv φ s := by positivity
    nlinarith [Real.sqrt_one, Real.sqrt_le_sqrt hsq_le, Real.sqrt_sq hnonneg]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 s₀ := intervalIntegrable_const
  have hint_rhs : IntervalIntegrable (fun s ↦ (√2 * (K₀ : ℝ) * s₀) * deriv φ s) volume 0 s₀ :=
    hint_φ'.const_mul _
  have hmono_int : ∫ _ in (0 : ℝ)..s₀, (1 : ℝ) ≤
      ∫ s in (0 : ℝ)..s₀, (√2 * (K₀ : ℝ) * s₀) * deriv φ s := by
    rw [intervalIntegral.integral_of_le hs₀_pos.le, intervalIntegral.integral_of_le hs₀_pos.le]
    exact setIntegral_mono_ae_restrict hint_const.1 hint_rhs.1 hae_ineq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul, hftc_φ] at hmono_int
  have hs₀_upper : s₀ ≤ (√2 * (K₀ : ℝ) ^ 2 * s₀) * s₀ := by
    calc s₀ ≤ √2 * (K₀ : ℝ) * s₀ * φ s₀ := hmono_int
      _ ≤ √2 * (K₀ : ℝ) * s₀ * ((K₀ : ℝ) * s₀) := by gcongr
      _ = (√2 * (K₀ : ℝ) ^ 2 * s₀) * s₀ := by ring
  have h1_le : 1 ≤ √2 * (K₀ : ℝ) ^ 2 * s₀ := (le_mul_iff_one_le_left hs₀_pos).mp hs₀_upper
  have hs₀_lt : s₀ < 1 / (√2 * (K₀ : ℝ) ^ 2 + 1) := by
    refine (min_le_right _ _).trans_lt ?_
    have hA : 0 < √2 * (K₀ : ℝ) ^ 2 + 1 := by positivity
    exact div_lt_div_of_pos_left one_pos hA (by linarith)
  have hlt1 : √2 * (K₀ : ℝ) ^ 2 * s₀ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hs₀_lt (by positivity : 0 < √2 * (K₀ : ℝ) ^ 2)
    have h2 : √2 * (K₀ : ℝ) ^ 2 * (1 / (√2 * (K₀ : ℝ) ^ 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact h1.trans h2
  linarith

/-! ### 3. Bridges to `LorentzianSpacetime.lorentzianELength` and `timeSeparation` -/

/-- Equality between `LorentzianSpacetime.lorentzianELength` and
`ENNReal.ofReal (lorentzianLength g γ t₁)`. -/
theorem lorentzianELength_eq_ofReal_lorentzianLength
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
    {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hLip : LipschitzOnWith K γ (Icc 0 t₁))
    (hnc : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), g (γ t) (deriv γ t) (deriv γ t) ≤ 0) :
    LorentzianSpacetime.lorentzianELength g γ 0 t₁ = ENNReal.ofReal (lorentzianLength g γ t₁) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp
    (intervalIntegrable_sqrt_abs_metric g ht₁ hLip)
  rw [lorentzianLength_def, intervalIntegral.integral_of_le ht₁,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, LorentzianSpacetime.lorentzianELength_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hnc] with t ht
  rw [metric_curveVelocity_eq g γ t, abs_of_nonpos ht]

private lemma lipschitzOnWith_Icc_union {γ : ℝ → ℝ × ℝ × ℝ} {K₁ K₂ : NNReal} {u v w : ℝ}
    (huv : u ≤ v) (hvw : v ≤ w) (hL₁ : LipschitzOnWith K₁ γ (Icc u v))
    (hL₂ : LipschitzOnWith K₂ γ (Icc v w)) : LipschitzOnWith (max K₁ K₂) γ (Icc u w) := by
  have h1 := hL₁.weaken (le_max_left K₁ K₂); have h2 := hL₂.weaken (le_max_right K₁ K₂)
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  by_cases hyv : y ≤ v
  · exact h1.dist_le_mul x ⟨hx.1, hxy.trans hyv⟩ y ⟨hy.1, hyv⟩
  · push Not at hyv; by_cases hxv : x ≤ v
    · calc dist (γ x) (γ y) ≤ dist (γ x) (γ v) + dist (γ v) (γ y) := dist_triangle _ _ _
        _ ≤ ↑(max K₁ K₂) * dist x v + ↑(max K₁ K₂) * dist v y := add_le_add
          (h1.dist_le_mul x ⟨hx.1, hxv⟩ v ⟨huv, le_rfl⟩)
          (h2.dist_le_mul v ⟨le_rfl, hvw⟩ y ⟨hyv.le, hy.2⟩)
        _ = ↑(max K₁ K₂) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxv),
            abs_of_nonpos (sub_nonpos.mpr hyv.le), abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · push Not at hxv; exact h2.dist_le_mul x ⟨hxv.le, hx.2⟩ y ⟨hyv.le, hy.2⟩

private lemma isAdmissible2_of_isFutureCausalCurveOn {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn timeOrientation2 γ a b) :
    IsAdmissible2 (fun t ↦ γ (t + a)) (γ a) (γ b) (b - a) := by
  have hpiece : (∃ K : NNReal, LipschitzOnWith K γ (Icc a b)) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)), (frameEquiv12 (γ t)).symm (deriv γ t) ∈ controlSet2 := by
    refine hγ.induction_on (P := fun u v ↦ (∃ K : NNReal, LipschitzOnWith K γ (Icc u v)) ∧
        ∀ᵐ t ∂(volume.restrict (Icc u v)), (frameEquiv12 (γ t)).symm (deriv γ t) ∈ controlSet2)
      ?_ fun u v w huv hvw ⟨⟨K₁, hL₁⟩, hae₁⟩ ⟨⟨K₂, hL₂⟩, hae₂⟩ ↦
        ⟨⟨max K₁ K₂, lipschitzOnWith_Icc_union huv.le hvw.le hL₁ hL₂⟩,
          by rw [← Icc_union_Icc_eq_Icc huv.le hvw.le, ae_restrict_union_iff]; exact ⟨hae₁, hae₂⟩⟩
    intro u v _ hsm hvel
    obtain ⟨K, hLip⟩ :=
      (contMDiffOn_iff_contDiffOn.mp hsm).exists_lipschitzOnWith (by simp) (convex_Icc u v)
        isCompact_Icc
    refine ⟨⟨K, hLip⟩, ?_⟩; rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hvc := hvel t (Ioo_subset_Icc_self ht)
    rw [curveVelocityWithin_eq_derivWithin, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hvc
    exact isFutureCausalVector_timeOrientation2_mem hvc
  rcases hpiece with ⟨⟨K, hLip⟩, hae⟩
  refine (isAdmissibleTraj_def _ _ _ _ _ _).mpr ⟨sub_nonneg.mpr hγ.lt.le,
    ⟨K * 1, hLip.comp (LipschitzWith.of_dist_le_mul fun x y ↦
      by simp [Real.dist_eq]).lipschitzOnWith fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
    by simp, by simp, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (p := fun r ↦ r ∈ Icc a b → (frameEquiv12 (γ r)).symm (deriv γ r) ∈ controlSet2) hae]
    with t ht hmem
  have hd : deriv (fun s ↦ γ (s + a)) t = deriv γ (t + a) := by simp [deriv_comp_add_const]
  rw [hd]; exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Upper bound `timeSeparation timeOrientation2 q₀ q₁ ≤ lorentzianDist2 q₀ q₁`. -/
theorem timeSeparation_le_lorentzianDist2 (q₀ q₁ : ℝ × ℝ × ℝ) :
    LorentzianSpacetime.timeSeparation timeOrientation2 q₀ q₁ ≤ lorentzianDist2 q₀ q₁ := by
  rw [LorentzianSpacetime.timeSeparation_def]; refine iSup_le fun ⟨⟨γ, a, b⟩, hγ, ha, hb⟩ ↦ ?_
  have hadm := isAdmissible2_of_isFutureCausalCurveOn hγ; rw [ha, hb] at hadm
  rcases (isAdmissibleTraj_def _ _ _ _ _ _).mp hadm with ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hnc : ∀ᵐ t ∂(volume.restrict (Icc 0 (b - a))), lorentzMetric2 (γ (t + a))
      (deriv (fun s ↦ γ (s + a)) t) (deriv (fun s ↦ γ (s + a)) t) ≤ 0 := by
    filter_upwards [hae] with t ht
    rw [lorentzMetric2_apply, lorentzBilin23_self, lorentzQuad23_def]
    exact (mem_controlSet2_iff.mp ht).1
  have hs := LorentzianSpacetime.lorentzianELength_comp_add_const lorentzMetric2 γ a b a
  rw [sub_self] at hs
  rw [← hs, lorentzianELength_eq_ofReal_lorentzianLength lorentzMetric2 ht₁ hLip hnc]
  exact le_lorentzianDist_of_isAdmissibleTraj (g := lorentzMetric2)
    ((isAdmissibleTraj_def _ _ _ _ _ _).mpr ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩)

/-- The manifold time separation for `timeOrientation2` is finite for all `q₀, q₁`. -/
theorem timeSeparation_timeOrientation2_lt_top (q₀ q₁ : ℝ × ℝ × ℝ) :
    LorentzianSpacetime.timeSeparation timeOrientation2 q₀ q₁ < ⊤ :=
  (timeSeparation_le_lorentzianDist2 q₀ q₁).trans_lt (lorentzianDist2_lt_top q₀ q₁)

/-- For `lorentzMetric1` with `timeOrientation1`, `timeSeparation` from `(0, 0, 0)` to itself is
`⊤`. -/
theorem timeSeparation_timeOrientation1_self_eq_top :
    LorentzianSpacetime.timeSeparation timeOrientation1 (0, 0, 0) (0, 0, 0) = ⊤ := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (3 * Real.sin t, 3 * (Real.cos t - 1), (9 / 2 : ℝ) * Real.sin t)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    change ContDiff ℝ ∞ fun t : ℝ ↦ (3 * Real.sin t, 3 * (Real.cos t - 1), (9 / 2 : ℝ) * Real.sin t)
    fun_prop
  have hγ_der : ∀ t, HasDerivAt γ (3 * Real.cos t, -3 * Real.sin t, (9 / 2 : ℝ) * Real.cos t) t :=
    fun t ↦ (Real.hasDerivAt_sin t |>.const_mul 3).prodMk
      ((((Real.hasDerivAt_cos t).sub_const 1).const_mul 3).congr_deriv (by ring) |>.prodMk
        ((Real.hasDerivAt_sin t).const_mul (9 / 2 : ℝ)))
  have hγ_u : ∀ t, (frameEquiv12 (γ t)).symm (deriv γ t) =
      (3 * Real.cos t, -3 * Real.sin t, 9 / 2) := fun t ↦ by
    rw [(hγ_der t).deriv]; ext <;> simp [γ, frameEquiv12_symm_def]
    linear_combination (9 / 2 : ℝ) * Real.cos_sq_add_sin_sq t
  have hm1 : ∀ t, lorentzMetric1 (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t)
      (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) = -(45 / 4 : ℝ) := fun t ↦ by
    refine (metric_curveVelocity_eq lorentzMetric1 γ t).trans
      ((lorentzMetric1_apply (γ t) (deriv γ t) (deriv γ t)).trans ?_)
    change lorentzBilin1 ((frameEquiv12 (γ t)).symm (deriv γ t))
      ((frameEquiv12 (γ t)).symm (deriv γ t)) = -(45 / 4 : ℝ)
    rw [lorentzBilin1_self, lorentzQuad1_def, hγ_u t]
    linear_combination 9 * Real.cos_sq_add_sin_sq t
  have hγ_tl : IsFutureTimelikeCurve timeOrientation1 γ := by
    rw [isFutureTimelikeCurve_iff]; refine ⟨contMDiff_iff_contDiff.mpr hγ_cd, fun t ↦ ?_⟩
    rw [isFutureTimelikeVector_iff]; refine ⟨by rw [hm1 t]; norm_num, ?_⟩
    rw [timeOrientation1_apply, curveVelocity_eq_deriv]
    refine (lorentzMetric1_apply (γ t) (vecT (γ t)) (deriv γ t)).trans_lt ?_
    change lorentzBilin1 ((frameEquiv12 (γ t)).symm (vecT (γ t)))
      ((frameEquiv12 (γ t)).symm (deriv γ t)) < 0
    rw [lorentzBilin1_def,
      show (frameEquiv12 (γ t)).symm (vecT (γ t)) = (0, 0, 1) by ext <;> simp [vecT_def], hγ_u t]
    norm_num
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let c : ℝ := √(45 / 4 : ℝ); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) / (2 * Real.pi * c))
  let T : ℝ := 2 * Real.pi * ((n : ℝ) + 1); have hT_pos : 0 < T := by positivity
  have hγT : γ T = (0, 0, 0) := by
    rw [show T = ↑(2 * (n + 1) : ℕ) * Real.pi by dsimp [T]; push_cast; ring]
    dsimp only [γ]; rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp [pow_mul]
  have hlen : LorentzianSpacetime.lorentzianELength lorentzMetric1 γ 0 T =
      ENNReal.ofReal (T * c) := by
    rw [LorentzianSpacetime.lorentzianELength_def]
    have hfun : ∀ t : ℝ, ENNReal.ofReal (√(-(lorentzMetric1 (γ t)
        (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t)))) =
        ENNReal.ofReal c := fun t ↦ by rw [hm1 t, neg_neg]
    simp_rw [hfun]
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ENNReal.ofReal_mul hT_pos.le]
  have hr_le : (r : ℝ) ≤ T * c := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * c)).mp hn
    dsimp [T]; nlinarith [Real.pi_pos]
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le ((ENNReal.ofReal_le_ofReal hr_le).trans
    (hlen ▸ LorentzianSpacetime.le_timeSeparation (hγ_tl.isFutureCausalCurveOn hT_pos)
      (by ext <;> simp [γ]) hγT))

/-! ### 4. Joint Non-Vacuity Witnesses for Problems 1 and 2 -/

/-- Joint non-vacuity witness for the first Lorentzian problem. -/
theorem nonvacuity_problem1_witness :
    abnCovec1 0 0 ≠ 0 ∧ abnTraj1 0 1 ≠ (0, 0, 0) ∧
      IsAdmissible1 (abnTraj1 0) (0, 0, 0) (abnTraj1 0 1) 1 ∧
      IsAdmissible1 (normTraj1 1 0) (0, 0, 0) (normTraj1 1 0 1) 1 ∧
      lorentzianLength1 (normTraj1 1 0) 1 = 1 ∧ 0 < lorentzianLength1 (normTraj1 1 0) 1 ∧
      (∃ t₁ > 0, ∃ γ : ℝ → ℝ × ℝ × ℝ,
        IsAdmissible1 γ (0, 0, 0) (0, 0, 0) t₁ ∧ 0 < lorentzianLength1 γ t₁) ∧
      lorentzianDist1 (0, 0, 0) (0, 0, 0) = ⊤ := by
  refine ⟨abnCovec1_ne_zero 0 0, ?_, isAdmissible1_abnTraj1 0 zero_le_one,
    isAdmissible1_normTraj1 1 0 zero_le_one, lorentzianLength1_normTraj1 1 0 zero_le_one,
    by rw [lorentzianLength1_normTraj1 1 0 zero_le_one]; exact zero_lt_one,
    exists_closed_admissible1_pos_length (0, 0, 0), lorentzianDist1_eq_top (0, 0, 0) (0, 0, 0)⟩
  intro h0; have hz := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h0; rw [abnTraj1_snd_snd] at hz
  linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]
/-- Joint non-vacuity witness for the second Lorentzian problem. -/
theorem nonvacuity_problem2_witness :
    let q₀ : ℝ × ℝ × ℝ := (0, 0, 0); let q₁ : ℝ × ℝ × ℝ := (1, 0, 0)
    q₀ ≠ q₁ ∧ q₁ ∈ reachableSet2 q₀ ∧ 0 < lorentzianDist2 q₀ q₁ ∧ lorentzianDist2 q₀ q₁ < ⊤ ∧
      ∃ t₁ γ, IsLorentzianMaximizer2 γ q₀ q₁ t₁ ∧ 0 < lorentzianLength2 γ t₁ := by
  dsimp only; have hunit : (-1 : ℝ) ^ 2 - 0 ^ 2 - 0 ^ 2 = 1 := by norm_num
  have hadm : IsAdmissible2 (normTraj2 (-1) 0 0) (0, 0, 0) (1, 0, 0) 1 := by
    simpa [normTraj2_of_eq_zero] using isAdmissible2_normTraj2 hunit (by norm_num) zero_le_one
  have hmem : (1, 0, 0) ∈ reachableSet2 (0, 0, 0) :=
    (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨1, _, hadm⟩
  have hpos : 0 < lorentzianDist2 (0, 0, 0) (1, 0, 0) := by
    have hle := le_lorentzianDist_of_isAdmissibleTraj (g := lorentzMetric2) hadm
    change ENNReal.ofReal (lorentzianLength2 (normTraj2 (-1) 0 0) 1) ≤
      lorentzianDist2 (0, 0, 0) (1, 0, 0) at hle
    rw [lorentzianLength2_normTraj2 hunit zero_le_one, ENNReal.ofReal_one] at hle
    exact zero_lt_one.trans_le hle
  obtain ⟨t₁, γ, hmax⟩ := exists_isLorentzianMaximizer2 (0, 0, 0) hmem
  have hlen_pos : 0 < lorentzianLength2 γ t₁ := by
    have heq := ((isLorentzianMaximizer_def frameEquiv12 controlSet2 lorentzMetric2 _ _ _ _).mp
      hmax).2
    change ENNReal.ofReal (lorentzianLength2 γ t₁) = lorentzianDist2 (0, 0, 0) (1, 0, 0) at heq
    exact ENNReal.ofReal_pos.mp (heq ▸ hpos)
  exact ⟨by norm_num, hmem, hpos, lorentzianDist2_lt_top (0, 0, 0) (1, 0, 0), t₁, γ, hmax, hlen_pos⟩

end Papers.arxiv_2407_07379
end
