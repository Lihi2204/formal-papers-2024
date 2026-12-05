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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Arc-Length Reparametrization, PMP Scaling, Causality Bridges, and Non-Vacuity Witnesses

Complementary results for Sections 1–3 of Galyaev–Sachkov, `arXiv:2407.07379`, under standard Lean
axioms: PMP scaling (`ν < 0` to `ν = -1`), Lorentzian arc-length reparametrization, causality
bridges, and non-vacuity witnesses.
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
    leftInvHam1 q (c • p) = c • leftInvHam1 q p := (leftInvHam1Equiv q).map_smul c p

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
  refine ⟨L, γ₀, φ, hL, hmono, h0, hLφ, heq, ⟨hL.le, hLip, hγ0, hγL, ?_⟩, hIoo, hlen⟩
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
  refine ⟨sub_nonneg.mpr hγ.lt.le, ⟨K * 1, hLip.comp (LipschitzWith.of_dist_le_mul fun x y ↦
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
  rcases hadm with ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hnc : ∀ᵐ t ∂(volume.restrict (Icc 0 (b - a))), lorentzMetric2 (γ (t + a))
      (deriv (fun s ↦ γ (s + a)) t) (deriv (fun s ↦ γ (s + a)) t) ≤ 0 := by
    filter_upwards [hae] with t ht
    rw [lorentzMetric2_apply, lorentzBilin23_self, lorentzQuad23_def]
    exact (mem_controlSet2_iff.mp ht).1
  have hs := LorentzianSpacetime.lorentzianELength_comp_add_const lorentzMetric2 γ a b a
  rw [sub_self] at hs
  rw [← hs, lorentzianELength_eq_ofReal_lorentzianLength lorentzMetric2 ht₁ hLip hnc]
  exact le_lorentzianDist_of_isAdmissibleTraj (g := lorentzMetric2) ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩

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
