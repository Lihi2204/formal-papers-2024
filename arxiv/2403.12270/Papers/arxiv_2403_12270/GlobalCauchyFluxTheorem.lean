module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.GlobalCauchyConservation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Global ADM Cauchy Hypersurface Particle-Flux Conservation (`main.tex:764–798`)

Building on the weak Stokes lemma, 1D du Bois-Reymond lemma, proper cutoff exhaustion, and
ADM spacetime volume disintegration in `GlobalCauchyConservation.lean`, this module establishes the
general global Cauchy hypersurface particle-flux conservation theorems (`main.tex:764–798`):

1. **`adm_cutoff_balance_identity`**:
   Exact cutoff spacetime balance law for any `C¹` divergence-free vector field `J` on
   `(M₀ × ℝ, admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)` tested against
   separable `C¹_c` cutoffs `η(y) χ(t)`:
   `∫ t, deriv χ t * (∫ y, η y * g(J, nHyp) ∂vol_t) +
     ∫ t, χ t * (∫ y, α(y,t) * mvfderiv I η y (J_space) ∂vol_t) = 0`.
2. **Global non-compact & compact ADM Cauchy flux conservation**:
   - `IsSpatialExhaustionCutoffs` & `exists_isSpatialExhaustionCutoffs`
   - `global_cauchy_flux_conserved_adm` (general **non-compact** `M₀` under integrable slice
     flux and vanishing cutoff exhaustion boundary leakage)
   - `global_cauchy_flux_conserved_adm_of_spatialCompact` (non-compact `M₀` with spatially
     compactly supported `J` on bounded time intervals)
   - `global_cauchy_flux_conserved_adm_of_compactSpace` (compact boundaryless `M₀`, zero decay
     or support hypotheses)
   - `global_cauchy_particle_flux_conserved`,
     `global_cauchy_particle_flux_conserved_of_spatialCompact`, and
     `global_cauchy_particle_flux_conserved_of_compactSpace` (combining Theorem 13
     `div_particleCurrent_eq_zero` directly with the global ADM theorems)
3. **Instantiation on `DeSitterSpace n`**:
   - Equating the `α ≡ 1, β = 0, γ = e^{2Ht} δ` ADM metric pullback to `deSitterMetric n H`,
     the pushed-forward slice volume measure to `deSitterCauchyMeasure n H t`, and
     `admUnitNormal` to `deSitterCauchyNormal n`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Separable Differential & Cutoff Balance Identity -/

section CutoffBalance

/-- Product differential of a separable function `(y, t) ↦ η y * χ t` on `M₀ × ℝ`. -/
theorem mvfderiv_mul_fst_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀]
    {η : M₀ → ℝ} {χ : ℝ → ℝ} {y : M₀} {t : ℝ}
    (hη : MDifferentiableAt I 𝓘(ℝ) η y) (hχ : DifferentiableAt ℝ χ t)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t)) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M₀ × ℝ ↦ η q.1 * χ q.2) (y, t) v =
      χ t * mvfderiv I η y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).1 +
        η y * deriv χ t * NormedSpace.fromTangentSpace t
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).2 := by
  have h1 : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (fun q : M₀ × ℝ ↦ η q.1) (y, t) :=
    hη.comp (y, t) mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (fun q : M₀ × ℝ ↦ χ q.2) (y, t) :=
    hχ.mdifferentiableAt.comp (y, t) mdifferentiableAt_snd
  rw [mvfderiv_fun_mul h1 h2]
  have d1 : mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M₀ × ℝ ↦ η q.1) (y, t) v =
      mvfderiv I η y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).1 := by
    change (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (η ∘ Prod.fst) (y, t) v) = _
    rw [mfderiv_comp (y, t) hη mdifferentiableAt_fst, ContinuousLinearMap.comp_apply, mfderiv_fst]
    exact congrArg (mfderiv I 𝓘(ℝ) η y) (by
      change ((ContinuousLinearMap.fst ℝ _ _) v) = _
      exact congrArg Prod.fst (tangentSpaceProdEquiv_apply (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).symm)
  have d2 : mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M₀ × ℝ ↦ χ q.2) (y, t) v =
      deriv χ t * NormedSpace.fromTangentSpace t
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).2 := by
    change (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (χ ∘ Prod.snd) (y, t) v) = _
    rw [mfderiv_comp (y, t) hχ.mdifferentiableAt mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_eq_fderiv,
      hχ.hasDerivAt.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    dsimp only [NormedSpace.fromTangentSpace]
    have hv : (ContinuousLinearMap.snd ℝ (TangentSpace I (y, t).1)
        (TangentSpace 𝓘(ℝ, ℝ) (y, t).2)) v =
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).2 := by
      change ((ContinuousLinearMap.snd ℝ _ _) v) = _
      exact congrArg Prod.snd (tangentSpaceProdEquiv_apply (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) v).symm
    exact congrArg (deriv χ t * ·) hv
  simp only [add_apply, smul_apply, smul_eq_mul, d1, d2]
  ring

private theorem continuous_mvfderiv_fst_adm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    {η : M₀ → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η)
    {J : (p : M₀ × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J)) :
    Continuous (fun p : M₀ × ℝ ↦
      mvfderiv I η p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).1) := by
  let eJ := fun p : M₀ × ℝ ↦
    (equivTangentBundleProd I M₀ 𝓘(ℝ, ℝ) ℝ (TotalSpace.mk' (E × ℝ)
      (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p (J p)))
  have heJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.tangent.prod 𝓘(ℝ, ℝ).tangent) 1 eJ :=
    (contMDiff_equivTangentBundleProd (I := I) (M := M₀) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp hJ
  have hJ1 : Continuous (fun p : M₀ × ℝ ↦
      TotalSpace.mk' E p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).1) :=
    (contMDiff_fst.comp heJ).continuous.congr fun p ↦ by simp [eJ, equivTangentBundleProd_apply]
  have hmap : Continuous (tangentMap I 𝓘(ℝ) η) := hη.continuous_tangentMap le_rfl
  have hcomp : Continuous (fun p : M₀ × ℝ ↦ tangentMap I 𝓘(ℝ) η
      (TotalSpace.mk' E p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).1)) :=
    hmap.comp hJ1
  have htriv : Continuous (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
      NormedSpace.fromTangentSpace q.proj q.2) := by
    have hsnd : Continuous (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (0 : ℝ)) q).2) := by
      refine continuousOn_univ.mp
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (0 : ℝ)).continuousOn.snd.mono ?_)
      intro q _
      simp [Trivialization.source_eq, TangentBundle.trivializationAt_baseSet]
    exact hsnd.congr fun q ↦ by rw [trivializationAt_model_space_apply]; rfl
  exact htriv.comp hcomp

private theorem continuous_snd_adm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    {J : (p : M₀ × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J)) :
    Continuous (fun p : M₀ × ℝ ↦ NormedSpace.fromTangentSpace p.2
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2) := by
  let eJ := fun p : M₀ × ℝ ↦
    (equivTangentBundleProd I M₀ 𝓘(ℝ, ℝ) ℝ (TotalSpace.mk' (E × ℝ)
      (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p (J p)))
  have heJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.tangent.prod 𝓘(ℝ, ℝ).tangent) 1 eJ :=
    (contMDiff_equivTangentBundleProd (I := I) (M := M₀) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp hJ
  have hJ2 : Continuous (fun p : M₀ × ℝ ↦
      TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2) :=
    (contMDiff_snd.comp heJ).continuous.congr fun p ↦ by simp [eJ, equivTangentBundleProd_apply]
  have htriv : Continuous (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
      NormedSpace.fromTangentSpace q.proj q.2) := by
    have hsnd : Continuous (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (0 : ℝ)) q).2) := by
      refine continuousOn_univ.mp
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (0 : ℝ)).continuousOn.snd.mono ?_)
      intro q _
      simp [Trivialization.source_eq, TangentBundle.trivializationAt_baseSet]
    exact hsnd.congr fun q ↦ by rw [trivializationAt_model_space_apply]; rfl
  exact htriv.comp hJ2

/-- **Exact ADM Cutoff Balance Identity**:
For any `C¹` divergence-free vector field `J` on `(M₀ × ℝ, admSpacetimeMetric ...)`,
any `C¹_c` spatial cutoff `η : M₀ → ℝ`, and any `C¹_c` temporal test function `χ : ℝ → ℝ`,
`∫ t, deriv χ t * (∫ y, η y * g(J(y, t), admUnitNormal (y, t)) ∂(gt t).volume) +
  ∫ t, χ t * (∫ y, α(y, t) * mvfderiv I η y (J_space(y, t)) ∂(gt t).volume) = 0`. -/
theorem adm_cutoff_balance_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {J : ∀ p : M₀ × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J))
    (hdiv : ∀ p : M₀ × ℝ,
      spacetimeDivergence (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) J p = 0)
    {η : M₀ → ℝ} (hη_sm : ContMDiff I 𝓘(ℝ) 1 η) (hη_supp : HasCompactSupport η)
    {χ : ℝ → ℝ} (hχ_sm : ContDiff ℝ 1 χ) (hχ_supp : HasCompactSupport χ) :
    let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
    let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
    let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
    (∫ t : ℝ, deriv χ t * (∫ y : M₀, η y * g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume)) +
      (∫ t : ℝ, χ t * (∫ y : M₀,
        α (y, t) * mvfderiv I η y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t)
          (J (y, t))).1 ∂(gt t).volume)) = 0 := by
  intro g gt nHyp
  let φ : M₀ × ℝ → ℝ := fun q ↦ η q.1 * χ q.2
  have hφ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ :=
    (hη_sm.comp contMDiff_fst).mul (hχ_sm.contMDiff.comp contMDiff_snd)
  have hK_cmp : IsCompact (tsupport η ×ˢ tsupport χ) :=
    hη_supp.isCompact.prod hχ_supp.isCompact
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cmp fun q hq ↦ ⟨?_, ?_⟩
    · exact subset_tsupport η fun h0 ↦ hq (by simp [φ, h0])
    · exact subset_tsupport χ fun h0 ↦ hq (by simp [φ, h0])
  have hzero : ∫ p : M₀ × ℝ, mvfderiv (I.prod 𝓘(ℝ, ℝ)) φ p (J p) ∂g.volume = 0 :=
    integral_mvfderiv_eq_zero_of_div_eq_zero g hφ_sm hφ_supp hJ_sm fun p _ ↦ hdiv p
  let Φ₁ : M₀ × ℝ → ℝ := fun p ↦
    χ p.2 * mvfderiv I η p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).1
  let Φ₂ : M₀ × ℝ → ℝ := fun p ↦
    deriv χ p.2 * (η p.1 * NormedSpace.fromTangentSpace p.2
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2)
  have hΦ₁_cont : Continuous Φ₁ :=
    (hχ_sm.continuous.comp continuous_snd).mul (continuous_mvfderiv_fst_adm hη_sm hJ_sm)
  have hΦ₂_cont : Continuous Φ₂ :=
    ((hχ_sm.continuous_deriv le_rfl).comp continuous_snd).mul
      ((hη_sm.continuous.comp continuous_fst).mul (continuous_snd_adm hJ_sm))
  have hη_out : ∀ y ∉ tsupport η, η y = 0 ∧ mvfderiv I η y = 0 := by
    intro y hy
    have h_ev : η =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono ((isClosed_tsupport (f := η)).isOpen_compl.mem_nhds hy) fun z hz ↦
        image_eq_zero_of_notMem_tsupport hz
    refine ⟨h_ev.eq_of_nhds, ?_⟩
    rw [h_ev.mvfderiv_eq, mvfderiv_const]
  have hχ_out : ∀ t ∉ tsupport χ, χ t = 0 ∧ deriv χ t = 0 := by
    intro t ht
    have h_ev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono ((isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds ht) fun s hs ↦
        image_eq_zero_of_notMem_tsupport hs
    refine ⟨h_ev.eq_of_nhds, ?_⟩
    rw [h_ev.deriv_eq, deriv_const]
  have hΦ₁_supp : HasCompactSupport Φ₁ := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cmp fun p hp ↦ ⟨?_, ?_⟩
    · by_contra hy; apply hp; dsimp only [Φ₁]; rw [(hη_out p.1 hy).2]; simp
    · by_contra ht; apply hp; dsimp only [Φ₁]; rw [(hχ_out p.2 ht).1]; simp only [zero_mul]
  have hΦ₂_supp : HasCompactSupport Φ₂ := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cmp fun p hp ↦ ⟨?_, ?_⟩
    · by_contra hy; exact hp (by simp [Φ₂, (hη_out p.1 hy).1])
    · by_contra ht; exact hp (by simp [Φ₂, (hχ_out p.2 ht).2])
  have hΦ_eq : (fun p : M₀ × ℝ ↦ mvfderiv (I.prod 𝓘(ℝ, ℝ)) φ p (J p)) = fun p ↦ Φ₂ p + Φ₁ p := by
    ext ⟨y, t⟩
    rw [mvfderiv_mul_fst_snd (hη_sm.mdifferentiable one_ne_zero y)
      ((hχ_sm.differentiable one_ne_zero).differentiableAt (x := t))]
    dsimp only [Φ₁, Φ₂]
    ring
  rw [hΦ_eq, integral_add (hΦ₂_cont.integrable_of_hasCompactSupport hΦ₂_supp)
    (hΦ₁_cont.integrable_of_hasCompactSupport hΦ₁_supp),
    admSpacetimeMetric_integral_eq_of_compactSupport hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
      hΦ₂_cont hΦ₂_supp,
    admSpacetimeMetric_integral_eq_of_compactSupport hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
      hΦ₁_cont hΦ₁_supp] at hzero
  have hS₂ : ∀ t : ℝ,
      (∫ y : M₀, α (y, t) * Φ₂ (y, t) ∂(gt t).volume) =
        deriv χ t * ∫ y : M₀, η y * g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume := by
    intro t
    have hfun : (fun y : M₀ ↦ α (y, t) * Φ₂ (y, t)) = fun y : M₀ ↦
        deriv χ t * (η y * g (y, t) (J (y, t)) (nHyp (y, t))) := by
      ext y
      have hn := admSpacetimeMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
        (y, t) (J (y, t))
      dsimp only [Φ₂, g, nHyp]
      rw [hn]
      ring
    rw [hfun, integral_const_mul]
  have hS₁ : ∀ t : ℝ,
      (∫ y : M₀, α (y, t) * Φ₁ (y, t) ∂(gt t).volume) =
        χ t * ∫ y : M₀, α (y, t) * mvfderiv I η y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ))
          (y, t) (J (y, t))).1 ∂(gt t).volume := by
    intro t
    have hfun : (fun y : M₀ ↦ α (y, t) * Φ₁ (y, t)) = fun y : M₀ ↦
        χ t * (α (y, t) * mvfderiv I η y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ))
          (y, t) (J (y, t))).1) := by
      ext y; dsimp only [Φ₁]; ring
    rw [hfun, integral_const_mul]
  dsimp only [g, gt, nHyp] at hS₂ hS₁ hzero ⊢
  simp_rw [hS₂, hS₁] at hzero
  exact hzero

end CutoffBalance

/-! ### 2. Slice Integral Continuity & Spatial Exhaustions -/

section SliceContinuity

private theorem setIntegral_finset_range_disjoint_local {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (S : ℕ → Set X) (hS_meas : ∀ j, MeasurableSet (S j))
    (hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (m : ℕ) :
    ∫ x in (⋃ j ∈ Finset.range m, S j), φ x ∂μ =
      ∑ j ∈ Finset.range m, ∫ x in S j, φ x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have hbi : (⋃ j ∈ insert m (Finset.range m), S j) = S m ∪ ⋃ j ∈ Finset.range m, S j := by
      ext x; simp [Finset.mem_insert]
    have hdisj : Disjoint (S m) (⋃ j ∈ Finset.range m, S j) := by
      simp only [Set.disjoint_iUnion_right]; intro j hj
      exact hS_disj (Finset.mem_range.mp hj).ne'
    have hum : MeasurableSet (⋃ j ∈ Finset.range m, S j) :=
      Finset.measurableSet_biUnion _ fun j _ ↦ hS_meas j
    rw [hbi, MeasureTheory.setIntegral_union hdisj hum hφ_int.integrableOn hφ_int.integrableOn,
      ih, add_comm]

/-- If `ψ : M₀ × ℝ → ℝ` is continuous and supported inside `K₀ × [a, b]` with `K₀` compact,
then `t ↦ ∫ y, ψ (y, t) ∂(admSliceMetric ... t).volume` is continuous on `Icc a b`. -/
theorem continuousOn_admSlice_integral_of_spatialCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀]
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {ψ : M₀ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    {K₀ : Set M₀} (hK₀_cmp : IsCompact K₀)
    {a b : ℝ} (hsupp : ∀ t ∈ Icc a b, ∀ y ∉ K₀, ψ (y, t) = 0) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ y : M₀, ψ (y, t) ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume)
      (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let bE := Module.finBasis ℝ E
  classical
  have hcov_ball : ∀ y : M₀, ∃ r > (0 : ℝ),
      Metric.closedBall (extChartAt I y y) r ⊆ (extChartAt I y).target := by
    intro y
    have hopen : IsOpen (extChartAt I y).target := isOpen_extChartAt_target y
    have hmem : extChartAt I y y ∈ (extChartAt I y).target := mem_extChartAt_target y
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen (extChartAt I y y) hmem
    exact ⟨r / 2, half_pos hr_pos, Metric.closedBall_subset_ball (by linarith) |>.trans hball⟩
  choose r hr_pos hr_sub using hcov_ball
  let Uloc (y : M₀) : Set M₀ := (extChartAt I y).source ∩
    (extChartAt I y) ⁻¹' Metric.ball (extChartAt I y y) (r y)
  have hU_open (y : M₀) : IsOpen (Uloc y) :=
    (continuousOn_extChartAt y).isOpen_inter_preimage
      (isOpen_extChartAt_source y) Metric.isOpen_ball
  obtain ⟨u, hu_cov⟩ := hK₀_cmp.elim_finite_subcover Uloc hU_open fun y _ ↦
    mem_iUnion.mpr ⟨y, mem_extChartAt_source y, Metric.mem_ball_self (hr_pos y)⟩
  let pts := u.toList
  let m := pts.length
  let U_src (j : ℕ) : Set M₀ := if hj : j < m then Uloc pts[j] else ∅
  have hU_src_open (j : ℕ) : IsOpen (U_src j) := by
    dsimp only [U_src]; split_ifs with hlt
    · exact hU_open _
    · exact isOpen_empty
  let A (j : ℕ) : Set M₀ := U_src j \ ⋃ i < j, U_src i
  have hA_meas (j : ℕ) : MeasurableSet (A j) :=
    (hU_src_open j).measurableSet.diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ (hU_src_open i).measurableSet)
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Set.disjoint_left]; intro y hyi hyj
      exact hyj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hyi.1⟩⟩)
    · rw [Set.disjoint_left]; intro y hyi hyj
      exact hyi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hyj.1⟩⟩)
  have hA_cov : K₀ ⊆ ⋃ j ∈ Finset.range m, A j := by
    intro y hy
    have hyU : ∃ j < m, y ∈ U_src j := by
      have hy_cov := hu_cov hy
      simp only [mem_iUnion, exists_prop] at hy_cov
      obtain ⟨p, hp, hyp⟩ := hy_cov
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp)
      refine ⟨j, hj, ?_⟩
      dsimp only [U_src]; split_ifs with hlt
      · simpa [pts] using hyp
      · exact absurd hj hlt
    let j₀ := Nat.find hyU
    have hj₀ : j₀ < m ∧ y ∈ U_src j₀ := Nat.find_spec hyU
    refine mem_iUnion.mpr ⟨j₀, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj₀.1, hj₀.2, ?_⟩⟩
    intro hmem
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi, hyi⟩ := hmem
    exact Nat.find_min hyU hi ⟨hi.trans hj₀.1, hyi⟩
  have hpiece_cont : ∀ j ∈ Finset.range m,
      ContinuousOn (fun t : ℝ ↦ ∫ y in A j, ψ (y, t) ∂(gt t).volume) (Icc a b) := by
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    let y₀ : M₀ := pts[j]
    let e := extChartAt I y₀
    have hA_sub_U : A j ⊆ Uloc y₀ := fun y hy ↦ by
      have hy1 := hy.1; simpa [U_src, hj', y₀] using hy1
    have hA_sub_src : A j ⊆ (chartAt H y₀).source := fun y hy ↦ by
      simpa [Uloc] using (hA_sub_U hy).1
    have hA_img_ball : e '' A j ⊆ Metric.closedBall (e y₀) (r y₀) := by
      rintro xe ⟨y, hy, rfl⟩
      exact Metric.ball_subset_closedBall (hA_sub_U hy).2
    have hS_meas : MeasurableSet (e '' A j) := by
      have hR : MeasurableEmbedding (e.source.domRestrict e) :=
        measurableEmbedding_extChartAt_restrict y₀
      have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' A j) = e '' (A j ∩ e.source) :=
        Set.image_domRestrict _ _ _
      have hsub_ext : A j ∩ e.source = A j := Set.inter_eq_left.mpr fun y hy ↦ by
        simpa [e] using hA_sub_src hy
      rw [← hsub_ext, ← himage]
      exact hR.measurableSet_image.mpr ((hA_meas j).preimage measurable_subtype_coe)
    let Ty_hom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y₀
    let Ty := trivializationAt E (TangentSpace I : M₀ → Type _) y₀
    have hdens_cont : ContinuousOn
        (fun p : M₀ × ℝ ↦ (gt p.2).chartVolumeDensity y₀ p.1)
        ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
      have hγ_coord_cont : ContinuousOn
          (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2)
          ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        have hcomp : ContinuousOn (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2)
            (Ty_hom.baseSet ×ˢ (univ : Set ℝ)) := by
          refine (Ty_hom.continuousOn.snd).comp hγ_sm.continuous.continuousOn fun p hp ↦ ?_
          rw [Ty_hom.mem_source]; exact hp.1
        refine hcomp.mono fun p hp ↦ ⟨?_, trivial⟩
        simpa [Ty_hom, TangentBundle.trivializationAt_baseSet] using hp.1
      change ContinuousOn (fun p : M₀ × ℝ ↦ Real.sqrt |((gt p.2).chartGramMatrix y₀ p.1).det|)
        ((chartAt H y₀).source ×ˢ (univ : Set ℝ))
      have hMat : ContinuousOn (fun p : M₀ × ℝ ↦ (gt p.2).chartGramMatrix y₀ p.1)
          ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ ?_
        have hEntry : EqOn
            (fun p : M₀ × ℝ ↦ (gt p.2).chartGramMatrix y₀ p.1 i k)
            (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2 (bE i) (bE k))
            ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
          intro p hp
          have hp_triv : p.1 ∈ Ty.baseSet := by
            simpa [Ty, TangentBundle.trivializationAt_baseSet] using hp.1
          dsimp only [gt]
          rw [(admSliceMetric γ hγ_symm hγ_pos hγ_sm p.2).chartGramMatrix_eq_toMatrix y₀ hp_triv,
            LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply]
          have hfr (idx : Fin (Module.finrank ℝ E)) :
              Ty.basisAt bE hp_triv idx = Ty.symmL ℝ p.1 (bE idx) := by
            simp only [Trivialization.basisAt, Module.Basis.map_apply,
              Trivialization.linearEquivAt_symm_apply]
            rw [← Trivialization.symmL_apply (R := ℝ) Ty hp_triv]
          change γ p (Ty.basisAt bE hp_triv i) (Ty.basisAt bE hp_triv k) = _
          rw [hfr i, hfr k]
          dsimp only [Ty_hom]
          rw [hom_trivializationAt_apply,
            inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
              (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M₀ ↦ ℝ)
              hp_triv hp_triv (by simp)]
          simp only [Ty, Trivial.fiberBundle_trivializationAt',
            Trivial.linearMapAt_trivialization, LinearMap.id_apply,
            Trivialization.symmL_apply (R := ℝ) Ty hp_triv]
        refine (ContinuousOn.clm_apply
          (ContinuousOn.clm_apply hγ_coord_cont continuousOn_const)
          continuousOn_const).congr hEntry
      exact (Real.continuous_sqrt.comp (continuous_abs.comp
        (Continuous.matrix_det continuous_id))).comp_continuousOn hMat
    let Hfn : ℝ × E → ℝ := fun q ↦
      (gt q.1).chartVolumeDensity y₀ (e.symm q.2) * ψ (e.symm q.2, q.1)
    let K_te : Set (ℝ × E) := Icc a b ×ˢ Metric.closedBall (e y₀) (r y₀)
    have hK_te_cmp : IsCompact K_te := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hH_cont : ContinuousOn Hfn K_te := by
      have he_map : MapsTo (fun q : ℝ × E ↦ (e.symm q.2, q.1))
          K_te ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        intro q hq
        have htar : q.2 ∈ e.target := hr_sub y₀ hq.2
        refine ⟨?_, trivial⟩
        simpa [e] using e.map_target htar
      have he_symm : ContinuousOn (fun q : ℝ × E ↦ (e.symm q.2, q.1)) K_te :=
        ((continuousOn_extChartAt_symm y₀).comp (continuousOn_snd (s := K_te))
          fun (q : ℝ × E) (hq : q ∈ K_te) ↦ hr_sub y₀ hq.2).prodMk continuousOn_fst
      exact (hdens_cont.comp he_symm he_map).mul (hψ_cont.comp_continuousOn he_symm)
    have hK_te_ne : K_te.Nonempty := ⟨(a, e y₀), ⟨left_mem_Icc.mpr hab,
      Metric.mem_closedBall_self (hr_pos y₀).le⟩⟩
    obtain ⟨qmax, _, hqmax⟩ := hK_te_cmp.exists_isMaxOn hK_te_ne hH_cont.abs
    let Cmax : ℝ := |Hfn qmax|
    have hfin_ball : bE.addHaar (e '' A j) < ⊤ :=
      (measure_mono hA_img_ball).trans_lt (isCompact_closedBall _ _).measure_lt_top
    have _ : IsFiniteMeasure (bE.addHaar.restrict (e '' A j)) :=
      ⟨by simp [hfin_ball]⟩
    intro t₀ ht₀
    have hEq_chart (t : ℝ) :
        (∫ y in A j, ψ (y, t) ∂(gt t).volume) =
          ∫ xe in e '' A j, Hfn (t, xe) ∂bE.addHaar := by
      rw [(gt t).setIntegral_volume_of_subset hA_sub_src (hA_meas j) (fun y ↦ ψ (y, t))]
      change (∫ xe in e '' A j,
        (gt t).chartVolumeDensity y₀ (e.symm xe) • ψ (e.symm xe, t) ∂bE.addHaar) = _
      refine setIntegral_congr_fun hS_meas fun xe _ ↦ ?_
      rw [smul_eq_mul]
    have hContOn_t (t : ℝ) (ht : t ∈ Icc a b) :
        ContinuousOn (fun xe : E ↦ Hfn (t, xe)) (e '' A j) :=
      (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun xe hxe ↦ ⟨ht, hA_img_ball hxe⟩)
    have htend : Tendsto (fun t : ℝ ↦ ∫ xe in e '' A j, Hfn (t, xe) ∂bE.addHaar)
        (𝓝[Icc a b] t₀) (𝓝 (∫ xe in e '' A j, Hfn (t₀, xe) ∂bE.addHaar)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := fun t xe ↦ Hfn (t, xe))
        (fun _ ↦ Cmax) ?_ ?_ (integrableOn_const hfin_ball.ne) ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hContOn_t t ht).aestronglyMeasurable hS_meas
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine (ae_restrict_mem hS_meas).mono fun xe hxe ↦ ?_
        rw [Real.norm_eq_abs]
        exact hqmax ⟨ht, hA_img_ball hxe⟩
      · refine (ae_restrict_mem hS_meas).mono fun xe hxe ↦ ?_
        have hct_t : ContinuousOn (fun t : ℝ ↦ Hfn (t, xe)) (Icc a b) :=
          hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hA_img_ball hxe⟩
        exact (hct_t.continuousWithinAt ht₀)
    have hev_eq : (fun t : ℝ ↦ ∫ y in A j, ψ (y, t) ∂(gt t).volume) =
        fun t : ℝ ↦ ∫ xe in e '' A j, Hfn (t, xe) ∂bE.addHaar :=
      funext hEq_chart
    rw [hev_eq]
    exact htend
  have hsum_cont : ContinuousOn (fun t : ℝ ↦
      ∑ j ∈ Finset.range m, ∫ y in A j, ψ (y, t) ∂(gt t).volume) (Icc a b) := by
    have hsum_gen : ∀ s : Finset ℕ, (∀ j ∈ s,
        ContinuousOn (fun t : ℝ ↦ ∫ y in A j, ψ (y, t) ∂(gt t).volume) (Icc a b)) →
        ContinuousOn (fun t : ℝ ↦
          ∑ j ∈ s, ∫ y in A j, ψ (y, t) ∂(gt t).volume) (Icc a b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [continuousOn_const]
      | @insert j s hjs ih =>
        intro hs
        have hj_c := hs j (Finset.mem_insert_self j s)
        have hs_c := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
        exact (hj_c.add hs_c).congr fun t _ ↦ by
          rw [Finset.sum_insert hjs]; rfl
    exact hsum_gen (Finset.range m) hpiece_cont
  refine hsum_cont.congr fun t ht ↦ ?_
  have hInt_slice : Integrable (fun y ↦ ψ (y, t)) (gt t).volume := by
    refine (hψ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₀_cmp fun y hy ↦ by
        by_contra hyK; exact hy (hsupp t ht y hyK))
  dsimp only
  rw [← setIntegral_finset_range_disjoint_local A hA_meas hA_disj hInt_slice m]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  exact hsupp t ht y fun hyK ↦ hy (hA_cov hyK)

/-- Smooth proper cutoff exhaustion predicate on a smooth manifold `M₀`. -/
@[expose] def IsSpatialExhaustionCutoffs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀]
    (η : ℕ → M₀ → ℝ) : Prop :=
  (∀ k, ContMDiff I 𝓘(ℝ) 1 (η k)) ∧
  (∀ k, HasCompactSupport (η k)) ∧
  (∀ k y, 0 ≤ η k y ∧ η k y ≤ 1) ∧
  (∀ y : M₀, Tendsto (fun k ↦ η k y) atTop (𝓝 1))

/-- Every Hausdorff `σ`-compact smooth manifold admits a sequence of spatial exhaustion cutoffs. -/
theorem exists_isSpatialExhaustionCutoffs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [T2Space M₀] [SigmaCompactSpace M₀] :
    ∃ η : ℕ → M₀ → ℝ, IsSpatialExhaustionCutoffs I η := by
  obtain ⟨η, hη_sm, hη_supp, hη_bd, hη_one⟩ := exists_smooth_proper_cutoff_exhaustion I (M₀ := M₀)
  refine ⟨η, fun k ↦ (hη_sm k).of_le (by simp), hη_supp, hη_bd, fun y ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hη_one {y} isCompact_singleton
  exact tendsto_atTop_of_eventually_const fun k hk ↦ (hk₀ k hk y rfl).1

end SliceContinuity

/-! ### 3. Global Non-Compact & Compact ADM Cauchy Flux Conservation Theorems -/

section GlobalConservation

/-- **General Global Non-Compact ADM Cauchy Flux Conservation (`main.tex:764–798`)**:
On any boundaryless ADM spacetime `(M₀ × ℝ, admSpacetimeMetric α hα β γ)` (`M₀` compact or
non-compact), if a `C¹` vector field `J` satisfies `div_g J = 0` everywhere, has finite integrable
and continuous slice flux `F(t) = ∫_{Σ_t} g(J, nHyp) vol_t`, locally integrable absolute flux
`∫_{Σ_t} |g(J, nHyp)| vol_t`, and admits a smooth compactly supported spatial cutoff exhaustion
`η_k` whose lateral boundary flux leakage vanishes as `k → ∞` against every `C¹_c(ℝ)` temporal
test function `χ`, then total flux is conserved across all Cauchy slices `Σ_{t₁}, Σ_{t₂}`:
`∫_{Σ_{t₂}} g(J, nHyp) vol_{t₂} = ∫_{Σ_{t₁}} g(J, nHyp) vol_{t₁}`. -/
theorem global_cauchy_flux_conserved_adm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {J : ∀ p : M₀ × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J))
    (hdiv : ∀ p : M₀ × ℝ,
      spacetimeDivergence (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) J p = 0)
    (hF_int : ∀ t : ℝ, Integrable (fun y : M₀ ↦
      admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t) (J (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t)))
      (admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume)
    (hF_cont : Continuous (fun t : ℝ ↦ ∫ y : M₀,
      admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t) (J (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t))
      ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume))
    (hF_abs_intOn : ∀ (a b : ℝ), IntegrableOn (fun t : ℝ ↦ ∫ y : M₀,
      |admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t) (J (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t))|
      ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume) (Icc a b))
    (h_leak : ∃ η : ℕ → M₀ → ℝ, IsSpatialExhaustionCutoffs I η ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ →
        Tendsto (fun k ↦ ∫ t : ℝ, χ t * (∫ y : M₀,
          α (y, t) * mvfderiv I (η k) y
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
          ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume)) atTop (𝓝 0))
    (t₁ t₂ : ℝ) :
    let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
    let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
    let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
    (∫ y : M₀, g (y, t₂) (J (y, t₂)) (nHyp (y, t₂)) ∂(gt t₂).volume) =
      ∫ y : M₀, g (y, t₁) (J (y, t₁)) (nHyp (y, t₁)) ∂(gt t₁).volume := by
  intro g gt nHyp
  obtain ⟨η, ⟨hη_sm, hη_supp, hη_bd, hη_lim⟩, hleak_χ⟩ := h_leak
  let F : ℝ → ℝ := fun t ↦ ∫ y : M₀, g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume
  refine eq_const_of_integral_deriv_mul_eq_zero hF_cont (fun χ hχ_sm hχ_supp ↦ ?_) t₁ t₂
  obtain ⟨R, hR⟩ := hχ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hχ_supp_Icc : tsupport χ ⊆ Icc (-R) R := by
    intro t ht
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    exact hmem
  let Fk (k : ℕ) (t : ℝ) : ℝ :=
    ∫ y : M₀, η k y * g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume
  have h_bal (k : ℕ) :
      (∫ t : ℝ, deriv χ t * Fk k t) +
        (∫ t : ℝ, χ t * (∫ y : M₀, α (y, t) * mvfderiv I (η k) y
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
          ∂(gt t).volume)) = 0 :=
    adm_cutoff_balance_identity hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm hdiv
      (hη_sm k) (hη_supp k) hχ_sm hχ_supp
  have hFk_tend (t : ℝ) : Tendsto (fun k ↦ Fk k t) atTop (𝓝 (F t)) := by
    let φ := fun y : M₀ ↦ g (y, t) (J (y, t)) (nHyp (y, t))
    refine tendsto_integral_of_dominated_convergence (fun y ↦ |φ y|) ?_
      ((hF_int t).abs) ?_ ?_
    · intro k
      have hcont_k : Continuous (fun y ↦ η k y * φ y) := by
        have hg_cont : Continuous (fun p : M₀ × ℝ ↦
            α p * NormedSpace.fromTangentSpace p.2
              (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2) :=
          hα_sm.continuous.mul (continuous_snd_adm hJ_sm)
        have hφ_cont : Continuous φ := by
          have heq : φ = fun y ↦ α (y, t) * NormedSpace.fromTangentSpace t
              (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).2 :=
            funext fun y ↦ admSpacetimeMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm
              hγ_pos hγ_sm (y, t) (J (y, t))
          rw [heq]
          exact hg_cont.comp (continuous_id.prodMk continuous_const)
        exact (hη_sm k).continuous.mul hφ_cont
      exact hcont_k.aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_bd k y).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hη_bd k y).2
    · exact Filter.Eventually.of_forall fun y ↦ by
        simpa using (hη_lim y).mul_const (φ y)
  have hFk_cont (k : ℕ) : Continuous (Fk k) := by
    have hψ_cont : Continuous (fun p : M₀ × ℝ ↦
        η k p.1 * (α p * NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2)) :=
      ((hη_sm k).continuous.comp continuous_fst).mul
        (hα_sm.continuous.mul (continuous_snd_adm hJ_sm))
    rw [continuous_iff_continuousAt]
    intro t₀
    have hcon := continuousOn_admSlice_integral_of_spatialCompact hγ_symm hγ_pos hγ_sm hψ_cont
      (hη_supp k).isCompact (a := t₀ - 1) (b := t₀ + 1) fun t _ y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hcon' : ContinuousOn (Fk k) (Icc (t₀ - 1) (t₀ + 1)) := by
      refine hcon.congr fun t _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [g, nHyp]
      rw [admSpacetimeMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm]
    exact hcon'.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hχd_out : ∀ t ∉ Icc (-R) R, deriv χ t = 0 := by
    intro t ht
    have h_ev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono ((isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds
        fun hmem ↦ ht (hχ_supp_Icc hmem)) fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
    rw [h_ev.deriv_eq, deriv_const]
  by_cases hR_le : -R ≤ R
  · obtain ⟨tmax, _, htmax⟩ :=
      (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn ⟨(0 : ℝ), ⟨by linarith, by linarith⟩⟩
        (hχ_sm.continuous_deriv le_rfl).abs.continuousOn
    let Mχ : ℝ := |deriv χ tmax|
    let B : ℝ → ℝ := (Icc (-R) R).indicator fun t ↦ Mχ * ∫ y : M₀,
      |g (y, t) (J (y, t)) (nHyp (y, t))| ∂(gt t).volume
    have hB_int : Integrable B volume :=
      IntegrableOn.integrable_indicator ((hF_abs_intOn (-R) R).const_mul Mχ) measurableSet_Icc
    have h_int_tend : Tendsto (fun k ↦ ∫ t : ℝ, deriv χ t * Fk k t) atTop
        (𝓝 (∫ t : ℝ, deriv χ t * F t)) := by
      refine tendsto_integral_of_dominated_convergence B
        (fun k ↦ ((hχ_sm.continuous_deriv le_rfl).mul (hFk_cont k)).aestronglyMeasurable)
        hB_int ?_ (Filter.Eventually.of_forall fun t ↦ (hFk_tend t).const_mul (deriv χ t))
      intro k
      refine Filter.Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ Icc (-R) R
      · dsimp only [B]
        rw [indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
        have hFk_le :
            |Fk k t| ≤ ∫ y : M₀, |g (y, t) (J (y, t)) (nHyp (y, t))| ∂(gt t).volume := by
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y ↦ abs_nonneg _) (hF_int t).abs
            (Filter.Eventually.of_forall fun y ↦ ?_))
          dsimp only
          rw [abs_mul, abs_of_nonneg (hη_bd k y).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hη_bd k y).2
        exact mul_le_mul (htmax ht) hFk_le (abs_nonneg _) (abs_nonneg _)
      · dsimp only [B]
        rw [indicator_of_notMem ht, hχd_out t ht, zero_mul, norm_zero]
    have h0_tend : Tendsto (fun k ↦ (∫ t : ℝ, deriv χ t * Fk k t) +
        (∫ t : ℝ, χ t * (∫ y : M₀, α (y, t) * mvfderiv I (η k) y
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
          ∂(gt t).volume))) atTop (𝓝 ((∫ t : ℝ, deriv χ t * F t) + 0)) :=
      h_int_tend.add (hleak_χ χ hχ_sm hχ_supp)
    have h0_const : Tendsto (fun k ↦ (∫ t : ℝ, deriv χ t * Fk k t) +
        (∫ t : ℝ, χ t * (∫ y : M₀, α (y, t) * mvfderiv I (η k) y
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
          ∂(gt t).volume))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (h_bal k).symm
    simpa only [add_zero] using tendsto_nhds_unique h0_tend h0_const
  · have h0 : Icc (-R) R = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hR_le)
    have ht0 : ∀ t, deriv χ t = 0 := fun t ↦ by
      have hmem : t ∉ tsupport χ := fun hm ↦ by
        have h := hχ_supp_Icc hm; rw [h0] at h; exact h
      have h_ev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono ((isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds hmem)
          fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
      rw [h_ev.deriv_eq, deriv_const]
    simp only [ht0, zero_mul, integral_zero]

private lemma continuous_admMetric_apply_admUnitNormal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {J : ∀ p : M₀ × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J)) :
    Continuous (fun p : M₀ × ℝ ↦
      admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm p (J p)
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p)) := by
  have heq : (fun p : M₀ × ℝ ↦
        admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm p (J p)
          (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p)) =
      fun p ↦ α p * NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (J p)).2 :=
    funext fun p ↦ admSpacetimeMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p
      (J p)
  rw [heq]
  exact hα_sm.continuous.mul (continuous_snd_adm hJ_sm)

/-- **Global Non-Compact ADM Cauchy Flux Conservation for Spatially Compactly Supported Fields**:
On any boundaryless ADM spacetime `(M₀ × ℝ, admSpacetimeMetric ...)` (`M₀` compact or non-compact),
if `J` is `C¹` with `div_g J = 0` and on every bounded time interval `[a, b]` there is a compact
spatial set `K₀ ⊆ M₀` outside which `J(y, t) = 0`, then total Cauchy flux is conserved
across all times `t₁, t₂ ∈ ℝ` with zero decay, continuity, or exhaustion hypotheses. -/
theorem global_cauchy_flux_conserved_adm_of_spatialCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {J : ∀ p : M₀ × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J))
    (hdiv : ∀ p : M₀ × ℝ,
      spacetimeDivergence (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) J p = 0)
    (hJ_supp : ∀ a b : ℝ, ∃ K₀ : Set M₀, IsCompact K₀ ∧ ∀ t ∈ Icc a b, ∀ y ∉ K₀, J (y, t) = 0)
    (t₁ t₂ : ℝ) :
    let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
    let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
    let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
    (∫ y : M₀, g (y, t₂) (J (y, t₂)) (nHyp (y, t₂)) ∂(gt t₂).volume) =
      ∫ y : M₀, g (y, t₁) (J (y, t₁)) (nHyp (y, t₁)) ∂(gt t₁).volume := by
  intro g gt nHyp
  have hg_cont : Continuous (fun p : M₀ × ℝ ↦ g p (J p) (nHyp p)) :=
    continuous_admMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm
  have hF_int : ∀ t : ℝ, Integrable (fun y : M₀ ↦ g (y, t) (J (y, t)) (nHyp (y, t)))
      (gt t).volume := by
    intro t
    obtain ⟨K₀, hK₀_cmp, hK₀⟩ := hJ_supp t t
    refine (hg_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₀_cmp fun y hy ↦ by
        by_contra hyK
        exact hy (by dsimp; rw [hK₀ t (left_mem_Icc.mpr le_rfl) y hyK, map_zero, zero_apply]))
  have hF_cont : Continuous (fun t : ℝ ↦
      ∫ y : M₀, g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨K₀, hK₀_cmp, hK₀⟩ := hJ_supp (t₀ - 1) (t₀ + 1)
    have hcon := continuousOn_admSlice_integral_of_spatialCompact hγ_symm hγ_pos hγ_sm hg_cont
      hK₀_cmp (a := t₀ - 1) (b := t₀ + 1) fun t ht y hyK ↦ by
        dsimp only [g, nHyp]
        rw [hK₀ t ht y hyK, map_zero, zero_apply]
    exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hF_abs_intOn : ∀ a b : ℝ, IntegrableOn (fun t : ℝ ↦
      ∫ y : M₀, |g (y, t) (J (y, t)) (nHyp (y, t))| ∂(gt t).volume) (Icc a b) := by
    intro a b
    obtain ⟨K₀, hK₀_cmp, hK₀⟩ := hJ_supp a b
    have hcon := continuousOn_admSlice_integral_of_spatialCompact hγ_symm hγ_pos hγ_sm hg_cont.abs
      hK₀_cmp (a := a) (b := b) fun t ht y hyK ↦ by
        dsimp only [g, nHyp]; rw [hK₀ t ht y hyK, map_zero, zero_apply, abs_zero]
    exact hcon.integrableOn_Icc
  obtain ⟨η, hη_sm, hη_supp, hη_bd, hη_one⟩ := exists_smooth_proper_cutoff_exhaustion I (M₀ := M₀)
  refine global_cauchy_flux_conserved_adm hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm hdiv
    hF_int hF_cont hF_abs_intOn ⟨η, ⟨fun k ↦ (hη_sm k).of_le (by simp), hη_supp, hη_bd, fun y ↦ by
      obtain ⟨k₀, hk₀⟩ := hη_one {y} isCompact_singleton
      exact tendsto_atTop_of_eventually_const fun k hk ↦ (hk₀ k hk y rfl).1⟩,
    fun χ hχ_sm hχ_supp ↦ ?_⟩ t₁ t₂
  obtain ⟨R, hR⟩ := hχ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hχ_supp_Icc : tsupport χ ⊆ Icc (-R) R := fun t ht ↦ by
    have hmem := hR ht
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
  obtain ⟨K₀, hK₀_cmp, hK₀⟩ := hJ_supp (-R) R
  obtain ⟨k₀, hk₀⟩ := hη_one K₀ hK₀_cmp
  refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
  have h_all : ∀ t : ℝ, χ t * (∫ y : M₀, α (y, t) * mvfderiv I (η k) y
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
      ∂(gt t).volume) = 0 := fun t ↦ by
    by_cases ht : t ∈ Icc (-R) R
    · have hzero_y : (fun y : M₀ ↦ α (y, t) * mvfderiv I (η k) y
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1) = 0 := by
        ext y
        by_cases hyK : y ∈ K₀
        · simp [(hk₀ k hk y hyK).2]
        · simp only [hK₀ t ht y hyK, map_zero, Prod.fst_zero, mul_zero, Pi.zero_apply]
      rw [hzero_y]; simp
    · have hχ0 : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hχ_supp_Icc hmem)
      simp [hχ0]
  dsimp only [gt] at h_all
  rw [show (fun t : ℝ ↦ χ t * ∫ y : M₀, α (y, t) * mvfderiv I (η k) y
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t) (J (y, t))).1
      ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume) = fun _ ↦ 0 from funext h_all]
  exact integral_zero _ _

/-- **Global ADM Cauchy Flux Conservation on Compact Spatial Manifolds (`[CompactSpace M₀]`)**:
On any compact boundaryless spatial slice `M₀`, every `C¹` divergence-free vector field `J` on
`(M₀ × ℝ, admSpacetimeMetric α hα β γ)` has conserved total Cauchy flux
`∫_{Σ_{t₂}} g(J, nHyp) vol_{t₂} = ∫_{Σ_{t₁}} g(J, nHyp) vol_{t₁}` with zero decay or support
hypotheses. -/
theorem global_cauchy_flux_conserved_adm_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀] [CompactSpace M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {J : ∀ p : M₀ × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1 (T% J))
    (hdiv : ∀ p : M₀ × ℝ,
      spacetimeDivergence (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) J p = 0)
    (t₁ t₂ : ℝ) :
    let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
    let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
    let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
    (∫ y : M₀, g (y, t₂) (J (y, t₂)) (nHyp (y, t₂)) ∂(gt t₂).volume) =
      ∫ y : M₀, g (y, t₁) (J (y, t₁)) (nHyp (y, t₁)) ∂(gt t₁).volume :=
  global_cauchy_flux_conserved_adm_of_spatialCompact hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm hdiv
    (fun _ _ ↦ ⟨univ, isCompact_univ, fun _ _ _ hy ↦ absurd (mem_univ _) hy⟩) t₁ t₂

end GlobalConservation

/-! ### 4. Global `cauchyParticleFlux` Conservation for Mass-Shell Fokker–Planck Solutions -/

section ParticleFluxConservation

/-- **General Non-Compact Cauchy Particle-Flux Conservation (`main.tex:764–798`)**:
Combining `div_particleCurrent_eq_zero` (Theorem 13) with `global_cauchy_flux_conserved_adm`, any
`C¹` mass-shell Fokker–Planck solution `f` on `(M₀ × ℝ, admSpacetimeMetric ...)` whose particle
current `𝒥` has finite slice particle number and vanishing spatial exhaustion leakage satisfies
`𝓝(Σ_{t₂}) = 𝓝(Σ_{t₁})` (`cauchyParticleFlux` conservation) with respect to the intrinsic slice
Riemannian volume measures `(admSliceMetric ... t).volume` and past-directed unit normals
`admUnitNormal`. -/
theorem global_cauchy_particle_flux_conserved {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀] [MeasurableSpace E] [BorelSpace E]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (hn : Module.finrank ℝ E = n)
    {o : TauCeti.Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (M₀ × ℝ) (Fin (1 + n))}
    (hne : ∀ p : M₀ × ℝ, Nonempty (RestrictedFrameFiber
      (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) o p))
    {b_of : (p : M₀ × ℝ) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hb_of : ∀ p : M₀ × ℝ, IsOrthochronousFrame
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) n p (b_of p))
    {m σ : ℝ} (hm : 0 < m)
    (f : TotalSpace (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) (M := M₀ × ℝ)) → ℝ)
    (hf_int : ∀ (p : M₀ × ℝ) (α' : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m p ↦ α' w.1 * f ⟨p, w.1⟩)
        (massShellHyperbolicMeasure
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm p))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) (o := o)
      (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) m σ f)
    {C_dom p_dom : M₀ × ℝ → ℝ} {U_dom : M₀ × ℝ → Set (M₀ × ℝ)}
    (hU_dom : ∀ p, U_dom p ∈ 𝓝 p) (hp_dom : ∀ p, (n : ℝ) + 1 < p_dom p)
    (hΦ_c1 : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
        (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
          (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2))
    (hΦ_dom : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ‖fderiv ℝ (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
          (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
            (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2)‖ ≤
        C_dom p * (-admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm q
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm q) v.1) ^ (-p_dom p))
    (hf_c2 : ∀ p, ContDiff ℝ 2 (fun z : E × ℝ ↦ f ⟨p, z⟩))
    (hW_int : ∀ p (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
        (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (hb_of p) hm w').1⟩) i) volume)
    (hdW_int : ∀ p (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (hb_of p) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1
      (T% (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int)))
    (hF_int : ∀ t : ℝ, Integrable (fun y : M₀ ↦
      admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t)
        (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
          (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t)))
      (admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume)
    (hF_cont : Continuous (fun t : ℝ ↦ ∫ y : M₀,
      admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t)
        (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
          (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t))
      ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume))
    (hF_abs_intOn : ∀ (a b : ℝ), IntegrableOn (fun t : ℝ ↦ ∫ y : M₀,
      |admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, t)
        (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
          (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int (y, t))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm (y, t))|
      ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume) (Icc a b))
    (h_leak : ∃ η : ℕ → M₀ → ℝ, IsSpatialExhaustionCutoffs I η ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ →
        Tendsto (fun k ↦ ∫ t : ℝ, χ t * (∫ y : M₀,
          α (y, t) * mvfderiv I (η k) y (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, t)
            (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
              (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
              (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
              (y, t))).1
          ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume)) atTop (𝓝 0))
    (t₁ t₂ : ℝ) :
    cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₂).volume.map (fun y ↦ (y, t₂)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) =
      cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₁).volume.map (fun y ↦ (y, t₁)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) := by
  let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
  let hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
  let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let J := particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int
  have hdiv : ∀ p : M₀ × ℝ, spacetimeDivergence g J p = 0 := fun p ↦
    (div_particleCurrent_eq_zero hm (hne p) (hb_of p) f hf_int hfp (hU_dom p) (hp_dom p)
      (hΦ_c1 p) (hΦ_dom p) (hf_c2 p) (hW_int p) (hdW_int p)).2
  have hcon := global_cauchy_flux_conserved_adm hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm hdiv
    hF_int hF_cont hF_abs_intOn h_leak t₁ t₂
  have hmap (t : ℝ) :
      cauchyParticleFlux g (hg := hg) (τ_or := τ_or) hm f hf_int
          ((gt t).volume.map (fun y ↦ (y, t))) nHyp =
        ∫ y : M₀, g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume := by
    have hm_em : Measurable (fun y : M₀ ↦ (y, t)) := measurable_id.prodMk measurable_const
    have hcont : Continuous (fun p : M₀ × ℝ ↦ g p (J p) (nHyp p)) :=
      continuous_admMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm
    rw [cauchyParticleFlux_def, MeasureTheory.integral_map hm_em.aemeasurable
      hcont.aestronglyMeasurable]
  rw [hmap t₂, hmap t₁]
  exact hcon

/-- **Spatially Compact-Support Cauchy Particle-Flux Conservation (`main.tex:764–798`)**:
Combining `div_particleCurrent_eq_zero` (Theorem 13) with
`global_cauchy_flux_conserved_adm_of_spatialCompact`, any `C¹` mass-shell Fokker–Planck solution `f`
whose particle current vanishes outside a compact spatial set on every bounded time interval
conserves `cauchyParticleFlux` across all Cauchy slices `Σ_{t₁}, Σ_{t₂}`. -/
theorem global_cauchy_particle_flux_conserved_of_spatialCompact {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀] [MeasurableSpace E] [BorelSpace E]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (hn : Module.finrank ℝ E = n)
    {o : TauCeti.Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (M₀ × ℝ) (Fin (1 + n))}
    (hne : ∀ p : M₀ × ℝ, Nonempty (RestrictedFrameFiber
      (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) o p))
    {b_of : (p : M₀ × ℝ) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hb_of : ∀ p : M₀ × ℝ, IsOrthochronousFrame
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) n p (b_of p))
    {m σ : ℝ} (hm : 0 < m)
    (f : TotalSpace (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) (M := M₀ × ℝ)) → ℝ)
    (hf_int : ∀ (p : M₀ × ℝ) (α' : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m p ↦ α' w.1 * f ⟨p, w.1⟩)
        (massShellHyperbolicMeasure
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm p))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) (o := o)
      (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) m σ f)
    {C_dom p_dom : M₀ × ℝ → ℝ} {U_dom : M₀ × ℝ → Set (M₀ × ℝ)}
    (hU_dom : ∀ p, U_dom p ∈ 𝓝 p) (hp_dom : ∀ p, (n : ℝ) + 1 < p_dom p)
    (hΦ_c1 : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
        (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
          (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2))
    (hΦ_dom : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ‖fderiv ℝ (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
          (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
            (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2)‖ ≤
        C_dom p * (-admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm q
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm q) v.1) ^ (-p_dom p))
    (hf_c2 : ∀ p, ContDiff ℝ 2 (fun z : E × ℝ ↦ f ⟨p, z⟩))
    (hW_int : ∀ p (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
        (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (hb_of p) hm w').1⟩) i) volume)
    (hdW_int : ∀ p (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (hb_of p) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1
      (T% (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int)))
    (hJ_supp : ∀ a b : ℝ, ∃ K₀ : Set M₀, IsCompact K₀ ∧ ∀ t ∈ Icc a b, ∀ y ∉ K₀,
      particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int (y, t) = 0)
    (t₁ t₂ : ℝ) :
    cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₂).volume.map (fun y ↦ (y, t₂)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) =
      cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₁).volume.map (fun y ↦ (y, t₁)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) := by
  let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
  let hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
  let nHyp := admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
  let J := particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int
  have hdiv : ∀ p : M₀ × ℝ, spacetimeDivergence g J p = 0 := fun p ↦
    (div_particleCurrent_eq_zero hm (hne p) (hb_of p) f hf_int hfp (hU_dom p) (hp_dom p)
      (hΦ_c1 p) (hΦ_dom p) (hf_c2 p) (hW_int p) (hdW_int p)).2
  have hcon := global_cauchy_flux_conserved_adm_of_spatialCompact
    hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm hdiv hJ_supp t₁ t₂
  have hmap (t : ℝ) :
      cauchyParticleFlux g (hg := hg) (τ_or := τ_or) hm f hf_int
          ((gt t).volume.map (fun y ↦ (y, t))) nHyp =
        ∫ y : M₀, g (y, t) (J (y, t)) (nHyp (y, t)) ∂(gt t).volume := by
    have hm_em : Measurable (fun y : M₀ ↦ (y, t)) := measurable_id.prodMk measurable_const
    have hcont : Continuous (fun p : M₀ × ℝ ↦ g p (J p) (nHyp p)) :=
      continuous_admMetric_apply_admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm hJ_sm
    rw [cauchyParticleFlux_def, MeasureTheory.integral_map hm_em.aemeasurable
      hcont.aestronglyMeasurable]
  rw [hmap t₂, hmap t₁]
  exact hcon

/-- **Compact-Slice Cauchy Particle-Flux Conservation (`[CompactSpace M₀]`)**:
Combining `div_particleCurrent_eq_zero` (Theorem 13) with
`global_cauchy_flux_conserved_adm_of_compactSpace`, any `C¹` Fokker–Planck solution on a spatially
compact boundaryless ADM spacetime conserves `cauchyParticleFlux` across all cosmic time slices
with zero flux-integrability, continuity, or boundary-leakage hypotheses. -/
theorem global_cauchy_particle_flux_conserved_of_compactSpace {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [I.Boundaryless] [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀]
    [SecondCountableTopology M₀] [SigmaCompactSpace M₀] [CompactSpace M₀]
    [MeasurableSpace E] [BorelSpace E]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (hn : Module.finrank ℝ E = n)
    {o : TauCeti.Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (M₀ × ℝ) (Fin (1 + n))}
    (hne : ∀ p : M₀ × ℝ, Nonempty (RestrictedFrameFiber
      (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) o p))
    {b_of : (p : M₀ × ℝ) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}
    (hb_of : ∀ p : M₀ × ℝ, IsOrthochronousFrame
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) n p (b_of p))
    {m σ : ℝ} (hm : 0 < m)
    (f : TotalSpace (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) (M := M₀ × ℝ)) → ℝ)
    (hf_int : ∀ (p : M₀ × ℝ) (α' : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m p ↦ α' w.1 * f ⟨p, w.1⟩)
        (massShellHyperbolicMeasure
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm p))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
      (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) (o := o)
      (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) m σ f)
    {C_dom p_dom : M₀ × ℝ → ℝ} {U_dom : M₀ × ℝ → Set (M₀ × ℝ)}
    (hU_dom : ∀ p, U_dom p ∈ 𝓝 p) (hp_dom : ∀ p, (n : ℝ) + 1 < p_dom p)
    (hΦ_c1 : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
        (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
          (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2))
    (hΦ_dom : ∀ p, ∀ q ∈ U_dom p, ∀ v : MassShellFiber
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) m q,
      ‖fderiv ℝ (chartTrivializedScalar (I := I.prod 𝓘(ℝ, ℝ)) p f)
          (extChartAt (I.prod 𝓘(ℝ, ℝ)) p q,
            (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ⟨q, v.1⟩).2)‖ ≤
        C_dom p * (-admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm q
          (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm q) v.1) ^ (-p_dom p))
    (hf_c2 : ∀ p, ContDiff ℝ 2 (fun z : E × ℝ ↦ f ⟨p, z⟩))
    (hW_int : ∀ p (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
        (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (hb_of p) hm w').1⟩) i) volume)
    (hdW_int : ∀ p (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨p, (massShellCoordHomeomorph
          (hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
          (hb_of p) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hJ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent 1
      (T% (particleCurrentVec (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int)))
    (t₁ t₂ : ℝ) :
    cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₂).volume.map (fun y ↦ (y, t₂)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) =
      cauchyParticleFlux (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm)
        (hg := hn ▸ isLorentzianMetric_admSpacetimeMetric hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm)
        (τ_or := admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) hm f hf_int
        (((admSliceMetric γ hγ_symm hγ_pos hγ_sm) t₁).volume.map (fun y ↦ (y, t₁)))
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm) :=
  global_cauchy_particle_flux_conserved_of_spatialCompact hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm
    hn hne hb_of hm f hf_int hfp hU_dom hp_dom hΦ_c1 hΦ_dom hf_c2 hW_int hdW_int hJ_sm
    (fun _ _ ↦ ⟨univ, isCompact_univ, fun _ _ _ hy ↦ absurd (mem_univ _) hy⟩) t₁ t₂

end ParticleFluxConservation

/-! ### 5. Instantiation of General ADM Slices on `DeSitterSpace n` -/

section DeSitterAdmBridge

/-- Spatial flat-FLRW / de Sitter slice bilinear form `e^{2 H t} δ_{ij}` on `(Fin n → ℝ) × ℝ`. -/
@[expose] def deSitterAdmGamma (n : ℕ) (H : ℝ) (p : (Fin n → ℝ) × ℝ) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1 →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1 →L[ℝ] ℝ :=
  Real.exp (2 * H * p.2) •
    ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

/-- Coordinate evaluation of `deSitterAdmGamma`. -/
theorem deSitterAdmGamma_apply (n : ℕ) (H : ℝ) (p : (Fin n → ℝ) × ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1) :
    deSitterAdmGamma n H p v w = Real.exp (2 * H * p.2) * ∑ i : Fin n, v i * w i := by
  let g0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    Real.exp (2 * H * p.2) •
      ∑ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
  let v' : Fin n → ℝ := v
  let w' : Fin n → ℝ := w
  change g0 v' w' = Real.exp (2 * H * p.2) * ∑ i : Fin n, v' i * w' i
  simp only [g0, smul_apply, smul_eq_mul, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

/-- Symmetry of `deSitterAdmGamma`. -/
theorem deSitterAdmGamma_symm (n : ℕ) (H : ℝ) (p : (Fin n → ℝ) × ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1) :
    deSitterAdmGamma n H p v w = deSitterAdmGamma n H p w v := by
  rw [deSitterAdmGamma_apply, deSitterAdmGamma_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Positive definiteness of `deSitterAdmGamma`. -/
theorem deSitterAdmGamma_pos (n : ℕ) (H : ℝ) (p : (Fin n → ℝ) × ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1) (hv : v ≠ 0) :
    0 < deSitterAdmGamma n H p v v := by
  rw [deSitterAdmGamma_apply]
  let v' : Fin n → ℝ := v
  have hv' : v' ≠ 0 := hv
  have hsum : 0 < ∑ i : Fin n, v' i * v' i := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v' i₀ ≠ 0 := by
      by_contra hno; apply hv'; ext i; exact not_not.mp fun hi ↦ hno ⟨i, hi⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v' i))
      ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  exact mul_pos (Real.exp_pos _) hsum

/-- Smoothness of `deSitterAdmGamma`. -/
theorem deSitterAdmGamma_contMDiff (n : ℕ) (H : ℝ) :
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
      (fun p : (Fin n → ℝ) × ℝ ↦
        TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
          (E := fun x : Fin n → ℝ ↦
            TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ)
          p.1 (deSitterAdmGamma n H p)) := by
  let raw : (Fin n → ℝ) × ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    fun p ↦ deSitterAdmGamma n H p
  have hexp : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (2 * H * t)) :=
    (contDiff_const.mul contDiff_id).exp
  have hraw : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ∞ raw := by
    dsimp only [raw, deSitterAdmGamma]
    exact (hexp.contMDiff.comp contMDiff_snd).smul contMDiff_const
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_fst, (hraw p₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  change ((trivializationAt ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (fun x : Fin n → ℝ ↦
      TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ) p₀.1)
    ⟨p.1, deSitterAdmGamma n H p⟩).2 = raw p
  apply ContinuousLinearMap.ext; intro v
  apply ContinuousLinearMap.ext; intro w
  let v' : TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1 := v
  let w' : TangentSpace 𝓘(ℝ, Fin n → ℝ) p.1 := w
  change (((trivializationAt ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (fun x : Fin n → ℝ ↦
      TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ) p₀.1)
    ⟨p.1, deSitterAdmGamma n H p⟩).2 v' w') = raw p v w
  rw [hom_trivializationAt_apply,
    inCoordinates_apply_eq₂ (F₁ := Fin n → ℝ) (F₂ := Fin n → ℝ) (F₃ := ℝ)
      (E₁ := TangentSpace 𝓘(ℝ, Fin n → ℝ)) (E₂ := TangentSpace 𝓘(ℝ, Fin n → ℝ))
      (E₃ := fun _ : Fin n → ℝ ↦ ℝ) (by simp) (by simp) (by simp)]
  have htriv_symm (u : Fin n → ℝ) :
      (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) p₀.1).symm p.1 u = u := by
    let e := trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) p₀.1
    have hp : p.1 ∈ e.baseSet := by simp [e]
    have h := e.symm_apply_apply_mk hp u
    rwa [trivializationAt_model_space_apply] at h
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, htriv_symm]
  rfl

/-- **ADM Slice Measure on `DeSitterSpace n`**:
The general ADM spatial slice volume measure `(admSliceMetric (deSitterAdmGamma n H) ... t).volume`
pushed forward along `prependCoord t : (Fin n → ℝ) → DeSitterSpace n` equals
`deSitterCauchyMeasure n H t = (e^{n H t} • volume).map (prependCoord t)`. -/
theorem admSliceMetric_deSitter_volume_map_eq (n : ℕ) (H t : ℝ) :
    ((admSliceMetric (deSitterAdmGamma n H) (deSitterAdmGamma_symm n H)
        (deSitterAdmGamma_pos n H) (deSitterAdmGamma_contMDiff n H) t).volume).map
      (prependCoord t) = deSitterCauchyMeasure n H t := by
  let gt := admSliceMetric (deSitterAdmGamma n H) (deSitterAdmGamma_symm n H)
    (deSitterAdmGamma_pos n H) (deSitterAdmGamma_contMDiff n H) t
  have hm : gt.volume =
      ENNReal.ofReal (Real.exp ((n : ℝ) * H * t)) • (volume : Measure (Fin n → ℝ)) := by
    let b0 := Module.finBasis ℝ (Fin n → ℝ)
    have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    let bStd : Module.Basis (Fin (Module.finrank ℝ (Fin n → ℝ))) ℝ (Fin n → ℝ) :=
      (Pi.basisFun ℝ (Fin n)).reindex (finCongr hfin.symm)
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := bStd.equiv b0 (Equiv.refl _)
    have hbStd_haar : bStd.addHaar = (volume : Measure (Fin n → ℝ)) := by
      rw [Module.Basis.addHaar_reindex, (Pi.basisFun ℝ (Fin n)).addHaar_def,
        Module.Basis.parallelepiped_basisFun]
      have huniq := Measure.addHaarMeasure_unique (volume : Measure (Fin n → ℝ))
        (TopologicalSpace.PositiveCompacts.piIcc01 (Fin n))
      have hvol : (volume : Measure (Fin n → ℝ))
          (TopologicalSpace.PositiveCompacts.piIcc01 (Fin n)) = 1 := by
        change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
          (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = 1
        rw [Measure.pi_pi]
        simp
      rw [hvol, one_smul] at huniq
      exact huniq.symm
    have hL_haar : (volume : Measure (Fin n → ℝ)) =
        ENNReal.ofReal |LinearMap.det L.toLinearMap| • b0.addHaar := by
      have hb0_def : b0.addHaar = Measure.addHaarMeasure b0.parallelepiped := b0.addHaar_def
      rw [hb0_def, Measure.addHaarMeasure_unique (volume : Measure (Fin n → ℝ)) b0.parallelepiped]
      congr 1
      have hb_eq : b0 = bStd.map L := by ext k : 1; simp [L]
      have hmap_par : (b0.parallelepiped : Set (Fin n → ℝ)) =
          L.symm ⁻¹' (bStd.parallelepiped : Set (Fin n → ℝ)) := by
        rw [hb_eq, Module.Basis.parallelepiped_map]
        ext z
        simp only [Set.mem_preimage]
        exact ⟨fun ⟨w, hw, hweq⟩ ↦ by simpa [← hweq] using hw,
          fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩⟩
      rw [hmap_par, Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin n → ℝ)) L.symm,
        LinearEquiv.symm_symm, ← hbStd_haar, bStd.addHaar_def, Measure.addHaarMeasure_self,
        mul_one]
    have hdens : ∀ y : Fin n → ℝ,
        gt.chartVolumeDensity 0 y =
          |LinearMap.det L.toLinearMap| * Real.exp ((n : ℝ) * H * t) := by
      intro y
      let e := trivializationAt (Fin n → ℝ)
        (TangentSpace 𝓘(ℝ, Fin n → ℝ) : (Fin n → ℝ) → Type _) (0 : Fin n → ℝ)
      have hy : y ∈ e.baseSet := by simp [e]
      let b0_y := e.basisAt b0 hy
      let bStd_y := e.basisAt bStd hy
      have he_symm_apply : ∀ (u : Fin n → ℝ) (k : Fin n),
          (((e.linearEquivAt ℝ y hy).symm u : TangentSpace 𝓘(ℝ, Fin n → ℝ) y) : Fin n → ℝ) k =
            u k := by
        intro u k
        rw [Trivialization.linearEquivAt_symm_apply]
        have h := e.symm_apply_apply_mk hy u
        rw [trivializationAt_model_space_apply] at h
        exact congrFun h k
      have hB_toMat_det : (bStd_y.toMatrix b0_y).det = LinearMap.det L.toLinearMap := by
        have h : bStd_y.toMatrix b0_y = LinearMap.toMatrix bStd bStd L.toLinearMap := by
          ext i j
          simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, bStd_y, b0_y,
            Trivialization.basisAt, Module.Basis.map_apply, Module.Basis.map_repr, L,
            Module.Basis.equiv_apply, Equiv.refl_apply, LinearEquiv.trans_apply,
            LinearEquiv.symm_symm, LinearEquiv.coe_coe]
          rw [LinearEquiv.apply_symm_apply]
        rw [h, LinearMap.det_toMatrix]
      have hstd_mat :
          LinearMap.BilinForm.toMatrix bStd_y (gt y).toBilinForm =
            Real.exp (2 * H * t) • (1 : Matrix (Fin (Module.finrank ℝ (Fin n → ℝ)))
              (Fin (Module.finrank ℝ (Fin n → ℝ))) ℝ) := by
        ext i j
        dsimp only [gt]
        simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
          admSliceMetric_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, bStd_y,
          Trivialization.basisAt, Module.Basis.map_apply]
        rw [deSitterAdmGamma_apply]
        simp only [he_symm_apply, bStd, Module.Basis.reindex_apply, Pi.basisFun_apply]
        congr 1
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single ((finCongr hfin.symm).symm i)]
          · simp
          · intro b _ hb
            rw [Pi.single_eq_of_ne hb, mul_zero]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hbi : b = (finCongr hfin.symm).symm i
          · have hne : (finCongr hfin.symm).symm i ≠ (finCongr hfin.symm).symm j :=
              fun h ↦ hij ((finCongr hfin.symm).symm.injective h)
            rw [hbi, Pi.single_eq_of_ne hne, mul_zero]
          · rw [Pi.single_eq_of_ne hbi, zero_mul]
      have hdet_gram : (gt.chartGramMatrix 0 y).det =
          (LinearMap.det L.toLinearMap) ^ 2 * Real.exp (2 * ((n : ℝ) * H * t)) := by
        rw [gt.chartGramMatrix_eq_toMatrix 0 (by simp),
          ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix bStd_y b0_y (gt y).toBilinForm,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB_toMat_det, hstd_mat,
          Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hfin, ← Real.exp_nat_mul]
        rw [show (n : ℝ) * (2 * H * t) = 2 * ((n : ℝ) * H * t) by ring]
        ring
      rw [ContMDiffNondegenerateMetric.chartVolumeDensity_def, hdet_gram, abs_mul, abs_pow, sq_abs,
        abs_of_pos (Real.exp_pos _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        show 2 * ((n : ℝ) * H * t) = ((n : ℝ) * H * t) + ((n : ℝ) * H * t) by ring,
        Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    ext s hs
    have hs' : s ⊆ (chartAt (Fin n → ℝ) (0 : Fin n → ℝ)).source := by simp
    have hL := gt.setLIntegral_volume_of_subset hs' hs (fun _ ↦ 1)
    simp only [lintegral_one, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id, Set.image_id'] at hL
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hL
    have hL' : ∫⁻ y in s, ENNReal.ofReal (gt.chartVolumeDensity 0 y) * 1 ∂b0.addHaar =
        (ENNReal.ofReal (Real.exp ((n : ℝ) * H * t)) • (volume : Measure (Fin n → ℝ))) s := by
      have hsub : ∫⁻ y in s, ENNReal.ofReal (gt.chartVolumeDensity 0 y) * 1 ∂b0.addHaar =
          ∫⁻ _ in s, ENNReal.ofReal (|LinearMap.det L.toLinearMap| * Real.exp ((n : ℝ) * H * t))
            ∂b0.addHaar :=
        setLIntegral_congr_fun hs fun y _ ↦ by rw [hdens y, mul_one]
      rw [hsub, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        ENNReal.ofReal_mul (abs_nonneg _),
        mul_comm (ENNReal.ofReal |LinearMap.det L.toLinearMap|), mul_assoc]
      have hvol_s : ENNReal.ofReal |LinearMap.det L.toLinearMap| * b0.addHaar s = volume s := by
        have hv := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ s) hL_haar
        simpa [smul_apply, smul_eq_mul] using hv.symm
      rw [hvol_s, smul_apply, smul_eq_mul]
    rw [hL]
    convert hL'
    exact (show extChartAtMeasurableSpaceE = borel (Fin n → ℝ) from rfl).trans
      (@BorelSpace.measurable_eq (Fin n → ℝ) _ MeasurableSpace.pi inferInstance).symm
  rw [hm]
  rfl

end DeSitterAdmBridge

end Papers.arxiv_2403_12270
