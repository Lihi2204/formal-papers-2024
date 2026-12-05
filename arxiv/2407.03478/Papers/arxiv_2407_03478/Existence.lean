module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces
public import Papers.arxiv_2407_03478.KernelBasis
public import Papers.arxiv_2407_03478.Nonlinearity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2407_03478.AuxiliaryOperators
import Papers.arxiv_2407_03478.KernelAnalysis
import Papers.arxiv_2407_03478.MultiparameterBifurcation
import Papers.arxiv_2407_03478.RangeAnalysis
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Existence and Local Classification of Small-Amplitude Roll Waves (Theorem 1)

This module formalizes Theorem 1 (`\label{1st main theorem}` of `2_draft.tex`, `arXiv:2407.03478`),
establishing the existence, $\alpha$-factorized smooth branch representation, nontriviality
($\eta \neq 0$ for $\alpha \neq 0$), and full local solution classification of periodic
gravity-capillary roll wave solutions to the inclined viscous shallow water equations for every
parameter pair $(\gamma_\star, \kappa_\star) \in \mathfrak{E} \cup (-\mathfrak{E})$ on the adapted
torus $L = \mathfrak{l}(|\gamma_\star|, |\kappa_\star|)$, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_03478.existence_and_multiplicity_of_roll_waves_of_mem_admissibleRegion`
- `Papers.arxiv_2407_03478.existence_and_multiplicity_of_roll_waves`

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- Theorem 1 (`\label{1st main theorem}` and `\eqref{nontrivial solutions}`), proved in
  Section `\ref{subsection on conclusions}`:
  `existence_and_multiplicity_of_roll_waves_of_mem_admissibleRegion`,
  `existence_and_multiplicity_of_roll_waves`.

## Formalization Notes

None for the statements proved in this file; the abstract multiparameter bifurcation theorem used in
the proof incorporates the closedness hypothesis `IsClosed (Z : Set X)` documented in
`Papers.arxiv_2407_03478.MultiparameterBifurcation` and
`Papers/arxiv_2407_03478/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open Filter Topology MeasureTheory PeriodicBox
open scoped ContDiff

private lemma fderiv_shallowWater_at_zero {μ σ : ℝ} (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) × XSpace L → YSpace L := fun p ↦
      linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2
    fderiv ℝ f (lam, 0) =
      (linPParityEucl μ σ L lam).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L)) := by
  intro f
  have hL : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2)
      ((linPParityEucl μ σ L lam).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L))) (lam, 0) := by
    simpa only [map_zero, ContinuousLinearMap.smulRight_zero, add_zero] using
      hasFDerivAt_linPParityEucl μ σ L lam 0
  have hN := hasFDerivAt_nonlinNParityEucl_zero μ σ L lam
  have hsum : f = (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2) +
      (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ nonlinNParityEucl μ σ L q.1 q.2) := rfl
  have hadd := hL.add hN
  rw [add_zero, ← hsum] at hadd
  exact hadd.fderiv

private lemma shallowWater_d12_single_zero {μ σ : ℝ} (L : Fin 2 → ℝ)
    (lamStar : EuclideanSpace ℝ (Fin 2)) (v : XSpace L) :
    let f : EuclideanSpace ℝ (Fin 2) × XSpace L → YSpace L := fun p ↦
      linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single 0 1) =
      opPs L v := by
  intro f
  have hfun : (fun lam : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ f (lam, 0) (0, v)) =
      fun lam ↦ linPParityEucl μ σ L lam v := funext fun lam ↦ by
    rw [fderiv_shallowWater_at_zero]; rfl
  have hder : HasFDerivAt (fun lam ↦ linPParityEucl μ σ L lam v)
      ((ContinuousLinearMap.apply ℝ (YSpace L) v).comp
        (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) (opPs L) +
          ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) (opPt L)))
      lamStar :=
    (ContinuousLinearMap.apply ℝ (YSpace L) v).hasFDerivAt.comp lamStar
      (hasFDerivAt_linPParityEucl_param μ σ L lamStar)
  rw [hfun, hder.fderiv]; simp

private lemma shallowWater_d12_single_one {μ σ : ℝ} (L : Fin 2 → ℝ)
    (lamStar : EuclideanSpace ℝ (Fin 2)) (v : XSpace L) :
    let f : EuclideanSpace ℝ (Fin 2) × XSpace L → YSpace L := fun p ↦
      linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single 1 1) =
      opPt L v := by
  intro f
  have hfun : (fun lam : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ f (lam, 0) (0, v)) =
      fun lam ↦ linPParityEucl μ σ L lam v := funext fun lam ↦ by
    rw [fderiv_shallowWater_at_zero]; rfl
  have hder : HasFDerivAt (fun lam ↦ linPParityEucl μ σ L lam v)
      ((ContinuousLinearMap.apply ℝ (YSpace L) v).comp
        (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) (opPs L) +
          ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) (opPt L)))
      lamStar :=
    (ContinuousLinearMap.apply ℝ (YSpace L) v).hasFDerivAt.comp lamStar
      (hasFDerivAt_linPParityEucl_param μ σ L lamStar)
  rw [hfun, hder.fderiv]; simp

private lemma iSup_fin_two_span {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (g : Fin 2 → Y) :
    (⨆ j : Fin 2, Submodule.span ℝ {g j}) =
      Submodule.span ℝ {g 0} ⊔ Submodule.span ℝ {g 1} :=
  le_antisymm
    (iSup_le fun j ↦ by
      fin_cases j
      · exact le_sup_left
      · exact le_sup_right)
    (sup_le
      (le_iSup (fun j : Fin 2 ↦ Submodule.span ℝ {g j}) 0)
      (le_iSup (fun j : Fin 2 ↦ Submodule.span ℝ {g j}) 1))

private lemma exists_star_tube_Ioo {X : Type*} [TopologicalSpace X] {ε : ℝ} (hε : 0 < ε)
    {K : Set X} (hK : IsCompact K) {Ω : Set (ℝ × X)} (hΩ : IsOpen Ω)
    (hsub : Set.Icc (-ε) ε ×ˢ K ⊆ Ω) :
    ∃ (δ : ℝ) (V : Set X), 0 < δ ∧ IsOpen V ∧ K ⊆ V ∧
      Set.Ioo (-ε - δ) (ε + δ) ×ˢ V ⊆ Ω := by
  obtain ⟨U₀, V, hU₀, hV, hIcc_U₀, hK_V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc hK hΩ hsub
  have hcover : ∀ t : Set.Icc (-ε) ε, ∃ ρ > (0 : ℝ), Metric.ball t.1 (2 * ρ) ⊆ U₀ := fun t ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds (hIcc_U₀ t.2))
    exact ⟨r / 2, half_pos hr, by simpa only [mul_div_cancel₀ r two_ne_zero] using hball⟩
  choose ρ hρ_pos hρ_sub using hcover
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (-ε) ε ↦ Metric.ball t.1 (ρ t)) (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρ_pos ⟨t, ht⟩)⟩)
  have hs_ne : s.Nonempty := by
    have h0 := hs (show (0 : ℝ) ∈ Set.Icc (-ε) ε by constructor <;> linarith)
    rw [Set.mem_iUnion₂] at h0
    exact ⟨h0.choose, h0.choose_spec.1⟩
  let δ : ℝ := s.inf' hs_ne ρ
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hρ_pos t
  refine ⟨δ, V, hδ, hV, hK_V, fun ⟨α, v⟩ ⟨hα, hv⟩ ↦ hUV ⟨?_, hv⟩⟩
  let y : ℝ := max (-ε) (min ε α)
  have hy_Icc : y ∈ Set.Icc (-ε) ε := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hy_dist : dist α y < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    rcases le_total α (-ε) with h1 | h1 <;> rcases le_total α ε with h2 | h2
    · have hy_eq : y = -ε := max_eq_left (min_le_right ε α |>.trans h1)
      rw [hy_eq]; constructor <;> linarith [hα.1]
    · linarith
    · have hy_eq : y = α := by dsimp [y]; rw [min_eq_right h2, max_eq_right h1]
      rw [hy_eq]; constructor <;> linarith
    · have hy_eq : y = ε := by
        dsimp [y]; rw [min_eq_left h2, max_eq_right (by linarith)]
      rw [hy_eq]; constructor <;> linarith [hα.2]
  have hm := hs hy_Icc
  rw [Set.mem_iUnion₂] at hm
  rcases hm with ⟨t, hts, hyt⟩
  rw [Metric.mem_ball] at hyt
  have hδ_le : δ ≤ ρ t := Finset.inf'_le ρ hts
  have hdist_t : dist α t.1 < 2 * ρ t :=
    (dist_triangle α y t.1).trans_lt (by linarith [hy_dist, hyt, hδ_le])
  exact hρ_sub t hdist_t

private lemma smooth_factor_alpha_on_tube {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ε δ : ℝ} (hδ : 0 < δ) {K V : Set X} {Ω₀ : Set (ℝ × X)}
    (hΩ₀ : IsOpen Ω₀) (hUV : Set.Ioo (-ε - δ) (ε + δ) ×ˢ V ⊆ Ω₀)
    {F : ℝ × X → G} (hF : ContDiffOn ℝ ∞ F Ω₀) (hKV : K ⊆ V)
    (hF0 : ∀ v ∈ K, F (0, v) = 0) :
    let Ω_til : Set (ℝ × X) := Set.Ioo (-ε - δ) (ε + δ) ×ˢ V
    let Gfun : ℝ × X → G := fun p ↦ ∫ τ in (0 : ℝ)..1, fderiv ℝ F (τ * p.1, p.2) (1, 0)
    ContDiffOn ℝ ∞ Gfun Ω_til ∧
      ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, α • Gfun (α, v) = F (α, v) := by
  intro Ω_til Gfun
  let φ : (ℝ × X) × ℝ → ℝ × X := fun q ↦ (q.2 * q.1.1, q.1.2)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
  let Wset : Set ((ℝ × X) × ℝ) := φ ⁻¹' Ω₀
  have hWset : IsOpen Wset := hΩ₀.preimage hφ_cd.continuous
  let Fint : (ℝ × X) × ℝ → G := fun q ↦ fderiv ℝ F (φ q) (1, 0)
  have hFint_cd : ContDiffOn ℝ ∞ Fint Wset :=
    ((hF.fderiv_of_isOpen hΩ₀ (by simp)).comp hφ_cd.contDiffOn fun _ h ↦ h).clm_apply
      contDiffOn_const
  have hstar : ∀ α ∈ Set.Ioo (-ε - δ) (ε + δ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      τ * α ∈ Set.Ioo (-ε - δ) (ε + δ) := fun α hα τ hτ ↦ by
    rcases le_total 0 α with hα0 | hα0
    · constructor
      · have h0 : 0 ≤ τ * α := mul_nonneg hτ.1 hα0
        linarith [hα.1, hα.2, hα0]
      · exact (mul_le_of_le_one_left hα0 hτ.2).trans_lt hα.2
    · constructor
      · have hle : α ≤ τ * α := by
          have := mul_le_mul_of_nonpos_right hτ.2 hα0; simpa using this
        exact lt_of_lt_of_le hα.1 hle
      · have h0 : τ * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.1 hα0
        linarith [hα.1, hα.2, hα0]
  have hmem_W : ∀ p ∈ Ω_til, ∀ τ : unitInterval, (p, (τ : ℝ)) ∈ Wset := fun p hp τ ↦
    hUV ⟨hstar p.1 hp.1 (τ : ℝ) τ.2, hp.2⟩
  have hG_cd : ContDiffOn ℝ ∞ Gfun Ω_til := by
    rw [show Gfun = fun p ↦ ∫ τ : unitInterval, (1 : ℝ) • Fint (p, (τ : ℝ)) from funext fun p ↦ by
      simp only [Gfun, TauCeti.intervalIntegral_eq_integral_unitInterval, one_smul, Fint, φ]]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
      (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := ((↑) : unitInterval → ℝ)) (n := (⊤ : ℕ∞))
      (integrable_const 1) continuous_subtype_val hWset hFint_cd hmem_W
  refine ⟨hG_cd, fun α hα v hv ↦ ?_⟩
  let path : ℝ → ℝ × X := fun τ ↦ (τ * α, v)
  have hpath_cont : Continuous path := (continuous_id.mul continuous_const).prodMk continuous_const
  have hα_Ioo : α ∈ Set.Ioo (-ε - δ) (ε + δ) := ⟨by linarith [hα.1, hδ], by linarith [hα.2, hδ]⟩
  have hpath_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, path τ ∈ Ω₀ := fun τ hτ ↦
    hUV ⟨hstar α hα_Ioo τ hτ, hKV hv⟩
  have hcurve : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ F (t * α, v))
      (fderiv ℝ F (path τ) (α, 0)) τ := fun τ hτ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * α) α τ := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id τ).mul_const α
    exact (((hF.differentiableOn (by simp) _ (hpath_mem τ hτ)).differentiableAt
      (hΩ₀.mem_nhds (hpath_mem τ hτ))).hasFDerivAt).comp_hasDerivAt τ
        (hmul.prodMk (hasDerivAt_const τ v))
  have hcont_deriv : ContinuousOn (fun τ : ℝ ↦ fderiv ℝ F (path τ) (α, 0)) (Set.Icc 0 1) :=
    ((hF.continuousOn_fderiv_of_isOpen hΩ₀ (by simp)).comp hpath_cont.continuousOn
      fun τ hτ ↦ hpath_mem τ hτ).clm_apply continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hcurve τ (by simpa using hτ)) (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
  have hsmul_int : (∫ τ in (0 : ℝ)..1, fderiv ℝ F (path τ) (α, 0)) = α • Gfun (α, v) := by
    have hpt : ∀ τ : ℝ, fderiv ℝ F (path τ) (α, 0) = α • fderiv ℝ F (path τ) (1, 0) := fun τ ↦ by
      rw [← map_smul, show α • ((1 : ℝ), (0 : X)) = (α, 0) by simp [Prod.smul_mk]]
    simp only [hpt, Gfun, path, intervalIntegral.integral_smul]
  rw [← hsmul_int, hint]; simp [hF0 v hv]

private lemma exists_smooth_factor_alpha_on_tube {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ε δ : ℝ} (hδ : 0 < δ) {K V : Set X} {Ω₀ : Set (ℝ × X)}
    (hΩ₀ : IsOpen Ω₀) (hUV : Set.Ioo (-ε - δ) (ε + δ) ×ˢ V ⊆ Ω₀)
    {F : ℝ × X → G} (hF : ContDiffOn ℝ ∞ F Ω₀) (hKV : K ⊆ V)
    (hF0 : ∀ v ∈ K, F (0, v) = 0) :
    ∃ Gfun : ℝ × X → G,
      ContDiffOn ℝ ∞ Gfun (Set.Ioo (-ε - δ) (ε + δ) ×ˢ V) ∧
        ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, α • Gfun (α, v) = F (α, v) :=
  ⟨fun p ↦ ∫ τ in (0 : ℝ)..1, fderiv ℝ F (τ * p.1, p.2) (1, 0),
    smooth_factor_alpha_on_tube hδ hΩ₀ hUV hF hKV hF0⟩

private lemma nonempty_unit_sphere_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : Module.finrank ℝ E = 2) :
    {v : E | ‖v‖ = 1}.Nonempty := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

private lemma shallowWater_transverse_subset {μ σ γStar κStar : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γStar, κStar) ∈ admissibleRegion μ σ) :
    let L := periodVec μ σ γStar κStar
    let f : EuclideanSpace ℝ (Fin 2) × XSpace L → YSpace L := fun p ↦
      linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2
    let lamStar : EuclideanSpace ℝ (Fin 2) := paramToPair.symm (γStar, κStar)
    fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L) =
      linPParity μ σ L γStar κStar ∧
    {v ∈ (LinearMap.ker (linPParity μ σ L γStar κStar :
        XSpace L →ₗ[ℝ] YSpace L) : Set (XSpace L)) | v ≠ 0} ⊆
      bifurcationTransverseSet f lamStar := by
  intro L f lamStar
  have hD2_eq : fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L) =
      linPParity μ σ L γStar κStar := by
    rw [fderiv_shallowWater_at_zero]
    exact ContinuousLinearMap.ext fun x ↦ by simp [linPParityEucl_apply, lamStar]
  refine ⟨hD2_eq, ?_⟩
  obtain ⟨_, _, hPI⟩ := operator_P_I hμ hσ h
  rintro v ⟨hvE, hv0⟩
  rw [mem_bifurcationTransverseSet_iff, hD2_eq]
  have ⟨hc, _, hind⟩ := hPI v hvE hv0
  rw [fderiv_linPParityEucl_single_zero, fderiv_linPParityEucl_single_one] at hc hind
  let d12v : Fin 2 → YSpace L := fun j ↦
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single j 1)
  have hd12 : ∀ j : Fin 2, d12v j = ![opPs L v, opPt L v] j := fun j ↦ by
    fin_cases j
    · exact shallowWater_d12_single_zero L lamStar v
    · exact shallowWater_d12_single_one L lamStar v
  have hsup : (⨆ j : Fin 2, Submodule.span ℝ {d12v j}) =
      Submodule.span ℝ {opPs L v} ⊔ Submodule.span ℝ {opPt L v} := by
    simp_rw [hd12]; rw [iSup_fin_two_span]; rfl
  have hind' : iSupIndep (fun j : Fin 2 ↦ Submodule.span ℝ {d12v j}) := by
    simp_rw [hd12]
    have hfun : (fun j : Fin 2 ↦ Submodule.span ℝ {![opPs L v, opPt L v] j}) =
        ![Submodule.span ℝ {opPs L v}, Submodule.span ℝ {opPt L v}] := by
      ext j; fin_cases j <;> rfl
    rw [hfun]; exact hind
  exact ⟨hvE, hv0, hsup ▸ hc, hind'⟩

private lemma mem_zComplement_of_smooth_factor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Submodule ℝ X} (hZ_closed : IsClosed (Z : Set X))
    {ε : ℝ} (hε : 0 < ε) {K : Set X} {Ω : Set (ℝ × X)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Set.Icc (-ε) ε ×ˢ K ⊆ Ω) {W tildeX : ℝ × X → X}
    (htX_cd : ContDiffOn ℝ ∞ tildeX Ω)
    (htX_mul : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, α • tildeX (α, v) = W (α, v))
    (hW_Z : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, W (α, v) ∈ (Z : Set X)) :
    ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, tildeX (α, v) ∈ (Z : Set X) := by
  intro α hα v hv
  by_cases hα0 : α = 0
  · subst hα0
    have hseq : Tendsto (fun n : ℕ ↦ tildeX (ε / (n + 1 : ℝ), v)) atTop (𝓝 (tildeX (0, v))) := by
      have hcont_at : ContinuousAt (fun t : ℝ ↦ tildeX (t, v)) 0 :=
        ((htX_cd.continuousOn.continuousWithinAt
          (hΩ_sub ⟨⟨by linarith, by linarith⟩, hv⟩)).continuousAt
          (hΩ_open.mem_nhds (hΩ_sub ⟨⟨by linarith, by linarith⟩, hv⟩))).comp
          (continuousAt_id.prodMk continuousAt_const)
      have hdiv0 : Tendsto (fun n : ℕ ↦ ε / (n + 1 : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := tendsto_const_nhds (x := ε) |>.mul h1
        rw [show ε * (0 : ℝ) = 0 from by ring] at h2
        exact h2.congr fun n ↦ by ring
      exact hcont_at.tendsto.comp hdiv0
    refine hZ_closed.mem_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n + 1 := by linarith
    have ht_mem : ε / (n + 1 : ℝ) ∈ Set.Icc (-ε) ε :=
      ⟨by linarith [div_pos hε hn_pos], div_le_self hε.le hn_ge1⟩
    have ht_ne : ε / (n + 1 : ℝ) ≠ 0 := div_ne_zero hε.ne' hn_pos.ne'
    have hmul : tildeX (ε / (n + 1 : ℝ), v) = (ε / (n + 1 : ℝ))⁻¹ • W (ε / (n + 1 : ℝ), v) := by
      rw [← htX_mul _ ht_mem v hv, inv_smul_smul₀ ht_ne]
    rw [hmul]
    exact Z.smul_mem _ (hW_Z _ ht_mem v hv)
  · have hmul : tildeX (α, v) = α⁻¹ • W (α, v) := by
      rw [← htX_mul α hα v hv, inv_smul_smul₀ hα0]
    rw [hmul]
    exact Z.smul_mem _ (hW_Z α hα v hv)

private lemma rollWave_eta_ne_zero {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γStar, κStar) ∈ admissibleRegion μ σ)
    {v z : XSpace (periodVec μ σ γStar κStar)}
    (hvE : v ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γStar κStar) γStar κStar :
      XSpace (periodVec μ σ γStar κStar) →ₗ[ℝ] YSpace (periodVec μ σ γStar κStar)))
    (hv1 : ‖v‖ = 1) (hz : z ∈ zComplement μ σ γStar κStar) {α : ℝ} (hα0 : α ≠ 0) :
    α • v.2 + (α ^ 2) • z.2 ≠ 0 := by
  intro hη0
  have hv_ker := (mem_ker_linPParity_iff hμ (periodVec_pos hμ hσ h)).1 hvE
  have hproj_v : projQ μ σ γStar κStar v.2 = v.2 :=
    projQ_eq_self_of_mem_ker_opQParity hμ hσ h hv_ker.1
  have hproj_X : projQ μ σ γStar κStar z.2 = 0 := mem_zComplement_iff_projQ.1 hz
  have hproj_sum : α • v.2 = 0 := by
    have h0 := congrArg (projQ μ σ γStar κStar) hη0
    rw [map_add, map_smul, map_smul, hproj_v, hproj_X, smul_zero, add_zero, map_zero] at h0
    exact h0
  have hv2_ne : v.2 ≠ 0 := fun hv2 ↦ by
    have hv0 : v = 0 := by rw [hv_ker.2, hv2, map_zero]
    rw [hv0, norm_zero] at hv1
    norm_num at hv1
  exact absurd ((smul_eq_zero.mp hproj_sum).resolve_left hα0) hv2_ne

private lemma rollWave_local_classification {μ σ γStar κStar ε : ℝ} (L : Fin 2 → ℝ)
    (K : Set (XSpace L)) (U₁ : Set (EuclideanSpace ℝ (Fin 2) × XSpace L))
    (mathcalO : Set ((ℝ × ℝ) × XSpace L))
    (hO_eq : mathcalO = {q | (paramToPair.symm q.1, q.2) ∈ U₁})
    (Λ : ℝ × XSpace L → EuclideanSpace ℝ (Fin 2)) (W tildeX : ℝ × XSpace L → XSpace L)
    (tildeParam : ℝ × XSpace L → ℝ × ℝ)
    (hU₁_iff : ∀ p ∈ U₁,
      linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2 = 0 ↔
        p.2 = 0 ∨ ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
          p = (paramToPair.symm (γStar, κStar) + Λ (α, v), α • (v + W (α, v))))
    (htP_mul : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, α • tildeParam (α, v) = paramToPair (Λ (α, v)))
    (htX_mul : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K, α • tildeX (α, v) = W (α, v))
    (hpart1_pde : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
      SolvesTravelingShallowWater μ σ L
        (γStar + α * (tildeParam (α, v)).1) (κStar + α * (tildeParam (α, v)).2)
        (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1))
        (toXBarSurf L (α • v.2 + (α ^ 2) • (tildeX (α, v)).2))) :
    {p ∈ mathcalO |
      SolvesTravelingShallowWater μ σ L p.1.1 p.1.2 (toXBarVelo L p.2.1) (toXBarSurf L p.2.2)} =
      ({p : (ℝ × ℝ) × XSpace L | p.2 = 0} ∪
        {p : (ℝ × ℝ) × XSpace L | ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
          p = ((γStar + α * (tildeParam (α, v)).1, κStar + α * (tildeParam (α, v)).2),
            α • v + (α ^ 2) • tildeX (α, v))}) ∩ mathcalO := by
  ext ⟨⟨barGam, barKap⟩, barX⟩
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  refine ⟨fun ⟨hpO, hsol⟩ ↦ ?_, ?_⟩
  · have hpO' : (paramToPair.symm (barGam, barKap), barX) ∈ U₁ := by
      rw [hO_eq] at hpO; exact hpO
    have hsol_eucl : linPParityEucl μ σ L (paramToPair.symm (barGam, barKap)) barX +
        nonlinNParityEucl μ σ L (paramToPair.symm (barGam, barKap)) barX = 0 := by
      rw [← solvesTravelingShallowWater_toXBar_eucl_iff,
        paramToPair_symm_apply_zero, paramToPair_symm_apply_one]
      exact hsol
    rcases (hU₁_iff _ hpO').mp hsol_eucl with htriv | ⟨α, hα, v, hv, hpeq⟩
    · exact ⟨Or.inl htriv, hpO⟩
    · refine ⟨Or.inr ⟨α, hα, v, hv, Prod.ext ?_ ?_⟩, hpO⟩
      · have hlam_eq := congrArg (fun p ↦ paramToPair p.1) hpeq
        dsimp only at hlam_eq
        rw [paramToPair.apply_symm_apply, map_add, paramToPair.apply_symm_apply] at hlam_eq
        change (barGam, barKap) = (γStar, κStar) + paramToPair (Λ (α, v)) at hlam_eq
        rw [← htP_mul α hα v hv] at hlam_eq
        exact hlam_eq
      · have hx_eq := congrArg Prod.snd hpeq
        dsimp only at hx_eq
        rw [smul_add, ← htX_mul α hα v hv, smul_smul, ← sq] at hx_eq
        exact hx_eq
  · rintro ⟨htriv | ⟨α, hα, v, hv, hpeq⟩, hpO⟩
    · refine ⟨hpO, ?_⟩
      have hv0 : toXBarVelo L barX.1 = 0 := by
        rw [show barX.1 = 0 from congrArg Prod.fst htriv, (toXBarVelo L).map_zero]
      have hs0 : toXBarSurf L barX.2 = 0 := by
        rw [show barX.2 = 0 from congrArg Prod.snd htriv, (toXBarSurf L).map_zero]
      rw [hv0, hs0]
      exact solvesTravelingShallowWater_zero μ σ L barGam barKap
    · refine ⟨hpO, ?_⟩
      have h1a : barGam = γStar + α * (tildeParam (α, v)).1 :=
        congrArg Prod.fst (congrArg Prod.fst hpeq)
      have h1b : barKap = κStar + α * (tildeParam (α, v)).2 :=
        congrArg Prod.snd (congrArg Prod.fst hpeq)
      have h2a : barX.1 = α • v.1 + (α ^ 2) • (tildeX (α, v)).1 :=
        congrArg Prod.fst (congrArg Prod.snd hpeq)
      have h2b : barX.2 = α • v.2 + (α ^ 2) • (tildeX (α, v)).2 :=
        congrArg Prod.snd (congrArg Prod.snd hpeq)
      rw [h1a, h1b, h2a, h2b]
      exact hpart1_pde α hα v hv

/-- **Theorem 1 (Existence and multiplicity on the positive admissible region $\mathfrak{E}$)**:
for $(\gamma_\star, \kappa_\star) \in \mathfrak{E}$ and adapted period vector
$L = \mathfrak{l}(\gamma_\star, \kappa_\star)$, there exist a direct-sum decomposition
$\mathbf{X}_L = E \oplus Z$ with $E = \ker P(\gamma_\star, \kappa_\star)$ two-dimensional,
$\varepsilon, \bar{r} > 0$, an open neighborhood $\mathcal{O} \subset \mathbb{R}^2 \times
\mathbf{X}_L$ of $(\gamma_\star, \kappa_\star, 0)$, an open neighborhood $\Omega \subset
\mathbb{R} \times \mathbf{X}_L$ of $[-\varepsilon, \varepsilon] \times K$, and smooth maps
$(\tilde{\gamma}, \tilde{\kappa}) : \Omega \to \mathbb{R}^2$, $(\tilde{u}, \tilde{\eta}) :
\Omega \to \mathbf{X}_L$ parameterizing all local traveling-wave solutions near
$(\gamma_\star, \kappa_\star, 0)$ with $\eta \neq 0$ for $\alpha \neq 0$. -/
theorem existence_and_multiplicity_of_roll_waves_of_mem_admissibleRegion
    {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γStar, κStar) ∈ admissibleRegion μ σ) :
    let L := periodVec μ σ γStar κStar
    ∃ (E Z : Submodule ℝ (XSpace L)) (ε barR : ℝ)
      (mathcalO : Set ((ℝ × ℝ) × XSpace L)) (Ω : Set (ℝ × XSpace L))
      (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L),
      E = LinearMap.ker (linPParity μ σ L γStar κStar : XSpace L →ₗ[ℝ] YSpace L) ∧
      IsCompl E Z ∧ IsClosed (Z : Set (XSpace L)) ∧ Module.finrank ℝ E = 2 ∧
      0 < ε ∧ 0 < barR ∧
      IsOpen mathcalO ∧ ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO ∧
      let K : Set (XSpace L) := {v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}
      IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ ∞ tildeParam Ω ∧ ContDiffOn ℝ ∞ tildeX Ω ∧
      (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
        tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR ∧
        tildeX (α, v) ∈ (Z : Set (XSpace L)) ∩ Metric.ball (0 : XSpace L) barR ∧
        let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        let γ := γStar + α * (tildeParam (α, v)).1
        let κ := κStar + α * (tildeParam (α, v)).2
        SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
        (α ≠ 0 → η ≠ 0)) ∧
      {p ∈ mathcalO |
        SolvesTravelingShallowWater μ σ L p.1.1 p.1.2 (toXBarVelo L p.2.1) (toXBarSurf L p.2.2)} =
        ({p : (ℝ × ℝ) × XSpace L | p.2 = 0} ∪
          {p : (ℝ × ℝ) × XSpace L | ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
            p = ((γStar + α * (tildeParam (α, v)).1, κStar + α * (tildeParam (α, v)).2),
              α • v + (α ^ 2) • tildeX (α, v))}) ∩ mathcalO := by
  intro L
  set f : EuclideanSpace ℝ (Fin 2) × XSpace L → YSpace L := fun p ↦
    linPParityEucl μ σ L p.1 p.2 + nonlinNParityEucl μ σ L p.1 p.2
  set lamStar : EuclideanSpace ℝ (Fin 2) := paramToPair.symm (γStar, κStar)
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_linPParityEucl μ σ L).add (contDiff_nonlinNParityEucl μ σ L)
  have hf_triv : ∀ lam : EuclideanSpace ℝ (Fin 2),
      (lamStar + lam, (0 : XSpace L)) ∈ Set.univ → f (lamStar + lam, 0) = 0 := fun lam _ ↦ by
    simp [f]
  obtain ⟨hD2_eq, hA_sub⟩ := shallowWater_transverse_subset hμ hσ h
  obtain ⟨hE_dim, ⟨hF_closed, hF_codim⟩, _⟩ := operator_P_I hμ hσ h
  set E : Submodule ℝ (XSpace L) :=
    LinearMap.ker (linPParity μ σ L γStar κStar : XSpace L →ₗ[ℝ] YSpace L)
  set Z : Submodule ℝ (XSpace L) := zComplement μ σ γStar κStar
  set K : Set (XSpace L) := {v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}
  have hK_sub : K ⊆ bifurcationTransverseSet f lamStar := fun v ⟨hvE, hv1⟩ ↦
    hA_sub ⟨hvE, fun h0 ↦ by rw [h0, norm_zero] at hv1; norm_num at hv1⟩
  have hE_closed : IsClosed (E : Set (XSpace L)) := isClosed_ker_linPParity μ σ L γStar κStar
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hE_dim]; omega)
  have hK_compact : IsCompact K := by
    have himg : K = Subtype.val '' Metric.sphere (0 : E) 1 := by
      ext x
      simp only [K, Set.mem_image, Metric.mem_sphere, dist_zero_right,
        Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun ⟨hxE, hx1⟩ ↦ ⟨⟨x, hxE⟩, hx1, rfl⟩,
        fun ⟨⟨y, hyE⟩, hy1, hyx⟩ ↦ by subst hyx; exact ⟨hyE, hy1⟩⟩
    rw [himg]
    exact (isCompact_sphere (0 : E) 1).image continuous_subtype_val
  have hK_ne : K.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := nonempty_unit_sphere_of_finrank_eq_two hE_dim
    exact ⟨(v₀ : XSpace L), v₀.2, hv₀⟩
  have hZ_compl : IsCompl E Z := isCompl_ker_linPParity_zComplement hμ hσ h
  have hZ_closed : IsClosed (Z : Set (XSpace L)) := isClosed_zComplement μ σ γStar κStar
  have hZ_compl' : IsCompl (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L) : XSpace L →L[ℝ] YSpace L) :
      XSpace L →ₗ[ℝ] YSpace L)) Z := by
    rw [hD2_eq]; exact hZ_compl
  obtain ⟨ε, hε, r, hr, Ω₀, hΩ₀_open, hIccK_sub, Λ, W, hΛ_cd, hW_cd, h0, hpart1, _, hpart3⟩ :=
    multiparameterBifurcation (n := 2) (by omega) isOpen_univ hf_cd.contDiffOn
      (Set.mem_univ (lamStar, 0)) hf_triv (hD2_eq ▸ hF_closed) (hD2_eq ▸ hE_dim)
      (hD2_eq ▸ hF_codim) hZ_compl' hZ_closed hK_sub hK_compact hK_ne
  obtain ⟨U₁, hU₁_open, hU₁_mem, _, hU₁_iff⟩ := hpart3 (by rw [hD2_eq])
  obtain ⟨δ, V_K, hδ, hVK_open, hK_VK, hUV_sub⟩ :=
    exists_star_tube_Ioo hε hK_compact hΩ₀_open hIccK_sub
  let Ω : Set (ℝ × XSpace L) := Set.Ioo (-ε - δ) (ε + δ) ×ˢ V_K
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod hVK_open
  have hΩ_sub : Set.Icc (-ε) ε ×ˢ K ⊆ Ω := fun ⟨α, v⟩ ⟨hα, hv⟩ ↦
    ⟨⟨by linarith [hα.1, hδ], by linarith [hα.2, hδ]⟩, hK_VK hv⟩
  let Λpair : ℝ × XSpace L → ℝ × ℝ := fun p ↦ paramToPair (Λ p)
  have hΛpair_cd : ContDiffOn ℝ ∞ Λpair Ω₀ := paramToPair.contDiff.contDiffOn.comp hΛ_cd
    fun _ _ ↦ Set.mem_univ _
  have hΛpair0 : ∀ v ∈ K, Λpair (0, v) = 0 := fun v hv ↦ by simp [Λpair, (h0 v hv).1]
  have hW0 : ∀ v ∈ K, W (0, v) = 0 := fun v hv ↦ (h0 v hv).2
  obtain ⟨tildeParam, htP_cd, htP_mul⟩ :=
    exists_smooth_factor_alpha_on_tube hδ hΩ₀_open hUV_sub hΛpair_cd hK_VK hΛpair0
  obtain ⟨tildeX, htX_cd, htX_mul⟩ :=
    exists_smooth_factor_alpha_on_tube hδ hΩ₀_open hUV_sub hW_cd hK_VK hW0
  have hIccK_compact : IsCompact (Set.Icc (-ε) ε ×ˢ K) := isCompact_Icc.prod hK_compact
  have hIccK_ne : (Set.Icc (-ε) ε ×ˢ K).Nonempty :=
    ⟨(0, hK_ne.some), ⟨by linarith, by linarith⟩, hK_ne.some_mem⟩
  obtain ⟨B_P, hB_P⟩ := hIccK_compact.exists_bound_of_continuousOn (htP_cd.continuousOn.mono hΩ_sub)
  obtain ⟨B_X, hB_X⟩ := hIccK_compact.exists_bound_of_continuousOn (htX_cd.continuousOn.mono hΩ_sub)
  let barR : ℝ := max (max r (max B_P B_X)) 0 + 1
  have hbarR : 0 < barR := by positivity
  let mathcalO : Set ((ℝ × ℝ) × XSpace L) := {q | (paramToPair.symm q.1, q.2) ∈ U₁}
  have hO_open : IsOpen mathcalO :=
    hU₁_open.preimage ((paramToPair.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have hO_mem : ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO := hU₁_mem
  have hZ_tilde := mem_zComplement_of_smooth_factor hZ_closed hε hΩ_open hΩ_sub htX_cd htX_mul
    (fun α hα v hv ↦ (hpart1 α hα v hv).2.1.1)
  have hpart1_out : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
      tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR ∧
      tildeX (α, v) ∈ (Z : Set (XSpace L)) ∩ Metric.ball (0 : XSpace L) barR ∧
      let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
      let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
      let γ := γStar + α * (tildeParam (α, v)).1
      let κ := κStar + α * (tildeParam (α, v)).2
      SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
      (α ≠ 0 → η ≠ 0) := by
    intro α hα v hv
    have hp_mem : (α, v) ∈ Set.Icc (-ε) ε ×ˢ K := ⟨hα, hv⟩
    have hP_lt : tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR := by
      rw [mem_ball_zero_iff]
      have hle := hB_P (α, v) hp_mem
      have hmax : B_P ≤ max r (max B_P B_X) := (le_max_left B_P B_X).trans (le_max_right _ _)
      linarith [le_max_left (max r (max B_P B_X)) 0]
    have hX_lt : tildeX (α, v) ∈ Metric.ball (0 : XSpace L) barR := by
      rw [mem_ball_zero_iff]
      have hle := hB_X (α, v) hp_mem
      have hmax : B_X ≤ max r (max B_P B_X) := (le_max_right B_P B_X).trans (le_max_right _ _)
      linarith [le_max_left (max r (max B_P B_X)) 0]
    have hsol_raw := (hpart1 α hα v hv).2.2.2
    have hlam_eq : lamStar + Λ (α, v) = paramToPair.symm
        (γStar + α * (tildeParam (α, v)).1, κStar + α * (tildeParam (α, v)).2) := by
      apply paramToPair.injective
      rw [map_add, paramToPair.apply_symm_apply, paramToPair.apply_symm_apply]
      change (γStar, κStar) + Λpair (α, v) = _
      rw [← htP_mul α hα v hv]; rfl
    have hx_eq : α • (v + W (α, v)) = α • v + (α ^ 2) • tildeX (α, v) := by
      rw [smul_add, ← htX_mul α hα v hv, smul_smul, sq]
    have hpde : SolvesTravelingShallowWater μ σ L
        (γStar + α * (tildeParam (α, v)).1) (κStar + α * (tildeParam (α, v)).2)
        (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1))
        (toXBarSurf L (α • v.2 + (α ^ 2) • (tildeX (α, v)).2)) := by
      change SolvesTravelingShallowWater μ σ L
          (γStar + α * (tildeParam (α, v)).1) (κStar + α * (tildeParam (α, v)).2)
          (toXBarVelo L (α • v + (α ^ 2) • tildeX (α, v)).1)
          (toXBarSurf L (α • v + (α ^ 2) • tildeX (α, v)).2)
      have hlam0 : (lamStar + Λ (α, v)) 0 = γStar + α * (tildeParam (α, v)).1 := by
        rw [hlam_eq, paramToPair_symm_apply_zero]
      have hlam1 : (lamStar + Λ (α, v)) 1 = κStar + α * (tildeParam (α, v)).2 := by
        rw [hlam_eq, paramToPair_symm_apply_one]
      rw [← hlam0, ← hlam1, ← hx_eq, solvesTravelingShallowWater_toXBar_eucl_iff]
      exact hsol_raw
    exact ⟨hP_lt, ⟨hZ_tilde α hα v hv, hX_lt⟩, hpde, fun hα0 ↦
      rollWave_eta_ne_zero hμ hσ h hv.1 hv.2 (hZ_tilde α hα v hv) hα0⟩
  exact ⟨E, Z, ε, barR, mathcalO, Ω, tildeParam, tildeX, rfl, hZ_compl, hZ_closed, hE_dim,
    hε, hbarR, hO_open, hO_mem, hΩ_open, hΩ_sub, htP_cd, htX_cd, hpart1_out,
    rollWave_local_classification L K U₁ mathcalO rfl Λ W tildeX tildeParam hU₁_iff htP_mul
      htX_mul (fun α hα v hv ↦ (hpart1_out α hα v hv).2.2.1)⟩

/-- **Theorem 1 (Existence and multiplicity of small-amplitude roll waves)**:
for every parameter tuple $(\gamma_\star, \kappa_\star) \in \mathfrak{E} \cup (-\mathfrak{E})$ on
the adapted torus $L = \mathfrak{l}(|\gamma_\star|, |\kappa_\star|)$, there exist a direct-sum
decomposition $\mathbf{X}_L = E \oplus Z$ with $E = \ker P(\gamma_\star, \kappa_\star)$
two-dimensional, positive radii $\varepsilon, \bar{r} \in \mathbb{R}^+$, an open neighborhood
$(\gamma_\star, \kappa_\star, 0) \in \mathcal{O} \subset \mathbb{R}^2 \times \mathbf{X}_L$, an
open neighborhood $\Omega \subset \mathbb{R} \times \mathbf{X}_L$ of $[-\varepsilon,
\varepsilon] \times K$ ($K = E \cap \partial B_{\mathbf{X}_L}(0, 1)$), and smooth maps
$(\tilde{\gamma}, \tilde{\kappa})$ and $(\tilde{u}, \tilde{\eta})$ satisfying the full
solution and local classification conclusions of Theorem 1. -/
theorem existence_and_multiplicity_of_roll_waves
    {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γStar, κStar) ∈ symmAdmissibleRegion μ σ) :
    let L := periodVec μ σ |γStar| |κStar|
    ∃ (E Z : Submodule ℝ (XSpace L)) (ε barR : ℝ)
      (mathcalO : Set ((ℝ × ℝ) × XSpace L)) (Ω : Set (ℝ × XSpace L))
      (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L),
      E = LinearMap.ker (linPParity μ σ L γStar κStar : XSpace L →ₗ[ℝ] YSpace L) ∧
      IsCompl E Z ∧ IsClosed (Z : Set (XSpace L)) ∧ Module.finrank ℝ E = 2 ∧
      0 < ε ∧ 0 < barR ∧
      IsOpen mathcalO ∧ ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO ∧
      let K : Set (XSpace L) := {v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}
      IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ ∞ tildeParam Ω ∧ ContDiffOn ℝ ∞ tildeX Ω ∧
      (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
        tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR ∧
        tildeX (α, v) ∈ (Z : Set (XSpace L)) ∩ Metric.ball (0 : XSpace L) barR ∧
        let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        let γ := γStar + α * (tildeParam (α, v)).1
        let κ := κStar + α * (tildeParam (α, v)).2
        SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
        (α ≠ 0 → η ≠ 0)) ∧
      {p ∈ mathcalO |
        SolvesTravelingShallowWater μ σ L p.1.1 p.1.2 (toXBarVelo L p.2.1) (toXBarSurf L p.2.2)} =
        ({p : (ℝ × ℝ) × XSpace L | p.2 = 0} ∪
          {p : (ℝ × ℝ) × XSpace L | ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
            p = ((γStar + α * (tildeParam (α, v)).1, κStar + α * (tildeParam (α, v)).2),
              α • v + (α ^ 2) • tildeX (α, v))}) ∩ mathcalO := by
  intro L
  rcases mem_symmAdmissibleRegion.1 h with hpos | hneg
  · have hγ_pos : 0 < γStar := by linarith [hpos.1]
    have hκ_pos : 0 < κStar := by linarith [hpos.2.1]
    have hL_eq : L = periodVec μ σ γStar κStar := by
      dsimp only [L]; rw [abs_of_pos hγ_pos, abs_of_pos hκ_pos]
    rw [hL_eq]
    exact existence_and_multiplicity_of_roll_waves_of_mem_admissibleRegion hμ hσ hpos
  · have hneg' : (-γStar, -κStar) ∈ admissibleRegion μ σ := hneg
    have hγ_neg : γStar < 0 := by linarith [hneg'.1]
    have hκ_neg : κStar < 0 := by linarith [hneg'.2.1]
    have hL_eq : L = periodVec μ σ (-γStar) (-κStar) := by
      dsimp only [L]; rw [abs_of_neg hγ_neg, abs_of_neg hκ_neg]
    obtain ⟨E₀, Z₀, ε, barR, mathcalO₀, Ω₀, tildeParam₀, tildeX₀,
        hE₀_eq, hZ₀_compl, hZ₀_closed, hE₀_dim, hε, hbarR, hO₀_open, hO₀_mem,
        hΩ₀_open, hΩ₀_sub, htP₀_cd, htX₀_cd, hpart1₀, htot₀⟩ :=
      hL_eq ▸ existence_and_multiplicity_of_roll_waves_of_mem_admissibleRegion hμ hσ hneg'
    set E : Submodule ℝ (XSpace L) :=
      LinearMap.ker (linPParity μ σ L γStar κStar : XSpace L →ₗ[ℝ] YSpace L)
    set Z : Submodule ℝ (XSpace L) := Z₀.map (reflectX L).toLinearMap
    have hE_map : E₀.map (reflectX L).toLinearMap = E := by
      ext x
      rw [Submodule.mem_map]
      refine ⟨?_, fun hx ↦ ⟨reflectX L x, ?_, reflectX_reflectX L x⟩⟩
      · rintro ⟨y, hy, rfl⟩
        rw [hE₀_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have href := linPParity_reflectX μ σ L (-γStar) (-κStar) y
        rw [neg_neg, neg_neg, hy, map_zero] at href
        exact href
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
        rw [hE₀_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have href := linPParity_reflectX μ σ L γStar κStar x
        rw [hx, map_zero] at href
        exact href
    have hZ_compl : IsCompl E Z := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · rw [eq_bot_iff]
        intro x ⟨hxE, hxZ⟩
        have hxE₀ : reflectX L x ∈ E₀ := by
          rw [← hE_map, SetLike.mem_coe, Submodule.mem_map] at hxE
          rcases hxE with ⟨w, hw, rfl⟩
          simpa using hw
        have hxZ₀ : reflectX L x ∈ Z₀ := by
          rw [SetLike.mem_coe, Submodule.mem_map] at hxZ
          rcases hxZ with ⟨w, hw, rfl⟩
          simpa using hw
        have hbot : reflectX L x ∈ E₀ ⊓ Z₀ := ⟨hxE₀, hxZ₀⟩
        rw [hZ₀_compl.inf_eq_bot, Submodule.mem_bot] at hbot
        rw [Submodule.mem_bot, ← reflectX_reflectX L x, hbot, map_zero]
      · rw [eq_top_iff]
        intro x _
        have hmem : reflectX L x ∈ E₀ ⊔ Z₀ := by rw [hZ₀_compl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨e₀, he₀, z₀, hz₀, heq⟩
        have hrec : reflectX L e₀ + reflectX L z₀ = x := by
          rw [← map_add, heq, reflectX_reflectX]
        rw [← hrec]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (hE_map ▸ ⟨e₀, he₀, rfl⟩))
          (Submodule.mem_sup_right ⟨z₀, hz₀, rfl⟩)
    have hZ_closed : IsClosed (Z : Set (XSpace L)) := by
      have himg : (Z : Set (XSpace L)) = reflectX L ⁻¹' (Z₀ : Set (XSpace L)) := by
        ext x
        change x ∈ Z₀.map (reflectX L).toLinearMap ↔ reflectX L x ∈ Z₀
        rw [Submodule.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy,
          fun hx ↦ ⟨reflectX L x, hx, reflectX_reflectX L x⟩⟩
      rw [himg]
      exact hZ₀_closed.preimage (reflectX L).continuous
    have hE_dim : Module.finrank ℝ E = 2 := by
      rw [← hE_map]
      exact (LinearEquiv.finrank_map_eq (reflectX L).toLinearEquiv E₀).trans hE₀_dim
    let K₀ : Set (XSpace L) := {v ∈ (E₀ : Set (XSpace L)) | ‖v‖ = 1}
    let K : Set (XSpace L) := {v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}
    have hK_iff : ∀ v : XSpace L, v ∈ K ↔ reflectX L v ∈ K₀ := fun v ↦ by
      refine ⟨fun ⟨hvE, hv1⟩ ↦ ⟨?_, by simpa [(reflectX L).norm_map] using hv1⟩,
          fun ⟨hvE₀, hv1⟩ ↦ ⟨?_, by simpa [(reflectX L).norm_map] using hv1⟩⟩
      · rw [← hE_map, SetLike.mem_coe, Submodule.mem_map] at hvE
        rcases hvE with ⟨w, hw, hwx⟩
        subst hwx; simpa using hw
      · rw [← hE_map, SetLike.mem_coe, Submodule.mem_map]
        exact ⟨reflectX L v, hvE₀, reflectX_reflectX L v⟩
    let refCLM : XSpace L →L[ℝ] XSpace L := (reflectX L).toLinearIsometry.toContinuousLinearMap
    let Rprod : ℝ × XSpace L →L[ℝ] ℝ × XSpace L :=
      (ContinuousLinearMap.fst ℝ ℝ (XSpace L)).prod
        (refCLM.comp (ContinuousLinearMap.snd ℝ ℝ (XSpace L)))
    let Rbig : ((ℝ × ℝ) × XSpace L) →L[ℝ] ((ℝ × ℝ) × XSpace L) :=
      (-(ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XSpace L))).prod
        (refCLM.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XSpace L)))
    let mathcalO : Set ((ℝ × ℝ) × XSpace L) := Rbig ⁻¹' mathcalO₀
    let Ω : Set (ℝ × XSpace L) := Rprod ⁻¹' Ω₀
    let tildeParam : ℝ × XSpace L → ℝ × ℝ := fun p ↦ -(tildeParam₀ (Rprod p))
    let tildeX : ℝ × XSpace L → XSpace L := fun p ↦ reflectX L (tildeX₀ (Rprod p))
    have htp : ∀ a x, tildeParam (a, x) = -tildeParam₀ (a, reflectX L x) := fun _ _ ↦ rfl
    have htx : ∀ a x, tildeX (a, x) = reflectX L (tildeX₀ (a, reflectX L x)) := fun _ _ ↦ rfl
    have hO_open : IsOpen mathcalO := hO₀_open.preimage Rbig.continuous
    have hO_mem : ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO := by
      change Rbig ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO₀
      have hR0 : Rbig ((γStar, κStar), (0 : XSpace L)) = ((-γStar, -κStar), (0 : XSpace L)) := by
        change (-(γStar, κStar), reflectX L 0) = _
        rw [map_zero]; rfl
      rw [hR0]; exact hO₀_mem
    have hΩ_open : IsOpen Ω := hΩ₀_open.preimage Rprod.continuous
    have hΩ_sub : Set.Icc (-ε) ε ×ˢ K ⊆ Ω := fun ⟨α, v⟩ ⟨hα, hv⟩ ↦
      hΩ₀_sub ⟨hα, (hK_iff v).1 hv⟩
    have htP_cd : ContDiffOn ℝ ∞ tildeParam Ω :=
      (htP₀_cd.comp Rprod.contDiff.contDiffOn fun _ h ↦ h).neg
    have htX_cd : ContDiffOn ℝ ∞ tildeX Ω :=
      refCLM.contDiff.contDiffOn.comp
        (htX₀_cd.comp Rprod.contDiff.contDiffOn fun _ h ↦ h) fun _ _ ↦ Set.mem_univ _
    have hpart1_out : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
        tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR ∧
        tildeX (α, v) ∈ (Z : Set (XSpace L)) ∩ Metric.ball (0 : XSpace L) barR ∧
        let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        let γ := γStar + α * (tildeParam (α, v)).1
        let κ := κStar + α * (tildeParam (α, v)).2
        SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
        (α ≠ 0 → η ≠ 0) := by
      intro α hα v hv
      have h0 := hpart1₀ α hα (reflectX L v) ((hK_iff v).1 hv)
      have hP_lt : tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR := by
        rw [htp, mem_ball_zero_iff, norm_neg]
        exact mem_ball_zero_iff.mp h0.1
      have hX_memZ : tildeX (α, v) ∈ (Z : Set (XSpace L)) := by
        rw [htx, SetLike.mem_coe, Submodule.mem_map]
        exact ⟨tildeX₀ (α, reflectX L v), h0.2.1.1, rfl⟩
      have hX_lt : tildeX (α, v) ∈ Metric.ball (0 : XSpace L) barR := by
        rw [htx, mem_ball_zero_iff, (reflectX L).norm_map]
        exact mem_ball_zero_iff.mp h0.2.1.2
      have href_x :
          reflectX L (α • reflectX L v + (α ^ 2) • tildeX₀ (α, reflectX L v)) =
            α • v + (α ^ 2) • tildeX (α, v) := by
        rw [(reflectX L).map_add, (reflectX L).map_smul, (reflectX L).map_smul,
          reflectX_reflectX, htx]
      have hpde : SolvesTravelingShallowWater μ σ L
          (γStar + α * (tildeParam (α, v)).1) (κStar + α * (tildeParam (α, v)).2)
          (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1))
          (toXBarSurf L (α • v.2 + (α ^ 2) • (tildeX (α, v)).2)) := by
        have hsol0' : SolvesTravelingShallowWater μ σ L
            (-γStar + α * (tildeParam₀ (α, reflectX L v)).1)
            (-κStar + α * (tildeParam₀ (α, reflectX L v)).2)
            (toXBarVelo L (α • reflectX L v + (α ^ 2) • tildeX₀ (α, reflectX L v)).1)
            (toXBarSurf L (α • reflectX L v + (α ^ 2) • tildeX₀ (α, reflectX L v)).2) :=
          h0.2.2.1
        change SolvesTravelingShallowWater μ σ L
            (γStar + α * (tildeParam (α, v)).1) (κStar + α * (tildeParam (α, v)).2)
            (toXBarVelo L (α • v + (α ^ 2) • tildeX (α, v)).1)
            (toXBarSurf L (α • v + (α ^ 2) • tildeX (α, v)).2)
        rw [solvesTravelingShallowWater_toXBar_iff] at hsol0' ⊢
        rw [← href_x]
        have hγ_eq : -(-γStar + α * (tildeParam₀ (α, reflectX L v)).1) =
            γStar + α * (tildeParam (α, v)).1 := by
          rw [htp]; simp only [Prod.fst_neg]; ring
        have hκ_eq : -(-κStar + α * (tildeParam₀ (α, reflectX L v)).2) =
            κStar + α * (tildeParam (α, v)).2 := by
          rw [htp]; simp only [Prod.snd_neg]; ring
        rw [← hγ_eq, ← hκ_eq, ← linPParity_add_nonlinNParity_reflect_eq_zero_iff]
        exact hsol0'
      have hη_ne : α ≠ 0 → α • v.2 + (α ^ 2) • (tildeX (α, v)).2 ≠ 0 := fun hα0 hη0 ↦ by
        have h0_ne := h0.2.2.2 hα0
        have href_snd :
            (reflectX L (α • reflectX L v + (α ^ 2) • tildeX₀ (α, reflectX L v))).2 = 0 := by
          rw [href_x]; exact hη0
        rw [reflectX_snd_eq_zero_iff] at href_snd
        exact h0_ne href_snd
      exact ⟨hP_lt, ⟨hX_memZ, hX_lt⟩, hpde, hη_ne⟩
    refine ⟨E, Z, ε, barR, mathcalO, Ω, tildeParam, tildeX, rfl, hZ_compl, hZ_closed, hE_dim,
      hε, hbarR, hO_open, hO_mem, hΩ_open, hΩ_sub, htP_cd, htX_cd, hpart1_out, ?_⟩
    ext ⟨⟨barGam, barKap⟩, barX⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    have heq_iff : Rbig ((barGam, barKap), barX) ∈
        {p ∈ mathcalO₀ |
          SolvesTravelingShallowWater μ σ L p.1.1 p.1.2 (toXBarVelo L p.2.1)
            (toXBarSurf L p.2.2)} ↔
        ((barGam, barKap), barX) ∈ mathcalO ∧
          SolvesTravelingShallowWater μ σ L barGam barKap
            (toXBarVelo L barX.1) (toXBarSurf L barX.2) := by
      change (Rbig ((barGam, barKap), barX) ∈ mathcalO₀ ∧
          SolvesTravelingShallowWater μ σ L (-barGam) (-barKap)
            (toXBarVelo L (reflectX L barX).1) (toXBarSurf L (reflectX L barX).2)) ↔ _
      refine and_congr Iff.rfl ?_
      rw [solvesTravelingShallowWater_toXBar_iff, solvesTravelingShallowWater_toXBar_iff,
        linPParity_add_nonlinNParity_reflect_eq_zero_iff, neg_neg, neg_neg, reflectX_reflectX]
    rw [← heq_iff, htot₀]
    change (reflectX L barX = 0 ∨
        ∃ α ∈ Set.Icc (-ε) ε, ∃ v₀ ∈ K₀,
          ((-barGam, -barKap), reflectX L barX) =
            ((-γStar + α * (tildeParam₀ (α, v₀)).1, -κStar + α * (tildeParam₀ (α, v₀)).2),
              α • v₀ + (α ^ 2) • tildeX₀ (α, v₀))) ∧
        ((barGam, barKap), barX) ∈ mathcalO ↔ _
    refine and_congr_left fun _ ↦ ?_
    constructor
    · rintro (h0 | ⟨α, hα, v₀, hv₀, hpeq⟩)
      · exact Or.inl ((reflectX L).map_eq_zero_iff.mp h0)
      · refine Or.inr ⟨α, hα, reflectX L v₀, (hK_iff (reflectX L v₀)).2 (by simpa using hv₀),
          Prod.ext ?_ ?_⟩
        · have h1 := congrArg Prod.fst hpeq
          have h1a := congrArg Prod.fst h1
          have h1b := congrArg Prod.snd h1
          dsimp only at h1a h1b
          rw [htp, reflectX_reflectX]
          ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> linarith
        · have h2 := congrArg Prod.snd hpeq
          dsimp only at h2
          have h2' := congrArg (reflectX L) h2
          rw [reflectX_reflectX, (reflectX L).map_add, (reflectX L).map_smul,
            (reflectX L).map_smul] at h2'
          rw [htx, reflectX_reflectX]; exact h2'
    · rintro (h0 | ⟨α, hα, v, hv, hpeq⟩)
      · exact Or.inl (by rw [h0, map_zero])
      · refine Or.inr ⟨α, hα, reflectX L v, (hK_iff v).1 hv, Prod.ext ?_ ?_⟩
        · have h1 := congrArg Prod.fst hpeq
          have h1a := congrArg Prod.fst h1
          have h1b := congrArg Prod.snd h1
          dsimp only at h1a h1b
          rw [htp] at h1a h1b
          simp only [Prod.fst_neg, Prod.snd_neg] at h1a h1b
          ext <;> dsimp only <;> linarith
        · have h2 := congrArg Prod.snd hpeq
          dsimp only at h2
          have h2' := congrArg (reflectX L) h2
          rw [(reflectX L).map_add, (reflectX L).map_smul, (reflectX L).map_smul, htx,
            reflectX_reflectX] at h2'
          dsimp only
          exact h2'

end

end Papers.arxiv_2407_03478

end
