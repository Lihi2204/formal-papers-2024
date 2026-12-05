module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Some generalized
   inequalities in Riemannian Geometry", arXiv:2411.07260, https://arxiv.org/abs/2411.07260v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07260.Defs
import PaperLib.Analysis.Variational.Ekeland
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import PaperLib.Geometry.Riemannian.KillingFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Formal Refutation of the Seventh Theorem in arXiv:2411.07260

Formalization (under standard Lean axioms) of the inconsistency of the hypotheses of the seventh
theorem in Shouvik Datta Choudhury, *Some generalized inequalities in Riemannian Geometry*
(`arXiv:2411.07260`), together with a counterexample refuting its incomplete-manifold variant.

On any nonempty smooth complete Riemannian manifold `(M, g)`, a positive `C¹` function `ρ > 0`
cannot satisfy `c ≤ ‖∇ρ‖` almost everywhere for `c > 0`, by Ekeland's variational principle
applied to `ρ` followed by descent along a `C¹` curve tangent to `-∇ρ`. Consequently, the joint
hypothesis predicate `Theorem7Hypotheses` is contradictory (`theorem7_hypotheses_inconsistent`).

Dropping completeness does not salvage the claimed inequality
(`theorem7_incomplete_counterexample`): on the open half-plane
`U = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0}` with `ρ(p) = p 0 + log (1 + p 0)`, `a = 1`,
`p = 3`, `δ = 0`, `b(p) = 2 / (1 + p 0) ^ 2`, and `c = 1`, every hypothesis of
`Theorem7IncompleteStmt` holds, while testing with dilated bump functions `φ_L(p) = B₀(L⁻¹ • p)`
(`L → ∞`) drives the right-hand side to `0` (`O(L⁻¹)`) while the left-hand side stays bounded
below by a positive constant independent of `L`.

## Main declarations

- `Papers.arxiv_2411_07260.not_exists_smooth_pos_mgradient_ge`: on any nonempty smooth complete
  Riemannian manifold without boundary, no positive `C¹` function can have `‖∇ρ‖ ≥ c > 0`
  almost everywhere.
- `Papers.arxiv_2411_07260.theorem7_hypotheses_inconsistent`: standard-axiom refutation
  `¬ Theorem7Hypotheses`.
- `Papers.arxiv_2411_07260.theorem7_incomplete_counterexample`: standard-axiom counterexample
  refuting `¬ Theorem7IncompleteStmt` on the open half-plane `U ⊂ ℝ²`.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2411_07260

/-! ### Non-existence of positive `C¹` functions with uniformly bounded-below gradient -/

/-- On any nonempty smooth complete boundaryless Riemannian manifold `M`, no positive `C¹`
function `ρ : M → ℝ` can satisfy `c ≤ ‖∇ρ‖` almost everywhere with respect to the Riemannian
volume for any `c > 0`. -/
theorem not_exists_smooth_pos_mgradient_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [Nonempty M] [CompleteSpace M]
    {ρ : M → ℝ} {c : ℝ} (hc : 0 < c) (hρ : ContMDiff I 𝓘(ℝ) 1 ρ)
    (hρ_pos : ∀ x : M, 0 < ρ x)
    (hae : ∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) :
    False := by
  let _ : IsManifold I 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hgrad_ge : ∀ x : M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖ := by
    intro x
    by_contra! hlt
    have hS_open : IsOpen {z : M | ‖TauCeti.Manifold.mgradient I ρ z‖ < c} :=
      isOpen_lt (TauCeti.Manifold.continuous_norm_mgradient hρ) continuous_const
    have hS_pos :
        0 < TauCeti.riemannianVolume I M {z : M | ‖TauCeti.Manifold.mgradient I ρ z‖ < c} :=
      hS_open.measure_pos (TauCeti.riemannianVolume I M) ⟨x, hlt⟩
    have hS_zero :
        TauCeti.riemannianVolume I M {z : M | ‖TauCeti.Manifold.mgradient I ρ z‖ < c} = 0 :=
      measure_mono_null (fun z hz ↦ not_le.mpr hz) (ae_iff.mp hae)
    exact hS_pos.ne' hS_zero
  have hbdd : BddBelow (range ρ) := ⟨0, forall_mem_range.mpr fun x ↦ (hρ_pos x).le⟩
  obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMin hbdd one_pos
  have hlam : 0 < 2 / c := div_pos two_pos hc
  obtain ⟨y, -, -, hmin⟩ := TauCeti.ekeland_two_param hρ.continuous.lowerSemicontinuous
    hbdd one_pos hlam (TauCeti.isApproxMin_iff.mp hx₀)
  have hekeland : ∀ z : M, ρ y ≤ ρ z + (c / 2) * dist z y := by
    intro z
    rcases eq_or_ne z y with rfl | hzy
    · simp
    · have hz := (hmin z hzy).le
      rwa [one_div_div] at hz
  obtain ⟨γ, hγ0, hγcd, hγvel⟩ := TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq
    (I := I) (n := 1) le_rfl y (-TauCeti.Manifold.mgradient I ρ y) (0 : ℝ)
  have hnorm_heq :
      ∀ {x₁ x₂ : M} (_ : x₁ = x₂) {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂},
        HEq v₁ v₂ → ‖v₁‖ = ‖v₂‖ := by
    rintro x _ rfl v _ rfl
    rfl
  have hmvf_heq :
      ∀ {x₁ x₂ : M} (_ : x₁ = x₂) {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂},
        HEq v₁ v₂ → mvfderiv I ρ x₁ v₁ = mvfderiv I ρ x₂ v₂ := by
    rintro x _ rfl v _ rfl
    rfl
  let gnorm : ℝ := ‖TauCeti.Manifold.mgradient I ρ y‖
  have hgnorm_ge : c ≤ gnorm := hgrad_ge y
  have hgnorm_pos : 0 < gnorm := hc.trans_le hgnorm_ge
  have hvel_norm0 : ‖TauCeti.Manifold.curveVelocity I γ 0‖ = gnorm := by
    simpa only [norm_neg] using hnorm_heq hγ0 (heq_of_eq hγvel)
  rcases (contMDiffWithinAt_univ.2 hγcd).contMDiffOn' (m := 1) le_rfl (by simp) with
    ⟨u, hu, h0u, hγu⟩
  have hγu' : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ u := by
    simpa only [insert_eq_of_mem (mem_univ (0 : ℝ)), univ_inter] using hγu
  have hcont_speed : ContinuousOn (fun t ↦ ‖TauCeti.Manifold.curveVelocity I γ t‖) u := by
    refine (hγu'.continuousOn_norm_curveVelocityWithin hu.uniqueMDiffOn).congr fun t ht ↦ ?_
    dsimp only
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht)]
  have hcont_speed0 : ContinuousAt (fun t ↦ ‖TauCeti.Manifold.curveVelocity I γ t‖) 0 :=
    hcont_speed.continuousAt (hu.mem_nhds h0u)
  have hev_speed : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖TauCeti.Manifold.curveVelocity I γ t‖ ≤ (5 / 4 : ℝ) * gnorm := by
    have hlt : ‖TauCeti.Manifold.curveVelocity I γ 0‖ < (5 / 4 : ℝ) * gnorm := by
      rw [hvel_norm0]
      linarith
    exact (hcont_speed0.eventually (gt_mem_nhds hlt)).mono fun t ht ↦ ht.le
  have hderiv_ρ : HasDerivAt (ρ ∘ γ) (-(gnorm ^ 2)) 0 := by
    have hγ_mf : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.curveVelocity I γ 0)) :=
      TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγcd.mdifferentiableAt one_ne_zero)
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve ((hρ (γ 0)).mdifferentiableAt one_ne_zero)
      hγ_mf
    have hval : mvfderiv I ρ (γ 0) (TauCeti.Manifold.curveVelocity I γ 0) = -(gnorm ^ 2) := by
      calc
        mvfderiv I ρ (γ 0) (TauCeti.Manifold.curveVelocity I γ 0) =
            mvfderiv I ρ y (-TauCeti.Manifold.mgradient I ρ y) :=
          hmvf_heq hγ0 (heq_of_eq hγvel)
        _ = -(mvfderiv I ρ y (TauCeti.Manifold.mgradient I ρ y)) := map_neg _ _
        _ = -(inner ℝ (TauCeti.Manifold.mgradient I ρ y)
            (TauCeti.Manifold.mgradient I ρ y)) := by
          rw [TauCeti.Manifold.inner_mgradient]
        _ = -(gnorm ^ 2) := by rw [real_inner_self_eq_norm_sq]
    rwa [hval] at hd
  have hev_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ * (ρ (γ t) - ρ y) < -(3 / 4 : ℝ) * gnorm ^ 2 := by
    have hlt : -(gnorm ^ 2) < -(3 / 4 : ℝ) * gnorm ^ 2 := by nlinarith [sq_pos_of_pos hgnorm_pos]
    have htend := hderiv_ρ.tendsto_slope_zero
    have hev := htend.eventually (gt_mem_nhds hlt)
    refine hev.mono fun t ht ↦ ?_
    simpa only [Function.comp_apply, zero_add, hγ0, smul_eq_mul] using ht
  have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ u ∧ ‖TauCeti.Manifold.curveVelocity I γ t‖ ≤ (5 / 4 : ℝ) * gnorm ∧
        t⁻¹ * (ρ (γ t) - ρ y) < -(3 / 4 : ℝ) * gnorm ^ 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ u :=
      nhdsWithin_le_nhds (hu.mem_nhds h0u)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖TauCeti.Manifold.curveVelocity I γ t‖ ≤ (5 / 4 : ℝ) * gnorm :=
      nhdsWithin_le_nhds hev_speed
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (ρ (γ t) - ρ y) < -(3 / 4 : ℝ) * gnorm ^ 2 :=
      nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht) hev_slope
    exact h1.and (h2.and h3)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_all)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hdist_s : ∀ {s : ℝ}, 0 < s → s ≤ t → dist s 0 < δ := fun hs0 hst ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    dsimp only [t] at hst
    linarith
  have hsub_u : Icc (0 : ℝ) t ⊆ u := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact h0u
    · exact (hδ_ball (hdist_s hs_pos hs.2) hs_pos).1
  have hsub_speed : ∀ s ∈ Icc (0 : ℝ) t,
      ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ (5 / 4 : ℝ) * gnorm := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hvel_norm0]
      linarith
    · exact (hδ_ball (hdist_s hs_pos hs.2) hs_pos).2.1
  let K : NNReal := ⟨(5 / 4 : ℝ) * gnorm, by positivity⟩
  have hlip : LipschitzOnWith K γ (Icc (0 : ℝ) t) :=
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Icc
      (fun s hs ↦ hγu'.contMDiffAt (hu.mem_nhds (hsub_u hs))) hsub_speed
  have hdist : dist (γ t) y ≤ (5 / 4 : ℝ) * gnorm * t := by
    have hd := hlip.dist_le_mul t (right_mem_Icc.mpr ht_pos.le) 0 (left_mem_Icc.mpr ht_pos.le)
    rw [hγ0, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hd
    dsimp only [K, NNReal.coe_mk] at hd
    exact hd
  have hslope_t : t⁻¹ * (ρ (γ t) - ρ y) < -(3 / 4 : ℝ) * gnorm ^ 2 :=
    (hδ_ball (hdist_s ht_pos le_rfl) ht_pos).2.2
  have hdiff_ρ : ρ (γ t) - ρ y < -(3 / 4 : ℝ) * t * gnorm ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hslope_t ht_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hek_t := hekeland (γ t)
  have h58 : (c / 2) * dist (γ t) y ≤ (5 / 8 : ℝ) * t * gnorm ^ 2 := by
    calc
      (c / 2) * dist (γ t) y ≤ (c / 2) * ((5 / 4 : ℝ) * gnorm * t) := by gcongr
      _ = (5 / 8 : ℝ) * t * (c * gnorm) := by ring
      _ ≤ (5 / 8 : ℝ) * t * (gnorm * gnorm) := by gcongr
      _ = (5 / 8 : ℝ) * t * gnorm ^ 2 := by ring
  have hsq_pos : 0 < t * gnorm ^ 2 := mul_pos ht_pos (sq_pos_of_pos hgnorm_pos)
  linarith

/-- Joint satisfiability of the hypotheses of the seventh theorem in `arXiv:2411.07260` is false
under standard Lean axioms: no nonempty smooth complete Riemannian manifold admits a positive
smooth function with gradient norm bounded away from zero almost everywhere. -/
theorem theorem7_hypotheses_inconsistent : ¬ Theorem7Hypotheses := by
  intro h
  rw [theorem7Hypotheses_iff] at h
  rcases h with ⟨E, _, _, _, H, _, I, _, M, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ρ, a, b, c, δ, p, hc, _, hρ, hρ_pos, hae, _⟩
  exact not_exists_smooth_pos_mgradient_ge I hc
    (hρ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hρ_pos hae

/-! ### Counterexample to the incomplete-manifold variant -/

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def e0 : E2 := EuclideanSpace.single 0 1

@[simp]
private lemma e0_apply_zero : e0 0 = 1 := by
  simp [e0]

@[simp]
private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma inner_e0_eq (v : E2) : inner ℝ e0 v = v 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

private def halfPlane : Opens E2 :=
  ⟨{p : E2 | 0 < p 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩

private lemma mem_halfPlane_iff (p : E2) : p ∈ (halfPlane : Set E2) ↔ 0 < p 0 :=
  Iff.rfl

private lemma convex_halfPlane : Convex ℝ (halfPlane : Set E2) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfPlane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

private lemma mgradient_halfPlane_eq (f : E2 → ℝ) (p : halfPlane) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2
        (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
    let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ∞)
    TauCeti.Manifold.mgradient 𝓘(ℝ, E2) (f ∘ (Subtype.val : halfPlane → E2)) p =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) f (p : E2)) := by
  intro _ _
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  rw [TauCeti.Manifold.inner_tangentSpace_open]
  have hinner :
      RiemannianBundle.g.inner (p : E2)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
              (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) f (p : E2))))
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p v) =
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) f (p : E2))
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p v) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hinner, TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) f (p : E2) v =
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (f ∘ (Subtype.val : halfPlane → E2)) p v
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply v).symm

private lemma hasDerivAt_rho1d {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s + Real.log (1 + s)) (1 + (1 + t)⁻¹) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
    (hasDerivAt_id' t).const_add (1 : ℝ)
  simpa [one_div] using (hasDerivAt_id' t).fun_add (hd.log h1t.ne')

private lemma hasDerivAt_inv1d {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + (1 + s)⁻¹) ^ 2)
      (2 * (1 + (1 + t)⁻¹) * (-((1 + t) ^ 2)⁻¹)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
    (hasDerivAt_id' t).const_add (1 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-((1 + t) ^ 2)⁻¹) t := by
    convert hd.inv h1t.ne' using 1
    simp [neg_div]
  have hsum : HasDerivAt (fun s : ℝ ↦ 1 + (1 + s)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
    hinv.const_add (1 : ℝ)
  convert hsum.pow 2 using 1
  ring

private lemma trace_smulRight_proj0 (c : ℝ) :
    LinearMap.trace ℝ E2
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (c • e0)).toLinearMap) = c := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply, b, e0]

/-- Formal counterexample to `Theorem7IncompleteStmt` under standard Lean axioms, obtained on the
incomplete convex open half-plane `U = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0}` with
`ρ(p) = p 0 + Real.log (1 + p 0)`, `a(p) = 1`, `b(p) = 2 / (1 + p 0) ^ 2`, `c = 1`, `δ = 0`,
`p = 3`, and dilated test functions `φ_L(p) = B₀(L⁻¹ • p)` as `L → ∞`. -/
theorem theorem7_incomplete_counterexample : ¬ Theorem7IncompleteStmt := by
  classical
  intro hthm
  rw [theorem7IncompleteStmt_iff] at hthm
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ∞)
  let _ : LocallyCompactSpace halfPlane := halfPlane.isOpen.locallyCompactSpace
  let _ : SigmaCompactSpace halfPlane := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : IsRiemannianManifold 𝓘(ℝ, E2) halfPlane :=
    halfPlane.isRiemannianManifold_of_convex convex_halfPlane
  let _ : Nonempty halfPlane := ⟨⟨e0, by simp [halfPlane]⟩⟩
  let _ : ConnectedSpace halfPlane :=
    Subtype.connectedSpace ⟨⟨e0, by simp [halfPlane]⟩, convex_halfPlane.isPreconnected⟩
  let _ : NoncompactSpace halfPlane := by
    refine ⟨fun hcomp ↦ ?_⟩
    have hK : IsCompact (halfPlane : Set E2) := by
      have himg : Subtype.val '' (univ : Set halfPlane) = (halfPlane : Set E2) :=
        Subtype.coe_image_univ _
      rw [← himg]
      exact hcomp.image continuous_subtype_val
    have h0_mem : (0 : E2) ∈ (halfPlane : Set E2) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • e0) atTop (𝓝 (0 : E2)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.smul_const e0
      refine hK.isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [mem_halfPlane_iff, PiLp.smul_apply, smul_eq_mul, e0_apply_zero, mul_one]
      positivity
    change (0 : ℝ) < (0 : E2) 0 at h0_mem
    simp at h0_mem
  let rhoE : E2 → ℝ := fun x ↦ x 0 + Real.log (1 + x 0)
  let ρ : halfPlane → ℝ := rhoE ∘ Subtype.val
  let a : halfPlane → ℝ := fun _ ↦ 1
  let b : halfPlane → ℝ := fun p ↦ 2 / (1 + (p : E2) 0) ^ 2
  have hρ_cdAt : ∀ x ∈ (halfPlane : Set E2), ContDiffAt ℝ ∞ rhoE x := by
    intro x hx
    rw [mem_halfPlane_iff] at hx
    have h0 : ContDiffAt ℝ ∞ (fun y : E2 ↦ y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun y : E2 ↦ 1 + y 0) x := contDiffAt_const.add h0
    have hlog : ContDiffAt ℝ ∞ (fun y : E2 ↦ Real.log (1 + y 0)) x :=
      h1.log (by linarith : 1 + x 0 ≠ 0)
    exact h0.add hlog
  have hρ_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ := by
    intro p
    exact (hρ_cdAt p.1 p.2).contMDiffAt.comp p (contMDiff_subtype_val p)
  have hρ_pos : ∀ p : halfPlane, 0 < ρ p := by
    intro p
    have hp : 0 < (p : E2) 0 := p.2
    have hlog : 0 ≤ Real.log (1 + (p : E2) 0) := Real.log_nonneg (by linarith)
    dsimp [ρ, rhoE]
    linarith
  have hgrad_rhoE : ∀ x ∈ (halfPlane : Set E2),
      gradient rhoE x = (1 + (1 + x 0)⁻¹) • e0 := by
    intro x hx
    rw [mem_halfPlane_iff] at hx
    have hproj : HasFDerivAt (fun y : E2 ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hcomp : HasFDerivAt rhoE
        ((1 + (1 + x 0)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
      simpa only [Function.comp_def, smul_eq_mul, mul_one] using
        (hasDerivAt_rho1d hx).comp_hasFDerivAt x hproj
    apply (InnerProductSpace.toDual ℝ E2).injective
    rw [gradient, LinearIsometryEquiv.apply_symm_apply, hcomp.fderiv]
    ext v
    rw [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real, inner_e0_eq]
    rfl
  have hgrad_ρ : ∀ p : halfPlane,
      TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
          (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) rhoE (p : E2)) := fun p ↦
    mgradient_halfPlane_eq rhoE p
  have hnorm_grad_ρ : ∀ p : halfPlane,
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ = 1 + (1 + (p : E2) 0)⁻¹ := by
    intro p
    rw [hgrad_ρ p, TauCeti.Manifold.norm_tangentSpace_open,
      ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad_rhoE p.1 p.2,
      norm_smul, norm_e0, mul_one, Real.norm_of_nonneg]
    have hp : 0 < (p : E2) 0 := p.2
    positivity
  have hgrad_ρ_ge : ∀ᵐ p ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane,
      (1 : ℝ) ≤ ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hnorm_grad_ρ p]
    have hp : 0 < (p : E2) 0 := p.2
    have hinv : 0 ≤ (1 + (p : E2) 0)⁻¹ := by positivity
    linarith
  have hb_meas : Measurable b :=
    measurable_const.div (((continuous_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        continuous_subtype_val)).pow 2).measurable)
  have hb_nonneg : ∀ p : halfPlane, 0 ≤ b p := fun p ↦ by
    dsimp [b]
    positivity
  have ha_grad : ∀ᵐ p ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane,
      0 ≤ inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) a p)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [TauCeti.Manifold.mgradient_const, Pi.zero_apply, inner_zero_left]
  have hvol_U : TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane =
      (volume : Measure E2).comap (Subtype.val : halfPlane → E2) := by
    rw [TauCeti.Manifold.riemannianVolume_open_eq_comap halfPlane,
      TauCeti.Manifold.riemannianVolume_euclideanSpace 2]
  have hdist : HasDistributionalNegDivPLaplaceLowerBound 𝓘(ℝ, E2) a b ρ 0 3 := by
    rw [hasDistributionalNegDivPLaplaceLowerBound_iff]
    intro ψ hψ hψc hψ0
    let psiE : E2 → ℝ := Subtype.val.extend ψ 0
    let K : Set E2 := Subtype.val '' tsupport ψ
    have hK_comp : IsCompact K := hψc.image continuous_subtype_val
    have hK_sub : K ⊆ (halfPlane : Set E2) := by
      rintro _ ⟨p, -, rfl⟩
      exact p.2
    have hpsiE_zero_off : ∀ x ∉ K, psiE x = 0 := by
      intro x hx
      by_cases hxU : x ∈ (halfPlane : Set E2)
      · have hxts : (⟨x, hxU⟩ : halfPlane) ∉ tsupport ψ :=
          fun hmem ↦ hx ⟨⟨x, hxU⟩, hmem, rfl⟩
        have heq : psiE x = ψ ⟨x, hxU⟩ := Subtype.val_injective.extend_apply ψ 0 ⟨x, hxU⟩
        rw [heq]
        exact image_eq_zero_of_notMem_tsupport hxts
      · exact Function.extend_apply' ψ (0 : E2 → ℝ) x fun ⟨p, hp⟩ ↦ hxU (hp ▸ p.2)
    have hpsiE_supp : HasCompactSupport psiE := HasCompactSupport.intro hK_comp hpsiE_zero_off
    have hpsiE_cd : ContDiff ℝ ∞ psiE := by
      have hpsiE_m : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ psiE := by
        intro x
        by_cases hxU : x ∈ (halfPlane : Set E2)
        · exact (hψ ⟨x, hxU⟩).extend_subtypeVal 0
        · have hxK : x ∉ K := fun hmem ↦ hxU (hK_sub hmem)
          refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
          exact hpsiE_zero_off y hy
      exact contMDiff_iff_contDiff.mp hpsiE_m
    have hpsiE_eq : ∀ p : halfPlane, psiE (p : E2) = ψ p := fun p ↦
      Subtype.val_injective.extend_apply ψ 0 p
    have hgrad_ψ : ∀ p : halfPlane,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p =
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
            (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) psiE (p : E2)) := by
      intro p
      have hcomp_eq : ψ = psiE ∘ (Subtype.val : halfPlane → E2) :=
        funext fun q ↦ (hpsiE_eq q).symm
      rw [hcomp_eq]
      exact mgradient_halfPlane_eq psiE p
    have hint_lhs_U : Integrable (fun p : halfPlane ↦ b p * (ρ p) ^ (-(0 : ℝ)) * ψ p)
        (TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane) := by
      have hcont : Continuous (fun p : halfPlane ↦ b p * (ρ p) ^ (-(0 : ℝ)) * ψ p) := by
        have hb_cont : Continuous b :=
          continuous_const.div ((continuous_const.add
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              continuous_subtype_val)).pow 2) fun p ↦ by
            have hp : 0 < (p : E2) 0 := p.2
            positivity
        have hbp : Continuous (fun p : halfPlane ↦ b p * ψ p) := hb_cont.mul hψ.continuous
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hbp
      exact hcont.integrable_of_hasCompactSupport hψc.mul_left
    have hint_rhs_U : Integrable (fun p : halfPlane ↦
        a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ ^ ((3 : ℝ) - 2) *
          inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p)
            (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p))
        (TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane) := by
      have hcont : Continuous (fun p : halfPlane ↦
          a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ ^ ((3 : ℝ) - 2) *
            inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p)
              (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p)) := by
        have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 1 ρ := hρ_cd.of_le (by simp)
        have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
        have hnorm : Continuous (fun p : halfPlane ↦
            ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ ^ ((3 : ℝ) - 2)) :=
          (TauCeti.Manifold.continuous_norm_mgradient h1).rpow_const fun _ ↦ Or.inr (by norm_num)
        exact (continuous_const.mul hnorm).mul
          (TauCeti.Manifold.continuous_inner_mgradient h1 h2)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine hψc.mono' fun p hp ↦ by_contra fun hp_not ↦ hp ?_
      have hev : ψ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp_not
      have hzm : TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p = 0 := by
        rw [TauCeti.Manifold.mgradient_def, hev.mvfderiv_eq, mvfderiv_zero, map_zero]
      simp [hzm]
    refine ⟨hint_rhs_U, hint_lhs_U, ?_⟩
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · have hψ_zero : ψ = 0 := funext fun p ↦ by
        apply image_eq_zero_of_notMem_tsupport
        intro hp
        have : (p : E2) ∈ K := ⟨p, hp, rfl⟩
        rw [hK_empty] at this
        exact this
      subst hψ_zero
      simp
    · obtain ⟨q₀, hq₀K, hq₀_min⟩ :=
        hK_comp.exists_isMinOn hK_ne
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
      let δ₀ : ℝ := q₀ 0
      have hδ₀_pos : 0 < δ₀ := (hK_sub hq₀K : q₀ ∈ (halfPlane : Set E2))
      have hK_ge : ∀ x ∈ K, δ₀ ≤ x 0 := fun x hx ↦ hq₀_min hx
      let χ : E2 → ℝ := fun x ↦ Real.smoothTransition (x 0 / (δ₀ / 3) - 1)
      let XE : E2 → E2 := fun x ↦ (χ x * (1 + (1 + x 0)⁻¹) ^ 2) • e0
      have hχ_zero : ∀ x : E2, x 0 ≤ δ₀ / 3 → χ x = 0 := fun x hx ↦ by
        apply Real.smoothTransition.zero_of_nonpos
        have : x 0 / (δ₀ / 3) ≤ 1 := (div_le_one (by positivity)).mpr hx
        linarith
      have hχ_one : ∀ x : E2, (2 / 3 : ℝ) * δ₀ ≤ x 0 → χ x = 1 := fun x hx ↦ by
        apply Real.smoothTransition.one_of_one_le
        have h2 : 2 ≤ x 0 / (δ₀ / 3) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hXE_cd : ContDiff ℝ ∞ XE := by
        rw [contDiff_iff_contDiffAt]
        intro x
        rcases lt_or_ge (x 0) (δ₀ / 3) with hx_lt | hx_ge
        · have hev : XE =ᶠ[𝓝 x] 0 := by
            have hopen : IsOpen {y : E2 | y 0 < δ₀ / 3} :=
              isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
            filter_upwards [hopen.mem_nhds hx_lt] with y hy
            simp [XE, hχ_zero y hy.le]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx_ge
          have h0 : ContDiffAt ℝ ∞ (fun y : E2 ↦ y 0) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
          have hχ_cd : ContDiffAt ℝ ∞ χ x :=
            (Real.smoothTransition.contDiffAt).comp x ((h0.div_const _).sub contDiffAt_const)
          have h1 : ContDiffAt ℝ ∞ (fun y : E2 ↦ 1 + y 0) x := contDiffAt_const.add h0
          have hinv_cd : ContDiffAt ℝ ∞ (fun y : E2 ↦ (1 + (1 + y 0)⁻¹) ^ 2) x :=
            (contDiffAt_const.add (h1.inv (by linarith))).pow 2
          exact (hχ_cd.mul hinv_cd).smul contDiffAt_const
      have hXE_near_K : ∀ x ∈ K,
          XE =ᶠ[𝓝 x] fun y : E2 ↦ ((1 + (1 + y 0)⁻¹) ^ 2) • e0 := by
        intro x hx
        have hopen : IsOpen {y : E2 | (2 / 3 : ℝ) * δ₀ < y 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have hx_mem : (2 / 3 : ℝ) * δ₀ < x 0 := by linarith [hK_ge x hx]
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        simp [XE, hχ_one y hy.le]
      let X : (y : E2) → TangentSpace 𝓘(ℝ, E2) y := XE
      have hdiv_K : ∀ x ∈ K,
          TauCeti.Manifold.divergence 𝓘(ℝ, E2) X x =
            -(2 * (1 + (1 + x 0)⁻¹) / (1 + x 0) ^ 2) := by
        intro x hx
        have hxU : 0 < x 0 := hK_sub hx
        have hd_X : HasFDerivAt X
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
              ((2 * (1 + (1 + x 0)⁻¹) * (-((1 + x 0) ^ 2)⁻¹)) • e0)) x := by
          have hproj : HasFDerivAt (fun y : E2 ↦ y 0)
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          have hsmul_eq :
              ((2 * (1 + (1 + x 0)⁻¹) * (-((1 + x 0) ^ 2)⁻¹)) •
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight e0 =
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
                  ((2 * (1 + (1 + x 0)⁻¹) * (-((1 + x 0) ^ 2)⁻¹)) • e0) := by
            ext v
            simp [smul_smul, mul_comm]
          have hd0 : HasFDerivAt (fun y : E2 ↦ ((1 + (1 + y 0)⁻¹) ^ 2) • e0)
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
                ((2 * (1 + (1 + x 0)⁻¹) * (-((1 + x 0) ^ 2)⁻¹)) • e0)) x := by
            rw [← hsmul_eq]
            exact ((hasDerivAt_inv1d hxU).comp_hasFDerivAt x hproj).smul_const e0
          exact hd0.congr_of_eventuallyEq (hXE_near_K x hx)
        rw [TauCeti.Manifold.divergence_eq_trace_fderiv_model_space hd_X.differentiableAt,
          hd_X.fderiv, trace_smulRight_proj0]
        ring
      have hXE1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent 1 (T% X) := by
        rw [contMDiff_vectorSpace_iff_contDiff]
        exact hXE_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      have hibp := TauCeti.Manifold.integral_mul_divergence (I := 𝓘(ℝ, E2))
        (hpsiE_cd.of_le (by simp : (1 : ℕ∞) ≤ ∞)).contMDiff hpsiE_supp hXE1
      rw [TauCeti.Manifold.riemannianVolume_euclideanSpace 2] at hibp
      let lhs_E : E2 → ℝ := fun x ↦
        (if x ∈ (halfPlane : Set E2) then 2 / (1 + x 0) ^ 2 else 0) * psiE x
      let rhs_E : E2 → ℝ := fun x ↦
        (if x ∈ (halfPlane : Set E2) then (1 + (1 + x 0)⁻¹) ^ 2 else 0) *
          inner ℝ e0 (gradient psiE x)
      have hpt_bound :
          ∀ x : E2, lhs_E x ≤ -(psiE x * TauCeti.Manifold.divergence 𝓘(ℝ, E2) X x) := by
        intro x
        by_cases hxK : x ∈ K
        · have hxU : x ∈ (halfPlane : Set E2) := hK_sub hxK
          have hx0 : 0 < x 0 := hxU
          have hpsiE_nn : 0 ≤ psiE x := by
            change 0 ≤ psiE ((⟨x, hxU⟩ : halfPlane) : E2)
            rw [hpsiE_eq ⟨x, hxU⟩]
            exact hψ0 ⟨x, hxU⟩
          rw [hdiv_K x hxK]
          dsimp [lhs_E]
          simp only [hxU, ↓reduceIte]
          have hgt1 : (1 : ℝ) ≤ 1 + (1 + x 0)⁻¹ := by
            have : 0 ≤ (1 + x 0)⁻¹ := by positivity
            linarith
          have hnum : (2 : ℝ) ≤ 2 * (1 + (1 + x 0)⁻¹) :=
            le_mul_of_one_le_right (by norm_num) hgt1
          have h2 : 2 / (1 + x 0) ^ 2 ≤ 2 * (1 + (1 + x 0)⁻¹) / (1 + x 0) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
          nlinarith
        · have hz : psiE x = 0 := hpsiE_zero_off x hxK
          simp [lhs_E, hz]
      have hint_lhs_E : Integrable lhs_E volume := by
        have heq_on : Set.EqOn lhs_E (fun x ↦ (2 / (1 + x 0) ^ 2) * psiE x) K :=
          fun x hx ↦ by
            dsimp [lhs_E]
            simp only [hK_sub hx, ↓reduceIte]
        have hintK : IntegrableOn (fun x ↦ (2 / (1 + x 0) ^ 2) * psiE x) K volume := by
          have hcont : ContinuousOn (fun x : E2 ↦ (2 / (1 + x 0) ^ 2) * psiE x) K := by
            refine ContinuousOn.mul ?_ hpsiE_cd.continuous.continuousOn
            refine continuousOn_const.div ?_ fun x hx ↦ ?_
            · exact ((continuous_const.add
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2).continuousOn
            · have hxU : 0 < x 0 := hK_sub hx
              positivity
          exact hcont.integrableOn_compact hK_comp
        refine (hintK.integrable_indicator hK_comp.measurableSet).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          exact (heq_on hx).symm
        · rw [indicator_of_notMem hx]
          simp [lhs_E, hpsiE_zero_off x hx]
      have hint_div_E : Integrable
          (fun x ↦ -(psiE x * TauCeti.Manifold.divergence 𝓘(ℝ, E2) X x)) volume := by
        refine Integrable.neg ?_
        have hcont : Continuous (fun x ↦ psiE x * TauCeti.Manifold.divergence 𝓘(ℝ, E2) X x) :=
          hpsiE_cd.continuous.mul
            (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := ∞) (k := 1)
              (by norm_num) (by norm_num) hXE1).continuous
        exact hcont.integrable_of_hasCompactSupport hpsiE_supp.mul_right
      have hint_ineq := integral_mono hint_lhs_E hint_div_E hpt_bound
      have hmvf_eq : (fun x : E2 ↦ mvfderiv 𝓘(ℝ, E2) psiE x (X x)) = rhs_E := by
        ext x
        by_cases hxK : x ∈ K
        · have hxU : x ∈ (halfPlane : Set E2) := hK_sub hxK
          dsimp [rhs_E]
          simp only [hxU, ↓reduceIte]
          have hX_val : XE x = ((1 + (1 + x 0)⁻¹) ^ 2) • e0 :=
            (hXE_near_K x hxK).eq_of_nhds
          rw [← TauCeti.Manifold.inner_mgradient_right,
            TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl]
          change inner ℝ (XE x) (gradient psiE x) =
            (1 + (1 + x 0)⁻¹) ^ 2 * inner ℝ e0 (gradient psiE x)
          rw [hX_val]
          exact real_inner_smul_left e0 (gradient psiE x) ((1 + (1 + x 0)⁻¹) ^ 2)
        · have hev : psiE =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds hxK) hpsiE_zero_off
          have hgrad0 : gradient psiE x = 0 := by
            rw [gradient, hev.fderiv_eq]
            simp
          have hmvf0 : mvfderiv 𝓘(ℝ, E2) psiE x (X x) = 0 := by
            simp [hev.mvfderiv_eq]
          dsimp [rhs_E]
          rw [hmvf0, hgrad0, inner_zero_right, mul_zero]
      rw [integral_neg, hibp, neg_neg, hmvf_eq] at hint_ineq
      have hU_lhs : ∫ p : halfPlane, b p * (ρ p) ^ (-(0 : ℝ)) * ψ p
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane = ∫ x : E2, lhs_E x ∂volume := by
        rw [hvol_U]
        have hfn : (fun p : halfPlane ↦ b p * (ρ p) ^ (-(0 : ℝ)) * ψ p) =
            fun p : halfPlane ↦ lhs_E (p : E2) := by
          ext p
          simp [lhs_E, b, hpsiE_eq p]
        rw [hfn]
        refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
          (s := (halfPlane : Set E2)) (f := lhs_E) halfPlane.isOpen.measurableSet ?_).symm
        filter_upwards [ae_restrict_mem halfPlane.isOpen.measurableSet.compl] with x hx
        simp only [lhs_E, show ¬ (x ∈ (halfPlane : Set E2)) from hx, ↓reduceIte, zero_mul,
          Pi.zero_apply]
      have hU_rhs : ∫ p : halfPlane,
          a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ ^ ((3 : ℝ) - 2) *
            inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p)
              (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane = ∫ x : E2, rhs_E x ∂volume := by
        rw [hvol_U]
        have hfn : (fun p : halfPlane ↦
            a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p‖ ^ ((3 : ℝ) - 2) *
              inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p)
                (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ψ p)) =
            fun p : halfPlane ↦ rhs_E (p : E2) := by
          ext p
          have hnormp := hnorm_grad_ρ p
          rw [hnormp, hgrad_ρ p, hgrad_ψ p, TauCeti.Manifold.inner_tangentSpace_open]
          have hinner_eq :
              RiemannianBundle.g.inner (p : E2)
                  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p
                    ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
                      (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) rhoE (p : E2))))
                  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p
                    ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).symm
                      (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) psiE (p : E2)))) =
                (1 + (1 + (p : E2) 0)⁻¹) * inner ℝ e0 (gradient psiE (p : E2)) := by
            rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
            change inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) rhoE (p : E2))
                (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) psiE (p : E2)) =
              (1 + (1 + (p : E2) 0)⁻¹) * inner ℝ e0 (gradient psiE (p : E2))
            rw [TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl rhoE (p : E2),
              TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl psiE (p : E2),
              hgrad_rhoE (p : E2) p.2]
            exact real_inner_smul_left e0 (gradient psiE (p : E2)) (1 + (1 + (p : E2) 0)⁻¹)
          rw [hinner_eq]
          have hp_mem : (p : E2) ∈ (halfPlane : Set E2) := p.2
          dsimp [rhs_E, a]
          simp only [hp_mem, ↓reduceIte]
          rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
          ring
        rw [hfn]
        refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
          (s := (halfPlane : Set E2)) (f := rhs_E) halfPlane.isOpen.measurableSet ?_).symm
        filter_upwards [ae_restrict_mem halfPlane.isOpen.measurableSet.compl] with x hx
        simp only [rhs_E, show ¬ (x ∈ (halfPlane : Set E2)) from hx, ↓reduceIte, zero_mul,
          Pi.zero_apply]
      rw [hU_lhs, hU_rhs]
      exact hint_ineq
  obtain ⟨C₁, hC₁, hbound⟩ := hthm E2 E2 𝓘(ℝ, E2) halfPlane (by simp [E2])
    ρ a b 1 0 3 zero_lt_one (by norm_num) hρ_cd hρ_pos hgrad_ρ_ge contMDiff_const hb_meas
    (fun _ ↦ zero_le_one) hb_nonneg ha_grad hdist
  let B₀ : ContDiffBump ((2 : ℝ) • e0) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let I₀ : ℝ := ∫ y : E2, |B₀ y| ^ (3 : ℝ) ∂volume
  let J₀ : ℝ := ∫ y : E2, ‖gradient B₀ y‖ ^ (3 : ℝ) ∂volume
  have hI₀_cont : Continuous (fun y : E2 ↦ |B₀ y| ^ (3 : ℝ)) :=
    B₀.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hI₀_supp : HasCompactSupport (fun y : E2 ↦ |B₀ y| ^ (3 : ℝ)) := by
    refine B₀.hasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ (3 : ℝ)) ?_
    simp
  have hI₀_int : Integrable (fun y : E2 ↦ |B₀ y| ^ (3 : ℝ)) volume :=
    hI₀_cont.integrable_of_hasCompactSupport hI₀_supp
  have hI₀_pos : 0 < I₀ := by
    refine integral_pos_of_integrable_nonneg_ne_zero hI₀_cont hI₀_int
      (fun y ↦ Real.rpow_nonneg (abs_nonneg _) _) (x := (2 : ℝ) • e0) ?_
    have hB : B₀ ((2 : ℝ) • e0) = 1 :=
      B₀.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [hB]
  let c₀ : ℝ := (C₁ / 3) ^ (3 : ℝ) * (1 / 8 : ℝ) * I₀
  have hc₀_pos : 0 < c₀ := by positivity
  let L : ℝ := max 1 (2 * |J₀| / c₀ + 1)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let φ_E : E2 → ℝ := fun x ↦ B₀ (L⁻¹ • x)
  let φ : halfPlane → ℝ := φ_E ∘ Subtype.val
  have hφ_E_cd : ContDiff ℝ ∞ φ_E :=
    B₀.contDiff.comp (contDiff_id.const_smul L⁻¹)
  have hφ_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ φ :=
    hφ_E_cd.contMDiff.comp contMDiff_subtype_val
  let K_L : Set E2 := {x : E2 | L⁻¹ • x ∈ closedBall ((2 : ℝ) • e0) (1 / 2)}
  have hK_L_sub : K_L ⊆ (halfPlane : Set E2) := by
    intro x hx
    rw [mem_halfPlane_iff]
    have hnorm : ‖L⁻¹ • x - (2 : ℝ) • e0‖ ≤ 1 / 2 := by
      simpa [K_L, mem_closedBall, dist_eq_norm] using hx
    have hcoord : |(L⁻¹ • x - (2 : ℝ) • e0) 0| ≤ 1 / 2 :=
      (PiLp.norm_apply_le _ 0).trans hnorm
    have hsub : (L⁻¹ • x - (2 : ℝ) • e0) 0 = L⁻¹ * x 0 - 2 := by
      simp [e0]
    have h0 : -(1 / 2 : ℝ) ≤ L⁻¹ * x 0 - 2 ∧ L⁻¹ * x 0 - 2 ≤ 1 / 2 := by
      rw [← hsub]
      exact abs_le.mp hcoord
    have hmul : (3 / 2 : ℝ) * L ≤ x 0 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [h0.1] : (3 / 2 : ℝ) ≤ L⁻¹ * x 0) hL_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, mul_comm L (3 / 2)] at h1
      exact h1
    linarith
  have hK_L_upper : ∀ x ∈ K_L, x 0 ≤ (5 / 2 : ℝ) * L := by
    intro x hx
    have hnorm : ‖L⁻¹ • x - (2 : ℝ) • e0‖ ≤ 1 / 2 := by
      simpa [K_L, mem_closedBall, dist_eq_norm] using hx
    have hcoord : |(L⁻¹ • x - (2 : ℝ) • e0) 0| ≤ 1 / 2 :=
      (PiLp.norm_apply_le _ 0).trans hnorm
    have hsub : (L⁻¹ • x - (2 : ℝ) • e0) 0 = L⁻¹ * x 0 - 2 := by
      simp [e0]
    have h0 : L⁻¹ * x 0 - 2 ≤ 1 / 2 := by
      rw [← hsub]
      exact (abs_le.mp hcoord).2
    have hmul := mul_le_mul_of_nonneg_left (by linarith : L⁻¹ * x 0 ≤ 5 / 2) hL_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, mul_comm L (5 / 2)] at hmul
  have hK_L_eq : K_L = (fun y : E2 ↦ L • y) '' closedBall ((2 : ℝ) • e0) (1 / 2) := by
    ext x
    simp only [K_L, Set.mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      refine ⟨L⁻¹ • x, hx, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
    · rintro ⟨y, hy, rfl⟩
      rwa [smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul]
  have hK_L_comp : IsCompact K_L := by
    rw [hK_L_eq]
    exact (isCompact_closedBall _ _).image (continuous_const_smul L)
  have hφ_E_zero_off : ∀ x ∉ K_L, φ_E x = 0 := by
    intro x hx
    apply B₀.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist (L⁻¹ • x) ((2 : ℝ) • e0)
    exact le_of_lt (by simpa [K_L, mem_closedBall] using hx)
  have hφ_supp : HasCompactSupport φ := by
    let K_U : Set halfPlane := Subtype.val ⁻¹' K_L
    have hK_U_comp : IsCompact K_U := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      dsimp [K_U]
      erw [Subtype.image_preimage_coe]
      rw [inter_eq_right.mpr hK_L_sub]
      exact hK_L_comp
    exact HasCompactSupport.intro hK_U_comp fun p hp ↦ hφ_E_zero_off (p : E2) hp
  have htest := hbound φ hφ_cd hφ_supp
  have hlhs_zero : ∫ p : halfPlane, |φ p| ^ (3 : ℝ) *
      inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) a p)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ p)
      ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane = 0 := by
    simp [a, TauCeti.Manifold.mgradient_const]
  have hgrad_φ_E : ∀ x : E2, gradient φ_E x = L⁻¹ • gradient B₀ (L⁻¹ • x) := by
    intro x
    have h1 : HasFDerivAt (fun y : E2 ↦ L⁻¹ • y)
        (L⁻¹ • ContinuousLinearMap.id ℝ E2) x :=
      (hasFDerivAt_id x).const_smul L⁻¹
    have h2 : HasFDerivAt (fun y : E2 ↦ B₀ y) (fderiv ℝ (fun y : E2 ↦ B₀ y) (L⁻¹ • x))
        (L⁻¹ • x) :=
      ((B₀.contDiff.of_le (by simp : (1 : ℕ∞) ≤ ∞)).differentiable one_ne_zero
        (L⁻¹ • x)).hasFDerivAt
    have hcomp : fderiv ℝ φ_E x = L⁻¹ • fderiv ℝ (fun y : E2 ↦ B₀ y) (L⁻¹ • x) := by
      have hc := (h2.comp x h1).fderiv
      have hlin : (fderiv ℝ (fun y : E2 ↦ B₀ y) (L⁻¹ • x)).comp
          (L⁻¹ • ContinuousLinearMap.id ℝ E2) =
          L⁻¹ • fderiv ℝ (fun y : E2 ↦ B₀ y) (L⁻¹ • x) := by
        ext v
        simp
      convert hc.trans hlin
      rfl
    rw [gradient, gradient, hcomp, map_smul]
  have hgrad_φ : ∀ p : halfPlane,
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) φ p‖ = L⁻¹ * ‖gradient B₀ (L⁻¹ • (p : E2))‖ := by
    intro p
    rw [mgradient_halfPlane_eq φ_E p,
      TauCeti.Manifold.norm_tangentSpace_open, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad_φ_E p.1,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL_pos).le]
  have hrhs_eq : ∫ p : halfPlane, a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) φ p‖ ^ (3 : ℝ)
      ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane = L⁻¹ * J₀ := by
    rw [hvol_U]
    have hfn : (fun p : halfPlane ↦ a p * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) φ p‖ ^ (3 : ℝ)) =
        fun p : halfPlane ↦ (L⁻¹ ^ (3 : ℝ)) * ‖gradient B₀ (L⁻¹ • (p : E2))‖ ^ (3 : ℝ) := by
      ext p
      rw [hgrad_φ p]
      dsimp [a]
      rw [one_mul, Real.mul_rpow (inv_pos.mpr hL_pos).le (norm_nonneg _)]
    rw [hfn]
    erw [(MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
      (s := (halfPlane : Set E2))
      (f := fun x : E2 ↦ (L⁻¹ ^ (3 : ℝ)) * ‖gradient B₀ (L⁻¹ • x)‖ ^ (3 : ℝ))
      halfPlane.isOpen.measurableSet ?_).symm]
    · rw [integral_const_mul]
      have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E2))
        (fun y : E2 ↦ ‖gradient B₀ y‖ ^ (3 : ℝ)) hL_pos.le
      have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hdim] at hscale
      dsimp only [smul_eq_mul] at hscale
      rw [hscale]
      have hpow : L⁻¹ ^ (3 : ℝ) * (L ^ 2 * J₀) = L⁻¹ * J₀ := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hL_pos.ne']
      exact hpow
    · filter_upwards [ae_restrict_mem halfPlane.isOpen.measurableSet.compl] with x hx
      have hxK : x ∉ K_L := fun hmem ↦ hx (hK_L_sub hmem)
      have hev : B₀ =ᶠ[𝓝 (L⁻¹ • x)] 0 := by
        have hopen : IsOpen (closedBall ((2 : ℝ) • e0) (1 / 2))ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds (by simpa [K_L] using hxK)] with y hy
        apply B₀.zero_of_le_dist
        change (1 / 2 : ℝ) ≤ dist y ((2 : ℝ) • e0)
        exact le_of_lt (by simpa [mem_closedBall] using hy)
      have hgrad0 : gradient B₀ (L⁻¹ • x) = 0 := by
        rw [gradient, hev.fderiv_eq]
        simp
      simp [hgrad0]
  have hlhs_ge : (1 / 8 : ℝ) * I₀ ≤
      ∫ p : halfPlane, b p * (ρ p) ^ (-(0 : ℝ)) * |φ p| ^ (3 : ℝ)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane := by
    rw [hvol_U]
    have hfn : (fun p : halfPlane ↦ b p * (ρ p) ^ (-(0 : ℝ)) * |φ p| ^ (3 : ℝ)) =
        fun p : halfPlane ↦
          (if (p : E2) ∈ K_L then 2 / (1 + (p : E2) 0) ^ 2 else 0) * |φ_E (p : E2)| ^ (3 : ℝ) := by
      ext p
      by_cases hpK : (p : E2) ∈ K_L
      · simp [b, φ, hpK]
      · have hz : φ_E (p : E2) = 0 := hφ_E_zero_off (p : E2) hpK
        simp [b, φ, hz]
    rw [hfn]
    erw [(MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
      (s := (halfPlane : Set E2))
      (f := fun x : E2 ↦
        (if x ∈ K_L then 2 / (1 + x 0) ^ 2 else 0) * |φ_E x| ^ (3 : ℝ))
      halfPlane.isOpen.measurableSet ?_).symm]
    · have hpt : ∀ x : E2, (1 / 8 : ℝ) * L⁻¹ ^ 2 * |B₀ (L⁻¹ • x)| ^ (3 : ℝ) ≤
          (if x ∈ K_L then 2 / (1 + x 0) ^ 2 else 0) * |φ_E x| ^ (3 : ℝ) := by
        intro x
        by_cases hxK : x ∈ K_L
        · simp only [hxK, ↓reduceIte]
          have hxu : x 0 ≤ (5 / 2 : ℝ) * L := hK_L_upper x hxK
          have hx_pos : 0 < x 0 := hK_L_sub hxK
          have h1x : 1 + x 0 ≤ 4 * L := by linarith
          have hb_ge : (1 / 8 : ℝ) * L⁻¹ ^ 2 ≤ 2 / (1 + x 0) ^ 2 := by
            have hsq : (1 + x 0) ^ 2 ≤ (4 * L) ^ 2 := by nlinarith
            calc
              (1 / 8 : ℝ) * L⁻¹ ^ 2 = 2 / (4 * L) ^ 2 := by field_simp [hL_pos.ne']; ring
              _ ≤ 2 / (1 + x 0) ^ 2 := by gcongr
          exact mul_le_mul_of_nonneg_right hb_ge (Real.rpow_nonneg (abs_nonneg _) _)
        · have hz : φ_E x = 0 := hφ_E_zero_off x hxK
          simp [φ_E, hz]
      have hint_low :
          Integrable (fun x : E2 ↦ (1 / 8 : ℝ) * L⁻¹ ^ 2 * |B₀ (L⁻¹ • x)| ^ (3 : ℝ)) volume := by
        have hcomp : Integrable (fun x : E2 ↦ |B₀ (L⁻¹ • x)| ^ (3 : ℝ)) volume :=
          MeasureTheory.Integrable.comp_smul hI₀_int (inv_ne_zero hL_pos.ne')
        exact hcomp.const_mul _
      have hint_top : Integrable
          (fun x : E2 ↦ (if x ∈ K_L then 2 / (1 + x 0) ^ 2 else 0) * |φ_E x| ^ (3 : ℝ))
          volume := by
        have hintK : IntegrableOn (fun x : E2 ↦ (2 / (1 + x 0) ^ 2) * |φ_E x| ^ (3 : ℝ))
            K_L volume := by
          have hcont :
              ContinuousOn (fun x : E2 ↦ (2 / (1 + x 0) ^ 2) * |φ_E x| ^ (3 : ℝ)) K_L := by
            refine ContinuousOn.mul ?_
              ((hφ_E_cd.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn)
            refine continuousOn_const.div ?_ fun x hx ↦ ?_
            · exact ((continuous_const.add
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2).continuousOn
            · have hxU : 0 < x 0 := hK_L_sub hx
              positivity
          exact hcont.integrableOn_compact hK_L_comp
        refine (hintK.integrable_indicator hK_L_comp.measurableSet).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K_L
        · simp only [indicator_of_mem hx, hx, ↓reduceIte]
        · simp only [indicator_of_notMem hx, hx, ↓reduceIte, zero_mul]
      have hmono := integral_mono hint_low hint_top hpt
      rw [integral_const_mul] at hmono
      have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E2))
        (fun y : E2 ↦ |B₀ y| ^ (3 : ℝ)) hL_pos.le
      have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hdim] at hscale
      dsimp only [smul_eq_mul] at hscale
      rw [hscale] at hmono
      have hcancel : (1 / 8 : ℝ) * L⁻¹ ^ 2 * (L ^ 2 * I₀) = (1 / 8 : ℝ) * I₀ := by
        field_simp [hL_pos.ne']
      rwa [hcancel] at hmono
    · filter_upwards [ae_restrict_mem halfPlane.isOpen.measurableSet.compl] with x hx
      have hxK : x ∉ K_L := fun hmem ↦ hx (hK_L_sub hmem)
      simp only [hxK, ↓reduceIte, zero_mul, Pi.zero_apply]
  rw [hlhs_zero, mul_zero, add_zero, hrhs_eq] at htest
  have hcomb : c₀ ≤ L⁻¹ * J₀ := calc
    c₀ = (C₁ / 3) ^ (3 : ℝ) * ((1 / 8 : ℝ) * I₀) := by dsimp [c₀]; ring
    _ ≤ (C₁ / 3) ^ (3 : ℝ) * ∫ p : halfPlane, b p * (ρ p) ^ (-(0 : ℝ)) * |φ p| ^ (3 : ℝ)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) halfPlane := by gcongr
    _ ≤ L⁻¹ * J₀ := htest
  have hJ₀_bound : L⁻¹ * J₀ ≤ L⁻¹ * |J₀| :=
    mul_le_mul_of_nonneg_left (le_abs_self J₀) (inv_pos.mpr hL_pos).le
  have hL_big : 2 * |J₀| / c₀ < L := by
    have : 2 * |J₀| / c₀ < 2 * |J₀| / c₀ + 1 := lt_add_one _
    exact this.trans_le (le_max_right _ _)
  have hcontr : L⁻¹ * |J₀| < c₀ := by
    have hmul : 2 * |J₀| < L * c₀ := (div_lt_iff₀ hc₀_pos).mp hL_big
    have hdiv : |J₀| / L < c₀ / 2 := by
      rw [div_lt_div_iff₀ hL_pos two_pos]
      linarith
    have hc₀_half : c₀ / 2 < c₀ := half_lt_self hc₀_pos
    calc
      L⁻¹ * |J₀| = |J₀| / L := by rw [inv_mul_eq_div]
      _ < c₀ / 2 := hdiv
      _ < c₀ := hc₀_half
  linarith

end Papers.arxiv_2411_07260
