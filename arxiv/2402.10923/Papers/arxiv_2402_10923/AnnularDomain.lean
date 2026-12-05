module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import Papers.arxiv_2402_10923.ContinuumModel

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.Ball.Cut
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Concrete Annular Gauss–Green Domain, Bilayer $\mathrm{SO}(2)$ Invariance, and Crease Singularity

Instantiates continuum morphoelasticity and Gauss–Green boundary theory on concentric open annuli
$B(x_0, R_{\mathrm{out}}) \setminus \overline{B(x_0, R_{\mathrm{in}})} \subseteq \mathbb{R}^n$,
proves two-sided strong Euler–Lagrange and Gateaux-stationary equilibrium equivalences on the
annulus and $(1/2, 1)$ gut benchmark, establishes $\mathrm{SO}(2)$ invariance and first variation
of the planar bilayer neo-Hookean energy, and formalizes inner-boundary tangents, crease
singularities, and null-set energetic invariance under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_10923.annulusDomain`, `Papers.arxiv_2402_10923.frontier_annulusDomain`,
  `Papers.arxiv_2402_10923.isGaussGreenBoundaryDomain_annulus`
- `Papers.arxiv_2402_10923.annulus_strongEquilibrium_iff_firstVariation_eq_zero`,
  `Papers.arxiv_2402_10923.annulus_morphoelasticEnergy_stationary_iff`,
  `Papers.arxiv_2402_10923.gutBenchmark_tractionFreeEquilibrium_iff`,
  `Papers.arxiv_2402_10923.gutBenchmark_freeTractionEnergy_stationary_iff`
- `Papers.arxiv_2402_10923.bilayerAnnularEnergy`,
  `Papers.arxiv_2402_10923.deformationMatrix_rotConjMotion`,
  `Papers.arxiv_2402_10923.bilayerAnnularEnergy_rotConjMotion`,
  `Papers.arxiv_2402_10923.hasDerivAt_bilayerAnnularEnergy`
- `Papers.arxiv_2402_10923.unitTangent_deformedBoundaryCurve`,
  `Papers.arxiv_2402_10923.crease_implies_singular_or_nondiff`,
  `Papers.arxiv_2402_10923.foldCreaseMotion_crease_at_zero`

## Source correspondence
Section 2.2 (`\label{energy_old}`, lines 254–277), Section 2.3
(`\label{sec:model}`,
lines 278–311), Section 4 (line 426, $R_{\mathrm{in}} = 0.5$, $R_{\mathrm{out}} = 1$), and
Section 4.2.2 (line 516) of `elsarticle-template-harv_hidden.tex`
(`arXiv:2402.10923`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10923

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology
local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Concrete Open Annulus, Gauss–Green Bundle, and Strong Euler–Lagrange Equilibrium -/
section AnnularGaussGreen
variable {n : ℕ}

/-- Open concentric annulus $B(x_0, R_{\mathrm{out}}) \setminus \overline{B(x_0, R_{\mathrm{in}})}
\subseteq \mathbb{R}^n$. -/
def annulusDomain (x₀ : E[n]) (Rin Rout : ℝ) : Set E[n] :=
  Metric.ball x₀ Rout \ Metric.closedBall x₀ Rin

/-- Definitional formula for `annulusDomain`. -/
lemma annulusDomain_def (x₀ : E[n]) (Rin Rout : ℝ) :
    annulusDomain x₀ Rin Rout = Metric.ball x₀ Rout \ Metric.closedBall x₀ Rin := by rfl

/-- Radial-distance membership characterization of `annulusDomain`. -/
@[simp, grind =] lemma mem_annulusDomain {x₀ X : E[n]} {Rin Rout : ℝ} :
    X ∈ annulusDomain x₀ Rin Rout ↔ Rin < dist X x₀ ∧ dist X x₀ < Rout := by
  simp [annulusDomain, mem_ball, mem_closedBall, not_le, and_comm]

/-- Every concentric annulus `annulusDomain x₀ Rin Rout` is open in $\mathbb{R}^n$. -/
theorem isOpen_annulusDomain (x₀ : E[n]) (Rin Rout : ℝ) : IsOpen (annulusDomain x₀ Rin Rout) :=
  isOpen_ball.sdiff isClosed_closedBall

/-- Nonemptiness of `annulusDomain x₀ Rin Rout` for $n \ge 1$ and $0 < R_{\mathrm{in}} <
R_{\mathrm{out}}$. -/
theorem nonempty_annulusDomain (hn : 1 ≤ n) (x₀ : E[n]) {Rin Rout : ℝ} (hRin : 0 < Rin)
    (hR : Rin < Rout) : (annulusDomain x₀ Rin Rout).Nonempty := by
  let e₀ : E[n] := EuclideanSpace.single ⟨0, by omega⟩ 1
  refine ⟨x₀ + ((Rin + Rout) / 2) • e₀, mem_annulusDomain.mpr ?_⟩
  rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by linarith),
    show ‖e₀‖ = 1 by simp [e₀], mul_one]
  exact ⟨by linarith, by linarith⟩

/-- Concentric spheres of distinct radii $R_{\mathrm{in}} < R_{\mathrm{out}}$ are disjoint. -/
theorem disjoint_outer_inner_spheres (x₀ : E[n]) {Rin Rout : ℝ} (hR : Rin < Rout) :
    Disjoint (Metric.sphere x₀ Rout) (Metric.sphere x₀ Rin) :=
  disjoint_left.mpr fun _ hOut hIn ↦ by linarith [mem_sphere.mp hOut, mem_sphere.mp hIn]

/-- For $n \ge 1$ and $0 < R_{\mathrm{in}} < R_{\mathrm{out}}$, the frontier of `annulusDomain`
equals $S(x_0, R_{\mathrm{out}}) \cup S(x_0, R_{\mathrm{in}})$. -/
theorem frontier_annulusDomain (hn : 1 ≤ n) (x₀ : E[n]) {Rin Rout : ℝ} (hRin : 0 < Rin)
    (hR : Rin < Rout) :
    frontier (annulusDomain x₀ Rin Rout) = Metric.sphere x₀ Rout ∪ Metric.sphere x₀ Rin := by
  have : Nontrivial E[n] :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [(isOpen_annulusDomain x₀ Rin Rout).frontier_eq]
  have hcl : closure (annulusDomain x₀ Rin Rout) ⊆ closedBall x₀ Rout \ ball x₀ Rin :=
    closure_minimal (fun _ hX ↦ ⟨mem_closedBall.mpr (mem_annulusDomain.mp hX).2.le,
      fun hb ↦ not_lt_of_ge (mem_ball.mp hb).le (mem_annulusDomain.mp hX).1⟩)
      (isClosed_closedBall.sdiff isOpen_ball)
  refine Subset.antisymm (fun X ⟨hXcl, hXnot⟩ ↦ ?_) (fun X hX ↦ ?_)
  · obtain ⟨hOut, hIn⟩ := hcl hXcl
    rw [mem_annulusDomain, not_and_or, not_lt, not_lt] at hXnot
    exact hXnot.elim
      (fun hle ↦ Or.inr (mem_sphere.mpr (le_antisymm hle (not_lt.mp (mem_ball.not.mp hIn)))))
      (fun hge ↦ Or.inl (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hOut) hge)))
  · rcases hX with hOut | hIn
    · refine ⟨mem_closure_iff.mpr fun V hV hXV ↦ ?_,
        fun hmem ↦ (mem_annulusDomain.mp hmem).2.ne (mem_sphere.mp hOut)⟩
      have hc0 : X ∉ closedBall x₀ Rin :=
        fun hc ↦ not_le_of_gt (hR.trans_eq (mem_sphere.mp hOut).symm) (mem_closedBall.mp hc)
      obtain ⟨Y, ⟨hYV, hYc⟩, hYb⟩ := mem_closure_iff.mp
        ((closure_ball x₀ (hRin.trans hR).ne').symm ▸ sphere_subset_closedBall hOut) _
        (hV.inter isClosed_closedBall.isOpen_compl) ⟨hXV, hc0⟩
      exact ⟨Y, hYV, hYb, hYc⟩
    · exact ⟨TauCeti.inter_sphere_subset_closure_sdiff_closedBall isOpen_ball x₀ hRin.ne'
        ⟨mem_ball.mpr ((mem_sphere.mp hIn).trans_lt hR), hIn⟩,
        fun hmem ↦ (mem_annulusDomain.mp hmem).1.ne' (mem_sphere.mp hIn)⟩

/-- Canonical Gauss–Green boundary bundle on `annulusDomain x₀ Rin Rout`. -/
def annulusGaussGreenBundle (n : ℕ) (x₀ : E[n]) (Rin Rout : ℝ) :
    MeasureTheory.GaussGreenBundle n :=
  { interiorSet := annulusDomain x₀ Rin Rout, boundarySet := frontier (annulusDomain x₀ Rin Rout)
    interiorMeasure := MeasureTheory.volume
    boundaryMeasure := (μHE[n - 1] : Measure E[n]).restrict (frontier (annulusDomain x₀ Rin Rout))
    outwardNormal := fun x ↦ if dist x x₀ ≤ (Rin + Rout) / 2
      then -(‖x - x₀‖⁻¹ • (x - x₀)) else ‖x - x₀‖⁻¹ • (x - x₀) }

/-- Boundary Hausdorff measure of `annulusGaussGreenBundle`. -/
@[simp, grind =] theorem annulusGaussGreenBundle_boundaryMeasure (n : ℕ) (x₀ : E[n])
    (Rin Rout : ℝ) : (annulusGaussGreenBundle n x₀ Rin Rout).boundaryMeasure =
      (μHE[n - 1] : Measure E[n]).restrict (frontier (annulusDomain x₀ Rin Rout)) := by rfl

/-- Outward unit normal vector field of `annulusGaussGreenBundle`. -/
@[simp, grind =] theorem annulusGaussGreenBundle_outwardNormal (n : ℕ) (x₀ : E[n])
    (Rin Rout : ℝ) : (annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal = fun x ↦
      if dist x x₀ ≤ (Rin + Rout) / 2 then -(‖x - x₀‖⁻¹ • (x - x₀))
      else ‖x - x₀‖⁻¹ • (x - x₀) := by rfl

private lemma outwardNormal_outer {x₀ x : E[n]} {Rin Rout : ℝ} (hR : Rin < Rout)
    (hx : x ∈ sphere x₀ Rout) :
    (annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal x = ‖x - x₀‖⁻¹ • (x - x₀) := by
  simp [annulusGaussGreenBundle_outwardNormal,
    show ¬ dist x x₀ ≤ (Rin + Rout) / 2 by rw [mem_sphere.mp hx]; linarith]
private lemma outwardNormal_inner {x₀ x : E[n]} {Rin Rout : ℝ} (hR : Rin < Rout)
    (hx : x ∈ sphere x₀ Rin) :
    (annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal x = -(‖x - x₀‖⁻¹ • (x - x₀)) := by
  simp [annulusGaussGreenBundle_outwardNormal,
    show dist x x₀ ≤ (Rin + Rout) / 2 by rw [mem_sphere.mp hx]; linarith]
private lemma sphere_measure_lt_top (hn : 1 ≤ n) (x₀ : E[n]) {R : ℝ} (hR : 0 < R) :
    (μHE[n - 1] : Measure E[n]) (sphere x₀ R) < ⊤ := by
  have : Nontrivial E[n] :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  simpa [PaperLib.MeasureTheory.ballGaussGreenBundle_def, frontier_ball x₀ hR.ne'] using
    (MeasureTheory.isGaussGreenBoundaryDomain_iff.mp
      (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball
        hn x₀ hR)).2.2.2.1.measure_univ_lt_top

/-- Every open concentric annulus `annulusDomain x₀ Rin Rout` in $\mathbb{R}^n$ ($n \ge 1$,
$0 < R_{\mathrm{in}} < R_{\mathrm{out}}$) satisfies `MeasureTheory.IsGaussGreenBoundaryDomain`. -/
theorem isGaussGreenBoundaryDomain_annulus (hn : 1 ≤ n) (x₀ : E[n]) {Rin Rout : ℝ}
    (hRin : 0 < Rin) (hR : Rin < Rout) :
    MeasureTheory.IsGaussGreenBoundaryDomain (annulusDomain x₀ Rin Rout)
      (annulusGaussGreenBundle n x₀ Rin Rout) := by
  have : Nontrivial E[n] :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hRout : 0 < Rout := hRin.trans hR
  have hfr := frontier_annulusDomain hn x₀ hRin hR
  have hmeas_ν : Measurable (annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal := by
    have hu : Measurable fun x : E[n] ↦ ‖x - x₀‖⁻¹ • (x - x₀) :=
      (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
    exact annulusGaussGreenBundle_outwardNormal n x₀ Rin Rout ▸ Measurable.ite
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet hu.neg hu
  have hunit_ν : ∀ x ∈ frontier (annulusDomain x₀ Rin Rout),
      ‖(annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal x‖ = 1 := fun x hx ↦ by
    rcases hfr ▸ hx with hxOut | hxIn
    · rw [outwardNormal_outer hR hxOut, norm_smul, Real.norm_eq_abs, mem_sphere_iff_norm.mp hxOut,
        abs_of_pos (inv_pos.mpr hRout), inv_mul_cancel₀ hRout.ne']
    · rw [outwardNormal_inner hR hxIn, norm_neg, norm_smul, Real.norm_eq_abs,
        mem_sphere_iff_norm.mp hxIn, abs_of_pos (inv_pos.mpr hRin), inv_mul_cancel₀ hRin.ne']
  refine MeasureTheory.isGaussGreenBoundaryDomain_iff.mpr ⟨rfl, rfl, rfl, ⟨by
    rw [annulusGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ, hfr]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨sphere_measure_lt_top hn x₀ hRout, sphere_measure_lt_top hn x₀ hRin⟩)⟩, by
    rw [annulusGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self,
      measure_empty], hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  have hball {R : ℝ} (hp : 0 < R) : IntegrableOn (MeasureTheory.fderivDivergence F) (ball x₀ R)
      volume ∧ IntegrableOn (fun x ↦ ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ) (sphere x₀ R) μHE[n - 1] ∧
      (∫ x in ball x₀ R, MeasureTheory.fderivDivergence F x) =
        ∫ x in sphere x₀ R, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[n - 1] := by
    obtain ⟨hd, hf, hg⟩ := (MeasureTheory.isGaussGreenBoundaryDomain_iff.mp
      (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball hn x₀ hp)).2.2.2.2.2.2.2 F hF
    simp only [IntegrableOn, PaperLib.MeasureTheory.ballGaussGreenBundle_def,
      Measure.restrict_restrict_of_subset subset_rfl, frontier_ball x₀ hp.ne'] at hf hg
    exact ⟨hd, hf, hg⟩
  obtain ⟨hdivOut, hfluxOut, hggOut⟩ := hball hRout
  obtain ⟨hdivIn, hfluxIn, hggIn⟩ := hball hRin
  have hdiv_ann : IntegrableOn (fderivDivergence F) (annulusDomain x₀ Rin Rout) volume :=
    hdivOut.mono_set sdiff_subset
  let ν := (annulusGaussGreenBundle n x₀ Rin Rout).outwardNormal
  have hflux_out' : IntegrableOn (fun x ↦ ⟪F x, ν x⟫_ℝ) (sphere x₀ Rout) μHE[n - 1] :=
    hfluxOut.congr_fun (fun x hx ↦ by dsimp only [ν]; rw [outwardNormal_outer hR hx])
      isClosed_sphere.measurableSet
  have hflux_in' : IntegrableOn (fun x ↦ ⟪F x, ν x⟫_ℝ) (sphere x₀ Rin) μHE[n - 1] :=
    hfluxIn.neg.congr_fun (fun x hx ↦ by
      dsimp only [ν, Pi.neg_apply]; rw [outwardNormal_inner hR hx, inner_neg_right])
      isClosed_sphere.measurableSet
  refine ⟨hdiv_ann, ?_, ?_⟩
  · rw [IntegrableOn, annulusGaussGreenBundle_boundaryMeasure,
      Measure.restrict_restrict_of_subset subset_rfl, hfr]
    exact hflux_out'.union hflux_in'
  · have hcb := setIntegral_union
      (disjoint_left.mpr fun _ hb hs ↦ (mem_ball.mp hb).ne (mem_sphere.mp hs))
      isClosed_sphere.measurableSet hdivIn
      (hdivOut.mono_set (sphere_subset_closedBall.trans (closedBall_subset_ball hR)))
    rw [ball_union_sphere, setIntegral_measure_zero _ (Measure.addHaar_sphere volume x₀ Rin),
      add_zero] at hcb
    have hvol : ∫ x in ball x₀ Rout, fderivDivergence F x =
        (∫ x in annulusDomain x₀ Rin Rout, fderivDivergence F x) +
          ∫ x in closedBall x₀ Rin, fderivDivergence F x := by
      conv_lhs => rw [← sdiff_union_of_subset (closedBall_subset_ball hR)]
      exact setIntegral_union disjoint_sdiff_self_left isClosed_closedBall.measurableSet hdiv_ann
        (hdivOut.mono_set (closedBall_subset_ball hR))
    have hbd : ∫ x in frontier (annulusDomain x₀ Rin Rout), ⟪F x, ν x⟫_ℝ
          ∂(annulusGaussGreenBundle n x₀ Rin Rout).boundaryMeasure =
        (∫ x in sphere x₀ Rout, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[n - 1]) -
          ∫ x in sphere x₀ Rin, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[n - 1] := by
      rw [annulusGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
        hfr, setIntegral_union (disjoint_outer_inner_spheres x₀ hR) isClosed_sphere.measurableSet
          hflux_out' hflux_in', sub_eq_add_neg, ← integral_neg]
      exact congrArg₂ (· + ·)
        (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
          dsimp only [ν]; rw [outwardNormal_outer hR hx])
        (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
          dsimp only [ν]; rw [outwardNormal_inner hR hx, inner_neg_right])
    linarith [hvol, hcb, hbd, hggOut, hggIn]

/-- Concrete Euler–Lagrange integration by parts on `annulusDomain x₀ Rin Rout` ($n \ge 1$,
$0 < R_{\mathrm{in}} < R_{\mathrm{out}}$) with clamped outer sphere and inner traction $T$. -/
theorem annulus_eulerLagrange_integration_by_parts (hn : 1 ≤ n) {x₀ : E[n]} {Rin Rout : ℝ}
    (hRin : 0 < Rin) (hR : Rin < Rout) {P : E[n] → Matrix (Fin n) (Fin n) ℝ} {T ψ : E[n] → E[n]}
    (hP : ContDiff ℝ 1 P) (hT : Continuous T) (hψ : ContDiff ℝ 1 ψ)
    (hψD : ∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) :
    (∫ X in annulusDomain x₀ Rin Rout, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) -
        (∫ X in Metric.sphere x₀ Rin, ⟪T X, ψ X⟫_ℝ ∂μHE[n - 1]) =
      -(∫ X in annulusDomain x₀ Rin Rout, ⟪tensorDivergence P X, ψ X⟫_ℝ) +
        ∫ X in Metric.sphere x₀ Rin,
          ⟪Matrix.toEuclideanLin (P X) (-(‖X - x₀‖⁻¹ • (X - x₀))) - T X, ψ X⟫_ℝ ∂μHE[n - 1] := by
  have hD := isGaussGreenBoundaryDomain_annulus hn x₀ hRin hR
  have hfr := frontier_annulusDomain hn x₀ hRin hR
  have := (MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  have hibp := eulerLagrange_integration_by_parts hD hfr isClosed_sphere.measurableSet
    (disjoint_outer_inner_spheres x₀ hR) hP hψ hψD
    ((hT.inner hψ.continuous).continuousOn.integrableOn_compact (isCompact_sphere x₀ Rin))
  simpa only [annulusGaussGreenBundle_boundaryMeasure,
    Measure.restrict_restrict_of_subset (hfr ▸ subset_union_right)] using
    hibp.trans (congrArg _ (setIntegral_congr_fun isClosed_sphere.measurableSet fun X hX ↦ by
      rw [outwardNormal_inner hR hX]))

private lemma continuous_toEuclideanLin_apply {P : E[n] → Matrix (Fin n) (Fin n) ℝ}
    {v : E[n] → E[n]} (hP : Continuous P) (hv : Continuous v) :
    Continuous fun X ↦ Matrix.toEuclideanLin (P X) (v X) := by
  let e : E[n] ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hc : Continuous fun X ↦ fun i : Fin n ↦ ∑ j : Fin n, P X i j * v X j :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hP)).mul
        ((EuclideanSpace.proj j : E[n] →L[ℝ] ℝ).continuous.comp hv))
  exact (e.symm.continuous.comp hc).congr fun X ↦ by
    ext i; simp [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
private lemma sphere_hausdorff_ball_ne_zero (hn : 1 ≤ n) {x₀ Xstar : E[n]} {Rin r : ℝ}
    (hRin : 0 < Rin) (hXstar : Xstar ∈ sphere x₀ Rin) (hr : 0 < r) :
    ((μHE[n - 1] : Measure E[n]).restrict (sphere x₀ Rin)) (ball Xstar r) ≠ 0 := by
  have : Nontrivial E[n] :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hfin : n - 1 = Module.finrank ℝ E[n] - 1 := by rw [finrank_euclideanSpace_fin]
  let φ : sphere (0 : E[n]) 1 → E[n] := fun θ ↦ x₀ + Rin • (θ : E[n])
  have hφ : Continuous φ :=
    continuous_const.add ((continuous_const_smul Rin).comp continuous_subtype_val)
  have hsh := (show Continuous fun u : E[n] ↦ x₀ + Rin • u from
    continuous_const.add (continuous_const_smul Rin)).measurable
  have hmap : (μHE[n - 1] : Measure E[n]).restrict (sphere x₀ Rin) =
      ENNReal.ofReal Rin ^ (n - 1) • ((volume : Measure E[n]).toSphere.map φ) := by
    rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (n - 1) x₀ hRin, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere, ← hfin,
      Measure.map_map hsh continuous_subtype_val.measurable]; rfl
  rw [hmap, smul_apply, smul_eq_mul, Measure.map_apply hφ.measurable isOpen_ball.measurableSet]
  refine mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hRin).ne')
    ((isOpen_ball.preimage hφ).measure_ne_zero (volume : Measure E[n]).toSphere
      ⟨⟨Rin⁻¹ • (Xstar - x₀), ?_⟩, ?_⟩)
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRin),
      mem_sphere_iff_norm.mp hXstar, inv_mul_cancel₀ hRin.ne']
  · change x₀ + Rin • (Rin⁻¹ • (Xstar - x₀)) ∈ ball Xstar r
    rw [smul_inv_smul₀ hRin.ne', add_sub_cancel]; exact mem_ball_self hr
private lemma eq_zero_on_sphere_of_forall_c1_vanishing_outer (hn : 1 ≤ n) {x₀ : E[n]}
    {Rin Rout : ℝ} (hRin : 0 < Rin) (hR : Rin < Rout) {r : E[n] → E[n]} (hr : Continuous r)
    (hint : ∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ sphere x₀ Rout, ψ X = 0) →
      ∫ X in sphere x₀ Rin, ⟪r X, ψ X⟫_ℝ ∂μHE[n - 1] = 0) :
    ∀ X ∈ sphere x₀ Rin, r X = 0 := fun Xstar hXstar ↦ by
  by_contra hne
  have hi : 0 < ⟪r Xstar, r Xstar⟫_ℝ :=
    real_inner_self_eq_norm_sq (r Xstar) ▸ sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const : Continuous fun _ ↦ ⟪r Xstar, r Xstar⟫_ℝ / 2)
      (hr.inner (continuous_const : Continuous fun _ ↦ r Xstar))) Xstar (half_lt_self hi)
  have hρ_pos : 0 < min δ₁ ((Rout - Rin) / 2) := lt_min hδ₁_pos (half_pos (sub_pos.mpr hR))
  let b : ContDiffBump Xstar := ⟨min δ₁ ((Rout - Rin) / 2) / 2,
    min δ₁ ((Rout - Rin) / 2), half_pos hρ_pos, half_lt_self hρ_pos⟩
  have hψ_out : ∀ X ∈ sphere x₀ Rout, b X • r Xstar = 0 := fun X hX ↦ by
    have htri := dist_triangle X Xstar x₀
    rw [mem_sphere.mp hX, mem_sphere.mp hXstar] at htri
    have hle : b.rOut ≤ dist X Xstar :=
      (min_le_right δ₁ ((Rout - Rin) / 2)).trans (by linarith only [htri, hR])
    rw [b.zero_of_le_dist hle, zero_smul]
  have hg_cont : Continuous (fun X ↦ b X * ⟪r X, r Xstar⟫_ℝ) :=
    b.continuous.mul (hr.inner continuous_const)
  have hg_nonneg : 0 ≤ fun X ↦ b X * ⟪r X, r Xstar⟫_ℝ := fun X ↦ by
    by_cases hXb : dist X Xstar < b.rOut
    · exact mul_nonneg b.nonneg
        ((half_pos hi).trans (hδ₁_ball (mem_ball.mpr (hXb.trans_le (min_le_left _ _))))).le
    · change 0 ≤ b X * ⟪r X, r Xstar⟫_ℝ; rw [b.zero_of_le_dist (not_lt.mp hXb), zero_mul]
  let σIn := (μHE[n - 1] : Measure E[n]).restrict (sphere x₀ Rin)
  have : IsFiniteMeasure σIn := ⟨by simpa [σIn] using sphere_measure_lt_top hn x₀ hRin⟩
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere x₀ Rin).exists_bound_of_continuousOn hg_cont.continuousOn
  have hae := (integral_eq_zero_iff_of_nonneg hg_nonneg
    (Integrable.mono' (integrable_const Cg) hg_cont.aestronglyMeasurable
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun X hX ↦ hCg X hX))).mp
    (by simpa only [inner_smul_right] using
      hint (fun X ↦ b X • r Xstar) ((b.contDiff (n := 1)).smul contDiff_const) hψ_out)
  have hball_sub : ball Xstar b.rIn ⊆ {X | b X * ⟪r X, r Xstar⟫_ℝ ≠ 0} := fun X hX ↦ by
    have hXδ : X ∈ ball Xstar δ₁ := mem_ball.mpr
      ((mem_ball.mp hX).trans ((half_lt_self hρ_pos).trans_le (min_le_left _ _)))
    change b X * ⟪r X, r Xstar⟫_ℝ ≠ 0
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hX), one_mul]
    exact ((half_pos hi).trans (hδ₁_ball hXδ)).ne'
  exact sphere_hausdorff_ball_ne_zero hn hRin hXstar (half_pos hρ_pos)
    (measure_mono_null hball_sub hae)

/-- Two-sided strong Euler–Lagrange equilibrium equivalence on `annulusDomain x₀ Rin Rout`
($n \ge 1$, $0 < R_{\mathrm{in}} < R_{\mathrm{out}}$) for $P \in C^1$ and continuous $T$. -/
theorem annulus_strongEquilibrium_iff_firstVariation_eq_zero (hn : 1 ≤ n) {x₀ : E[n]}
    {Rin Rout : ℝ} (hRin : 0 < Rin) (hR : Rin < Rout) {P : E[n] → Matrix (Fin n) (Fin n) ℝ}
    {T : E[n] → E[n]} (hP : ContDiff ℝ 1 P) (hT : Continuous T) :
    ((∀ X ∈ annulusDomain x₀ Rin Rout, tensorDivergence P X = 0) ∧
      ∀ X ∈ Metric.sphere x₀ Rin,
        Matrix.toEuclideanLin (P X) (-(‖X - x₀‖⁻¹ • (X - x₀))) = T X) ↔
      ∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) →
        (∫ X in annulusDomain x₀ Rin Rout,
          Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) -
          (∫ X in Metric.sphere x₀ Rin, ⟪T X, ψ X⟫_ℝ ∂μHE[n - 1]) = 0 := by
  refine ⟨fun ⟨hbulk, hbdry⟩ ψ hψ hψD ↦ ?_, fun hvar ↦ ?_⟩
  · rw [annulus_eulerLagrange_integration_by_parts hn hRin hR hP hT hψ hψD,
      setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by simp [hbulk X hX],
      setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by
        rw [hbdry X hX, sub_self, inner_zero_left]]
    simp
  · have hbulk : ∀ X ∈ annulusDomain x₀ Rin Rout, tensorDivergence P X = 0 := by
      cases n with
      | zero => omega
      | succ m =>
        refine tensorDivergence_eq_zero_of_forall_test_variation
          (isOpen_annulusDomain x₀ Rin Rout) hP fun ψ hψ_inf _ hψ_ts ↦ ?_
        have hψ_out : ∀ X ∈ sphere x₀ Rout, ψ X = 0 := fun X hX ↦ image_eq_zero_of_notMem_tsupport
          fun ht ↦ (mem_annulusDomain.mp (hψ_ts ht)).2.ne (mem_sphere.mp hX)
        have hT0 : ∫ X in sphere x₀ Rin, ⟪T X, ψ X⟫_ℝ ∂μHE[m] = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun ht ↦
              (mem_annulusDomain.mp (hψ_ts ht)).1.ne' (mem_sphere.mp hX)]
        simpa [hT0] using hvar ψ (hψ_inf.of_le (by simp)) hψ_out
    let rtilde : E[n] → E[n] := fun X ↦ Matrix.toEuclideanLin (P X) (-(Rin⁻¹ • (X - x₀))) - T X
    have hrtilde_cont : Continuous rtilde := (continuous_toEuclideanLin_apply hP.continuous
      ((continuous_const_smul Rin⁻¹).comp (continuous_id.sub continuous_const)).neg).sub hT
    have hzero := eq_zero_on_sphere_of_forall_c1_vanishing_outer hn hRin hR hrtilde_cont
      fun ψ hψ hψD ↦ by
        have hibp := annulus_eulerLagrange_integration_by_parts hn hRin hR hP hT hψ hψD
        rw [hvar ψ hψ hψD, setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by simp [hbulk X hX],
          neg_zero, zero_add] at hibp
        exact (setIntegral_congr_fun isClosed_sphere.measurableSet fun X hX ↦ by
          simp [rtilde, mem_sphere_iff_norm.mp hX]).trans hibp.symm
    exact ⟨hbulk, fun X hX ↦ sub_eq_zero.mp (by
      simpa [rtilde, mem_sphere_iff_norm.mp hX] using hzero X hX)⟩

/-- Variational stationarity equivalence for `morphoelasticEnergy` on `annulusDomain x₀ Rin Rout`
($n \ge 1$, $0 < R_{\mathrm{in}} < R_{\mathrm{out}}$): strong bulk and inner-traction equilibrium
holds iff the Gateaux derivative at $\varepsilon = 0$ vanishes for every $C^1$ test field
vanishing on $S(x_0, R_{\mathrm{out}})$. -/
theorem annulus_morphoelasticEnergy_stationary_iff (hn : 1 ≤ n) {x₀ : E[n]}
    {Rin Rout : ℝ} (hRin : 0 < Rin) (hR : Rin < Rout)
    {U : Set (Matrix (Fin n) (Fin n) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin n) (Fin n) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {G : E[n] → Matrix (Fin n) (Fin n) ℝ}
    (hG_cont : ContinuousOn G (closure (annulusDomain x₀ Rin Rout)))
    (hG_det : ∀ X ∈ closure (annulusDomain x₀ Rin Rout), (G X).det ≠ 0)
    {T φ : E[n] → E[n]} (hT : Continuous T) (hφ : ContDiff ℝ 1 φ)
    (hFe : ∀ X ∈ closure (annulusDomain x₀ Rin Rout),
      elasticDeformation (Matrix.deformationMatrix φ X) (G X) ∈ U)
    (hP : ContDiff ℝ 1 (fun X ↦ firstPiolaKirchhoff W
      (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))) :
    ((∀ X ∈ annulusDomain x₀ Rin Rout,
        tensorDivergence (fun Y ↦ firstPiolaKirchhoff W
          (elasticDeformation (Matrix.deformationMatrix φ Y) (G Y)) (G Y)) X = 0) ∧
      ∀ X ∈ Metric.sphere x₀ Rin,
        Matrix.toEuclideanLin (firstPiolaKirchhoff W
          (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
          (-(‖X - x₀‖⁻¹ • (X - x₀))) = T X) ↔
      ∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) →
        HasDerivAt (fun ε : ℝ ↦
          morphoelasticEnergy (annulusDomain x₀ Rin Rout)
            ((μHE[n - 1] : Measure E[n]).restrict (Metric.sphere x₀ Rin))
            W G T (fun X ↦ φ X + ε • ψ X)) 0 0 := by
  let P : E[n] → Matrix (Fin n) (Fin n) ℝ := fun X ↦
    firstPiolaKirchhoff W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X)
  let Ω₀ : Set E[n] := annulusDomain x₀ Rin Rout
  let σN : Measure E[n] := (μHE[n - 1] : Measure E[n]).restrict (Metric.sphere x₀ Rin)
  have : IsFiniteMeasure σN := ⟨by simpa [σN] using sphere_measure_lt_top hn x₀ hRin⟩
  have hintT : ∀ {f : E[n] → E[n]}, Continuous f → Integrable (fun X ↦ ⟪T X, f X⟫_ℝ) σN :=
    fun {f} hf ↦ by
      have hc : Continuous fun X ↦ ⟪T X, f X⟫_ℝ := hT.inner hf
      obtain ⟨C, hC⟩ := (isCompact_sphere x₀ Rin).exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
        ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun X hX ↦ hC X hX)
  have hΩ_meas : MeasurableSet Ω₀ := (isOpen_annulusDomain x₀ Rin Rout).measurableSet
  have hΩ_bdd : Bornology.IsBounded Ω₀ := isBounded_ball.subset sdiff_subset
  have hderiv_iff :
      (∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) →
        (∫ X in Ω₀, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) -
          (∫ X in Metric.sphere x₀ Rin, ⟪T X, ψ X⟫_ℝ ∂μHE[n - 1]) = 0) ↔
      (∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) →
        HasDerivAt (fun ε : ℝ ↦
          morphoelasticEnergy Ω₀ σN W G T (fun X ↦ φ X + ε • ψ X)) 0 0) := by
    refine ⟨fun h ψ hψ hψD ↦ ?_, fun h ψ hψ hψD ↦ ?_⟩
    · have hd := hasDerivAt_morphoelasticEnergy_of_isBounded hΩ_meas hΩ_bdd hU hW hG_cont hG_det
        hφ hψ hFe (hintT hφ.continuous) (hintT hψ.continuous)
      rwa [h ψ hψ hψD] at hd
    · have hd := hasDerivAt_morphoelasticEnergy_of_isBounded hΩ_meas hΩ_bdd hU hW hG_cont hG_det
        hφ hψ hFe (hintT hφ.continuous) (hintT hψ.continuous)
      exact hd.unique (h ψ hψ hψD)
  exact (annulus_strongEquilibrium_iff_firstVariation_eq_zero hn hRin hR hP hT).trans hderiv_iff

/-- Traction-free strong Euler–Lagrange equilibrium equivalence on `annulusDomain x₀ Rin Rout`. -/
theorem annulus_tractionFreeEquilibrium_iff_firstVariation_eq_zero (hn : 1 ≤ n) {x₀ : E[n]}
    {Rin Rout : ℝ} (hRin : 0 < Rin) (hR : Rin < Rout) {P : E[n] → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContDiff ℝ 1 P) :
    ((∀ X ∈ annulusDomain x₀ Rin Rout, tensorDivergence P X = 0) ∧
      ∀ X ∈ Metric.sphere x₀ Rin,
        Matrix.toEuclideanLin (P X) (-(‖X - x₀‖⁻¹ • (X - x₀))) = 0) ↔
      ∀ ψ : E[n] → E[n], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere x₀ Rout, ψ X = 0) →
        ∫ X in annulusDomain x₀ Rin Rout,
          Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) = 0 := by
  simpa using annulus_strongEquilibrium_iff_firstVariation_eq_zero hn hRin hR hP
    (continuous_const : Continuous (0 : E[n] → E[n]))

/-- Gauss–Green instantiation on the benchmark planar gut annulus $(1/2, 1)$. -/
theorem isGaussGreenBoundaryDomain_gutBenchmark :
    MeasureTheory.IsGaussGreenBoundaryDomain (annulusDomain (0 : E[2]) (1 / 2) 1)
      (annulusGaussGreenBundle 2 0 (1 / 2) 1) :=
  isGaussGreenBoundaryDomain_annulus (by norm_num) 0 (by norm_num) (by norm_num)

/-- Strong traction-free Euler–Lagrange equivalence on the benchmark gut annulus $(1/2, 1)$. -/
theorem gutBenchmark_tractionFreeEquilibrium_iff {P : E[2] → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ContDiff ℝ 1 P) :
    ((∀ X ∈ annulusDomain (0 : E[2]) (1 / 2) 1, tensorDivergence P X = 0) ∧
      ∀ X ∈ Metric.sphere (0 : E[2]) (1 / 2), Matrix.toEuclideanLin (P X) (-(‖X‖⁻¹ • X)) = 0) ↔
      ∀ ψ : E[2] → E[2], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere (0 : E[2]) 1, ψ X = 0) →
        ∫ X in annulusDomain (0 : E[2]) (1 / 2) 1,
          Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) = 0 := by
  simpa [sub_zero] using annulus_tractionFreeEquilibrium_iff_firstVariation_eq_zero
    (n := 2) (by norm_num) (x₀ := 0) (Rin := 1 / 2) (Rout := 1) (by norm_num) (by norm_num) hP
end AnnularGaussGreen

/-! ### 2. Planar Bilayer Annular Problem and Continuum $\mathrm{SO}(2)$ Invariance -/
section BilayerSO2Invariance

/-- Origin-centered planar gut annulus $\{X : R_{\mathrm{in}} < \|X\| < R_{\mathrm{out}}\}$. -/
def gutAnnulus (Rin Rout : ℝ) : Set E[2] := annulusDomain 0 Rin Rout

/-- Definitional formula for `gutAnnulus`. -/
lemma gutAnnulus_def (Rin Rout : ℝ) : gutAnnulus Rin Rout = annulusDomain 0 Rin Rout := by rfl

/-- Norm membership characterization of `gutAnnulus`. -/
@[simp, grind =] lemma mem_gutAnnulus {Rin Rout : ℝ} {X : E[2]} :
    X ∈ gutAnnulus Rin Rout ↔ Rin < ‖X‖ ∧ ‖X‖ < Rout := by simp [gutAnnulus]

/-- Variational stationarity equivalence for `freeTractionEnergy` on the benchmark planar gut
annulus $(1/2, 1)$: strong bulk and traction-free inner-boundary equilibrium holds iff the
Gateaux derivative at $\varepsilon = 0$ vanishes for every $C^1$ test field vanishing on
$S(0, 1)$. -/
theorem gutBenchmark_freeTractionEnergy_stationary_iff
    {U : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin 2) (Fin 2) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {G : E[2] → Matrix (Fin 2) (Fin 2) ℝ}
    (hG_cont : ContinuousOn G (closure (gutAnnulus (1 / 2) 1)))
    (hG_det : ∀ X ∈ closure (gutAnnulus (1 / 2) 1), (G X).det ≠ 0)
    {φ : E[2] → E[2]} (hφ : ContDiff ℝ 1 φ)
    (hFe : ∀ X ∈ closure (gutAnnulus (1 / 2) 1),
      elasticDeformation (Matrix.deformationMatrix φ X) (G X) ∈ U)
    (hP : ContDiff ℝ 1 (fun X ↦ firstPiolaKirchhoff W
      (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))) :
    ((∀ X ∈ gutAnnulus (1 / 2) 1,
        tensorDivergence (fun Y ↦ firstPiolaKirchhoff W
          (elasticDeformation (Matrix.deformationMatrix φ Y) (G Y)) (G Y)) X = 0) ∧
      ∀ X ∈ Metric.sphere (0 : E[2]) (1 / 2),
        Matrix.toEuclideanLin (firstPiolaKirchhoff W
          (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
          (-(‖X‖⁻¹ • X)) = 0) ↔
      ∀ ψ : E[2] → E[2], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere (0 : E[2]) 1, ψ X = 0) →
        HasDerivAt (fun ε : ℝ ↦
          freeTractionEnergy (gutAnnulus (1 / 2) 1) W G (fun X ↦ φ X + ε • ψ X)) 0 0 := by
  have hΩ_meas : MeasurableSet (gutAnnulus (1 / 2) 1) :=
    (isOpen_annulusDomain 0 (1 / 2) 1).measurableSet
  have hΩ_bdd : Bornology.IsBounded (gutAnnulus (1 / 2) 1) := isBounded_ball.subset sdiff_subset
  have hderiv_iff :
      (∀ ψ : E[2] → E[2], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere (0 : E[2]) 1, ψ X = 0) →
        ∫ X in annulusDomain (0 : E[2]) (1 / 2) 1,
          Matrix.frobInner (firstPiolaKirchhoff W
            (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
            (Matrix.deformationMatrix ψ X) = 0) ↔
      (∀ ψ : E[2] → E[2], ContDiff ℝ 1 ψ → (∀ X ∈ Metric.sphere (0 : E[2]) 1, ψ X = 0) →
        HasDerivAt (fun ε : ℝ ↦
          freeTractionEnergy (gutAnnulus (1 / 2) 1) W G (fun X ↦ φ X + ε • ψ X)) 0 0) := by
    refine ⟨fun h ψ hψ hψD ↦ ?_, fun h ψ hψ hψD ↦ ?_⟩
    · have hd := hasDerivAt_freeTractionEnergy_of_isBounded hΩ_meas hΩ_bdd hU hW hG_cont hG_det
        hφ hψ hFe
      rwa [show gutAnnulus (1 / 2) 1 = annulusDomain 0 (1 / 2) 1 from gutAnnulus_def _ _,
        h ψ hψ hψD] at hd
    · have hd := hasDerivAt_freeTractionEnergy_of_isBounded hΩ_meas hΩ_bdd hU hW hG_cont hG_det
        hφ hψ hFe
      rw [gutAnnulus_def] at hd
      exact hd.unique (h ψ hψ hψD)
  rw [gutAnnulus_def]
  exact (gutBenchmark_tractionFreeEquilibrium_iff hP).trans hderiv_iff

/-- Total traction-free strain energy of the planar bilayer neo-Hookean annulus with growing
layer `gutAnnulus Rin Rint` ($\mu_g, K_g, g$) and outer layer ($\mu_{ng}, K_{ng}$). -/
def bilayerAnnularEnergy (Rin Rint Rout μg Kg μng Kng g : ℝ) (φ : E[2] → E[2]) : ℝ :=
  ∫ X in gutAnnulus Rin Rout,
    bilayerNeoHookeanEnergy (gutAnnulus Rin Rint) μg Kg μng Kng X
      (elasticDeformation (Matrix.deformationMatrix φ X)
        (bilayerGrowthTensor (gutAnnulus Rin Rint) g X)) *
      growthJacobian (bilayerGrowthTensor (gutAnnulus Rin Rint) g X)

/-- Definitional formula for `bilayerAnnularEnergy`. -/
lemma bilayerAnnularEnergy_def (Rin Rint Rout μg Kg μng Kng g : ℝ) (φ : E[2] → E[2]) :
    bilayerAnnularEnergy Rin Rint Rout μg Kg μng Kng g φ =
      ∫ X in gutAnnulus Rin Rout,
        bilayerNeoHookeanEnergy (gutAnnulus Rin Rint) μg Kg μng Kng X
          (elasticDeformation (Matrix.deformationMatrix φ X)
            (bilayerGrowthTensor (gutAnnulus Rin Rint) g X)) *
          growthJacobian (bilayerGrowthTensor (gutAnnulus Rin Rint) g X) := by rfl

/-- Rotationally conjugated planar motion $X \mapsto R \varphi(R^{\mathsf{T}} X)$. -/
def rotConjMotion (R : Matrix (Fin 2) (Fin 2) ℝ) (φ : E[2] → E[2]) (X : E[2]) : E[2] :=
  Matrix.toEuclideanLin R (φ (Matrix.toEuclideanLin Rᵀ X))

/-- Pointwise evaluation of `rotConjMotion`. -/
@[simp, grind =] lemma rotConjMotion_apply (R : Matrix (Fin 2) (Fin 2) ℝ) (φ : E[2] → E[2])
    (X : E[2]) :
    rotConjMotion R φ X = Matrix.toEuclideanLin R (φ (Matrix.toEuclideanLin Rᵀ X)) := by rfl

private def so2Equiv {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2) : E[2] ≃ₗᵢ[ℝ] E[2] :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]; exact hR.mul_transpose_self⟩
private lemma so2Equiv_apply {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2) (X : E[2]) :
    so2Equiv hR X = Matrix.toEuclideanLin R X := by
  ext i; simp [so2Equiv, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
private lemma so2Equiv_symm_apply {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2) (X : E[2]) :
    (so2Equiv hR).symm X = Matrix.toEuclideanLin Rᵀ X := by
  rw [LinearIsometryEquiv.symm_apply_eq, so2Equiv_apply]
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hR.mul_transpose_self]

/-- Rotational conjugation by $R \in \mathrm{SO}(2)$ preserves `HasFixedBoundary` on $S(0,
R_{\mathrm{out}})$. -/
theorem hasFixedBoundary_rotConjMotion {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2) {Rout : ℝ}
    {φ : E[2] → E[2]} (hφ : HasFixedBoundary (Metric.sphere 0 Rout) φ) :
    HasFixedBoundary (Metric.sphere 0 Rout) (rotConjMotion R φ) := by
  rw [hasFixedBoundary_iff]; intro X hX
  have hY : Matrix.toEuclideanLin Rᵀ X ∈ Metric.sphere (0 : E[2]) Rout := by
    rw [mem_sphere_zero_iff_norm, ← so2Equiv_symm_apply hR, (so2Equiv hR).symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp hX
  rw [rotConjMotion_apply, hasFixedBoundary_iff.mp hφ _ hY, ← so2Equiv_symm_apply hR,
    ← so2Equiv_apply hR]
  exact (so2Equiv hR).apply_symm_apply X

/-- Chain-rule conjugation $\nabla_0 (\mathcal{R}_R \varphi)(X) = R \, \nabla_0
\varphi(R^{\mathsf{T}} X) \, R^{\mathsf{T}}$. -/
theorem deformationMatrix_rotConjMotion (R : Matrix (Fin 2) (Fin 2) ℝ) {φ : E[2] → E[2]}
    {X : E[2]} (hφ : DifferentiableAt ℝ φ (Matrix.toEuclideanLin Rᵀ X)) :
    Matrix.deformationMatrix (rotConjMotion R φ) X =
      R * Matrix.deformationMatrix φ (Matrix.toEuclideanLin Rᵀ X) * Rᵀ := by
  set Y := Matrix.toEuclideanLin Rᵀ X
  let LR := (Matrix.toEuclideanLin R).toContinuousLinearMap
  let LRt := (Matrix.toEuclideanLin Rᵀ).toContinuousLinearMap
  have hcomp : HasFDerivAt (rotConjMotion R φ) (LR.comp ((fderiv ℝ φ Y).comp LRt)) X :=
    LR.hasFDerivAt.comp X (hφ.hasFDerivAt.comp X LRt.hasFDerivAt)
  ext i j
  have hvec := congrArg (fun v : E[2] ↦ v i)
    ((Matrix.deformationMatrix_mulVec (rotConjMotion R φ) X (EuclideanSpace.single j 1)).trans
      (DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single j 1)))
  change (Matrix.toEuclideanLin (Matrix.deformationMatrix (rotConjMotion R φ) X)
      (EuclideanSpace.single j 1)) i =
    (Matrix.toEuclideanLin R (fderiv ℝ φ Y (LRt (EuclideanSpace.single j 1)))) i at hvec
  rw [(Matrix.deformationMatrix_mulVec φ Y _).symm] at hvec
  have hej : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := by
    ext k; simp [PiLp.single_apply, Pi.single_apply]
  simp only [LRt, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, hej,
    Matrix.mulVec_mulVec] at hvec
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_assoc] using hvec

/-- Exact continuum $\mathrm{SO}(2)$ rotational invariance of `bilayerAnnularEnergy`. -/
theorem bilayerAnnularEnergy_rotConjMotion {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2)
    (Rin Rint Rout μg Kg μng Kng g : ℝ) {φ : E[2] → E[2]}
    (hφ : DifferentiableOn ℝ φ (gutAnnulus Rin Rout)) :
    bilayerAnnularEnergy Rin Rint Rout μg Kg μng Kng g (rotConjMotion R φ) =
      bilayerAnnularEnergy Rin Rint Rout μg Kg μng Kng g φ := by
  let Ω := gutAnnulus Rin Rout
  let Ωg := gutAnnulus Rin Rint
  let dens : E[2] → ℝ := fun Y ↦ bilayerNeoHookeanEnergy Ωg μg Kg μng Kng Y
    (elasticDeformation (Matrix.deformationMatrix φ Y) (bilayerGrowthTensor Ωg g Y)) *
    growthJacobian (bilayerGrowthTensor Ωg g Y)
  have hpre : (so2Equiv hR).symm ⁻¹' Ω = Ω := by ext X; simp [Ω, mem_gutAnnulus]
  have hmem (X : E[2]) : (so2Equiv hR).symm X ∈ Ωg ↔ X ∈ Ωg := by simp [Ωg, mem_gutAnnulus]
  have hconj (c μ K : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
      neoHookeanEnergy μ K (elasticDeformation (R * F * Rᵀ) (c • 1)) =
        neoHookeanEnergy μ K (elasticDeformation F (c • 1)) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [elasticDeformation_def]
    · have hinv : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 := Matrix.inv_eq_right_inv
        (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one])
      have hFe : elasticDeformation (R * F * Rᵀ) (c • 1) =
          R * elasticDeformation F (c • 1) * Rᵀ := by
        rw [elasticDeformation_def, elasticDeformation_def, hinv]; simp [Matrix.mul_assoc]
      rw [hFe, neoHookeanEnergy_mul_isSO2 μ K _ hR hR.transpose]
  have hpt : ∀ X ∈ Ω, bilayerNeoHookeanEnergy Ωg μg Kg μng Kng X
        (elasticDeformation (Matrix.deformationMatrix (rotConjMotion R φ) X)
          (bilayerGrowthTensor Ωg g X)) *
        growthJacobian (bilayerGrowthTensor Ωg g X) = dens ((so2Equiv hR).symm X) := fun X hX ↦ by
    have hY_Ω : Matrix.toEuclideanLin Rᵀ X ∈ Ω := by
      rw [← so2Equiv_symm_apply hR]; exact mem_preimage.mp (hpre.symm ▸ hX)
    rw [deformationMatrix_rotConjMotion R
      ((hφ _ hY_Ω).differentiableAt ((isOpen_annulusDomain 0 Rin Rout).mem_nhds hY_Ω)),
      ← so2Equiv_symm_apply hR]
    set Y := (so2Equiv hR).symm X
    by_cases hXg : X ∈ Ωg
    · have hYg : Y ∈ Ωg := (hmem X).mpr hXg
      simp only [dens, bilayerNeoHookeanEnergy_of_mem μg Kg μng Kng hXg,
        bilayerNeoHookeanEnergy_of_mem μg Kg μng Kng hYg, bilayerGrowthTensor_of_mem hXg,
        bilayerGrowthTensor_of_mem hYg, hconj]
    · have hYg : Y ∉ Ωg := fun hy ↦ hXg ((hmem X).mp hy)
      simpa only [dens, bilayerNeoHookeanEnergy_of_notMem μg Kg μng Kng hXg,
        bilayerNeoHookeanEnergy_of_notMem μg Kg μng Kng hYg, bilayerGrowthTensor_of_notMem hXg,
        bilayerGrowthTensor_of_notMem hYg, one_smul] using
        congrArg (· * growthJacobian 1) (hconj 1 μng Kng (Matrix.deformationMatrix φ Y))
  rw [bilayerAnnularEnergy_def, bilayerAnnularEnergy_def]
  change (∫ X in Ω, _) = ∫ Y in Ω, dens Y
  rw [setIntegral_congr_fun
    (show MeasurableSet Ω from (isOpen_annulusDomain 0 Rin Rout).measurableSet) hpt]
  have hint := (so2Equiv hR).symm.measurePreserving.setIntegral_preimage_emb
    (so2Equiv hR).symm.toHomeomorph.measurableEmbedding dens Ω
  rwa [hpre] at hint

private lemma continuous_deformationMatrix {d : ℕ} {φ : E[d] → E[d]} (hφ : ContDiff ℝ 1 φ) :
    Continuous (Matrix.deformationMatrix φ) := by
  have hentry : ∀ X : E[d], ∀ i j : Fin d,
      Matrix.deformationMatrix φ X i j = (fderiv ℝ φ X (EuclideanSpace.single j 1)) i := by
    intro X i j
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congrArg (fun v : E[d] ↦ v i)
        (Matrix.deformationMatrix_mulVec φ X (EuclideanSpace.single j 1))
  rw [show Matrix.deformationMatrix φ = fun Y ↦ ∑ i : Fin d, ∑ j : Fin d,
      (EuclideanSpace.proj i (fderiv ℝ φ Y (EuclideanSpace.single j 1))) •
        Matrix.single i j (1 : ℝ) from by
    ext Y i j; simp [hentry, Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((EuclideanSpace.proj i : E[d] →L[ℝ] ℝ).continuous.comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).smul continuous_const

private lemma deformationMatrix_add_smul {d : ℕ} {φ ψ : E[d] → E[d]} {X : E[d]}
    (hφ : DifferentiableAt ℝ φ X) (hψ : DifferentiableAt ℝ ψ X) (ε : ℝ) :
    Matrix.deformationMatrix (fun Y ↦ φ Y + ε • ψ Y) X =
      Matrix.deformationMatrix φ X + ε • Matrix.deformationMatrix ψ X := by
  apply Matrix.toEuclideanLin.injective
  ext1 v
  have hf : fderiv ℝ (fun Y ↦ φ Y + ε • ψ Y) X = fderiv ℝ φ X + ε • fderiv ℝ ψ X :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_smul ε)).fderiv
  simp [Matrix.deformationMatrix_mulVec, hf]

/-- Gateaux first variation of `bilayerAnnularEnergy` split across the inner growing layer
`gutAnnulus Rin Rint` and outer non-growing layer `gutAnnulus Rint Rout`. -/
theorem hasDerivAt_bilayerAnnularEnergy {Rin Rint Rout : ℝ} (_hRin : 0 < Rin)
    (hRint : Rin < Rint) (hRout : Rint < Rout) (μg Kg μng Kng : ℝ) {g : ℝ} (hg : g ≠ 0)
    {φ ψ : E[2] → E[2]} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hdet : ∀ X ∈ closure (gutAnnulus Rin Rout), (Matrix.deformationMatrix φ X).det ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦
        bilayerAnnularEnergy Rin Rint Rout μg Kg μng Kng g (fun X ↦ φ X + ε • ψ X))
      ((∫ X in gutAnnulus Rin Rint, Matrix.frobInner
          (firstPiolaKirchhoff (neoHookeanEnergy μg Kg)
            (elasticDeformation (Matrix.deformationMatrix φ X) (g • 1)) (g • 1))
          (Matrix.deformationMatrix ψ X)) +
        ∫ X in gutAnnulus Rint Rout, Matrix.frobInner
          (firstPiolaKirchhoff (neoHookeanEnergy μng Kng) (Matrix.deformationMatrix φ X) 1)
          (Matrix.deformationMatrix ψ X)) 0 := by
  let Ω := gutAnnulus Rin Rout
  let Ω₁ := gutAnnulus Rin Rint
  let Ω₂ := gutAnnulus Rint Rout
  have hΩ₁_meas : MeasurableSet Ω₁ := (isOpen_annulusDomain 0 Rin Rint).measurableSet
  have hΩ₂_meas : MeasurableSet Ω₂ := (isOpen_annulusDomain 0 Rint Rout).measurableSet
  have hΩ₁_bdd : Bornology.IsBounded Ω₁ := isBounded_ball.subset sdiff_subset
  have hΩ₂_bdd : Bornology.IsBounded Ω₂ := isBounded_ball.subset sdiff_subset
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
  have hΩ₁_sub : Ω₁ ⊆ Ω := fun X hX ↦ mem_gutAnnulus.mpr
    ⟨(mem_gutAnnulus.mp hX).1, (mem_gutAnnulus.mp hX).2.trans hRout⟩
  have hΩ₂_sub : Ω₂ ⊆ Ω := fun X hX ↦ mem_gutAnnulus.mpr
    ⟨hRint.trans (mem_gutAnnulus.mp hX).1, (mem_gutAnnulus.mp hX).2⟩
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_left.mpr fun X h₁ h₂ ↦
    not_lt_of_gt (mem_gutAnnulus.mp h₁).2 (mem_gutAnnulus.mp h₂).1
  have hdisjS : Disjoint (Ω₁ ∪ Ω₂) (Metric.sphere (0 : E[2]) Rint) :=
    disjoint_left.mpr fun X hU hS ↦ by
      rw [mem_sphere_zero_iff_norm] at hS
      rcases hU with h₁ | h₂
      · exact (mem_gutAnnulus.mp h₁).2.ne hS
      · exact (mem_gutAnnulus.mp h₂).1.ne' hS
  have hunion : Ω = (Ω₁ ∪ Ω₂) ∪ Metric.sphere (0 : E[2]) Rint := by
    ext X; simp only [Ω, Ω₁, Ω₂, mem_union, mem_gutAnnulus, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy ‖X‖ Rint with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨hgt, h2⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | heq)
      · exact ⟨h1, h2.trans hRout⟩
      · exact ⟨hRint.trans h1, h2⟩
      · exact ⟨heq ▸ hRint, heq ▸ hRout⟩
  have hG₁_det_pt : (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by simp [hg]
  have hFe₁ : ∀ X ∈ closure Ω₁,
      elasticDeformation (Matrix.deformationMatrix φ X) (g • 1) ∈
        {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} := fun X hX h0 ↦ by
    have hd := det_eq_det_elasticDeformation_mul_growthJacobian
      (Matrix.deformationMatrix φ X) hG₁_det_pt
    rw [h0, zero_mul] at hd
    exact hdet X (closure_mono hΩ₁_sub hX) hd
  have hFe₂ : ∀ X ∈ closure Ω₂,
      elasticDeformation (Matrix.deformationMatrix φ X) 1 ∈
        {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} := fun X hX ↦ by
    simpa using hdet X (closure_mono hΩ₂_sub hX)
  have hd₁ := hasDerivAt_freeTractionEnergy_of_isBounded hΩ₁_meas hΩ₁_bdd isOpen_det_ne_zero
    (contDiffOn_neoHookeanEnergy μg Kg) continuousOn_const (fun _ _ ↦ hG₁_det_pt) hφ hψ hFe₁
  have hd₂ := hasDerivAt_freeTractionEnergy_of_isBounded hΩ₂_meas hΩ₂_bdd isOpen_det_ne_zero
    (contDiffOn_neoHookeanEnergy μng Kng) continuousOn_const
    (fun _ _ ↦ by rw [Matrix.det_one]; exact one_ne_zero) hφ hψ hFe₂
  simp only [elasticDeformation_one] at hd₂
  let detFn : E[2] × ℝ → ℝ := fun p ↦
    (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1).det
  have hdetFn_cont : Continuous detFn :=
    continuous_id.matrix_det.comp (((continuous_deformationMatrix hφ).comp continuous_fst).add
      (continuous_snd.smul ((continuous_deformationMatrix hψ).comp continuous_fst)))
  obtain ⟨u, v, _, hv, hKu, hv0, huv⟩ := generalized_tube_lemma hΩ_bdd.isCompact_closure
    (isCompact_singleton (x := (0 : ℝ)))
    ((isOpen_ne (x := (0 : ℝ))).preimage hdetFn_cont) fun ⟨X, ε⟩ ⟨hX, hε⟩ ↦ by
      simp only [mem_singleton_iff] at hε; subst hε
      simpa [detFn] using hdet X hX
  refine (hd₁.fun_add hd₂).congr_of_eventuallyEq
    (eventually_of_mem (hv.mem_nhds (hv0 rfl)) fun ε hε ↦ ?_)
  let φ_ε : E[2] → E[2] := fun X ↦ φ X + ε • ψ X
  have hφ_ε : ContDiff ℝ 1 φ_ε := hφ.add ((contDiff_const (c := ε)).smul hψ)
  have hdet_ε : ∀ X ∈ closure Ω, (Matrix.deformationMatrix φ_ε X).det ≠ 0 := fun X hX ↦ by
    rw [deformationMatrix_add_smul (hφ.differentiable one_ne_zero X)
      (hψ.differentiable one_ne_zero X) ε]
    exact huv (mk_mem_prod (hKu hX) hε)
  let f : E[2] → ℝ := fun X ↦ bilayerNeoHookeanEnergy Ω₁ μg Kg μng Kng X
    (elasticDeformation (Matrix.deformationMatrix φ_ε X) (bilayerGrowthTensor Ω₁ g X)) *
    growthJacobian (bilayerGrowthTensor Ω₁ g X)
  let f₁ : E[2] → ℝ := fun X ↦
    neoHookeanEnergy μg Kg (elasticDeformation (Matrix.deformationMatrix φ_ε X) (g • 1)) *
      growthJacobian (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let f₂ : E[2] → ℝ := fun X ↦
    neoHookeanEnergy μng Kng (elasticDeformation (Matrix.deformationMatrix φ_ε X) 1) *
      growthJacobian (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hf₁_eq : EqOn f f₁ Ω₁ := fun X hX ↦ by
    simp only [f, f₁, bilayerNeoHookeanEnergy_of_mem μg Kg μng Kng hX,
      bilayerGrowthTensor_of_mem hX]
  have hf₂_eq : EqOn f f₂ Ω₂ := fun X hX ↦ by
    have hnot : X ∉ Ω₁ := fun h₁ ↦ disjoint_left.mp hdisj h₁ hX
    simp only [f, f₂, bilayerNeoHookeanEnergy_of_notMem μg Kg μng Kng hnot,
      bilayerGrowthTensor_of_notMem hnot]
  have hf₁_cont : ContinuousOn f₁ (closure Ω₁) := by
    have hmap : Continuous (fun X ↦
        elasticDeformation (Matrix.deformationMatrix φ_ε X) (g • 1)) := by
      simp_rw [elasticDeformation_def]
      exact continuous_fst.matrix_mul continuous_snd |>.comp
        ((continuous_deformationMatrix hφ_ε).prodMk continuous_const)
    refine (((contDiffOn_neoHookeanEnergy μg Kg).continuousOn.comp hmap.continuousOn
      fun X hX h0 ↦ ?_).mul continuousOn_const)
    have hd := det_eq_det_elasticDeformation_mul_growthJacobian
      (Matrix.deformationMatrix φ_ε X) hG₁_det_pt
    rw [h0, zero_mul] at hd
    exact hdet_ε X (closure_mono hΩ₁_sub hX) hd
  have hf₂_cont : ContinuousOn f₂ (closure Ω₂) := by
    have hmap : Continuous (fun X ↦
        elasticDeformation (Matrix.deformationMatrix φ_ε X) 1) := by
      simpa [elasticDeformation_one] using continuous_deformationMatrix hφ_ε
    refine (((contDiffOn_neoHookeanEnergy μng Kng).continuousOn.comp hmap.continuousOn
      fun X hX ↦ ?_).mul continuousOn_const)
    simpa [elasticDeformation_one] using hdet_ε X (closure_mono hΩ₂_sub hX)
  have hf₁_int : IntegrableOn f Ω₁ volume :=
    ((hf₁_cont.integrableOn_compact hΩ₁_bdd.isCompact_closure).mono_set
      subset_closure).congr_fun hf₁_eq.symm hΩ₁_meas
  have hf₂_int : IntegrableOn f Ω₂ volume :=
    ((hf₂_cont.integrableOn_compact hΩ₂_bdd.isCompact_closure).mono_set
      subset_closure).congr_fun hf₂_eq.symm hΩ₂_meas
  have hS_null : MeasureTheory.volume (Metric.sphere (0 : E[2]) Rint) = 0 :=
    Measure.addHaar_sphere volume 0 Rint
  have hS_int : IntegrableOn f (Metric.sphere (0 : E[2]) Rint) volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hS_null]; exact integrable_zero_measure
  dsimp only
  rw [bilayerAnnularEnergy_def, freeTractionEnergy_def, freeTractionEnergy_def]
  change (∫ X in Ω, f X) = (∫ X in Ω₁, f₁ X) + ∫ X in Ω₂, f₂ X
  rw [hunion,
    setIntegral_union hdisjS isClosed_sphere.measurableSet (hf₁_int.union hf₂_int) hS_int,
    setIntegral_measure_zero _ hS_null, add_zero,
    setIntegral_union hdisj hΩ₂_meas hf₁_int hf₂_int]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun hΩ₁_meas hf₁_eq)
    (setIntegral_congr_fun hΩ₂_meas hf₂_eq)
end BilayerSO2Invariance

/-! ### 3. Inner-Boundary Unit Tangent, Crease Singularity, and Measure-Zero Invariance -/
section CreaseAndNullInvariance

/-- Polar parametrization $\theta \mapsto (R \cos\theta, R \sin\theta)$ of $S(0, R)$. -/
def circleParam (R θ : ℝ) : E[2] := WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ]

/-- Definitional formula for `circleParam`. -/
lemma circleParam_def (R θ : ℝ) :
    circleParam R θ = WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] := by rfl

/-- Counterclockwise unit tangent $\hat{t}_0(\theta) = (-\sin\theta, \cos\theta)$. -/
def circleUnitTangent (θ : ℝ) : E[2] := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional formula for `circleUnitTangent`. -/
lemma circleUnitTangent_def (θ : ℝ) :
    circleUnitTangent θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl

/-- For $R \ge 0$, every point `circleParam R θ` lies on `Metric.sphere 0 R`. -/
theorem mem_sphere_circleParam {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    circleParam R θ ∈ Metric.sphere (0 : E[2]) R := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleParam, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  rw [show (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hR]

/-- For every angle $\theta \in \mathbb{R}$, `circleUnitTangent θ` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_circleUnitTangent (θ : ℝ) : ‖circleUnitTangent θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleUnitTangent, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  rw [show (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1 by
    linear_combination Real.sin_sq_add_cos_sq θ, Real.sqrt_one]

private lemma hasDerivAt_toLp_fin_two {a b : ℝ → ℝ} {da db τ₀ : ℝ} (ha : HasDerivAt a da τ₀)
    (hb : HasDerivAt b db τ₀) :
    HasDerivAt (fun τ ↦ (WithLp.toLp 2 ![a τ, b τ] : E[2])) (WithLp.toLp 2 ![da, db]) τ₀ := by
  refine (((ha.smul_const (EuclideanSpace.single 0 1)).add
    (hb.smul_const (EuclideanSpace.single 1 1))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ ?_) <;> (ext i; fin_cases i <;> simp)

/-- Angular derivative $(R \cos\theta, R \sin\theta)' = R \, \hat{t}_0(\theta)$. -/
theorem hasDerivAt_circleParam (R θ : ℝ) :
    HasDerivAt (circleParam R) (R • circleUnitTangent θ) θ := by
  refine (hasDerivAt_toLp_fin_two ((Real.hasDerivAt_cos θ).const_mul R)
    ((Real.hasDerivAt_sin θ).const_mul R)).congr_deriv ?_
  ext i; fin_cases i <;> simp [circleUnitTangent, PiLp.smul_apply, smul_eq_mul]

/-- Nonsingular deformation gradient maps `circleUnitTangent θ` to a nonzero vector. -/
theorem deformedTangent_ne_zero {φ : E[2] → E[2]} {Rin θ : ℝ}
    (hdet : (Matrix.deformationMatrix φ (circleParam Rin θ)).det ≠ 0) :
    Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))
      (circleUnitTangent θ) ≠ 0 := by
  intro h0
  have ht0 : circleUnitTangent θ = 0 := by
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using
      congrArg (Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))⁻¹) h0
  simpa [ht0] using norm_circleUnitTangent θ

/-- Angular derivative of $\varphi \circ \gamma_{R_{\mathrm{in}}}$ where $\varphi$ is
differentiable. -/
theorem hasDerivAt_deformedBoundaryCurve {φ : E[2] → E[2]} {Rin θ : ℝ}
    (hφ : DifferentiableAt ℝ φ (circleParam Rin θ)) :
    HasDerivAt (fun τ ↦ φ (circleParam Rin τ))
      (Rin • Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))
        (circleUnitTangent θ)) θ := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleParam Rin θ)
  rwa [map_smul, ← Matrix.deformationMatrix_mulVec] at hcomp

/-- Normalized unit tangent of $\varphi \circ \gamma_{R_{\mathrm{in}}}$ for $R_{\mathrm{in}} > 0$
and nonsingular $\nabla_0 \varphi(\gamma_{R_{\mathrm{in}}}(\theta))$. -/
theorem unitTangent_deformedBoundaryCurve {φ : E[2] → E[2]} {Rin θ : ℝ} (hRin : 0 < Rin)
    (hφ : DifferentiableAt ℝ φ (circleParam Rin θ))
    (hdet : (Matrix.deformationMatrix φ (circleParam Rin θ)).det ≠ 0) :
    ‖deriv (fun τ ↦ φ (circleParam Rin τ)) θ‖⁻¹ • deriv (fun τ ↦ φ (circleParam Rin τ)) θ =
      ‖Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))
        (circleUnitTangent θ)‖⁻¹ •
        Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))
          (circleUnitTangent θ) ∧
    ‖‖deriv (fun τ ↦ φ (circleParam Rin τ)) θ‖⁻¹ •
      deriv (fun τ ↦ φ (circleParam Rin τ)) θ‖ = 1 := by
  set w := Matrix.toEuclideanLin (Matrix.deformationMatrix φ (circleParam Rin θ))
    (circleUnitTangent θ)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (deformedTangent_ne_zero hdet)
  have heq : ‖deriv (fun τ ↦ φ (circleParam Rin τ)) θ‖⁻¹ •
      deriv (fun τ ↦ φ (circleParam Rin τ)) θ = ‖w‖⁻¹ • w := by
    rw [(hasDerivAt_deformedBoundaryCurve hφ).deriv, norm_smul, Real.norm_of_nonneg hRin.le,
      smul_smul, show (Rin * ‖w‖)⁻¹ * Rin = ‖w‖⁻¹ by field_simp [hRin.ne']]
  exact ⟨heq, by rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    inv_mul_cancel₀ hw.ne']⟩

/-- Crease singularity theorem: distinct one-sided tangents or a zero derivative along
`circleParam Rin` ($R_{\mathrm{in}} > 0$) precludes smooth nonsingularity of $\varphi$. -/
theorem crease_implies_singular_or_nondiff {φ : E[2] → E[2]} {Rin θ : ℝ} (hRin : 0 < Rin)
    (hcrease : (∃ uL uR : E[2], uL ≠ uR ∧
      HasDerivWithinAt (fun τ ↦ φ (circleParam Rin τ)) uL (Set.Iio θ) θ ∧
      HasDerivWithinAt (fun τ ↦ φ (circleParam Rin τ)) uR (Set.Ioi θ) θ) ∨
      HasDerivAt (fun τ ↦ φ (circleParam Rin τ)) 0 θ) :
    ¬ (DifferentiableAt ℝ φ (circleParam Rin θ) ∧
        (Matrix.deformationMatrix φ (circleParam Rin θ)).det ≠ 0) := by
  rintro ⟨hφ, hdet⟩
  have hd := hasDerivAt_deformedBoundaryCurve (Rin := Rin) (θ := θ) hφ
  rcases hcrease with ⟨uL, uR, hne, hL, hR⟩ | hzero
  · exact hne (((hL.derivWithin (uniqueDiffWithinAt_Iio θ)).symm.trans
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio θ))).trans
      ((hR.derivWithin (uniqueDiffWithinAt_Ioi θ)).symm.trans
        (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi θ))).symm)
  · exact (smul_eq_zero.mp (hzero.unique hd).symm).elim hRin.ne' (deformedTangent_ne_zero hdet)

/-- Planar fold-crease motion $\varphi(X_0, X_1) = (X_0, |X_1|)$ folding across $X_1 = 0$. -/
def foldCreaseMotion (X : E[2]) : E[2] := WithLp.toLp 2 ![X 0, |X 1|]

/-- Definitional formula for `foldCreaseMotion`. -/
lemma foldCreaseMotion_def (X : E[2]) : foldCreaseMotion X = WithLp.toLp 2 ![X 0, |X 1|] := by rfl

/-- Concrete crease witness at $\theta = 0$: `foldCreaseMotion` exhibits distinct one-sided
tangents $(0, \mp R_{\mathrm{in}})$, fails smooth nonsingularity, and has null crease locus. -/
theorem foldCreaseMotion_crease_at_zero {Rin : ℝ} (hRin : 0 < Rin) :
    circleParam Rin 0 = WithLp.toLp 2 ![Rin, 0] ∧
    WithLp.toLp 2 ![0, -Rin] ≠ WithLp.toLp 2 ![0, Rin] ∧
    HasDerivWithinAt (fun τ ↦ foldCreaseMotion (circleParam Rin τ))
      (WithLp.toLp 2 ![0, -Rin]) (Set.Iio 0) 0 ∧
    HasDerivWithinAt (fun τ ↦ foldCreaseMotion (circleParam Rin τ))
      (WithLp.toLp 2 ![0, Rin]) (Set.Ioi 0) 0 ∧
    ¬ (DifferentiableAt ℝ foldCreaseMotion (circleParam Rin 0) ∧
        (Matrix.deformationMatrix foldCreaseMotion (circleParam Rin 0)).det ≠ 0) ∧
    MeasureTheory.volume {X : E[2] | X 1 = 0} = 0 := by
  have hp0 : circleParam Rin 0 = WithLp.toLp 2 ![Rin, 0] := by
    ext i; fin_cases i <;> simp [circleParam]
  have hne : (WithLp.toLp 2 ![0, -Rin] : E[2]) ≠ WithLp.toLp 2 ![0, Rin] := fun h ↦ by
    have h1 := congrArg (fun v : E[2] ↦ v 1) h; simp at h1; linarith
  have hL : HasDerivWithinAt (fun τ ↦ foldCreaseMotion (circleParam Rin τ))
      (WithLp.toLp 2 ![0, -Rin]) (Set.Iio 0) 0 := by
    refine (((hasDerivAt_toLp_fin_two ((Real.hasDerivAt_cos 0).const_mul Rin)
      (((Real.hasDerivAt_sin 0).const_mul Rin).neg)).congr_deriv (by simp)).hasDerivWithinAt
      ).congr_of_eventuallyEq ?_ (by ext i; fin_cases i <;> simp [foldCreaseMotion, circleParam])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr Real.pi_pos)),
      self_mem_nhdsWithin] with τ hgt hlt
    ext i; fin_cases i <;> simp [foldCreaseMotion, circleParam,
      abs_of_neg (mul_neg_of_pos_of_neg hRin (Real.sin_neg_of_neg_of_neg_pi_lt hlt hgt))]
  have hR : HasDerivWithinAt (fun τ ↦ foldCreaseMotion (circleParam Rin τ))
      (WithLp.toLp 2 ![0, Rin]) (Set.Ioi 0) 0 := by
    refine (((hasDerivAt_circleParam Rin 0).congr_deriv
      (by ext i; fin_cases i <;> simp [circleUnitTangent])).hasDerivWithinAt
      ).congr_of_eventuallyEq ?_ (by ext i; fin_cases i <;> simp [foldCreaseMotion, circleParam])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos),
      self_mem_nhdsWithin] with τ hlt hgt
    ext i; fin_cases i <;> simp [foldCreaseMotion, circleParam,
      abs_of_pos (mul_pos hRin (Real.sin_pos_of_pos_of_lt_pi hgt hlt))]
  let K : Submodule ℝ E[2] := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hK : K ≠ ⊤ := fun htop ↦ by
    have hm : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ K := htop ▸ Submodule.mem_top
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 at hm; simp at hm
  exact ⟨hp0, hne, hL, hR, crease_implies_singular_or_nondiff hRin (Or.inl ⟨_, _, hne, hL, hR⟩),
    Measure.addHaar_submodule volume K hK⟩

private lemma setIntegral_congr_off_null {d : ℕ} {Ω₀ S : Set E[d]} {f₁ f₂ : E[d] → ℝ}
    (hΩ₀ : MeasurableSet Ω₀) (hS : MeasureTheory.volume S = 0) (heq : ∀ X ∈ Ω₀ \ S, f₁ X = f₂ X) :
    ∫ X in Ω₀, f₁ X = ∫ X in Ω₀, f₂ X := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ₀, ae_restrict_of_ae (compl_mem_ae_iff.mpr hS)] with X hΩ hX
  exact heq X ⟨hΩ, hX⟩

/-- Measure-zero singularity invariance of `freeTractionEnergy` on any measurable domain. -/
theorem freeTractionEnergy_congr_off_null {d : ℕ} {Ω₀ S : Set E[d]} (hΩ₀ : MeasurableSet Ω₀)
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (G : E[d] → Matrix (Fin d) (Fin d) ℝ)
    {φ₁ φ₂ : E[d] → E[d]} (hS : MeasureTheory.volume S = 0)
    (heq : ∀ X ∈ Ω₀ \ S, Matrix.deformationMatrix φ₁ X = Matrix.deformationMatrix φ₂ X) :
    freeTractionEnergy Ω₀ W G φ₁ = freeTractionEnergy Ω₀ W G φ₂ := by
  rw [freeTractionEnergy_def, freeTractionEnergy_def]
  exact setIntegral_congr_off_null hΩ₀ hS fun X hX ↦ by rw [heq X hX]

/-- Measure-zero singularity invariance of the Galerkin internal virtual-work integral. -/
theorem galerkinVirtualWork_congr_off_null {d : ℕ} {Ω₀ S : Set E[d]} (hΩ₀ : MeasurableSet Ω₀)
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (G : E[d] → Matrix (Fin d) (Fin d) ℝ)
    {F₁ F₂ H₁ H₂ : E[d] → Matrix (Fin d) (Fin d) ℝ} (hS : MeasureTheory.volume S = 0)
    (hF : ∀ X ∈ Ω₀ \ S, F₁ X = F₂ X) (hH : ∀ X ∈ Ω₀ \ S, H₁ X = H₂ X) :
    (∫ X in Ω₀, Matrix.frobInner
      (firstPiolaKirchhoff W (elasticDeformation (F₁ X) (G X)) (G X)) (H₁ X)) =
    ∫ X in Ω₀, Matrix.frobInner
      (firstPiolaKirchhoff W (elasticDeformation (F₂ X) (G X)) (G X)) (H₂ X) :=
  setIntegral_congr_off_null hΩ₀ hS fun X hX ↦ by rw [hF X hX, hH X hX]
end CreaseAndNullInvariance
end Papers.arxiv_2402_10923
