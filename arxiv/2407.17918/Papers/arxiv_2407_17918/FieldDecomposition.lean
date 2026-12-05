module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.RadonTransform.FilteredBackprojection
public import Papers.arxiv_2407_17918.TransverseSource

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Electric Field Decomposition, Filtered Backprojection, and Boundary-Jump Identities

Formalization of the open-domain Heaviside signed-distance Radon extension identity, scalar
filtered-backprojection inversion on $\Omega$, the inverse-Radon transverse-source filtered
backprojection chain, the three-component Helmholtz–Hodge decomposition, potential Radon
derivative and Hilbert-backprojection recovery formulas, the bounded-disk chord boundary-jump
theorem, and unit-disk counterexamples under standard Lean axioms from Alexandra Koulouri, Mike
Brookes, and Ville Rimpiläinen, *Vector tomography for reconstructing electric fields with
non-zero divergence in bounded domains* (`arXiv:2407.17918v1`).

## Main declarations

- **Domain extension & FBP**: `frontier_nonempty_of_nonempty_isBounded`,
  `heaviside_signedBoundaryDist_eq_indicator`,
  `omegaRadonScalar_eq_realRadonTransform_mul_heaviside`,
  `omegaRadonScalar_eq_realRadonTransform_mul_heaviside_of_isBounded`,
  `planarFilteredBackprojection_omegaRadonScalar_of_support`,
  `contDiff_and_hasCompactSupport_transverseIntegral_ball_of_tsupport_subset`,
  `planarFilteredBackprojection_transverseIntegral_ball_chain`.
- **Helmholtz–Hodge & potentials**: `planarDiv_add_three_eq`, `planarScalarCurl_add_three_eq`,
  `helmholtzPotentialField`, `planarDiv_helmholtzPotentialField`,
  `planarScalarCurl_helmholtzPotentialField`,
  `planarScalarCurl_helmholtzPotentialField_eq_zero_iff`.
- **Potential Radon derivatives, recovery & disk boundary jumps**:
  `realRadonTransformVec_planarVecCurl`, `realRadonTransformVec_helmholtzPotentialField`,
  `omegaRadonVec_helmholtzPotentialField_of_tsupport_subset`,
  `longitudinalIntegral_helmholtzPotentialField_of_tsupport_subset`,
  `transverseIntegral_helmholtzPotentialField_of_tsupport_subset`,
  `planarHilbertBackprojection_longitudinalIntegral_helmholtzPotentialField`,
  `planarHilbertBackprojection_transverseIntegral_helmholtzPotentialField`,
  `hasDerivAt_omegaRadonScalar_ball`, `longitudinalIntegral_ball_helmholtzPotentialField`,
  `transverseIntegral_ball_helmholtzPotentialField`, `ball_helmholtzPotentialField_of_dirichlet`.
- **Unit-disk counterexamples**: `neumannCubicPotential`, `neumannDirichletPart`,
  `neumannHarmonicStream`, `neumannCubicPotential_properties`,
  `counterexample_sec32_transverse_coord_neumann`, `counterexample_appendix_transverse_neumann`,
  `counterexample_appendix_longitudinal_neumann`,
  `counterexample_appendix_sign_compactSupport_ball`.

## Source correspondence & errata

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`): Sections 2.2–2.3 (lines 331–378),
Section 3.3 (lines 541–548), and Appendix (lines 1221–1277). In Section 3.2,
`neumannCubicPotential` gives $I_L^\perp(\omega_0, 0) = -16/3$
versus literal $+16/3$ (`counterexample_sec32_transverse_coord_neumann`). In Appendix lines
1248–1274, $\mathcal{R}\{\nabla \times p\} = -(\partial_l \mathcal{R} p)\hat{s}$ reverses the
literal signs on $C^\infty_c(\Omega)$ (`counterexample_appendix_sign_compactSupport_ball`), and for
$e|_{\partial\Omega} \neq 0$ moving disk chord endpoints contribute non-zero boundary-jump terms
(`hasDerivAt_omegaRadonScalar_ball`, `counterexample_appendix_transverse_neumann`,
`counterexample_appendix_longitudinal_neumann`).
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology Interval

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private noncomputable def coordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
private lemma coordCLM_apply (i : Fin 2) (v : ℝ²) : coordCLM i v = v.ofLp i := rfl
private lemma inner_two_vec (x y : ℝ²) : ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_two_vec (x : ℝ²) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
private lemma basis_single_apply (i : Fin 2) (v : ℝ²) :
    ⟪v, EuclideanSpace.single i 1⟫_ℝ = v.ofLp i := by fin_cases i <;> rw [inner_two_vec] <;> simp

private noncomputable def negPerpUnit2CLM : ℝ² →L[ℝ] ℝ² where
  toFun v := -perpUnit2 v
  map_add' a b := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  map_smul' c a := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  cont := continuous_perpUnit2.neg

private lemma differentiableAt_planarVecCurl {p : ℝ² → ℝ} {x : ℝ²} (hp : ContDiffAt ℝ 2 p x) :
    DifferentiableAt ℝ (planarVecCurl p) x := by
  rw [funext (planarVecCurl_eq_neg_perpUnit2_gradient p)]
  exact (negPerpUnit2CLM.contDiff.contDiffAt.comp x
    (hp.gradient_right (m := 1) le_rfl)).differentiableAt one_ne_zero

section DomainExtensionAndScalarInversion

/-- Every nonempty bounded subset $\Omega \subseteq \mathbb{R}^2$ has nonempty frontier. -/
theorem frontier_nonempty_of_nonempty_isBounded {Ω : Set ℝ²} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℝ²)
  let y : ℝ² := (max R 0 + 1) • EuclideanSpace.single 0 (1 : ℝ)
  have hy : y ∉ Ω := fun hm ↦ by
    have hpos : 0 < max R 0 + 1 := by positivity
    have hcb := hR hm; simp [y, Metric.mem_closedBall, norm_smul, abs_of_pos hpos] at hcb
    linarith [le_max_left R 0]
  rw [Set.nonempty_iff_ne_empty]; intro hfr
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr) with rfl | rfl
  · exact Set.not_nonempty_empty hΩ_ne
  · exact hy (Set.mem_univ y)

/-- For open $\Omega \subseteq \mathbb{R}^2$ with $\partial\Omega \neq \emptyset$,
`heaviside (signedBoundaryDist Ω x)` equals $\mathbf{1}_\Omega(x)$. -/
theorem heaviside_signedBoundaryDist_eq_indicator {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hfront : (frontier Ω).Nonempty) (x : ℝ²) :
    heaviside (signedBoundaryDist Ω x) = Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Ω
  · rw [signedBoundaryDist_of_mem (Or.inl hx), Set.indicator_of_mem hx,
      heaviside_of_pos ((isClosed_frontier.notMem_iff_infDist_pos hfront).mp
        fun hf ↦ hf.2 (hΩ.interior_eq.symm ▸ hx))]
  · rw [Set.indicator_of_notMem hx]
    by_cases hxf : x ∈ frontier Ω
    · rw [signedBoundaryDist_of_mem (Or.inr hxf), Metric.infDist_zero_of_mem hxf,
        heaviside_of_nonpos le_rfl]
    · rw [signedBoundaryDist_of_notMem (fun hm ↦ hm.elim hx hxf),
        heaviside_of_nonpos (neg_nonpos.mpr Metric.infDist_nonneg)]

/-- General open-domain Radon extension identity $\mathcal{R}_\Omega f =
\mathcal{R}(f \cdot (v \circ h_\Omega))$ when $\partial\Omega \neq \emptyset$. -/
theorem omegaRadonScalar_eq_realRadonTransform_mul_heaviside {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hfront : (frontier Ω).Nonempty) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω f ω l =
      realRadonTransform (fun x ↦ f x * heaviside (signedBoundaryDist Ω x)) ω l := by
  rw [omegaRadonScalar_apply]; congr 1; ext x
  rw [heaviside_signedBoundaryDist_eq_indicator hΩ hfront x]; by_cases hx : x ∈ Ω <;> simp [hx]

/-- Open-bounded-domain Radon extension identity for nonempty open bounded $\Omega$. -/
theorem omegaRadonScalar_eq_realRadonTransform_mul_heaviside_of_isBounded {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω f ω l =
      realRadonTransform (fun x ↦ f x * heaviside (signedBoundaryDist Ω x)) ω l :=
  omegaRadonScalar_eq_realRadonTransform_mul_heaviside hΩ
    (frontier_nonempty_of_nonempty_isBounded hΩ_ne hΩ_bdd) f ω l

private lemma omegaRadonScalar_eq_of_compl_zero {Ω : Set ℝ²} {f : ℝ² → ℝ}
    (hout : ∀ x, x ∉ Ω → f x = 0) : omegaRadonScalar Ω f = realRadonTransform f := by
  ext ω l; rw [omegaRadonScalar_apply]; congr 1; ext x; by_cases hx : x ∈ Ω <;> simp [hx, hout x]

/-- Scalar filtered-backprojection Radon inversion on $\Omega$ for $f \in C^2_c(\mathbb{R}^2)$
vanishing outside $\Omega$. -/
theorem planarFilteredBackprojection_omegaRadonScalar_of_support {Ω : Set ℝ²} {f : ℝ² → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (hout : ∀ x, x ∉ Ω → f x = 0) (x : ℝ²) :
    omegaRadonScalar Ω f = realRadonTransform f ∧
      planarFilteredBackprojection (omegaRadonScalar Ω f) x = f x := by
  have heq := omegaRadonScalar_eq_of_compl_zero hout
  exact ⟨heq, heq ▸ planarFilteredBackprojection_realRadonTransform hf hsupp x⟩

private lemma notMem_ball_of_le_abs {R : ℝ} (hR : 0 ≤ R) (ω : 𝕊¹) (l : ℝ) {t : ℝ} (ht : R ≤ |t|) :
    l • ω.1 + t • perpUnit2 ω.1 ∉ Metric.ball (0 : ℝ²) R := fun hm ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hm
  have hsq : R ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hR ht 2
  have hn := pow_lt_pow_left₀ hm (norm_nonneg _) two_ne_zero
  rw [norm_sq_smul_add_perpUnit2] at hn; nlinarith [sq_nonneg l]

private lemma hasCompactSupport_of_vanish_outside {g : ℝ → ℝ} {R : ℝ}
    (hz : ∀ l, R ≤ |l| → g l = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun l hl ↦
    by_contra fun hnl ↦ Function.mem_support.mp hl <| hz l <|
      le_of_not_gt fun hlt ↦ hnl ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

private lemma contDiff_two_and_hasCompactSupport_realRadonTransform {f : ℝ² → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ω : 𝕊¹) :
    ContDiff ℝ 2 (realRadonTransform f ω) ∧ HasCompactSupport (realRadonTransform f ω) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_ball (0 : ℝ²)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := by positivity
  have hout : ∀ x, x ∉ Metric.ball (0 : ℝ²) R → f x = 0 := fun _ hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hm))
  have hker : ContDiff ℝ (2 : ℕ)
      (Function.uncurry fun (l : ℝ) (t : ℝ) ↦ f (l • ω.1 + t • perpUnit2 ω.1)) :=
    (hf.of_le (by norm_num)).comp
      ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
  have hrad_eq : realRadonTransform f ω =
      fun l ↦ ∫ t in Set.Ioc (-R) R, f (l • ω.1 + t • perpUnit2 ω.1) := funext fun l ↦
    (realRadonTransform_apply f ω l).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun _ ht ↦ hout _ <| notMem_ball_of_le_abs hR_pos.le ω l <|
        le_of_not_gt fun hlt ↦ ht (Set.mem_Ioc.mpr ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩)).symm
  refine ⟨hrad_eq ▸ (hker.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne).of_le (by norm_num),
    hasCompactSupport_of_vanish_outside (R := R) fun l hl ↦ ?_⟩
  rw [← omegaRadonScalar_eq_of_compl_zero hout]
  exact omegaRadonScalar_ball_eq_zero_of_le_abs hR_pos.le f ω hl

/-- For $j^s \in C^2(\mathbb{R}^2, \mathbb{R}^2)$ with $\mathrm{tsupport}(j^s) \subseteq B(0, R)$
($R > 0$), $I_L^\perp(j^s)(\omega, \cdot) = \langle \omega, \mathcal{R} j^s(\omega, \cdot) \rangle
\in C^2_c(\mathbb{R})$. -/
theorem contDiff_and_hasCompactSupport_transverseIntegral_ball_of_tsupport_subset
    {R : ℝ} (hR : 0 < R) {j_s : ℝ² → ℝ²} (hjs : ContDiff ℝ 2 j_s)
    (htsupp : tsupport j_s ⊆ Metric.ball 0 R) (ω : 𝕊¹) :
    transverseIntegral (Metric.ball 0 R) j_s ω = (fun l ↦ ⟪ω.1, realRadonTransformVec j_s ω l⟫_ℝ) ∧
      ContDiff ℝ 2 (transverseIntegral (Metric.ball 0 R) j_s ω) ∧
      HasCompactSupport (transverseIntegral (Metric.ball 0 R) j_s ω) := by
  have hind : (Metric.ball 0 R).indicator j_s = j_s := funext fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : ℝ²) R
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (htsupp hm)]
  have heq : transverseIntegral (Metric.ball 0 R) j_s ω =
      fun l ↦ ⟪ω.1, realRadonTransformVec j_s ω l⟫_ℝ := funext fun l ↦ by
    rw [transverseIntegral_apply, omegaRadonVec_eq_realRadonTransformVec_indicator, hind]
  have hjs_supp := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) R)
    fun _ hx ↦ Metric.ball_subset_closedBall (htsupp (subset_tsupport j_s hx))
  have hc (k : Fin 2) := (contDiff_two_and_hasCompactSupport_realRadonTransform
    ((coordCLM k).contDiff.comp hjs) (hjs_supp.comp_left (g := fun v : ℝ² ↦ v.ofLp k) rfl) ω).1
  have hexp : transverseIntegral (Metric.ball 0 R) j_s ω =
      fun l ↦ ω.1.ofLp 0 * realRadonTransform (fun x ↦ (j_s x).ofLp 0) ω l +
        ω.1.ofLp 1 * realRadonTransform (fun x ↦ (j_s x).ofLp 1) ω l := by
    ext l; rw [heq]; dsimp only; rw [inner_two_vec, realRadonTransformVec_ofLp,
      realRadonTransformVec_ofLp]
  exact ⟨heq, hexp ▸ (contDiff_const.mul (hc 0)).add (contDiff_const.mul (hc 1)),
    hasCompactSupport_of_vanish_outside (R := R) fun l hl ↦
      transverseIntegral_ball_eq_zero_of_le_abs hR.le j_s ω hl⟩

/-- Inverse-Radon filtered-backprojection chain on $B(0, R)$ ($R > 0$, $\sigma \neq 0$) relating
$I_L^\perp(e)$ to $I_L^\perp(j^s)$ under $\sigma \nabla \cdot e = -\nabla \cdot j^s$ and
homogeneous Neumann boundary conditions. -/
theorem planarFilteredBackprojection_transverseIntegral_ball_chain
    {R σ : ℝ} (hR : 0 < R) (hσ : σ ≠ 0) {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e)
    (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hbry_js : ∀ x, ‖x‖ = R → ⟪j_s x, x⟫_ℝ = 0)
    (hjs_cd : ∀ ω, ContDiff ℝ 2 (transverseIntegral (Metric.ball 0 R) j_s ω))
    (hjs_supp : ∀ ω, HasCompactSupport (transverseIntegral (Metric.ball 0 R) j_s ω)) (x : ℝ²) :
    planarFilteredBackprojection (transverseIntegral (Metric.ball 0 R) e) x =
        (4 * Real.pi)⁻¹ * realDualRadonTransform (fun ω s ↦
          realHilbertTransformPV (deriv (transverseIntegral (Metric.ball 0 R) e ω)) s) x ∧
      (4 * Real.pi)⁻¹ * realDualRadonTransform (fun ω s ↦
          realHilbertTransformPV (deriv (transverseIntegral (Metric.ball 0 R) e ω)) s) x =
        -(4 * Real.pi * σ)⁻¹ * realDualRadonTransform (fun ω s ↦
          realHilbertTransformPV (deriv (transverseIntegral (Metric.ball 0 R) j_s ω)) s) x ∧
      -(4 * Real.pi * σ)⁻¹ * realDualRadonTransform (fun ω s ↦
          realHilbertTransformPV (deriv (transverseIntegral (Metric.ball 0 R) j_s ω)) s) x =
        -σ⁻¹ * planarFilteredBackprojection (transverseIntegral (Metric.ball 0 R) j_s) x := by
  let Ie := transverseIntegral (Metric.ball 0 R) e
  let Ij := transverseIntegral (Metric.ball 0 R) j_s
  have hrel : Ie = (-σ⁻¹) • Ij :=
    funext₂ fun ω l ↦ transverseIntegral_ball_eq_neg_inv_mul hR hσ he hjs hpde hbry_e hbry_js ω l
  have eq_a := planarFilteredBackprojection_eq_dualRadon Ie x
  have eq_c : -(4 * Real.pi * σ)⁻¹ * realDualRadonTransform
      (fun ω s ↦ realHilbertTransformPV (deriv (Ij ω)) s) x =
      -σ⁻¹ * planarFilteredBackprojection Ij x := by
    rw [planarFilteredBackprojection_eq_dualRadon,
      show -(4 * Real.pi * σ)⁻¹ = -σ⁻¹ * (4 * Real.pi)⁻¹ by field_simp [Real.pi_ne_zero, hσ],
      mul_assoc]
  have hfbp : planarFilteredBackprojection Ie x = -σ⁻¹ * planarFilteredBackprojection Ij x := by
    rw [hrel]; simpa using planarFilteredBackprojection_smul (-σ⁻¹) hjs_cd hjs_supp x
  exact ⟨eq_a, eq_a.symm.trans (hfbp.trans eq_c.symm), eq_c⟩

end DomainExtensionAndScalarInversion

section HelmholtzHodgeDecomposition

private lemma planarScalarCurl_add {F G : ℝ² → ℝ²} {x : ℝ²} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    planarScalarCurl (F + G) x = planarScalarCurl F x + planarScalarCurl G x := by
  simp only [planarScalarCurl_apply, fderiv_add hF hG, add_apply, PiLp.add_apply]; ring

private lemma planarScalarCurl_neg (F : ℝ² → ℝ²) (x : ℝ²) :
    planarScalarCurl (-F) x = -planarScalarCurl F x := by
  simp only [planarScalarCurl_apply, fderiv_neg, neg_apply, PiLp.neg_apply]; ring

/-- For $e = e_{\mathrm{I}} + e_{\mathrm{S}} + e_{\mathrm{H}}$ on open $U$ with
$\nabla \cdot e_{\mathrm{S}} = \nabla \cdot e_{\mathrm{H}} = 0$, $\nabla \cdot e =
\nabla \cdot e_{\mathrm{I}}$. -/
theorem planarDiv_add_three_eq {U : Set ℝ²} (hU : IsOpen U) {e e_I e_S e_H : ℝ² → ℝ²}
    {x : ℝ²} (hx : x ∈ U) (he : ∀ y ∈ U, e y = e_I y + e_S y + e_H y)
    (hI_diff : DifferentiableAt ℝ e_I x) (hS_diff : DifferentiableAt ℝ e_S x)
    (hH_diff : DifferentiableAt ℝ e_H x) (hS : planarDiv e_S x = 0) (hH : planarDiv e_H x = 0) :
    planarDiv e x = planarDiv e_I x := by
  have hev : e =ᶠ[𝓝 x] (e_I + e_S) + e_H := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) he
  rw [planarDiv_congr_nhds hev, planarDiv_add (hI_diff.add hS_diff) hH_diff,
    planarDiv_add hI_diff hS_diff, hS, hH, add_zero, add_zero]

/-- For $e = e_{\mathrm{I}} + e_{\mathrm{S}} + e_{\mathrm{H}}$ on open $U$ with
$\nabla \times e_{\mathrm{I}} = \nabla \times e_{\mathrm{H}} = 0$, $\nabla \times e =
\nabla \times e_{\mathrm{S}}$. -/
theorem planarScalarCurl_add_three_eq {U : Set ℝ²} (hU : IsOpen U) {e e_I e_S e_H : ℝ² → ℝ²}
    {x : ℝ²} (hx : x ∈ U) (he : ∀ y ∈ U, e y = e_I y + e_S y + e_H y)
    (hI_diff : DifferentiableAt ℝ e_I x) (hS_diff : DifferentiableAt ℝ e_S x)
    (hH_diff : DifferentiableAt ℝ e_H x)
    (hI : planarScalarCurl e_I x = 0) (hH : planarScalarCurl e_H x = 0) :
    planarScalarCurl e x = planarScalarCurl e_S x := by
  have hev : e =ᶠ[𝓝 x] (e_I + e_S) + e_H := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) he
  simp only [planarScalarCurl_apply, hev.fderiv_eq]
  rw [← planarScalarCurl_apply ((e_I + e_S) + e_H), planarScalarCurl_add (hI_diff.add hS_diff)
    hH_diff, planarScalarCurl_add hI_diff hS_diff, hI, hH, zero_add, add_zero,
    planarScalarCurl_apply]

/-- Helmholtz potential vector field $e(x) = -\nabla q(x) + \nabla^\perp p(x)$. -/
noncomputable def helmholtzPotentialField (q p : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  -gradient q x + planarVecCurl p x
lemma helmholtzPotentialField_def (q p : ℝ² → ℝ) :
    helmholtzPotentialField q p = fun x ↦ -gradient q x + planarVecCurl p x := by rfl
@[simp, grind =] theorem helmholtzPotentialField_apply (q p : ℝ² → ℝ) (x : ℝ²) :
    helmholtzPotentialField q p x = -gradient q x + planarVecCurl p x := by rfl

/-- Divergence $\nabla \cdot (-\nabla q + \nabla^\perp p)(x) = -\Delta q(x)$ on open $U$. -/
theorem planarDiv_helmholtzPotentialField {U : Set ℝ²} (hU : IsOpen U) {q p : ℝ² → ℝ}
    (hq : ContDiffOn ℝ 2 q U) (hp : ContDiffOn ℝ 2 p U) {x : ℝ²} (hx : x ∈ U) :
    planarDiv (helmholtzPotentialField q p) x = -planarLaplacian q x := by
  have hq2 := hq.contDiffAt (hU.mem_nhds hx); have hp2 := hp.contDiffAt (hU.mem_nhds hx)
  rw [show helmholtzPotentialField q p = -gradient q + planarVecCurl p from rfl,
    planarDiv_add (((hq2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).neg)
      (differentiableAt_planarVecCurl hp2), planarDiv_neg,
    planarLaplacian_eq_planarDiv_gradient hq2, planarDiv_planarVecCurl_eq_zero hU hp hx, add_zero]

/-- Scalar curl $\nabla \times (-\nabla q + \nabla^\perp p)(x) = -\Delta p(x)$ on open $U$. -/
theorem planarScalarCurl_helmholtzPotentialField {U : Set ℝ²} (hU : IsOpen U) {q p : ℝ² → ℝ}
    (hq : ContDiffOn ℝ 2 q U) (hp : ContDiffOn ℝ 2 p U) {x : ℝ²} (hx : x ∈ U) :
    planarScalarCurl (helmholtzPotentialField q p) x = -planarLaplacian p x := by
  have hq2 := hq.contDiffAt (hU.mem_nhds hx); have hp2 := hp.contDiffAt (hU.mem_nhds hx)
  rw [show helmholtzPotentialField q p = -gradient q + planarVecCurl p from rfl,
    planarScalarCurl_add (((hq2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).neg)
      (differentiableAt_planarVecCurl hp2), planarScalarCurl_neg,
    planarScalarCurl_gradient_eq_zero hU hq hx,
    planarScalarCurl_planarVecCurl_eq_neg_planarLaplacian hp2, neg_zero, zero_add]

/-- Irrotationality $\nabla \times (-\nabla q + \nabla^\perp p)(x) = 0 \iff \Delta p(x) = 0$. -/
theorem planarScalarCurl_helmholtzPotentialField_eq_zero_iff {U : Set ℝ²} (hU : IsOpen U)
    {q p : ℝ² → ℝ} (hq : ContDiffOn ℝ 2 q U) (hp : ContDiffOn ℝ 2 p U) {x : ℝ²} (hx : x ∈ U) :
    planarScalarCurl (helmholtzPotentialField q p) x = 0 ↔ planarLaplacian p x = 0 := by
  rw [planarScalarCurl_helmholtzPotentialField hU hq hp hx, neg_eq_zero]

end HelmholtzHodgeDecomposition

section PotentialRadonAndBoundaryJumps

private lemma realRadonTransform_fderiv_single {g : ℝ² → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (i : Fin 2) (ω : 𝕊¹) (l : ℝ) :
    realRadonTransform (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) ω l =
      ω.1.ofLp i * deriv (realRadonTransform g ω) l := by
  rw [show (fun x : ℝ² ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) =
      fun x ↦ ⟪EuclideanSpace.single i 1, gradient g x⟫_ℝ by
        ext x; rw [real_inner_comm, inner_gradient_left],
    realRadonTransform_inner_gradient_eq hg hsupp (EuclideanSpace.single i 1) ω l,
    real_inner_comm, basis_single_apply]

private lemma realRadonTransformVec_neg_gradient {q : ℝ² → ℝ} (hq : ContDiff ℝ 1 q)
    (hqsupp : HasCompactSupport q) (ω : 𝕊¹) (l : ℝ) :
    realRadonTransformVec (-gradient q) ω l = -(deriv (realRadonTransform q ω) l) • ω.1 := by
  ext i
  have hcoord : (fun x : ℝ² ↦ ((-gradient q) x).ofLp i) =
      (-1 : ℝ) • fun x ↦ fderiv ℝ q x (EuclideanSpace.single i 1) := by
    ext x; rw [Pi.neg_apply, PiLp.neg_apply, Pi.smul_apply, smul_eq_mul,
      ← basis_single_apply i (gradient q x), inner_gradient_left]; ring
  rw [realRadonTransformVec_ofLp, hcoord, realRadonTransform_smul,
    realRadonTransform_fderiv_single hq hqsupp i ω l, PiLp.smul_apply, smul_eq_mul]; ring

/-- Full-space vector Radon transform $\mathcal{R}\{\nabla^\perp p\}(\omega, l) =
-(\partial_l \mathcal{R} p(\omega, l))\, \hat{s}$ for $p \in C^1_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem realRadonTransformVec_planarVecCurl {p : ℝ² → ℝ} (hp : ContDiff ℝ 1 p)
    (hpsupp : HasCompactSupport p) (ω : 𝕊¹) (l : ℝ) :
    realRadonTransformVec (planarVecCurl p) ω l =
      -(deriv (realRadonTransform p ω) l) • perpUnit2 ω.1 := by
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, realRadonTransformVec_ofLp, planarVecCurl_ofLp_zero,
      PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero,
      realRadonTransform_fderiv_single hp hpsupp 1 ω l]; ring
  · have h1 : (fun x : ℝ² ↦ -fderiv ℝ p x (EuclideanSpace.single 0 1)) =
        (-1 : ℝ) • fun x ↦ fderiv ℝ p x (EuclideanSpace.single 0 1) := by ext x; simp
    simp only [Fin.isValue, Fin.mk_one, realRadonTransformVec_ofLp, planarVecCurl_ofLp_one,
      PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_one, h1, realRadonTransform_smul,
      realRadonTransform_fderiv_single hp hpsupp 0 ω l]; ring

private lemma integrable_radon_slice {f : ℝ² → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) (ω : 𝕊¹) (l : ℝ) :
    Integrable (fun t : ℝ ↦ f (l • ω.1 + t • perpUnit2 ω.1)) volume := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : ℝ²)
  have hc : Continuous fun t : ℝ ↦ f (l • ω.1 + t • perpUnit2 ω.1) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish_outside (R := max R 0)
    fun t ht ↦ by_contra fun hnz ↦ notMem_ball_of_le_abs (le_max_right R 0) ω l ht
      (Metric.ball_subset_ball (le_max_left R 0) (hR (subset_tsupport f hnz))))

/-- Full-space vector Radon transform of $-\nabla q + \nabla^\perp p$ for
$q, p \in C^1_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem realRadonTransformVec_helmholtzPotentialField {q p : ℝ² → ℝ}
    (hq : ContDiff ℝ 1 q) (hqsupp : HasCompactSupport q)
    (hp : ContDiff ℝ 1 p) (hpsupp : HasCompactSupport p) (ω : 𝕊¹) (l : ℝ) :
    realRadonTransformVec (helmholtzPotentialField q p) ω l =
      -(deriv (realRadonTransform q ω) l) • ω.1 -
        (deriv (realRadonTransform p ω) l) • perpUnit2 ω.1 := by
  ext i
  have hgi := integrable_radon_slice
    ((coordCLM i).continuous.comp (hq.continuous_gradient one_ne_zero).neg)
    (hqsupp.gradient.neg.comp_left (g := fun v : ℝ² ↦ v.ofLp i) rfl) ω l
  have hci : Integrable (fun t : ℝ ↦ (planarVecCurl p (l • ω.1 + t • perpUnit2 ω.1)).ofLp i)
      volume := by
    simp only [planarVecCurl_eq_neg_perpUnit2_gradient]
    exact integrable_radon_slice ((coordCLM i).continuous.comp
      (negPerpUnit2CLM.continuous.comp (hp.continuous_gradient one_ne_zero)))
      (hpsupp.gradient.comp_left (g := fun v : ℝ² ↦ (negPerpUnit2CLM v).ofLp i) (by simp)) ω l
  have hsum : (fun x ↦ (helmholtzPotentialField q p x).ofLp i) =
      (coordCLM i ∘ (-gradient q)) + fun x ↦ (planarVecCurl p x).ofLp i := by
    ext x; simp [coordCLM_apply]
  rw [realRadonTransformVec_ofLp, hsum, realRadonTransform_add ω l hgi hci,
    show realRadonTransform (coordCLM i ∘ (-gradient q)) ω l =
      (realRadonTransformVec (-gradient q) ω l).ofLp i from
      (realRadonTransformVec_ofLp (-gradient q) ω l i).symm,
    ← realRadonTransformVec_ofLp (planarVecCurl p), realRadonTransformVec_neg_gradient hq hqsupp,
    realRadonTransformVec_planarVecCurl hp hpsupp]; simp [sub_eq_add_neg]

private lemma eq_radon_of_tsupport {Ω : Set ℝ²} {u : ℝ² → ℝ} (hu_sub : tsupport u ⊆ Ω) :
    omegaRadonScalar Ω u = realRadonTransform u :=
  omegaRadonScalar_eq_of_compl_zero
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_sub hm)

/-- $\Omega$-vector Radon transform of $-\nabla q + \nabla^\perp p$ when
$\mathrm{tsupport}(q), \mathrm{tsupport}(p) \subseteq \Omega$. -/
theorem omegaRadonVec_helmholtzPotentialField_of_tsupport_subset {Ω : Set ℝ²} {q p : ℝ² → ℝ}
    (hq : ContDiff ℝ 1 q) (hqsupp : HasCompactSupport q) (hq_sub : tsupport q ⊆ Ω)
    (hp : ContDiff ℝ 1 p) (hpsupp : HasCompactSupport p) (hp_sub : tsupport p ⊆ Ω)
    (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω (helmholtzPotentialField q p) ω l =
      -(deriv (omegaRadonScalar Ω q ω) l) • ω.1 -
        (deriv (omegaRadonScalar Ω p ω) l) • perpUnit2 ω.1 := by
  have hind : Ω.indicator (helmholtzPotentialField q p) = helmholtzPotentialField q p := by
    funext x; by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, helmholtzPotentialField_apply,
        planarVecCurl_eq_neg_perpUnit2_gradient,
        TauCeti.gradient_of_notMem_tsupport (fun hm ↦ hx (hq_sub hm)),
        TauCeti.gradient_of_notMem_tsupport (fun hm ↦ hx (hp_sub hm))]
      ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  rw [omegaRadonVec_eq_realRadonTransformVec_indicator, hind, eq_radon_of_tsupport hq_sub,
    eq_radon_of_tsupport hp_sub, realRadonTransformVec_helmholtzPotentialField hq hqsupp hp hpsupp]

/-- Longitudinal line integral $I^\parallel = -\partial_l \mathcal{R}_\Omega p$ when
$\mathrm{tsupport}(q), \mathrm{tsupport}(p) \subseteq \Omega$. -/
theorem longitudinalIntegral_helmholtzPotentialField_of_tsupport_subset {Ω : Set ℝ²}
    {q p : ℝ² → ℝ} (hq : ContDiff ℝ 1 q) (hqsupp : HasCompactSupport q) (hq_sub : tsupport q ⊆ Ω)
    (hp : ContDiff ℝ 1 p) (hpsupp : HasCompactSupport p) (hp_sub : tsupport p ⊆ Ω)
    (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω (helmholtzPotentialField q p) ω l =
      -deriv (omegaRadonScalar Ω p ω) l := by
  rw [longitudinalIntegral_apply,
    omegaRadonVec_helmholtzPotentialField_of_tsupport_subset hq hqsupp hq_sub hp hpsupp hp_sub,
    inner_sub_right, inner_smul_right, inner_smul_right, inner_perpUnit2_sphere_left,
    real_inner_self_eq_norm_sq, norm_perpUnit2_sphere]; ring

/-- Transverse line integral $I^\perp = -\partial_l \mathcal{R}_\Omega q$ when
$\mathrm{tsupport}(q), \mathrm{tsupport}(p) \subseteq \Omega$. -/
theorem transverseIntegral_helmholtzPotentialField_of_tsupport_subset {Ω : Set ℝ²}
    {q p : ℝ² → ℝ} (hq : ContDiff ℝ 1 q) (hqsupp : HasCompactSupport q) (hq_sub : tsupport q ⊆ Ω)
    (hp : ContDiff ℝ 1 p) (hpsupp : HasCompactSupport p) (hp_sub : tsupport p ⊆ Ω)
    (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω (helmholtzPotentialField q p) ω l =
      -deriv (omegaRadonScalar Ω q ω) l := by
  have hnorm : ‖ω.1‖ = 1 := by simp
  rw [transverseIntegral_apply,
    omegaRadonVec_helmholtzPotentialField_of_tsupport_subset hq hqsupp hq_sub hp hpsupp hp_sub,
    inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
    inner_perpUnit2_sphere_right]; ring

private lemma hilbertBackproj_neg_deriv_radon {Ω : Set ℝ²} {u : ℝ² → ℝ} {h : 𝕊¹ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (husupp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω)
    (hh : ∀ ω l, h ω l = -deriv (omegaRadonScalar Ω u ω) l) (x : ℝ²) :
    planarHilbertBackprojection h x = -u x ∧ u x = -planarHilbertBackprojection h x := by
  have hfun : h = fun ω ↦ deriv ((-realRadonTransform u) ω) := by
    ext ω l; rw [hh ω l, eq_radon_of_tsupport hu_sub, Pi.neg_apply, deriv.neg]
  have hrec : planarHilbertBackprojection h x = -u x := by
    rw [hfun, ← planarFilteredBackprojection_apply, planarFilteredBackprojection_neg
      (fun ω ↦ (contDiff_two_and_hasCompactSupport_realRadonTransform hu husupp ω).1)
      (fun ω ↦ (contDiff_two_and_hasCompactSupport_realRadonTransform hu husupp ω).2),
      planarFilteredBackprojection_realRadonTransform hu husupp]
  exact ⟨hrec, by linarith⟩

/-- Hilbert-backprojection recovery of $-p$ from $I^\parallel(-\nabla q + \nabla^\perp p)$ for
$q, p \in C^2_c(\mathbb{R}^2)$ with $\mathrm{tsupport} \subseteq \Omega$. -/
theorem planarHilbertBackprojection_longitudinalIntegral_helmholtzPotentialField {Ω : Set ℝ²}
    {q p : ℝ² → ℝ} (hq : ContDiff ℝ 1 q) (hqsupp : HasCompactSupport q) (hq_sub : tsupport q ⊆ Ω)
    (hp : ContDiff ℝ 2 p) (hpsupp : HasCompactSupport p) (hp_sub : tsupport p ⊆ Ω) (x : ℝ²) :
    planarHilbertBackprojection (longitudinalIntegral Ω (helmholtzPotentialField q p)) x = -p x ∧
      p x = -planarHilbertBackprojection
        (longitudinalIntegral Ω (helmholtzPotentialField q p)) x :=
  hilbertBackproj_neg_deriv_radon hp hpsupp hp_sub
    (longitudinalIntegral_helmholtzPotentialField_of_tsupport_subset hq hqsupp hq_sub
      (hp.of_le one_le_two) hpsupp hp_sub) x

/-- Hilbert-backprojection recovery of $-q$ from $I^\perp(-\nabla q + \nabla^\perp p)$ for
$q, p \in C^2_c(\mathbb{R}^2)$ with $\mathrm{tsupport} \subseteq \Omega$. -/
theorem planarHilbertBackprojection_transverseIntegral_helmholtzPotentialField {Ω : Set ℝ²}
    {q p : ℝ² → ℝ} (hq : ContDiff ℝ 2 q) (hqsupp : HasCompactSupport q) (hq_sub : tsupport q ⊆ Ω)
    (hp : ContDiff ℝ 1 p) (hpsupp : HasCompactSupport p) (hp_sub : tsupport p ⊆ Ω) (x : ℝ²) :
    planarHilbertBackprojection (transverseIntegral Ω (helmholtzPotentialField q p)) x = -q x ∧
      q x = -planarHilbertBackprojection (transverseIntegral Ω (helmholtzPotentialField q p)) x :=
  hilbertBackproj_neg_deriv_radon hq hqsupp hq_sub
    (transverseIntegral_helmholtzPotentialField_of_tsupport_subset (hq.of_le one_le_two) hqsupp
      hq_sub hp hpsupp hp_sub) x

/-- Exact Leibniz boundary-jump formula for $\partial_l \mathcal{R}_{B(0, R)} f(\omega, l)$
($|l| < R$, $f \in C^1(\mathbb{R}^2, \mathbb{R})$). -/
theorem hasDerivAt_omegaRadonScalar_ball {R : ℝ} {f : ℝ² → ℝ} (hf : ContDiff ℝ 1 f)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := sqrt (R ^ 2 - l ^ 2)
    let x_pos := l • ω.1 + L • perpUnit2 ω.1
    let x_neg := l • ω.1 + (-L) • perpUnit2 ω.1
    HasDerivAt (omegaRadonScalar (Metric.ball 0 R) f ω)
      (omegaRadonScalar (Metric.ball 0 R) (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω l -
        (l / L) * (f x_pos + f x_neg)) l := by
  intro L x_pos x_neg
  let Lv : ℝ → ℝ := fun r ↦ sqrt (R ^ 2 - r ^ 2)
  have hpos : ∀ {r : ℝ}, |r| < R → 0 < R ^ 2 - r ^ 2 := fun {r} hr ↦ by
    have := pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero; rw [sq_abs] at this; linarith
  have hL₀ : 0 < L := sqrt_pos.mpr (hpos hl)
  have hLv_d : HasDerivAt Lv (-l / L) l := by
    have hi : HasDerivAt (fun r : ℝ ↦ R ^ 2 - r ^ 2) (0 - 2 * l) l := by
      convert (hasDerivAt_const l (R ^ 2)).sub (hasDerivAt_pow 2 l) using 1; simp
    convert hi.sqrt (hpos hl).ne' using 1; dsimp [L]; field_simp [hL₀.ne']; ring
  let Φ : ℝ × ℝ → ℝ² := fun p ↦ p.1 • ω.1 + (Lv p.1 * p.2) • perpUnit2 ω.1
  let G : ℝ × ℝ → ℝ := f ∘ Φ
  have hΦ_cd : ∀ p : ℝ × ℝ, |p.1| < R → ContDiffAt ℝ 1 Φ p := fun p hp ↦
    (contDiffAt_fst.smul contDiffAt_const).add ((((contDiffAt_const.sub
      (contDiffAt_fst.pow 2)).sqrt (hpos hp).ne').mul contDiffAt_snd).smul contDiffAt_const)
  obtain ⟨_, hfd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
    (fun p hp ↦ (hf.contDiffAt.comp p (hΦ_cd p hp)).contDiffWithinAt)
    (x₀ := l) (a := -1) (b := 1) (by rintro ⟨_, _⟩ ⟨rfl, _⟩; exact hl)
  let g1 : ℝ → ℝ := fun s ↦ ⟪ω.1, gradient f (Φ (l, s))⟫_ℝ
  let g2 : ℝ → ℝ := fun s ↦ s * (L * ⟪gradient f (Φ (l, s)), perpUnit2 ω.1⟫_ℝ)
  have hfd_eq : ∀ s : ℝ, fderiv ℝ G (l, s) (1, 0) = g1 s + (-l / L ^ 2) * g2 s := fun s ↦ by
    have hd1 := ((hf.contDiffAt.comp (l, s) (hΦ_cd (l, s) hl)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt l ((hasDerivAt_id l).prodMk (hasDerivAt_const l s))
    have h1 : HasDerivAt (fun r : ℝ ↦ r • ω.1) ω.1 l := by
      simpa using (hasDerivAt_id l).smul_const _
    have hd2 := (hf.differentiable one_ne_zero (Φ (l, s))).hasFDerivAt.comp_hasDerivAt l
      (h1.add ((hLv_d.mul_const s).smul_const (perpUnit2 ω.1)))
    rw [hd1.unique hd2, ← inner_gradient_left, inner_add_right, inner_smul_right,
      real_inner_comm ω.1 (gradient f _)]; dsimp only [g1, g2]; field_simp [hL₀.ne']
  have hev : omegaRadonScalar (Metric.ball 0 R) f ω =ᶠ[𝓝 l]
      fun r ↦ Lv r * ∫ s in (-1 : ℝ)..1, G (r, s) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hl] with r hr
    rw [omegaRadonScalar_ball_eq_intervalIntegral f ω hr]
    simpa only [Lv, G, Φ, Function.comp_apply, mul_neg, mul_one] using
      (intervalIntegral.mul_integral_comp_mul_left
        (f := fun t ↦ f (r • ω.1 + t • perpUnit2 ω.1)) (c := Lv r) (a := -1) (b := 1)).symm
  have hc_Φ : Continuous fun s : ℝ ↦ Φ (l, s) := by dsimp only [Φ]; fun_prop
  have hi_G : IntervalIntegrable (fun s ↦ G (l, s)) volume (-1) 1 :=
    (hf.continuous.comp hc_Φ).intervalIntegrable _ _
  have hi_g1 : IntervalIntegrable g1 volume (-1) 1 :=
    (continuous_const.inner ((hf.continuous_gradient one_ne_zero).comp hc_Φ)).intervalIntegrable
      _ _
  have hi_g2 : IntervalIntegrable g2 volume (-1) 1 :=
    (continuous_id.mul (continuous_const.mul (((hf.continuous_gradient one_ne_zero).comp
      hc_Φ).inner continuous_const))).intervalIntegrable _ _
  have hftc : (∫ s in (-1 : ℝ)..1, (G (l, s) + g2 s)) = f x_pos + f x_neg := by
    have hd : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s * G (l, s)) (1 * G (l, s) + g2 s) s := fun s _ ↦ by
      have hs_lin : HasDerivAt (fun u : ℝ ↦ Φ (l, u)) (L • perpUnit2 ω.1) s :=
        ((hasDerivAt_const s (l • ω.1)).add (((hasDerivAt_id s).const_mul L).smul_const
          (perpUnit2 ω.1))).congr_deriv (by simp)
      have hGs := (hf.differentiable one_ne_zero (Φ (l, s))).hasFDerivAt.comp_hasDerivAt s hs_lin
      rw [← inner_gradient_left, inner_smul_right] at hGs; exact (hasDerivAt_id s).mul hGs
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi_G.const_mul 1).add hi_g2)
    simp only [one_mul] at hval; rw [hval]; simp [G, Φ, Lv, L, x_pos, x_neg]
  have hrad_grad : L * (∫ s in (-1 : ℝ)..1, g1 s) =
      omegaRadonScalar (Metric.ball 0 R) (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω l := by
    rw [omegaRadonScalar_ball_eq_intervalIntegral _ ω hl]
    simpa only [g1, Φ, Lv, L, mul_neg, mul_one] using intervalIntegral.mul_integral_comp_mul_left
      (f := fun t ↦ ⟪ω.1, gradient f (l • ω.1 + t • perpUnit2 ω.1)⟫_ℝ) (c := L) (a := -1) (b := 1)
  refine ((hLv_d.mul hfd).congr_of_eventuallyEq hev).congr_deriv ?_
  change (-l / L) * (∫ s in (-1 : ℝ)..1, G (l, s)) +
      L * (∫ s in (-1 : ℝ)..1, fderiv ℝ G (l, s) (1, 0)) = _
  rw [intervalIntegral.integral_congr (fun s _ ↦ hfd_eq s),
    intervalIntegral.integral_add hi_g1 (hi_g2.const_mul _), intervalIntegral.integral_const_mul,
    show (-l / L) * (∫ s in (-1 : ℝ)..1, G (l, s)) +
      L * ((∫ s in (-1 : ℝ)..1, g1 s) + (-l / L ^ 2) * ∫ s in (-1 : ℝ)..1, g2 s) =
      L * (∫ s in (-1 : ℝ)..1, g1 s) -
        (l / L) * ((∫ s in (-1 : ℝ)..1, G (l, s)) + ∫ s in (-1 : ℝ)..1, g2 s)
    by field_simp [hL₀.ne']; ring, ← intervalIntegral.integral_add hi_G hi_g2, hftc, hrad_grad]

private lemma deriv_omegaRadonScalar_ball {R : ℝ} {f : ℝ² → ℝ} (hf : ContDiff ℝ 1 f)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := sqrt (R ^ 2 - l ^ 2)
    deriv (omegaRadonScalar (Metric.ball 0 R) f ω) l =
      omegaRadonScalar (Metric.ball 0 R) (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω l -
        (l / L) * (f (l • ω.1 + L • perpUnit2 ω.1) + f (l • ω.1 + (-L) • perpUnit2 ω.1)) :=
  (hasDerivAt_omegaRadonScalar_ball hf ω hl).deriv

private lemma cont_helmholtzPotentialField {q p : ℝ² → ℝ} (hq : ContDiff ℝ 1 q)
    (hp : ContDiff ℝ 1 p) : Continuous (helmholtzPotentialField q p) := by
  rw [helmholtzPotentialField_def, funext (planarVecCurl_eq_neg_perpUnit2_gradient p)]
  exact (hq.continuous_gradient one_ne_zero).neg.add
    (continuous_perpUnit2.neg.comp (hp.continuous_gradient one_ne_zero))

private lemma int_slice (g : ℝ² → ℝ) (hg : Continuous g) (ω : 𝕊¹) (l a b : ℝ) :
    IntervalIntegrable (fun t ↦ g (l • ω.1 + t • perpUnit2 ω.1)) volume a b :=
  (hg.comp (by fun_prop)).intervalIntegrable a b

/-- Exact longitudinal chord identity on $B(0, R)$ ($|l| < R$) with endpoint jump terms. -/
theorem longitudinalIntegral_ball_helmholtzPotentialField {R : ℝ} {q p : ℝ² → ℝ}
    (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := sqrt (R ^ 2 - l ^ 2)
    let x_pos := l • ω.1 + L • perpUnit2 ω.1
    let x_neg := l • ω.1 + (-L) • perpUnit2 ω.1
    longitudinalIntegral (Metric.ball 0 R) (helmholtzPotentialField q p) ω l =
      (q x_neg - q x_pos) - deriv (omegaRadonScalar (Metric.ball 0 R) p ω) l -
        (l / L) * (p x_pos + p x_neg) := by
  intro L x_pos x_neg
  have hq_c := (hq.continuous_gradient one_ne_zero).neg
  have hp_c := hp.continuous_gradient one_ne_zero
  have hpt : ∀ x : ℝ², ⟪perpUnit2 ω.1, helmholtzPotentialField q p x⟫_ℝ =
      ⟪perpUnit2 ω.1, (-gradient q) x⟫_ℝ + -⟪ω.1, gradient p x⟫_ℝ := fun x ↦ by
    rw [helmholtzPotentialField_apply, planarVecCurl_eq_neg_perpUnit2_gradient, inner_add_right,
      Pi.neg_apply]; congr 1; rw [inner_two_vec, inner_two_vec]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  rw [longitudinalIntegral_ball_eq_intervalIntegral (cont_helmholtzPotentialField hq hp) ω hl,
    intervalIntegral.integral_congr (fun t _ ↦ hpt _),
    intervalIntegral.integral_add
      (int_slice (fun x ↦ ⟪perpUnit2 ω.1, (-gradient q) x⟫_ℝ) (continuous_const.inner hq_c) ω l _ _)
      (int_slice (fun x ↦ -⟪ω.1, gradient p x⟫_ℝ) (continuous_const.inner hp_c).neg ω l _ _),
    ← longitudinalIntegral_ball_eq_intervalIntegral hq_c ω hl,
    longitudinalIntegral_ball_neg_gradient hq ω hl, intervalIntegral.integral_neg,
    ← omegaRadonScalar_ball_eq_intervalIntegral (fun x ↦ ⟪ω.1, gradient p x⟫_ℝ) ω hl,
    deriv_omegaRadonScalar_ball hp ω hl]; dsimp [L, x_pos, x_neg]; ring

/-- Exact transverse chord identity on $B(0, R)$ ($|l| < R$) with endpoint jump terms. -/
theorem transverseIntegral_ball_helmholtzPotentialField {R : ℝ} {q p : ℝ² → ℝ}
    (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := sqrt (R ^ 2 - l ^ 2)
    let x_pos := l • ω.1 + L • perpUnit2 ω.1
    let x_neg := l • ω.1 + (-L) • perpUnit2 ω.1
    transverseIntegral (Metric.ball 0 R) (helmholtzPotentialField q p) ω l =
      -deriv (omegaRadonScalar (Metric.ball 0 R) q ω) l -
        (l / L) * (q x_pos + q x_neg) + (p x_pos - p x_neg) := by
  intro L x_pos x_neg
  have hq_c := hq.continuous_gradient one_ne_zero
  have hp_c := (hp.continuous_gradient one_ne_zero).neg
  have hpt : ∀ x : ℝ², ⟪ω.1, helmholtzPotentialField q p x⟫_ℝ =
      -⟪ω.1, gradient q x⟫_ℝ + -⟪perpUnit2 ω.1, (-gradient p) x⟫_ℝ := fun x ↦ by
    rw [helmholtzPotentialField_apply, planarVecCurl_eq_neg_perpUnit2_gradient, inner_add_right,
      inner_neg_right, Pi.neg_apply, inner_neg_right, inner_neg_right, neg_neg]
    congr 1; rw [inner_two_vec, inner_two_vec]; simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  rw [transverseIntegral_ball_eq_intervalIntegral (cont_helmholtzPotentialField hq hp) ω hl,
    intervalIntegral.integral_congr (fun t _ ↦ hpt _),
    intervalIntegral.integral_add
      (int_slice (fun x ↦ -⟪ω.1, gradient q x⟫_ℝ) (continuous_const.inner hq_c).neg ω l _ _)
      (int_slice (fun x ↦ -⟪perpUnit2 ω.1, (-gradient p) x⟫_ℝ)
        (continuous_const.inner hp_c).neg ω l _ _),
    intervalIntegral.integral_neg, intervalIntegral.integral_neg,
    ← omegaRadonScalar_ball_eq_intervalIntegral (fun x ↦ ⟪ω.1, gradient q x⟫_ℝ) ω hl,
    ← longitudinalIntegral_ball_eq_intervalIntegral hp_c ω hl,
    longitudinalIntegral_ball_neg_gradient hp ω hl, deriv_omegaRadonScalar_ball hq ω hl]
  dsimp [L, x_pos, x_neg]; ring

/-- Homogeneous-Dirichlet corollary on $B(0, R)$ ($|l| < R$) when $q = p = 0$ on $\|x\| = R$. -/
theorem ball_helmholtzPotentialField_of_dirichlet {R : ℝ} {q p : ℝ² → ℝ}
    (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p)
    (hdir : ∀ x, ‖x‖ = R → q x = 0 ∧ p x = 0) (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    longitudinalIntegral (Metric.ball 0 R) (helmholtzPotentialField q p) ω l =
        -deriv (omegaRadonScalar (Metric.ball 0 R) p ω) l ∧
      transverseIntegral (Metric.ball 0 R) (helmholtzPotentialField q p) ω l =
        -deriv (omegaRadonScalar (Metric.ball 0 R) q ω) l := by
  have hR0 : 0 ≤ R := (abs_nonneg l).trans hl.le
  have hpos : 0 ≤ R ^ 2 - l ^ 2 := by
    have := pow_lt_pow_left₀ hl (abs_nonneg l) two_ne_zero; rw [sq_abs] at this; linarith
  have hn : ∀ t : ℝ, t ^ 2 = R ^ 2 - l ^ 2 → ‖l • ω.1 + t • perpUnit2 ω.1‖ = R := fun t ht ↦ by
    have hsq : ‖l • ω.1 + t • perpUnit2 ω.1‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_smul_add_perpUnit2, ht]; ring
    nlinarith [norm_nonneg (l • ω.1 + t • perpUnit2 ω.1), hR0]
  let L := sqrt (R ^ 2 - l ^ 2)
  obtain ⟨hq_pos, hp_pos⟩ := hdir _ (hn L (sq_sqrt hpos))
  obtain ⟨hq_neg, hp_neg⟩ := hdir _ (hn (-L) (by rw [neg_sq, sq_sqrt hpos]))
  rw [longitudinalIntegral_ball_helmholtzPotentialField hq hp ω hl,
    transverseIntegral_ball_helmholtzPotentialField hq hp ω hl, hq_pos, hq_neg, hp_pos, hp_neg]
  constructor <;> ring

end PotentialRadonAndBoundaryJumps

section UnitDiskCounterexamples

/-- Cubic potential $u(x_0, x_1) = 3 x_0 - x_0 \|x\|^2$ on $\mathbb{R}^2$. -/
noncomputable def neumannCubicPotential (x : ℝ²) : ℝ := 3 * x.ofLp 0 - x.ofLp 0 * ‖x‖ ^ 2
lemma neumannCubicPotential_def :
    neumannCubicPotential = fun x : ℝ² ↦ 3 * x.ofLp 0 - x.ofLp 0 * ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem neumannCubicPotential_apply (x : ℝ²) :
    neumannCubicPotential x = 3 * x.ofLp 0 - x.ofLp 0 * ‖x‖ ^ 2 := by rfl

/-- Homogeneous-Dirichlet scalar potential $q(x_0, x_1) = x_0 (1 - \|x\|^2)$ on $B(0, 1)$. -/
noncomputable def neumannDirichletPart (x : ℝ²) : ℝ := x.ofLp 0 * (1 - ‖x‖ ^ 2)
lemma neumannDirichletPart_def :
    neumannDirichletPart = fun x : ℝ² ↦ x.ofLp 0 * (1 - ‖x‖ ^ 2) := by rfl
@[simp, grind =] theorem neumannDirichletPart_apply (x : ℝ²) :
    neumannDirichletPart x = x.ofLp 0 * (1 - ‖x‖ ^ 2) := by rfl

/-- Harmonic stream potential $p(x_0, x_1) = -2 x_1$ on $\mathbb{R}^2$. -/
noncomputable def neumannHarmonicStream (x : ℝ²) : ℝ := -2 * x.ofLp 1
lemma neumannHarmonicStream_def : neumannHarmonicStream = fun x : ℝ² ↦ -2 * x.ofLp 1 := by rfl
@[simp, grind =] theorem neumannHarmonicStream_apply (x : ℝ²) :
    neumannHarmonicStream x = -2 * x.ofLp 1 := by rfl

private noncomputable def cubicPot (a : ℝ) (x : ℝ²) : ℝ := x.ofLp 0 * (a - ‖x‖ ^ 2)
private lemma neumannCubicPotential_eq_cubicPot : neumannCubicPotential = cubicPot 3 := by
  ext x; simp [cubicPot]; ring
private lemma neumannDirichletPart_eq_cubicPot : neumannDirichletPart = cubicPot 1 := by
  ext x; simp [cubicPot]
private lemma contDiff_neumannHarmonicStream {n : WithTop ℕ∞} :
    ContDiff ℝ n neumannHarmonicStream := contDiff_const.mul (coordCLM 1).contDiff
private lemma fderiv_neumannHarmonicStream (x : ℝ²) :
    fderiv ℝ neumannHarmonicStream x = (-2 : ℝ) • coordCLM 1 :=
  ((coordCLM 1).hasFDerivAt.const_smul (-2 : ℝ)).fderiv

private lemma contDiff_cubicPot (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (cubicPot a) := by
  have heq : cubicPot a = fun x : ℝ² ↦
      coordCLM 0 x * (a - (coordCLM 0 x ^ 2 + coordCLM 1 x ^ 2)) := by
    ext x; simp [cubicPot, coordCLM_apply, norm_sq_two_vec]
  rw [heq]; exact (coordCLM 0).contDiff.mul
    (contDiff_const.sub (((coordCLM 0).contDiff.pow 2).add ((coordCLM 1).contDiff.pow 2)))

private lemma hasFDerivAt_cubicPot (a : ℝ) (x : ℝ²) :
    HasFDerivAt (cubicPot a) ((a - 3 * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) • coordCLM 0 +
      (-2 * x.ofLp 0 * x.ofLp 1) • coordCLM 1) x := by
  have h0 : HasFDerivAt (fun y : ℝ² ↦ y.ofLp 0) (coordCLM 0) x := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : ℝ² ↦ y.ofLp 1) (coordCLM 1) x := (coordCLM 1).hasFDerivAt
  have hns : HasFDerivAt (fun y : ℝ² ↦ a - ‖y‖ ^ 2)
      ((-2 * x.ofLp 0) • coordCLM 0 + (-2 * x.ofLp 1) • coordCLM 1) x := by
    have heq : (fun y : ℝ² ↦ a - ‖y‖ ^ 2) = fun y ↦ a - (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) :=
      funext fun y ↦ by rw [norm_sq_two_vec]
    rw [heq]; exact ((hasFDerivAt_const a x).sub ((h0.pow 2).add (h1.pow 2))).congr_fderiv
      (by ext v; simp [coordCLM_apply]; ring)
  exact (h0.mul hns).congr_fderiv (by ext v; simp [coordCLM_apply, norm_sq_two_vec]; ring)

private lemma gradient_cubicPot_ofLp (a : ℝ) (x : ℝ²) :
    (gradient (cubicPot a) x).ofLp 0 = a - 3 * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 ∧
      (gradient (cubicPot a) x).ofLp 1 = -2 * x.ofLp 0 * x.ofLp 1 := by
  have hf := (hasFDerivAt_cubicPot a x).fderiv
  refine ⟨?_, ?_⟩ <;> rw [← basis_single_apply _ (gradient _ x), inner_gradient_left, hf] <;>
    simp [coordCLM_apply]

private lemma planarLaplacian_cubicPot (a : ℝ) (x : ℝ²) :
    planarLaplacian (cubicPot a) x = -8 * x.ofLp 0 := by
  have h0 : HasFDerivAt (fun z : ℝ² ↦ coordCLM 0 z) (coordCLM 0) x := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : ℝ² ↦ coordCLM 1 z) (coordCLM 1) x := (coordCLM 1).hasFDerivAt
  have d0 : (fun z : ℝ² ↦ fderiv ℝ (cubicPot a) z (EuclideanSpace.single 0 1)) =
      fun z ↦ a - 3 * coordCLM 0 z ^ 2 - coordCLM 1 z ^ 2 := by
    ext z; rw [(hasFDerivAt_cubicPot a z).fderiv]; simp [coordCLM_apply]
  have d1 : (fun z : ℝ² ↦ fderiv ℝ (cubicPot a) z (EuclideanSpace.single 1 1)) =
      fun z ↦ -2 * coordCLM 0 z * coordCLM 1 z := by
    ext z; rw [(hasFDerivAt_cubicPot a z).fderiv]; simp [coordCLM_apply]
  have f0 : HasFDerivAt (fun z : ℝ² ↦ a - 3 * coordCLM 0 z ^ 2 - coordCLM 1 z ^ 2)
      ((-6 * x.ofLp 0) • coordCLM 0 - (2 * x.ofLp 1) • coordCLM 1) x :=
    (((hasFDerivAt_const a x).sub ((h0.pow 2).const_mul 3)).sub (h1.pow 2)).congr_fderiv
      (by ext v; simp [coordCLM_apply]; ring)
  have f1 : HasFDerivAt (fun z : ℝ² ↦ -2 * coordCLM 0 z * coordCLM 1 z)
      ((-2 * x.ofLp 1) • coordCLM 0 + (-2 * x.ofLp 0) • coordCLM 1) x :=
    ((h0.const_mul (-2)).mul h1).congr_fderiv (by ext v; simp [coordCLM_apply]; ring)
  rw [planarLaplacian_apply, d0, d1, f0.fderiv, f1.fderiv]; simp [coordCLM_apply]; ring

/-- Structural properties of $e = -\nabla u$ for `neumannCubicPotential` on $B(0, 1)$. -/
theorem neumannCubicPotential_properties :
    let e := -gradient neumannCubicPotential
    e = helmholtzPotentialField neumannDirichletPart neumannHarmonicStream ∧
      (∀ x, planarScalarCurl e x = 0) ∧
      (∀ x, planarLaplacian neumannHarmonicStream x = 0) ∧
      (∀ x, ‖x‖ = 1 → neumannDirichletPart x = 0) ∧
      (∀ x, ‖x‖ = 1 → ⟪e x, x⟫_ℝ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), neumannCubicPotential (unitCircleMap θ).1) = 0 ∧
      e (WithLp.toLp 2 ![0, 1]) ≠ 0 ∧
      planarDiv e (WithLp.toLp 2 ![1 / 2, 0]) = 4 := by
  intro e
  have he_rep : e = helmholtzPotentialField neumannDirichletPart neumannHarmonicStream := by
    ext x i; obtain ⟨g30, g31⟩ := gradient_cubicPot_ofLp 3 x
    obtain ⟨g10, g11⟩ := gradient_cubicPot_ofLp 1 x
    fin_cases i <;> simp [e, neumannCubicPotential_eq_cubicPot, neumannDirichletPart_eq_cubicPot,
      g30, g31, g10, g11, fderiv_neumannHarmonicStream, coordCLM_apply]; ring
  have hcurl : ∀ x, planarScalarCurl e x = 0 := fun x ↦ by
    rw [planarScalarCurl_neg, neumannCubicPotential_eq_cubicPot,
      planarScalarCurl_gradient_eq_zero isOpen_univ (contDiff_cubicPot 3).contDiffOn trivial,
      neg_zero]
  have hlap : ∀ x, planarLaplacian neumannHarmonicStream x = 0 := fun x ↦ by
    have d0 : (fun y : ℝ² ↦ fderiv ℝ neumannHarmonicStream y (EuclideanSpace.single 0 1)) = 0 := by
      ext y; simp [fderiv_neumannHarmonicStream, coordCLM_apply]
    have d1 : (fun y : ℝ² ↦ fderiv ℝ neumannHarmonicStream y (EuclideanSpace.single 1 1)) =
        Function.const ℝ² (-2 : ℝ) := by ext y; simp [fderiv_neumannHarmonicStream, coordCLM_apply]
    rw [planarLaplacian_apply, d0, d1]; simp
  have hneu : ∀ x, ‖x‖ = 1 → ⟪e x, x⟫_ℝ = 0 := fun x hx ↦ by
    obtain ⟨g30, g31⟩ := gradient_cubicPot_ofLp 3 x
    have hns : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by rw [← norm_sq_two_vec, hx]; norm_num
    rw [inner_two_vec]; simp only [e, Pi.neg_apply, PiLp.neg_apply,
      neumannCubicPotential_eq_cubicPot, g30, g31]; linear_combination 3 * x.ofLp 0 * hns
  have hmean : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      neumannCubicPotential (unitCircleMap θ).1) = 0 := by
    have hcos : (fun θ : ℝ ↦ neumannCubicPotential (unitCircleMap θ).1) = fun θ ↦ 2 * cos θ := by
      ext θ; rw [neumannCubicPotential_apply, norm_unitCircleMap, unitCircleMap_ofLp_zero]; ring
    rw [hcos, intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero]; ring
  have htan : e (WithLp.toLp 2 ![0, 1]) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : ℝ² ↦ v.ofLp 0) h0
    obtain ⟨g30, _⟩ := gradient_cubicPot_ofLp 3 (WithLp.toLp 2 ![0, 1])
    simp only [e, Pi.neg_apply, PiLp.neg_apply, neumannCubicPotential_eq_cubicPot, g30,
      PiLp.zero_apply] at h00; norm_num at h00
  have hdiv : planarDiv e (WithLp.toLp 2 ![1 / 2, 0]) = 4 := by
    rw [planarDiv_neg, neumannCubicPotential_eq_cubicPot,
      planarLaplacian_eq_planarDiv_gradient (contDiff_cubicPot 3).contDiffAt,
      planarLaplacian_cubicPot]; simp; norm_num
  exact ⟨he_rep, hcurl, hlap, fun x hx ↦ by simp [hx], hneu, hmean, htan, hdiv⟩

private lemma deriv_radon_dirichlet_and_transverse_at_zero :
    deriv (omegaRadonScalar (Metric.ball 0 1) neumannDirichletPart (unitCircleMap 0)) 0 = 4 / 3 ∧
      transverseIntegral (Metric.ball 0 1) (-gradient neumannCubicPotential)
        (unitCircleMap 0) 0 = -16 / 3 := by
  let ω₀ := unitCircleMap 0
  have hq : ContDiff ℝ 1 neumannDirichletPart :=
    neumannDirichletPart_eq_cubicPot.symm ▸ contDiff_cubicPot 1
  have hcongr : ∀ t : ℝ, ⟪ω₀.1, gradient (cubicPot 1)
      ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)⟫_ℝ = 1 - t ^ 2 := fun t ↦ by
    obtain ⟨g0, g1⟩ := gradient_cubicPot_ofLp 1 (t • perpUnit2 ω₀.1)
    rw [zero_smul, zero_add, inner_two_vec]; simp [ω₀, g0, g1, perpUnit2_ofLp_zero,
      perpUnit2_ofLp_one, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  have hder : deriv (omegaRadonScalar (Metric.ball 0 1) neumannDirichletPart ω₀) 0 = 4 / 3 := by
    rw [deriv_omegaRadonScalar_ball hq ω₀ (by norm_num : |(0 : ℝ)| < 1),
      omegaRadonScalar_ball_eq_intervalIntegral _ ω₀ (by norm_num : |(0 : ℝ)| < 1),
      show sqrt (1 ^ 2 - (0 : ℝ) ^ 2) = 1 by norm_num, zero_div, zero_mul, sub_zero,
      neumannDirichletPart_eq_cubicPot, intervalIntegral.integral_congr (fun t _ ↦ hcongr t),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]; norm_num
  have htr : transverseIntegral (Metric.ball 0 1) (-gradient neumannCubicPotential) ω₀ 0 =
      -16 / 3 := by
    rw [neumannCubicPotential_properties.1, transverseIntegral_ball_helmholtzPotentialField hq
      contDiff_neumannHarmonicStream ω₀ (by norm_num : |(0 : ℝ)| < 1), hder]
    simp [ω₀, perpUnit2_ofLp_one, unitCircleMap_ofLp_zero]; norm_num
  exact ⟨hder, htr⟩

/-- Unit-disk counterexample showing that for `neumannCubicPotential` (satisfying Poisson,
homogeneous-Neumann, and zero-boundary-mean conditions), $I_L^\perp(-\nabla u)(\omega_0, 0) =
-16/3$ differs in sign from the unnegated coordinate integral $+16/3$. -/
theorem counterexample_sec32_transverse_coord_neumann :
    let u := neumannCubicPotential
    let ω₀ := unitCircleMap 0
    transverseIntegral (Metric.ball 0 1) (-gradient u) ω₀ 0 = -16 / 3 ∧
      (∫ t in (-1 : ℝ)..1,
        (fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
            (EuclideanSpace.single 0 1) * (perpUnit2 ω₀.1).ofLp 1 -
          fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
            (EuclideanSpace.single 1 1) * (perpUnit2 ω₀.1).ofLp 0)) = 16 / 3 ∧
      transverseIntegral (Metric.ball 0 1) (-gradient u) ω₀ 0 ≠
        ∫ t in (-1 : ℝ)..1,
          (fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
              (EuclideanSpace.single 0 1) * (perpUnit2 ω₀.1).ofLp 1 -
            fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
              (EuclideanSpace.single 1 1) * (perpUnit2 ω₀.1).ofLp 0) := by
  intro u ω₀
  have hu : ContDiff ℝ 1 neumannCubicPotential :=
    neumannCubicPotential_eq_cubicPot.symm ▸ contDiff_cubicPot 3
  have htr0 := deriv_radon_dirichlet_and_transverse_at_zero.2
  have htr := transverseIntegral_ball_neg_gradient_eq_coord hu ω₀ (by norm_num : |(0 : ℝ)| < 1)
  dsimp only at htr; rw [htr0, show sqrt (1 ^ 2 - (0 : ℝ) ^ 2) = 1 by norm_num] at htr
  have hlit : (∫ t in (-1 : ℝ)..1,
      (fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
          (EuclideanSpace.single 0 1) * (perpUnit2 ω₀.1).ofLp 1 -
        fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
          (EuclideanSpace.single 1 1) * (perpUnit2 ω₀.1).ofLp 0)) = 16 / 3 := by
    rw [← neg_neg (∫ t in (-1 : ℝ)..1, _), ← intervalIntegral.integral_neg,
      intervalIntegral.integral_congr (fun t _ ↦ by ring : ∀ t ∈ _, _ =
        -(fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
            (EuclideanSpace.single 0 1)) * (perpUnit2 ω₀.1).ofLp 1 +
          fderiv ℝ u ((0 : ℝ) • ω₀.1 + t • perpUnit2 ω₀.1)
            (EuclideanSpace.single 1 1) * (perpUnit2 ω₀.1).ofLp 0), ← htr]; norm_num
  exact ⟨htr0, hlit, by rw [htr0, hlit]; norm_num⟩

/-- Unit-disk Neumann counterexample showing $I^\perp(e)(\omega_0, 0) = -16/3$ equals neither
$+\partial_l \mathcal{R}_\Omega q(\omega_0, 0)$ nor $-\partial_l \mathcal{R}_\Omega q(\omega_0, 0)$
due to the harmonic stream boundary jump. -/
theorem counterexample_appendix_transverse_neumann :
    let e := -gradient neumannCubicPotential
    let q := neumannDirichletPart
    let ω₀ := unitCircleMap 0
    transverseIntegral (Metric.ball 0 1) e ω₀ 0 = -16 / 3 ∧
      deriv (omegaRadonScalar (Metric.ball 0 1) q ω₀) 0 = 4 / 3 ∧
      transverseIntegral (Metric.ball 0 1) e ω₀ 0 ≠
        deriv (omegaRadonScalar (Metric.ball 0 1) q ω₀) 0 ∧
      transverseIntegral (Metric.ball 0 1) e ω₀ 0 ≠
        -deriv (omegaRadonScalar (Metric.ball 0 1) q ω₀) 0 := by
  obtain ⟨hder, htr⟩ := deriv_radon_dirichlet_and_transverse_at_zero
  exact ⟨htr, hder, by linarith, by linarith⟩

/-- Unit-disk Neumann counterexample showing $I^\parallel(e)(\omega_1, l)$ disagrees with
$\partial_l \mathcal{R}_\Omega p(\omega_1, l)$ at $l = 0$ and with both $\pm\partial_l
\mathcal{R}_\Omega p(\omega_1, l)$ at $l = 1/2$. -/
theorem counterexample_appendix_longitudinal_neumann :
    let e := -gradient neumannCubicPotential
    let p := neumannHarmonicStream
    let ω₁ := unitCircleMap (Real.pi / 2)
    (longitudinalIntegral (Metric.ball 0 1) e ω₁ 0 = 4 ∧
      deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) 0 = -4 ∧
      longitudinalIntegral (Metric.ball 0 1) e ω₁ 0 ≠
        deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) 0) ∧
    (longitudinalIntegral (Metric.ball 0 1) e ω₁ (1 / 2) = 2 * sqrt 3 ∧
      deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) (1 / 2) = -4 * sqrt 3 / 3 ∧
      longitudinalIntegral (Metric.ball 0 1) e ω₁ (1 / 2) ≠
        deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) (1 / 2) ∧
      longitudinalIntegral (Metric.ball 0 1) e ω₁ (1 / 2) ≠
        -deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) (1 / 2)) := by
  intro e p ω₁
  have hu : ContDiff ℝ 1 neumannCubicPotential :=
    neumannCubicPotential_eq_cubicPot.symm ▸ contDiff_cubicPot 3
  have hgrad_p : ∀ x : ℝ², ⟪ω₁.1, gradient p x⟫_ℝ = -2 := fun x ↦ by
    rw [real_inner_comm, inner_gradient_left, fderiv_neumannHarmonicStream]
    simp [ω₁, coordCLM_apply, unitCircleMap_ofLp_one]
  have hlong : ∀ {l : ℝ} (hl : |l| < 1),
      longitudinalIntegral (Metric.ball 0 1) e ω₁ l = 4 * sqrt (1 ^ 2 - l ^ 2) := by
    intro l hl; rw [longitudinalIntegral_ball_neg_gradient hu ω₁ hl]
    let L := sqrt (1 ^ 2 - l ^ 2)
    have hpos : 0 ≤ 1 ^ 2 - l ^ 2 := by
      have := pow_lt_pow_left₀ hl (abs_nonneg l) two_ne_zero; rw [sq_abs] at this; linarith
    have hn_pos : ‖l • ω₁.1 + L • perpUnit2 ω₁.1‖ ^ 2 = 1 := by
      rw [norm_sq_smul_add_perpUnit2, sq_sqrt hpos]; ring
    have hn_neg : ‖l • ω₁.1 + (-L) • perpUnit2 ω₁.1‖ ^ 2 = 1 := by
      rw [norm_sq_smul_add_perpUnit2, neg_sq, sq_sqrt hpos]; ring
    change neumannCubicPotential (l • ω₁.1 + (-L) • perpUnit2 ω₁.1) -
      neumannCubicPotential (l • ω₁.1 + L • perpUnit2 ω₁.1) = 4 * L
    rw [neumannCubicPotential_apply, neumannCubicPotential_apply, hn_pos, hn_neg]
    simp [L, ω₁, perpUnit2_ofLp_zero, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]; ring
  have hder : ∀ {l : ℝ} (hl : |l| < 1), let L := sqrt (1 ^ 2 - l ^ 2)
      deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) l = -4 * L + 4 * l ^ 2 / L := by
    intro l hl L
    rw [deriv_omegaRadonScalar_ball contDiff_neumannHarmonicStream ω₁ hl,
      omegaRadonScalar_ball_eq_intervalIntegral _ ω₁ hl,
      intervalIntegral.integral_congr (fun t _ ↦ hgrad_p _), intervalIntegral.integral_const]
    simp [L, ω₁, perpUnit2_ofLp_one, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]; ring
  have hL0 : sqrt (1 ^ 2 - (0 : ℝ) ^ 2) = 1 := by norm_num
  have hLhalf : sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2) = sqrt 3 / 2 := by
    rw [show (1 ^ 2 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hs3_pos : 0 < sqrt 3 := sqrt_pos.mpr (by norm_num)
  have hd0 : deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) 0 = -4 := by
    rw [hder (by norm_num : |(0 : ℝ)| < 1), hL0]; norm_num
  have hl0 : longitudinalIntegral (Metric.ball 0 1) e ω₁ 0 = 4 := by
    rw [hlong (by norm_num : |(0 : ℝ)| < 1), hL0]; norm_num
  have hlh : longitudinalIntegral (Metric.ball 0 1) e ω₁ (1 / 2) = 2 * sqrt 3 := by
    rw [hlong (by norm_num : |(1 / 2 : ℝ)| < 1), hLhalf]; ring
  have hdh : deriv (omegaRadonScalar (Metric.ball 0 1) p ω₁) (1 / 2) = -4 * sqrt 3 / 3 := by
    rw [hder (by norm_num : |(1 / 2 : ℝ)| < 1), hLhalf]
    field_simp [hs3_pos.ne']; nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact ⟨⟨hl0, hd0, by linarith⟩, ⟨hlh, hdh, by linarith, by linarith⟩⟩

/-- Compactly-supported smooth bump counterexample on $B(0, 1)$ isolating the sign reversal in
potential line-integral derivatives and Hilbert-backprojection recovery when boundary jumps
vanish. -/
theorem counterexample_appendix_sign_compactSupport_ball :
    ∃ b : ℝ² → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      tsupport b ⊆ Metric.ball 0 1 ∧ b 0 = 1 ∧
      planarHilbertBackprojection
        (longitudinalIntegral (Metric.ball 0 1) (helmholtzPotentialField b b)) 0 = -1 ∧
      planarHilbertBackprojection
        (longitudinalIntegral (Metric.ball 0 1) (helmholtzPotentialField b b)) 0 ≠ b 0 ∧
      planarHilbertBackprojection
        (transverseIntegral (Metric.ball 0 1) (helmholtzPotentialField b b)) 0 = -1 ∧
      planarHilbertBackprojection
        (transverseIntegral (Metric.ball 0 1) (helmholtzPotentialField b b)) 0 ≠ b 0 ∧
      (∃ ω l, longitudinalIntegral (Metric.ball 0 1) (helmholtzPotentialField b b) ω l ≠
        deriv (omegaRadonScalar (Metric.ball 0 1) b ω) l) ∧
      (∃ ω l, transverseIntegral (Metric.ball 0 1) (helmholtzPotentialField b b) ω l ≠
        deriv (omegaRadonScalar (Metric.ball 0 1) b ω) l) := by
  let b : ℝ² → ℝ := fun x ↦ smoothTransition (2 - 4 * ‖x‖ ^ 2)
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := by
    have heq : b = fun x : ℝ² ↦
        smoothTransition (2 - 4 * (coordCLM 0 x ^ 2 + coordCLM 1 x ^ 2)) := by
      ext x; simp [b, coordCLM_apply, norm_sq_two_vec]
    rw [heq]; exact (smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub
      (contDiff_const.mul (((coordCLM 0).contDiff.pow 2).add ((coordCLM 1).contDiff.pow 2))))
  have hsub_cb : Function.support b ⊆ Metric.closedBall (0 : ℝ²) (3 / 4) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have hsq : (3 / 4 : ℝ) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
    exact hx (smoothTransition.zero_of_nonpos (by linarith))
  have hb_tsupp : tsupport b ⊆ Metric.ball 0 1 :=
    (closure_minimal hsub_cb Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hb_supp := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4))
    hsub_cb
  have hb0 : b 0 = 1 := by simp [b, smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hb2 : ContDiff ℝ 2 b := hb_cd.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb2.of_le one_le_two
  have hrec_p := (planarHilbertBackprojection_longitudinalIntegral_helmholtzPotentialField
    hb1 hb_supp hb_tsupp hb2 hb_supp hb_tsupp 0).1
  have hrec_q := (planarHilbertBackprojection_transverseIntegral_helmholtzPotentialField
    hb2 hb_supp hb_tsupp hb1 hb_supp hb_tsupp 0).1
  rw [hb0] at hrec_p hrec_q
  have hnot_zero : ¬ ∀ ω l, deriv (omegaRadonScalar (Metric.ball 0 1) b ω) l = 0 := fun hall ↦ by
    have hinv := (planarFilteredBackprojection_omegaRadonScalar_of_support hb2 hb_supp
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hb_tsupp hm)) 0).2
    rw [planarFilteredBackprojection_apply, show (fun ω ↦
        deriv (omegaRadonScalar (Metric.ball 0 1) b ω)) = 0 from funext₂ hall,
      planarHilbertBackprojection_zero, Pi.zero_apply, hb0] at hinv
    norm_num at hinv
  push Not at hnot_zero; obtain ⟨ω, l, hne⟩ := hnot_zero
  have hl_eq := longitudinalIntegral_helmholtzPotentialField_of_tsupport_subset
    hb1 hb_supp hb_tsupp hb1 hb_supp hb_tsupp ω l
  have ht_eq := transverseIntegral_helmholtzPotentialField_of_tsupport_subset
    hb1 hb_supp hb_tsupp hb1 hb_supp hb_tsupp ω l
  exact ⟨b, hb_cd, hb_supp, hb_tsupp, hb0, hrec_p, by linarith, hrec_q, by linarith,
    ⟨ω, l, fun h ↦ hne (by linarith)⟩, ⟨ω, l, fun h ↦ hne (by linarith)⟩⟩

end UnitDiskCounterexamples

end Papers.arxiv_2407_17918
