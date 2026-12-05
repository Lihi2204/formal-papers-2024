module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.MorseSpacetime.GradientGeodesic
public import Papers.arxiv_2402_16571.FutureInclusion
public import Papers.arxiv_2402_16571.GapInterpolation
public import Papers.arxiv_2402_16571.PastExclusion
public import Papers.arxiv_2402_16571.TwoDim

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Main Causal-Discontinuity Theorems, Refutation of Borde--Sorkin, and Gradient Geodesics

Assembles the headline results of `main.tex` (`arXiv:2402.16571v1`):
* `lem:zetatheta` (`ll. 329--345`): cone opening-angle characterization and `ζ = 2` (`θ = π / 4`).
* `lem:IplusInclusion` (`l. 706`), `thm:main` (`ll. 230--239`), and `thm:B8` (`ll. 244--246`) on
  both the local Euclidean chart `(ℝ⁴, morseFun4D b, ζ = 2)` and the compact connected smooth
  manifold with boundary `(FlatClosedBall 3, morseFun4DBall b, ζ = 2)` for all `b ≥ 8`.
* Corollary (`ll. 240--242`): refutation of `Lorentzian.BordeSorkinConjecture`.
* Strengthened counterexample to `I⁻(q) ∩ I⁻(p) = ∅` (`main.tex`, l. 748) for all `b ≥ 8`.
* Appendix (`sec:appendix`, `ll. 1074--1103`): length maximization of `morseArcLength` between
  level sets (`iff` equality characterization), geodesicity of reparametrized `gradFlow4D` orbits,
  and constant-speed geodesicity of `X_f = ∇f / ‖∇f‖²` on `ℝ⁴ \ {0}`.

## Main declarations

* `Papers.arxiv_2402_16571.lem_zetatheta`, `Papers.arxiv_2402_16571.lem_IplusInclusion`
* `Papers.arxiv_2402_16571.thm_main_of_ge_eight`, `Papers.arxiv_2402_16571.thm_main`,
  `Papers.arxiv_2402_16571.thm_main_flatClosedBall_of_ge_eight`,
  `Papers.arxiv_2402_16571.thm_main_flatClosedBall`
* `Papers.arxiv_2402_16571.thm_B8`, `Papers.arxiv_2402_16571.thm_B8_flatClosedBall`,
  `Papers.arxiv_2402_16571.cor_not_bordeSorkinConjecture`
* `Papers.arxiv_2402_16571.erratum_morsePast_q_inter_morsePast_p_nonempty_of_ge_eight`
* `Papers.arxiv_2402_16571.gradFlow4D`,
  `Papers.arxiv_2402_16571.morseArcLength_eq_iff_ae_eq_smul_mgradient`,
  `Papers.arxiv_2402_16571.prop_morseArcLength_gradFlow4D_eq_max`,
  `Papers.arxiv_2402_16571.prop_gradFlow4D_reparam_geodesic`,
  `Papers.arxiv_2402_16571.cor_morseUnitGradField_geodesic_4d`
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Module MeasureTheory Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

open Lorentzian TauCeti TauCeti.Manifold

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem norm_sq_e4 (v : E4) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem inner_e4 (u v : E4) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem e4_eq_sum_single (x₀ x₁ x₂ x₃ : ℝ) : (!₂[x₀, x₁, x₂, x₃] : E4) =
    x₀ • EuclideanSpace.single 0 1 + x₁ • EuclideanSpace.single 1 1 +
      x₂ • EuclideanSpace.single 2 1 + x₃ • EuclideanSpace.single 3 1 := by
  ext i; fin_cases i <;> simp only [Fin.isValue] <;> simp

private theorem hasDerivAt_e4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {v₀ v₁ v₂ v₃ t : ℝ}
    (h₀ : HasDerivAt f₀ v₀ t) (h₁ : HasDerivAt f₁ v₁ t)
    (h₂ : HasDerivAt f₂ v₂ t) (h₃ : HasDerivAt f₃ v₃ t) :
    HasDerivAt (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r, f₃ r] : E4)) !₂[v₀, v₁, v₂, v₃] t := by
  simp only [e4_eq_sum_single]
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)

private def gradVec4D (b : ℝ) (z : E4) : E4 := !₂[-z 0, -b * z 1, z 2, z 3]

private def isInCone (v g : E4) : Prop :=
  ‖g‖ ^ 2 * ‖v‖ ^ 2 < 2 * inner ℝ g v ^ 2 ∧ 0 < inner ℝ g v

private theorem isInCone_gradVec4D_iff (b : ℝ) (z w : E4) : isInCone w (gradVec4D b z) ↔
    (z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) *
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) <
      2 * (-(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3) ^ 2 ∧
    0 < -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 := by
  rw [isInCone, norm_sq_e4, norm_sq_e4, inner_e4]
  simp only [gradVec4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show (-z 0) ^ 2 + (-b * z 1) ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 by ring,
    show -z 0 * w 0 + -b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 =
      -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 by ring]

private theorem isMorseFutureTimelikeVector_iff_isInCone (b : ℝ) (z : E4)
    (v : TangentSpace 𝓘(ℝ, E4) z) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, E4) (morseFun4D b) 2 z v ↔
      isInCone (NormedSpace.fromTangentSpace z v) (gradVec4D b z) := by
  have hg : ‖mgradient 𝓘(ℝ, E4) (morseFun4D b) z‖ ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, mgradient_morseFun4D,
      PiLp.inner_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
    change (-z 0) * (-z 0) + (-b * z 1) * (-b * z 1) + z 2 * z 2 + z 3 * z 3 = _; ring
  have hv : ‖v‖ ^ 2 = ‖NormedSpace.fromTangentSpace z v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, real_inner_self_eq_norm_sq]
  rw [isMorseFutureTimelikeVector_iff, ← isMorseTimelikeVector_iff,
    isMorseTimelikeVector_iff_inner_sq_gt, inner_mgradient, mvfderiv_morseFun4D_apply, hg, hv,
    norm_sq_e4, isInCone_gradVec4D_iff]

private theorem isMorseFutureArcOn_of_contDiff {b a c : ℝ} (hac : a < c) {γ : ℝ → E4}
    (hsm : ContDiff ℝ ∞ γ)
    (htim : ∀ t ∈ Icc a c, ∃ v, HasDerivAt γ v t ∧ isInCone v (gradVec4D b (γ t))) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ a c := by
  refine IsMorseFutureArcOn.of_contMDiffOn hac hsm.contMDiff.contMDiffOn fun t ht ↦ ?_
  rcases htim t ht with ⟨v, hd, hv⟩
  rw [isMorseFutureTimelikeVector_iff_isInCone, NormedSpace.fromTangentSpace_apply,
    curveVelocityWithin_eq_derivWithin, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hac t ht)]
  exact hv

private theorem isMorseFutureArcOn_segment {b : ℝ} (u w : E4)
    (h1 : 0 < inner ℝ (gradVec4D b u) (w - u))
    (h2 : 0 < inner ℝ (gradVec4D b w) (w - u))
    (hq1 : ‖gradVec4D b u‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b u) (w - u) ^ 2)
    (hq2 : ‖gradVec4D b w‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b w) (w - u) ^ 2)
    (hqm : inner ℝ (gradVec4D b u) (gradVec4D b w) * ‖w - u‖ ^ 2 <
      2 * inner ℝ (gradVec4D b u) (w - u) * inner ℝ (gradVec4D b w) (w - u)) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 (fun t ↦ u + t • (w - u)) 0 1 := by
  set v : E4 := w - u
  set gu := gradVec4D b u; set gw := gradVec4D b w
  refine isMorseFutureArcOn_of_contDiff zero_lt_one
    (contDiff_const.add (contDiff_id.smul contDiff_const)) fun t ht ↦ ⟨v, ?_, ?_⟩
  · refine ((hasDerivAt_const t u).fun_add ((hasDerivAt_id t).smul_const v)).congr_deriv ?_
    simp
  · have hgrad : gradVec4D b (u + t • v) = (1 - t) • gu + t • gw := by
      ext i; fin_cases i <;> simp [gradVec4D, v, gu, gw] <;> ring
    have hin : inner ℝ (gradVec4D b (u + t • v)) v =
        (1 - t) * inner ℝ gu v + t * inner ℝ gw v := by
      rw [hgrad, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hdot_pos : 0 < inner ℝ (gradVec4D b (u + t • v)) v := by
      rw [hin]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h1.le) (mul_pos ht0 h2)
    have hgn : ‖gradVec4D b (u + t • v)‖ ^ 2 =
        (1 - t) ^ 2 * ‖gu‖ ^ 2 + 2 * t * (1 - t) * inner ℝ gu gw + t ^ 2 * ‖gw‖ ^ 2 := by
      rw [hgrad, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hdiff_eq : 2 * inner ℝ (gradVec4D b (u + t • v)) v ^ 2 -
          ‖gradVec4D b (u + t • v)‖ ^ 2 * ‖v‖ ^ 2 =
        (1 - t) ^ 2 * (2 * inner ℝ gu v ^ 2 - ‖gu‖ ^ 2 * ‖v‖ ^ 2) +
          2 * t * (1 - t) * (2 * inner ℝ gu v * inner ℝ gw v - inner ℝ gu gw * ‖v‖ ^ 2) +
          t ^ 2 * (2 * inner ℝ gw v ^ 2 - ‖gw‖ ^ 2 * ‖v‖ ^ 2) := by
      rw [hin, hgn]; ring
    have htim : ‖gradVec4D b (u + t • v)‖ ^ 2 * ‖v‖ ^ 2 <
        2 * inner ℝ (gradVec4D b (u + t • v)) v ^ 2 := by
      rw [← sub_pos, hdiff_eq]
      have hmid : 0 ≤ 2 * t * (1 - t) *
          (2 * inner ℝ gu v * inner ℝ gw v - inner ℝ gu gw * ‖v‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.mpr ht.2)) (by linarith)
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp only [sub_zero, one_pow, one_mul, mul_zero, zero_mul, zero_pow two_ne_zero,
          add_zero]; linarith
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hmid)
          (mul_pos (sq_pos_of_pos ht0) (by linarith))
    exact ⟨htim, hdot_pos⟩

/-! ### 1. Critical Points on `ℝ⁴` and `FlatClosedBall 3` -/

section CriticalPoints

/-- `0` is the unique critical point of `morseFun4D b` whenever `b ≠ 0`. -/
theorem eq_zero_of_mvfderiv_morseFun4D_eq_zero {b : ℝ} (hb : b ≠ 0) {z : E4}
    (hz : mvfderiv 𝓘(ℝ, E4) (morseFun4D b) z = 0) : z = 0 := by
  rw [← mgradient_eq_zero_iff (I := 𝓘(ℝ, E4)), mgradient_morseFun4D] at hz
  have hc : ∀ i : Fin 4, (!₂[-z 0, -b * z 1, z 2, z 3] : E4) i = 0 := fun i ↦ by
    rw [hz]; rfl
  ext i; fin_cases i
  · simpa using hc 0
  · exact (mul_eq_zero.1 (by simpa using hc 1)).resolve_left (neg_ne_zero.2 hb)
  · simpa using hc 2
  · simpa using hc 3

/-- The unique critical point `0` inside `FlatClosedBall 3`. -/
def centerBall : FlatClosedBall 3 :=
  WithMetric.toWithMetric (flatClosedBallMetric 3) ⟨0, mem_closedBall_self zero_le_one⟩

theorem centerBall_def : centerBall =
    WithMetric.toWithMetric (flatClosedBallMetric 3) ⟨0, mem_closedBall_self zero_le_one⟩ := rfl

@[simp] theorem centerBall_val : flatClosedBallVal 3 centerBall = 0 :=
  flatClosedBallVal_toWithMetric 3 _

/-- `centerBall` is the unique critical point of `morseFun4DBall b` whenever `b ≠ 0`. -/
theorem eq_centerBall_of_mvfderiv_morseFun4DBall_eq_zero {b : ℝ} (hb : b ≠ 0)
    {x : FlatClosedBall 3} (hx : mvfderiv (𝓡∂ 4) (morseFun4DBall b) x = 0) :
    x = centerBall := by
  refine flatClosedBallVal_injective 3 ?_
  rw [centerBall_val]
  refine eq_zero_of_mvfderiv_morseFun4D_eq_zero hb ?_
  have hloc := isLocalRiemannianIsometry_flatClosedBallVal 3
  have hmd_val : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, E4) (flatClosedBallVal 3) x :=
    (contMDiff_flatClosedBallVal 3 (k := 1)).mdifferentiable one_ne_zero x
  have hmd_f : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (morseFun4D b) (flatClosedBallVal 3 x) :=
    ((contDiff_morseFun4D b (k := 1)).differentiable one_ne_zero _).mdifferentiableAt
  have hfun : morseFun4DBall b = morseFun4D b ∘ flatClosedBallVal 3 :=
    funext fun y ↦ morseFun4DBall_apply b y
  rw [mvfderiv_eq_zero_iff] at hx ⊢
  rw [hfun, mfderiv_comp x hmd_f hmd_val] at hx
  ext w
  obtain ⟨u, rfl⟩ := hloc.mfderiv_surjective x w
  simpa using ContinuousLinearMap.ext_iff.1 hx u

end CriticalPoints

/-! ### 2. `lem:zetatheta`, `lem:IplusInclusion`, `thm:main`, `thm:B8`, Borde--Sorkin Refutation -/

section MainTheorems

/-- `lem:zetatheta` (`main.tex`, ll. 329--345): lightlike vectors satisfy
`cos(∠ (v, ∇f)) = ± ζ⁻¹/²`, and at `ζ = 2` the timelike cones have Euclidean opening angle
`π / 4`. -/
theorem lem_zetatheta
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {ζ : ℝ} (hζ : 0 < ζ) {x : M} (hx : mvfderiv I f x ≠ 0)
    {v : TangentSpace I x} (hv : v ≠ 0) :
    (morseLorentzianBilin I f ζ x v v = 0 ↔
      Real.cos (InnerProductGeometry.angle v (mgradient I f x)) = (Real.sqrt ζ)⁻¹ ∨
        Real.cos (InnerProductGeometry.angle v (mgradient I f x)) = -(Real.sqrt ζ)⁻¹) ∧
    (IsMorseTimelikeVector I f 2 x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.pi / 4 ∨
        3 * Real.pi / 4 < InnerProductGeometry.angle v (mgradient I f x)) ∧
    (IsMorseFutureTimelikeVector I f 2 x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.pi / 4) :=
  ⟨morseLorentzianBilin_eq_zero_iff hζ hx hv,
    isMorseTimelikeVector_zeta_two_iff_angle f x v,
    isMorseFutureTimelikeVector_zeta_two_iff_angle f x v⟩

/-- `lem:IplusInclusion` (`main.tex`, l. 706): `I⁺(p) ⊆ I⁺(q)` on `ℝ⁴` for all `b : ℝ`. -/
theorem lem_IplusInclusion (b : ℝ) :
    morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D ⊆
      morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D :=
  iplus_inclusion_all_b b

/-- `lem:IplusInclusion` on the compact manifold with boundary `FlatClosedBall 3`. -/
theorem lem_IplusInclusion_flatClosedBall (b : ℝ) :
    morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall ⊆
      morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall :=
  iplus_inclusion_flatClosedBall b

/-- Sharp version of `thm:main` (`main.tex`, ll. 230--239) on `ℝ⁴` for all `b ≥ 8`. -/
theorem thm_main_of_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    IsBoundaryFreeMorse 𝓘(ℝ, E4) (morseFun4D b) ∧
    (∀ z : E4, mvfderiv 𝓘(ℝ, E4) (morseFun4D b) z = 0 →
      z = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E4) (morseFun4D b) z = 2 ∧
        morseCoindex 𝓘(ℝ, E4) (morseFun4D b) z = 2) ∧
    morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D ⊆
      morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ∧
    ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) ∧
    ¬ IsMorseReflective 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseOuterContinuous 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseApproximating 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseCausallyContinuous 𝓘(ℝ, E4) (morseFun4D b) 2 := by
  have hb0 : 0 < b := by linarith
  have hpq := iplus_inclusion_all_b b
  have hrq := pastWitness4D_mem_morsePast_qPoint4D b
  have hrp := notMem_closure_morsePast_pPoint4D_of_lyapPhi_pos hb (lyapPhi_pastWitness4D_pos hb0)
  have hpf : ∀ U ∈ 𝓝 pPoint4D, ∃ p' ∈ U, p' ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D :=
    fun _ hU ↦ exists_mem_nhds_mem_morseFuture (contDiff_morseFun4D b).contMDiff one_lt_two
      BoundarylessManifold.isInteriorPoint (mvfderiv_morseFun4D_pPoint4D_ne_zero b) hU
  refine ⟨isBoundaryFreeMorse_morseFun4D hb0.ne', fun z hz ↦ ?_, hpq,
    lem_IminusExclusion_ge_eight hb,
    not_isMorseReflective_of_witness hpq hrq hrp,
    not_isMorseOuterContinuous_of_witness hpq hrq hrp hpf,
    not_isMorseApproximating_of_witness hpq hrq hrp hpf,
    not_isMorseCausallyContinuous_of_witness hpq hrq hrp hpf⟩
  obtain rfl := eq_zero_of_mvfderiv_morseFun4D_eq_zero hb0.ne' hz
  exact ⟨rfl, manifoldMorseIndex_morseFun4D_zero hb0, morseCoindex_morseFun4D_zero hb0⟩

/-- `thm:main` (`main.tex`, ll. 230--239) on the Morse chart `ℝ⁴`: there exists `b₀ > 0` (`b₀ = 8`)
such that `(ℝ⁴, morseFun4D b, ζ = 2)` is a boundary-free Morse spacetime of critical index and
coindex `2` in which `p` and `q` violate causal continuity for all `b > b₀`. -/
theorem thm_main : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b > b₀,
    IsBoundaryFreeMorse 𝓘(ℝ, E4) (morseFun4D b) ∧
    (∀ z : E4, mvfderiv 𝓘(ℝ, E4) (morseFun4D b) z = 0 →
      z = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E4) (morseFun4D b) z = 2 ∧
        morseCoindex 𝓘(ℝ, E4) (morseFun4D b) z = 2) ∧
    morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D ⊆
      morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ∧
    ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) ∧
    ¬ IsMorseReflective 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseOuterContinuous 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseApproximating 𝓘(ℝ, E4) (morseFun4D b) 2 ∧
    ¬ IsMorseCausallyContinuous 𝓘(ℝ, E4) (morseFun4D b) 2 :=
  ⟨8, by norm_num, fun _ hb ↦ thm_main_of_ge_eight hb.le⟩

/-- Sharp version of `thm:main` on the compact connected smooth manifold with boundary
`FlatClosedBall 3` for all `b ≥ 8`. -/
theorem thm_main_flatClosedBall_of_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    IsBoundaryFreeMorse (𝓡∂ 4) (morseFun4DBall b) ∧
    (∀ x : FlatClosedBall 3, mvfderiv (𝓡∂ 4) (morseFun4DBall b) x = 0 →
      x = centerBall ∧ manifoldMorseIndex (𝓡∂ 4) (morseFun4DBall b) x = 2 ∧
        morseCoindex (𝓡∂ 4) (morseFun4DBall b) x = 2) ∧
    morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall ⊆
      morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ∧
    ¬ (morsePast (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ⊆
      morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall) ∧
    ¬ IsMorseReflective (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseOuterContinuous (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseApproximating (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseCausallyContinuous (𝓡∂ 4) (morseFun4DBall b) 2 := by
  have hb0 : 0 < b := by linarith
  have hmorse := isBoundaryFreeMorse_morseFun4DBall hb0.ne'
  have hpq := iplus_inclusion_flatClosedBall b
  obtain ⟨hrq, hrp⟩ := lem_IminusExclusion_flatClosedBall hb
  have hnot_sub : ¬ (morsePast (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ⊆
      morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall) :=
    fun hsub ↦ hrp (subset_closure (hsub hrq))
  have hpf : ∀ U ∈ 𝓝 pPointBall,
      ∃ p' ∈ U, p' ∈ morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall :=
    fun _ hU ↦ exists_mem_nhds_mem_morseFuture hmorse.contMDiff one_lt_two
      isInteriorPoint_pPointBall (mvfderiv_morseFun4DBall_pPointBall_ne_zero b) hU
  refine ⟨hmorse, fun x hx ↦ ?_, hpq, hnot_sub,
    not_isMorseReflective_of_witness hpq hrq hrp,
    not_isMorseOuterContinuous_of_witness hpq hrq hrp hpf,
    not_isMorseApproximating_of_witness hpq hrq hrp hpf,
    not_isMorseCausallyContinuous_of_witness hpq hrq hrp hpf⟩
  obtain rfl := eq_centerBall_of_mvfderiv_morseFun4DBall_eq_zero hb0.ne' hx
  exact ⟨rfl, manifoldMorseIndex_morseFun4DBall_zero hb0, morseCoindex_morseFun4DBall_zero hb0⟩

/-- `thm:main` on the compact connected smooth manifold with boundary `FlatClosedBall 3`. -/
theorem thm_main_flatClosedBall : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b > b₀,
    IsBoundaryFreeMorse (𝓡∂ 4) (morseFun4DBall b) ∧
    (∀ x : FlatClosedBall 3, mvfderiv (𝓡∂ 4) (morseFun4DBall b) x = 0 →
      x = centerBall ∧ manifoldMorseIndex (𝓡∂ 4) (morseFun4DBall b) x = 2 ∧
        morseCoindex (𝓡∂ 4) (morseFun4DBall b) x = 2) ∧
    morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall ⊆
      morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ∧
    ¬ (morsePast (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ⊆
      morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall) ∧
    ¬ IsMorseReflective (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseOuterContinuous (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseApproximating (𝓡∂ 4) (morseFun4DBall b) 2 ∧
    ¬ IsMorseCausallyContinuous (𝓡∂ 4) (morseFun4DBall b) 2 :=
  ⟨8, by norm_num, fun _ hb ↦ thm_main_flatClosedBall_of_ge_eight hb.le⟩

/-- `thm:B8` (`main.tex`, ll. 244--246) on `ℝ⁴` at `b = 8`. -/
theorem thm_B8 :
    IsBoundaryFreeMorse 𝓘(ℝ, E4) (morseFun4D 8) ∧
    (∀ z : E4, mvfderiv 𝓘(ℝ, E4) (morseFun4D 8) z = 0 →
      z = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E4) (morseFun4D 8) z = 2 ∧
        morseCoindex 𝓘(ℝ, E4) (morseFun4D 8) z = 2) ∧
    morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D ⊆
      morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 qPoint4D ∧
    ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 qPoint4D ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D) ∧
    ¬ IsMorseReflective 𝓘(ℝ, E4) (morseFun4D 8) 2 ∧
    ¬ IsMorseOuterContinuous 𝓘(ℝ, E4) (morseFun4D 8) 2 ∧
    ¬ IsMorseApproximating 𝓘(ℝ, E4) (morseFun4D 8) 2 ∧
    ¬ IsMorseCausallyContinuous 𝓘(ℝ, E4) (morseFun4D 8) 2 :=
  thm_main_of_ge_eight le_rfl

/-- `thm:B8` (`main.tex`, ll. 244--246) on the compact manifold with boundary `FlatClosedBall 3`. -/
theorem thm_B8_flatClosedBall :
    IsBoundaryFreeMorse (𝓡∂ 4) (morseFun4DBall 8) ∧
    (∀ x : FlatClosedBall 3, mvfderiv (𝓡∂ 4) (morseFun4DBall 8) x = 0 →
      x = centerBall ∧ manifoldMorseIndex (𝓡∂ 4) (morseFun4DBall 8) x = 2 ∧
        morseCoindex (𝓡∂ 4) (morseFun4DBall 8) x = 2) ∧
    morseFuture (𝓡∂ 4) (morseFun4DBall 8) 2 pPointBall ⊆
      morseFuture (𝓡∂ 4) (morseFun4DBall 8) 2 qPointBall ∧
    ¬ (morsePast (𝓡∂ 4) (morseFun4DBall 8) 2 qPointBall ⊆
      morsePast (𝓡∂ 4) (morseFun4DBall 8) 2 pPointBall) ∧
    ¬ IsMorseReflective (𝓡∂ 4) (morseFun4DBall 8) 2 ∧
    ¬ IsMorseOuterContinuous (𝓡∂ 4) (morseFun4DBall 8) 2 ∧
    ¬ IsMorseApproximating (𝓡∂ 4) (morseFun4DBall 8) 2 ∧
    ¬ IsMorseCausallyContinuous (𝓡∂ 4) (morseFun4DBall 8) 2 :=
  thm_main_flatClosedBall_of_ge_eight le_rfl

/-- **Refutation of the Borde--Sorkin conjecture** (`main.tex`, ll. 240--242): the compact
connected 4D Morse spacetime `(FlatClosedBall 3, morseFun4DBall 8, ζ = 2)` has unique critical
point `centerBall` of Morse index `2 ≠ 1` and coindex `2 ≠ 1`, yet fails causal continuity. -/
theorem cor_not_bordeSorkinConjecture : ¬ BordeSorkinConjecture.{0, 0} := by
  intro hBS
  rw [bordeSorkinConjecture_def.{0, 0}] at hBS
  obtain ⟨hmorse, hcrit, -, -, -, -, -, hnot_cc⟩ := thm_B8_flatClosedBall
  have hcc := (hBS 4 (EuclideanHalfSpace 4) (FlatClosedBall 3) (𝓡∂ 4)
    (morseFun4DBall 8) 2 hmorse one_lt_two).2 fun x hx ↦ by
      obtain ⟨_, hi, hco⟩ := hcrit x hx; exact ⟨by omega, by omega⟩
  exact hnot_cc hcc

end MainTheorems

/-! ### 3. Gradient Flow, Appendix Geodesics, and Global `b ≥ 8` Past Overlap (`sec:appendix`) -/

section GradientFlowAndAppendix

/-- Positive gradient flow `φ^t_{∇f}(z) = (e^{-t} z₀, e^{-b t} z₁, e^t z₂, e^t z₃)` of
`morseFun4D b` (`sec:appendix`, `main.tex`, l. 1078). -/
def gradFlow4D (b t : ℝ) (z : E4) : E4 :=
  !₂[Real.exp (-t) * z 0, Real.exp (-b * t) * z 1, Real.exp t * z 2, Real.exp t * z 3]

theorem gradFlow4D_def (b t : ℝ) (z : E4) : gradFlow4D b t z =
    !₂[Real.exp (-t) * z 0, Real.exp (-b * t) * z 1, Real.exp t * z 2, Real.exp t * z 3] := rfl

@[simp] theorem gradFlow4D_zero (b : ℝ) (z : E4) : gradFlow4D b 0 z = z := by
  ext i; fin_cases i <;> simp [gradFlow4D]

theorem gradFlow4D_ne_zero {b : ℝ} (t : ℝ) {z : E4} (hz : z ≠ 0) : gradFlow4D b t z ≠ 0 := by
  intro h0; apply hz; ext i; have hi := congrArg (fun u : E4 ↦ u i) h0
  fin_cases i <;>
    simpa [gradFlow4D, Real.exp_ne_zero] using hi

theorem contDiff_gradFlow4D (b : ℝ) (z : E4) {k : ℕ∞ω} :
    ContDiff ℝ k (fun t ↦ gradFlow4D b t z) := by
  simp only [gradFlow4D_def, e4_eq_sum_single]
  exact (((((contDiff_id.neg.exp).mul contDiff_const).smul contDiff_const).add
    (((contDiff_const.mul contDiff_id).exp.mul contDiff_const).smul contDiff_const)).add
    (((contDiff_id.exp).mul contDiff_const).smul contDiff_const)).add
    (((contDiff_id.exp).mul contDiff_const).smul contDiff_const)

theorem hasDerivAt_gradFlow4D (b t : ℝ) (z : E4) :
    HasDerivAt (fun r ↦ gradFlow4D b r z)
      !₂[-(gradFlow4D b t z 0), -b * gradFlow4D b t z 1,
        gradFlow4D b t z 2, gradFlow4D b t z 3] t := by
  have h0 : HasDerivAt (fun r ↦ Real.exp (-r) * z 0) (-(Real.exp (-t) * z 0)) t :=
    (((hasDerivAt_neg t).exp.mul_const (z 0)).congr_deriv (by ring))
  have h1 : HasDerivAt (fun r ↦ Real.exp (-b * r) * z 1) (-b * (Real.exp (-b * t) * z 1)) t :=
    (((((hasDerivAt_id t).const_mul (-b)).exp).mul_const (z 1)).congr_deriv
      (by simp only [id_eq]; ring))
  have h2 : HasDerivAt (fun r ↦ Real.exp r * z 2) (Real.exp t * z 2) t :=
    ((Real.hasDerivAt_exp t).mul_const (z 2)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun r ↦ Real.exp r * z 3) (Real.exp t * z 3) t :=
    ((Real.hasDerivAt_exp t).mul_const (z 3)).congr_deriv (by ring)
  refine (hasDerivAt_e4 h0 h1 h2 h3).congr_deriv ?_
  ext i; fin_cases i <;> simp [gradFlow4D]

theorem curveVelocity_gradFlow4D (b t : ℝ) (z : E4) :
    curveVelocity 𝓘(ℝ, E4) (fun r ↦ gradFlow4D b r z) t =
      mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z) := by
  rw [curveVelocity_eq_deriv, (hasDerivAt_gradFlow4D b t z).deriv, mgradient_morseFun4D]

theorem isMorseFutureArcOn_gradFlow4D {b ζ t₀ t₁ : ℝ} (hb : b ≠ 0) (hζ : 1 < ζ) {z : E4}
    (hz : z ≠ 0) (ht : t₀ < t₁) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) ζ (fun t ↦ gradFlow4D b t z) t₀ t₁ := by
  refine IsMorseFutureArcOn.of_contMDiffOn ht
    (contDiff_gradFlow4D b z (k := ∞)).contMDiff.contMDiffOn fun t ht_cc ↦ ?_
  rw [curveVelocityWithin_eq_derivWithin,
    (hasDerivAt_gradFlow4D b t z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t ht_cc),
    show (!₂[-(gradFlow4D b t z 0), -b * gradFlow4D b t z 1,
        gradFlow4D b t z 2, gradFlow4D b t z 3] : E4) =
      mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z) by rw [mgradient_morseFun4D]]
  refine isMorseFutureTimelikeVector_mgradient hζ fun h0 ↦ ?_
  exact gradFlow4D_ne_zero t hz (eq_zero_of_mvfderiv_morseFun4D_eq_zero hb h0)

/-- Strengthened counterexample to `I⁻(q) ∩ I⁻(p) = ∅` (`main.tex`, l. 748) for all `b ≥ 8`. -/
theorem erratum_morsePast_q_inter_morsePast_p_nonempty_of_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    ((morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D) ∩
      (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D)).Nonempty := by
  have hb0 : 0 < b := by linarith only [hb]
  have hs_lo : (1414 : ℝ) / 1000 < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs_hi : Real.sqrt 2 < (1415 : ℝ) / 1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let pEps : E4 := !₂[-(Real.sqrt 2 - 1) - 1 / 10, 1 / (10 * b), 9 / 10, 0]
  let qEps : E4 := !₂[Real.sqrt 2 + 1 + 1 / 10, 1 / (10 * b), 9 / 10, 0]
  let X : ℝ := Real.exp b / (10 * b)
  let r₀ : E4 := !₂[0, 2 * X, 0, 0]
  have he1_lo : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (28 / 10 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he8 : (27 / 10 : ℝ) ^ 8 < Real.exp 8 := by
    rw [show Real.exp 8 = (Real.exp 1) ^ 8 by
      rw [← Real.exp_nat_mul]; simp]
    exact pow_lt_pow_left₀ he1_lo (by norm_num) (by decide)
  have heb : (b - 7) * Real.exp 8 ≤ Real.exp b := by
    have h1 := Real.add_one_le_exp (b - 8)
    have h2 : Real.exp b = Real.exp 8 * Real.exp (b - 8) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]; nlinarith only [Real.exp_pos 8, h1]
  have hX_lo : 35 ≤ X := by
    have he8_num : (2800 : ℝ) < Real.exp 8 := lt_trans (by norm_num) he8
    have h1 : 350 ≤ (b - 7) * Real.exp 8 / b := by
      rw [le_div_iff₀ hb0]
      have h350 : 350 * b ≤ 2800 * (b - 7) := by linarith only [hb]
      have hmul : 2800 * (b - 7) ≤ (b - 7) * Real.exp 8 := by
        nlinarith only [hb, he8_num]
      linarith only [h350, hmul]
    dsimp only [X]; rw [le_div_iff₀ (by positivity)]
    have : 35 * (10 * b) = 350 * b := by ring
    rw [this]; rw [le_div_iff₀ hb0] at h1; linarith only [h1, heb]
  have hp_last : pPoint4D ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 pEps := by
    let e := 1 / b
    have he_pos : 0 < e := div_pos one_pos hb0
    have he_le : e ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hb
    have hbe : -b * (1 / (10 * b)) = -(1 / 10) := by field_simp [hb0.ne']
    have hin : 1 / (10 * b) = e / 10 := by dsimp only [e]; ring
    simpa using morseFuture_of_isMorseFutureArcOn <|
      isMorseFutureArcOn_segment pEps pPoint4D
        (by simp only [inner_e4, gradVec4D, pEps, pPoint4D_def, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]; nlinarith only [hs_lo, hs_hi, hs2, he_pos])
        (by simp only [inner_e4, gradVec4D, pEps, pPoint4D_def, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            nlinarith only [hs_lo, hs2])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, pEps, pPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            nlinarith only [hs_lo, hs_hi, hs2, he_pos, he2])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, pEps, pPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hin]
            have h42 : (0 : ℝ) < 4 - 2 * Real.sqrt 2 := by linarith only [hs_hi]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            have hbound : (4 - 2 * Real.sqrt 2) * (e ^ 2 / 100) < (4 * Real.sqrt 2 - 4) / 100 := by
              nlinarith only [hs_lo, h42, he2]
            nlinarith only [hs_lo, hs_hi, hs2, hbound])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, pEps, pPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]
            have h19 : (0 : ℝ) < 19 / 5 - 19 / 10 * Real.sqrt 2 := by linarith only [hs_hi]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            have hbound : (19 / 5 - 19 / 10 * Real.sqrt 2) * (e ^ 2 / 100) <
                (19 / 5 * Real.sqrt 2 - 18 / 5) / 100 := by
              nlinarith only [hs_lo, h19, he2]
            nlinarith only [hs_lo, hs_hi, hs2, he_pos, hbound])
  have hq_last : qPoint4D ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 qEps := by
    let e := 1 / b
    have he_pos : 0 < e := div_pos one_pos hb0
    have he_le : e ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hb
    have hbe : -b * (1 / (10 * b)) = -(1 / 10) := by field_simp [hb0.ne']
    have hin : 1 / (10 * b) = e / 10 := by dsimp only [e]; ring
    simpa using morseFuture_of_isMorseFutureArcOn <|
      isMorseFutureArcOn_segment qEps qPoint4D
        (by simp only [inner_e4, gradVec4D, qEps, qPoint4D_def, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]; nlinarith only [hs_lo, hs2, he_pos])
        (by simp only [inner_e4, gradVec4D, qEps, qPoint4D_def, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            nlinarith only [hs_lo, hs2])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, qEps, qPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            nlinarith only [hs_lo, hs_hi, hs2, he_pos, he2])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, qEps, qPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hin]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            nlinarith only [hs_lo, hs_hi, hs2, he2])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, qEps, qPoint4D_def, PiLp.sub_apply,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hbe, hin]
            have he2 : e ^ 2 ≤ 1 / 64 := by nlinarith only [he_pos, he_le]
            have hbound : (4 + 21 / 10 * Real.sqrt 2) * (e ^ 2 / 100) < 1 / 25 := by
              nlinarith only [hs_hi, he2]
            nlinarith only [hs_lo, hs_hi, hs2, he_pos, hbound])
  have hp_flow : pEps ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 (gradFlow4D b (-1) pEps) := by
    have hp_nz : pEps ≠ 0 := fun h ↦ by
      have h2 := congrArg (fun w : E4 ↦ w 2) h; simp [pEps] at h2
    have hm := morseFuture_of_isMorseFutureArcOn
      (isMorseFutureArcOn_gradFlow4D hb0.ne' one_lt_two hp_nz (by norm_num : (-1 : ℝ) < 0))
    simpa only [gradFlow4D_zero] using hm
  have hq_flow : qEps ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 (gradFlow4D b (-1) qEps) := by
    have hq_nz : qEps ≠ 0 := fun h ↦ by
      have h2 := congrArg (fun w : E4 ↦ w 2) h; simp [qEps] at h2
    have hm := morseFuture_of_isMorseFutureArcOn
      (isMorseFutureArcOn_gradFlow4D hb0.ne' one_lt_two hq_nz (by norm_num : (-1 : ℝ) < 0))
    simpa only [gradFlow4D_zero] using hm
  have hr_step : ∀ (x₁ y₁ : ℝ), |x₁| ≤ 8 → 0 ≤ y₁ → y₁ ≤ 1 →
      !₂[x₁, X, y₁, 0] ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 r₀ := fun x₁ y₁ hx1 hy0 hy1 ↦ by
    have hx1_sq : x₁ ^ 2 ≤ 64 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg x₁) hx1 2
      rw [sq_abs] at hsq
      norm_num at hsq
      exact hsq
    have hy1_sq : y₁ ^ 2 ≤ 1 := by nlinarith only [hy0, hy1]
    have hX2 : 1225 ≤ X ^ 2 := by nlinarith only [hX_lo]
    have h_diff : 1160 ≤ X ^ 2 - x₁ ^ 2 - y₁ ^ 2 := by linarith only [hX2, hx1_sq, hy1_sq]
    simpa using morseFuture_of_isMorseFutureArcOn <|
      isMorseFutureArcOn_segment r₀ !₂[x₁, X, y₁, 0]
        (by simp only [inner_e4, gradVec4D, r₀, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h_eq : -0 * (x₁ - 0) + -b * (2 * X) * (X - 2 * X) + 0 * (y₁ - 0) +
                0 * (0 - 0) = 2 * b * X ^ 2 := by ring
            have hX_pos : 0 < X := by linarith only [hX_lo]
            rw [h_eq]; positivity)
        (by simp only [inner_e4, gradVec4D, r₀, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h_eq : -x₁ * (x₁ - 0) + -b * X * (X - 2 * X) + y₁ * (y₁ - 0) + 0 * (0 - 0) =
                b * X ^ 2 - x₁ ^ 2 + y₁ ^ 2 := by ring
            have hbX : X ^ 2 ≤ b * X ^ 2 := by nlinarith only [hb, hX2]
            linarith only [h_eq, hbX, h_diff, sq_nonneg y₁])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, r₀, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h_q1 : 2 * (-b * (2 * X) * (-X)) ^ 2 -
                (b ^ 2 * (2 * X) ^ 2) * (x₁ ^ 2 + (-X) ^ 2 + y₁ ^ 2) =
                4 * b ^ 2 * X ^ 2 * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) := by ring
            have h_q1_pos : 0 < 4 * b ^ 2 * X ^ 2 * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) := by positivity
            linarith only [h_q1, h_q1_pos])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, r₀, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h_id2 : 2 * (-(x₁ * x₁) - b * X * (-X) + y₁ * y₁) ^ 2 -
                (x₁ ^ 2 + b ^ 2 * X ^ 2 + y₁ ^ 2) * (x₁ ^ 2 + X ^ 2 + y₁ ^ 2) =
                X ^ 2 * (b ^ 2 * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 4 * b * (y₁ ^ 2 - x₁ ^ 2) -
                  (x₁ ^ 2 + y₁ ^ 2)) + (x₁ ^ 2 - y₁ ^ 2) ^ 2 - 4 * x₁ ^ 2 * y₁ ^ 2 := by ring
            have hb_diff : 9280 ≤ b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) := by nlinarith only [hb, h_diff]
            have h1_in : 9024 ≤ b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 4 * (y₁ ^ 2 - x₁ ^ 2) := by
              linarith only [hb_diff, hx1_sq, sq_nonneg y₁]
            have h1 : 70000 ≤ b ^ 2 * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 4 * b * (y₁ ^ 2 - x₁ ^ 2) -
                (x₁ ^ 2 + y₁ ^ 2) := by
              have hbp : 72192 ≤ b * (b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 4 * (y₁ ^ 2 - x₁ ^ 2)) := by
                nlinarith only [hb, h1_in]
              linarith only [hbp, hx1_sq, hy1_sq]
            have h_xy : 4 * x₁ ^ 2 * y₁ ^ 2 ≤ 256 := by nlinarith only [hx1_sq, hy1_sq]
            have h_q2_pos : 0 < X ^ 2 * (b ^ 2 * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) +
                4 * b * (y₁ ^ 2 - x₁ ^ 2) - (x₁ ^ 2 + y₁ ^ 2)) +
                (x₁ ^ 2 - y₁ ^ 2) ^ 2 - 4 * x₁ ^ 2 * y₁ ^ 2 := by
              nlinarith only [hX2, h1, h_xy, sq_nonneg (x₁ ^ 2 - y₁ ^ 2)]
            linarith only [h_id2, h_q2_pos])
        (by simp only [norm_sq_e4, inner_e4, gradVec4D, r₀, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h_idm : 2 * (-0 * (x₁ - 0) + -b * (2 * X) * (X - 2 * X) + 0 * (y₁ - 0) +
                  0 * (0 - 0)) * (-x₁ * (x₁ - 0) + -b * X * (X - 2 * X) + y₁ * (y₁ - 0) +
                  0 * (0 - 0)) - (-0 * -x₁ + -b * (2 * X) * (-b * X) + 0 * y₁ + 0 * 0) *
                  ((x₁ - 0) ^ 2 + (X - 2 * X) ^ 2 + (y₁ - 0) ^ 2 + (0 - 0) ^ 2) =
                2 * b * X ^ 2 * (b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 2 * (y₁ ^ 2 - x₁ ^ 2)) := by ring
            have hb_diff : 9280 ≤ b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) := by nlinarith only [hb, h_diff]
            have h_in : 0 < b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) + 2 * (y₁ ^ 2 - x₁ ^ 2) := by
              linarith only [hb_diff, hx1_sq, sq_nonneg y₁]
            have h2bX2 : 0 < 2 * b * X ^ 2 := by nlinarith only [hb0, hX2]
            have h_qm_pos : 0 < 2 * b * X ^ 2 * (b * (X ^ 2 - x₁ ^ 2 - y₁ ^ 2) +
                2 * (y₁ ^ 2 - x₁ ^ 2)) := mul_pos h2bX2 h_in
            linarith only [h_idm, h_qm_pos])
  have hp_m1_eq : gradFlow4D b (-1) pEps = !₂[Real.exp 1 * (-(Real.sqrt 2 - 1) - 1 / 10),
      X, Real.exp (-1) * (9 / 10), 0] := by
    ext i; fin_cases i <;>
      simp [gradFlow4D, pEps, X, mul_comm, mul_assoc]
    ring
  have hq_m1_eq : gradFlow4D b (-1) qEps = !₂[Real.exp 1 * (Real.sqrt 2 + 1 + 1 / 10),
      X, Real.exp (-1) * (9 / 10), 0] := by
    ext i; fin_cases i <;>
      simp [gradFlow4D, qEps, X, mul_comm, mul_assoc]
    ring
  have he_m1_pos : 0 ≤ Real.exp (-1) * (9 / 10) := by positivity
  have he_m1_le : Real.exp (-1) * (9 / 10) ≤ 1 := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  have hp_r0 : gradFlow4D b (-1) pEps ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 r₀ := by
    rw [hp_m1_eq]
    refine hr_step _ _ ?_ he_m1_pos he_m1_le
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_neg (by linarith)]
    nlinarith
  have hq_r0 : gradFlow4D b (-1) qEps ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 r₀ := by
    rw [hq_m1_eq]
    refine hr_step _ _ ?_ he_m1_pos he_m1_le
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_pos (by linarith)]
    nlinarith
  refine ⟨r₀, ?_, ?_⟩
  · rw [mem_morsePast_iff_mem_morseFuture]
    exact mem_morseFuture_trans hq_r0 (mem_morseFuture_trans hq_flow hq_last)
  · rw [mem_morsePast_iff_mem_morseFuture]
    exact mem_morseFuture_trans hp_r0 (mem_morseFuture_trans hp_flow hp_last)

section AppendixLengthMax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Equality characterization (`sec:appendix`, `main.tex`, l. 1093): along a Morse future-timelike
arc `γ` (`1 < ζ`), `morseArcLength I f ζ γ a b = √(ζ - 1) * (f (γ b) - f (γ a))` holds if and
only if `curveVelocity I γ t` is a nonnegative multiple of `mgradient I f (γ t)` almost everywhere
on `Ioc a b`. -/
theorem morseArcLength_eq_iff_ae_eq_smul_mgradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ} (harc : IsMorseFutureArcOn I f ζ γ a b) :
    morseArcLength I f ζ γ a b = Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) ↔
      ∀ᵐ t ∂(volume.restrict (Ioc a b)),
        ∃ c : ℝ, 0 ≤ c ∧ curveVelocity I γ t = c • mgradient I f (γ t) := by
  refine ⟨fun heq ↦ ?_, fun hgrad ↦
    morseArcLength_eq_of_isMorseFutureTimelikePieceOn hf hζ (.of_arc harc) hgrad⟩
  let g' : ℝ → ℝ := fun t ↦ mvfderiv I f (γ t) (curveVelocity I γ t)
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
    (curveVelocity I γ t) (curveVelocity I γ t))
  have hcont_fg : ContinuousOn (f ∘ γ) (Icc a b) :=
    hf.continuous.comp_continuousOn harc.continuousOn
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (f ∘ γ) (g' t) t := fun t ht ↦ by
    have hγ_md := (harc.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
      (by simp)
    exact hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity hγ_md)
  have hg'_nonneg : ∀ t ∈ Ioo a b, 0 ≤ g' t := fun t ht ↦
    ((isMorseFutureTimelikeVector_iff f ζ (γ t) (curveVelocity I γ t)).1 (harc.vel_Ioo ht)).2.le
  have hg'_int : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le harc.lt.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont_fg hderiv hg'_nonneg)
  have hφ_int : IntervalIntegrable φ volume a b :=
    intervalIntegrable_morseArcLength_of_isMorseFutureArcOn hf hζ harc
  have hdiff_int : IntervalIntegrable (fun t ↦ Real.sqrt (ζ - 1) * g' t - φ t) volume a b :=
    (hg'_int.const_mul _).sub hφ_int
  have hdiff_zero : ∫ t in a..b, (Real.sqrt (ζ - 1) * g' t - φ t) = 0 := by
    rw [intervalIntegral.integral_sub (hg'_int.const_mul _) hφ_int,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le harc.lt.le hcont_fg hderiv hg'_int,
      ← morseArcLength_def, heq]
    dsimp only [Function.comp_apply]
    exact sub_self _
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t ↦ Real.sqrt (ζ - 1) * g' t - φ t := by
    change ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 ≤ Real.sqrt (ζ - 1) * g' t - φ t
    rw [← ae_restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      sub_nonneg.2 (sqrt_neg_morseLorentzianBilin_le hζ (hg'_nonneg t ht))
  have hae_zero : (fun t ↦ Real.sqrt (ζ - 1) * g' t - φ t) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae harc.lt.le hdiff_nn
      hdiff_int).1 hdiff_zero
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
    rw [← ae_restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae_zero, hae_Ioo] with t htz ht_oo
  have htv := harc.vel_Ioo ht_oo
  have htv' := (isMorseFutureTimelikeVector_iff f ζ (γ t) (curveVelocity I γ t)).1 htv
  have hgnz : ‖mgradient I f (γ t)‖ ≠ 0 := norm_ne_zero_iff.mpr htv.mgradient_ne_zero
  have hpos_g' : 0 < g' t := htv'.2
  have hφ_eq : φ t = Real.sqrt (ζ - 1) * g' t := by
    have : Real.sqrt (ζ - 1) * g' t - φ t = 0 := htz
    linarith
  have hsq_eq : φ t ^ 2 = (Real.sqrt (ζ - 1) * g' t) ^ 2 := by rw [hφ_eq]
  have hneg_bil : 0 ≤ -morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t) := by linarith [htv'.1]
  rw [show φ t ^ 2 = -morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t) from Real.sq_sqrt hneg_bil,
    mul_pow, Real.sq_sqrt (sub_pos.mpr hζ).le,
    morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq, inner_mgradient] at hsq_eq
  have hcs_eq : ‖mgradient I f (γ t)‖ ^ 2 * ‖curveVelocity I γ t‖ ^ 2 = g' t ^ 2 := by
    dsimp only [g'] at hsq_eq ⊢; linarith
  set gvec := mgradient I f (γ t)
  set vvec := curveVelocity I γ t
  have hnorm_zero : ‖‖gvec‖ ^ 2 • vvec - g' t • gvec‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hpos_g'.le, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, inner_mgradient]
    dsimp only [g', vvec]
    linear_combination ‖gvec‖ ^ 2 * hcs_eq
  have hvec_eq : ‖gvec‖ ^ 2 • vvec = g' t • gvec :=
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_zero))
  refine ⟨g' t / ‖gvec‖ ^ 2, div_nonneg hpos_g'.le (sq_nonneg _), ?_⟩
  rw [div_eq_mul_inv, mul_comm (g' t), mul_smul, ← hvec_eq, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hgnz), one_smul]

end AppendixLengthMax

/-- Appendix Proposition, length-maximization (`sec:appendix`, `main.tex`, ll. 1081--1094):
`gradFlow4D b · z` (`b ≠ 0`, `z ≠ 0`, `1 < ζ`, `t₀ < t₁`) achieves `√(ζ - 1) (f₁ - f₀)` and
maximizes `morseArcLength` over piecewise future-timelike curves connecting those level sets. -/
theorem prop_morseArcLength_gradFlow4D_eq_max {b ζ t₀ t₁ : ℝ} (hb : b ≠ 0) (hζ : 1 < ζ)
    {z : E4} (hz : z ≠ 0) (ht : t₀ < t₁) :
    morseArcLength 𝓘(ℝ, E4) (morseFun4D b) ζ (fun t ↦ gradFlow4D b t z) t₀ t₁ =
      Real.sqrt (ζ - 1) *
        (morseFun4D b (gradFlow4D b t₁ z) - morseFun4D b (gradFlow4D b t₀ z)) ∧
    ∀ {γ : ℝ → E4} {a c : ℝ},
      IsMorseFutureTimelikePieceOn 𝓘(ℝ, E4) (morseFun4D b) ζ γ a c →
      morseFun4D b (γ a) = morseFun4D b (gradFlow4D b t₀ z) →
      morseFun4D b (γ c) = morseFun4D b (gradFlow4D b t₁ z) →
      morseArcLength 𝓘(ℝ, E4) (morseFun4D b) ζ γ a c ≤
        morseArcLength 𝓘(ℝ, E4) (morseFun4D b) ζ (fun t ↦ gradFlow4D b t z) t₀ t₁ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 4) (n := ∞) (F := E4) (V := fun x : E4 ↦ TangentSpace (𝓡 4) x)
  have hlen : morseArcLength 𝓘(ℝ, E4) (morseFun4D b) ζ (fun t ↦ gradFlow4D b t z) t₀ t₁ =
      Real.sqrt (ζ - 1) *
        (morseFun4D b (gradFlow4D b t₁ z) - morseFun4D b (gradFlow4D b t₀ z)) := by
    refine morseArcLength_eq_of_curveVelocity_eq_smul_mgradient (contDiff_morseFun4D b).contMDiff
      hζ (isMorseFutureArcOn_gradFlow4D hb hζ hz ht) fun t _ ↦ ⟨1, zero_le_one, ?_⟩
    rw [one_smul, curveVelocity_gradFlow4D]
  refine ⟨hlen, fun {γ a c} hpiece ha hc ↦ ?_⟩
  rw [hlen, ← ha, ← hc]
  exact morseArcLength_le_of_isMorseFutureTimelikePieceOn
    (contDiff_morseFun4D b).contMDiff hζ hpiece

/-- Appendix Proposition, geodesicity (`sec:appendix`, `main.tex`, ll. 1081--1094): every
`gradFlow4D b · z` (`b ≠ 0`, `z ≠ 0`) on `(t₀, t₁)` admits a `C^∞` strictly increasing
reparametrization onto `(f₀, f₁)` that is a timelike pseudo-geodesic of `morseRegLorentzMetric`
with constant metric pairing `1 - ζ`. -/
theorem prop_gradFlow4D_reparam_geodesic {b ζ t₀ t₁ : ℝ} (hb : b ≠ 0) (hζ : 1 < ζ)
    {z : E4} (hz : z ≠ 0) (ht : t₀ < t₁) :
    let hf : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (morseFun4D b) := (contDiff_morseFun4D b).contMDiff
    let f₀ := morseFun4D b (gradFlow4D b t₀ z)
    let f₁ := morseFun4D b (gradFlow4D b t₁ z)
    ∃ (τ : ℝ → ℝ) (δ : ℝ → MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf),
      f₀ < f₁ ∧ StrictMonoOn τ (Ioo f₀ f₁) ∧ ContDiffOn ℝ ∞ τ (Ioo f₀ f₁) ∧
      τ '' Ioo f₀ f₁ = Ioo t₀ t₁ ∧ (∀ s ∈ Ioo f₀ f₁, (δ s : E4) = gradFlow4D b (τ s) z) ∧
      (morseRegLorentzMetric 𝓘(ℝ, E4) (morseFun4D b) (hf := hf) ζ hζ).IsPseudoGeodesicCurveOn
        δ (Ioo f₀ f₁) ∧
      ∀ s ∈ Ioo f₀ f₁, morseRegLorentzMetric 𝓘(ℝ, E4) (morseFun4D b) (hf := hf) ζ hζ (δ s)
        (curveVelocityWithin 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s)
        (curveVelocityWithin 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s) = 1 - ζ := by
  intro hf f₀ f₁
  let h : ℝ → ℝ := fun t ↦ morseFun4D b (gradFlow4D b t z)
  let h' : ℝ → ℝ := fun t ↦ ‖mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z)‖ ^ 2
  have hh_cd : ContDiff ℝ ∞ h :=
    (contDiff_morseFun4D b (k := ∞)).comp (contDiff_gradFlow4D b z (k := ∞))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hf_diff : HasFDerivAt (morseFun4D b)
        (mvfderiv 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z) : E4 →L[ℝ] ℝ)
        (gradFlow4D b t z) := by
      rw [mvfderiv_eq_fderiv]
      exact ((contDiff_morseFun4D b (k := 1)).differentiable one_ne_zero _).hasFDerivAt
    have hd := hf_diff.comp_hasDerivAt t (hasDerivAt_gradFlow4D b t z)
    refine hd.congr_deriv ?_
    change mvfderiv 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z)
        ((NormedSpace.fromTangentSpace (gradFlow4D b t z)).symm
          (gradVec4D b (gradFlow4D b t z))) = h' t
    rw [show (NormedSpace.fromTangentSpace (gradFlow4D b t z)).symm
        (gradVec4D b (gradFlow4D b t z)) =
        mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b t z) by
      rw [mgradient_morseFun4D]; rfl, ← inner_mgradient, real_inner_self_eq_norm_sq]
  have hh'_pos : ∀ t : ℝ, 0 < h' t := fun t ↦ by
    refine sq_pos_of_pos (norm_pos_iff.mpr (mt mgradient_eq_zero_iff.1 ?_))
    exact fun h0 ↦ gradFlow4D_ne_zero t hz (eq_zero_of_mvfderiv_morseFun4D_eq_zero hb h0)
  have hh_smono : StrictMono h :=
    strictMono_of_deriv_pos fun t ↦ (hh_deriv t).deriv ▸ hh'_pos t
  have hf₀₁ : f₀ < f₁ := hh_smono ht
  let τ : ℝ → ℝ := Function.invFun h
  have hτ_inv : ∀ t : ℝ, τ (h t) = t := Function.leftInverse_invFun hh_smono.injective
  have hτ_bij : ∀ s ∈ Ioo f₀ f₁, ∃ t ∈ Ioo t₀ t₁, h t = s := fun s hs ↦
    intermediate_value_Ioo ht.le hh_cd.continuous.continuousOn hs
  have h_tau : ∀ s ∈ Ioo f₀ f₁, h (τ s) = s ∧ τ s ∈ Ioo t₀ t₁ := fun s hs ↦ by
    obtain ⟨t, ht_oo, hts⟩ := hτ_bij s hs
    have : τ s = t := by rw [← hts, hτ_inv]
    rw [this]; exact ⟨hts, ht_oo⟩
  have hτ_smono : StrictMonoOn τ (Ioo f₀ f₁) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    by_contra hle; rw [not_lt] at hle
    have := hh_smono.monotone hle
    rw [(h_tau s₁ hs₁).1, (h_tau s₂ hs₂).1] at this; linarith
  have hτ_img : τ '' Ioo f₀ f₁ = Ioo t₀ t₁ := by
    ext t; refine ⟨?_, fun ht_oo ↦ ⟨h t, ⟨hh_smono ht_oo.1, hh_smono ht_oo.2⟩, hτ_inv t⟩⟩
    rintro ⟨s, hs, rfl⟩; exact (h_tau s hs).2
  have hτ_at : ∀ s ∈ Ioo f₀ f₁, ContDiffAt ℝ ∞ τ s ∧ HasDerivAt τ (h' (τ s))⁻¹ s := fun s hs ↦ by
    set t := τ s
    have hts : h t = s := (h_tau s hs).1
    have hd_pos : h' t ≠ 0 := (hh'_pos t).ne'
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ h' t * x
        invFun := fun x ↦ x / h' t
        left_inv := fun x ↦ by field_simp [hd_pos]
        right_inv := fun x ↦ by field_simp [hd_pos]
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun c x ↦ by simp; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_id.div_const _ }
    have hfa : HasFDerivAt h (e : ℝ →L[ℝ] ℝ) t :=
      (hh_deriv t).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun c ↦ by simp [e, mul_comm])
    have hsc := hh_cd.contDiffAt (x := t)
    let hsf := hsc.hasStrictFDerivAt hfa (by simp)
    let g := hsc.localInverse hfa (by simp)
    have hloc_cd := hsc.to_localInverse hfa (by simp)
    have hloc_dr : HasStrictFDerivAt g (e.symm : ℝ →L[ℝ] ℝ) (h t) := hsf.to_localInverse
    have hev := hsf.eventually_right_inverse
    rw [hts] at hloc_cd hloc_dr
    have heq_nhds : g =ᶠ[𝓝 s] τ :=
      (hts ▸ hev).mono fun r hr ↦ (hτ_inv (g r)).symm.trans (congrArg τ hr)
    have hτ_cd := hloc_cd.congr_of_eventuallyEq heq_nhds.symm
    have hτ_dr : HasDerivAt τ (h' t)⁻¹ s := by
      have hdr := (hloc_dr.congr_of_eventuallyEq heq_nhds).hasFDerivAt.hasDerivAt
      refine hdr.congr_deriv ?_
      exact (ContinuousLinearEquiv.symm_apply_eq e).2
        (by change (1 : ℝ) = h' t * (h' t)⁻¹; exact (mul_inv_cancel₀ hd_pos).symm)
    exact ⟨hτ_cd, hτ_dr⟩
  have hτ_cd : ContDiffOn ℝ ∞ τ (Ioo f₀ f₁) := fun s hs ↦ (hτ_at s hs).1.contDiffWithinAt
  have h_reg : ∀ t : ℝ, gradFlow4D b t z ∈ MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf :=
    fun t ↦ by
      rw [mem_morseRegularLocus_iff]
      exact ⟨BoundarylessManifold.isInteriorPoint,
        fun h0 ↦ gradFlow4D_ne_zero t hz (eq_zero_of_mvfderiv_morseFun4D_eq_zero hb h0)⟩
  let δ : ℝ → MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf := fun s ↦
    ⟨gradFlow4D b (τ s) z, h_reg (τ s)⟩
  have hδ_val : ∀ s, (δ s : E4) = gradFlow4D b (τ s) z := fun _ ↦ rfl
  have hδ_cd_amb : ContDiffOn ℝ ∞ (fun s ↦ (δ s : E4)) (Ioo f₀ f₁) :=
    (contDiff_gradFlow4D b z (k := ∞)).comp_contDiffOn hτ_cd
  have hδ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) 2 δ (Ioo f₀ f₁) := fun s hs ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff δ (Ioo f₀ f₁) s).1
      ((hδ_cd_amb.of_le (by simp)).contMDiffOn s hs)
  have hδ_vel : ∀ s ∈ Ioo f₀ f₁, curveVelocityWithin 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s =
      morseUnitGradField (M := MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf) 𝓘(ℝ, E4)
        (morseFun4D b ∘ Subtype.val) (δ s) := fun s hs ↦ by
    have hdr : HasDerivAt (Subtype.val ∘ δ)
        ((h' (τ s))⁻¹ • !₂[-(gradFlow4D b (τ s) z 0), -b * gradFlow4D b (τ s) z 1,
          gradFlow4D b (τ s) z 2, gradFlow4D b (τ s) z 3]) s :=
      (hasDerivAt_gradFlow4D b (τ s) z).scomp s (hτ_at s hs).2
    have hvel_val : curveVelocityWithin 𝓘(ℝ, E4) (Subtype.val ∘ δ) (Ioo f₀ f₁) s =
        (h' (τ s))⁻¹ • mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b (τ s) z) := by
      rw [curveVelocityWithin_eq_derivWithin,
        hdr.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn s hs), mgradient_morseFun4D]
      rfl
    have hsub_md : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4)
        (Subtype.val : MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf → E4) (δ s) :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have hδ_md : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s :=
      (hδ_cd s hs).mdifferentiableWithinAt (by norm_num)
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s)).injective
    have hmap : curveVelocityWithin 𝓘(ℝ, E4) (Subtype.val ∘ δ) (Ioo f₀ f₁) s =
        mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) Subtype.val (δ s)
          (curveVelocityWithin 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s) :=
      curveVelocityWithin_map hsub_md (isOpen_Ioo.uniqueDiffWithinAt hs) hδ_md
    change tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s)
        (curveVelocityWithin 𝓘(ℝ, E4) δ (Ioo f₀ f₁) s) = _
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmap
    rw [← hmap, hvel_val]
    have hgm : tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s)
        (mgradient 𝓘(ℝ, E4) (morseFun4D b ∘ Subtype.val) (δ s)) =
        mgradient 𝓘(ℝ, E4) (morseFun4D b) (gradFlow4D b (τ s) z) := by
      apply ext_inner_right ℝ; intro u
      have hinner_eq : ∀ a b : TangentSpace 𝓘(ℝ, E4) (δ s),
          inner ℝ (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s) a)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s) b) = inner ℝ a b := fun a b ↦
        (inner_tangentSpace_open (I := 𝓘(ℝ, E4)) (MorseRegularLocus _ _ _) (δ s) a b).symm
      rw [← ContinuousLinearEquiv.apply_symm_apply
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) (δ s)) u,
        hinner_eq, inner_mgradient, inner_mgradient, mvfderiv_apply_eq_mfderiv_apply,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp (δ s)
          ((contDiff_morseFun4D b (k := 1)).differentiable one_ne_zero _).mdifferentiableAt
          hsub_md,
        ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    have hgrad_norm : ‖mgradient 𝓘(ℝ, E4) (morseFun4D b ∘ Subtype.val) (δ s)‖ ^ 2 = h' (τ s) := by
      dsimp only [h']
      rw [← hgm, norm_tangentSpace_open]
    rw [morseUnitGradField_apply, map_smul, hgrad_norm, hgm]
  obtain ⟨hgeo, hpair⟩ :=
    isPseudoGeodesicCurveOn_of_morseUnitGradField hζ isOpen_Ioo.uniqueDiffOn hδ_cd hδ_vel
  exact ⟨τ, δ, hf₀₁, hτ_smono, hτ_cd, hτ_img, fun s _ ↦ hδ_val s, hgeo, hpair⟩

/-- Appendix Corollary (`sec:appendix`, `main.tex`, ll. 1096--1103): on `ℝ⁴ \ {0}`, the
normalized gradient field `X_f = ∇f / ‖∇f‖²` is self-parallel (`∇_{X_f} X_f = 0`), has constant
Lorentzian metric pairing `g(X_f, X_f) = 1 - ζ` (constant speed `√(ζ - 1)`), and every
integral curve of `X_f` on an open interval is a timelike geodesic. -/
theorem cor_morseUnitGradField_geodesic_4d {b ζ : ℝ} (hζ : 1 < ζ) :
    let hf : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (morseFun4D b) := (contDiff_morseFun4D b).contMDiff
    let X := morseUnitGradField (M := MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf)
      𝓘(ℝ, E4) (morseFun4D b ∘ Subtype.val)
    let g := morseRegLorentzMetric 𝓘(ℝ, E4) (morseFun4D b) (hf := hf) ζ hζ
    (∀ x, g.leviCivitaConnection X x (X x) = 0 ∧ g x (X x) (X x) = 1 - ζ) ∧
    (∀ {γ : ℝ → MorseRegularLocus 𝓘(ℝ, E4) (morseFun4D b) hf} {s : Set ℝ},
      IsOpen s → IsMIntegralCurveOn γ X s →
      g.IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin 𝓘(ℝ, E4) γ s t)
          (curveVelocityWithin 𝓘(ℝ, E4) γ s t) = 1 - ζ) := by
  intro hf X g
  exact ⟨fun x ↦ ⟨leviCivitaConnection_morseUnitGradField_self hζ x,
      morseRegLorentzMetric_morseUnitGradField_self hζ x⟩,
    fun hs hint ↦ isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_morseUnitGradField hζ hs hint⟩

end GradientFlowAndAppendix

end Papers.arxiv_2402_16571

end
