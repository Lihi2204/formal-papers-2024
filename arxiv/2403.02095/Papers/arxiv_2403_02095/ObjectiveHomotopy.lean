module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.HomotopyODE
import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Non-Linear Objective Homotopies and Boundary Examples

Homotopy methods for concave objective functions and homotopies of objective functions, plus
planar examples and boundary counterexamples, under standard Lean axioms (`arXiv:2403.02095`,
`\label{app:f_homotopy}`, `\label{lem:invertability_app}`,
`\label{ex:convexOptimization problem2}`).

## Main declarations

* `isHessianConcaveAt_of_concaveOn`, `existsUnique_isMaxOn_of_concave_strictlyQuasiConcave`,
  `isMaxOn_concave_neg_multiplier`: second-order concavity and negative multiplier theorem.
* `isUnit_homotopyMatrix_concave_obj`, `isUnit_homotopyMatrix_quasiconcave_concave`,
  `not_isUnit_homotopyMatrix_saddle_counterexample`: matrix invertibility and saddle counterexample.
* `existsUnique_optimal_homotopy_path_concave_obj`, `tendsto_optimal_homotopy_path_concave_obj_one`,
  `existsUnique_optimal_homotopy_path_concave_obj_Icc`: concave-objective trajectory theorems.
* `oscillating_homotopy_no_limit_at_one`: oscillatory homotopy without a limit at `t = 1`.
* `distHomotopyObj`, `example20P1`, `isCompact_example20C1`, `example20Y_notMem_example20C1`.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Pointwise Real

/-! ### 1. Hessian Concavity, Unique Maximizers, and Invertibility of `homotopyMatrix` -/

private lemma inner_gradient_eq_fderiv_obj {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} : ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g x) v = fderiv ℝ g x v
  simp [gradient]

private lemma hasDerivAt_inner_gradient_line {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c2 : ContDiff ℝ 2 g) (x v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ ⟪∇ g (x + s • v), v⟫_ℝ)
      (v.ofLp ⬝ᵥ (Optimization.hessianMatrix g x *ᵥ v.ofLp)) 0 := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (x + (0 : ℝ) • v) :=
    (hg_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (x + s • v))
      (fderiv ℝ (fderiv ℝ g) (x + (0 : ℝ) • v) v) 0 :=
    hfd_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have heval : ContinuousLinearMap.apply ℝ ℝ v =
      (ContinuousLinearMap.apply ℝ ℝ v : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ) := rfl
  have happ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  simpa only [zero_smul, add_zero, ContinuousLinearMap.apply_apply, Function.comp_def,
    inner_gradient_eq_fderiv_obj, Optimization.fderiv_fderiv_eq_dotProduct_mulVec] using happ

private lemma continuous_hessian_quad {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c2 : ContDiff ℝ 2 g) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x ↦ v.ofLp ⬝ᵥ (Optimization.hessianMatrix g x *ᵥ v.ofLp)) := by
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    ((hg_c2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have heval : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ g) x v v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.comp hfd2_cont)
  exact heval.congr fun x ↦ Optimization.fderiv_fderiv_eq_dotProduct_mulVec g x v v

/-- Every $C^2$ function `g` that is `ConcaveOn` a convex set `C` with nonempty interior satisfies
`IsHessianConcaveAt g a` at every point `a ∈ C` (including boundary points). -/
theorem isHessianConcaveAt_of_concaveOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hg_c2 : ContDiff ℝ 2 g) (hg_conc : ConcaveOn ℝ C g)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ C) :
    IsHessianConcaveAt g a := by
  rw [isHessianConcaveAt_iff_dotProduct_nonpos hg_c2.contDiffAt]
  intro v
  have hint_nonpos : ∀ x ∈ interior C,
      v.ofLp ⬝ᵥ (Optimization.hessianMatrix g x *ᵥ v.ofLp) ≤ 0 := by
    intro x hx
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let δ : ℝ := ε / (‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp
      (hasDerivAt_inner_gradient_line hg_c2 x v)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne')
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
    have hxs_C : x + s • v ∈ C := interior_subset (hε_ball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖v‖ ≤ s * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs.1.le
        _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_right hs.2 (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)))
    have hg_c1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
    have h1 := concaveOn_le_inner_gradient hg_c1 hg_conc (interior_subset hx) hxs_C
    have h2 := concaveOn_le_inner_gradient hg_c1 hg_conc hxs_C (interior_subset hx)
    rw [add_sub_cancel_left, inner_smul_right] at h1
    rw [show x - (x + s • v) = -(s • v) by abel, inner_neg_right, inner_smul_right] at h2
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le) (by nlinarith [hs.1])
  obtain ⟨cStar, hcStar⟩ := hC_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior cStar hcStar
  let xm : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ a + (1 / ((m : ℝ) + 2)) • (cStar - a)
  have hxm_int : ∀ m : ℕ, xm m ∈ interior C := fun m ↦ by
    let θ : ℝ := 1 / ((m : ℝ) + 2)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact mem_interior.mpr ⟨ball (xm m) (θ * r), fun z hz ↦ by
      have hz_eq : z = (1 - θ) • a + θ • (cStar + θ⁻¹ • (z - xm m)) := by
        simp only [xm, θ]; rw [smul_add, smul_inv_smul₀ hθ_pos.ne']; simp [smul_sub, sub_smul]; abel
      rw [hz_eq]
      refine hC_conv ha (interior_subset (hr_ball ?_)) (sub_nonneg.mpr hθ_lt.le) hθ_pos.le
        (sub_add_cancel 1 θ)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hθ_pos), inv_mul_lt_iff₀ hθ_pos]
      simpa [mem_ball, dist_eq_norm] using hz, isOpen_ball, mem_ball_self (mul_pos hθ_pos hr_pos)⟩
  have htend_one : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have htend_xm : Tendsto xm atTop (𝓝 a) := by
    simpa [xm] using tendsto_const_nhds.add (htend_one.smul_const (cStar - a))
  exact le_of_tendsto ((continuous_hessian_quad hg_c2 v).continuousAt.tendsto.comp htend_xm)
    (Filter.Eventually.of_forall fun m ↦ hint_nonpos (xm m) (hxm_int m))

/-- Existence and uniqueness of the maximizer of a $C^1$ concave function `g` with nonvanishing
gradient on a compact convex body `C` whose smooth description `q` is $C^2$ and strictly
quasi-concave on `frontier C`. -/
theorem existsUnique_isMaxOn_of_concave_strictlyQuasiConcave {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hq : IsSmoothDescription C q) (hq_c2 : ContDiff ℝ 2 q)
    (hsqc : ∀ x ∈ frontier C, IsStrictlyQuasiConcaveAt q x)
    (hg_c1 : ContDiff ℝ 1 g) (hg_conc : ConcaveOn ℝ C g)
    (hg_grad : ∀ x ∈ C, ∇ g x ≠ 0) :
    ∃! x : EuclideanSpace ℝ (Fin n), x ∈ C ∧ IsMaxOn g C x := by
  obtain ⟨a, haC, ha_max⟩ :=
    hC_comp.exists_isMaxOn (hC_int.mono interior_subset) hg_c1.continuous.continuousOn
  refine ⟨a, ⟨haC, ha_max⟩, fun b ⟨hbC, hb_max⟩ ↦ ?_⟩
  obtain ⟨ha_sup, ha_fr, lam, hlam_ne, hlam_eq⟩ :=
    isMaxOn_concave_props hC_comp hC_conv hC_int hq hg_c1 (hg_grad a haC) haC ha_max
  have hgb_ge : g a ≤ g b := hb_max haC
  have hinner_le : g b - g a ≤ ⟪∇ g a, b - a⟫_ℝ :=
    concaveOn_le_inner_gradient hg_c1 hg_conc haC hbC
  have hinner_zero : ⟪∇ g a, b - a⟫_ℝ = 0 := le_antisymm (ha_sup b hbC) (by linarith)
  rw [hlam_eq, inner_smul_left, RCLike.conj_to_real] at hinner_zero
  have hq_zero : ⟪∇ q a, b - a⟫_ℝ = 0 := (mul_eq_zero.mp hinner_zero).resolve_left hlam_ne
  exact eq_of_inner_gradient_sub_eq_zero hC_conv hC_comp.isClosed hC_int hq ha_fr
    hq_c2.contDiffAt (hsqc a ha_fr) hbC hq_zero

/-- Existence and uniqueness of the maximizer of a $C^2$ Hessian-strictly-concave function `g` on
any nonempty compact convex set `C`. -/
theorem existsUnique_isMaxOn_of_hessianStrictConcave {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (hg_c2 : ContDiff ℝ 2 g) (hg_strict : ∀ x ∈ C, IsHessianStrictConcaveAt g x) :
    ∃! x : EuclideanSpace ℝ (Fin n), x ∈ C ∧ IsMaxOn g C x := by
  obtain ⟨a, haC, ha_max⟩ := hC_comp.exists_isMaxOn hC_ne hg_c2.continuous.continuousOn
  refine ⟨a, ⟨haC, ha_max⟩, fun b ⟨hbC, hb_max⟩ ↦ ?_⟩
  by_contra hba
  let v : EuclideanSpace ℝ (Fin n) := b - a
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hba
  let φ : ℝ → ℝ := fun θ ↦ g (a + θ • v)
  have hφ_d1 : ∀ θ : ℝ, HasDerivAt φ ⟪∇ g (a + θ • v), v⟫_ℝ θ := fun θ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ a + s • v) v θ := by
      simpa using ((hasDerivAt_id' θ).smul_const v).const_add a
    simpa [φ, Function.comp_def, inner_gradient_eq_fderiv_obj] using
      (hg_c2.differentiable (by norm_num) (a + θ • v)).hasFDerivAt.comp_hasDerivAt θ hline
  have hφ_d2 : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (deriv φ) (v.ofLp ⬝ᵥ (Optimization.hessianMatrix g (a + θ • v) *ᵥ v.ofLp)) θ := by
    intro θ _
    let gSub : ℝ → ℝ := fun s ↦ s - θ
    have hshift : HasDerivAt (fun s : ℝ ↦ ⟪∇ g ((a + θ • v) + s • v), v⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMatrix g (a + θ • v) *ᵥ v.ofLp)) (gSub θ) := by
      simpa [gSub] using hasDerivAt_inner_gradient_line hg_c2 (a + θ • v) v
    have hsub : HasDerivAt gSub 1 θ := by simpa [gSub] using (hasDerivAt_id' θ).sub_const θ
    have hcomp := (hshift.comp θ hsub).congr_deriv (mul_one _)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def, gSub]; rw [(hφ_d1 s).deriv]; congr 2; rw [sub_smul]; abel)
  have hstrict_φ : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) φ := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1)
      (fun θ _ ↦ (hφ_d1 θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hφ_d2 θ hθ).deriv]
    have hmem : a + θ • v ∈ C := by
      rw [show a + θ • v = (1 - θ) • a + θ • b by simp [v, smul_sub, sub_smul]; abel]
      exact hC_conv haC hbC (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    exact (hg_strict _ hmem).dotProduct_hessianMatrix_neg hv_ne
  have hmid_lt := hstrict_φ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_C : a + (1 / 2 : ℝ) • v ∈ C := by
    rw [show a + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b by
      simp [v, smul_sub]; module]
    exact hC_conv haC hbC (by norm_num) (by norm_num) (by norm_num)
  have hle_a : φ (1 / 2) ≤ g a := ha_max hmid_C
  have hgb_ge : g a ≤ g b := hb_max haC
  simp only [φ, smul_eq_mul, mul_zero, zero_add, zero_smul, add_zero, mul_one,
    show a + (1 : ℝ) • v = b by simp [v]] at hmid_lt
  linarith

/-- At a maximizer `a ∈ C` of a $C^1$ objective `g` with `∇ g a ≠ 0` on a compact convex body `C`
whose smooth description `q` is concave on `C`, `a` lies on `frontier C` and the Lagrange
multiplier in `∇ g a = lam • ∇ q a` satisfies `lam < 0`. -/
theorem isMaxOn_concave_neg_multiplier {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hq : IsSmoothDescription C q) (hq_conc : ConcaveOn ℝ C q) (hg_c1 : ContDiff ℝ 1 g)
    {a : EuclideanSpace ℝ (Fin n)} (hg_grad : ∇ g a ≠ 0) (haC : a ∈ C) (ha_max : IsMaxOn g C a) :
    a ∈ frontier C ∧ ∃ lam : ℝ, lam < 0 ∧ ∇ g a = lam • ∇ q a := by
  obtain ⟨ha_sup, ha_fr, lam, hlam_ne, hlam_eq⟩ :=
    isMaxOn_concave_props hC_comp hC_conv hC_int hq hg_c1 hg_grad haC ha_max
  obtain ⟨cStar, hcStar⟩ := hC_int
  let KS := (Homeomorph.addLeft cStar) ⁻¹' C
  have hKS_comp : IsCompact KS :=
    (Homeomorph.addLeft cStar).isClosedEmbedding.isCompact_preimage hC_comp
  have hKS_conv : Convex ℝ KS := fun u hu v hv α β hα hβ hαβ ↦ by
    change cStar + (α • u + β • v) ∈ C
    rw [show cStar + (α • u + β • v) = α • (cStar + u) + β • (cStar + v) from calc
      cStar + (α • u + β • v) = (α + β) • cStar + (α • u + β • v) := by rw [hαβ, one_smul]
      _ = α • (cStar + u) + β • (cStar + v) := by rw [add_smul, smul_add, smul_add]; abel]
    exact hC_conv hu hv hα hβ hαβ
  have h0_intKS : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior KS := by
    rw [← (Homeomorph.addLeft cStar).preimage_interior]; simpa using hcStar
  have hw_ne : cStar - a ≠ 0 := sub_ne_zero.mpr fun heq ↦ ha_fr.2 (heq ▸ hcStar)
  have hgauge_pos : 0 < gauge KS (cStar - a) := by
    by_contra hle; push Not at hle
    have hg0 : gauge KS (cStar - a) = 0 := le_antisymm hle (gauge_nonneg _)
    obtain ⟨R, hR_sub⟩ := hKS_comp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    let t : ℝ := (max R 0 + 1) / ‖cStar - a‖
    have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hw_ne)
    obtain ⟨b, hb0, hb1, z, hzKS, hbz⟩ := exists_lt_of_gauge_lt
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0_intKS)) (a := 1) (by
        rw [gauge_smul_of_nonneg ht_pos.le, hg0, smul_zero]; exact zero_lt_one)
    have ht_mem : t • (cStar - a) ∈ KS :=
      hbz ▸ hKS_conv.smul_mem_of_zero_mem (interior_subset h0_intKS) hzKS ⟨hb0.le, hb1.le⟩
    have hlt := hR_sub ht_mem
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)] at hlt
    linarith [le_max_left R 0]
  let r : ℝ := gauge KS (cStar - a)
  let b : EuclideanSpace ℝ (Fin n) := cStar + r⁻¹ • (cStar - a)
  have hb_fr : b ∈ frontier C := by
    have hgb : gauge KS (r⁻¹ • (cStar - a)) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgauge_pos.le), smul_eq_mul,
        inv_mul_cancel₀ hgauge_pos.ne']
    have hfr_KS : r⁻¹ • (cStar - a) ∈ frontier KS :=
      (gauge_eq_one_iff_mem_frontier hKS_conv (mem_interior_iff_mem_nhds.mp h0_intKS)).mp hgb
    rwa [← (Homeomorph.addLeft cStar).preimage_frontier C] at hfr_KS
  have hbC : b ∈ C := hC_comp.isClosed.closure_eq ▸ hb_fr.1
  have hcStar_comb : (1 / (1 + r)) • a + (r / (1 + r)) • b = cStar := by
    have h1r : 1 + r ≠ 0 := by positivity
    have hr0 : r ≠ 0 := hgauge_pos.ne'
    ext i
    simp only [b, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  have hqc_nonneg : 0 ≤ q cStar := by
    have h1r : 1 + r ≠ 0 := by positivity
    have hconc := hq_conc.2 haC hbC (by positivity : 0 ≤ 1 / (1 + r))
      (by positivity : 0 ≤ r / (1 + r)) (by field_simp)
    rw [hcStar_comb, hq.apply_eq_zero ha_fr, hq.apply_eq_zero hb_fr] at hconc
    simpa using hconc
  have hq_in_nonneg : 0 ≤ ⟪∇ q a, cStar - a⟫_ℝ := by
    have hle := concaveOn_le_inner_gradient hq.contDiff hq_conc haC (interior_subset hcStar)
    rw [hq.apply_eq_zero ha_fr, sub_zero] at hle; linarith
  have hq_in_ne : ⟪∇ q a, cStar - a⟫_ℝ ≠ 0 := fun h0 ↦
    inner_gradient_sub_interior_ne_zero hC_conv hq ha_fr hcStar
      (by rw [show a - cStar = -(cStar - a) by abel, inner_neg_right, h0, neg_zero])
  have hq_in_pos : 0 < ⟪∇ q a, cStar - a⟫_ℝ := lt_of_le_of_ne hq_in_nonneg hq_in_ne.symm
  have hg_in_le : ⟪∇ g a, cStar - a⟫_ℝ ≤ 0 := ha_sup cStar (interior_subset hcStar)
  rw [hlam_eq, inner_smul_left, RCLike.conj_to_real] at hg_in_le
  refine ⟨ha_fr, lam, lt_of_le_of_ne ?_ hlam_ne, hlam_eq⟩
  by_contra hpos; push Not at hpos; nlinarith

private lemma isUnit_homotopyMatrix_of_lagrangian_neg {n : ℕ} {k : Fin n}
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)} {t lam : ℝ}
    (hf_c2 : ContDiffAt ℝ 2 (f t) a) (hp_c2 : ContDiffAt ℝ 2 (p t) a)
    (hfk : (∇ (f t) a).ofLp k ≠ 0) (hlam : ∇ (f t) a = lam • ∇ (p t) a)
    (hneg : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ⟪∇ (p t) a, v⟫_ℝ = 0 →
      v.ofLp ⬝ᵥ ((Optimization.hessianMatrix (f t) a -
        lam • Optimization.hessianMatrix (p t) a) *ᵥ v.ofLp) < 0) :
    IsUnit (homotopyMatrix k f p a t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (by ext i; exact congr_arg (fun z ↦ z.ofLp i) hv0)
  obtain ⟨hvp, hvQ⟩ := (homotopyMatrix_mulVec_eq_zero_iff k f p a v t).mp hw_ker
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Optimization.hessianMatrix (f t) a - lam • Optimization.hessianMatrix (p t) a
  have hpk : (∇ (p t) a).ofLp k ≠ 0 := fun h0 ↦ hfk (by rw [hlam]; simp [h0])
  have hall : ∀ i : Fin n,
      (A *ᵥ v.ofLp) k * (∇ (p t) a).ofLp i = (A *ᵥ v.ofLp) i * (∇ (p t) a).ofLp k := fun i ↦ by
    by_cases hik : i = k
    · subst hik; ring
    · have hQi := hvQ i hik
      rw [inner_gradient_parallelQ k i hf_c2 hp_c2 v] at hQi
      have hfi : ∀ j : Fin n, (∇ (f t) a).ofLp j = lam * (∇ (p t) a).ofLp j :=
        fun j ↦ by rw [hlam]; rfl
      rw [hfi k, hfi i] at hQi
      have hAv : ∀ j : Fin n, (A *ᵥ v.ofLp) j =
          (Optimization.hessianMatrix (f t) a *ᵥ v.ofLp) j -
          lam * (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) j := fun j ↦ by
        simp [A, sub_mulVec, smul_mulVec]
      rw [hAv k, hAv i]; linarith
  have hsum : (∇ (p t) a).ofLp k * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) = 0 := calc
    _ = ∑ i : Fin n, v.ofLp i * ((A *ᵥ v.ofLp) i * (∇ (p t) a).ofLp k) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, v.ofLp i * ((A *ᵥ v.ofLp) k * (∇ (p t) a).ofLp i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hall i]
    _ = (A *ᵥ v.ofLp) k * ⟪∇ (p t) a, v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hvp, mul_zero]
  exact absurd ((mul_eq_zero.mp hsum).resolve_left hpk)
    (hneg v hv_ne hvp).ne

/-- Invertibility of `homotopyMatrix k f p a t` at an optimal point `a` of `f t` on `C t` when
`p t` and `f t` are $C^2$ and concave on `C t`, at least one of `p t` or `f t` is Hessian-strictly
concave at `a`, and `(∇ (f t) a).ofLp k ≠ 0` (thus `∇ (f t) a ≠ 0`). -/
theorem isUnit_homotopyMatrix_concave_obj {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hC_comp : IsCompact (C t)) (hC_conv : Convex ℝ (C t)) (hC_int : (interior (C t)).Nonempty)
    (hp_desc : IsSmoothDescription (C t) (p t))
    (hp_c2 : ContDiff ℝ 2 (p t)) (hf_c2 : ContDiff ℝ 2 (f t))
    (hp_conc : ConcaveOn ℝ (C t) (p t)) (hf_conc : ConcaveOn ℝ (C t) (f t))
    (hstrict : IsHessianStrictConcaveAt (p t) a ∨ IsHessianStrictConcaveAt (f t) a)
    (hfk : (∇ (f t) a).ofLp k ≠ 0)
    (ha : a ∈ C t ∧ IsMaxOn (f t) (C t) a) :
    IsUnit (homotopyMatrix k f p a t) := by
  have hgrad_ne : ∇ (f t) a ≠ 0 := fun h0 ↦ hfk (by rw [h0]; rfl)
  obtain ⟨_, lam, hlam_neg, hlam_eq⟩ := isMaxOn_concave_neg_multiplier hC_comp hC_conv hC_int
    hp_desc hp_conc (hf_c2.of_le (by norm_num)) hgrad_ne ha.1 ha.2
  have hp_hc := isHessianConcaveAt_of_concaveOn hC_conv hC_int hp_c2 hp_conc ha.1
  have hf_hc := isHessianConcaveAt_of_concaveOn hC_conv hC_int hf_c2 hf_conc ha.1
  refine isUnit_homotopyMatrix_of_lagrangian_neg hf_c2.contDiffAt hp_c2.contDiffAt hfk
    hlam_eq fun v hv_ne _ ↦ ?_
  have hsplit : v.ofLp ⬝ᵥ ((Optimization.hessianMatrix (f t) a -
      lam • Optimization.hessianMatrix (p t) a) *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ (Optimization.hessianMatrix (f t) a *ᵥ v.ofLp) -
      lam * (v.ofLp ⬝ᵥ (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp)) := by
    simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hsplit]
  have hf_le := hf_hc.dotProduct_hessianMatrix_nonpos v
  have hp_le := hp_hc.dotProduct_hessianMatrix_nonpos v
  rcases hstrict with hp_sc | hf_sc
  · have hp_lt := hp_sc.dotProduct_hessianMatrix_neg hv_ne; nlinarith
  · have hf_lt := hf_sc.dotProduct_hessianMatrix_neg hv_ne; nlinarith

/-- Invertibility of `homotopyMatrix k f p a t` at an optimal point `a` of `f t` on `C t` when
`p t` is strictly quasi-concave at `a`, `f t` is $C^2$ and concave on `C t`, and
`(∇ (f t) a).ofLp k ≠ 0`. -/
theorem isUnit_homotopyMatrix_quasiconcave_concave {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hC_comp : IsCompact (C t)) (hC_conv : Convex ℝ (C t)) (hC_int : (interior (C t)).Nonempty)
    (hp_desc : IsSmoothDescription (C t) (p t))
    (hp_c2 : ContDiffAt ℝ 2 (p t) a) (hf_c2 : ContDiff ℝ 2 (f t))
    (hf_conc : ConcaveOn ℝ (C t) (f t))
    (hsqc : IsStrictlyQuasiConcaveAt (p t) a)
    (hfk : (∇ (f t) a).ofLp k ≠ 0)
    (ha : a ∈ C t ∧ IsMaxOn (f t) (C t) a) :
    IsUnit (homotopyMatrix k f p a t) := by
  have hgrad_ne : ∇ (f t) a ≠ 0 := fun h0 ↦ hfk (by rw [h0]; rfl)
  obtain ⟨ha_sup, ha_fr, lam, hlam_ne, hlam_eq⟩ := isMaxOn_concave_props hC_comp hC_conv hC_int
    hp_desc (hf_c2.of_le (by norm_num)) hgrad_ne ha.1 ha.2
  have hf_hc := isHessianConcaveAt_of_concaveOn hC_conv hC_int hf_c2 hf_conc ha.1
  refine isUnit_homotopyMatrix_of_lagrangian_neg hf_c2.contDiffAt hp_c2 hfk
    hlam_eq fun v hv_ne hvp ↦ ?_
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by have := k.isLt; omega
    subst hn1
    have hp0_ne : (∇ (p t) a).ofLp 0 ≠ 0 := fun h0 ↦
      hp_desc.gradient_ne_zero ha_fr (by ext i; fin_cases i; exact h0)
    have hv0_ne : v.ofLp 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; fin_cases i; exact h0)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one] at hvp
    exact mul_ne_zero hv0_ne hp0_ne hvp
  obtain ⟨cStar, hcStar⟩ := hC_int
  have hp_in_pos := inner_gradient_interior_sub_pos hn2 hC_conv hp_desc ha_fr hcStar hp_c2 hsqc
  have hf_in_le := ha_sup cStar (interior_subset hcStar)
  rw [hlam_eq, inner_smul_left, RCLike.conj_to_real] at hf_in_le
  have hlam_neg : lam < 0 := lt_of_le_of_ne
    (by by_contra hpos; push Not at hpos; nlinarith) hlam_ne
  have hsplit : v.ofLp ⬝ᵥ ((Optimization.hessianMatrix (f t) a -
      lam • Optimization.hessianMatrix (p t) a) *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ (Optimization.hessianMatrix (f t) a *ᵥ v.ofLp) -
      lam * (v.ofLp ⬝ᵥ (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp)) := by
    simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hsplit]
  have hf_le := hf_hc.dotProduct_hessianMatrix_nonpos v
  have hp_lt := (isStrictlyQuasiConcaveAt_iff (p t) a).mp hsqc v hv_ne (by rwa [real_inner_comm])
  nlinarith

/-! ### 2. Saddle Stationary-Point Counterexample to Unguarded Invertibility -/

private noncomputable def planePt (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

private lemma planePt_ofLp_zero (u v : ℝ) : (planePt u v).ofLp 0 = u := rfl
private lemma planePt_ofLp_one (u v : ℝ) : (planePt u v).ofLp 1 = v := rfl

private lemma hasFDerivAt_coord2 (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j)
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
  (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [EuclideanSpace.inner_single_left])

private lemma contDiff_coord2 {m : WithTop ℕ∞} (j : Fin 2) :
    ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j) :=
  contDiffOn_univ.mp ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffOn.congr
    fun y _ ↦ by simp [EuclideanSpace.inner_single_left])

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Explicit planar counterexample showing that at a non-maximizing stationary point `a = (-1, 0)`
with positive Lagrange multiplier `lam = 1/2 > 0`, `homotopyMatrix` can be singular even when `p₀`
is smooth and Hessian-strictly-concave everywhere, `f₀` is smooth and concave with nonvanishing
gradient everywhere, and `C = {x | 0 ≤ p₀ x}` is the closed unit disk. -/
theorem not_isUnit_homotopyMatrix_saddle_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f₀ p₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (a : EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      IsSmoothDescription C p₀ ∧ ContDiff ℝ ∞ p₀ ∧ ContDiff ℝ ∞ f₀ ∧
      ConcaveOn ℝ C p₀ ∧ ConcaveOn ℝ C f₀ ∧
      (∀ x, IsHessianStrictConcaveAt p₀ x) ∧ (∀ x, IsHessianConcaveAt f₀ x) ∧
      (∀ x, (∇ f₀ x).ofLp 0 ≠ 0) ∧
      a ∈ frontier C ∧ IsStationaryPoint f₀ p₀ a ∧
      ¬ IsUnit (homotopyMatrix 0 (fun _ ↦ f₀) (fun _ ↦ p₀) a 0) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 - (1 / 2 : ℝ) * (x.ofLp 1) ^ 2
  let C : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  let a : EuclideanSpace ℝ (Fin 2) := planePt (-1) 0
  have hp_eq : ∀ x, p₀ x = 1 - ‖x‖ ^ 2 := fun x ↦ by dsimp [p₀]; rw [norm_sq_fin2]; ring
  have hC_eq : C = {x | 0 ≤ p₀ x} := by
    ext x; change dist x 0 ≤ 1 ↔ 0 ≤ p₀ x; rw [dist_zero_right, hp_eq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
  have hp_cinf : ContDiff ℝ ∞ p₀ :=
    ((contDiff_const (c := (1 : ℝ))).sub ((contDiff_coord2 0).pow 2)).sub
      ((contDiff_coord2 1).pow 2)
  have hf_cinf : ContDiff ℝ ∞ f₀ :=
    (contDiff_coord2 0).sub ((contDiff_const (c := (1 / 2 : ℝ))).mul ((contDiff_coord2 1).pow 2))
  have hp_fderiv : ∀ x, HasFDerivAt p₀
      (-(2 * x.ofLp 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        (2 * x.ofLp 1) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := fun x ↦ by
    have h0 := (hasFDerivAt_coord2 0 x).pow 2
    have h1 := (hasFDerivAt_coord2 1 x).pow 2
    refine (((hasFDerivAt_const (1 : ℝ) x).sub h0).sub h1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [pow_one])
  have hf_fderiv : ∀ x, HasFDerivAt f₀
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        x.ofLp 1 • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := fun x ↦ by
    have h0 := hasFDerivAt_coord2 0 x
    have h1 := ((hasFDerivAt_coord2 1 x).pow 2).const_mul (1 / 2 : ℝ)
    refine (h0.sub h1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [pow_one]; ring
  have hp_grad : ∀ x, ∇ p₀ x = planePt (-(2 * x.ofLp 0)) (-(2 * x.ofLp 1)) := fun x ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_eq_fderiv_obj, (hp_fderiv x).fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, planePt_ofLp_zero, planePt_ofLp_one,
      EuclideanSpace.single]; ring
  have hf_grad : ∀ x, ∇ f₀ x = planePt 1 (-x.ofLp 1) := fun x ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_eq_fderiv_obj, (hf_fderiv x).fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, planePt_ofLp_zero, planePt_ofLp_one,
      EuclideanSpace.single]; ring
  have hp_hess : ∀ x, Optimization.hessianMatrix p₀ x = !![(-2 : ℝ), 0; 0, -2] := fun x ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ p₀) x :=
      (hp_cinf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hg_fd : HasFDerivAt (∇ p₀)
        (-(2 : ℝ) • ((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) x := by
      have hd0 := ((hasFDerivAt_coord2 0 x).const_mul (-2 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hd1 := ((hasFDerivAt_coord2 1 x).const_mul (-2 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      refine ((hd0.add hd1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      · ext i; rw [hp_grad]; fin_cases i <;> simp [planePt, EuclideanSpace.single]
      · ext i; fin_cases i <;> simp [EuclideanSpace.single, EuclideanSpace.inner_single_left]
    ext i j
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff i j, hg_fd.fderiv]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, EuclideanSpace.inner_single_left]
  have hf_hess : ∀ x, Optimization.hessianMatrix f₀ x = !![(0 : ℝ), 0; 0, -1] := fun x ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f₀) x :=
      (hf_cinf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hg_fd : HasFDerivAt (∇ f₀)
        (-((innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) x := by
      have heq : ∇ f₀ = fun y ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-y.ofLp 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext y i; rw [hf_grad]; fin_cases i <;> simp [planePt, EuclideanSpace.single]
      rw [heq]
      have hd1 := ((hasFDerivAt_coord2 1 x).neg).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      refine ((hasFDerivAt_const _ x).add hd1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      ext i; fin_cases i <;> simp [EuclideanSpace.single, EuclideanSpace.inner_single_left]
    ext i j
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff i j, hg_fd.fderiv]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, EuclideanSpace.inner_single_left]
  have hp_sc : ∀ x, IsHessianStrictConcaveAt p₀ x := fun x ↦ by
    rw [isHessianStrictConcaveAt_iff_dotProduct_neg ((hp_cinf.of_le (by norm_num)).contDiffAt)]
    intro v hv; rw [hp_hess x]
    have hv_ne : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (by ext i; fin_cases i <;> simp [hall])
    have hq : v.ofLp ⬝ᵥ (!![(-2 : ℝ), 0; 0, -2] *ᵥ v.ofLp) =
        -2 * (v.ofLp 0) ^ 2 - 2 * (v.ofLp 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hv_ne with h0 | h1
    · have : 0 < (v.ofLp 0) ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (v.ofLp 1)]
    · have : 0 < (v.ofLp 1) ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (v.ofLp 0)]
  have hf_hc : ∀ x, IsHessianConcaveAt f₀ x := fun x ↦ by
    rw [isHessianConcaveAt_iff_dotProduct_nonpos ((hf_cinf.of_le (by norm_num)).contDiffAt)]
    intro v; rw [hf_hess x]
    have hq : v.ofLp ⬝ᵥ (!![(0 : ℝ), 0; 0, -1] *ᵥ v.ofLp) = -(v.ofLp 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]; nlinarith [sq_nonneg (v.ofLp 1)]
  have hp_conc : ConcaveOn ℝ C p₀ := ⟨convex_closedBall 0 1, fun x _ y _ α β hα hβ hαβ ↦ by
    simp only [p₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : ∀ u v : ℝ, α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2 = α * β * (u - v) ^ 2 :=
      fun u v ↦ calc α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2
          = (α + β) * (α * u ^ 2 + β * v ^ 2) - (α * u + β * v) ^ 2 := by rw [hαβ, one_mul]
        _ = α * β * (u - v) ^ 2 := by ring
    nlinarith [hαβ, mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x.ofLp 0 - y.ofLp 0)),
      mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x.ofLp 1 - y.ofLp 1)),
      hsq (x.ofLp 0) (y.ofLp 0), hsq (x.ofLp 1) (y.ofLp 1)]⟩
  have hf_conc : ConcaveOn ℝ C f₀ := ⟨convex_closedBall 0 1, fun x _ y _ α β hα hβ hαβ ↦ by
    simp only [f₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : α * (x.ofLp 1) ^ 2 + β * (y.ofLp 1) ^ 2 - (α * x.ofLp 1 + β * y.ofLp 1) ^ 2 =
        α * β * (x.ofLp 1 - y.ofLp 1) ^ 2 := calc
      _ = (α + β) * (α * (x.ofLp 1) ^ 2 + β * (y.ofLp 1) ^ 2) -
            (α * x.ofLp 1 + β * y.ofLp 1) ^ 2 := by rw [hαβ, one_mul]
      _ = α * β * (x.ofLp 1 - y.ofLp 1) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x.ofLp 1 - y.ofLp 1)), hsq]⟩
  have hfront_C : frontier C = sphere 0 1 := frontier_closedBall 0 one_ne_zero
  have hp_desc : IsSmoothDescription C p₀ := by
    rw [isSmoothDescription_iff]
    refine ⟨hp_cinf.of_le (by norm_num), fun x hx ↦ ?_⟩
    rw [hfront_C, mem_sphere_zero_iff_norm] at hx
    refine ⟨by rw [hp_eq, hx]; ring, fun hg0 ↦ ?_⟩
    have hx0 : x.ofLp 0 = 0 := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hg0
      rw [hp_grad, planePt_ofLp_zero, WithLp.ofLp_zero, Pi.zero_apply] at this; linarith
    have hx1 : x.ofLp 1 = 0 := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hg0
      rw [hp_grad, planePt_ofLp_one, WithLp.ofLp_zero, Pi.zero_apply] at this; linarith
    have hns := norm_sq_fin2 x; rw [hx, hx0, hx1] at hns; norm_num at hns
  have ha_front : a ∈ frontier C := by
    rw [hfront_C, mem_sphere_zero_iff_norm]
    have hns := norm_sq_fin2 a; rw [planePt_ofLp_zero, planePt_ofLp_one] at hns
    nlinarith [norm_nonneg a]
  have ha_stat : IsStationaryPoint f₀ p₀ a := by
    rw [isStationaryPoint_iff]
    refine ⟨hp_desc.apply_eq_zero ha_front, 1 / 2, ?_⟩
    ext i; rw [hf_grad, hp_grad]
    fin_cases i <;> simp [planePt_ofLp_zero, planePt_ofLp_one, a]
  have hnot_unit : ¬ IsUnit (homotopyMatrix 0 (fun _ ↦ f₀) (fun _ ↦ p₀) a 0) := by
    intro hu
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    let e₁ : EuclideanSpace ℝ (Fin 2) := planePt 0 1
    have hker : homotopyMatrix 0 (fun _ ↦ f₀) (fun _ ↦ p₀) a 0 *ᵥ e₁.ofLp = 0 := by
      rw [homotopyMatrix_mulVec_eq_zero_iff]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [hp_grad a]
        simp [EuclideanSpace.inner_eq_star_dotProduct, e₁, a,
          planePt_ofLp_zero, planePt_ofLp_one]
      · rw [inner_gradient_parallelQ 0 i ((hf_cinf.of_le (by norm_num)).contDiffAt)
            ((hp_cinf.of_le (by norm_num)).contDiffAt) e₁,
          hf_hess a, hp_hess a, hf_grad a, hp_grad a]
        fin_cases i
        · exact absurd rfl hi
        · simp [e₁, a, planePt_ofLp_zero, planePt_ofLp_one, mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨w_ne, _⟩ : e₁.ofLp ≠ 0 ∧ True :=
      ⟨fun h0 ↦ one_ne_zero (congr_arg (fun z : Fin 2 → ℝ ↦ z 1) h0), trivial⟩
    exact (isUnit_iff_ne_zero.mp hdet) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨e₁.ofLp, w_ne, hker⟩)
  exact ⟨C, f₀, p₀, a, isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self zero_lt_one⟩,
    hp_desc, hp_cinf, hf_cinf, hp_conc, hf_conc, hp_sc, hf_hc,
    fun x ↦ by rw [hf_grad, planePt_ofLp_zero]; exact one_ne_zero,
    ha_front, ha_stat, hnot_unit⟩

/-! ### 3. Homotopies of Concave Objective Functions -/

private lemma concave_homotopy_obligations {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {J : Set ℝ} (hJ_sub : J ⊆ Icc 0 1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ J, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (hf_c3 : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_conc : ∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (C t) (f t))
    (hfk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n), (∇ (f t) x).ofLp k ≠ 0) :
    (∀ t ∈ J, ∀ x : EuclideanSpace ℝ (Fin n), IsStationaryPoint (f t) (p t) x →
      x ∈ frontier (C t) → x ∈ C t ∧ IsMaxOn (f t) (C t) x →
      IsUnit (homotopyMatrix k f p x t)) ∧
    (∀ t ∈ J, ∃! x : EuclideanSpace ℝ (Fin n), x ∈ C t ∧ IsMaxOn (f t) (C t) x) := by
  have hhom := (isSmoothDescriptionHomotopy_iff C p).mp ((isRegularHomotopy_iff C p).mp hreg).1
  have hp_t_c2 : ∀ t ∈ J, ContDiff ℝ 2 (p t) := fun t ht ↦ contDiffOn_univ.mp
    (((hp_c3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨hJ_sub ht, mem_univ y⟩))
  have hf_t_c2 : ∀ t ∈ J, ContDiff ℝ 2 (f t) := fun t ht ↦ contDiffOn_univ.mp
    (((hf_c3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨hJ_sub ht, mem_univ y⟩))
  refine ⟨fun t ht x _ hx_fr hx_opt ↦ isUnit_homotopyMatrix_quasiconcave_concave
    (hC t (hJ_sub ht)).1 (hC t (hJ_sub ht)).2.1 (hC t (hJ_sub ht)).2.2
    (hhom.2 t (hJ_sub ht)) (hp_t_c2 t ht).contDiffAt (hf_t_c2 t ht) (hf_conc t (hJ_sub ht))
    (hsqc t ht x hx_fr) (hfk t (hJ_sub ht) x) hx_opt,
    fun t ht ↦ existsUnique_isMaxOn_of_concave_strictlyQuasiConcave
      (hC t (hJ_sub ht)).1 (hC t (hJ_sub ht)).2.1 (hC t (hJ_sub ht)).2.2
      (hhom.2 t (hJ_sub ht)) (hp_t_c2 t ht) (hsqc t ht) ((hf_t_c2 t ht).of_le (by norm_num))
      (hf_conc t (hJ_sub ht)) (fun x _ ↦ fun h0 ↦ hfk t (hJ_sub ht) x (by rw [h0]; rfl))⟩

/-- Existence and uniqueness of the optimal homotopy path on `[0, 1)` for a $C^3$ homotopy of
concave objectives `f` with nonvanishing `k`-th partial derivative when `p t` is strictly
quasi-concave on `frontier (C t)` for all `t ∈ [0, 1)`. -/
theorem existsUnique_optimal_homotopy_path_concave_obj {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (hf_c3 : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_conc : ∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (C t) (f t))
    (hfk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n), (∇ (f t) x).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ C 0 ∧ IsMaxOn (f 0) (C 0) a₀) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧ a 0 = a₀ ∧
      (∀ t ∈ Ico (0 : ℝ) 1, homotopyMatrix k f p (a t) t *ᵥ
        (derivWithin a (Ico (0 : ℝ) 1) t).ofLp + homotopyRhs k f p (a t) t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Ico (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Ico (0 : ℝ) 1, homotopyMatrix k f p (b t) t *ᵥ
          (derivWithin b (Ico (0 : ℝ) 1) t).ofLp + homotopyRhs k f p (b t) t = 0) →
        EqOn b a (Ico (0 : ℝ) 1)) := by
  obtain ⟨hinv, huniq⟩ :=
    concave_homotopy_obligations Ico_subset_Icc_self hC hreg hp_c3 hsqc hf_c3 hf_conc hfk
  exact existsUnique_optimal_path_on_interval (left_mem_Ico.mpr zero_lt_one) Ico_subset_Icc_self
    (convex_Ico 0 1) (fun t ht ↦ ⟨(1 - t) / 2, half_pos (sub_pos.mpr ht.2),
      fun _ hs ↦ ⟨hs.2.1, by linarith [hs.1.2, ht.2]⟩⟩)
    hC hreg hp_c3 hf_c3 hf_conc hfk hinv huniq ha₀

/-- Uniform boundedness and cluster-point optimality at `t = 1` for a concave-objective homotopy
path on `[0, 1)`. -/
theorem clusterPt_optimal_homotopy_path_concave_obj_one {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) :
    Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
      (∃ a₁ ∈ C 1, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ C 1 ∧ IsMaxOn (f 1) (C 1) a₁) :=
  let h := clusterPt_isMaxOn_one_of_regular_homotopy hC hreg hp_c2 hf_cont ha
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Convergence as `t → 1⁻` of the optimal path for a concave-objective homotopy when `C 1` admits
a unique maximizer of `f 1`. -/
theorem tendsto_optimal_homotopy_path_concave_obj_one {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t))
    {a₁ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ∈ C 1 ∧ IsMaxOn (f 1) (C 1) a₁)
    (huniq : ∀ y ∈ C 1, IsMaxOn (f 1) (C 1) y → y = a₁) : Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) :=
  (clusterPt_isMaxOn_one_of_regular_homotopy hC hreg hp_c2 hf_cont ha).2.2.2 a₁ ha₁.1 ha₁.2 huniq

/-- Global existence and uniqueness on the full closed interval `[0, 1]` for a $C^3$ homotopy of
concave objectives `f` when `p t` is strictly quasi-concave on `frontier (C t)` for all
`t ∈ [0, 1]`. -/
theorem existsUnique_optimal_homotopy_path_concave_obj_Icc {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (hf_c3 : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_conc : ∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (C t) (f t))
    (hfk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n), (∇ (f t) x).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ C 0 ∧ IsMaxOn (f 0) (C 0) a₀) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧ a 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix k f p (a t) t *ᵥ
        (derivWithin a (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs k f p (a t) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix k f p (b t) t *ᵥ
          (derivWithin b (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs k f p (b t) t = 0) →
        EqOn b a (Icc (0 : ℝ) 1)) := by
  obtain ⟨hinv, huniq⟩ :=
    concave_homotopy_obligations Subset.rfl hC hreg hp_c3 hsqc hf_c3 hf_conc hfk
  exact existsUnique_optimal_path_on_interval (left_mem_Icc.mpr zero_le_one) Subset.rfl
    (convex_Icc 0 1) (fun _ _ ↦ ⟨1, zero_lt_one, inter_subset_right⟩)
    hC hreg hp_c3 hf_c3 hf_conc hfk hinv huniq ha₀

/-! ### 4. Planar Oscillatory Homotopy Counterexample at `t = 1` -/

private def maxZeroPow (m : ℕ) (v : ℝ) : ℝ := (max v 0) ^ m

private lemma hasDerivAt_maxZeroPow {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    HasDerivAt (maxZeroPow m) ((m : ℝ) * maxZeroPow (m - 1) v) v := by
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · have hev : maxZeroPow m =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hv_neg] with u hu
      simp [maxZeroPow, max_eq_right hu.le, zero_pow (by omega : m ≠ 0)]
    have hval : (m : ℝ) * maxZeroPow (m - 1) v = 0 := by
      simp [maxZeroPow, max_eq_right hv_neg.le, zero_pow (by omega : m - 1 ≠ 0)]
    rw [hval]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : (m : ℝ) * maxZeroPow (m - 1) 0 = 0 := by
      simp [maxZeroPow, zero_pow (by omega : m - 1 ≠ 0)]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hsq : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
        (continuous_abs.pow (m - 1)).continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega : m - 1 ≠ 0)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hsq
    rcases le_or_gt t 0 with ht | ht
    · simp [maxZeroPow, max_eq_right ht, zero_pow (by omega : m ≠ 0)]
    · simp only [zero_add, maxZeroPow, max_eq_left ht.le, max_self, zero_pow (by omega : m ≠ 0),
        sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_of_pos ht]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ', ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · have hev : maxZeroPow m =ᶠ[𝓝 v] fun u ↦ u ^ m := by
      filter_upwards [Ioi_mem_nhds hv_pos] with u hu
      simp [maxZeroPow, max_eq_left hu.le]
    have hval : (m : ℝ) * maxZeroPow (m - 1) v = (m : ℝ) * v ^ (m - 1) := by
      simp [maxZeroPow, max_eq_left hv_pos.le]
    rw [hval]
    exact ((hasDerivAt_pow m v).congr_of_eventuallyEq hev)

private lemma contDiff_maxZeroPow_four : ContDiff ℝ 3 (maxZeroPow 4) := by
  have hd4 : ∀ v, HasDerivAt (maxZeroPow 4) (4 * maxZeroPow 3 v) v :=
    fun v ↦ by simpa using hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 4) v
  have hd3 : ∀ v, HasDerivAt (maxZeroPow 3) (3 * maxZeroPow 2 v) v :=
    fun v ↦ by simpa using hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 3) v
  have hd2 : ∀ v, HasDerivAt (maxZeroPow 2) (2 * maxZeroPow 1 v) v :=
    fun v ↦ by simpa using hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 2) v
  have hc1 : ContDiff ℝ 0 (maxZeroPow 1) :=
    contDiff_zero.mpr ((continuous_id.max (continuous_const (y := (0 : ℝ)))).pow 1)
  have hc2 : ContDiff ℝ (0 + 1) (maxZeroPow 2) := contDiff_succ_iff_deriv.mpr
    ⟨fun v ↦ (hd2 v).differentiableAt, fun h ↦ by simp at h, by
      rw [show deriv (maxZeroPow 2) = fun v ↦ 2 * maxZeroPow 1 v from funext fun v ↦ (hd2 v).deriv]
      exact (contDiff_const (c := (2 : ℝ))).mul hc1⟩
  have hc3 : ContDiff ℝ (1 + 1) (maxZeroPow 3) := contDiff_succ_iff_deriv.mpr
    ⟨fun v ↦ (hd3 v).differentiableAt, fun h ↦ by simp at h, by
      rw [show deriv (maxZeroPow 3) = fun v ↦ 3 * maxZeroPow 2 v from funext fun v ↦ (hd3 v).deriv]
      exact (contDiff_const (c := (3 : ℝ))).mul hc2⟩
  have hc4 : ContDiff ℝ (2 + 1) (maxZeroPow 4) := contDiff_succ_iff_deriv.mpr
    ⟨fun v ↦ (hd4 v).differentiableAt, fun h ↦ by simp at h, by
      rw [show deriv (maxZeroPow 4) = fun v ↦ 4 * maxZeroPow 3 v from funext fun v ↦ (hd4 v).deriv]
      exact (contDiff_const (c := (4 : ℝ))).mul hc3⟩
  exact hc4

private noncomputable def trigPiece (m : ℕ) (trig : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then u ^ m * trig (1 / u) else 0

private lemma continuous_trigPiece {m : ℕ} (hm : 1 ≤ m) {trig : ℝ → ℝ}
    (hcont : Continuous trig) (hbdd : ∀ z, |trig z| ≤ 1) :
    Continuous (trigPiece m trig) := by
  rw [continuous_iff_continuousAt]; intro u
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu_neg) fun v hv ↦ ?_)
    simp [trigPiece, not_lt.mpr hv.le]
  · rw [ContinuousAt, show trigPiece m trig 0 = 0 by simp [trigPiece]]
    have hsq : Tendsto (fun v : ℝ ↦ |v| ^ m) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun v : ℝ ↦ |v| ^ m) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ m)) :=
        (continuous_abs.pow m).continuousAt.tendsto
      simpa [zero_pow (by omega : m ≠ 0)] using h0
    refine squeeze_zero_norm (fun v ↦ ?_) hsq
    by_cases hv : 0 < v
    · simp only [trigPiece, hv, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg v) m) (hbdd (1 / v))
    · simp [trigPiece, hv]
  · have hev : trigPiece m trig =ᶠ[𝓝 u] fun v ↦ v ^ m * trig (1 / v) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with v hv
      simp only [trigPiece, mem_Ioi.mp hv, ↓reduceIte]
    exact (((continuousAt_id.pow m).mul
      (hcont.continuousAt.comp ((continuousAt_const (y := (1 : ℝ))).div continuousAt_id
        hu_pos.ne')))).congr hev.symm

private lemma hasDerivAt_trigPiece {m : ℕ} (hm : 3 ≤ m) {trig trig' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt trig (trig' z) z) (hbdd : ∀ z, |trig z| ≤ 1) (u : ℝ) :
    HasDerivAt (trigPiece m trig)
      ((m : ℝ) * trigPiece (m - 1) trig u - trigPiece (m - 2) trig' u) u := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hev : trigPiece m trig =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu_neg] with v hv; simp [trigPiece, not_lt.mpr hv.le]
    have hval : (m : ℝ) * trigPiece (m - 1) trig u - trigPiece (m - 2) trig' u = 0 := by
      simp [trigPiece, not_lt.mpr hu_neg.le]
    rw [hval]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : (m : ℝ) * trigPiece (m - 1) trig 0 - trigPiece (m - 2) trig' 0 = 0 := by
      simp [trigPiece]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hsq : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
        (continuous_abs.pow (m - 1)).continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega : m - 1 ≠ 0)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hsq
    simp only [zero_add, show trigPiece m trig 0 = 0 by simp [trigPiece], sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : 0 < t
    · simp only [trigPiece, ht, ↓reduceIte, abs_mul, abs_pow, abs_of_pos ht]
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      exact mul_le_of_le_one_right (pow_nonneg ht.le _) (hbdd (1 / t))
    · simp [trigPiece, ht]
  · have hev : trigPiece m trig =ᶠ[𝓝 u] fun v ↦ v ^ m * trig (1 / v) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with v hv
      simp only [trigPiece, mem_Ioi.mp hv, ↓reduceIte]
    have hinv : HasDerivAt (fun v : ℝ ↦ 1 / v) (-(1 / u ^ 2)) u := by
      simpa [one_div] using hasDerivAt_inv hu_pos.ne'
    have hprod := (hasDerivAt_pow m u).mul ((hd (1 / u)).comp u hinv)
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Function.comp_def]
    simp only [trigPiece, hu_pos, ↓reduceIte]
    have hm1 : u ^ m * (trig' (1 / u) * -(1 / u ^ 2)) = -(u ^ (m - 2) * trig' (1 / u)) := by
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
      have hm_eq : u ^ m = u ^ (m - 2) * u ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [hm_eq]; field_simp [hu2]
    linarith

private lemma contDiff_trigPiece : ∀ (d m : ℕ), 2 * d + 1 ≤ m →
    ContDiff ℝ d (trigPiece m Real.sin) ∧ ContDiff ℝ d (trigPiece m Real.cos)
  | 0, m, hm => by
      simp only [Nat.cast_zero, contDiff_zero]
      exact ⟨continuous_trigPiece (by omega) Real.continuous_sin Real.abs_sin_le_one,
        continuous_trigPiece (by omega) Real.continuous_cos Real.abs_cos_le_one⟩
  | d + 1, m, hm => by
      have hm3 : 3 ≤ m := by omega
      obtain ⟨hsin1, hcos1⟩ := contDiff_trigPiece d (m - 1) (by omega)
      obtain ⟨hsin2, hcos2⟩ := contDiff_trigPiece d (m - 2) (by omega)
      have hds : ∀ u, HasDerivAt (trigPiece m Real.sin)
          ((m : ℝ) * trigPiece (m - 1) Real.sin u - trigPiece (m - 2) Real.cos u) u :=
        hasDerivAt_trigPiece hm3 Real.hasDerivAt_sin Real.abs_sin_le_one
      have hdc : ∀ u, HasDerivAt (trigPiece m Real.cos)
          ((m : ℝ) * trigPiece (m - 1) Real.cos u - trigPiece (m - 2) (fun z ↦ -Real.sin z) u) u :=
        hasDerivAt_trigPiece hm3 Real.hasDerivAt_cos Real.abs_cos_le_one
      have hneg_sin : trigPiece (m - 2) (fun z ↦ -Real.sin z) = -trigPiece (m - 2) Real.sin := by
        ext u; by_cases hu : 0 < u <;> simp [trigPiece, hu]
      rw [Nat.cast_add, Nat.cast_one]
      refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun u ↦ (hds u).differentiableAt,
        fun h ↦ by simp at h, ?_⟩,
        contDiff_succ_iff_deriv.mpr ⟨fun u ↦ (hdc u).differentiableAt,
        fun h ↦ by simp at h, ?_⟩⟩
      · rw [show deriv (trigPiece m Real.sin) =
          fun u ↦ (m : ℝ) * trigPiece (m - 1) Real.sin u - trigPiece (m - 2) Real.cos u from
          funext fun u ↦ (hds u).deriv]
        exact ((contDiff_const (c := (m : ℝ))).mul hsin1).sub hcos2
      · rw [show deriv (trigPiece m Real.cos) =
          fun u ↦ (m : ℝ) * trigPiece (m - 1) Real.cos u + trigPiece (m - 2) Real.sin u from
          funext fun u ↦ by rw [(hdc u).deriv, hneg_sin]; simp [sub_neg_eq_add]]
        exact ((contDiff_const (c := (m : ℝ))).mul hcos1).add hsin2

private def flatQuartic (u : ℝ) : ℝ := maxZeroPow 4 (u - 1) + maxZeroPow 4 (-u - 1)

private lemma flatQuartic_nonneg (u : ℝ) : 0 ≤ flatQuartic u := by
  dsimp [flatQuartic, maxZeroPow]; positivity

private lemma flatQuartic_eq_zero_iff (u : ℝ) : flatQuartic u = 0 ↔ |u| ≤ 1 := by
  dsimp [flatQuartic, maxZeroPow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (max (u - 1) 0) ^ 4 = 0 :=
      le_antisymm (by linarith [pow_nonneg (le_max_right (-u - 1) 0) 4])
        (pow_nonneg (le_max_right (u - 1) 0) 4)
    have h2 : (max (-u - 1) 0) ^ 4 = 0 := by linarith
    have hu1 : max (u - 1) 0 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h1
    have hu2 : max (-u - 1) 0 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h2
    rw [abs_le]
    exact ⟨by linarith [le_max_left (-u - 1) 0], by linarith [le_max_left (u - 1) 0]⟩
  · obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num

private lemma hasDerivAt_flatQuartic (u : ℝ) :
    HasDerivAt flatQuartic
      (4 * maxZeroPow 3 (u - 1) - 4 * maxZeroPow 3 (-u - 1)) u := by
  have h1 := (hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 4) (u - 1)).comp u
    ((hasDerivAt_id' u).sub_const 1)
  have h2 := (hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 4) (-u - 1)).comp u
    ((hasDerivAt_id' u).neg.sub_const 1)
  exact (h1.add h2).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_deriv_flatQuartic (u : ℝ) :
    HasDerivAt (deriv flatQuartic)
      (12 * maxZeroPow 2 (u - 1) + 12 * maxZeroPow 2 (-u - 1)) u := by
  have heq : deriv flatQuartic = fun v ↦ 4 * maxZeroPow 3 (v - 1) - 4 * maxZeroPow 3 (-v - 1) :=
    funext fun v ↦ (hasDerivAt_flatQuartic v).deriv
  rw [heq]
  have h1 := ((hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 3) (u - 1)).comp u
    ((hasDerivAt_id' u).sub_const 1)).const_mul 4
  have h2 := ((hasDerivAt_maxZeroPow (by norm_num : 2 ≤ 3) (-u - 1)).comp u
    ((hasDerivAt_id' u).neg.sub_const 1)).const_mul 4
  exact (h1.sub h2).congr_deriv (by norm_num; ring)

private lemma convexOn_flatQuartic : ConvexOn ℝ univ flatQuartic := by
  refine convexOn_univ_of_deriv2_nonneg (fun u ↦ (hasDerivAt_flatQuartic u).differentiableAt)
    (fun u ↦ (hasDerivAt_deriv_flatQuartic u).differentiableAt) fun u ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hasDerivAt_deriv_flatQuartic u).deriv]
  dsimp [maxZeroPow]; positivity

private noncomputable def oscS (t : ℝ) : ℝ := trigPiece 8 Real.sin (1 - t)

private noncomputable def oscP (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - flatQuartic (x.ofLp 0) - (x.ofLp 1) ^ 2 -
    ((1 - t) ^ 8 * x.ofLp 0 - (1 / 2 : ℝ) * oscS t) ^ 2

private abbrev oscC (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ oscP t x}

private noncomputable def oscF : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma contDiff_oscP :
    ContDiff ℝ 3 (Function.uncurry oscP) ∧ ∀ t, ContDiff ℝ 3 (oscP t) := by
  have hψ_c3 :=
    (contDiff_maxZeroPow_four.comp (contDiff_id.sub (contDiff_const (c := (1 : ℝ))))).add
      (contDiff_maxZeroPow_four.comp (contDiff_id.neg.sub (contDiff_const (c := (1 : ℝ)))))
  have hs_trig : ContDiff ℝ 3 (trigPiece 8 Real.sin) := by
    simpa only [Nat.cast_ofNat] using (contDiff_trigPiece 3 8 (by norm_num)).1
  have hs_c3 := hs_trig.comp ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)
  have hfst : ContDiff ℝ 3 (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) := contDiff_fst
  have hsnd : ContDiff ℝ 3
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := contDiff_snd
  have hx0 := (contDiff_coord2 0).comp hsnd
  have hx1 := (contDiff_coord2 1).comp hsnd
  have hpen := (((((contDiff_const (c := (1 : ℝ))).sub hfst).pow 8).mul hx0).sub
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (hs_c3.comp hfst))).pow 2
  have hall : ContDiff ℝ 3 (Function.uncurry oscP) := contDiffOn_univ.mp
    (((((contDiff_const (c := (1 : ℝ))).sub (hψ_c3.comp hx0)).sub (hx1.pow 2)).sub
      hpen).contDiffOn.congr fun ⟨t, x⟩ _ ↦ by
        dsimp only [Function.uncurry, oscP, flatQuartic, oscS, Function.comp_apply, id_eq])
  refine ⟨hall, fun t ↦ ?_⟩
  rw [show oscP t = Function.uncurry oscP ∘ fun x ↦ (t, id x) from rfl]
  exact hall.comp ((contDiff_const (c := t)).prodMk contDiff_id)

private lemma concave_and_regular_oscP :
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (oscC t) ∧ Convex ℝ (oscC t) ∧ (interior (oscC t)).Nonempty) ∧
    IsRegularHomotopy oscC oscP := by
  obtain ⟨hp_c3_all, hp_t_c3⟩ := contDiff_oscP
  have hp_conc : ∀ t, ConcaveOn ℝ univ (oscP t) := fun t ↦ ⟨convex_univ,
    fun x _ y _ α β hα hβ hαβ ↦ by
      have c1 := convexOn_flatQuartic.2 (mem_univ (x.ofLp 0)) (mem_univ (y.ofLp 0)) hα hβ hαβ
      have hsq : ∀ u v : ℝ, α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2 = α * β * (u - v) ^ 2 :=
        fun u v ↦ calc α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2
            = (α + β) * (α * u ^ 2 + β * v ^ 2) - (α * u + β * v) ^ 2 := by rw [hαβ, one_mul]
          _ = α * β * (u - v) ^ 2 := by ring
      simp only [oscP, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at c1 ⊢
      generalize (1 - t) ^ 8 = c, oscS t = s
      set u := c * x.ofLp 0 - 1 / 2 * s
      set v := c * y.ofLp 0 - 1 / 2 * s
      have hlin : c * (α * x.ofLp 0 + β * y.ofLp 0) - 1 / 2 * s = α * u + β * v := calc
        _ = c * (α * x.ofLp 0 + β * y.ofLp 0) - (α + β) * (1 / 2 * s) := by rw [hαβ, one_mul]
        _ = α * u + β * v := by simp only [u, v]; ring
      rw [hlin]
      linarith [hαβ, c1, mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x.ofLp 1 - y.ofLp 1)),
        mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u - v)),
        hsq (x.ofLp 1) (y.ofLp 1), hsq u v]⟩
  have hs_le_one : ∀ t ∈ Icc (0 : ℝ) 1, |oscS t| ≤ 1 := fun t ht ↦ by
    dsimp [oscS, trigPiece]; split_ifs with h
    · rw [abs_mul, abs_pow, abs_of_pos h]
      exact (mul_le_of_le_one_right (pow_nonneg h.le 8) (Real.abs_sin_le_one _)).trans
        (pow_le_one₀ h.le (by linarith [ht.1]))
    · norm_num
  have hp_zero_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < oscP t 0 := fun t ht ↦ by
    have hψ0 : flatQuartic 0 = 0 := (flatQuartic_eq_zero_iff 0).mpr (by norm_num)
    have hs2 : (oscS t) ^ 2 ≤ 1 := by have := hs_le_one t ht; nlinarith [abs_le.mp this]
    simp only [oscP, WithLp.ofLp_zero, Pi.zero_apply, hψ0]; nlinarith
  have hC_props : ∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact (oscC t) ∧ Convex ℝ (oscC t) ∧ (interior (oscC t)).Nonempty := fun t ht ↦ by
    have hconv : Convex ℝ (oscC t) := fun x hx y hy α β hα hβ hαβ ↦ by
      have h := (hp_conc t).2 (mem_univ x) (mem_univ y) hα hβ hαβ
      change 0 ≤ oscP t x at hx; change 0 ≤ oscP t y at hy; change 0 ≤ oscP t (α • x + β • y)
      simp only [smul_eq_mul] at h; nlinarith
    have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (oscC t) :=
      mem_interior.mpr ⟨{x | 0 < oscP t x}, fun y (hy : 0 < oscP t y) ↦ (hy.le : 0 ≤ oscP t y),
        isOpen_lt continuous_const (hp_t_c3 t).continuous, hp_zero_pos t ht⟩
    have hcomp : IsCompact (oscC t) := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
        (isClosed_le continuous_const (hp_t_c3 t).continuous) fun x hx ↦ ?_
      change 0 ≤ oscP t x at hx; dsimp only [oscP] at hx
      have hψ_le : flatQuartic (x.ofLp 0) ≤ 1 := by
        nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg ((1 - t) ^ 8 * x.ofLp 0 - (1 / 2 : ℝ) * oscS t)]
      have hx1_sq : (x.ofLp 1) ^ 2 ≤ 1 := by
        nlinarith [flatQuartic_nonneg (x.ofLp 0),
          sq_nonneg ((1 - t) ^ 8 * x.ofLp 0 - (1 / 2 : ℝ) * oscS t)]
      have hx0_abs : |x.ofLp 0| ≤ 2 := by
        by_contra hgt; push Not at hgt
        rcases lt_or_gt_of_ne (by intro heq; rw [heq, abs_zero] at hgt; linarith : x.ofLp 0 ≠ 0)
          with hneg | hpos
        · rw [abs_of_neg hneg] at hgt
          have hpow : 1 < (max (-x.ofLp 0 - 1) 0) ^ 4 :=
            one_lt_pow₀ (lt_max_of_lt_left (by linarith)) (by norm_num)
          dsimp [flatQuartic, maxZeroPow] at hψ_le
          linarith [pow_nonneg (le_max_right (x.ofLp 0 - 1) 0) 4]
        · rw [abs_of_pos hpos] at hgt
          have hpow : 1 < (max (x.ofLp 0 - 1) 0) ^ 4 :=
            one_lt_pow₀ (lt_max_of_lt_left (by linarith)) (by norm_num)
          dsimp [flatQuartic, maxZeroPow] at hψ_le
          linarith [pow_nonneg (le_max_right (-x.ofLp 0 - 1) 0) 4]
      rw [mem_closedBall, dist_zero_right]
      have hns : ‖x‖ ^ 2 ≤ 3 ^ 2 := by rw [norm_sq_fin2]; nlinarith [abs_le.mp hx0_abs]
      nlinarith [norm_nonneg x]
    exact ⟨hcomp, hconv, ⟨0, hint⟩⟩
  have hfront_eq : ∀ t ∈ Icc (0 : ℝ) 1, (∀ x, oscP t x = 0 → ∇ (oscP t) x ≠ 0) ∧
      frontier (oscC t) = {x | oscP t x = 0} := fun t ht ↦ by
    have hgrad_ne : ∀ x, oscP t x = 0 → ∇ (oscP t) x ≠ 0 := fun x hx0 hg0 ↦ by
      have hle := concaveOn_le_inner_gradient ((hp_t_c3 t).of_le (by norm_num)) (hp_conc t)
        (mem_univ x) (mem_univ 0)
      rw [hx0, sub_zero, hg0, inner_zero_left] at hle; linarith [hp_zero_pos t ht]
    refine ⟨hgrad_ne, Subset.antisymm (fun x hx ↦ ?_) (fun x hx0 ↦ ?_)⟩
    · have hx_ge : 0 ≤ oscP t x :=
        closure_minimal Subset.rfl (isClosed_le continuous_const (hp_t_c3 t).continuous) hx.1
      have hx_not_pos : ¬ 0 < oscP t x := fun hpos ↦ hx.2 (mem_interior.mpr
        ⟨{y | 0 < oscP t y}, fun y (hy : 0 < oscP t y) ↦ (hy.le : 0 ≤ oscP t y),
          isOpen_lt continuous_const (hp_t_c3 t).continuous, hpos⟩)
      exact le_antisymm (not_lt.mp hx_not_pos) hx_ge
    · change oscP t x = 0 at hx0
      refine ⟨subset_closure (show 0 ≤ oscP t x by linarith), fun hint ↦ ?_⟩
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
      have hg_ne := hgrad_ne x hx0
      have hd : HasDerivAt (fun θ : ℝ ↦ oscP t (x - θ • ∇ (oscP t) x))
          (-‖∇ (oscP t) x‖ ^ 2) 0 := by
        have hline : HasDerivAt (fun θ : ℝ ↦ x - θ • ∇ (oscP t) x) (-∇ (oscP t) x) 0 := by
          simpa [sub_eq_add_neg] using
            (((hasDerivAt_id' (0 : ℝ)).smul_const (∇ (oscP t) x)).neg).const_add x
        have hfd : HasFDerivAt (oscP t) (fderiv ℝ (oscP t) x) (x - (0 : ℝ) • ∇ (oscP t) x) := by
          simpa using ((hp_t_c3 t).differentiable (by norm_num) x).hasFDerivAt
        refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
        rw [← inner_gradient_eq_fderiv_obj, inner_neg_right, real_inner_self_eq_norm_sq]
      have hneg_d : -‖∇ (oscP t) x‖ ^ 2 < 0 := neg_neg_of_pos (pow_pos (norm_pos_iff.mpr hg_ne) 2)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (Iio_mem_nhds hneg_d)))
      let θ : ℝ := min (δ / 2) (ε / (2 * (‖∇ (oscP t) x‖ + 1)))
      have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) (div_pos hε_pos (by positivity))
      have hsl := hδ_lt (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)) hθ_pos.ne'
      simp only [zero_add, zero_smul, sub_zero, hx0, smul_eq_mul] at hsl
      have hpt_neg : oscP t (x - θ • ∇ (oscP t) x) < 0 := by
        by_contra hge; push Not at hge; linarith [mul_nonneg (inv_nonneg.mpr hθ_pos.le) hge]
      have hmem_C : x - θ • ∇ (oscP t) x ∈ oscC t := interior_subset (hε_ball (by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos hθ_pos]
        calc θ * ‖∇ (oscP t) x‖
            ≤ (ε / (2 * (‖∇ (oscP t) x‖ + 1))) * ‖∇ (oscP t) x‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < (ε / (2 * (‖∇ (oscP t) x‖ + 1))) * (2 * (‖∇ (oscP t) x‖ + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [norm_nonneg (∇ (oscP t) x)])
                (div_pos hε_pos (by positivity))
          _ = ε := div_mul_cancel₀ ε (by positivity)))
      exact hpt_neg.not_ge hmem_C
  refine ⟨hC_props, ?_⟩
  rw [isRegularHomotopy_iff, isSmoothDescriptionHomotopy_iff]
  refine ⟨⟨(hp_c3_all.of_le (by norm_num)).contDiffOn, fun t ht ↦ ?_⟩,
    fun tStar _ ε _ a _ _ hp0 t ht ↦ by rw [(hfront_eq t ht.2).2]; exact hp0 t ht⟩
  rw [isSmoothDescription_iff]
  refine ⟨(hp_t_c3 t).of_le (by norm_num), fun x hx ↦ ?_⟩
  rw [(hfront_eq t ht).2] at hx
  exact ⟨hx, (hfront_eq t ht).1 x hx⟩

private lemma hessianStrictConcave_oscP {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) : IsHessianStrictConcaveAt (oscP t) x := by
  have hp_t_c3 : ContDiff ℝ 3 (oscP t) := contDiff_oscP.2 t
  have hp_fd : ∀ y, HasFDerivAt (oscP t)
      ((-(deriv flatQuartic (y.ofLp 0) +
          2 * (1 - t) ^ 8 * ((1 - t) ^ 8 * y.ofLp 0 - (1 / 2 : ℝ) * oscS t))) •
        innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (-(2 * y.ofLp 1)) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) y := fun y ↦ by
    have hdψ := ((hasDerivAt_flatQuartic (y.ofLp 0)).hasFDerivAt.comp y (hasFDerivAt_coord2 0 y))
    have hdx1 := (hasFDerivAt_coord2 1 y).pow 2
    have hlin := (((hasFDerivAt_coord2 0 y).const_mul ((1 - t) ^ 8)).sub
      (hasFDerivAt_const ((1 / 2 : ℝ) * oscS t) y)).pow 2
    refine (((hasFDerivAt_const (1 : ℝ) y).sub hdψ).sub hdx1 |>.sub hlin).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [(hasDerivAt_flatQuartic (y.ofLp 0)).deriv, pow_one, ContinuousLinearMap.comp_apply]; ring
  have hp_gr : ∀ y, ∇ (oscP t) y =
      (-(deriv flatQuartic (y.ofLp 0) +
          2 * (1 - t) ^ 8 * ((1 - t) ^ 8 * y.ofLp 0 - (1 / 2 : ℝ) * oscS t))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-(2 * y.ofLp 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun y ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_eq_fderiv_obj, (hp_fd y).fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.single]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (oscP t)) x :=
    (hp_t_c3.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let c00 : ℝ := -(deriv (deriv flatQuartic) (x.ofLp 0) + 2 * (1 - t) ^ 16)
  have hg_fd : HasFDerivAt (∇ (oscP t))
      ((c00 • (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ((-2 : ℝ) • (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
    have hd00 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -(deriv flatQuartic (y.ofLp 0) +
          2 * (1 - t) ^ 8 * ((1 - t) ^ 8 * y.ofLp 0 - (1 / 2 : ℝ) * oscS t)))
        (c00 • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x := by
      have hdd := (hasDerivAt_deriv_flatQuartic (x.ofLp 0)).hasFDerivAt.comp x
        (hasFDerivAt_coord2 0 x)
      have hd_aff := (((hasFDerivAt_coord2 0 x).const_mul ((1 - t) ^ 8)).sub
        (hasFDerivAt_const ((1 / 2 : ℝ) * oscS t) x)).const_mul (2 * (1 - t) ^ 8)
      refine (hdd.add hd_aff).neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [c00, (hasDerivAt_deriv_flatQuartic (x.ofLp 0)).deriv,
        ContinuousLinearMap.comp_apply]; ring
    have hd11 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2 * y.ofLp 1))
        ((-2 : ℝ) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x :=
      ((hasFDerivAt_coord2 1 x).const_mul 2).neg.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact ((hd00.smul_const _).add (hd11.smul_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ hp_gr y)
  have hH : Optimization.hessianMatrix (oscP t) x = !![c00, 0; 0, -2] := by
    ext i j; rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff i j, hg_fd.fderiv]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, EuclideanSpace.inner_single_left]
  have hc00_neg : c00 < 0 := by
    have hd2_ge : 0 ≤ deriv (deriv flatQuartic) (x.ofLp 0) := by
      rw [(hasDerivAt_deriv_flatQuartic (x.ofLp 0)).deriv]; dsimp [maxZeroPow]; positivity
    have ht_pos : 0 < (1 - t) ^ 16 := pow_pos (sub_pos.mpr ht.2) 16
    dsimp [c00]; linarith
  rw [isHessianStrictConcaveAt_iff_dotProduct_neg (hp_t_c3.of_le (by norm_num)).contDiffAt]
  intro v hv; rw [hH]
  have hv_ne : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (by ext i; fin_cases i <;> simp [hall])
  have hq : v.ofLp ⬝ᵥ (!![c00, 0; 0, -2] *ᵥ v.ofLp) =
      c00 * (v.ofLp 0) ^ 2 - 2 * (v.ofLp 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hq]
  rcases hv_ne with h0 | h1
  · have : 0 < (v.ofLp 0) ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (v.ofLp 1)]
  · have : 0 < (v.ofLp 1) ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (v.ofLp 0)]

private lemma isMaxOn_oscC {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let xOpt := planePt ((1 / 2 : ℝ) * Real.sin (1 / (1 - t))) 1
    xOpt ∈ oscC t ∧ IsMaxOn oscF (oscC t) xOpt ∧
      ∀ y ∈ oscC t, IsMaxOn oscF (oscC t) y → y = xOpt := by
  intro xOpt
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hs_eq : oscS t = (1 - t) ^ 8 * Real.sin (1 / (1 - t)) := by simp [oscS, trigPiece, ht_pos]
  have hψ_opt : flatQuartic (xOpt.ofLp 0) = 0 := (flatQuartic_eq_zero_iff _).mpr (by
    rw [planePt_ofLp_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_sin_le_one (1 / (1 - t))])
  have hp_opt : oscP t xOpt = 0 := by
    dsimp [oscP]; rw [hψ_opt, planePt_ofLp_zero, planePt_ofLp_one, hs_eq]
    generalize (1 - t) ^ 8 = c; ring
  have hxOpt_C : xOpt ∈ oscC t := by change 0 ≤ oscP t xOpt; rw [hp_opt]
  have hxOpt_max : IsMaxOn oscF (oscC t) xOpt := by
    rw [isMaxOn_iff]; intro y hy
    change 0 ≤ oscP t y at hy; dsimp only [oscP] at hy
    have hy1_sq : (y.ofLp 1) ^ 2 ≤ 1 := by
      nlinarith [flatQuartic_nonneg (y.ofLp 0),
        sq_nonneg ((1 - t) ^ 8 * y.ofLp 0 - (1 / 2 : ℝ) * oscS t)]
    change oscF y ≤ oscF xOpt
    simp [oscF, xOpt, EuclideanSpace.inner_single_left, planePt_ofLp_one]; nlinarith
  refine ⟨hxOpt_C, hxOpt_max, fun y hy hy_max ↦ ?_⟩
  have hy1_ge : 1 ≤ y.ofLp 1 := by
    have hm := isMaxOn_iff.mp hy_max xOpt hxOpt_C
    simpa [oscF, EuclideanSpace.inner_single_left, xOpt, planePt_ofLp_one] using hm
  change 0 ≤ oscP t y at hy; dsimp only [oscP] at hy
  have hψ_nn := flatQuartic_nonneg (y.ofLp 0)
  have hpen_sq : ((1 - t) ^ 8 * y.ofLp 0 - (1 / 2 : ℝ) * oscS t) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (sq_nonneg _)
  have hy1_eq : y.ofLp 1 = 1 := le_antisymm (by nlinarith [sq_nonneg (y.ofLp 1 - 1)]) hy1_ge
  have hpen0 : (1 - t) ^ 8 * (y.ofLp 0 - (1 / 2 : ℝ) * Real.sin (1 / (1 - t))) = 0 := by
    have h0 := sq_eq_zero_iff.mp hpen_sq; rw [hs_eq] at h0; linarith
  have hy0_eq : y.ofLp 0 = (1 / 2 : ℝ) * Real.sin (1 / (1 - t)) := by
    linarith [(mul_eq_zero.mp hpen0).resolve_left (pow_ne_zero 8 ht_pos.ne')]
  ext i; fin_cases i <;> [exact hy0_eq; exact hy1_eq]

/-- Explicit genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses
of the linear homotopy trajectory theorem (`existsUnique_optimal_homotopy_path_Ico`), including a
$C^3$ regular homotopy `(C, p)` of nonempty-interior compact convex sets with `p t`
Hessian-strictly-concave everywhere on `ℝ²` for all `t ∈ [0, 1)`, for which the unique optimal path
oscillates as `t → 1⁻` and has no limit at `t = 1`. -/
theorem oscillating_homotopy_no_limit_at_one :
    ∃ (C : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (a₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty) ∧
      IsRegularHomotopy C p ∧
      ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2), IsHessianStrictConcaveAt (p t) x) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x) ∧
      (∇ (f : EuclideanSpace ℝ (Fin 2) → ℝ) 0).ofLp 1 ≠ 0 ∧
      (a₀ ∈ C 0 ∧ IsMaxOn f (C 0) a₀) ∧
      (∀ a : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) →
        ¬ ∃ a₁ : EuclideanSpace ℝ (Fin 2), Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁)) := by
  obtain ⟨hC_props, hreg⟩ := concave_and_regular_oscP
  have hfk : (∇ (oscF : EuclideanSpace ℝ (Fin 2) → ℝ) 0).ofLp 1 ≠ 0 := by
    have hinner : ⟪∇ (oscF : EuclideanSpace ℝ (Fin 2) → ℝ) 0,
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [inner_gradient_eq_fderiv_obj, oscF.fderiv]
      simp [oscF, EuclideanSpace.single]
    rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] at hinner
    rw [hinner]; exact one_ne_zero
  have h0 := isMaxOn_oscC (left_mem_Ico.mpr zero_lt_one)
  refine ⟨oscC, oscP, oscF, planePt ((1 / 2 : ℝ) * Real.sin (1 / (1 - 0))) 1,
    hC_props, hreg, contDiff_oscP.1.contDiffOn,
    fun t ht x ↦ hessianStrictConcave_oscP ht x,
    fun t ht x _ ↦ (hessianStrictConcave_oscP ht x).isStrictlyQuasiConcaveAt,
    hfk, ⟨h0.1, h0.2.1⟩, fun a ha ⟨a₁, htend⟩ ↦ ?_⟩
  have htend0 : Tendsto (fun t ↦ (a t).ofLp 0) (𝓝[<] (1 : ℝ)) (𝓝 (a₁.ofLp 0)) := by
    have h := ((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.tendsto a₁).comp
      htend
    simpa [Function.comp_def, EuclideanSpace.inner_single_left] using h
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hseq_tend : ∀ c ≥ (0 : ℝ),
      Tendsto (fun m : ℕ ↦ 1 - 1 / (c + (m + 1 : ℕ) * (2 * Real.pi))) atTop (𝓝[<] 1) := by
    intro c hc
    have hc_pos : ∀ m : ℕ, 1 < c + (m + 1 : ℕ) * (2 * Real.pi) := fun m ↦ by
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun m ↦ ?_⟩
    · have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (c + (m + 1 : ℕ) * (2 * Real.pi)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun m ↦ by push_cast; linarith)
          ((tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
              (by positivity : (0 : ℝ) < 2 * Real.pi)))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    · simp only [mem_Iio]; linarith [div_pos zero_lt_one (zero_lt_one.trans (hc_pos m))]
  have hval_seq : ∀ (c s : ℝ), 0 ≤ c → Real.sin c = s →
      Tendsto (fun m : ℕ ↦ (a (1 - 1 / (c + (m + 1 : ℕ) * (2 * Real.pi)))).ofLp 0)
        atTop (𝓝 ((1 / 2 : ℝ) * s)) := fun c s hc hsin ↦ by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    let tm : ℝ := 1 - 1 / (c + (m + 1 : ℕ) * (2 * Real.pi))
    have hden : 1 < c + (m + 1 : ℕ) * (2 * Real.pi) := by
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have htm : tm ∈ Ico (0 : ℝ) 1 := ⟨by linarith [div_le_one_of_le₀ hden.le (by positivity)],
      by linarith [div_pos zero_lt_one (zero_lt_one.trans hden)]⟩
    have heq := (isMaxOn_oscC htm).2.2 (a tm) (ha tm htm).1 (ha tm htm).2
    change (1 / 2 : ℝ) * s = (a tm).ofLp 0
    rw [heq, planePt_ofLp_zero]
    have harg : 1 / (1 - tm) = c + (m + 1 : ℕ) * (2 * Real.pi) := by
      have hsub : 1 - tm = 1 / (c + (m + 1 : ℕ) * (2 * Real.pi)) := by dsimp [tm]; ring
      rw [hsub, one_div_one_div]
    rw [harg, Real.sin_add_nat_mul_two_pi, hsin]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have heq1 : a₁.ofLp 0 = (1 / 2 : ℝ) * 1 := tendsto_nhds_unique
    (htend0.comp (hseq_tend (Real.pi / 2) (by positivity)))
    (hval_seq (Real.pi / 2) 1 (by positivity) Real.sin_pi_div_two)
  have heq2 : a₁.ofLp 0 = (1 / 2 : ℝ) * (-1) := tendsto_nhds_unique
    (htend0.comp (hseq_tend (3 * Real.pi / 2) (by positivity)))
    (hval_seq (3 * Real.pi / 2) (-1) (by positivity) hsin3)
  linarith

/-! ### 5. Closest-Point Distance Homotopy and Log-Sum-Exp Smooth Convex Body -/

/-- Objective homotopy `f_t(x) = (1 - t) ⟨w, x⟩ - t ‖x - y‖` interpolating between a linear
functional `⟨w, ·⟩` at `t = 0` and negative Euclidean distance `-‖· - y‖` at `t = 1`. -/
noncomputable def distHomotopyObj {n : ℕ} (w y : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - t) * ⟪w, x⟫_ℝ - t * ‖x - y‖

/-- Definitional equation for `distHomotopyObj`. -/
theorem distHomotopyObj_def {n : ℕ} (w y : EuclideanSpace ℝ (Fin n)) :
    distHomotopyObj w y = fun t x ↦ (1 - t) * ⟪w, x⟫_ℝ - t * ‖x - y‖ := by rfl

/-- Evaluation formula for `distHomotopyObj`. -/
@[simp, grind =]
theorem distHomotopyObj_apply {n : ℕ} (w y : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    distHomotopyObj w y t x = (1 - t) * ⟪w, x⟫_ℝ - t * ‖x - y‖ := by rfl

/-- At `t = 0`, for any nonzero `w`, `‖w‖⁻¹ • w` is the unique maximizer of `distHomotopyObj w y 0`
over `{x | 0 ≤ 1 - ‖x‖ ^ 2}`. -/
theorem isMaxOn_distHomotopyObj_zero {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    let C₀ : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ 1 - ‖x‖ ^ 2}
    ‖w‖⁻¹ • w ∈ C₀ ∧ IsMaxOn (distHomotopyObj w y 0) C₀ (‖w‖⁻¹ • w) ∧
      ∀ x ∈ C₀, IsMaxOn (distHomotopyObj w y 0) C₀ x → x = ‖w‖⁻¹ • w := by
  intro C₀
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have ha₀_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have ha₀_mem : ‖w‖⁻¹ • w ∈ C₀ := by simp [C₀, ha₀_norm]
  have hval_a₀ : distHomotopyObj w y 0 (‖w‖⁻¹ • w) = ‖w‖ := by
    rw [distHomotopyObj_apply, sub_zero, one_mul, zero_mul, sub_zero, inner_smul_right,
      real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  have ha₀_max : IsMaxOn (distHomotopyObj w y 0) C₀ (‖w‖⁻¹ • w) := by
    rw [isMaxOn_iff]; intro x hx
    have hx_norm : ‖x‖ ≤ 1 := by
      nlinarith [norm_nonneg x, (by simpa [C₀] using hx : ‖x‖ ^ 2 ≤ 1)]
    rw [hval_a₀, distHomotopyObj_apply, sub_zero, one_mul, zero_mul, sub_zero]
    exact (real_inner_le_norm w x).trans (mul_le_of_le_one_right hnorm_pos.le hx_norm)
  refine ⟨ha₀_mem, ha₀_max, fun x hx hx_max ↦ ?_⟩
  have h1 : ‖x‖ ^ 2 ≤ 1 := by simpa [C₀] using hx
  have hge : ‖w‖ ≤ ⟪w, x⟫_ℝ := by
    have hm := isMaxOn_iff.mp hx_max (‖w‖⁻¹ • w) ha₀_mem
    rw [hval_a₀, distHomotopyObj_apply] at hm; linarith
  have hdiff_zero : ‖x - ‖w‖⁻¹ • w‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real, ha₀_norm, one_pow, inner_smul_right, real_inner_comm w x]
    have h2 : 1 ≤ ‖w‖⁻¹ * ⟪w, x⟫_ℝ := (le_inv_mul_iff₀ hnorm_pos).mpr (by linarith)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))

/-- For every `t ∈ [0, 1]`, `distHomotopyObj w y t` is concave on `univ`. -/
theorem concaveOn_distHomotopyObj {n : ℕ} (w y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ univ (distHomotopyObj w y t) := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
  have hshift : (a • u + b • v) - y = a • (u - y) + b • (v - y) := calc
    (a • u + b • v) - y = (a • u + b • v) - (a + b) • y := by rw [hab, one_smul]
    _ = a • (u - y) + b • (v - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hn : ‖(a • u + b • v) - y‖ ≤ a * ‖u - y‖ + b * ‖v - y‖ := by
    rw [hshift]
    simpa [smul_eq_mul] using (convexOn_norm convex_univ).2 (mem_univ _) (mem_univ _) ha hb hab
  simp only [distHomotopyObj_apply, inner_add_right, inner_smul_right, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn ht.1]⟩

/-- On `[0, 1] × {y}ᶜ`, `Function.uncurry (distHomotopyObj w y)` is smooth (`ContDiffOn ℝ ∞`, and
in particular `ContDiffOn ℝ 3`). -/
theorem contDiffOn_distHomotopyObj {n : ℕ} (w y : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 3 (Function.uncurry (distHomotopyObj w y))
      (Icc (0 : ℝ) 1 ×ˢ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hlin : ContDiff ℝ 3 (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - tx.1) * ⟪w, tx.2⟫_ℝ) :=
    (contDiff_const.sub contDiff_fst).mul ((innerSL ℝ w).contDiff.comp contDiff_snd)
  have hnorm : ContDiffOn ℝ 3 (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖tx.2 - y‖)
      (Icc (0 : ℝ) 1 ×ˢ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := fun tx htx ↦ by
    have hne : tx.2 - y ≠ 0 := sub_ne_zero.mpr htx.2
    exact (((contDiff_snd.sub (contDiff_const (c := y))).contDiffAt.norm ℝ hne)).contDiffWithinAt
  exact (hlin.contDiffOn.sub (contDiffOn_fst.mul hnorm)).congr fun ⟨t, x⟩ _ ↦ rfl

/-- The four planar exponent vectors `b₁, b₂, b₃, b₄ ∈ ℝ²` of the log-sum-exp target domain. -/
noncomputable def example20B : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 2]
  | 1 => WithLp.toLp 2 ![-8 / 5, 8 / 5]
  | 2 => WithLp.toLp 2 ![-3 / 5, 6 / 5]
  | 3 => WithLp.toLp 2 ![0, -6 / 5]

/-- Definitional equation for `example20B`. -/
theorem example20B_def : example20B = fun k : Fin 4 ↦ match k with
  | 0 => WithLp.toLp 2 ![2, 2]
  | 1 => WithLp.toLp 2 ![-8 / 5, 8 / 5]
  | 2 => WithLp.toLp 2 ![-3 / 5, 6 / 5]
  | 3 => WithLp.toLp 2 ![0, -6 / 5] := by rfl

/-- Coordinate values of `example20B`. -/
@[simp, grind =]
theorem example20B_apply (k : Fin 4) : example20B k = match k with
  | 0 => WithLp.toLp 2 ![2, 2]
  | 1 => WithLp.toLp 2 ![-8 / 5, 8 / 5]
  | 2 => WithLp.toLp 2 ![-3 / 5, 6 / 5]
  | 3 => WithLp.toLp 2 ![0, -6 / 5] := by cases k with | mk v h => interval_cases v <;> rfl

/-- The log-sum-exp target domain function `p₁(x) = 5 - log (∑_{k=1}^4 exp ⟨b_k, x⟩)`. -/
noncomputable def example20P1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  5 - Real.log (∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ)

/-- Definitional equation for `example20P1`. -/
theorem example20P1_def :
    example20P1 = fun x ↦ 5 - Real.log (∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ) := by rfl

/-- Evaluation formula for `example20P1`. -/
@[simp, grind =]
theorem example20P1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example20P1 x = 5 - Real.log (∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ) := by rfl

/-- The initial linear direction `w = (-1, 1)` of the planar closest-point example. -/
noncomputable def example20W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]

/-- Definitional equation for `example20W`. -/
theorem example20W_def : example20W = WithLp.toLp 2 ![-1, 1] := by rfl

/-- Coordinate access for `example20W`. -/
@[simp, grind =]
theorem example20W_ofLp (i : Fin 2) : example20W.ofLp i = (![-1, 1] : Fin 2 → ℝ) i := by rfl

/-- The query point `y = (-6, 5/2)` whose Euclidean distance to `C₁` is minimized. -/
noncomputable def example20Y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, 5 / 2]

/-- Definitional equation for `example20Y`. -/
theorem example20Y_def : example20Y = WithLp.toLp 2 ![-6, 5 / 2] := by rfl

/-- Coordinate access for `example20Y`. -/
@[simp, grind =]
theorem example20Y_ofLp (i : Fin 2) : example20Y.ofLp i = (![-6, 5 / 2] : Fin 2 → ℝ) i := by rfl

/-- `example20P1` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_example20P1 : ContDiff ℝ ∞ example20P1 := by
  have hsum : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ) :=
    ContDiff.sum fun k _ ↦ Real.contDiff_exp.comp (innerSL ℝ (example20B k)).contDiff
  have hpos : ∀ x, ∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ ≠ 0 := fun x ↦
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  exact (contDiff_const (c := (5 : ℝ))).sub
    (contDiff_iff_contDiffAt.mpr fun x ↦ (hsum.contDiffAt).log (hpos x))

/-- `example20P1` is concave on `ℝ²`. -/
theorem concaveOn_example20P1 : ConcaveOn ℝ univ example20P1 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 4 → ℝ) :=
    LinearMap.pi fun k ↦ (innerSL ℝ (example20B k)).toLinearMap
  have hlse : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Finset.univ : Finset (Fin 4)).logSumExp (L x)) :=
    (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset (Fin 4)))
      Finset.univ_nonempty).comp_linearMap L
  have heq : example20P1 = fun x ↦ 5 + -((Finset.univ : Finset (Fin 4)).logSumExp (L x)) := by
    ext x; simp [example20P1_apply, Finset.logSumExp_def, L, sub_eq_add_neg]
  rw [heq]
  exact (concaveOn_const (5 : ℝ) convex_univ).add hlse.neg

/-- At the origin `0 ∈ ℝ²`, `0 < example20P1 0`. -/
theorem example20P1_zero_pos : 0 < example20P1 0 := by
  rw [example20P1_apply]
  simp only [inner_zero_right, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4_lt : (4 : ℝ) < Real.exp 5 := calc
    (4 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2_le 5
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog_lt : Real.log 4 < 5 := by
    rw [← Real.log_exp 5]; exact Real.log_lt_log (by norm_num) h4_lt
  norm_num at hlog_lt ⊢; linarith

/-- The superlevel set `C₁ = {x | 0 ≤ example20P1 x}` is compact. -/
theorem isCompact_example20C1 : IsCompact {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20).of_isClosed_subset
    (isClosed_le continuous_const contDiff_example20P1.continuous) fun x hx ↦ ?_
  have hlse_le : (Finset.univ : Finset (Fin 4)).logSumExp (fun k ↦ ⟪example20B k, x⟫_ℝ) ≤ 5 := by
    rw [Finset.logSumExp_def]; change 0 ≤ example20P1 x at hx
    rw [example20P1_apply] at hx; linarith
  have hk_le : ∀ k : Fin 4, ⟪example20B k, x⟫_ℝ ≤ 5 := fun k ↦
    (Finset.le_logSumExp (fun j ↦ ⟪example20B j, x⟫_ℝ) (Finset.mem_univ k)).trans hlse_le
  have h0 := hk_le 0; have h1 := hk_le 1; have h3 := hk_le 3
  simp only [example20B_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, cons_val_zero, cons_val_one] at h0 h1 h3
  have hx1_bds : -25 / 6 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 45 / 16 := ⟨by linarith, by linarith⟩
  have hx0_bds : -175 / 24 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 20 / 3 := ⟨by linarith, by linarith⟩
  rw [mem_closedBall, dist_zero_right]
  have hns : ‖x‖ ^ 2 ≤ 20 ^ 2 := by rw [norm_sq_fin2]; nlinarith
  nlinarith [norm_nonneg x]

/-- The point `example20Y = (-6, 5/2)` lies strictly outside `C₁ = {x | 0 ≤ example20P1 x}`
(`example20P1 example20Y < 0`). -/
theorem example20Y_notMem_example20C1 :
    example20Y ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} := by
  change ¬ 0 ≤ example20P1 example20Y; rw [not_le]
  have h1 : ⟪example20B 1, example20Y⟫_ℝ = 68 / 5 := by
    simp [example20B_apply, example20Y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  have hlse : (68 / 5 : ℝ) ≤
      (Finset.univ : Finset (Fin 4)).logSumExp (fun k ↦ ⟪example20B k, example20Y⟫_ℝ) := by
    rw [← h1]
    exact Finset.le_logSumExp (fun k ↦ ⟪example20B k, example20Y⟫_ℝ) (Finset.mem_univ 1)
  rw [Finset.logSumExp_def] at hlse; rw [example20P1_apply]; linarith

end Papers.arxiv_2403_02095
