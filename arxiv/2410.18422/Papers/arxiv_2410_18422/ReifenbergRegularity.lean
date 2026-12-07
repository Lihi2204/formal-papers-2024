module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v2),
   https://arxiv.org/abs/2410.18422v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_18422.Defs
public import Papers.arxiv_2410_18422.TrappedBoundary

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quantitative Reifenberg Regularity (Proposition 1)

Local rotated $C^{1,\gamma}$ graph criterion and Proposition 1 (David–Kenig–Toro,
Proposition 9.1) from Section 1 of Emily Casey, *"Quantitative control on the Carleson
$\varepsilon$-function determines regularity"*, `arXiv:2410.18422v2`: a 1-dimensional vanishing
Reifenberg-flat set $\Gamma \subseteq \mathbb{R}^2$ with Jones $\beta$-number decay
$\beta(x, r) \le C_K r^\gamma$ ($0 < \gamma \le 1$) on compact subsets is a $C^{1,\gamma}$
1-dimensional submanifold of $\mathbb{R}^2$.

## Main declarations
- `isC1HolderSubmanifoldOne_of_local_graph`: local rotated $C^{1,\gamma}$ graph criterion.
- `isC1HolderSubmanifoldOne_of_vanishingReifenbergFlat_jonesBeta`: Proposition 1.

## Source correspondence
- `main.tex`, Section 1 (lines 306–313):
  - `\label{prop: DKT}`: `isC1HolderSubmanifoldOne_of_vanishingReifenbergFlat_jonesBeta`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2410_18422

open Filter Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Local rotated $C^{1,\gamma}$ graph criterion -/

private lemma holderOnWith_of_clm_affine {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C r : ℝ≥0} {s : Set X} {I : Set ℝ} {φ : X → ℝ} {d : ℝ → ℝ} {f : X → E →L[ℝ] F}
    (hd : HolderOnWith C r d I) (hφI : ∀ x ∈ s, φ x ∈ I)
    (hφL : ∀ x ∈ s, ∀ y ∈ s, dist (φ x) (φ y) ≤ dist x y)
    (A B : E →L[ℝ] F) (hB : ∀ v, ‖B v‖ ≤ ‖v‖) (hf : ∀ x ∈ s, f x = A + d (φ x) • B) :
    HolderOnWith C r f s := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq C]
  have hnorm : dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by
    rw [hf x hx, hf y hy, dist_eq_norm, show (A + d (φ x) • B) - (A + d (φ y) • B) =
      (d (φ x) - d (φ y)) • B by ext v; simp [sub_smul], norm_smul, Real.norm_eq_abs]
    have hBop : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound B zero_le_one fun v ↦ by
      simpa using hB v
    have hdxy := hd.dist_le (hφI x hx) (hφI y hy); have hφxy := hφL x hx y hy
    calc |d (φ x) - d (φ y)| * ‖B‖ ≤ |d (φ x) - d (φ y)| * 1 := by gcongr
      _ = dist (d (φ x)) (d (φ y)) := by rw [mul_one, Real.dist_eq]
      _ ≤ (C : ℝ) * dist (φ x) (φ y) ^ (r : ℝ) := hdxy
      _ ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by gcongr
  exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq
    (by rw [ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg])

private lemma toSpanSingleton_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (T : E →L[ℝ] ℝ) : (ContinuousLinearMap.toSpanSingleton ℝ c).comp T = c • T := by
  ext v; simp [mul_comm]

/-- **Local rotated $C^{1,\gamma}$ graph criterion for `IsC1HolderSubmanifoldOne`.** -/
theorem isC1HolderSubmanifoldOne_of_local_graph {Γ : Set Plane} {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1)
    (hgraph : ∀ x₀ ∈ Γ, ∃ (Φ : Plane ≃ₗᵢ[ℝ] Plane) (a b : ℝ) (C : ℝ≥0) (g : ℝ → ℝ),
      0 < a ∧ 0 < b ∧ ContDiffOn ℝ 1 g (Set.Ioo (-a) a) ∧
      HolderOnWith C γ.toNNReal (deriv g) (Set.Ioo (-a) a) ∧ g 0 = 0 ∧
      ∀ p : Plane, Φ (p - x₀) 0 ∈ Set.Ioo (-a) a → Φ (p - x₀) 1 ∈ Set.Ioo (-b) b →
        (p ∈ Γ ↔ Φ (p - x₀) 1 = g (Φ (p - x₀) 0))) :
    IsC1HolderSubmanifoldOne γ Γ := by
  rw [isC1HolderSubmanifoldOne_def]; refine ⟨hγ₀, hγ₁, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨Φ, a, b, C, g, ha, hb, hg, hgH, _, hcut⟩ := hgraph x₀ hx₀
  let π₀ := (EuclideanSpace.proj (0 : Fin 2)).comp Φ.toLinearIsometry.toContinuousLinearMap
  let π₁ := (EuclideanSpace.proj (1 : Fin 2)).comp Φ.toLinearIsometry.toContinuousLinearMap
  let e₁ : Plane := Φ.symm (WithLp.toLp 2 ![1, 0])
  let e₂ : Plane := Φ.symm (WithLp.toLp 2 ![0, 1])
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hπ₀_norm (v : Plane) : |π₀ v| ≤ ‖v‖ := by
    change |(Φ v).ofLp 0| ≤ ‖v‖
    simpa [Real.norm_eq_abs, Φ.norm_map] using PiLp.norm_apply_le (Φ v) 0
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [show ‖e₂‖ = ‖(WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) : Plane)‖ from Φ.symm.norm_map _,
      EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hrecons (u v : ℝ) : u • e₁ + v • e₂ = Φ.symm (WithLp.toLp 2 ![u, v]) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  have hdecomp (v : Plane) : (Φ v 0) • e₁ + (Φ v 1) • e₂ = v := by
    rw [hrecons, show WithLp.toLp 2 ![Φ v 0, Φ v 1] = Φ v by ext i; fin_cases i <;> rfl,
      Φ.symm_apply_apply]
  let src : Set Plane := {p | Φ (p - x₀) 0 ∈ Set.Ioo (-a) a ∧ Φ (p - x₀) 1 ∈ Set.Ioo (-b) b}
  let tgt : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ioo (-a) a ∧ q.2 + g q.1 ∈ Set.Ioo (-b) b}
  have hsrc_open : IsOpen src :=
    (isOpen_Ioo.preimage (π₀.continuous.comp (continuous_id.sub continuous_const))).inter
      (isOpen_Ioo.preimage (π₁.continuous.comp (continuous_id.sub continuous_const)))
  have htgt_open : IsOpen tgt := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 + g q.1) (Set.Ioo (-a) a ×ˢ Set.univ) :=
      continuousOn_snd.add (hg.continuousOn.comp continuousOn_fst fun _ hq ↦ hq.1)
    exact (show tgt = (Set.Ioo (-a) a ×ˢ Set.univ) ∩ (fun q : ℝ × ℝ ↦ q.2 + g q.1) ⁻¹'
      Set.Ioo (-b) b by ext q; simp [tgt]) ▸
      hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Ioo
  let fwd : Plane → ℝ × ℝ := fun p ↦ (π₀ (p - x₀), π₁ (p - x₀) - g (π₀ (p - x₀)))
  let bwd : ℝ × ℝ → Plane := fun q ↦ x₀ + (q.1 • e₁ + (q.2 + g q.1) • e₂)
  have hc0 : ContDiffOn ℝ 1 (fun p ↦ π₀ (p - x₀)) src :=
    (π₀.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hfwd_cd : ContDiffOn ℝ 1 fwd src := hc0.prodMk
    (((π₁.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn).sub
      (hg.comp hc0 fun _ hp ↦ hp.1))
  have hbwd_cd : ContDiffOn ℝ 1 bwd tgt := contDiffOn_const.add
    ((contDiff_fst.contDiffOn.smul contDiffOn_const).add ((contDiff_snd.contDiffOn.add
      (hg.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ tgt) ↦ hq.1)).smul contDiffOn_const))
  let e : OpenPartialHomeomorph Plane (ℝ × ℝ) :=
    { toFun := fwd, invFun := bwd, source := src, target := tgt
      map_source' := fun p hp ↦ ⟨hp.1, by dsimp [fwd]; rw [sub_add_cancel]; exact hp.2⟩
      map_target' := fun q hq ↦ by
        dsimp [src, bwd]; rw [add_sub_cancel_left, hrecons, Φ.apply_symm_apply]; exact ⟨hq.1, hq.2⟩
      left_inv' := fun p _ ↦ by
        dsimp [fwd, bwd, π₀, π₁]; rw [sub_add_cancel, hdecomp (p - x₀), add_sub_cancel]
      right_inv' := fun q _ ↦ by
        dsimp [fwd, bwd, π₀, π₁]
        rw [add_sub_cancel_left, hrecons, Φ.apply_symm_apply]; ext <;> simp
      open_source := hsrc_open, open_target := htgt_open
      continuousOn_toFun := hfwd_cd.continuousOn, continuousOn_invFun := hbwd_cd.continuousOn }
  have hx₀_src : x₀ ∈ e.source := by
    change Φ (x₀ - x₀) 0 ∈ Set.Ioo (-a) a ∧ Φ (x₀ - x₀) 1 ∈ Set.Ioo (-b) b; simp [ha, hb]
  have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ {0}) Γ := TauCeti.isSliceChart_iff.mpr
    fun p hp ↦ by
      rw [hcut p hp.1 hp.2]
      change Φ (p - x₀) 1 = g (Φ (p - x₀) 0) ↔ fwd p ∈ Set.univ ×ˢ ({0} : Set ℝ)
      simp [fwd, π₀, π₁, sub_eq_zero]
  have hH_fwd : HolderOnWith C γ.toNNReal (fderiv ℝ e) src :=
    holderOnWith_of_clm_affine (φ := fun p ↦ π₀ (p - x₀)) hgH (fun _ hp ↦ hp.1)
      (fun p₁ _ p₂ _ ↦ by
        rw [Real.dist_eq, dist_eq_norm, show π₀ (p₁ - x₀) - π₀ (p₂ - x₀) = π₀ (p₁ - p₂) by
          rw [← map_sub]; congr 1; abel]
        exact hπ₀_norm (p₁ - p₂))
      (π₀.prod π₁) ((0 : Plane →L[ℝ] ℝ).prod (-π₀))
      (fun v ↦ by simp [Prod.norm_def, hπ₀_norm v]) fun p hp ↦ by
        have hp0 : π₀ (p - x₀) ∈ Set.Ioo (-a) a := hp.1
        have h0 : HasFDerivAt (fun z ↦ π₀ (z - x₀)) π₀ p := by
          simpa [map_sub] using π₀.hasFDerivAt.sub_const (π₀ x₀)
        have h1 : HasFDerivAt (fun z ↦ π₁ (z - x₀)) π₁ p := by
          simpa [map_sub] using π₁.hasFDerivAt.sub_const (π₁ x₀)
        have hcomp := (((hg.contDiffAt (isOpen_Ioo.mem_nhds hp0)).differentiableAt
          one_ne_zero).hasDerivAt).hasFDerivAt.comp p h0
        rw [toSpanSingleton_comp] at hcomp
        exact ((h0.prodMk (h1.sub hcomp)).fderiv).trans
          (by apply ContinuousLinearMap.ext; intro v; ext <;> simp [sub_eq_add_neg])
  have hH_bwd : HolderOnWith C γ.toNNReal (fderiv ℝ e.symm) tgt :=
    holderOnWith_of_clm_affine (φ := Prod.fst) hgH (fun _ hq ↦ hq.1) (fun _ _ _ _ ↦ le_max_left _ _)
      (fstL.smulRight e₁ + sndL.smulRight e₂) (fstL.smulRight e₂)
      (fun w ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, he₂_norm, mul_one]; exact norm_fst_le w)
      fun q hq ↦ by
        have hgfst := (((hg.contDiffAt (isOpen_Ioo.mem_nhds hq.1)).differentiableAt
          one_ne_zero).hasDerivAt).hasFDerivAt.comp q fstL.hasFDerivAt
        rw [toSpanSingleton_comp] at hgfst
        have h2 := ((ContinuousLinearMap.id ℝ ℝ).smulRight e₂).hasFDerivAt.comp q
          (sndL.hasFDerivAt.add hgfst)
        rw [show ((ContinuousLinearMap.id ℝ ℝ).smulRight e₂).comp (sndL + deriv g q.1 • fstL) =
          sndL.smulRight e₂ + deriv g q.1 • fstL.smulRight e₂ by
            apply ContinuousLinearMap.ext; intro w; simp [fstL, sndL]] at h2
        exact ((((fstL.smulRight e₁).hasFDerivAt.add h2).const_add x₀).fderiv).trans
          (add_assoc _ _ _).symm
  exact ⟨e, hx₀_src, hslice, hfwd_cd, hbwd_cd,
    ⟨src, hsrc_open.mem_nhds hx₀_src, Subset.rfl, C, hH_fwd⟩,
    ⟨tgt, htgt_open.mem_nhds (e.map_source hx₀_src), Subset.rfl, C, hH_bwd⟩⟩

/-! ### 2. Planar affine lines, complex angle-doubling, and angle comparison -/

private lemma abs_coord_le_norm (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
private lemma norm_plane_sq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
private lemma norm_plane_le_abs_add (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [← sq_le_sq₀ (norm_nonneg v) (by positivity), norm_plane_sq]
  nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
private lemma plane_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private lemma ne_zero_of_norm_eq_one {e : Plane} (he : ‖e‖ = 1) : e ≠ 0 :=
  fun h ↦ by rw [h, norm_zero] at he; exact zero_ne_one he
private lemma star_mul_self_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
private lemma directedExcess_nonneg (E F : Set Plane) : 0 ≤ directedExcess E F := by
  rw [directedExcess_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg)
private lemma isAffineLine_mk' {x : Plane} {V : Submodule ℝ Plane} (hV : Module.finrank ℝ V = 1) :
    IsAffineLine (AffineSubspace.mk' x V) := by
  rw [isAffineLine_iff, AffineSubspace.direction_mk']; exact hV
private lemma mem_direction_mk' {x e : Plane} {V : Submodule ℝ Plane} (he : e ∈ V) :
    e ∈ (AffineSubspace.mk' x V).direction := by rw [AffineSubspace.direction_mk']; exact he
private lemma lineAngle_eq_of_direction_eq {L₁ L₂ M₁ M₂ : AffineSubspace ℝ Plane}
    (h1 : L₁.direction = M₁.direction) (h2 : L₂.direction = M₂.direction) :
    lineAngle L₁ L₂ = lineAngle M₁ M₂ := by rw [lineAngle_def, lineAngle_def, h1, h2]
private lemma sin_lineAngle_nonneg (L₁ L₂ : AffineSubspace ℝ Plane) :
    0 ≤ Real.sin (lineAngle L₁ L₂) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (lineAngle_nonneg L₁ L₂)
    ((lineAngle_le_pi_div_two L₁ L₂).trans (by linarith [Real.pi_pos]))
private lemma span_eq_of_mem_finrank {V : Submodule ℝ Plane} {e : Plane}
    (hV : Module.finrank ℝ V = 1) (he : e ∈ V) (hn : ‖e‖ = 1) : (ℝ ∙ e) = V :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr he))
    ((finrank_span_singleton (ne_zero_of_norm_eq_one hn)).trans hV.symm)
private lemma exists_unit_dir_submodule {V : Submodule ℝ Plane} (hV : Module.finrank ℝ V = 1) :
    ∃ e : Plane, e ∈ V ∧ ‖e‖ = 1 ∧ (ℝ ∙ e) = V := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (h : V = ⊥) ↦ by rw [h, finrank_bot] at hV; exact zero_ne_one hV)
  let e : Plane := ‖u‖⁻¹ • u
  have hn : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  exact ⟨e, V.smul_mem _ hu, hn, span_eq_of_mem_finrank hV (V.smul_mem _ hu) hn⟩

private noncomputable def perpVec (e : Plane) : Plane :=
  complexPlaneEquiv (Complex.I * complexPlaneEquiv.symm e)
private lemma norm_perpVec (e : Plane) : ‖perpVec e‖ = ‖e‖ := by
  rw [perpVec, complexPlaneEquiv.norm_map, norm_mul, Complex.norm_I, one_mul,
    complexPlaneEquiv.symm.norm_map]
private lemma perpVec_sub (u v : Plane) : perpVec u - perpVec v = perpVec (u - v) := by
  rw [perpVec, perpVec, perpVec, ← map_sub, ← mul_sub, ← map_sub]
private lemma inner_self_perpVec (e : Plane) : ⟪e, perpVec e⟫ = 0 := by
  rw [perpVec, ← complexPlaneEquiv.symm.inner_map_map, complexPlaneEquiv.symm_apply_apply]
  simp [Complex.inner, mul_comm]

private lemma ortho_decomp {e : Plane} (he : ‖e‖ = 1) (v : Plane) :
    v = ⟪v, e⟫ • e + ⟪v, perpVec e⟫ • perpVec e := by
  apply complexPlaneEquiv.symm.injective
  set z := complexPlaneEquiv.symm e; set w := complexPlaneEquiv.symm v
  have hzz : star z * z = 1 := star_mul_self_eq_one (by simpa [z] using he)
  have hre : (w * star z).re = ⟪v, e⟫ := by
    rw [← complexPlaneEquiv.symm.inner_map_map v e, Complex.inner]; simp [z, w]; ring
  have him : (w * star z).im = ⟪v, perpVec e⟫ := by
    rw [← complexPlaneEquiv.symm.inner_map_map v (perpVec e), perpVec,
      complexPlaneEquiv.symm_apply_apply, Complex.inner]; simp [z, w]; ring
  rw [map_add, map_smul, map_smul, ← hre, ← him, perpVec, complexPlaneEquiv.symm_apply_apply]
  calc w = (w * star z) * z := by rw [mul_assoc, hzz, mul_one]
    _ = ((w * star z).re + (w * star z).im * Complex.I) * z := by rw [Complex.re_add_im]
    _ = (w * star z).re • z + (w * star z).im • (Complex.I * z) := by
      simp [Complex.real_smul]; ring

private lemma infDist_eq_abs_inner_perp {L : AffineSubspace ℝ Plane} {p₀ e : Plane}
    (hL : IsAffineLine L) (hp₀ : p₀ ∈ L) (he_mem : e ∈ L.direction) (he_norm : ‖e‖ = 1)
    (y : Plane) : Metric.infDist y (L : Set Plane) = |⟪y - p₀, perpVec e⟫| := by
  have hspan := span_eq_of_mem_finrank (isAffineLine_iff.mp hL) he_mem he_norm
  have hmem (q : Plane) : q ∈ (L : Set Plane) ↔ ∃ c : ℝ, q = p₀ + c • e := by
    rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq hp₀, AffineSubspace.mem_mk', ← hspan,
      Submodule.mem_span_singleton, vsub_eq_sub]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← sub_eq_iff_eq_add', hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, add_sub_cancel_left]⟩⟩
  refine le_antisymm ?_ ((le_infDist ⟨p₀, hp₀⟩).mpr fun q hq ↦ ?_)
  · let q₀ : Plane := p₀ + ⟪y - p₀, e⟫ • e
    have hdiff : y - q₀ = ⟪y - p₀, perpVec e⟫ • perpVec e := by
      dsimp [q₀]; rw [sub_add_eq_sub_sub]; conv_lhs => arg 1; rw [ortho_decomp he_norm (y - p₀)]
      abel
    exact (infDist_le_dist_of_mem ((hmem q₀).mpr ⟨_, rfl⟩)).trans_eq
      (by rw [dist_eq_norm, hdiff, norm_smul, norm_perpVec, he_norm, mul_one, Real.norm_eq_abs])
  · obtain ⟨c, rfl⟩ := (hmem q).mp hq
    have heq : ⟪y - p₀, perpVec e⟫ = ⟪y - (p₀ + c • e), perpVec e⟫ := by
      symm; rw [show y - (p₀ + c • e) = (y - p₀) - c • e by abel, inner_sub_left,
        real_inner_smul_left, inner_self_perpVec, mul_zero, sub_zero]
    rw [heq, dist_eq_norm]
    simpa [norm_perpVec, he_norm] using abs_real_inner_le_norm (y - (p₀ + c • e)) (perpVec e)

private noncomputable def lineDirSq (L : AffineSubspace ℝ Plane) : ℂ := by
  classical
  exact if h : ∃ e ∈ L.direction, ‖e‖ = 1 then
    (complexPlaneEquiv.symm (Classical.choose h)) ^ 2 else 1

private lemma lineDirSq_eq {L : AffineSubspace ℝ Plane} (hL : IsAffineLine L) {e : Plane}
    (he_mem : e ∈ L.direction) (he_norm : ‖e‖ = 1) :
    lineDirSq L = (complexPlaneEquiv.symm e) ^ 2 := by
  classical
  have hex : ∃ u ∈ L.direction, ‖u‖ = 1 := ⟨e, he_mem, he_norm⟩
  simp only [lineDirSq, hex, ↓reduceDIte]
  set u : Plane := Classical.choose hex
  have hspan := span_eq_of_mem_finrank (isAffineLine_iff.mp hL) he_mem he_norm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show u ∈ ℝ ∙ e by rw [hspan]; exact (Classical.choose_spec hex).1)
  have hc2 : c ^ 2 = 1 := by
    have hu_norm : ‖u‖ = 1 := (Classical.choose_spec hex).2
    have h1 : |c| = 1 := by simpa [← hc, norm_smul, he_norm, Real.norm_eq_abs] using hu_norm
    nlinarith [sq_abs c]
  rw [← hc, map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow, hc2, Complex.ofReal_one,
    one_mul]

private lemma norm_lineDirSq (L : AffineSubspace ℝ Plane) : ‖lineDirSq L‖ = 1 := by
  classical
  unfold lineDirSq; split_ifs with h
  · rw [norm_pow, complexPlaneEquiv.symm.norm_map, (Classical.choose_spec h).2, one_pow]
  · simp

private lemma exists_submodule_lineDirSq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ V : Submodule ℝ Plane, Module.finrank ℝ V = 1 ∧
      ∀ x : Plane, lineDirSq (AffineSubspace.mk' x V) = w := by
  let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  let e : Plane := complexPlaneEquiv (Circle.exp (Complex.arg (z : ℂ) / 2) : ℂ)
  have he_norm : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖(Circle.exp (Complex.arg (z : ℂ) / 2) : ℂ)‖ from
      complexPlaneEquiv.norm_map _, Circle.norm_coe]
  have hfin : Module.finrank ℝ (ℝ ∙ e) = 1 :=
    finrank_span_singleton (ne_zero_of_norm_eq_one he_norm)
  refine ⟨ℝ ∙ e, hfin, fun x ↦ ?_⟩
  rw [lineDirSq_eq (isAffineLine_mk' hfin) (mem_direction_mk' (Submodule.mem_span_singleton_self e))
    he_norm]
  simp only [e, complexPlaneEquiv.symm_apply_apply, sq]
  change ((Circle.exp (Complex.arg (z : ℂ) / 2) * Circle.exp (Complex.arg (z : ℂ) / 2) :
    Circle) : ℂ) = w
  rw [← Circle.exp_add, add_halves, Circle.exp_arg]

private lemma sin_lineAngle_sq {L₁ L₂ : AffineSubspace ℝ Plane} (h₁ : IsAffineLine L₁)
    (h₂ : IsAffineLine L₂) {e₁ e₂ : Plane} (he₁ : e₁ ∈ L₁.direction) (hn₁ : ‖e₁‖ = 1)
    (he₂ : e₂ ∈ L₂.direction) (hn₂ : ‖e₂‖ = 1) :
    Real.sin (lineAngle L₁ L₂) ^ 2 = 1 - ⟪e₁, e₂⟫ ^ 2 := by
  have hsin : Real.sin (lineAngle L₁ L₂) = Real.sin (InnerProductGeometry.angle e₁ e₂) := by
    rw [lineAngle_eq_of_mem_direction h₁ h₂ he₁ (ne_zero_of_norm_eq_one hn₁) he₂
      (ne_zero_of_norm_eq_one hn₂)]
    exact (le_total (InnerProductGeometry.angle e₁ e₂)
      (Real.pi - InnerProductGeometry.angle e₁ e₂)).elim
      (fun h ↦ by rw [min_eq_left h]) fun h ↦ by rw [min_eq_right h, Real.sin_pi_sub]
  rw [hsin, Real.sin_sq, InnerProductGeometry.cos_angle, hn₁, hn₂, mul_one, div_one]

private lemma norm_lineDirSq_sub_eq {L₁ L₂ : AffineSubspace ℝ Plane}
    (h₁ : IsAffineLine L₁) (h₂ : IsAffineLine L₂) :
    ‖lineDirSq L₁ - lineDirSq L₂‖ = 2 * Real.sin (lineAngle L₁ L₂) := by
  obtain ⟨e₁, he₁, hn₁, _⟩ := exists_unit_dir_submodule (isAffineLine_iff.mp h₁)
  obtain ⟨e₂, he₂, hn₂, _⟩ := exists_unit_dir_submodule (isAffineLine_iff.mp h₂)
  rw [lineDirSq_eq h₁ he₁ hn₁, lineDirSq_eq h₂ he₂ hn₂,
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (sin_lineAngle_nonneg L₁ L₂)),
    mul_pow, sin_lineAngle_sq h₁ h₂ he₁ hn₁ he₂ hn₂]
  set z₁ := complexPlaneEquiv.symm e₁; set z₂ := complexPlaneEquiv.symm e₂
  rw [show z₁ ^ 2 - z₂ ^ 2 = (z₁ - z₂) * (z₁ + z₂) by ring, norm_mul, mul_pow,
    show ‖z₁ - z₂‖ = ‖e₁ - e₂‖ by rw [← map_sub, complexPlaneEquiv.symm.norm_map],
    show ‖z₁ + z₂‖ = ‖e₁ + e₂‖ by rw [← map_add, complexPlaneEquiv.symm.norm_map],
    norm_sub_pow_two_real, norm_add_pow_two_real, hn₁, hn₂]; ring

private lemma norm_lineDirSq_sub_le {L₁ L₂ : AffineSubspace ℝ Plane}
    (h₁ : IsAffineLine L₁) (h₂ : IsAffineLine L₂) :
    ‖lineDirSq L₁ - lineDirSq L₂‖ ≤ 2 * lineAngle L₁ L₂ :=
  (norm_lineDirSq_sub_eq h₁ h₂).trans_le
    (mul_le_mul_of_nonneg_left (Real.sin_le (lineAngle_nonneg L₁ L₂)) (by norm_num))

private lemma lineAngle_le_norm_lineDirSq_sub {L₁ L₂ : AffineSubspace ℝ Plane}
    (h₁ : IsAffineLine L₁) (h₂ : IsAffineLine L₂) :
    lineAngle L₁ L₂ ≤ (Real.pi / 4) * ‖lineDirSq L₁ - lineDirSq L₂‖ := by
  rw [norm_lineDirSq_sub_eq h₁ h₂]
  have hpi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left
    (Real.mul_le_sin (lineAngle_nonneg L₁ L₂) (lineAngle_le_pi_div_two L₁ L₂))
    (show 0 ≤ Real.pi / 2 by positivity)
  calc lineAngle L₁ L₂ = (Real.pi / 2) * (2 / Real.pi * lineAngle L₁ L₂) := by field_simp
    _ ≤ (Real.pi / 2) * Real.sin (lineAngle L₁ L₂) := hmul
    _ = (Real.pi / 4) * (2 * Real.sin (lineAngle L₁ L₂)) := by ring

private lemma lineAngle_lineThrough_le {L : AffineSubspace ℝ Plane} {w₁ w₂ : Plane} {s ε : ℝ}
    (hL : IsAffineLine L) (hLne : (L : Set Plane).Nonempty) (hs : 0 < s) (hsep : s ≤ dist w₁ w₂)
    (h1 : Metric.infDist w₁ (L : Set Plane) ≤ ε) (h2 : Metric.infDist w₂ (L : Set Plane) ≤ ε) :
    lineAngle (lineThrough w₁ w₂) L ≤ (Real.pi / s) * ε := by
  have hwne : w₂ ≠ w₁ := fun h ↦ by rw [h, dist_self] at hsep; linarith
  obtain ⟨p₀, hp₀⟩ := hLne
  obtain ⟨e, he_mem, he_norm, _⟩ := exists_unit_dir_submodule (isAffineLine_iff.mp hL)
  let L' : AffineSubspace ℝ Plane := AffineSubspace.mk' w₁ L.direction
  have hL' : IsAffineLine L' := isAffineLine_mk' (isAffineLine_iff.mp hL)
  have hsin_eq : dist w₂ w₁ * Real.sin (lineAngle (lineThrough w₁ w₂) L) =
      |⟪w₂ - w₁, perpVec e⟫| := by
    rw [lineAngle_eq_of_direction_eq rfl (AffineSubspace.direction_mk' w₁ L.direction).symm,
      ← infDist_eq_dist_mul_sin_lineAngle hL' (AffineSubspace.self_mem_mk' w₁ L.direction) hwne,
      infDist_eq_abs_inner_perp hL' (AffineSubspace.self_mem_mk' w₁ L.direction)
        (mem_direction_mk' he_mem) he_norm w₂]
  have hinner : |⟪w₂ - w₁, perpVec e⟫| ≤ 2 * ε := by
    rw [show w₂ - w₁ = (w₂ - p₀) - (w₁ - p₀) by abel, inner_sub_left]
    have htri := abs_sub ⟪w₂ - p₀, perpVec e⟫ ⟪w₁ - p₀, perpVec e⟫
    rw [← infDist_eq_abs_inner_perp hL hp₀ he_mem he_norm w₂,
      ← infDist_eq_abs_inner_perp hL hp₀ he_mem he_norm w₁] at htri; linarith
  have hpi := Real.pi_pos
  have h1' := (mul_le_mul_of_nonneg_left (Real.mul_le_sin (lineAngle_nonneg (lineThrough w₁ w₂) L)
    (lineAngle_le_pi_div_two _ _)) hs.le).trans
    ((mul_le_mul_of_nonneg_right (dist_comm w₁ w₂ ▸ hsep) (sin_lineAngle_nonneg _ _)).trans
      (hsin_eq ▸ hinner))
  have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ Real.pi / (2 * s) by positivity)
  have hlhs : (Real.pi / (2 * s)) * (s * (2 / Real.pi * lineAngle (lineThrough w₁ w₂) L)) =
      lineAngle (lineThrough w₁ w₂) L := by field_simp
  have hrhs : (Real.pi / (2 * s)) * (2 * ε) = (Real.pi / s) * ε := by field_simp
  linarith

private lemma lineAngle_le_of_two_pts {L₁ L₂ : AffineSubspace ℝ Plane} {w₁ w₂ : Plane}
    {s ε₁ ε₂ : ℝ} (h₁ : IsAffineLine L₁) (h₂ : IsAffineLine L₂)
    (hne₁ : (L₁ : Set Plane).Nonempty) (hne₂ : (L₂ : Set Plane).Nonempty)
    (hs : 0 < s) (hsep : s ≤ dist w₁ w₂)
    (hd₁ : Metric.infDist w₁ (L₁ : Set Plane) ≤ ε₁ ∧ Metric.infDist w₂ (L₁ : Set Plane) ≤ ε₁)
    (hd₂ : Metric.infDist w₁ (L₂ : Set Plane) ≤ ε₂ ∧ Metric.infDist w₂ (L₂ : Set Plane) ≤ ε₂) :
    lineAngle L₁ L₂ ≤ (Real.pi / s) * (ε₁ + ε₂) := by
  have hwne : w₁ ≠ w₂ := fun h ↦ by rw [h, dist_self] at hsep; linarith
  calc lineAngle L₁ L₂
      ≤ lineAngle L₁ (lineThrough w₁ w₂) + lineAngle (lineThrough w₁ w₂) L₂ :=
        lineAngle_triangle h₁ (isAffineLine_lineThrough hwne) h₂
    _ = lineAngle (lineThrough w₁ w₂) L₁ + lineAngle (lineThrough w₁ w₂) L₂ := by
        rw [lineAngle_comm L₁]
    _ ≤ (Real.pi / s) * ε₁ + (Real.pi / s) * ε₂ := add_le_add
        (lineAngle_lineThrough_le h₁ hne₁ hs hsep hd₁.1 hd₁.2)
        (lineAngle_lineThrough_le h₂ hne₂ hs hsep hd₂.1 hd₂.2)
    _ = (Real.pi / s) * (ε₁ + ε₂) := by ring

private lemma infDist_mk'_le_of_affineLine {L : AffineSubspace ℝ Plane} {V : Submodule ℝ Plane}
    {x y : Plane} (hL : IsAffineLine L) (hLne : (L : Set Plane).Nonempty)
    (hV : Module.finrank ℝ V = 1) :
    Metric.infDist y (AffineSubspace.mk' x V : Set Plane) ≤
      Metric.infDist y (L : Set Plane) + Metric.infDist x (L : Set Plane) +
        2 * dist y x * lineAngle L (AffineSubspace.mk' x V) := by
  obtain ⟨p₀, hp₀⟩ := hLne
  obtain ⟨e, he_mem, he_norm, _⟩ := exists_unit_dir_submodule (isAffineLine_iff.mp hL)
  obtain ⟨u₀, hu₀_mem, hu₀_norm, _⟩ := exists_unit_dir_submodule hV
  let u : Plane := if 0 ≤ ⟪u₀, e⟫ then u₀ else -u₀
  have hu_mem : u ∈ V := by dsimp [u]; split_ifs; exacts [hu₀_mem, V.neg_mem hu₀_mem]
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; split_ifs; exacts [hu₀_norm, by rwa [norm_neg]]
  have hue_nn : 0 ≤ ⟪u, e⟫ := by
    dsimp [u]; split_ifs with h; exacts [h, by rw [inner_neg_left]; linarith]
  have hsum_ge : (1 : ℝ) ≤ ‖u + e‖ := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), norm_add_pow_two_real, hu_norm, he_norm]; nlinarith
  have hdiff_le : ‖u - e‖ ≤ 2 * lineAngle L (AffineSubspace.mk' x V) := by
    have hmul : ‖u - e‖ * ‖u + e‖ = ‖lineDirSq (AffineSubspace.mk' x V) - lineDirSq L‖ := by
      rw [lineDirSq_eq (isAffineLine_mk' hV) (mem_direction_mk' hu_mem) hu_norm,
        lineDirSq_eq hL he_mem he_norm]
      set zu := complexPlaneEquiv.symm u; set ze := complexPlaneEquiv.symm e
      rw [show zu ^ 2 - ze ^ 2 = (zu - ze) * (zu + ze) by ring, norm_mul,
        show ‖zu - ze‖ = ‖u - e‖ by rw [← map_sub, complexPlaneEquiv.symm.norm_map],
        show ‖zu + ze‖ = ‖u + e‖ by rw [← map_add, complexPlaneEquiv.symm.norm_map]]
    calc ‖u - e‖ ≤ ‖u - e‖ * ‖u + e‖ := le_mul_of_one_le_right (norm_nonneg _) hsum_ge
      _ = ‖lineDirSq (AffineSubspace.mk' x V) - lineDirSq L‖ := hmul
      _ ≤ 2 * lineAngle (AffineSubspace.mk' x V) L := norm_lineDirSq_sub_le (isAffineLine_mk' hV) hL
      _ = 2 * lineAngle L (AffineSubspace.mk' x V) := by rw [lineAngle_comm]
  rw [infDist_eq_abs_inner_perp (isAffineLine_mk' hV) (AffineSubspace.self_mem_mk' x V)
    (mem_direction_mk' hu_mem) hu_norm y,
    show ⟪y - x, perpVec u⟫ = ⟪y - x, perpVec e⟫ + ⟪y - x, perpVec (u - e)⟫ by
      rw [← perpVec_sub, inner_sub_right]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [show y - x = (y - p₀) - (x - p₀) by abel, inner_sub_left,
      infDist_eq_abs_inner_perp hL hp₀ he_mem he_norm y,
      infDist_eq_abs_inner_perp hL hp₀ he_mem he_norm x]
    exact abs_sub _ _
  · exact (abs_real_inner_le_norm _ _).trans (by
      rw [← dist_eq_norm, norm_perpVec]
      exact (mul_le_mul_of_nonneg_left hdiff_le dist_nonneg).trans_eq (by ring))

private lemma exists_bilateral_dir_and_two_pts {Γ : Set Plane} {x : Plane} {r : ℝ}
    (hx : x ∈ Γ) (hr : 0 < r) (hβ : bilateralBeta Γ x r < 1 / 64) :
    ∃ (V : Submodule ℝ Plane) (e : Plane), e ∈ V ∧ Module.finrank ℝ V = 1 ∧ ‖e‖ = 1 ∧
      (ℝ ∙ e) = V ∧
      (∀ c : ℝ, |c| < r → ∃ w ∈ Γ ∩ Metric.ball x r, dist (x + c • e) w < r / 64) ∧
      ∃ w₁ ∈ Γ ∩ Metric.ball x r, ∃ w₂ ∈ Γ ∩ Metric.ball x r, r / 2 ≤ dist w₁ w₂ ∧
        Metric.infDist w₁ (AffineSubspace.mk' x V : Set Plane) ≤ r / 64 ∧
        Metric.infDist w₂ (AffineSubspace.mk' x V : Set Plane) ≤ r / 64 := by
  obtain ⟨V, hV, hex⟩ := exists_submodule_of_bilateralBeta_lt hr hβ
  obtain ⟨e, he_mem, he_norm, he_span⟩ := exists_unit_dir_submodule hV
  have hd2_lt : directedExcess ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r)
      (Γ ∩ Metric.ball x r) < r / 64 := by
    rw [bilateralExcess_def] at hex; linarith [directedExcess_nonneg (Γ ∩ Metric.ball x r)
      ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r)]
  have hq_mem (c : ℝ) (hc : |c| < r) :
      x + c • e ∈ (AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r :=
    ⟨by rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact V.smul_mem c he_mem,
     by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
          Real.norm_eq_abs]; exact hc⟩
  have hnear (c : ℝ) (hc : |c| < r) : ∃ w ∈ Γ ∩ Metric.ball x r, dist (x + c • e) w < r / 64 :=
    (Metric.infDist_lt_iff (s := Γ ∩ Metric.ball x r) ⟨x, hx, mem_ball_self hr⟩).mp
      ((infDist_le_directedExcess (isBounded_ball.subset inter_subset_right)
        (hq_mem c hc)).trans_lt hd2_lt)
  have hhalf : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hnhalf : |-(r / 2)| < r := by rw [abs_neg]; exact hhalf
  obtain ⟨w₁, hw₁, hd₁⟩ := hnear (r / 2) hhalf
  obtain ⟨w₂, hw₂, hd₂⟩ := hnear (-(r / 2)) hnhalf
  have hqdist : dist (x + (r / 2) • e) (x + (-(r / 2)) • e) = r := by
    rw [dist_eq_norm, show x + (r / 2) • e - (x + (-(r / 2)) • e) = r • e by module,
      norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have htri := dist_triangle4 (x + (r / 2) • e) w₁ w₂ (x + (-(r / 2)) • e)
  rw [dist_comm w₂] at htri
  refine ⟨V, e, he_mem, hV, he_norm, he_span, hnear, w₁, hw₁, w₂, hw₂, by linarith,
    (infDist_le_dist_of_mem (hq_mem (r / 2) hhalf).1).trans (by rw [dist_comm]; linarith),
    (infDist_le_dist_of_mem (hq_mem (-(r / 2)) hnhalf).1).trans (by rw [dist_comm]; linarith)⟩

/-! ### 3. Rotated-frame geometry, slopes, and scale helpers -/

private noncomputable def alignIsometry {e₀ : Plane} (he₀ : ‖e₀‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  let u₀ : ℂ := complexPlaneEquiv.symm e₀
  have hu₀ : ‖u₀‖ = 1 := by simpa [u₀] using he₀
  have hstar : star u₀ * u₀ = 1 := star_mul_self_eq_one hu₀
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ star u₀ * z, invFun := fun z ↦ u₀ * z
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun c z ↦ by simp [Complex.real_smul]; ring
      left_inv := fun z ↦ by
        change u₀ * (star u₀ * z) = z; rw [← mul_assoc, mul_comm u₀, hstar, one_mul]
      right_inv := fun z ↦ by change star u₀ * (u₀ * z) = z; rw [← mul_assoc, hstar, one_mul]
      norm_map' := fun z ↦ by change ‖star u₀ * z‖ = ‖z‖; rw [norm_mul, norm_star, hu₀, one_mul] }
  complexPlaneEquiv.symm.trans (rot.trans complexPlaneEquiv)

private lemma alignIsometry_apply_self {e₀ : Plane} (he₀ : ‖e₀‖ = 1) :
    alignIsometry he₀ e₀ 0 = 1 ∧ alignIsometry he₀ e₀ 1 = 0 := by
  have heq : alignIsometry he₀ e₀ = complexPlaneEquiv 1 := by
    change complexPlaneEquiv (star (complexPlaneEquiv.symm e₀) * complexPlaneEquiv.symm e₀) = _
    rw [star_mul_self_eq_one (by simpa using he₀)]
  rw [heq, complexPlaneEquiv_apply_zero, complexPlaneEquiv_apply_one]; simp

private lemma abs_coord_one_eq_sin_lineAngle {e₀ e : Plane} (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1)
    {p x₀ : Plane} :
    |alignIsometry he₀ e 1| =
      Real.sin (lineAngle (AffineSubspace.mk' p (ℝ ∙ e)) (AffineSubspace.mk' x₀ (ℝ ∙ e₀))) := by
  set Φ := alignIsometry he₀
  have hΦe : ‖Φ e‖ = 1 := by rw [Φ.norm_map, he]
  have hΦe₀ := alignIsometry_apply_self he₀
  have hinner : ⟪e, e₀⟫ = Φ e 0 := by
    rw [← Φ.inner_map_map, plane_inner_eq, hΦe₀.1, hΦe₀.2, mul_one, mul_zero, add_zero]
  rw [← sq_eq_sq₀ (abs_nonneg _) (sin_lineAngle_nonneg _ _), sq_abs,
    sin_lineAngle_sq (isAffineLine_mk' (finrank_span_singleton (ne_zero_of_norm_eq_one he)))
      (isAffineLine_mk' (finrank_span_singleton (ne_zero_of_norm_eq_one he₀)))
      (mem_direction_mk' (Submodule.mem_span_singleton_self e)) he
      (mem_direction_mk' (Submodule.mem_span_singleton_self e₀)) he₀, hinner]
  have hnsq := norm_plane_sq (Φ e); rw [hΦe, one_pow] at hnsq; linarith

private lemma infDist_mk'_eq_coord_slope {Φ : Plane ≃ₗᵢ[ℝ] Plane} {V : Submodule ℝ Plane}
    {p q e : Plane} (hV : Module.finrank ℝ V = 1) (he : e ∈ V) (hn : ‖e‖ = 1) (h0 : Φ e 0 ≠ 0) :
    Metric.infDist q (AffineSubspace.mk' p V : Set Plane) =
      |Φ e 0| * |Φ (q - p) 1 - (Φ e 1 / Φ e 0) * Φ (q - p) 0| := by
  let w : Plane := Φ e
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← norm_plane_sq w, Φ.norm_map, hn, one_pow]
  let n : Plane := Φ.symm (WithLp.toLp 2 ![-w 1, w 0])
  have hn_norm : ‖n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Φ.symm.norm_map, norm_plane_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith [hw_sq]
  have hne_orth : ⟪e, n⟫ = 0 := by
    rw [← Φ.inner_map_map, Φ.apply_symm_apply, plane_inner_eq]; simp [w]; ring
  have hn_perp : n = perpVec e ∨ n = -perpVec e := by
    have hdec := ortho_decomp hn n
    rw [real_inner_comm, hne_orth, zero_smul, zero_add] at hdec
    have hc2 : ⟪n, perpVec e⟫ ^ 2 = 1 := by
      have h1 : ‖n‖ = |⟪n, perpVec e⟫| := by
        conv_lhs => rw [hdec]
        rw [norm_smul, norm_perpVec, hn, mul_one, Real.norm_eq_abs]
      rw [hn_norm] at h1; nlinarith [sq_abs ⟪n, perpVec e⟫]
    exact (sq_eq_one_iff.mp hc2).elim (fun hc ↦ Or.inl (by rw [hdec, hc, one_smul]))
      fun hc ↦ Or.inr (by rw [hdec, hc, neg_one_smul])
  rw [infDist_eq_abs_inner_perp (isAffineLine_mk' hV) (AffineSubspace.self_mem_mk' p V)
    (mem_direction_mk' he) hn q,
    show |⟪q - p, perpVec e⟫| = |⟪q - p, n⟫| by rcases hn_perp with h | h <;> simp [h],
    ← Φ.inner_map_map, Φ.apply_symm_apply, plane_inner_eq]
  change |Φ (q - p) 0 * -(w 1) + Φ (q - p) 1 * w 0| = _
  have hw0 : w 0 ≠ 0 := h0
  rw [show Φ (q - p) 0 * -(w 1) + Φ (q - p) 1 * w 0 =
    w 0 * (Φ (q - p) 1 - (w 1 / w 0) * Φ (q - p) 0) by field_simp; ring, abs_mul]

private lemma slope_sub_le_two_mul_lineAngle {Φ : Plane ≃ₗᵢ[ℝ] Plane}
    {V₁ V₂ : Submodule ℝ Plane} {p₁ p₂ e₁ e₂ : Plane}
    (hV₁ : Module.finrank ℝ V₁ = 1) (hV₂ : Module.finrank ℝ V₂ = 1)
    (he₁ : e₁ ∈ V₁) (hn₁ : ‖e₁‖ = 1) (he₂ : e₂ ∈ V₂) (hn₂ : ‖e₂‖ = 1)
    (h0₁ : 3 / 4 ≤ |Φ e₁ 0|) (h0₂ : 3 / 4 ≤ |Φ e₂ 0|) :
    |Φ e₁ 1 / Φ e₁ 0 - Φ e₂ 1 / Φ e₂ 0| ≤
      2 * lineAngle (AffineSubspace.mk' p₁ V₁) (AffineSubspace.mk' p₂ V₂) := by
  rw [div_sub_div _ _ (abs_pos.mp (by linarith)) (abs_pos.mp (by linarith)), abs_div, abs_mul]
  have hdet_sq : (Φ e₁ 1 * Φ e₂ 0 - Φ e₁ 0 * Φ e₂ 1) ^ 2 =
      Real.sin (lineAngle (AffineSubspace.mk' p₁ V₁) (AffineSubspace.mk' p₂ V₂)) ^ 2 := by
    rw [sin_lineAngle_sq (isAffineLine_mk' hV₁) (isAffineLine_mk' hV₂)
      (mem_direction_mk' he₁) hn₁ (mem_direction_mk' he₂) hn₂, ← Φ.inner_map_map, plane_inner_eq]
    have h1 := norm_plane_sq (Φ e₁); rw [Φ.norm_map, hn₁, one_pow] at h1
    have h2 := norm_plane_sq (Φ e₂); rw [Φ.norm_map, hn₂, one_pow] at h2; nlinarith
  have hdet : |Φ e₁ 1 * Φ e₂ 0 - Φ e₁ 0 * Φ e₂ 1| =
      Real.sin (lineAngle (AffineSubspace.mk' p₁ V₁) (AffineSubspace.mk' p₂ V₂)) := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (sin_lineAngle_nonneg _ _), sq_abs, hdet_sq]
  rw [hdet, div_le_iff₀ (by positivity)]
  have hdenom : (9 / 16 : ℝ) ≤ |Φ e₁ 0| * |Φ e₂ 0| := by nlinarith
  nlinarith [Real.sin_le (lineAngle_nonneg (AffineSubspace.mk' p₁ V₁)
    (AffineSubspace.mk' p₂ V₂)), lineAngle_nonneg (AffineSubspace.mk' p₁ V₁)
    (AffineSubspace.mk' p₂ V₂)]

private lemma exists_pos_rpow_le {γ C ε : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ t > 0, C * t ^ γ ≤ ε := by
  refine ⟨(ε / (C + 1)) ^ γ⁻¹, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  rw [Real.rpow_inv_rpow (by positivity) hγ.ne']
  have h1 := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith)
    (show 0 ≤ ε / (C + 1) by positivity)
  rwa [mul_div_cancel₀ _ (by linarith)] at h1

private lemma exists_dyadic_bracket {r₀ r : ℝ} (hr : 0 < r) (hrle : r ≤ r₀) :
    ∃ k : ℕ, r₀ * (1 / 2 : ℝ) ^ (k + 1) < r ∧ r ≤ r₀ * (1 / 2 : ℝ) ^ k := by
  classical
  have htend : Tendsto (fun n : ℕ ↦ r₀ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r₀
  have hex : ∃ n : ℕ, r₀ * (1 / 2 : ℝ) ^ n < r := (htend.eventually (gt_mem_nhds hr)).exists
  let m := Nat.find hex
  have hm_spec : r₀ * (1 / 2 : ℝ) ^ m < r := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h ↦ by rw [h, pow_zero, mul_one] at hm_spec; linarith
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)
  exact ⟨m - 1, hm_eq ▸ hm_spec,
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) one_pos))⟩

/-! ### 4. Dyadic tangent field, surjectivity, and proof of Proposition 1 -/

private lemma exists_tangent_field {Γ K : Set Plane} {γ r₀ M : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hr₀ : 0 < r₀) (hM : 0 < M) (hK : K ⊆ Γ)
    (hbilat : ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → bilateralBeta Γ x r < 1 / 64)
    (hjones : ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → jonesBeta Γ x r ≤ M * r ^ γ) :
    ∃ (T : Plane → Submodule ℝ Plane) (C₃ C₄ C₆ : ℝ), 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₆ ∧
      (∀ x ∈ K, Module.finrank ℝ (T x) = 1) ∧
      (∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → ∀ y ∈ Γ ∩ Metric.ball x r,
        Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane) ≤ C₃ * r ^ (γ + 1)) ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y < r₀ / 2 →
        Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane) ≤ C₄ * dist x y ^ (γ + 1)) ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y < r₀ / 4 →
        lineAngle (AffineSubspace.mk' x (T x)) (AffineSubspace.mk' y (T y)) ≤
          C₆ * dist x y ^ γ) := by
  classical
  have hexL (x : Plane) (hx : x ∈ K) (r : ℝ) (hr : 0 < r) (hrle : r ≤ r₀) :
      ∃ L : AffineSubspace ℝ Plane, IsAffineLine L ∧ ((L : Set Plane) ∩ Metric.ball x r).Nonempty ∧
        ∀ y ∈ Γ ∩ Metric.ball x r, Metric.infDist y (L : Set Plane) ≤ 2 * M * r ^ (γ + 1) := by
    have hlt : jonesBeta Γ x r < 2 * M * r ^ γ := (hjones x hx r hr hrle).trans_lt
      (by have := Real.rpow_pos_of_pos hr γ; nlinarith)
    obtain ⟨L, hL, hne, hd⟩ := exists_affineLine_of_jonesBeta_lt hr hlt
    exact ⟨L, hL, hne, fun y hy ↦
      (hd y hy).trans_eq (by rw [Real.rpow_add hr, Real.rpow_one]; ring)⟩
  let approxLine (x : Plane) (r : ℝ) : AffineSubspace ℝ Plane :=
    if h : x ∈ K ∧ 0 < r ∧ r ≤ r₀ then Classical.choose (hexL x h.1 r h.2.1 h.2.2) else ⊥
  have hL_spec {x : Plane} {r : ℝ} (hx : x ∈ K) (hr : 0 < r) (hrle : r ≤ r₀) :
      IsAffineLine (approxLine x r) ∧ ((approxLine x r : Set Plane) ∩ Metric.ball x r).Nonempty ∧
        ∀ y ∈ Γ ∩ Metric.ball x r,
          Metric.infDist y (approxLine x r : Set Plane) ≤ 2 * M * r ^ (γ + 1) := by
    have h : x ∈ K ∧ 0 < r ∧ r ≤ r₀ := ⟨hx, hr, hrle⟩
    simp only [approxLine, h]; exact Classical.choose_spec (hexL x hx r hr hrle)
  let C₁ : ℝ := 16 * Real.pi * M
  have hscale_cmp {x : Plane} {r s : ℝ} (hx : x ∈ K) (hs : 0 < s) (hsr : s ≤ r)
      (hrs : r / 2 ≤ s) (hrle : r ≤ r₀) :
      lineAngle (approxLine x r) (approxLine x s) ≤ C₁ * r ^ γ := by
    have hr : 0 < r := hs.trans_le hsr
    obtain ⟨hLr, hner, hdr⟩ := hL_spec hx hr hrle
    obtain ⟨hLs, hnes, hds⟩ := hL_spec hx hs (hsr.trans hrle)
    obtain ⟨_, _, _, _, _, _, _, w₁, hw₁, w₂, hw₂, hsep, _, _⟩ :=
      exists_bilateral_dir_and_two_pts (hK hx) hs (hbilat x hx s hs (hsr.trans hrle))
    have hsub : Γ ∩ Metric.ball x s ⊆ Γ ∩ Metric.ball x r :=
      inter_subset_inter_right Γ (Metric.ball_subset_ball hsr)
    have hpow_le : s ^ (γ + 1) ≤ r ^ (γ + 1) := Real.rpow_le_rpow hs.le hsr (by linarith)
    have hang := lineAngle_le_of_two_pts (ε₂ := 2 * M * r ^ (γ + 1)) hLr hLs
      (hner.mono inter_subset_left) (hnes.mono inter_subset_left) (half_pos hs) hsep
      ⟨hdr w₁ (hsub hw₁), hdr w₂ (hsub hw₂)⟩
      ⟨(hds w₁ hw₁).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)),
       (hds w₂ hw₂).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))⟩
    have hdiv : Real.pi / (s / 2) ≤ 4 * Real.pi / r := by
      rw [div_le_div_iff₀ (half_pos hs) hr]; nlinarith [Real.pi_pos]
    calc lineAngle (approxLine x r) (approxLine x s)
        ≤ (Real.pi / (s / 2)) * (2 * M * r ^ (γ + 1) + 2 * M * r ^ (γ + 1)) := hang
      _ ≤ (4 * Real.pi / r) * (4 * M * (r ^ γ * r)) := by
          rw [Real.rpow_add hr, Real.rpow_one,
            show 2 * M * (r ^ γ * r) + 2 * M * (r ^ γ * r) = 4 * M * (r ^ γ * r) by ring]
          exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = C₁ * r ^ γ := by dsimp [C₁]; field_simp; ring
  let q : ℝ := (1 / 2 : ℝ) ^ γ
  have hq_lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ₀
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  let ρ (k : ℕ) : ℝ := r₀ * (1 / 2 : ℝ) ^ k
  have hρ_pos (k : ℕ) : 0 < ρ k := by positivity
  have hρ_le (k : ℕ) : ρ k ≤ r₀ :=
    mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hρ_rpow (k : ℕ) : ρ k ^ γ = r₀ ^ γ * q ^ k := by
    dsimp [ρ, q]; rw [Real.mul_rpow hr₀.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  have hexT (x : Plane) (hx : x ∈ K) :
      ∃ V : Submodule ℝ Plane, Module.finrank ℝ V = 1 ∧
        ∀ k : ℕ, lineAngle (approxLine x (ρ k)) (AffineSubspace.mk' x V) ≤
          (Real.pi * C₁ / (2 * (1 - q))) * ρ k ^ γ := by
    let z : ℕ → ℂ := fun k ↦ lineDirSq (approxLine x (ρ k))
    have hstep (k : ℕ) : dist (z k) (z (k + 1)) ≤ (2 * C₁ * r₀ ^ γ) * q ^ k := by
      have hsucc : ρ (k + 1) = ρ k / 2 := by dsimp [ρ]; rw [pow_succ]; ring
      rw [dist_eq_norm]
      calc ‖z k - z (k + 1)‖
          ≤ 2 * lineAngle (approxLine x (ρ k)) (approxLine x (ρ (k + 1))) :=
            norm_lineDirSq_sub_le (hL_spec hx (hρ_pos k) (hρ_le k)).1
              (hL_spec hx (hρ_pos (k + 1)) (hρ_le (k + 1))).1
        _ ≤ 2 * (C₁ * ρ k ^ γ) := mul_le_mul_of_nonneg_left
            (hscale_cmp hx (hρ_pos (k + 1)) (by linarith [hρ_pos k]) (by linarith) (hρ_le k))
            (by norm_num)
        _ = (2 * C₁ * r₀ ^ γ) * q ^ k := by rw [hρ_rpow k]; ring
    obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric q (2 * C₁ * r₀ ^ γ) hq_lt hstep)
    obtain ⟨V, hV, hVw⟩ := exists_submodule_lineDirSq
      (tendsto_nhds_unique hw_tend.norm (by simp [z, norm_lineDirSq]))
    refine ⟨V, hV, fun k ↦ ?_⟩
    have hdist := dist_le_of_le_geometric_of_tendsto q (2 * C₁ * r₀ ^ γ) hq_lt hstep hw_tend k
    rw [dist_eq_norm] at hdist
    calc lineAngle (approxLine x (ρ k)) (AffineSubspace.mk' x V)
        ≤ (Real.pi / 4) * ‖z k - w‖ := by
          simpa [z, hVw x] using lineAngle_le_norm_lineDirSq_sub
            (hL_spec hx (hρ_pos k) (hρ_le k)).1 (isAffineLine_mk' (x := x) hV)
      _ ≤ (Real.pi / 4) * ((2 * C₁ * r₀ ^ γ) * q ^ k / (1 - q)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (Real.pi * C₁ / (2 * (1 - q))) * ρ k ^ γ := by rw [hρ_rpow k]; field_simp; ring
  let T (x : Plane) : Submodule ℝ Plane := if h : x ∈ K then Classical.choose (hexT x h) else ⊥
  have hT_fin {x : Plane} (hx : x ∈ K) : Module.finrank ℝ (T x) = 1 := by
    have hTx : T x = Classical.choose (hexT x hx) := by simp [T, hx]
    rw [hTx]; exact (Classical.choose_spec (hexT x hx)).1
  have hT_dyadic {x : Plane} (hx : x ∈ K) (k : ℕ) :
      lineAngle (approxLine x (ρ k)) (AffineSubspace.mk' x (T x)) ≤
        (Real.pi * C₁ / (2 * (1 - q))) * ρ k ^ γ := by
    have hTx : T x = Classical.choose (hexT x hx) := by simp [T, hx]
    rw [hTx]; exact (Classical.choose_spec (hexT x hx)).2 k
  let C₂ : ℝ := 2 * (C₁ + Real.pi * C₁ / (2 * (1 - q)))
  have hT_all {x : Plane} {r : ℝ} (hx : x ∈ K) (hr : 0 < r) (hrle : r ≤ r₀) :
      lineAngle (approxLine x r) (AffineSubspace.mk' x (T x)) ≤ C₂ * r ^ γ := by
    obtain ⟨k, hlo, hhi⟩ := exists_dyadic_bracket hr hrle
    have hsucc : ρ (k + 1) = ρ k / 2 := by dsimp [ρ]; rw [pow_succ]; ring
    have hpow : ρ k ^ γ ≤ 2 * r ^ γ :=
      (Real.rpow_le_rpow (hρ_pos k).le (show ρ k ≤ 2 * r by linarith) hγ₀.le).trans
        (by rw [Real.mul_rpow (by norm_num) hr.le]
            exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
              hγ₁).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg hr.le γ))
    calc lineAngle (approxLine x r) (AffineSubspace.mk' x (T x))
        ≤ lineAngle (approxLine x r) (approxLine x (ρ k)) +
            lineAngle (approxLine x (ρ k)) (AffineSubspace.mk' x (T x)) :=
          lineAngle_triangle (hL_spec hx hr hrle).1 (hL_spec hx (hρ_pos k) (hρ_le k)).1
            (isAffineLine_mk' (hT_fin hx))
      _ = lineAngle (approxLine x (ρ k)) (approxLine x r) +
            lineAngle (approxLine x (ρ k)) (AffineSubspace.mk' x (T x)) := by rw [lineAngle_comm]
      _ ≤ C₁ * ρ k ^ γ + (Real.pi * C₁ / (2 * (1 - q))) * ρ k ^ γ :=
          add_le_add (hscale_cmp hx hr hhi (by linarith) (hρ_le k)) (hT_dyadic hx k)
      _ ≤ (C₁ + Real.pi * C₁ / (2 * (1 - q))) * (2 * r ^ γ) := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₂ * r ^ γ := by dsimp [C₂]; ring
  let C₃ : ℝ := 4 * M + 2 * C₂
  have hinf_ball {x y : Plane} {r : ℝ} (hx : x ∈ K) (hr : 0 < r) (hrle : r ≤ r₀)
      (hy : y ∈ Γ ∩ Metric.ball x r) :
      Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane) ≤ C₃ * r ^ (γ + 1) := by
    obtain ⟨hLr, hner, hdr⟩ := hL_spec hx hr hrle
    have hdyx : dist y x ≤ r := (mem_ball.mp hy.2).le
    calc Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane)
        ≤ Metric.infDist y (approxLine x r : Set Plane) +
            Metric.infDist x (approxLine x r : Set Plane) +
            2 * dist y x * lineAngle (approxLine x r) (AffineSubspace.mk' x (T x)) :=
          infDist_mk'_le_of_affineLine hLr (hner.mono inter_subset_left) (hT_fin hx)
      _ ≤ 2 * M * r ^ (γ + 1) + 2 * M * r ^ (γ + 1) + 2 * r * (C₂ * r ^ γ) :=
          add_le_add (add_le_add (hdr y hy) (hdr x ⟨hK hx, mem_ball_self hr⟩))
            (mul_le_mul (by linarith) (hT_all hx hr hrle) (lineAngle_nonneg _ _) (by positivity))
      _ = C₃ * r ^ (γ + 1) := by dsimp [C₃]; rw [Real.rpow_add hr, Real.rpow_one]; ring
  let C₄ : ℝ := C₃ * (2 : ℝ) ^ (γ + 1)
  have hinf_pt {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (hd : dist x y < r₀ / 2) :
      Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane) ≤ C₄ * dist x y ^ (γ + 1) := by
    rcases eq_or_ne x y with rfl | hne
    · rw [dist_self, Real.zero_rpow (by linarith), mul_zero,
        infDist_zero_of_mem (AffineSubspace.self_mem_mk' x (T x))]
    · have hdpos : 0 < dist x y := dist_pos.mpr hne
      calc Metric.infDist y (AffineSubspace.mk' x (T x) : Set Plane)
          ≤ C₃ * (2 * dist x y) ^ (γ + 1) := hinf_ball hx (by linarith) (by linarith)
            ⟨hK hy, by rw [mem_ball, dist_comm]; linarith⟩
        _ = C₄ * dist x y ^ (γ + 1) := by
            dsimp [C₄]; rw [Real.mul_rpow (by norm_num) hdpos.le]; ring
  let C₅ : ℝ := 4 * Real.pi * M * (4 : ℝ) ^ (γ + 1)
  let C₆ : ℝ := C₂ * (4 : ℝ) ^ γ + C₅ + C₂ * (2 : ℝ) ^ γ
  have hholder {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (hd : dist x y < r₀ / 4) :
      lineAngle (AffineSubspace.mk' x (T x)) (AffineSubspace.mk' y (T y)) ≤ C₆ * dist x y ^ γ := by
    rcases eq_or_ne x y with rfl | hne
    · rw [lineAngle_self (isAffineLine_mk' (hT_fin hx)), dist_self, Real.zero_rpow hγ₀.ne',
        mul_zero]
    · set d := dist x y; have hdpos : 0 < d := dist_pos.mpr hne
      obtain ⟨hLx, hnex, hdx⟩ := hL_spec hx (by linarith : 0 < 4 * d) (by linarith)
      obtain ⟨hLy, hney, hdy⟩ := hL_spec hy (by linarith : 0 < 2 * d) (by linarith)
      obtain ⟨_, _, _, _, _, _, _, w₁, hw₁, w₂, hw₂, hsep, _, _⟩ :=
        exists_bilateral_dir_and_two_pts (hK hy) (by linarith : 0 < 2 * d)
          (hbilat y hy (2 * d) (by linarith) (by linarith))
      have hsub : Γ ∩ Metric.ball y (2 * d) ⊆ Γ ∩ Metric.ball x (4 * d) := fun z hz ↦
        ⟨hz.1, by rw [mem_ball]; linarith [dist_triangle z y x, mem_ball.mp hz.2, dist_comm y x]⟩
      have hpow_le : (2 * d) ^ (γ + 1) ≤ (4 * d) ^ (γ + 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hmid : lineAngle (approxLine x (4 * d)) (approxLine y (2 * d)) ≤ C₅ * d ^ γ := by
        have hang := lineAngle_le_of_two_pts (ε₂ := 2 * M * (4 * d) ^ (γ + 1)) hLx hLy
          (hnex.mono inter_subset_left) (hney.mono inter_subset_left) hdpos (by linarith)
          ⟨hdx w₁ (hsub hw₁), hdx w₂ (hsub hw₂)⟩
          ⟨(hdy w₁ hw₁).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)),
           (hdy w₂ hw₂).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))⟩
        have h4d : (4 * d) ^ (γ + 1) = (4 : ℝ) ^ (γ + 1) * d ^ γ * d := by
          rw [Real.mul_rpow (by norm_num) hdpos.le, Real.rpow_add hdpos, Real.rpow_one]; ring
        refine hang.trans_eq ?_; dsimp [C₅]; rw [h4d]; field_simp; ring
      have htri1 := lineAngle_triangle (isAffineLine_mk' (x := x) (hT_fin hx)) hLx hLy
      have htri2 := lineAngle_triangle (isAffineLine_mk' (x := x) (hT_fin hx)) hLy
        (isAffineLine_mk' (x := y) (hT_fin hy))
      have h1 := hT_all hx (by linarith : 0 < 4 * d) (by linarith)
      have h2 := hT_all hy (by linarith : 0 < 2 * d) (by linarith)
      rw [lineAngle_comm] at h1; rw [Real.mul_rpow (by norm_num) hdpos.le] at h1 h2
      dsimp [C₆]; linarith
  exact ⟨T, C₃, C₄, C₆, by positivity, by positivity, by positivity, fun _ hx ↦ hT_fin hx,
    fun _ hx _ hr hrle _ hy ↦ hinf_ball hx hr hrle hy,
    fun _ hx _ hy hd ↦ hinf_pt hx hy hd, fun _ hx _ hy hd ↦ hholder hx hy hd⟩

private def rotBox (Φ : Plane ≃ₗᵢ[ℝ] Plane) (x₀ : Plane) (a : ℝ) : Set Plane :=
  {p | |Φ (p - x₀) 0| ≤ a ∧ |Φ (p - x₀) 1| ≤ 2 * a}

private lemma local_box_surj {Γ : Set Plane} {x₀ e₀ : Plane} {γ a r₀ C₃ : ℝ}
    (hγ₀ : 0 < γ) (hΓ_closed : IsClosed Γ) (hx₀ : x₀ ∈ Γ) (he₀ : ‖e₀‖ = 1)
    (ha_pos : 0 < a) (ha_r₀ : a ≤ r₀ / 32) (hC₃_nn : 0 ≤ C₃) (hC₃a : C₃ * a ^ γ ≤ 1 / 64)
    {T : Plane → Submodule ℝ Plane} (hTx₀ : (ℝ ∙ e₀) = T x₀)
    (hT_fin : ∀ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a, Module.finrank ℝ (T p) = 1)
    (hT_ang : ∀ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a,
      lineAngle (AffineSubspace.mk' p (T p)) (AffineSubspace.mk' x₀ (T x₀)) ≤ 1 / 4)
    (hT_ball : ∀ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a,
      ∀ r, 0 < r → r ≤ r₀ → ∀ y ∈ Γ ∩ Metric.ball p r,
        Metric.infDist y (AffineSubspace.mk' p (T p) : Set Plane) ≤ C₃ * r ^ (γ + 1))
    (hbilat : ∀ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a,
      ∀ r, 0 < r → r ≤ r₀ → bilateralBeta Γ p r < 1 / 64)
    (hy_half : ∀ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a, |alignIsometry he₀ (p - x₀) 1| ≤ a / 2)
    {s : ℝ} (hs : s ∈ Set.Ioo (-a) a) :
    ∃ p ∈ Γ ∩ rotBox (alignIsometry he₀) x₀ a, alignIsometry he₀ (p - x₀) 0 = s := by
  set Φ := alignIsometry he₀; set B := rotBox Φ x₀ a
  have hx₀B : x₀ ∈ B := by simp [B, rotBox, ha_pos.le]
  let proj0 : Plane → ℝ := fun p ↦ Φ (p - x₀) 0
  have hproj0_cont : Continuous proj0 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp Φ.continuous).comp
      (continuous_id.sub continuous_const)
  have hB_closed : IsClosed B := (isClosed_le hproj0_cont.abs continuous_const).inter
    (isClosed_le (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp Φ.continuous).comp
      (continuous_id.sub continuous_const)).abs continuous_const)
  have hS_comp : IsCompact (proj0 '' (Γ ∩ B)) :=
    ((isCompact_closedBall x₀ (3 * a)).of_isClosed_subset (hΓ_closed.inter hB_closed)
      (fun p hp ↦ mem_closedBall.mpr (by
        rw [dist_eq_norm, ← Φ.norm_map]
        exact (norm_plane_le_abs_add _).trans (by linarith [hp.2.1, hp.2.2])))).image hproj0_cont
  have h0S : (0 : ℝ) ∈ proj0 '' (Γ ∩ B) := ⟨x₀, ⟨hx₀, hx₀B⟩, by simp [proj0]⟩
  by_contra hnot
  obtain ⟨s₀, ⟨p₀, hp₀, hp₀_proj⟩, hmin⟩ := hS_comp.exists_isMinOn ⟨0, h0S⟩
    (f := fun t ↦ |t - s|) (continuous_id.sub continuous_const).abs.continuousOn
  set r := |s - s₀|
  have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hnot ⟨p₀, hp₀, hp₀_proj.trans h.symm⟩)
  have hr_lt : r < a := by
    have hle : |s₀ - s| ≤ |0 - s| := hmin h0S
    rw [abs_sub_comm, zero_sub, abs_neg] at hle; exact hle.trans_lt (abs_lt.mpr hs)
  set ρ := r / 2; have hρ_def : ρ = r / 2 := rfl; have hρ_pos : 0 < ρ := half_pos hr_pos
  have hρ_le : ρ ≤ r₀ := by linarith
  obtain ⟨V, eV, _, hV, heV_norm, heV_span, hnear, w₁, hw₁, w₂, hw₂, hsep, hdwV₁, hdwV₂⟩ :=
    exists_bilateral_dir_and_two_pts hp₀.1 hρ_pos (hbilat p₀ hp₀ ρ hρ_pos hρ_le)
  have hC₃ρ : C₃ * ρ ^ (γ + 1) ≤ ρ / 64 := by
    rw [Real.rpow_add hρ_pos, Real.rpow_one, ← mul_assoc]
    have hle : C₃ * ρ ^ γ ≤ 1 / 64 := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρ_pos.le (by linarith) hγ₀.le) hC₃_nn).trans hC₃a
    nlinarith
  have hang_VT : lineAngle (AffineSubspace.mk' p₀ V) (AffineSubspace.mk' p₀ (T p₀)) ≤ 1 / 4 := by
    have hang := lineAngle_le_of_two_pts (isAffineLine_mk' hV) (isAffineLine_mk' (hT_fin p₀ hp₀))
      ⟨p₀, AffineSubspace.self_mem_mk' p₀ V⟩ ⟨p₀, AffineSubspace.self_mem_mk' p₀ (T p₀)⟩
      (half_pos hρ_pos) hsep ⟨hdwV₁, hdwV₂⟩
      ⟨(hT_ball p₀ hp₀ ρ hρ_pos hρ_le w₁ hw₁).trans hC₃ρ,
       (hT_ball p₀ hp₀ ρ hρ_pos hρ_le w₂ hw₂).trans hC₃ρ⟩
    have hsimpl : (Real.pi / (ρ / 2)) * (ρ / 64 + ρ / 64) = Real.pi / 16 := by field_simp; ring
    rw [hsimpl] at hang; linarith [Real.pi_lt_four]
  have hang_V0 : lineAngle (AffineSubspace.mk' p₀ V) (AffineSubspace.mk' x₀ (T x₀)) ≤ 1 / 2 :=
    (lineAngle_triangle (isAffineLine_mk' hV) (isAffineLine_mk' (x := p₀) (hT_fin p₀ hp₀))
      (isAffineLine_mk' (hT_fin x₀ ⟨hx₀, hx₀B⟩))).trans (by linarith [hT_ang p₀ hp₀])
  have heV_0 : 1 / 2 ≤ |Φ eV 0| := by
    have heq := abs_coord_one_eq_sin_lineAngle he₀ heV_norm (p := p₀) (x₀ := x₀)
    rw [heV_span, hTx₀] at heq
    have h1 : |Φ eV 1| ≤ 1 / 2 := heq ▸ (Real.sin_le (lineAngle_nonneg _ _)).trans hang_V0
    have hnsq := norm_plane_sq (Φ eV); rw [Φ.norm_map, heV_norm, one_pow] at hnsq
    nlinarith [sq_abs (Φ eV 0), sq_abs (Φ eV 1), abs_nonneg (Φ eV 0), abs_nonneg (Φ eV 1)]
  have heV_0_le : |Φ eV 0| ≤ 1 := by simpa [Φ.norm_map, heV_norm] using abs_coord_le_norm (Φ eV) 0
  let σ : ℝ := if 0 < (s - s₀) * Φ eV 0 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  obtain ⟨p', hp', hdp'⟩ := hnear (σ * (ρ / 2))
    (by rw [abs_mul, hσ_abs, one_mul, abs_of_pos (half_pos hρ_pos)]; linarith)
  let q : Plane := p₀ + (σ * (ρ / 2)) • eV
  have herr' := abs_lt.mp ((abs_coord_le_norm (Φ (p' - q)) 0).trans_lt
    (by rw [Φ.norm_map, ← dist_eq_norm, dist_comm]; exact hdp'))
  have hp'_x₀_0 : proj0 p' = s₀ + ((σ * (ρ / 2)) * Φ eV 0 + Φ (p' - q) 0) := by
    have hqp : Φ (q - p₀) 0 = (σ * (ρ / 2)) * Φ eV 0 := by
      dsimp [q]; rw [add_sub_cancel_left, map_smul]; rfl
    dsimp [proj0]; rw [← hp₀_proj, ← hqp, show p' - x₀ = (p₀ - x₀) + ((q - p₀) + (p' - q)) by abel,
      map_add, map_add]; rfl
  have hp'B1 : |Φ (p' - x₀) 1| ≤ 2 * a := by
    have hp₀_y := hy_half p₀ hp₀
    have hp'_y : |Φ (p' - p₀) 1| < ρ := (abs_coord_le_norm _ 1).trans_lt
      (by rw [Φ.norm_map, ← dist_eq_norm]; exact mem_ball.mp hp'.2)
    have hadd : Φ (p' - x₀) 1 = Φ (p₀ - x₀) 1 + Φ (p' - p₀) 1 := by
      rw [show p' - x₀ = (p₀ - x₀) + (p' - p₀) by abel, map_add]; rfl
    rw [hadd]; linarith [abs_add_le (Φ (p₀ - x₀) 1) (Φ (p' - p₀) 1)]
  have hsign_mul : (s - s₀) * (σ * Φ eV 0) = r * |Φ eV 0| := by
    have hne0 := mul_ne_zero (abs_pos.mp hr_pos) (abs_pos.mp (by linarith : 0 < |Φ eV 0|))
    dsimp [σ]; split_ifs with h
    · rw [one_mul, ← abs_mul, abs_of_pos h]
    · rw [show (s - s₀) * (-1 * Φ eV 0) = -((s - s₀) * Φ eV 0) by ring, ← abs_mul,
        abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hne0)]
  have hlo : r / 8 ≤ (ρ / 2) * |Φ eV 0| := by
    have := mul_le_mul_of_nonneg_left heV_0 (show 0 ≤ ρ / 2 by positivity); linarith
  have hhi : (ρ / 2) * |Φ eV 0| ≤ r / 4 := by
    have := mul_le_mul_of_nonneg_left heV_0_le (show 0 ≤ ρ / 2 by positivity); linarith
  have hs₀_abs : |s₀| ≤ a := by rw [← hp₀_proj]; exact hp₀.2.1
  rw [abs_le] at hs₀_abs
  rcases lt_or_gt_of_ne (show s₀ ≠ s from fun h ↦ abs_pos.mp hr_pos (by linarith)) with hlt | hlt
  · have hr_eq : r = s - s₀ := abs_of_pos (sub_pos.mpr hlt)
    have hσe : σ * Φ eV 0 = |Φ eV 0| :=
      mul_left_cancel₀ (sub_pos.mpr hlt).ne' (by rw [hsign_mul, hr_eq])
    have hmul : (σ * (ρ / 2)) * Φ eV 0 = (ρ / 2) * |Φ eV 0| := by rw [mul_right_comm, hσe]; ring
    rw [hmul] at hp'_x₀_0
    have hp'B0 : |proj0 p'| ≤ a := abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩
    have hbet : |proj0 p' - s| < |s₀ - s| := by
      rw [abs_sub_comm s₀ s, abs_of_neg (by linarith)]; linarith
    exact (hmin ⟨p', ⟨hp'.1, hp'B0, hp'B1⟩, rfl⟩).not_gt hbet
  · have hr_eq : r = -(s - s₀) := abs_of_neg (sub_neg.mpr hlt)
    have hσe : σ * Φ eV 0 = -|Φ eV 0| :=
      mul_left_cancel₀ (sub_neg.mpr hlt).ne (by rw [hsign_mul, hr_eq]; ring)
    have hmul : (σ * (ρ / 2)) * Φ eV 0 = -((ρ / 2) * |Φ eV 0|) := by rw [mul_right_comm, hσe]; ring
    rw [hmul] at hp'_x₀_0
    have hp'B0 : |proj0 p'| ≤ a := abs_le.mpr ⟨by linarith [hs.1], by linarith⟩
    have hbet : |proj0 p' - s| < |s₀ - s| := by
      rw [abs_sub_comm s₀ s, abs_of_pos (by linarith)]; linarith
    exact (hmin ⟨p', ⟨hp'.1, hp'B0, hp'B1⟩, rfl⟩).not_gt hbet

/-- A 1-dimensional vanishing Reifenberg-flat set $\Gamma \subseteq \mathbb{R}^2$ whose Jones
$\beta$-numbers satisfy $\beta(x, r) \le C_K r^\gamma$ ($0 < \gamma \le 1$) on compact subsets
is a $C^{1,\gamma}$ 1-dimensional submanifold of $\mathbb{R}^2$. -/
theorem isC1HolderSubmanifoldOne_of_vanishingReifenbergFlat_jonesBeta
    {Γ : Set Plane} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hRF : IsVanishingReifenbergFlat Γ)
    (hβ : ∀ K ⊆ Γ, IsCompact K → ∃ C_K : ℝ, ∀ x ∈ K, ∀ r, 0 < r → r ≤ 1 →
      jonesBeta Γ x r ≤ C_K * r ^ γ) :
    IsC1HolderSubmanifoldOne γ Γ := by
  classical
  apply isC1HolderSubmanifoldOne_of_local_graph hγ₀ hγ₁
  intro x₀ hx₀
  obtain ⟨hΓ_closed, hRF_flat⟩ := (isVanishingReifenbergFlat_def Γ).mp hRF
  let K : Set Plane := Γ ∩ Metric.closedBall x₀ 1
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ 1).of_isClosed_subset
    (hΓ_closed.inter isClosed_closedBall) inter_subset_right
  obtain ⟨C_K, hCK⟩ := hβ K inter_subset_left hK_comp
  let M : ℝ := max C_K 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C_K 1)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hRF_flat K inter_subset_left hK_comp (1 / 128) (by norm_num)
  let r₀ : ℝ := min (min r₁ 1) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁_pos zero_lt_one) (by norm_num)
  have hbilat : ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → bilateralBeta Γ x r < 1 / 64 := fun x hx r hr hle ↦
    (hr₁ x hx r hr (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))).trans_lt (by norm_num)
  have hjones : ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → jonesBeta Γ x r ≤ M * r ^ γ := fun x hx r hr hle ↦
    (hCK x hx r hr (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_K 1) (Real.rpow_nonneg hr.le γ))
  obtain ⟨T, C₃, C₄, C₆, hC₃_nn, hC₄_nn, hC₆_nn, hT_fin, hT_ball, hT_pt, hT_ang⟩ :=
    exists_tangent_field hγ₀ hγ₁ hr₀_pos hM_pos inter_subset_left hbilat hjones
  have hx₀K : x₀ ∈ K := ⟨hx₀, mem_closedBall_self zero_le_one⟩
  obtain ⟨e₀, _, he₀_norm, he₀_span⟩ := exists_unit_dir_submodule (hT_fin x₀ hx₀K)
  let Φ : Plane ≃ₗᵢ[ℝ] Plane := alignIsometry he₀_norm
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := exists_pos_rpow_le hγ₀ hC₆_nn (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨t₂, ht₂_pos, ht₂⟩ := exists_pos_rpow_le hγ₀ hC₄_nn (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨t₃, ht₃_pos, ht₃⟩ := exists_pos_rpow_le hγ₀ hC₃_nn (by norm_num : (0 : ℝ) < 1 / 64)
  let a : ℝ := min (min (r₀ / 32) (t₁ / 3)) (min (t₂ / 6) t₃)
  have ha_pos : 0 < a := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) ht₃_pos)
  have ha_r₀ : a ≤ r₀ / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have ha_t₁ : 3 * a ≤ t₁ := by
    have : a ≤ t₁ / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have ha_t₂ : 6 * a ≤ t₂ := by
    have : a ≤ t₂ / 6 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have ha_t₃ : a ≤ t₃ := (min_le_right _ _).trans (min_le_right _ _)
  let B : Set Plane := rotBox Φ x₀ a
  have hx₀B : x₀ ∈ B := by simp [B, rotBox, ha_pos.le]
  have hB_dist {p : Plane} (hp : p ∈ B) : dist p x₀ ≤ 3 * a := by
    rw [dist_eq_norm, ← Φ.norm_map]
    exact (norm_plane_le_abs_add _).trans (by linarith [hp.1, hp.2])
  have hB_K {p : Plane} (hp : p ∈ Γ ∩ B) : p ∈ K :=
    ⟨hp.1, mem_closedBall.mpr
      ((hB_dist hp.2).trans (by linarith [min_le_right (min r₁ 1) (1 / 4)]))⟩
  have hB_dist₂ {p q : Plane} (hp : p ∈ B) (hq : q ∈ B) : dist p q ≤ 6 * a :=
    (dist_triangle_right p q x₀).trans (by linarith [hB_dist hp, hB_dist hq])
  let uVec (p : Plane) : Plane :=
    if h : p ∈ K then Classical.choose (exists_unit_dir_submodule (hT_fin p h)) else e₀
  have huVec_spec {p : Plane} (hp : p ∈ K) : uVec p ∈ T p ∧ ‖uVec p‖ = 1 ∧ (ℝ ∙ uVec p) = T p := by
    have h : uVec p = Classical.choose (exists_unit_dir_submodule (hT_fin p hp)) := by
      simp [uVec, hp]
    rw [h]; exact Classical.choose_spec (exists_unit_dir_submodule (hT_fin p hp))
  let slope (p : Plane) : ℝ := Φ (uVec p) 1 / Φ (uVec p) 0
  have hT_ang_x₀ {p : Plane} (hp : p ∈ Γ ∩ B) :
      lineAngle (AffineSubspace.mk' p (T p)) (AffineSubspace.mk' x₀ (T x₀)) ≤ 1 / 4 :=
    (hT_ang p (hB_K hp) x₀ hx₀K ((hB_dist hp.2).trans_lt (by linarith))).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg ((hB_dist hp.2).trans ha_t₁) hγ₀.le) hC₆_nn).trans ht₁)
  have hcoord0 {p : Plane} (hp : p ∈ Γ ∩ B) : 3 / 4 ≤ |Φ (uVec p) 0| ∧ |slope p| ≤ 1 / 3 := by
    obtain ⟨_, hn, hsp⟩ := huVec_spec (hB_K hp)
    have h1 : |Φ (uVec p) 1| ≤ 1 / 4 := by
      have heq := abs_coord_one_eq_sin_lineAngle he₀_norm hn (p := p) (x₀ := x₀)
      rw [hsp, he₀_span] at heq
      exact heq ▸ (Real.sin_le (lineAngle_nonneg _ _)).trans (hT_ang_x₀ hp)
    have hnsq := norm_plane_sq (Φ (uVec p)); rw [Φ.norm_map, hn, one_pow] at hnsq
    have h0 : 3 / 4 ≤ |Φ (uVec p) 0| := by
      nlinarith [sq_abs (Φ (uVec p) 0), sq_abs (Φ (uVec p) 1), abs_nonneg (Φ (uVec p) 0),
        abs_nonneg (Φ (uVec p) 1)]
    refine ⟨h0, ?_⟩
    rw [show |slope p| = |Φ (uVec p) 1| / |Φ (uVec p) 0| from abs_div _ _,
      div_le_iff₀ (by linarith)]; linarith
  have hlin_err {p q : Plane} (hp : p ∈ Γ ∩ B) (hq : q ∈ Γ ∩ B) :
      |Φ (q - p) 1 - slope p * Φ (q - p) 0| ≤ (4 / 3) * C₄ * dist p q ^ (γ + 1) := by
    obtain ⟨hu, hn, _⟩ := huVec_spec (hB_K hp); have h0 := (hcoord0 hp).1
    have hinf := infDist_mk'_eq_coord_slope (Φ := Φ) (p := p) (q := q) (hT_fin p (hB_K hp)) hu hn
      (abs_pos.mp (by linarith))
    have hpt := hT_pt p (hB_K hp) q (hB_K hq) ((hB_dist₂ hp.2 hq.2).trans_lt (by linarith))
    rw [hinf] at hpt
    have := (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans hpt; linarith
  have hlip {p q : Plane} (hp : p ∈ Γ ∩ B) (hq : q ∈ Γ ∩ B) :
      |Φ (q - p) 1| ≤ (1 / 2) * |Φ (q - p) 0| ∧ dist p q ≤ 2 * |Φ (q - p) 0| := by
    have hdist_le : dist p q ≤ |Φ (q - p) 0| + |Φ (q - p) 1| := by
      rw [dist_comm, dist_eq_norm, ← Φ.norm_map]; exact norm_plane_le_abs_add _
    have hpow_le : C₄ * dist p q ^ (γ + 1) ≤ (1 / 16) * dist p q := by
      rcases eq_or_ne p q with rfl | hne
      · rw [dist_self, Real.zero_rpow (by linarith), mul_zero, mul_zero]
      · have hd : 0 < dist p q := dist_pos.mpr hne
        rw [Real.rpow_add hd, Real.rpow_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hd.le ((hB_dist₂ hp.2 hq.2).trans ha_t₂) hγ₀.le) hC₄_nn).trans ht₂)
          hd.le
    have herr := (hlin_err hp hq).trans (show (4 / 3) * C₄ * dist p q ^ (γ + 1) ≤
      (1 / 12) * (|Φ (q - p) 0| + |Φ (q - p) 1|) by linarith)
    have htri : |Φ (q - p) 1| ≤ |slope p| * |Φ (q - p) 0| +
        |Φ (q - p) 1 - slope p * Φ (q - p) 0| := by
      simpa [abs_mul] using abs_add_le (slope p * Φ (q - p) 0)
        (Φ (q - p) 1 - slope p * Φ (q - p) 0)
    have hm := mul_le_mul_of_nonneg_right (hcoord0 hp).2 (abs_nonneg (Φ (q - p) 0))
    have hy : |Φ (q - p) 1| ≤ (1 / 2) * |Φ (q - p) 0| := by linarith [abs_nonneg (Φ (q - p) 0)]
    exact ⟨hy, by linarith [abs_nonneg (Φ (q - p) 0)]⟩
  have huniq {p q : Plane} (hp : p ∈ Γ ∩ B) (hq : q ∈ Γ ∩ B)
      (h0 : Φ (p - x₀) 0 = Φ (q - x₀) 0) : p = q := by
    have hdx : Φ (q - p) 0 = 0 := by
      rw [show q - p = (q - x₀) - (p - x₀) by abel, map_sub]
      change Φ (q - x₀) 0 - Φ (p - x₀) 0 = 0; linarith
    have hd := (hlip hp hq).2; rw [hdx, abs_zero, mul_zero] at hd; exact dist_le_zero.mp hd
  have hsurj {s : ℝ} (hs : s ∈ Set.Ioo (-a) a) : ∃ p ∈ Γ ∩ B, Φ (p - x₀) 0 = s :=
    local_box_surj hγ₀ hΓ_closed hx₀ he₀_norm ha_pos ha_r₀ hC₃_nn
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le ha_t₃ hγ₀.le) hC₃_nn).trans ht₃)
      he₀_span (fun p hp ↦ hT_fin p (hB_K hp)) (fun _ hp ↦ hT_ang_x₀ hp)
      (fun p hp ↦ hT_ball p (hB_K hp)) (fun p hp ↦ hbilat p (hB_K hp))
      (fun p hp ↦ (hlip ⟨hx₀, hx₀B⟩ hp).1.trans (by linarith [hp.2.1])) hs
  let pFun (s : ℝ) : Plane :=
    if h : ∃ p ∈ Γ ∩ B, Φ (p - x₀) 0 = s then Classical.choose h else x₀
  have hpFun_spec {s : ℝ} (hs : s ∈ Set.Ioo (-a) a) : pFun s ∈ Γ ∩ B ∧ Φ (pFun s - x₀) 0 = s := by
    have hex := hsurj hs
    have hpf : pFun s = Classical.choose hex := by
      dsimp only [pFun]; split_ifs with h; exacts [rfl, absurd hex h]
    rw [hpf]; exact Classical.choose_spec hex
  have hpFun_dx {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (-a) a) (hs₂ : s₂ ∈ Set.Ioo (-a) a) :
      Φ (pFun s₂ - pFun s₁) 0 = s₂ - s₁ := by
    rw [show pFun s₂ - pFun s₁ = (pFun s₂ - x₀) - (pFun s₁ - x₀) by abel, map_sub]
    change Φ (pFun s₂ - x₀) 0 - Φ (pFun s₁ - x₀) 0 = s₂ - s₁
    rw [(hpFun_spec hs₁).2, (hpFun_spec hs₂).2]
  have hpFun_dist {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (-a) a) (hs₂ : s₂ ∈ Set.Ioo (-a) a) :
      dist (pFun s₁) (pFun s₂) ≤ 2 * |s₂ - s₁| := by
    have h := (hlip (hpFun_spec hs₁).1 (hpFun_spec hs₂).1).2; rwa [hpFun_dx hs₁ hs₂] at h
  let g (s : ℝ) : ℝ := Φ (pFun s - x₀) 1
  have hg0 : g 0 = 0 := by
    obtain ⟨hp, hproj⟩ := hpFun_spec ⟨by linarith, ha_pos⟩
    have heq : pFun 0 = x₀ := huniq hp ⟨hx₀, hx₀B⟩ (by simpa using hproj)
    simp [g, heq]
  have hderiv {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (-a) a) : HasDerivAt g (slope (pFun s₁)) s₁ := by
    rw [hasDerivAt_iff_tendsto]; set K_d : ℝ := (4 / 3) * C₄ * (2 : ℝ) ^ (γ + 1)
    have hbound : ∀ᶠ s₂ in 𝓝 s₁,
        ‖s₂ - s₁‖⁻¹ * ‖g s₂ - g s₁ - (s₂ - s₁) • slope (pFun s₁)‖ ≤ K_d * |s₂ - s₁| ^ γ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₁] with s₂ hs₂
      rcases eq_or_ne s₂ s₁ with rfl | hne
      · simp [Real.zero_rpow hγ₀.ne']
      · have hdy : Φ (pFun s₂ - pFun s₁) 1 = g s₂ - g s₁ := by
          rw [show pFun s₂ - pFun s₁ = (pFun s₂ - x₀) - (pFun s₁ - x₀) by abel, map_sub]; rfl
        have herr : |g s₂ - g s₁ - slope (pFun s₁) * (s₂ - s₁)| ≤ K_d * |s₂ - s₁| ^ (γ + 1) := by
          conv_lhs => rw [← hpFun_dx hs₁ hs₂, ← hdy]
          calc |Φ (pFun s₂ - pFun s₁) 1 - slope (pFun s₁) * Φ (pFun s₂ - pFun s₁) 0|
              ≤ (4 / 3) * C₄ * dist (pFun s₁) (pFun s₂) ^ (γ + 1) :=
                hlin_err (hpFun_spec hs₁).1 (hpFun_spec hs₂).1
            _ ≤ (4 / 3) * C₄ * (2 * |s₂ - s₁|) ^ (γ + 1) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg (hpFun_dist hs₁ hs₂) (by linarith)) (by positivity)
            _ = K_d * |s₂ - s₁| ^ (γ + 1) := by
                dsimp [K_d]; rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring
        have hpos : 0 < |s₂ - s₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (s₂ - s₁)]
        exact (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hpos.le)).trans_eq
          (by rw [Real.rpow_add hpos, Real.rpow_one]; field_simp)
    have htend0 : Tendsto (fun s₂ ↦ K_d * |s₂ - s₁| ^ γ) (𝓝 s₁) (𝓝 0) := by
      have h1 : Tendsto (fun s₂ ↦ |s₂ - s₁|) (𝓝 s₁) (𝓝 0) := by
        simpa [sub_self] using (continuous_id.sub
          (continuous_const : Continuous fun _ : ℝ ↦ s₁)).abs.tendsto s₁
      simpa [Real.zero_rpow hγ₀.ne'] using
        ((Real.continuous_rpow_const hγ₀.le).continuousAt.tendsto.comp h1).const_mul K_d
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound htend0
  let C₈ : ℝ≥0 := ⟨2 * C₆ * (2 : ℝ) ^ γ, by positivity⟩
  have hHolder : HolderOnWith C₈ γ.toNNReal (deriv g) (Set.Ioo (-a) a) := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq C₈]
    have hd : dist (deriv g s₁) (deriv g s₂) ≤ (C₈ : ℝ) * dist s₁ s₂ ^ γ := by
      rw [(hderiv hs₁).deriv, (hderiv hs₂).deriv, Real.dist_eq, Real.dist_eq]
      have hp₁ := (hpFun_spec hs₁).1; have hp₂ := (hpFun_spec hs₂).1
      obtain ⟨hu₁, hn₁, _⟩ := huVec_spec (hB_K hp₁); obtain ⟨hu₂, hn₂, _⟩ := huVec_spec (hB_K hp₂)
      have hdist : dist (pFun s₁) (pFun s₂) ≤ 2 * |s₁ - s₂| := by
        rw [abs_sub_comm]; exact hpFun_dist hs₁ hs₂
      calc |slope (pFun s₁) - slope (pFun s₂)|
          ≤ 2 * lineAngle (AffineSubspace.mk' (pFun s₁) (T (pFun s₁)))
              (AffineSubspace.mk' (pFun s₂) (T (pFun s₂))) :=
            slope_sub_le_two_mul_lineAngle (hT_fin _ (hB_K hp₁)) (hT_fin _ (hB_K hp₂))
              hu₁ hn₁ hu₂ hn₂ (hcoord0 hp₁).1 (hcoord0 hp₂).1
        _ ≤ 2 * (C₆ * dist (pFun s₁) (pFun s₂) ^ γ) := mul_le_mul_of_nonneg_left
            (hT_ang _ (hB_K hp₁) _ (hB_K hp₂) ((hB_dist₂ hp₁.2 hp₂.2).trans_lt (by linarith)))
            (by norm_num)
        _ ≤ 2 * (C₆ * (2 * |s₁ - s₂|) ^ γ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hγ₀.le) hC₆_nn)
            (by norm_num)
        _ = (C₈ : ℝ) * |s₁ - s₂| ^ γ := by
            rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
            change 2 * (C₆ * (2 ^ γ * |s₁ - s₂| ^ γ)) = (2 * C₆ * 2 ^ γ) * |s₁ - s₂| ^ γ; ring
    have hd' : dist (deriv g s₁) (deriv g s₂) ≤ (C₈ : ℝ) * dist s₁ s₂ ^ (γ.toNNReal : ℝ) := by
      rwa [Real.coe_toNNReal γ hγ₀.le]
    exact (ENNReal.ofReal_le_ofReal hd').trans_eq (by rw [ENNReal.ofReal_mul C₈.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.toNNReal.coe_nonneg])
  have hContDiff : ContDiffOn ℝ 1 g (Set.Ioo (-a) a) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun s hs ↦ (hderiv hs).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide),
      contDiffOn_zero.mpr (hHolder.continuousOn (Real.toNNReal_pos.mpr hγ₀))⟩
  refine ⟨Φ, a, 2 * a, C₈, g, ha_pos, by linarith, hContDiff, hHolder, hg0, fun p hp0 hp1 ↦ ?_⟩
  have hpB : p ∈ B := ⟨(abs_lt.mpr hp0).le, (abs_lt.mpr hp1).le⟩
  obtain ⟨hq, hq0⟩ := hpFun_spec hp0
  refine ⟨fun hpΓ ↦ ?_, fun hgy ↦ ?_⟩
  · have heq : p = pFun (Φ (p - x₀) 0) := huniq ⟨hpΓ, hpB⟩ hq hq0.symm
    dsimp only [g]; rw [← heq]
  · have hΦeq : Φ (p - x₀) = Φ (pFun (Φ (p - x₀) 0) - x₀) := by
      ext i; fin_cases i; exacts [hq0.symm, hgy]
    exact (sub_left_injective (Φ.injective hΦeq)) ▸ hq.1

end Papers.arxiv_2410_18422
