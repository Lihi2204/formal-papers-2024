module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06096.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Constant-Width $\lambda$-Convexity, Inner-Parallel Concavity, Lens Ratio Bounds, and Optimality

Constant-width $(1 / w)$-convexity, planar inner-parallel perimeter monotonicity and concavity
with the Brunn–Minkowski midpoint chain and three-dimensional non-concavity witness, universal
area-perimeter-inradius ratio identity and bounds for planar $\lambda$-convex lenses, homothety and
quadratic inradius-to-area deficit estimates, and the shrunk-disk family establishing the upper
bound $\alpha \le 1 / 2$ on the optimal area-stability exponent for `arXiv:2410.06096`, verified
under standard Lean axioms.

## Source correspondence

- `Stability_Lambda_convex_final.tex`:
  - Section 1.1 Remark (lines 330–332): bodies of constant width $w > 0$ are $(1 / w)$-convex.
  - Section 2.1 `\label{Prop:Concave}` (lines 380–405): decreasing and concave planar
    inner-parallel perimeter, midpoint inclusion and Brunn–Minkowski chain, and convexity on the
    three-dimensional unit ball lens.
  - Section 2.2 (lines 437–465) and `\eqref{Eq:Lens}`: inscribed-triangle area bound, homothety
    inner-parallel perimeter lower bound, quadratic inradius-ratio bound, and universal planar lens
    ratio identity and strict upper bound $< 2$.
  - Section 2.3 `\label{SSec:Optimal}` (lines 468–492): shrunk-disk family $K_0 = B(0, 1 - \delta)$,
    exact area/perimeter/quotient evaluations and $1 + \delta^2 + O(\delta^3)$ expansion,
    concentric perimeter-matched lens Hausdorff distance and symmetry minimization, universal lens
    Hausdorff lower bound, and exponent upper bound $\alpha \le 1 / 2$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

/-! ### 1. Constant-Width Convex Bodies are $(1 / w)$-Convex -/

/-- Euclidean unit-sphere characterization of `ConvexBody.HasConstantWidth`: a convex body in
$\mathbb{R}^n$ has constant width $w$ if and only if its directional width equals $w$ along every
unit vector $u \in S(0, 1)$. -/
theorem hasConstantWidth_iff_sphere {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (w : ℝ) :
    K.HasConstantWidth w ↔ ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u) = w := by
  rw [ConvexBody.hasConstantWidth_iff]
  refine ⟨fun h u hu ↦ h _ ((LinearIsometryEquiv.norm_map _ u).trans
    (mem_sphere_zero_iff_norm.mp hu)), fun h f hf ↦ ?_⟩
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.mpr ((LinearIsometryEquiv.norm_map _ f).trans hf)
  simpa [u] using h u hu

/-- Every convex body $K \subseteq \mathbb{R}^n$ ($n \ge 1$) of constant width $w$ has diameter at
most $w$: $\mathrm{dist}(x, y) \le w$ for all $x, y \in K$. -/
theorem dist_le_of_hasConstantWidth {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.HasConstantWidth w)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ≤ w := by
  have hKw := ConvexBody.hasConstantWidth_iff.mp hK
  by_cases hxy : x = y
  · subst hxy
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let f := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) e₀
    have hf : ‖f‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simp [e₀, PiLp.norm_single]
    have h1 := K.apply_le_supportFun f hx
    have h2 := K.apply_le_supportFun (-f) hx
    have hw := hKw f hf
    rw [ConvexBody.width_def] at hw
    rw [dist_self]; simp only [neg_apply] at h2; linarith
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    let f := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u
    have hw := hKw f ((LinearIsometryEquiv.norm_map _ u).trans hu_norm)
    rw [ConvexBody.width_def] at hw
    have hfx := K.apply_le_supportFun f hx
    have hfy := K.apply_le_supportFun (-f) hy
    have hdiff : f x + (-f) y = ‖x - y‖ := by
      rw [neg_apply, ← sub_eq_add_neg, ← map_sub]
      simp only [f, u, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      rw [inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hnorm_pos.ne']
    rw [dist_eq_norm]; linarith

private lemma interior_nonempty_of_hasConstantWidth {n : ℕ} {w : ℝ} (hw : 0 < w)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.HasConstantWidth w) :
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  have hKw := ConvexBody.hasConstantWidth_iff.mp hK
  by_contra hem
  have htop : affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
    fun h ↦ hem ((K.convex.interior_nonempty_iff_affineSpan_eq_top).mpr h)
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin n),
      z ∉ affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin n))) := by
    by_contra! hall; exact htop (eq_top_iff.mpr fun z _ ↦ hall z)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin n)))
  have hzW : z - x₀ ∉ W := fun hmem ↦ hz (by
    have hdir : z -ᵥ x₀ ∈ (affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin n)))).direction := by
      rw [direction_affineSpan]; exact hmem
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ hx₀))
  obtain ⟨f, u, hfW, hfz⟩ := geometric_hahn_banach_closed_point W.convex
    W.isClosed_of_finiteDimensional hzW
  have hf_zero_on_W : ∀ v ∈ W, f v = 0 := fun v hv ↦ by
    by_contra hfv
    have ht_mem : ((u + 1) / f v) • v ∈ W := W.smul_mem _ hv
    have hft : f (((u + 1) / f v) • v) = u + 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ (u + 1) hfv]
    linarith [hfW _ ht_mem]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hfz hfW; linarith [hfW 0 W.zero_mem]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  have hg_const : ∀ x ∈ K, g x = g x₀ := fun x hx ↦ by
    have hfx : f (x - x₀) = 0 := hf_zero_on_W _ (vsub_mem_vectorSpan ℝ hx hx₀)
    simp [g, sub_eq_zero.mp (map_sub f x x₀ ▸ hfx)]
  have hsup1 : K.supportFun g ≤ g x₀ := K.supportFun_le_iff.mpr fun x hx ↦ (hg_const x hx).le
  have hsup2 : K.supportFun (-g) ≤ -g x₀ :=
    K.supportFun_le_iff.mpr fun x hx ↦ by simp [hg_const x hx]
  have hw_eq := hKw g hg_norm
  rw [ConvexBody.width_def] at hw_eq; linarith

/-- **Constant-Width Bodies are $(1 / w)$-Convex** in $\mathbb{R}^n$ ($n \ge 2$): every convex
body $K \subseteq \mathbb{R}^n$ of constant width $w > 0$ is a $(1 / w)$-convex body. -/
theorem isLambdaConvexBody_of_hasConstantWidth_dim {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.HasConstantWidth w) :
    Convex.IsLambdaConvexBody (1 / w) (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hKw := ConvexBody.hasConstantWidth_iff.mp hK
  have hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    interior_nonempty_of_hasConstantWidth hw hK
  rw [Convex.isLambdaConvexBody_iff_isGloballyLambdaConvex hn (one_div_pos.mpr hw)]
  refine ⟨K.isCompact, K.convex, hInt, fun p hp ↦ ?_⟩
  have hpK : p ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := K.isClosed.closure_eq ▸ hp.1
  obtain ⟨f, hfp⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hp.2
  obtain ⟨a₀, ha₀⟩ := hInt
  have hf_ne : f ≠ 0 := fun h0 ↦ by simpa [h0] using hfp a₀ ha₀
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hclos : closure (interior (K : Set (EuclideanSpace ℝ (Fin n)))) = K :=
    (K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨a₀, ha₀⟩).trans
      K.isClosed.closure_eq
  have hf_le : ∀ y ∈ (K : Set (EuclideanSpace ℝ (Fin n))), f y ≤ f p := fun y hy ↦
    (isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr
      (fun a ha ↦ (hfp a ha).le) (hclos.symm ▸ hy)
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  have hsup_g : K.supportFun g = g p := le_antisymm
    (K.supportFun_le_iff.mpr fun y hy ↦
      mul_le_mul_of_nonneg_left (hf_le y hy) (inv_nonneg.mpr hf_pos.le))
    (K.apply_le_supportFun g hpK)
  obtain ⟨q, hq⟩ := K.exists_mem_supportFace (-g)
  obtain ⟨hqK, hq_eq⟩ := K.mem_supportFace.mp hq
  have hw_eq := hKw g hg_norm
  rw [ConvexBody.width_def, hsup_g, ← hq_eq] at hw_eq
  have hdist_ge : w ≤ dist p q := by
    have hle := (le_abs_self (g (p - q))).trans (Real.norm_eq_abs _ ▸ g.le_opNorm (p - q))
    rw [hg_norm, one_mul, ← dist_eq_norm, map_sub] at hle
    simp only [neg_apply] at hw_eq; linarith
  have h1w : 1 / (1 / w) = w := one_div_one_div w
  refine ⟨q, ?_, fun x hx ↦ ?_⟩
  · rw [mem_sphere, h1w]
    exact le_antisymm (dist_le_of_hasConstantWidth (by omega) hK hpK hqK) hdist_ge
  · rw [mem_closedBall, h1w]; exact dist_le_of_hasConstantWidth (by omega) hK hx hqK

/-- Planar constant-width $(1 / w)$-convexity: every planar convex body of constant width $w > 0$
is a $(1 / w)$-convex body. -/
theorem isLambdaConvexBody_of_hasConstantWidth {w : ℝ} (hw : 0 < w)
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hK : K.HasConstantWidth w) :
    Convex.IsLambdaConvexBody (1 / w) (K : Set (EuclideanSpace ℝ (Fin 2))) :=
  isLambdaConvexBody_of_hasConstantWidth_dim (by decide) hw hK

/-! ### 2. Planar Inner-Parallel Perimeter Monotonicity and Concavity -/

/-- Midpoint inclusion concavity of inner parallel bodies:
$\frac{1}{2} A_t + \frac{1}{2} A_s \subseteq A_{(t + s) / 2}$ for $t, s \ge 0$ and convex $A$. -/
theorem midpoint_innerParallel_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Convex ℝ A) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (1 / 2 : ℝ) • Convex.innerParallel t A + (1 / 2 : ℝ) • Convex.innerParallel s A ⊆
      Convex.innerParallel ((t + s) / 2) A := by
  have h := Convex.smul_innerParallel_add_smul_innerParallel_subset hA hs ht
    ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) * t + (1 / 2) * s = (t + s) / 2 by ring] at h

/-- **Brunn–Minkowski Midpoint Chain for Planar Inner-Parallel Perimeters**: for every planar
convex body $A$ with nonempty interior and every $t, s \in [0, r(A)]$,
$\frac{1}{2} |\partial A_t| + \frac{1}{2} |\partial A_s| \le
|\partial(\frac{1}{2} A_t + \frac{1}{2} A_s)| \le |\partial A_{(t + s) / 2}|$. -/
theorem innerParallel_perimeter_midpoint_chain {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : IsCompact A) (hA : Convex ℝ A) (hAi : (interior A).Nonempty) {t s : ℝ}
    (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) (hs : s ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    (1 / 2 : ℝ) * (μHE[1] (frontier (Convex.innerParallel t A))).toReal +
        (1 / 2 : ℝ) * (μHE[1] (frontier (Convex.innerParallel s A))).toReal ≤
      (μHE[1] (frontier ((1 / 2 : ℝ) • Convex.innerParallel t A +
        (1 / 2 : ℝ) • Convex.innerParallel s A))).toReal ∧
      (μHE[1] (frontier ((1 / 2 : ℝ) • Convex.innerParallel t A +
        (1 / 2 : ℝ) • Convex.innerParallel s A))).toReal ≤
      (μHE[1] (frontier (Convex.innerParallel ((t + s) / 2) A))).toReal := by
  have hAne : A.Nonempty := hAi.mono interior_subset
  set r := SpaceForm.inradius A
  have hm : (t + s) / 2 ∈ Set.Icc 0 r := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  rcases hm.2.eq_or_lt with hmr_eq | hmr_lt
  · have ht_eq : t = r := by linarith [ht.2, hs.2]
    have hs_eq : s = r := by linarith [ht.2, hs.2]
    subst ht_eq hs_eq
    have hconv_r : Convex ℝ (Convex.innerParallel r A) := Convex.convex_innerParallel r hA
    have hcombo : (1 / 2 : ℝ) • Convex.innerParallel r A +
        (1 / 2 : ℝ) • Convex.innerParallel r A = Convex.innerParallel r A :=
      Subset.antisymm
        (by rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
            exact hconv_r hx hy (by norm_num) (by norm_num) (by norm_num))
        (fun x hx ↦ ⟨(1 / 2 : ℝ) • x, Set.smul_mem_smul_set hx,
          (1 / 2 : ℝ) • x, Set.smul_mem_smul_set hx, by dsimp only; rw [← add_smul]; norm_num⟩)
    rw [hcombo, show (r + r) / 2 = r by ring]
    exact ⟨by linarith, le_rfl⟩
  · let Bt := Convex.innerParallelBody hAc hA hAne ht
    let Bs := Convex.innerParallelBody hAc hA hAne hs
    let Bm := Convex.innerParallelBody hAc hA hAne hm
    let Bmid : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • Bt + (1 / 2 : ℝ) • Bs
    have hcoe_mid : (Bmid : Set (EuclideanSpace ℝ (Fin 2))) =
        (1 / 2 : ℝ) • Convex.innerParallel t A + (1 / 2 : ℝ) • Convex.innerParallel s A := by
      simp [Bmid, Bt, Bs, ConvexBody.coe_add, ConvexBody.coe_smul, Convex.coe_innerParallelBody]
    have hmid_int : (interior (Bmid : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
      rw [hcoe_mid]
      by_cases htr : t < r
      · obtain ⟨x₀, hx₀⟩ := Convex.interior_innerParallel_nonempty_of_lt_inradius hAc ht.1 htr
        obtain ⟨y₀, hy₀⟩ := (Convex.innerParallel_nonempty_iff_le_inradius hAc hAne).mpr hs.2
        have hopen : IsOpen ((1 / 2 : ℝ) • interior (Convex.innerParallel t A) +
            (1 / 2 : ℝ) • ({y₀} : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (isOpen_interior.smul₀ (by norm_num)).add_right
        refine ⟨(1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀, interior_mono
          (Set.add_subset_add (Set.smul_set_mono interior_subset)
            (Set.smul_set_mono (Set.singleton_subset_iff.mpr hy₀))) ?_⟩
        rw [hopen.interior_eq]
        exact ⟨_, Set.smul_mem_smul_set hx₀, _, Set.smul_mem_smul_set rfl, rfl⟩
      · have hsr : s < r := by linarith [ht.2]
        obtain ⟨x₀, hx₀⟩ := (Convex.innerParallel_nonempty_iff_le_inradius hAc hAne).mpr ht.2
        obtain ⟨y₀, hy₀⟩ := Convex.interior_innerParallel_nonempty_of_lt_inradius hAc hs.1 hsr
        have hopen : IsOpen ((1 / 2 : ℝ) • ({x₀} : Set (EuclideanSpace ℝ (Fin 2))) +
            (1 / 2 : ℝ) • interior (Convex.innerParallel s A)) :=
          (isOpen_interior.smul₀ (by norm_num)).add_left
        refine ⟨(1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀, interior_mono
          (Set.add_subset_add (Set.smul_set_mono (Set.singleton_subset_iff.mpr hx₀))
            (Set.smul_set_mono interior_subset)) ?_⟩
        rw [hopen.interior_eq]
        exact ⟨_, Set.smul_mem_smul_set rfl, _, Set.smul_mem_smul_set hy₀, rfl⟩
    have hm_int : (interior (Bm : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
      Convex.interior_innerParallel_nonempty_of_lt_inradius hAc hm.1 hmr_lt
    have hmid_eq := Bmid.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hmid_int
    have hm_eq := Bm.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hm_int
    have ht_le := Bt.frontier_le_planarCauchyPerimeter
    have hs_le := Bs.frontier_le_planarCauchyPerimeter
    have hlin : Bmid.planarCauchyPerimeter =
        (1 / 2 : ℝ) * Bt.planarCauchyPerimeter + (1 / 2 : ℝ) * Bs.planarCauchyPerimeter := by
      simp only [Bmid, ConvexBody.planarCauchyPerimeter_add,
        ConvexBody.planarCauchyPerimeter_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmono : Bmid.planarCauchyPerimeter ≤ Bm.planarCauchyPerimeter := by
      refine ConvexBody.planarCauchyPerimeter_mono ?_
      rw [hcoe_mid, Convex.coe_innerParallelBody]
      exact midpoint_innerParallel_subset hA ht.1 hs.1
    rw [hcoe_mid] at hmid_eq
    simp only [Bt, Bs, Bm, Convex.coe_innerParallelBody] at ht_le hs_le hm_eq
    exact ⟨by linarith, by linarith⟩

/-- **Planar Inner-Parallel Perimeter Monotonicity and Concavity**: for any planar convex body $A$
with nonempty interior, $t \mapsto |\partial A_t|$ is strictly decreasing, antitone, and concave on
$[0, r(A)]$. -/
theorem innerParallel_perimeter_strictAntiOn_and_concaveOn {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : IsCompact A) (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    StrictAntiOn (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal)
        (Set.Icc 0 (SpaceForm.inradius A)) ∧
      AntitoneOn (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal)
        (Set.Icc 0 (SpaceForm.inradius A)) ∧
      ConcaveOn ℝ (Set.Icc 0 (SpaceForm.inradius A))
        (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal) :=
  ⟨Convex.strictAntiOn_frontier_innerParallel_planar hAc hA hAi,
    Convex.antitoneOn_frontier_innerParallel_planar hAc hA hAi,
    Convex.concaveOn_frontier_innerParallel_planar hAc hA hAi⟩

private lemma innerParallel_unitBall_eq {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Convex.innerParallel t (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.closedBall 0 (1 - t) := by
  ext x
  rw [Convex.mem_innerParallel, mem_closedBall_zero_iff]
  refine ⟨fun hsub ↦ ?_, fun hx y hy ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; simp [ht.2]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y := x + t • (‖x‖⁻¹ • x)
      have hy_mem : y ∈ Metric.closedBall x t := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
          Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
          inv_mul_cancel₀ hnorm.ne', mul_one]
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub hy_mem)
      have hcoef_nn : 0 ≤ 1 + t * ‖x‖⁻¹ :=
        add_nonneg zero_le_one (mul_nonneg ht.1 (inv_nonneg.mpr hnorm.le))
      rw [show y = (1 + t * ‖x‖⁻¹) • x by dsimp only [y]; rw [add_smul, one_smul, smul_smul],
        norm_smul, Real.norm_of_nonneg hcoef_nn, add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hnorm.ne', mul_one] at hy1
      linarith
  · rw [mem_closedBall_zero_iff]
    calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      _ ≤ (1 - t) + t := add_le_add hx (mem_closedBall.mp hy)
      _ = 1 := sub_add_cancel 1 t

/-- Three-dimensional failure of inner-parallel boundary concavity: on the $1$-convex lens
$L = \overline{B}(0, 1) \subseteq \mathbb{R}^3$, $t \mapsto |\partial L_t|$ is strictly convex and
not concave on $[0, r(L)]$. -/
theorem not_concaveOn_innerParallel_frontier_fin_three :
    let L : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    Convex.IsLambdaLens 1 L ∧
      StrictConvexOn ℝ (Set.Icc 0 (SpaceForm.inradius L))
        (fun t ↦ (μHE[2] (frontier (Convex.innerParallel t L))).toReal) ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 (SpaceForm.inradius L))
        (fun t ↦ (μHE[2] (frontier (Convex.innerParallel t L))).toReal) := by
  intro L
  have hL : Convex.IsLambdaLens 1 L := by
    simpa [L] using Convex.isLambdaLens_closedBall (n := 3) zero_lt_one 0
  have hrL : SpaceForm.inradius L = 1 := by
    simpa using (Convex.inradius_eq_one_div_iff_exists_closedBall (by decide) zero_lt_one
      hL.isLambdaConvexBody).mpr ⟨0, by simp [L]⟩
  set S : ℝ := (μHE[2] (frontier L)).toReal
  have hS_pos : 0 < S :=
    Convex.frontier_pos_of_isLambdaConvexBody (n := 3) (by decide) hL.isLambdaConvexBody
  have heval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (μHE[2] (frontier (Convex.innerParallel t L))).toReal = (1 - t) ^ 2 * S := fun t ht ↦ by
    rw [innerParallel_unitBall_eq ht]
    rcases (sub_nonneg.mpr ht.2).eq_or_lt with h0 | hpos
    · have ht1 : t = 1 := by linarith
      subst ht1
      rw [sub_self, Metric.closedBall_zero]
      have hsub : frontier ({0} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {0} :=
        frontier_subset_closure.trans isClosed_singleton.closure_eq.subset
      rcases Set.subset_singleton_iff_eq.mp hsub with hem | heq
      · simp [hem]
      · rw [heq]; norm_num
        have hscale := congr_arg ENNReal.toReal
          (MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 2 (by norm_num : (1 / 2 : ℝ) ≠ 0)
            ({0} : Set (EuclideanSpace ℝ (Fin 3))))
        rw [Set.smul_set_singleton, smul_zero, ENNReal.toReal_smul, NNReal.smul_def,
          NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg (by norm_num), smul_eq_mul] at hscale
        linarith
    · have hsmul : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 - t) = (1 - t) • L := by
        ext x
        rw [mem_closedBall_zero_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne',
          mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_le_iff₀ hpos, mul_one]
      let H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
        Homeomorph.smulOfNeZero (1 - t) hpos.ne'
      have himg : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), (H : _ → _) '' s = (1 - t) • s := fun s ↦ by
        change (fun x ↦ (1 - t) • x) '' s = (1 - t) • s; exact Set.image_smul
      rw [hsmul, ← himg L, ← H.image_frontier, himg (frontier L),
        MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 2 hpos.ne', ENNReal.toReal_smul,
        NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hpos.le, smul_eq_mul]
  rw [hrL]
  refine ⟨hL, ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, fun hconc ↦ ?_⟩
  · simp only [smul_eq_mul]
    have hcomb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    rw [heval x hx, heval y hy, heval _ hcomb]
    have hdiff : a * (1 - x) ^ 2 + b * (1 - y) ^ 2 - (1 - (a * x + b * y)) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have hb1 : b = 1 - a := by linarith
      subst hb1; ring
    have hpos : 0 < a * b * (x - y) ^ 2 * S :=
      mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) hS_pos
    nlinarith
  · have hmid := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [heval 0 ⟨le_rfl, zero_le_one⟩, heval 1 ⟨zero_le_one, le_rfl⟩,
      show (1 / 2 : ℝ) * 0 + (1 / 2) * 1 = 1 / 2 by norm_num,
      heval (1 / 2) ⟨by norm_num, by norm_num⟩] at hmid
    linarith

/-! ### 3. Universal Planar Lens Ratio Identity and Quadratic Inradius-to-Area Bounds -/

private lemma lens_trig_ratio_bounds {u : ℝ} (hu : u ∈ Set.Ioc 0 (Real.pi / 2)) :
    1 ≤ (4 * u - 2 * Real.sin (2 * u)) / (4 * u * (1 - Real.cos u)) ∧
      (4 * u - 2 * Real.sin (2 * u)) / (4 * u * (1 - Real.cos u)) < 2 := by
  have hu_pos : 0 < u := hu.1
  have hcos_lt : Real.cos u < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
    ⟨le_rfl, Real.pi_nonneg⟩ ⟨hu_pos.le, by linarith [hu.2, Real.pi_pos]⟩ hu_pos
  have hden_pos : 0 < 4 * u * (1 - Real.cos u) := by positivity
  refine ⟨(one_le_div hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩
  · rw [Real.sin_two_mul]
    nlinarith [mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu.2⟩)
      (sub_nonneg.mpr (Real.sin_le hu_pos.le))]
  · set g : ℝ → ℝ := fun t ↦ Real.sin (2 * t) - 4 * t * Real.cos t + 2 * t
    set g' : ℝ → ℝ := fun t ↦ 4 * (t * Real.sin t - Real.cos t * (1 - Real.cos t))
    have hg_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (g' t) t := fun t _ ↦ by
      have hd := (HasDerivAt.sin ((hasDerivAt_id t).const_mul 2) |>.sub
        (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).const_mul 4)).add
        ((hasDerivAt_id t).const_mul 2)
      convert hd using 1
      · ext s; dsimp only [g]; simp [mul_assoc]
      · simp only [id_eq]; dsimp only [g']; rw [Real.cos_two_mul]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hu_pos
      (by dsimp only [g]; fun_prop) hg_deriv
    have hc_pos : 0 < c := hc_mem.1
    have hc_lt : c < Real.pi / 2 := hc_mem.2.trans_le hu.2
    set s := c / 2
    have hs_pos : 0 < s := half_pos hc_pos
    have hcos_s : (1 / 2 : ℝ) < Real.cos s := Real.cos_pi_div_three ▸ Real.strictAntiOn_cos
      ⟨hs_pos.le, by dsimp only [s]; linarith [hc_lt, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by dsimp only [s]; linarith [hc_lt, Real.pi_pos])
    have hsin_s_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs_pos (by dsimp only [s]; linarith [hc_lt, Real.pi_pos])
    have h1_sub_cos : 1 - Real.cos c < c * Real.sin c := by
      have hc2s : c = 2 * s := by dsimp only [s]; ring
      rw [hc2s, Real.cos_two_mul, Real.sin_two_mul,
        show 1 - (2 * Real.cos s ^ 2 - 1) = 2 * Real.sin s ^ 2 by
          linarith [Real.sin_sq_add_cos_sq s]]
      have hlt : Real.sin s < 2 * s * Real.cos s := (Real.sin_le hs_pos.le).trans_lt (by nlinarith)
      nlinarith
    have hcos_c_lt : Real.cos c < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_nonneg⟩ ⟨hc_pos.le, by linarith [hc_lt, Real.pi_pos]⟩ hc_pos
    have hg'_pos : 0 < g' c := by
      dsimp only [g']
      linarith [mul_le_of_le_one_left (sub_pos.mpr hcos_c_lt).le (Real.cos_le_one c)]
    have hgu_pos : 0 < g u := by
      have hg0 : g 0 = 0 := by simp [g]
      have hprod := mul_pos hu_pos hg'_pos
      rw [hc_eq, hg0, sub_zero, sub_zero, mul_div_cancel₀ _ hu_pos.ne'] at hprod
      exact hprod
    dsimp only [g] at hgu_pos; linarith

/-- Closed-form identity for $2 |L| / (|\partial L| r(L))$ on any planar $\lambda$-convex lens
($\lambda > 0$). -/
theorem planar_lens_area_perimeter_inradius_ratio_eq_lam {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsLambdaLens lam L) :
    let P := (μHE[1] (frontier L)).toReal
    2 * volume.real L / (P * SpaceForm.inradius L) =
      (lam * P - 2 * Real.sin (lam * P / 2)) / (lam * P * (1 - Real.cos (lam * P / 4))) := by
  intro P
  rw [Convex.volume_real_planar_isLambdaLens_eq hlam hL,
    Convex.inradius_planar_isLambdaLens_eq hlam hL]
  change 2 * (1 / lam ^ 2 * (lam * P / 2 - Real.sin (lam * P / 2))) /
      (P * (1 / lam * (1 - Real.cos (lam * P / 4)))) = _
  field_simp [hlam.ne']

/-- Closed-form identity for $2 |L| / (|\partial L| r(L))$ on any planar $1$-convex lens. -/
theorem planar_lens_area_perimeter_inradius_ratio_eq {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsLambdaLens 1 L) :
    let P := (μHE[1] (frontier L)).toReal
    2 * volume.real L / (P * SpaceForm.inradius L) =
      (P - 2 * Real.sin (P / 2)) / (P * (1 - Real.cos (P / 4))) := by
  simpa using planar_lens_area_perimeter_inradius_ratio_eq_lam zero_lt_one hL

/-- **Universal Planar Lens Ratio Bounds** ($\lambda > 0$): for every $\lambda > 0$ and every
planar $\lambda$-convex lens $L$, $1 \le 2 |L| / (|\partial L| r(L)) < 2$. -/
theorem planar_lens_area_perimeter_inradius_ratio_bounds {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsLambdaLens lam L) :
    let P := (μHE[1] (frontier L)).toReal
    1 ≤ 2 * volume.real L / (P * SpaceForm.inradius L) ∧
      2 * volume.real L / (P * SpaceForm.inradius L) < 2 := by
  intro P
  have hP := Convex.frontier_planar_isLambdaLens_mem_Ioc hlam hL
  set u := lam * P / 4
  have hu : u ∈ Set.Ioc 0 (Real.pi / 2) := by
    refine ⟨div_pos (mul_pos hlam hP.1) (by norm_num), ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hP.2 hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    dsimp only [u]; linarith
  have heq := planar_lens_area_perimeter_inradius_ratio_eq_lam hlam hL
  dsimp only at heq
  rw [heq, show lam * P = 4 * u by dsimp only [u]; ring,
    show 4 * u / 2 = 2 * u by ring, show 4 * u / 4 = u by ring]
  exact lens_trig_ratio_bounds hu

/-- Universal strict positivity and upper bound $< 2$ for $2 |L| / (|\partial L| r(L))$ on any
planar $1$-convex lens. -/
theorem planar_lens_area_perimeter_inradius_ratio_lt_two {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsLambdaLens 1 L) :
    let P := (μHE[1] (frontier L)).toReal
    0 < 2 * volume.real L / (P * SpaceForm.inradius L) ∧
      2 * volume.real L / (P * SpaceForm.inradius L) < 2 := by
  obtain ⟨hge, hlt⟩ := planar_lens_area_perimeter_inradius_ratio_bounds zero_lt_one hL
  exact ⟨zero_lt_one.trans_le hge, hlt⟩

/-- Concave-graph triangle area bound: for any planar convex body $A$ with nonempty interior and
any $t \in [0, r(A)]$, $\frac{1}{2} (r(A) - t) |\partial A_t| \le |A_t|$. -/
theorem triangle_area_le_volume_innerParallel {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : IsCompact A) (hA : Convex ℝ A) (hAi : (interior A).Nonempty) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    (1 / 2 : ℝ) * (SpaceForm.inradius A - t) *
        (μHE[1] (frontier (Convex.innerParallel t A))).toReal ≤
      volume.real (Convex.innerParallel t A) := by
  set r := SpaceForm.inradius A
  rcases ht.2.eq_or_lt with htr | hlt
  · subst htr; simp only [sub_self, mul_zero, zero_mul]; exact measureReal_nonneg
  · set f : ℝ → ℝ := fun s ↦ (μHE[1] (frontier (Convex.innerParallel s A))).toReal
    have hanti := Convex.antitoneOn_frontier_innerParallel_planar hAc hA hAi
    have hconc := Convex.concaveOn_frontier_innerParallel_planar hAc hA hAi
    have hmono : MonotoneOn (fun s ↦ -f s) (Set.Icc 0 r) :=
      fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy)
    have hint_all : IntegrableOn f (Set.Icc 0 r) volume :=
      (hmono.integrableOn_isCompact isCompact_Icc).neg.congr_fun
        (fun s _ ↦ neg_neg _) measurableSet_Icc
    have hint : IntervalIntegrable f volume t r :=
      (hint_all.mono_set ((convex_Icc 0 r).ordConnected.uIcc_subset ht
        ⟨ht.1.trans hlt.le, le_rfl⟩)).intervalIntegrable
    set g : ℝ → ℝ := fun s ↦ ((r - s) / (r - t)) * f t
    have hg_int : IntervalIntegrable g volume t r :=
      Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) t r
    have hle_on : ∀ s ∈ Set.Icc t r, g s ≤ f s := fun s hs ↦ by
      have ha : 0 ≤ (r - s) / (r - t) := div_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr hlt).le
      have hb : 0 ≤ (s - t) / (r - t) := div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hlt).le
      have hab : (r - s) / (r - t) + (s - t) / (r - t) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hlt).ne']
      have hcomb : ((r - s) / (r - t)) * t + ((s - t) / (r - t)) * r = s := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      have hc := hconc.2 ht ⟨ht.1.trans hlt.le, le_rfl⟩ ha hb hab
      simp only [smul_eq_mul, hcomb] at hc
      dsimp only [g]; nlinarith [mul_nonneg hb (ENNReal.toReal_nonneg : 0 ≤ f r)]
    have hint_le := intervalIntegral.integral_mono_on hlt.le hg_int hint hle_on
    have hvol := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hAc hA ht
    rw [show (2 : ℕ) - 1 = 1 by rfl] at hvol
    have hg_eval : ∫ s in t..r, g s = (1 / 2 : ℝ) * (r - t) * f t := by
      dsimp only [g]
      rw [show (fun s : ℝ ↦ (r - s) / (r - t) * f t) =
          fun s : ℝ ↦ (f t / (r - t)) * r - (f t / (r - t)) * s by ext s; ring,
        intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
      field_simp [(sub_pos.mpr hlt).ne']; ring
    linarith [hvol, hint_le, hg_eval]

/-- Homothety lower bound on inner-parallel perimeter for any planar convex body $K$ with nonempty
interior and any $t \in [0, r(K)]$: $((r(K) - t) / r(K)) |\partial K| \le |\partial K_t|$. -/
theorem homothety_perimeter_le_innerParallel_frontier_of_le_inradius
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius K)) :
    ((SpaceForm.inradius K - t) / SpaceForm.inradius K) * (μHE[1] (frontier K)).toReal ≤
      (μHE[1] (frontier (Convex.innerParallel t K))).toReal := by
  set rK := SpaceForm.inradius K
  have hrK_pos : 0 < rK := Convex.inradius_pos_of_isCompact_convex_nonempty_interior hKc hKi
  rcases ht.2.eq_or_lt with rfl | hlt
  · simp [ENNReal.toReal_nonneg]
  · have hKne : K.Nonempty := hKi.mono interior_subset
    obtain ⟨o, -, hball⟩ := Convex.exists_closedBall_inradius_subset hKc hKne
    have hsub := Convex.homothety_subset_innerParallel_of_closedBall_subset hK hrK_pos hball ht
    let BK : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ⟨K, hK, hKc, hKne⟩
    let Bt := Convex.innerParallelBody hKc hK hKne ht
    let Bhom : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      (1 - t / rK) • BK + (t / rK) • ConvexBody.singleton o
    have hc1 : 0 ≤ 1 - t / rK := sub_nonneg.mpr ((div_le_one hrK_pos).mpr hlt.le)
    have hc2 : 0 ≤ t / rK := div_nonneg ht.1 hrK_pos.le
    have hmono := ConvexBody.planarCauchyPerimeter_mono (A := Bhom) (B := Bt) (by
      simpa [Bhom, BK, Bt, ConvexBody.coe_add, ConvexBody.coe_smul, Convex.coe_innerParallelBody]
        using hsub)
    rw [ConvexBody.planarCauchyPerimeter_add, ConvexBody.planarCauchyPerimeter_smul hc1,
      ConvexBody.planarCauchyPerimeter_smul hc2, ConvexBody.planarCauchyPerimeter_singleton,
      mul_zero, add_zero] at hmono
    have hK_eq := BK.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKi
    have ht_eq := Bt.planarCauchyPerimeter_eq_frontier_of_nonempty_interior
      (Convex.interior_innerParallel_nonempty_of_lt_inradius hKc ht.1 hlt)
    simp only [BK, Bt, Convex.coe_innerParallelBody] at hK_eq ht_eq
    rwa [hK_eq, ht_eq, show 1 - t / rK = (rK - t) / rK by field_simp [hrK_pos.ne']] at hmono

/-- Homothety inner-parallel perimeter lower bound against a perimeter-matched planar
$\lambda$-convex lens: $((r(K) - r(L)) / r(K)) |\partial L| \le |\partial K_{r(L)}|$. -/
theorem homothety_perimeter_le_innerParallel_frontier {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsLambdaConvexBody lam K)
    (hL : Convex.IsLambdaLens lam L)
    (hperim : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    ((SpaceForm.inradius K - SpaceForm.inradius L) / SpaceForm.inradius K) *
        (μHE[1] (frontier L)).toReal ≤
      (μHE[1] (frontier (Convex.innerParallel (SpaceForm.inradius L) K))).toReal := by
  have hrL_pos := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hL.isLambdaConvexBody
  have hr_le := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hperim).1
  rw [← hperim]
  exact homothety_perimeter_le_innerParallel_frontier_of_le_inradius hK.1 hK.2.1 hK.2.2.1
    ⟨hrL_pos.le, hr_le⟩

/-- Combined inscribed-triangle lower bound on the residual inner-parallel area $|K_{r(L)}|$:
$\frac{1}{2} ((r(K) - r(L))^2 / r(K)) |\partial L| \le |K_{r(L)}|$. -/
theorem inradius_deficit_sq_mul_perimeter_le_volume_innerParallel {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsLambdaConvexBody lam K)
    (hL : Convex.IsLambdaLens lam L)
    (hperim : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    (1 / 2 : ℝ) * ((SpaceForm.inradius K - SpaceForm.inradius L) ^ 2 / SpaceForm.inradius K) *
        (μHE[1] (frontier L)).toReal ≤
      volume.real (Convex.innerParallel (SpaceForm.inradius L) K) := by
  have hrL_pos := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hL.isLambdaConvexBody
  have hr_le := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hperim).1
  have hmul := mul_le_mul_of_nonneg_left
    (homothety_perimeter_le_innerParallel_frontier hlam hK hL hperim)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr hr_le))
  exact (le_of_eq (by ring)).trans (hmul.trans
    (triangle_area_le_volume_innerParallel hK.1 hK.2.1 hK.2.2.1 ⟨hrL_pos.le, hr_le⟩))

/-- Exact quadratic upper bound on $r_K / r_L$ from
$\frac{1}{2} ((r_K - r_L)^2 / r_K) P \le \varepsilon A$. -/
theorem inradius_ratio_le_quadratic {r_L r_K P A ε : ℝ} (hr_L : 0 < r_L) (hr : r_L ≤ r_K)
    (hP : 0 < P) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hdef : (1 / 2 : ℝ) * ((r_K - r_L) ^ 2 / r_K) * P ≤ ε * A) :
    let C_L := 2 * A / (P * r_L)
    r_K / r_L ≤ (1 / 2 : ℝ) * (2 + C_L * ε + Real.sqrt ((2 + C_L * ε) ^ 2 - 4)) := by
  intro C_L
  have hr_K : 0 < r_K := hr_L.trans_le hr
  set q := r_K / r_L
  set u := C_L * ε
  have hu_nn : 0 ≤ u := by dsimp only [u, C_L]; positivity
  have hquad : (q - 1) ^ 2 ≤ u * q := by
    have hm := mul_le_mul_of_nonneg_right hdef hr_K.le
    have h1 : (r_K - r_L) ^ 2 * P ≤ 2 * ε * A * r_K := by
      have heq : (1 / 2 : ℝ) * ((r_K - r_L) ^ 2 / r_K) * P * r_K =
          (1 / 2) * ((r_K - r_L) ^ 2 * P) := by field_simp [hr_K.ne']
      linarith
    rw [show (q - 1) ^ 2 = (r_K - r_L) ^ 2 / r_L ^ 2 by dsimp only [q]; field_simp [hr_L.ne'],
      show u * q = 2 * ε * A * r_K / (P * r_L ^ 2) by
        dsimp only [u, C_L, q]; field_simp [hP.ne', hr_L.ne'],
      le_div_iff₀ (by positivity : 0 < P * r_L ^ 2)]
    have heq : (r_K - r_L) ^ 2 / r_L ^ 2 * (P * r_L ^ 2) = (r_K - r_L) ^ 2 * P := by
      field_simp [hr_L.ne']
    linarith
  have hsq : (q - (2 + u) / 2) ^ 2 ≤ ((2 + u) ^ 2 - 4) / 4 := by linarith
  have hrad_nn : 0 ≤ (2 + u) ^ 2 - 4 := by nlinarith
  have hle_sqrt : q - (2 + u) / 2 ≤ Real.sqrt (((2 + u) ^ 2 - 4) / 4) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_div hrad_nn,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    at hle_sqrt
  linarith

/-- Square-root linearization of the quadratic inradius ratio bound for $\varepsilon \in [0, 1]$
when $1 \le C_L \le 2$:
$r_K / r_L \le 1 + 2 C_L \sqrt{\varepsilon} \le 1 + 4 \sqrt{\varepsilon}$. -/
theorem inradius_ratio_le_one_add_four_sqrt {r_L r_K P A ε : ℝ} (hr_L : 0 < r_L) (hr : r_L ≤ r_K)
    (hP : 0 < P) (hC_lo : 1 ≤ 2 * A / (P * r_L)) (hC_hi : 2 * A / (P * r_L) ≤ 2)
    (hε : ε ∈ Set.Icc 0 1)
    (hdef : (1 / 2 : ℝ) * ((r_K - r_L) ^ 2 / r_K) * P ≤ ε * A) :
    let C_L := 2 * A / (P * r_L)
    r_K / r_L ≤ 1 + 2 * C_L * Real.sqrt ε ∧ r_K / r_L ≤ 1 + 4 * Real.sqrt ε := by
  intro C_L
  have hC_nn : 0 ≤ C_L := zero_le_one.trans hC_lo
  have hA : 0 ≤ A := by linarith [(le_div_iff₀ (mul_pos hP hr_L)).mp hC_nn]
  have hq := inradius_ratio_le_quadratic hr_L hr hP hA hε.1 hdef
  dsimp only at hq
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
  have hsqrt_ge : ε ≤ Real.sqrt ε := (Real.sqrt_sq hε.1).symm.trans_le (Real.sqrt_le_sqrt hε_sq)
  have hrad_le : (2 + C_L * ε) ^ 2 - 4 ≤ (3 * C_L * Real.sqrt ε) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hε.1]
    have hC_sq : C_L ≤ C_L ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC_sq hε.1,
      mul_le_mul_of_nonneg_left hε_sq (sq_nonneg C_L)]
  have hsqrt_le : Real.sqrt ((2 + C_L * ε) ^ 2 - 4) ≤ 3 * C_L * Real.sqrt ε :=
    (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (by positivity))
  have h1 : r_K / r_L ≤ 1 + 2 * C_L * Real.sqrt ε := by
    linarith [mul_le_mul_of_nonneg_left hsqrt_ge hC_nn]
  exact ⟨h1, h1.trans (by nlinarith [Real.sqrt_nonneg ε])⟩

/-- Small-$\varepsilon$ square-root bound ($\varepsilon \in [0, 1 / 16]$, $2 A / (P r_L) \le 2$):
$r_K / r_L \le 1 + 2 \sqrt{\varepsilon}$. -/
theorem inradius_ratio_le_one_add_two_sqrt {r_L r_K P A ε : ℝ} (hr_L : 0 < r_L) (hr : r_L ≤ r_K)
    (hP : 0 < P) (hA : 0 ≤ A) (hC_hi : 2 * A / (P * r_L) ≤ 2) (hε : ε ∈ Set.Icc 0 (1 / 16))
    (hdef : (1 / 2 : ℝ) * ((r_K - r_L) ^ 2 / r_K) * P ≤ ε * A) :
    r_K / r_L ≤ 1 + 2 * Real.sqrt ε := by
  have hq := inradius_ratio_le_quadratic hr_L hr hP hA hε.1 hdef
  dsimp only at hq
  set C_L := 2 * A / (P * r_L)
  have hC_nn : 0 ≤ C_L := by dsimp only [C_L]; positivity
  have hu_le : C_L * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hC_hi hε.1
  have h4_nn : 0 ≤ 4 * ε := mul_nonneg (by norm_num) hε.1
  have hε_le_sqrt : 4 * ε ≤ Real.sqrt ε :=
    (Real.sqrt_sq h4_nn).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [hε.1, hε.2]))
  have hrad_le : (2 + C_L * ε) ^ 2 - 4 ≤ (3 * Real.sqrt ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε.1]; nlinarith [hε.1, hε.2, mul_nonneg hC_nn hε.1]
  have h3_nn : 0 ≤ 3 * Real.sqrt ε := mul_nonneg (by norm_num) (Real.sqrt_nonneg ε)
  have hsqrt_le : Real.sqrt ((2 + C_L * ε) ^ 2 - 4) ≤ 3 * Real.sqrt ε :=
    (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq h3_nn)
  have hq' : r_K / r_L ≤ (1 / 2 : ℝ) * (2 + C_L * ε + Real.sqrt ((2 + C_L * ε) ^ 2 - 4)) := hq
  linarith [Real.sqrt_nonneg ε]

/-! ### 4. Shrunk-Disk Family and Optimality of the Stability Exponent $\alpha \le 1 / 2$ -/

/-- The shrunk-disk family $K_0(\delta) = \overline{B}(0, 1 - \delta) \subseteq \mathbb{R}^2$. -/
def diskExample (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 (1 - δ)

/-- Function-level unfolding of `diskExample`. -/
theorem diskExample_def :
    diskExample = fun δ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - δ) := by rfl

/-- Pointwise unfolding of `diskExample`. -/
@[simp] theorem diskExample_apply (δ : ℝ) :
    diskExample δ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - δ) := by rfl

/-- Membership characterization for `diskExample`. -/
theorem mem_diskExample {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskExample δ ↔ ‖x‖ ≤ 1 - δ := by simp

/-- For every $\delta \in (0, 1)$, `diskExample δ` is a $1$-convex body in $\mathbb{R}^2$. -/
theorem isLambdaConvexBody_diskExample {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    Convex.IsLambdaConvexBody 1 (diskExample δ) := by
  have hr_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  rw [Convex.isLambdaConvexBody_iff_isGloballyLambdaConvex (by decide) zero_lt_one,
    diskExample_apply]
  refine ⟨isCompact_closedBall 0 (1 - δ), convex_closedBall 0 (1 - δ),
    ⟨0, by rw [interior_closedBall 0 hr_pos.ne']; exact Metric.mem_ball_self hr_pos⟩, fun p hp ↦ ?_⟩
  rw [frontier_closedBall 0 hr_pos.ne', mem_sphere_zero_iff_norm] at hp
  let z : EuclideanSpace ℝ (Fin 2) := -(δ / (1 - δ)) • p
  have hz_norm : ‖z‖ = δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ.1 hr_pos), hp,
      div_mul_cancel₀ _ hr_pos.ne']
  refine ⟨z, ?_, fun x hx ↦ ?_⟩
  · have hcoef : (1 : ℝ) + δ / (1 - δ) = 1 / (1 - δ) := by field_simp [hr_pos.ne']; ring
    have hpz : p - z = (1 / (1 - δ)) • p := by
      dsimp only [z]; rw [neg_smul, sub_neg_eq_add, ← hcoef, add_smul, one_smul]
    rw [mem_sphere, dist_eq_norm, one_div_one, hpz, norm_smul,
      Real.norm_of_nonneg (by positivity), hp, one_div_mul_cancel hr_pos.ne']
  · rw [mem_closedBall, dist_eq_norm, one_div_one]
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
      _ ≤ (1 - δ) + δ := add_le_add (mem_closedBall_zero_iff.mp hx) hz_norm.le
      _ = 1 := sub_add_cancel 1 δ

/-- Area evaluation on `diskExample δ` for $\delta \in (0, 1)$:
$|K_0(\delta)| = \pi (1 - \delta)^2$. -/
theorem volume_real_diskExample {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    volume.real (diskExample δ) = Real.pi * (1 - δ) ^ 2 := by
  have hr_nn : 0 ≤ 1 - δ := (sub_pos.mpr hδ.2).le
  rw [diskExample_apply, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nn,
    ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

/-- Perimeter evaluation on `diskExample δ` for $\delta \in (0, 1)$:
$|\partial K_0(\delta)| = 2 \pi (1 - \delta)$. -/
theorem frontier_diskExample {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (μHE[1] (frontier (diskExample δ))).toReal = 2 * Real.pi * (1 - δ) := by
  have hr_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hInt : (interior (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - δ) hr_pos.le :
      Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    rw [ConvexBody.coe_closedBall, interior_closedBall 0 hr_pos.ne']
    exact ⟨0, Metric.mem_ball_self hr_pos⟩
  have heq := (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - δ)
    hr_pos.le).planarCauchyPerimeter_eq_frontier_of_nonempty_interior hInt
  rw [ConvexBody.planarCauchyPerimeter_closedBall, ConvexBody.coe_closedBall] at heq
  exact diskExample_apply δ ▸ heq.symm

/-- Lens area profile at the perimeter $2 \pi (1 - \delta)$ of `diskExample δ`:
$\mathcal{F}(2 \pi (1 - \delta)) = \pi (1 - \delta) - \sin(\pi (1 - \delta))$. -/
theorem lensVolumeProfile_diskExample {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    lensVolumeProfile 2 1 (2 * Real.pi * (1 - δ)) =
      Real.pi * (1 - δ) - Real.sin (Real.pi * (1 - δ)) := by
  have hx : 2 * Real.pi * (1 - δ) ∈ Set.Icc 0 (2 * Real.pi / 1) :=
    ⟨by nlinarith [Real.pi_pos, hδ.2], by nlinarith [Real.pi_pos, hδ.1]⟩
  rw [planar_lensVolumeProfile_eq zero_lt_one hx]
  simp only [one_pow, div_one, one_mul]; congr 1 <;> ring

/-- Exact lens isoperimetric quotient of `diskExample δ` for $\delta \in (0, 1)$. -/
theorem lensIsoperimetricQuotient_diskExample {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    lensIsoperimetricQuotient 1 (diskExample δ) =
      Real.pi * (1 - δ) ^ 2 / (Real.pi * (1 - δ) - Real.sin (Real.pi * δ)) := by
  rw [lensIsoperimetricQuotient_apply, volume_real_diskExample hδ, frontier_diskExample hδ,
    lensVolumeProfile_diskExample hδ,
    show Real.pi * (1 - δ) = Real.pi - Real.pi * δ by ring, Real.sin_pi_sub]

/-- Quadratic upper bound and cubic Taylor remainder for $\mathcal{I}(\mathrm{diskExample}\;\delta)$
on $(0, 1 / 4]$: $\mathcal{I}(K_0(\delta)) \le 1 + 2 \delta^2$ and
$|\mathcal{I}(K_0(\delta)) - (1 + \delta^2)| \le 8 \delta^3$. -/
theorem lensIsoperimetricQuotient_diskExample_bounds {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 4)) :
    lensIsoperimetricQuotient 1 (diskExample δ) ≤ 1 + 2 * δ ^ 2 ∧
      |lensIsoperimetricQuotient 1 (diskExample δ) - (1 + δ ^ 2)| ≤ 8 * δ ^ 3 := by
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  rw [lensIsoperimetricQuotient_diskExample hδ_Ioo]
  have hπδ_pos : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ.1
  have hsin_le : Real.sin (Real.pi * δ) ≤ Real.pi * δ := Real.sin_le hπδ_pos.le
  have hsin_gt : Real.pi * δ - (Real.pi * δ) ^ 3 / 6 < Real.sin (Real.pi * δ) :=
    Real.sin_gt_sub_cube hπδ_pos
  have hsin_nn : 0 ≤ Real.sin (Real.pi * δ) :=
    (Real.sin_pos_of_pos_of_lt_pi hπδ_pos (by nlinarith [Real.pi_pos, hδ.2])).le
  set D := Real.pi * (1 - δ) - Real.sin (Real.pi * δ)
  have hD_ge : Real.pi / 2 ≤ D := by dsimp only [D]; nlinarith [Real.pi_pos, hδ.2]
  have hD_pos : 0 < D := by linarith [Real.pi_pos]
  refine ⟨(div_le_iff₀ hD_pos).mpr ?_, ?_⟩
  · dsimp only [D]
    nlinarith [Real.pi_pos, hδ.1, hδ.2, mul_nonneg (sq_nonneg δ) hsin_nn,
      mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hsin_le)]
  · rw [div_sub' hD_pos.ne', abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos,
      mul_comm D (1 + δ ^ 2)]
    set N := Real.pi * (1 - δ) ^ 2 - (1 + δ ^ 2) * D
    have hN_eq : N = -(Real.pi * δ - Real.sin (Real.pi * δ)) +
        δ ^ 2 * (Real.pi * δ + Real.sin (Real.pi * δ)) := by dsimp only [N, D]; ring
    have hπ_lt : Real.pi < 4 := Real.pi_lt_four
    have hδ3_pos : 0 < δ ^ 3 := pow_pos hδ.1 3
    have hN_hi : N ≤ 8 * δ ^ 3 * D := by
      have h1 : N ≤ 2 * Real.pi * δ ^ 3 := by
        rw [hN_eq]; nlinarith [mul_le_mul_of_nonneg_left hsin_le (sq_nonneg δ)]
      have h2 : 2 * Real.pi * δ ^ 3 ≤ 8 * δ ^ 3 * (Real.pi / 2) := by
        nlinarith [Real.pi_pos, hδ3_pos]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity)))
    have hN_lo : -(8 * δ ^ 3 * D) ≤ N := by
      have h1 : -((Real.pi * δ) ^ 3 / 6) ≤ N := by
        rw [hN_eq]; nlinarith [mul_nonneg (sq_nonneg δ) hsin_nn]
      have hπ2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, hπ_lt]
      have h2 : (Real.pi * δ) ^ 3 / 6 ≤ 8 * δ ^ 3 * (Real.pi / 2) := by
        rw [mul_pow]
        have hmul := mul_le_mul_of_nonneg_right hπ2 (mul_nonneg Real.pi_nonneg hδ3_pos.le)
        linarith
      linarith [h2.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity))]
    exact abs_le.mpr ⟨hN_lo, hN_hi⟩

/-- Concentric $1$-convex lens $L_0(\delta, e_0)$ of perimeter $2 \pi (1 - \delta)$ and axis
$e_0$. -/
def concentricMatchedLens (δ : ℝ) (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Convex.euclideanLens 1 0 e₀ (1 - Real.cos (Real.pi * (1 - δ) / 2))

/-- Function-level unfolding of `concentricMatchedLens`. -/
theorem concentricMatchedLens_def :
    concentricMatchedLens = fun δ e₀ ↦
      Convex.euclideanLens 1 0 e₀ (1 - Real.cos (Real.pi * (1 - δ) / 2)) := by rfl

/-- Pointwise unfolding of `concentricMatchedLens`. -/
@[simp] theorem concentricMatchedLens_apply (δ : ℝ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    concentricMatchedLens δ e₀ =
      Convex.euclideanLens 1 0 e₀ (1 - Real.cos (Real.pi * (1 - δ) / 2)) := by rfl

private lemma orthUnitVec (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ⟪w, (e : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(e : EuclideanSpace ℝ (Fin 2)) 1,
    (e : EuclideanSpace ℝ (Fin 2)) 0]
  have he : ‖(e : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp e.2, one_pow]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq] at he ⊢
    simp [Fin.sum_univ_two, v] at he ⊢; linarith
  refine ⟨v, by nlinarith [norm_nonneg v], ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; ring

private lemma orthVertex_mem_euclideanLens {o w : EuclideanSpace ℝ (Fin 2)}
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} {r s : ℝ} (hs : 0 ≤ s)
    (hw_norm : ‖w‖ = 1) (hw_orth : ⟪w, (e : EuclideanSpace ℝ (Fin 2))⟫ = 0)
    (hsq : s ^ 2 + (1 - r) ^ 2 = 1) :
    o + s • w ∈ Convex.euclideanLens 1 o e r := by
  rw [Convex.mem_euclideanLens, one_div_one]
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, show o + s • w - (o + (1 - r) • (e : EuclideanSpace ℝ (Fin 2))) =
      s • w - (1 - r) • (e : EuclideanSpace ℝ (Fin 2)) by abel]
    have hnorm_sq : ‖s • w - (1 - r) • (e : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs, hw_norm, mul_one,
        real_inner_smul_left, real_inner_smul_right, hw_orth, mul_zero, mul_zero, mul_zero,
        sub_zero, norm_smul, mem_sphere_zero_iff_norm.mp e.2, mul_one, Real.norm_eq_abs, sq_abs,
        hsq]
    nlinarith [norm_nonneg (s • w - (1 - r) • (e : EuclideanSpace ℝ (Fin 2)))]
  · rw [dist_eq_norm, show o + s • w - (o - (1 - r) • (e : EuclideanSpace ℝ (Fin 2))) =
      s • w + (1 - r) • (e : EuclideanSpace ℝ (Fin 2)) by abel]
    have hnorm_sq : ‖s • w + (1 - r) • (e : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs, hw_norm, mul_one,
        real_inner_smul_left, real_inner_smul_right, hw_orth, mul_zero, mul_zero, mul_zero,
        add_zero, norm_smul, mem_sphere_zero_iff_norm.mp e.2, mul_one, Real.norm_eq_abs, sq_abs,
        hsq]
    nlinarith [norm_nonneg (s • w + (1 - r) • (e : EuclideanSpace ℝ (Fin 2)))]

private lemma exists_closedBall_radial_dist_le {x : EuclideanSpace ℝ (Fin 2)} {r R η : ℝ}
    (hr : 0 < r) (hx_R : ‖x‖ ≤ R) (hη_nn : 0 ≤ η) (hdiff : R - r ≤ η) :
    ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, dist x y ≤ η := by
  by_cases hxr : ‖x‖ ≤ r
  · exact ⟨x, mem_closedBall_zero_iff.mpr hxr, by rw [dist_self]; exact hη_nn⟩
  · push Not at hxr
    have hx_pos : 0 < ‖x‖ := hr.trans hxr
    refine ⟨(r / ‖x‖) • x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    · have h1_nn : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hxr.le)
      rw [dist_eq_norm, show x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg h1_nn, sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
      linarith

/-- For $\delta \in (0, 1)$, `concentricMatchedLens δ e₀` is a $1$-convex lens of perimeter
$2 \pi (1 - \delta)$ and inradius $1 - \cos(\pi (1 - \delta) / 2)$. -/
theorem isLambdaLens_and_frontier_concentricMatchedLens {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Convex.IsLambdaLens 1 (concentricMatchedLens δ e₀) ∧
      SpaceForm.inradius (concentricMatchedLens δ e₀) =
        1 - Real.cos (Real.pi * (1 - δ) / 2) ∧
      (μHE[1] (frontier (concentricMatchedLens δ e₀))).toReal = 2 * Real.pi * (1 - δ) := by
  set θ := Real.pi * (1 - δ) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.2]
  have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.1]
  have hcos_lt : Real.cos θ < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
    ⟨le_rfl, Real.pi_nonneg⟩ ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  have hr0 : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt
  have hr1 : 1 - Real.cos θ ≤ 1 / 1 := by
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩]
  have hL : Convex.IsLambdaLens 1 (concentricMatchedLens δ e₀) :=
    concentricMatchedLens_apply δ e₀ ▸ Convex.isLambdaLens_euclideanLens zero_lt_one hr0 hr1 0 e₀
  have hinr : SpaceForm.inradius (concentricMatchedLens δ e₀) = 1 - Real.cos θ :=
    concentricMatchedLens_apply δ e₀ ▸
      Convex.inradius_euclideanLens (by decide) zero_lt_one hr0 hr1 0 e₀
  have hfr := Convex.frontier_planar_isLambdaLens_eq zero_lt_one hL
  rw [hinr, div_one, one_mul, show 1 - (1 - Real.cos θ) = Real.cos θ by ring,
    Real.arccos_cos hθ_pos.le (by linarith [Real.pi_pos])] at hfr
  exact ⟨hL, hinr, by dsimp only [θ] at hfr; linarith⟩

private lemma one_sub_cos_add_sin_le_four_div_pi {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 4)) :
    1 - Real.cos φ + Real.sin φ ≤ (4 / Real.pi) * φ := by
  rcases hφ.1.eq_or_lt with rfl | hφ_pos
  · simp
  rcases hφ.2.eq_or_lt with rfl | hφ_lt
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h : (4 / Real.pi) * (Real.pi / 4) = 1 := by field_simp [Real.pi_ne_zero]
    linarith
  · by_contra! hlt
    set k : ℝ → ℝ := fun t ↦ (4 / Real.pi) * t - (1 - Real.cos t + Real.sin t)
    set k' : ℝ → ℝ := fun t ↦ 4 / Real.pi - Real.sin t - Real.cos t
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (k' t) t := fun t ↦ by
      convert (((hasDerivAt_id t).const_mul (4 / Real.pi)).sub
        (((Real.hasDerivAt_cos t).const_sub 1).add (Real.hasDerivAt_sin t))) using 1
      · ext s; dsimp only [k]; simp [div_eq_mul_inv]
      · dsimp only [k']; ring
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope k k' hφ_pos
      (by dsimp only [k]; fun_prop) (fun t _ ↦ hk_deriv t)
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope k k' hφ_lt
      (by dsimp only [k]; fun_prop) (fun t _ ↦ hk_deriv t)
    have hk0 : k 0 = 0 := by simp [k]
    have hkπ4 : k (Real.pi / 4) = 0 := by
      dsimp only [k]; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h : (4 / Real.pi) * (Real.pi / 4) = 1 := by field_simp [Real.pi_ne_zero]
      linarith
    have hkφ_neg : k φ < 0 := by dsimp only [k]; linarith
    have hc₁_neg : k' c₁ < 0 := by
      rw [hc₁_eq, hk0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hkφ_neg hφ_pos
    have hc₂_pos : 0 < k' c₂ := by
      rw [hc₂_eq, hkπ4, zero_sub]; exact div_pos (neg_pos.mpr hkφ_neg) (sub_pos.mpr hφ_lt)
    have hc₁₂ : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
    set k'' : ℝ → ℝ := fun t ↦ Real.sin t - Real.cos t
    have hk'_deriv : ∀ t : ℝ, HasDerivAt k' (k'' t) t := fun t ↦ by
      convert ((Real.hasDerivAt_sin t).const_sub (4 / Real.pi)).sub (Real.hasDerivAt_cos t)
        using 1
      ring
    obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope k' k'' hc₁₂
      (by dsimp only [k']; fun_prop) (fun t _ ↦ hk'_deriv t)
    have hc₃_pos : 0 < k'' c₃ := by
      rw [hc₃_eq]; exact div_pos (sub_pos.mpr (hc₁_neg.trans hc₂_pos)) (sub_pos.mpr hc₁₂)
    have hc₃_lt : c₃ < Real.pi / 4 := hc₃_mem.2.trans hc₂_mem.2
    have hc₃_gt : 0 < c₃ := hc₁_mem.1.trans hc₃_mem.1
    have hsin_lt_cos : Real.sin c₃ < Real.cos c₃ := Real.sin_pi_div_two_sub c₃ ▸
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    dsimp only [k''] at hc₃_pos; linarith

/-- Exact Hausdorff distance $\mathrm{d}_H(K_0(\delta), L_0(\delta, e_0)) =
\sin(\pi (1 - \delta) / 2) - (1 - \delta)$ and $\delta + O(\delta^2)$ expansion on $(0, 1 / 2]$. -/
theorem hausdorffDist_diskExample_concentricMatchedLens {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 2))
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) =
        Real.sin (Real.pi * (1 - δ) / 2) - (1 - δ) ∧
      |Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) - δ| ≤
        (Real.pi ^ 2 / 8) * δ ^ 2 := by
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  set θ := Real.pi * (1 - δ) / 2
  set r₀ := 1 - Real.cos θ
  set R₀ := 1 - δ
  have hθ_mem : θ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) :=
    ⟨by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.2],
      by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.1]⟩
  have hsin_eq : Real.sin θ = Real.cos (Real.pi * δ / 2) := by
    rw [show θ = Real.pi / 2 - Real.pi * δ / 2 by dsimp only [θ]; ring, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos θ = Real.sin (Real.pi * δ / 2) := by
    rw [show θ = Real.pi / 2 - Real.pi * δ / 2 by dsimp only [θ]; ring, Real.cos_pi_div_two_sub]
  set η := Real.sin θ - R₀
  have hη_nn : 0 ≤ η := by
    dsimp only [η, R₀]
    have hj := Real.mul_le_sin (x := θ) (by linarith [Real.pi_pos, hθ_mem.1]) hθ_mem.2
    have h2 : 2 / Real.pi * θ = 1 - δ := by dsimp only [θ]; field_simp [Real.pi_ne_zero]
    linarith
  have he2_le : R₀ - r₀ ≤ η := by
    dsimp only [η, R₀, r₀]; rw [hsin_eq, hcos_eq]
    have hφ := one_sub_cos_add_sin_le_four_div_pi (φ := Real.pi * δ / 2)
      ⟨div_nonneg (mul_nonneg Real.pi_nonneg hδ.1.le) zero_le_two,
        by nlinarith [Real.pi_pos, hδ.2]⟩
    have hmul : (4 / Real.pi) * (Real.pi * δ / 2) = 2 * δ := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; rw [hcos_eq]
    have hlt : Real.sin (Real.pi * δ / 2) < Real.sin (Real.pi / 2) := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, mul_pos Real.pi_pos hδ.1], by nlinarith [Real.pi_pos, hδ.2]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by nlinarith [Real.pi_pos, hδ.2])
    rw [Real.sin_pi_div_two] at hlt; linarith
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith [hδ.2]
  have hr₀_le : r₀ ≤ 1 / 1 := by
    dsimp only [r₀]; linarith [Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hθ_mem.1], hθ_mem.2⟩]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ_mem.1])
      (by linarith [Real.pi_pos, hθ_mem.2])
  have hd_le : Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) ≤ η := by
    refine Metric.hausdorffDist_le_of_mem_dist hη_nn (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨y, hy, hxy⟩ := exists_closedBall_radial_dist_le hr₀_pos
        (mem_diskExample.mp hx) hη_nn he2_le
      exact ⟨y, concentricMatchedLens_apply δ e₀ ▸
        Convex.closedBall_subset_euclideanLens hr₀_le 0 e₀ hy, hxy⟩
    · rw [concentricMatchedLens_apply, Convex.mem_euclideanLens] at hy
      have h1 : ‖y - Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
        have h := hy.1
        rwa [zero_add, dist_eq_norm, one_div_one,
          show 1 - (1 - Real.cos (Real.pi * (1 - δ) / 2)) = Real.cos θ by dsimp only [θ]; ring] at h
      have h2 : ‖y + Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
        have h := hy.2
        rwa [zero_sub, dist_eq_norm, sub_neg_eq_add, one_div_one,
          show 1 - (1 - Real.cos (Real.pi * (1 - δ) / 2)) = Real.cos θ by dsimp only [θ]; ring] at h
      have hpar : ‖y - Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          ‖y + Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          2 * ‖y‖ ^ 2 + 2 * Real.cos θ ^ 2 := by
        rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mem_sphere_zero_iff_norm.mp e₀.2,
          mul_one, Real.norm_eq_abs, sq_abs]
        ring
      have hy_norm : ‖y‖ ≤ Real.sin θ := by
        have hsq : ‖y‖ ^ 2 ≤ Real.sin θ ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq θ,
            norm_nonneg (y - Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2))),
            norm_nonneg (y + Real.cos θ • (e₀ : EuclideanSpace ℝ (Fin 2)))]
        nlinarith [norm_nonneg y]
      obtain ⟨x, hx, hyx⟩ := exists_closedBall_radial_dist_le hR₀_pos hy_norm hη_nn le_rfl
      exact ⟨x, diskExample_apply δ ▸ hx, hyx⟩
  have hd_ge : η ≤ Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) := by
    obtain ⟨w, hw_norm, hw_orth⟩ := orthUnitVec e₀
    let v := Real.sin θ • w
    have hv_mem : v ∈ concentricMatchedLens δ e₀ := by
      rw [concentricMatchedLens_apply, show v = 0 + Real.sin θ • w by dsimp only [v]; rw [zero_add]]
      exact orthVertex_mem_euclideanLens hsin_pos.le hw_norm hw_orth
        (by rw [show 1 - (1 - Real.cos (Real.pi * (1 - δ) / 2)) = Real.cos θ by
          dsimp only [θ]; ring]; exact Real.sin_sq_add_cos_sq θ)
    have hL₀ := (isLambdaLens_and_frontier_concentricMatchedLens hδ_Ioo e₀).1
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diskExample δ :=
      mem_diskExample.mpr (by rw [norm_zero]; exact hR₀_pos.le)
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨v, hv_mem⟩ ⟨0, h0_mem⟩ hL₀.isLambdaConvexBody.1.isBounded
      (isCompact_closedBall 0 R₀).isBounded
    have hinf_ge : η ≤ Metric.infDist v (diskExample δ) :=
      (Metric.le_infDist ⟨0, h0_mem⟩).mpr fun x hx ↦ by
        have hv_norm : ‖v‖ = Real.sin θ := by
          rw [norm_smul, Real.norm_of_nonneg hsin_pos.le, hw_norm, mul_one]
        have htri : ‖v‖ ≤ ‖x‖ + dist v x := by
          rw [dist_eq_norm]; simpa using norm_add_le x (v - x)
        dsimp only [η]; linarith [mem_diskExample.mp hx]
    exact hinf_ge.trans ((Metric.infDist_le_hausdorffDist_of_mem hv_mem hfin).trans_eq
      Metric.hausdorffDist_comm)
  have hd_eq : Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) = η :=
    le_antisymm hd_le hd_ge
  refine ⟨hd_eq, ?_⟩
  rw [hd_eq]; dsimp only [η, R₀]
  rw [hsin_eq, show Real.cos (Real.pi * δ / 2) - (1 - δ) - δ =
    -(1 - Real.cos (Real.pi * δ / 2)) by ring, abs_neg]
  set ψ := Real.pi * δ / 4
  have hψ_pos : 0 < ψ := div_pos (mul_pos Real.pi_pos hδ.1) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    show Real.pi * δ / 2 = 2 * ψ by dsimp only [ψ]; ring,
    show 1 - Real.cos (2 * ψ) = 2 * Real.sin ψ ^ 2 by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq ψ]]
  have hsin_ψ : |Real.sin ψ| ≤ |ψ| := by
    rw [abs_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ_pos
      (by dsimp only [ψ]; nlinarith [Real.pi_pos, hδ.2])).le, abs_of_pos hψ_pos]
    exact Real.sin_le hψ_pos.le
  calc 2 * Real.sin ψ ^ 2 ≤ 2 * ψ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq.mpr hsin_ψ) zero_le_two
    _ = (Real.pi ^ 2 / 8) * δ ^ 2 := by dsimp only [ψ]; ring

/-- Symmetry minimization among equal-perimeter lenses: for $\delta \in (0, 1 / 2]$ and any
$1$-convex lens $L \subseteq \mathbb{R}^2$ with $|\partial L| = |\partial K_0(\delta)|$,
$\mathrm{d}_H(K_0(\delta), L_0(\delta, e_0)) \le \mathrm{d}_H(K_0(\delta), L)$. -/
theorem hausdorffDist_concentricMatchedLens_le_of_same_perimeter {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 (1 / 2)) (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsLambdaLens 1 L)
    (hperim : (μHE[1] (frontier L)).toReal = (μHE[1] (frontier (diskExample δ))).toReal) :
    Metric.hausdorffDist (diskExample δ) (concentricMatchedLens δ e₀) ≤
      Metric.hausdorffDist (diskExample δ) L := by
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  obtain ⟨hL₀, hinr₀, hfr₀⟩ := isLambdaLens_and_frontier_concentricMatchedLens hδ_Ioo e₀
  rw [(hausdorffDist_diskExample_concentricMatchedLens hδ e₀).1]
  have hperim' : (μHE[1] (frontier L)).toReal =
      (μHE[1] (frontier (concentricMatchedLens δ e₀))).toReal :=
    hperim.trans ((frontier_diskExample hδ_Ioo).trans hfr₀.symm)
  have hinr_eq : SpaceForm.inradius L = SpaceForm.inradius (concentricMatchedLens δ e₀) :=
    le_antisymm
      ((Convex.inradius_le_iff_frontier_le_of_isLambdaLens (by decide) zero_lt_one hL hL₀).mpr
        hperim'.le)
      ((Convex.inradius_le_iff_frontier_le_of_isLambdaLens (by decide) zero_lt_one hL₀ hL).mpr
        hperim'.ge)
  obtain ⟨-, -, o, e, hL_eq⟩ :=
    Convex.exists_euclideanLens_of_isLambdaLens (by decide) zero_lt_one hL
  set θ := Real.pi * (1 - δ) / 2
  have hθ_mem : θ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) :=
    ⟨by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.2],
      by dsimp only [θ]; nlinarith [Real.pi_pos, hδ.1]⟩
  have hsin_nn : 0 ≤ Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ_mem.1])
      (by linarith [Real.pi_pos, hθ_mem.2])).le
  obtain ⟨w₀, hw₀_norm, hw₀_orth⟩ := orthUnitVec e
  let w : EuclideanSpace ℝ (Fin 2) := if 0 ≤ ⟪o, w₀⟫ then w₀ else -w₀
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; split_ifs <;> simp [hw₀_norm]
  have hw_orth : ⟪w, (e : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    dsimp only [w]; split_ifs <;> simp [hw₀_orth]
  have how_nn : 0 ≤ ⟪o, w⟫ := by
    dsimp only [w]
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  let v := o + Real.sin θ • w
  have hv_mem : v ∈ L := by
    rw [hL_eq]
    exact orthVertex_mem_euclideanLens hsin_nn hw_norm hw_orth
      (by rw [hinr_eq, hinr₀, show 1 - (1 - Real.cos θ) = Real.cos θ by ring]
          exact Real.sin_sq_add_cos_sq θ)
  have hv_norm_ge : Real.sin θ ≤ ‖v‖ := by
    have hsq : Real.sin θ ^ 2 ≤ ‖v‖ ^ 2 := by
      dsimp only [v]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hsin_nn,
        hw_norm, mul_one]
      nlinarith [sq_nonneg ‖o‖, mul_nonneg hsin_nn how_nn]
    nlinarith [norm_nonneg v]
  have hR₀_pos : 0 < 1 - δ := sub_pos.mpr hδ_Ioo.2
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diskExample δ :=
    mem_diskExample.mpr (by rw [norm_zero]; exact hR₀_pos.le)
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    ⟨v, hv_mem⟩ ⟨0, h0_mem⟩ hL.isLambdaConvexBody.1.isBounded
    (isCompact_closedBall 0 (1 - δ)).isBounded
  have hinf : Real.sin θ - (1 - δ) ≤ Metric.infDist v (diskExample δ) :=
    (Metric.le_infDist ⟨0, h0_mem⟩).mpr fun x hx ↦ by
      have htri : ‖v‖ ≤ ‖x‖ + dist v x := by
        rw [dist_eq_norm]; simpa using norm_add_le x (v - x)
      linarith [mem_diskExample.mp hx]
  exact hinf.trans ((Metric.infDist_le_hausdorffDist_of_mem hv_mem hfin).trans_eq
    Metric.hausdorffDist_comm)

private lemma norm_center_le_of_closedBall_subset_add {z : EuclideanSpace ℝ (Fin 2)} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hsub : Metric.closedBall 0 r ⊆ Metric.closedBall z R) :
    ‖z‖ ≤ R - r := by
  by_cases hz : z = 0
  · subst hz; simp [hrR]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let x := -(r • (‖z‖⁻¹ • z))
    have hx_mem : x ∈ Metric.closedBall 0 r := by
      rw [mem_closedBall_zero_iff, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne', mul_one]
    have hxz : dist x z ≤ R := mem_closedBall.mp (hsub hx_mem)
    have hcoef_nn : 0 ≤ 1 + r * ‖z‖⁻¹ :=
      add_nonneg zero_le_one (mul_nonneg hr.le (inv_nonneg.mpr hnorm.le))
    rw [dist_eq_norm, show x - z = -((1 + r * ‖z‖⁻¹) • z) by
        dsimp only [x]; rw [add_smul, one_smul, smul_smul]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hcoef_nn, add_mul, one_mul,
      mul_assoc, inv_mul_cancel₀ hnorm.ne', mul_one] at hxz
    linarith

/-- **Universal Lens Hausdorff Lower Bound**: for every $\delta \in (0, 1 / 4]$ and every planar
$1$-convex lens $L \subseteq \mathbb{R}^2$ (without any perimeter restriction),
$\delta / 2 < \mathrm{d}_H(\mathrm{diskExample}\;\delta, L)$. -/
theorem diskExample_hausdorffDist_gt_half {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 4))
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsLambdaLens 1 L) :
    δ / 2 < Metric.hausdorffDist (diskExample δ) L := by
  by_contra! hle
  set η := Metric.hausdorffDist (diskExample δ) L
  have hη_nn : 0 ≤ η := Metric.hausdorffDist_nonneg
  have hr0_disk : 0 < 1 - δ := by linarith [hδ.2]
  obtain ⟨hrL_pos, hrL_le, o, e, hL_eq⟩ :=
    Convex.exists_euclideanLens_of_isLambdaLens (by decide) zero_lt_one hL
  set d := 1 - SpaceForm.inradius L
  have hd_nn : 0 ≤ d := by dsimp only [d]; rw [one_div_one] at hrL_le; linarith
  have hd_lt : d < 1 := by dsimp only [d]; linarith
  let z₁ := o + d • (e : EuclideanSpace ℝ (Fin 2))
  let z₂ := o - d • (e : EuclideanSpace ℝ (Fin 2))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diskExample δ :=
    mem_diskExample.mpr (by rw [norm_zero]; exact hr0_disk.le)
  obtain ⟨hsub1, hsub2⟩ := (hausdorffDist_le_iff_subset_add_smul_closedBall
    (isCompact_closedBall 0 (1 - δ)) ⟨0, h0_mem⟩ hL.isLambdaConvexBody.1
    (hL.isLambdaConvexBody.2.2.1.mono interior_subset) hη_nn).mp le_rfl
  have hball_z₁ : Metric.closedBall 0 (1 - δ) ⊆ Metric.closedBall z₁ (1 + η) := fun x hx ↦ by
    rcases hsub1 hx with ⟨y, hy, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [hL_eq, Convex.mem_euclideanLens, one_div_one] at hy
    rw [mem_closedBall, dist_eq_norm, show y + η • w - z₁ = (y - z₁) + η • w by abel]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [z₁, d, dist_eq_norm] using hy.1)
      (by rw [norm_smul, Real.norm_of_nonneg hη_nn]
          exact mul_le_of_le_one_right hη_nn (mem_closedBall_zero_iff.mp hw)))
  have hball_z₂ : Metric.closedBall 0 (1 - δ) ⊆ Metric.closedBall z₂ (1 + η) := fun x hx ↦ by
    rcases hsub1 hx with ⟨y, hy, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [hL_eq, Convex.mem_euclideanLens, one_div_one] at hy
    rw [mem_closedBall, dist_eq_norm, show y + η • w - z₂ = (y - z₂) + η • w by abel]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [z₂, d, dist_eq_norm] using hy.2)
      (by rw [norm_smul, Real.norm_of_nonneg hη_nn]
          exact mul_le_of_le_one_right hη_nn (mem_closedBall_zero_iff.mp hw)))
  have hz₁_le : ‖z₁‖ ≤ δ + η := by
    linarith [norm_center_le_of_closedBall_subset_add hr0_disk (by linarith [hδ.1]) hball_z₁]
  have hz₂_le : ‖z₂‖ ≤ δ + η := by
    linarith [norm_center_le_of_closedBall_subset_add hr0_disk (by linarith [hδ.1]) hball_z₂]
  have hd_le : d ≤ δ + η := by
    have h := norm_sub_le z₁ z₂
    rw [show z₁ - z₂ = (2 * d) • (e : EuclideanSpace ℝ (Fin 2)) by
      dsimp only [z₁, z₂]; rw [two_mul, add_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity),
      mem_sphere_zero_iff_norm.mp e.2, mul_one] at h
    linarith
  obtain ⟨w₀, hw₀_norm, hw₀_orth⟩ := orthUnitVec e
  let w : EuclideanSpace ℝ (Fin 2) := if 0 ≤ ⟪o, w₀⟫ then w₀ else -w₀
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; split_ifs <;> simp [hw₀_norm]
  have hw_orth : ⟪w, (e : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    dsimp only [w]; split_ifs <;> simp [hw₀_orth]
  have how_nn : 0 ≤ ⟪o, w⟫ := by
    dsimp only [w]
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have h1_d2 : 0 ≤ 1 - d ^ 2 := by nlinarith
  let v := o + Real.sqrt (1 - d ^ 2) • w
  have hv_mem : v ∈ L := by
    rw [hL_eq]
    exact orthVertex_mem_euclideanLens (Real.sqrt_nonneg _) hw_norm hw_orth
      (by rw [Real.sq_sqrt h1_d2]; dsimp only [d]; ring)
  have hv_sq_lo : 1 - (δ + η) ^ 2 ≤ ‖v‖ ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hw_norm, mul_one, Real.sq_sqrt h1_d2]
    nlinarith [sq_nonneg ‖o‖, mul_nonneg (Real.sqrt_nonneg (1 - d ^ 2)) how_nn]
  have hv_hi : ‖v‖ ≤ 1 - δ + η := by
    rcases hsub2 hv_mem with ⟨x, hx, _, ⟨u, hu, rfl⟩, hvx⟩
    rw [← hvx]
    exact (norm_add_le _ _).trans (add_le_add (mem_diskExample.mp hx)
      (by rw [norm_smul, Real.norm_of_nonneg hη_nn]
          exact mul_le_of_le_one_right hη_nn (mem_closedBall_zero_iff.mp hu)))
  have hv_sq_hi : ‖v‖ ^ 2 ≤ (1 - δ + η) ^ 2 := by nlinarith [norm_nonneg v]
  nlinarith [hδ.1, hδ.2, hle, hη_nn]

/-- **Exponent Optimality Upper Bound ($\alpha \le 1 / 2$)**: any exponent $\alpha \in \mathbb{R}$
for which planar $1$-convex bodies with $\mathcal{I}(K) \le 1 + \varepsilon$ lie within Hausdorff
distance $C \varepsilon^\alpha$ of a $1$-convex lens satisfies $\alpha \le 1 / 2$. -/
theorem stability_exponent_le_one_half {α : ℝ}
    (hα : ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
        Convex.IsLambdaConvexBody 1 K → lensIsoperimetricQuotient 1 K ≤ 1 + ε →
        ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
          Convex.IsLambdaLens 1 L ∧ Metric.hausdorffDist K L ≤ C * ε ^ α) :
    α ≤ 1 / 2 := by
  by_contra! hgt
  obtain ⟨ε₀, hε₀, C, hC, hstab⟩ := hα
  set p := 2 * α - 1
  have hp : 0 < p := by dsimp only [p]; linarith
  set M := C * (2 : ℝ) ^ α
  have hM : 0 < M := mul_pos hC (Real.rpow_pos_of_pos zero_lt_two α)
  set δ := min (1 / 4 : ℝ) (min (Real.sqrt (ε₀ / 2)) ((1 / (4 * M)) ^ (1 / p)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min
    (Real.sqrt_pos.mpr (half_pos hε₀))
    (Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) _))
  have hδ_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sqrt : δ ≤ Real.sqrt (ε₀ / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_pow : δ ≤ (1 / (4 * M)) ^ (1 / p) := (min_le_right _ _).trans (min_le_right _ _)
  set ε := 2 * δ ^ 2
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ ε₀ := by
    have hsq : δ ^ 2 ≤ ε₀ / 2 := by
      have := mul_self_le_mul_self hδ_pos.le hδ_sqrt
      rwa [← sq, ← sq, Real.sq_sqrt (half_pos hε₀).le] at this
    dsimp only [ε]; linarith
  obtain ⟨L, hL, hd_le⟩ := hstab ε ⟨hε_pos, hε_le⟩ (diskExample δ)
    (isLambdaConvexBody_diskExample ⟨hδ_pos, by linarith⟩)
    (lensIsoperimetricQuotient_diskExample_bounds ⟨hδ_pos, hδ_qtr⟩).1
  have hd_gt := diskExample_hausdorffDist_gt_half ⟨hδ_pos, hδ_qtr⟩ hL
  have hδp_le : δ ^ p ≤ 1 / (4 * M) := by
    calc δ ^ p ≤ ((1 / (4 * M)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hδ_pos.le hδ_pow hp.le
      _ = (1 / (4 * M)) ^ ((1 / p) * p) :=
          (Real.rpow_mul (by positivity : 0 ≤ 1 / (4 * M)) (1 / p) p).symm
      _ = 1 / (4 * M) := by rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  have hrpow : C * ε ^ α = M * δ ^ p * δ := by
    dsimp only [ε, M, p]
    rw [Real.mul_rpow zero_le_two (sq_nonneg δ), ← Real.rpow_natCast δ 2,
      ← Real.rpow_mul hδ_pos.le, show ((2 : ℕ) : ℝ) * α = (2 * α - 1) + 1 by push_cast; ring,
      Real.rpow_add hδ_pos, Real.rpow_one]
    ring
  have hbound : C * ε ^ α ≤ δ / 4 := by
    rw [hrpow]
    calc M * δ ^ p * δ ≤ M * (1 / (4 * M)) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδp_le hM.le) hδ_pos.le
      _ = δ / 4 := by field_simp [hM.ne']
  linarith

/-- Joint non-vacuity witness instantiating constant-width $(1 / 2)$-convexity, planar lens ratio
bounds, and the shrunk-disk optimality regime at $\delta = 1 / 8$. -/
theorem exponent_optimality_witness :
    let B₁ := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let L₀ := concentricMatchedLens (1 / 8) e₀
    B₁.HasConstantWidth 2 ∧
      Convex.IsLambdaConvexBody (1 / 2) (B₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex.IsLambdaLens 1 L₀ ∧
      1 ≤ 2 * volume.real L₀ / ((μHE[1] (frontier L₀)).toReal * SpaceForm.inradius L₀) ∧
      2 * volume.real L₀ / ((μHE[1] (frontier L₀)).toReal * SpaceForm.inradius L₀) < 2 ∧
      lensIsoperimetricQuotient 1 (diskExample (1 / 8)) ≤ 1 + 1 / 32 ∧
      (1 / 16 : ℝ) < Metric.hausdorffDist (diskExample (1 / 8)) L₀ := by
  intro B₁ e₀ L₀
  have hcw : B₁.HasConstantWidth 2 := ConvexBody.hasConstantWidth_unitBall_euclideanFinTwo
  have hlamB : Convex.IsLambdaConvexBody (1 / 2) (B₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isLambdaConvexBody_of_hasConstantWidth zero_lt_two hcw
  have hL₀ : Convex.IsLambdaLens 1 L₀ :=
    (isLambdaLens_and_frontier_concentricMatchedLens ⟨by norm_num, by norm_num⟩ e₀).1
  obtain ⟨hge, hlt⟩ := planar_lens_area_perimeter_inradius_ratio_bounds zero_lt_one hL₀
  have hq := (lensIsoperimetricQuotient_diskExample_bounds (δ := 1 / 8)
    ⟨by norm_num, by norm_num⟩).1
  have hd := diskExample_hausdorffDist_gt_half (δ := 1 / 8) ⟨by norm_num, by norm_num⟩ hL₀
  refine ⟨hcw, hlamB, hL₀, hge, hlt, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2410_06096
