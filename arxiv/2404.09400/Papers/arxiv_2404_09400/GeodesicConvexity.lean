module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HConvex
public import PaperLib.Geometry.Metric.GeodesicConvex
public import Papers.arxiv_2404_09400.Preliminaries

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Geodesic Convexity Classes and Geodesic Hermite--Hadamard Inequalities

Formalization of Section 2 (Definitions 2.3–2.5 through Theorem 2.9) of Peter Olamide Olanipekun,
*Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces*
(`arXiv:2404.09400v1`, `main.tex`, lines 186–295):

1. **Geodesic convexity classes (Definitions 2.3–2.4, `\eqref{jklq1}`, lines
   186–211)**: closed-ball geodesic convexity `isGeodesicallyConvex_closedBall` (complementing
   `Metric.isGeodesicallyConvex_ball`), interval-convexity equivalence
   `geodesicallyConvexOn_iff_convexOn_comp`,
   power-$p$-convexity `GeodesicallyPowerPConvexOn` (distinct from
   `Metric.GeodesicallyPConvexOn`), and $\varphi$-convexity on the Riemannian cylinder
   `WithLp 2 (ℝ × AddCircle (2 * Real.pi))` with a non-convex $\varphi$-convex
   witness (`phiConvex_prod_sphere_witness`), the global counterexample for
   $\varphi(a,b) = a^3 - b^3$ (`phiConvex_prod_sphere_counterexample`), and a proof that no subset
   $K \subseteq \mathbb{R} \times \mathbb{S}^1$ supports a non-convex $\varphi$-convex example for
   $\varphi(a,b) = a^3 - b^3$ (`phiConvex_prod_sphere_no_subset_counterexample`).
2. **Geodesic $h$-convexity and Varošanec's power examples (Definition 2.5 `\label{h-conv}`,
   Remark 2.6, line 262, lines 253–262)**: equivalence with `Real.HConvexOn` along geodesic
   segments (`geodesicallyHConvexOn_iff_hConvexOn_comp`,
   `geodesicallyHConvexOn_iff_hConvexOn_comp_of_pos`, `geodesicallyHConvexOn_real_iff_hConvexOn`),
   Varošanec's power-function classification lifted to `(0, 1]` and `[0, 1]` with negative
   separations, and distance-power geodesic $h$-convexity
   (`GeodesicallyHConvexOn.dist_rpow_of_isCATZeroSpace`).
3. **Sarikaya--Saglam--Yildirim, Conde's lemma, and geodesic Hermite--Hadamard (Theorem 2.7
   `\label{sak1}`, Lemma 2.8, Theorem 2.9 `\label{c09}`, lines 265–295)**:
   `HConvexOn.sarikaya_hermiteHadamard` and recovery of classical Hermite--Hadamard at `h = id`
   (`HConvexOn.hermiteHadamard_id_recovers_classical`), all three parts of Lemma 2.8
   (`IsGeodesicSegment.restrict_isGeodesicSegment_eqOn`,
   `IsGeodesicSegment.existsUnique_isMetricMidpoint_apply_sub_one_sub`,
   `GeodesicallyConvexOn.integral_comp_eq_one_sub`), and Conde's geodesic Hermite--Hadamard
   inequality (`GeodesicallyConvexOn.conde_hermiteHadamard`) with curved hyperbolic and Euclidean
   witnesses.

## Main declarations (all in `Papers.arxiv_2404_09400`)

* `isGeodesicallyConvex_closedBall`, `geodesicallyConvexOn_iff_convexOn_comp`,
  `GeodesicallyPowerPConvexOn`,
  `geodesicallyPowerPConvexOn_def`, `geodesicallyPowerPConvexOn_iff`,
  `GeodesicallyPowerPConvexOn.pos`, `GeodesicallyPowerPConvexOn.geodesicallyConvexOn`,
  `GeodesicallyPowerPConvexOn.subset`, `GeodesicallyPowerPConvexOn.smul`,
  `geodesicallyPowerPConvexOn_one_iff`, `geodesicallyPowerPConvexOn_vs_pConvexOn_witness`
* `phiConvex_prod_sphere_witness`, `phiConvex_prod_sphere_counterexample`,
  `phiConvex_prod_sphere_no_subset_counterexample`
* `geodesicallyHConvexOn_iff_hConvexOn_comp`, `geodesicallyHConvexOn_iff_hConvexOn_comp_of_pos`,
  `geodesicallyHConvexOn_real_iff_hConvexOn`, `geodesicallyHConvexOn_Ioc_rpow_rpow_iff`,
  `geodesicallyHConvexOn_Icc_rpow_rpow`, `not_geodesicallyHConvexOn_Ioc_rpow_two_rpow_two`,
  `not_geodesicallyHConvexOn_Ioc_rpow_half_rpow_three_fourths`,
  `GeodesicallyHConvexOn.dist_rpow_of_isCATZeroSpace`
* `HConvexOn.sarikaya_hermiteHadamard`, `HConvexOn.hermiteHadamard_id_recovers_classical`,
  `IsGeodesicSegment.restrict_isGeodesicSegment_eqOn`,
  `IsGeodesicSegment.existsUnique_isMetricMidpoint_apply_sub_one_sub`,
  `GeodesicallyConvexOn.integral_comp_eq_one_sub`,
  `GeodesicallyConvexOn.conde_hermiteHadamard`,
  `conde_hermiteHadamard_hyperboloid_witness`, `conde_hermiteHadamard_euclidean_witness`

## Source correspondence

Read against `main.tex` (Section 2, lines 186–295):

* Section 2 (Definitions 2.3–2.4, `\eqref{jklq1}`, lines 186–211):
  `isGeodesicallyConvex_closedBall`, `geodesicallyConvexOn_iff_convexOn_comp`,
  `GeodesicallyPowerPConvexOn`,
  `geodesicallyPowerPConvexOn_vs_pConvexOn_witness`, `phiConvex_prod_sphere_witness`,
  `phiConvex_prod_sphere_counterexample`, `phiConvex_prod_sphere_no_subset_counterexample`.
* Section 2 (Definition 2.5 `\label{h-conv}`, Remark 2.6, line 262, lines 253–262):
  `geodesicallyHConvexOn_iff_hConvexOn_comp`, `geodesicallyHConvexOn_iff_hConvexOn_comp_of_pos`,
  `geodesicallyHConvexOn_real_iff_hConvexOn`, `geodesicallyHConvexOn_Ioc_rpow_rpow_iff`,
  `geodesicallyHConvexOn_Icc_rpow_rpow`, `GeodesicallyHConvexOn.dist_rpow_of_isCATZeroSpace`.
* Section 2 (Theorem 2.7 `\label{sak1}`, Lemma 2.8, Theorem 2.9 `\label{c09}`, lines 265–295):
  `HConvexOn.sarikaya_hermiteHadamard`, `HConvexOn.hermiteHadamard_id_recovers_classical`,
  `IsGeodesicSegment.restrict_isGeodesicSegment_eqOn`,
  `IsGeodesicSegment.existsUnique_isMetricMidpoint_apply_sub_one_sub`,
  `GeodesicallyConvexOn.integral_comp_eq_one_sub`,
  `GeodesicallyConvexOn.conde_hermiteHadamard`,
  `conde_hermiteHadamard_hyperboloid_witness`, `conde_hermiteHadamard_euclidean_witness`.

## Formalization Notes

* Section 2, line 210 (`arXiv:2404.09400v1`): the example for geodesically $\varphi$-convex
  functions writes "$f:K \subset M\to \mathbb{R}$ defined by $f(s,c)= x^3$" (with `x` in place
  of `s`) and $\varphi(x, y) := x^3 - y^3$. Any antisymmetric choice $\varphi(a, b) = g(a) - g(b)$
  forces $f(y) - f(x) = g(f(y)) - g(f(x))$ along geodesics; on the Riemannian cylinder
  $M = \mathbb{R} \times \mathbb{S}^1$ (`WithLp 2 (ℝ × AddCircle (2 * Real.pi))`)
  with $f(s, c) = s^3$ and $\varphi(a, b) = a^3 - b^3$, no subset $K$ supports a non-convex
  example (`phiConvex_prod_sphere_counterexample`,
  `phiConvex_prod_sphere_no_subset_counterexample`).
  We formalize a corrected non-convex $\varphi$-convex witness with $f(s, c) = s^3$ and
  $\varphi(a, b) = 4 \max(a - b, 0)$ on `WithLp 2 (ℝ × AddCircle (2 * Real.pi))`
  (`phiConvex_prod_sphere_witness`).
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory Metric PaperLib.Geometry.Hyperbolic Real Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Section 2 (Definitions 2.3--2.4): Geodesic Convexity Classes -/

section GeodesicConvexityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Every closed ball in a `CAT(0)` pseudometric space is geodesically convex (complementing
`Metric.isGeodesicallyConvex_ball` for open balls). -/
theorem isGeodesicallyConvex_closedBall [TauCeti.IsCATZeroSpace X] (p : X) (r : ℝ) :
    IsGeodesicallyConvex (closedBall p r) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_closedBall'] at hx hy ⊢
  have h := (TauCeti.isGeodesicSegment_const p).dist_le_add hγ ht
  have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left hy ht.1
  linarith

/-- On a geodesically convex set `K`, a function `f : X → ℝ` is geodesically convex on `K` if
and only if `f ∘ γ` is classically convex on `[0, 1]` for every geodesic segment `γ` joining
points of `K`. -/
theorem geodesicallyConvexOn_iff_convexOn_comp {K : Set X} (hK : IsGeodesicallyConvex K)
    {f : X → ℝ} :
    GeodesicallyConvexOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → ConvexOn ℝ (Icc 0 1) (f ∘ γ) := by
  refine ⟨fun hf x y γ hx hy hγ ↦ hf.convexOn_comp hK hγ hx hy, fun h ↦ ?_⟩
  rw [geodesicallyConvexOn_iff]
  intro x y γ hx hy hγ _ t ht
  have hc := (h hx hy hγ).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [Function.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add,
    hγ.source, hγ.target] using hc

/-- A function `f : X → ℝ` is **geodesically power-$p$-convex** on `K ⊆ X` (`0 < p`) if
`0 < p` and `x ↦ f x ^ p` is geodesically convex on `K` (distinct from
`Metric.GeodesicallyPConvexOn`, which tests `f (γ t) ≤ (1 - t)^p f x + t^p f y`). -/
def GeodesicallyPowerPConvexOn (K : Set X) (p : ℝ) (f : X → ℝ) : Prop :=
  0 < p ∧ GeodesicallyConvexOn K (fun x ↦ f x ^ p)

/-- Definitional equality for `GeodesicallyPowerPConvexOn`. -/
theorem geodesicallyPowerPConvexOn_def (K : Set X) (p : ℝ) (f : X → ℝ) :
    GeodesicallyPowerPConvexOn K p f =
      (0 < p ∧ GeodesicallyConvexOn K (fun x ↦ f x ^ p)) := (rfl)

/-- Logical characterization of `GeodesicallyPowerPConvexOn`. -/
@[grind =]
theorem geodesicallyPowerPConvexOn_iff {K : Set X} {p : ℝ} {f : X → ℝ} :
    GeodesicallyPowerPConvexOn K p f ↔
      0 < p ∧ GeodesicallyConvexOn K (fun x ↦ f x ^ p) := Iff.rfl

/-- The exponent `p` of a geodesically power-`p`-convex function is strictly positive. -/
theorem GeodesicallyPowerPConvexOn.pos {K : Set X} {p : ℝ} {f : X → ℝ}
    (hf : GeodesicallyPowerPConvexOn K p f) : 0 < p := hf.1

/-- `fun x ↦ f x ^ p` is geodesically convex on `K` when `f` is geodesically power-`p`-convex. -/
theorem GeodesicallyPowerPConvexOn.geodesicallyConvexOn {K : Set X} {p : ℝ} {f : X → ℝ}
    (hf : GeodesicallyPowerPConvexOn K p f) : GeodesicallyConvexOn K (fun x ↦ f x ^ p) := hf.2

/-- Geodesic power-`p`-convexity restricts to subsets. -/
theorem GeodesicallyPowerPConvexOn.subset {K K' : Set X} {p : ℝ} {f : X → ℝ}
    (hf : GeodesicallyPowerPConvexOn K p f) (hK' : K' ⊆ K) :
    GeodesicallyPowerPConvexOn K' p f :=
  ⟨hf.1, hf.2.subset hK'⟩

/-- Nonnegative scalar multiplication preserves geodesic power-`p`-convexity on nonnegative
functions. -/
theorem GeodesicallyPowerPConvexOn.smul {K : Set X} {p : ℝ} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf_nonneg : ∀ x ∈ K, 0 ≤ f x)
    (hf : GeodesicallyPowerPConvexOn K p f) :
    GeodesicallyPowerPConvexOn K p (fun x ↦ c * f x) := by
  refine ⟨hf.1, ?_⟩
  rw [geodesicallyConvexOn_iff]
  intro x y γ hx hy hγ hmaps t ht
  have hmem : γ t ∈ K := hmaps ht
  dsimp only
  rw [Real.mul_rpow hc (hf_nonneg _ hmem), Real.mul_rpow hc (hf_nonneg x hx),
    Real.mul_rpow hc (hf_nonneg y hy)]
  have hconv := (geodesicallyConvexOn_iff.1 hf.2) hx hy hγ hmaps ht
  have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  have hmul := mul_le_mul_of_nonneg_left hconv hcp
  linarith

/-- Geodesic power-`1`-convexity coincides with geodesic convexity. -/
@[simp]
theorem geodesicallyPowerPConvexOn_one_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyPowerPConvexOn K 1 f ↔ GeodesicallyConvexOn K f := by
  simp [geodesicallyPowerPConvexOn_iff]

/-- Separation witness distinguishing `GeodesicallyPowerPConvexOn` from
`Metric.GeodesicallyPConvexOn`: on `[0, ∞) ⊆ ℝ`, `x ↦ √x` is geodesically power-`2`-convex,
yet is neither geodesically convex nor geodesically `2`-convex (`Metric.GeodesicallyPConvexOn`). -/
theorem geodesicallyPowerPConvexOn_vs_pConvexOn_witness :
    GeodesicallyPowerPConvexOn (Ici (0 : ℝ)) 2 Real.sqrt ∧
      ¬ GeodesicallyConvexOn (Ici (0 : ℝ)) Real.sqrt ∧
      ¬ GeodesicallyPConvexOn (Ici (0 : ℝ)) 2 Real.sqrt := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · rw [geodesicallyConvexOn_iff]
    intro x y γ hx hy hγ hmaps t ht
    have hmem : γ t ∈ Ici (0 : ℝ) := hmaps ht
    have h1 : √(γ t) ^ (2 : ℝ) = γ t := by rw [Real.rpow_two]; exact Real.sq_sqrt hmem
    have h2 : √x ^ (2 : ℝ) = x := by rw [Real.rpow_two]; exact Real.sq_sqrt hx
    have h3 : √y ^ (2 : ℝ) = y := by rw [Real.rpow_two]; exact Real.sq_sqrt hy
    have hlin : γ t = (1 - t) * x + t * y := by
      rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
      ring
    change √(γ t) ^ (2 : ℝ) ≤ (1 - t) * √x ^ (2 : ℝ) + t * √y ^ (2 : ℝ)
    rw [h1, h2, h3, hlin]
  · intro hconv
    have h := (geodesicallyConvexOn_iff.1 hconv) (mem_Ici.2 (le_rfl : (0 : ℝ) ≤ 0))
      (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4))
      (TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 4)
      (fun t ht ↦ mem_Ici.2 (by
        rw [AffineMap.lineMap_apply_ring']
        nlinarith [ht.1]))
      (t := 1 / 4) ⟨by norm_num, by norm_num⟩
    rw [AffineMap.lineMap_apply_ring', show (1 / 4 : ℝ) * (4 - 0) + 0 = 1 by ring,
      Real.sqrt_zero, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two] at h
    norm_num at h
  · intro hp
    have h := (geodesicallyPConvexOn_iff.1 hp) (mem_Ici.2 (le_rfl : (0 : ℝ) ≤ 0))
      (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1))
      (TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 1)
      (fun t ht ↦ mem_Ici.2 (by
        rw [AffineMap.lineMap_apply_ring']
        nlinarith [ht.1]))
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [AffineMap.lineMap_apply_ring', show (1 / 2 : ℝ) * (1 - 0) + 0 = 1 / 2 by ring,
      Real.sqrt_zero, Real.sqrt_one] at h
    norm_num at h
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ ≤ (1 / 4 : ℝ) * (1 / 4) :=
      mul_le_mul h h hpos.le (by norm_num)
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_inv, h2]
      norm_num
    linarith

end GeodesicConvexityDefs

section PhiConvexWitness

private lemma cylinder_geodesic_fst_eq
    {γ : ℝ → WithLp 2 (ℝ × AddCircle (2 * Real.pi))}
    {x y : WithLp 2 (ℝ × AddCircle (2 * Real.pi))}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ t).fst = (1 - t) * x.fst + t * y.fst := by
  let g : ℝ → ℝ := fun s ↦ (γ s).fst - ((1 - s) * x.fst + s * y.fst)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((WithLp.continuous_fst (p := 2) (α := ℝ)
      (β := AddCircle (2 * Real.pi))).comp_continuousOn hγ.continuousOn).sub
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn
  have hg0 : g 0 = 0 := by simp [g, hγ.source]
  have hg1 : g 1 = 0 := by simp [g, hγ.target]
  have hg_mid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g (midpoint ℝ u v) = (g u + g v) / 2 := by
    intro u hu v hv
    have hm : IsMetricMidpoint (γ u) (γ (midpoint ℝ u v)) (γ v) :=
      isMetricMidpoint_iff.2
        ⟨hγ.dist_apply_apply_midpoint hu hv, hγ.dist_apply_midpoint_apply hu hv⟩
    have hm_fst : IsMetricMidpoint (γ u).fst (γ (midpoint ℝ u v)).fst (γ v).fst :=
      (WithLp.isMetricMidpoint_two_iff.1 hm).1
    have hmid_eq : (γ (midpoint ℝ u v)).fst = ((γ u).fst + (γ v).fst) / 2 := by
      simpa [midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul] using
        eq_midpoint_of_dist_eq_half hm_fst.dist_left hm_fst.dist_right
    dsimp only [g]
    rw [hmid_eq, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  have hconv : ConvexOn ℝ (Icc 0 1) g :=
    TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hg_cont.upperSemicontinuousOn
      fun u hu v hv ↦ (hg_mid u hu v hv).le
  have hconc : ConvexOn ℝ (Icc 0 1) (-g) :=
    TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hg_cont.neg.upperSemicontinuousOn
      fun u hu v hv ↦ by simp only [Pi.neg_apply, hg_mid u hu v hv]; linarith
  have hle : g t ≤ 0 := by
    have h := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [smul_eq_mul, hg0, hg1] using h
  have hge : 0 ≤ g t := by
    have h := hconc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [Pi.neg_apply, smul_eq_mul, mul_zero, mul_one, zero_add, hg0, hg1, neg_zero,
      add_zero] at h
    linarith
  have hgt0 : g t = 0 := le_antisymm hle hge
  dsimp only [g] at hgt0
  linarith

private lemma isGeodesicSegment_cylinder (c₀ : AddCircle (2 * Real.pi)) (a b : ℝ) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ WithLp.toLp 2 (AffineMap.lineMap a b t, c₀))
      (WithLp.toLp 2 (a, c₀)) (WithLp.toLp 2 (b, c₀)) :=
  { source := by simp
    target := by simp
    dist_eq := fun s _ t _ ↦ by
      rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt,
        WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd,
        WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd,
        dist_self, zero_pow two_ne_zero, add_zero, add_zero,
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, dist_lineMap_lineMap, Real.dist_eq] }

/-- Non-convex geodesically `φ`-convex witness on the Riemannian cylinder
`WithLp 2 (ℝ × AddCircle (2 * Real.pi))` (which carries canonical `MetricSpace` and
`TauCeti.IsGeodesicSpace` instances), using `f (s, c) = s ^ 3` and
`φ a b = 4 * max (a - b) 0` (whereas `φ a b = a ^ 3 - b ^ 3` fails, see
`phiConvex_prod_sphere_counterexample`). -/
theorem phiConvex_prod_sphere_witness :
    let M := WithLp 2 (ℝ × AddCircle (2 * Real.pi))
    let f : M → ℝ := fun p ↦ p.fst ^ 3
    let φ : ℝ → ℝ → ℝ := fun a b ↦ 4 * max (a - b) 0
    TauCeti.IsGeodesicSpace M ∧
      GeodesicallyPhiConvexOn univ φ f ∧ ¬ GeodesicallyConvexOn univ f := by
  intro M f φ
  refine ⟨inferInstance, ?_, fun hconv ↦ ?_⟩
  · rw [geodesicallyPhiConvexOn_iff]
    intro x y γ _ _ hγ _ t ht
    dsimp only [f, φ]
    rw [cylinder_geodesic_fst_eq hγ ht]
    set u : ℝ := x.fst
    set v : ℝ := y.fst
    set w : ℝ := (1 - t) * u + t * v
    rcases le_or_gt v u with hvu | huv
    · have hw_le : w ≤ u := by dsimp only [w]; nlinarith [ht.1]
      have hcube : w ^ 3 ≤ u ^ 3 := by
        have hpos : 0 ≤ w ^ 2 + w * u + u ^ 2 := by nlinarith [sq_nonneg (w + u / 2), sq_nonneg u]
        have hdiff : u ^ 3 - w ^ 3 = (u - w) * (w ^ 2 + w * u + u ^ 2) := by ring
        nlinarith [mul_nonneg (sub_nonneg.2 hw_le) hpos]
      have hmax_nn : 0 ≤ 4 * max (v ^ 3 - u ^ 3) 0 := by positivity
      nlinarith [mul_nonneg ht.1 hmax_nn]
    · have hvu_sq : 0 ≤ v ^ 2 + u * v + u ^ 2 := by nlinarith [sq_nonneg (v + u / 2), sq_nonneg u]
      have hvcube : 0 ≤ v ^ 3 - u ^ 3 := by
        have hdiff : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
        nlinarith [mul_nonneg (sub_pos.2 huv).le hvu_sq]
      rw [max_eq_left hvcube]
      have hw_sq_le : w ^ 2 ≤ max (u ^ 2) (v ^ 2) := by
        have hconv_sq : w ^ 2 ≤ (1 - t) * u ^ 2 + t * v ^ 2 := by
          have hid : (1 - t) * u ^ 2 + t * v ^ 2 - w ^ 2 = t * (1 - t) * (u - v) ^ 2 := by
            dsimp only [w]; ring
          nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (u - v))]
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (u ^ 2) (v ^ 2)) (sub_nonneg.2 ht.2)
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (u ^ 2) (v ^ 2)) ht.1
        linarith
      have hwu_le : w * u ≤ max (u ^ 2) (v ^ 2) := by
        have hhalf : w * u ≤ (w ^ 2 + u ^ 2) / 2 := by nlinarith [sq_nonneg (w - u)]
        linarith [le_max_left (u ^ 2) (v ^ 2)]
      have hmax_le : 3 * max (u ^ 2) (v ^ 2) ≤ 4 * (v ^ 2 + u * v + u ^ 2) := by
        have h1 : 3 * u ^ 2 ≤ 4 * (v ^ 2 + u * v + u ^ 2) := by nlinarith [sq_nonneg (u + 2 * v)]
        have h2 : 3 * v ^ 2 ≤ 4 * (v ^ 2 + u * v + u ^ 2) := by nlinarith [sq_nonneg (2 * u + v)]
        have hmax := max_le h1 h2
        rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)] at hmax
        exact hmax
      have hquad_le : w ^ 2 + w * u + u ^ 2 ≤ 4 * (v ^ 2 + u * v + u ^ 2) := by
        linarith [le_max_left (u ^ 2) (v ^ 2)]
      have hmul : t * (v - u) * (w ^ 2 + w * u + u ^ 2) ≤
          t * (v - u) * (4 * (v ^ 2 + u * v + u ^ 2)) :=
        mul_le_mul_of_nonneg_left hquad_le (mul_nonneg ht.1 (sub_pos.2 huv).le)
      have hid1 : w ^ 3 - u ^ 3 = t * (v - u) * (w ^ 2 + w * u + u ^ 2) := by
        dsimp only [w]; ring
      have hid2 : t * (v - u) * (4 * (v ^ 2 + u * v + u ^ 2)) = 4 * t * (v ^ 3 - u ^ 3) := by ring
      linarith
  · have h := (geodesicallyConvexOn_iff.1 hconv)
      (mem_univ (WithLp.toLp 2 ((-1 : ℝ), (0 : AddCircle (2 * Real.pi)))))
      (mem_univ (WithLp.toLp 2 ((0 : ℝ), (0 : AddCircle (2 * Real.pi)))))
      (isGeodesicSegment_cylinder 0 (-1) 0)
      (mapsTo_univ _ _) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [f, WithLp.toLp_fst, AffineMap.lineMap_apply_ring'] at h
    norm_num at h

/-- Counterexample on the Riemannian cylinder `WithLp 2 (ℝ × AddCircle (2 * Real.pi))` showing
that `φ(a, b) = a ^ 3 - b ^ 3` fails geodesic `φ`-convexity for `f (s, c) = s ^ 3`. -/
theorem phiConvex_prod_sphere_counterexample :
    let M := WithLp 2 (ℝ × AddCircle (2 * Real.pi))
    let f : M → ℝ := fun p ↦ p.fst ^ 3
    let φ : ℝ → ℝ → ℝ := fun a b ↦ a ^ 3 - b ^ 3
    TauCeti.IsGeodesicSpace M ∧ ¬ GeodesicallyPhiConvexOn univ φ f := by
  intro M f φ
  refine ⟨inferInstance, fun hphi ↦ ?_⟩
  have h := (geodesicallyPhiConvexOn_iff.1 hphi)
    (mem_univ (WithLp.toLp 2 ((-1 : ℝ), (0 : AddCircle (2 * Real.pi)))))
    (mem_univ (WithLp.toLp 2 ((0 : ℝ), (0 : AddCircle (2 * Real.pi)))))
    (isGeodesicSegment_cylinder 0 (-1) 0)
    (mapsTo_univ _ _) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [f, φ, WithLp.toLp_fst, AffineMap.lineMap_apply_ring'] at h
  norm_num at h

/-- No subset `K` of the Riemannian cylinder `WithLp 2 (ℝ × AddCircle (2 * Real.pi))` supports a
non-convex geodesically `φ`-convex example for `f (s, c) = s ^ 3` and `φ(a, b) = a ^ 3 - b ^ 3`:
for **every** `K`, geodesic `φ`-convexity of `f` on `K` forces `f` to be geodesically convex on
`K` (even along helical geodesics winding around `AddCircle (2 * Real.pi)`). -/
theorem phiConvex_prod_sphere_no_subset_counterexample
    (K : Set (WithLp 2 (ℝ × AddCircle (2 * Real.pi)))) :
    let f : WithLp 2 (ℝ × AddCircle (2 * Real.pi)) → ℝ := fun p ↦ p.fst ^ 3
    let φ : ℝ → ℝ → ℝ := fun a b ↦ a ^ 3 - b ^ 3
    GeodesicallyPhiConvexOn K φ f → GeodesicallyConvexOn K f := by
  intro f φ hf_phi
  rw [geodesicallyConvexOn_iff]
  intro x y γ hx hy hγ hmaps t ht
  rcases eq_or_ne x.fst y.fst with hxy | hxy
  · have hγt : (γ t).fst = x.fst := by
      rw [cylinder_geodesic_fst_eq hγ ht, hxy]
      ring
    dsimp only [f]
    rw [hγt, hxy]
    ring_nf
    exact le_rfl
  · exfalso
    have hroot : ∀ s ∈ Icc (0 : ℝ) 1, f (γ s) - f (γ s) ^ 3 = f x - f x ^ 3 := by
      intro s hs
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      have hγ_fwd :
          TauCeti.IsGeodesicSegment (fun r ↦ γ (AffineMap.lineMap (0 : ℝ) s r)) x (γ s) := by
        simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hγ.source] using
          hγ.comp_lineMap h0 hs
      have hmaps_fwd : MapsTo (fun r ↦ γ (AffineMap.lineMap (0 : ℝ) s r)) (Icc (0 : ℝ) 1) K :=
        fun r hr ↦ hmaps ((convex_Icc (0 : ℝ) 1).lineMap_mem h0 hs hr)
      have hle_fwd := (geodesicallyPhiConvexOn_iff.1 hf_phi) hx (hmaps hs) hγ_fwd hmaps_fwd h1
      simp only [AffineMap.lineMap_apply_one, one_mul, φ] at hle_fwd
      have hγ_rev :
          TauCeti.IsGeodesicSegment (fun r ↦ γ (AffineMap.lineMap s (0 : ℝ) r)) (γ s) x := by
        simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hγ.source] using
          hγ.comp_lineMap hs h0
      have hmaps_rev : MapsTo (fun r ↦ γ (AffineMap.lineMap s (0 : ℝ) r)) (Icc (0 : ℝ) 1) K :=
        fun r hr ↦ hmaps ((convex_Icc (0 : ℝ) 1).lineMap_mem hs h0 hr)
      have hle_rev := (geodesicallyPhiConvexOn_iff.1 hf_phi) (hmaps hs) hx hγ_rev hmaps_rev h1
      simp only [AffineMap.lineMap_apply_one, hγ.source, one_mul, φ] at hle_rev
      linarith
    have hs1 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hs2 : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hs3 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hfst1 : (γ (1 / 3)).fst = (2 / 3) * x.fst + (1 / 3) * y.fst := by
      rw [cylinder_geodesic_fst_eq hγ hs1]; ring
    have hfst2 : (γ (2 / 3)).fst = (1 / 3) * x.fst + (2 / 3) * y.fst := by
      rw [cylinder_geodesic_fst_eq hγ hs2]; ring
    have hfst3 : (γ 1).fst = y.fst := by
      rw [cylinder_geodesic_fst_eq hγ hs3]; ring
    let a₀ : ℝ := f x
    let a₁ : ℝ := f (γ (1 / 3))
    let a₂ : ℝ := f (γ (2 / 3))
    let a₃ : ℝ := f (γ 1)
    have hcube_inj : Function.Injective (fun u : ℝ ↦ u ^ 3) :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective
    have ha₀₁ : a₀ ≠ a₁ := fun h ↦ hxy (by
      have h' : x.fst = (γ (1 / 3)).fst := hcube_inj h
      linarith)
    have ha₀₂ : a₀ ≠ a₂ := fun h ↦ hxy (by
      have h' : x.fst = (γ (2 / 3)).fst := hcube_inj h
      linarith)
    have ha₀₃ : a₀ ≠ a₃ := fun h ↦ hxy (by
      have h' : x.fst = (γ 1).fst := hcube_inj h
      linarith)
    have ha₁₂ : a₁ ≠ a₂ := fun h ↦ hxy (by
      have h' : (γ (1 / 3)).fst = (γ (2 / 3)).fst := hcube_inj h
      linarith)
    have ha₁₃ : a₁ ≠ a₃ := fun h ↦ hxy (by
      have h' : (γ (1 / 3)).fst = (γ 1).fst := hcube_inj h
      linarith)
    have ha₂₃ : a₂ ≠ a₃ := fun h ↦ hxy (by
      have h' : (γ (2 / 3)).fst = (γ 1).fst := hcube_inj h
      linarith)
    have heq₁ : a₁ - a₁ ^ 3 = a₀ - a₀ ^ 3 := hroot (1 / 3) hs1
    have heq₂ : a₂ - a₂ ^ 3 = a₀ - a₀ ^ 3 := hroot (2 / 3) hs2
    have heq₃ : a₃ - a₃ ^ 3 = a₀ - a₀ ^ 3 := hroot 1 hs3
    have hq₁ : a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - 1 = 0 := by
      have hfac : (a₁ - a₀) * (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - 1) =
          (a₀ - a₀ ^ 3) - (a₁ - a₁ ^ 3) := by ring
      rw [heq₁, sub_self] at hfac
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 ha₀₁.symm)
    have hq₂ : a₂ ^ 2 + a₂ * a₀ + a₀ ^ 2 - 1 = 0 := by
      have hfac : (a₂ - a₀) * (a₂ ^ 2 + a₂ * a₀ + a₀ ^ 2 - 1) =
          (a₀ - a₀ ^ 3) - (a₂ - a₂ ^ 3) := by ring
      rw [heq₂, sub_self] at hfac
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 ha₀₂.symm)
    have hq₃ : a₃ ^ 2 + a₃ * a₀ + a₀ ^ 2 - 1 = 0 := by
      have hfac : (a₃ - a₀) * (a₃ ^ 2 + a₃ * a₀ + a₀ ^ 2 - 1) =
          (a₀ - a₀ ^ 3) - (a₃ - a₃ ^ 3) := by ring
      rw [heq₃, sub_self] at hfac
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 ha₀₃.symm)
    have hsum₂ : a₂ + a₁ + a₀ = 0 := by
      have hfac : (a₂ - a₁) * (a₂ + a₁ + a₀) =
          (a₂ ^ 2 + a₂ * a₀ + a₀ ^ 2 - 1) - (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - 1) := by ring
      rw [hq₂, hq₁, sub_self] at hfac
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 ha₁₂.symm)
    have hsum₃ : a₃ + a₁ + a₀ = 0 := by
      have hfac : (a₃ - a₁) * (a₃ + a₁ + a₀) =
          (a₃ ^ 2 + a₃ * a₀ + a₀ ^ 2 - 1) - (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - 1) := by ring
      rw [hq₃, hq₁, sub_self] at hfac
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 ha₁₃.symm)
    exact ha₂₃ (by linarith)

end PhiConvexWitness

/-! ### Section 2 (Definition 2.5, Remark 2.6, Line 262): Geodesic $h$-Convexity -/

section GeodesicHConvexity

variable {X : Type*} [PseudoMetricSpace X]

/-- On a geodesically convex set `K ⊆ X`, `f : X → ℝ` is geodesically `h`-convex on `K` if and
only if `f ∘ γ` is `Real.HConvexOn (Icc 0 1) h` along every geodesic segment `γ` joining endpoints
in `K`. -/
theorem geodesicallyHConvexOn_iff_hConvexOn_comp {K : Set X} (hK : IsGeodesicallyConvex K)
    {h : ℝ → ℝ} {g : X → ℝ} :
    GeodesicallyHConvexOn K h g ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → HConvexOn (Icc 0 1) h (g ∘ γ) := by
  refine ⟨fun hg x y γ hx hy hγ ↦ ⟨convex_Icc 0 1, fun u hu v hv t ht ↦ ?_⟩,
    fun hg ↦ ?_⟩
  · have hmaps : MapsTo γ (Icc 0 1) K :=
      fun s hs ↦ isGeodesicallyConvex_iff.1 hK hγ hx hy s hs
    have hmaps_uv : MapsTo (fun s : ℝ ↦ γ (AffineMap.lineMap u v s)) (Icc (0 : ℝ) 1) K :=
      fun s hs ↦ hmaps ((convex_Icc (0 : ℝ) 1).lineMap_mem hu hv hs)
    have hseg := (geodesicallyHConvexOn_iff.1 hg) (hmaps hu) (hmaps hv) (hγ.comp_lineMap hu hv)
      hmaps_uv ht
    have hline : (1 - t) * u + t * v = AffineMap.lineMap u v t := by
      rw [AffineMap.lineMap_apply_ring']; ring
    simpa only [Function.comp_apply, hline, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using hseg
  · rw [geodesicallyHConvexOn_iff]
    intro x y γ hx hy hγ _ t ht
    have hc := (hg hx hy hγ).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ht
    simpa only [Function.comp_apply, mul_zero, zero_add, mul_one, hγ.source, hγ.target] using hc

/-- Specialization of `geodesicallyHConvexOn_iff_hConvexOn_comp` to a strictly positive
weight function `h : ℝ → Set.Ioi (0 : ℝ)`. -/
theorem geodesicallyHConvexOn_iff_hConvexOn_comp_of_pos {K : Set X} (hK : IsGeodesicallyConvex K)
    {h : ℝ → Ioi (0 : ℝ)} {f : X → ℝ} :
    GeodesicallyHConvexOn K (fun t ↦ (h t : ℝ)) f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → HConvexOn (Icc 0 1) (fun t ↦ (h t : ℝ)) (f ∘ γ) :=
  geodesicallyHConvexOn_iff_hConvexOn_comp hK

/-- On a convex real subset `K ⊆ ℝ`, geodesic `h`-convexity coincides with
`Real.HConvexOn K h f`. -/
theorem geodesicallyHConvexOn_real_iff_hConvexOn {K : Set ℝ} (hK : Convex ℝ K)
    {h f : ℝ → ℝ} :
    GeodesicallyHConvexOn K h f ↔ HConvexOn K h f := by
  refine ⟨fun hf ↦ ⟨hK, fun x hx y hy t ht ↦ ?_⟩, fun hf ↦ ?_⟩
  · have hmaps : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) K :=
      fun s hs ↦ hK.lineMap_mem hx hy hs
    have hseg := (geodesicallyHConvexOn_iff.1 hf) hx hy (TauCeti.isGeodesicSegment_lineMap x y)
      hmaps ht
    rw [AffineMap.lineMap_apply_ring'] at hseg
    simpa only [show t * (y - x) + x = (1 - t) * x + t * y by ring] using hseg
  · rw [geodesicallyHConvexOn_iff]
    intro x y γ hx hy hγ _ t ht
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring',
      show t * (y - x) + x = (1 - t) * x + t * y by ring]
    exact hf.2 hx hy ht

/-- **Varošanec's power-function classification** lifted to geodesic `h_k`-convexity on `(0, 1]`:
`x ↦ x ^ r` is geodesically `h_k`-convex on `Ioc 0 1` for `h_k(t) = t ^ k` if and only if
`(k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)`. -/
theorem geodesicallyHConvexOn_Ioc_rpow_rpow_iff {k r : ℝ} :
    GeodesicallyHConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) ↔
      (k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r) := by
  rw [geodesicallyHConvexOn_real_iff_hConvexOn (convex_Ioc 0 1), hConvexOn_Ioc_rpow_rpow_iff]

/-- Restriction of Varošanec's power-function classification to `[0, 1]` for `r = 0` or `0 < r`:
`x ↦ x ^ r` is geodesically `h_k`-convex on `Icc 0 1` for `h_k(t) = t ^ k` whenever
`(k ≤ 1 ∧ (r = 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)`. -/
theorem geodesicallyHConvexOn_Icc_rpow_rpow {k r : ℝ}
    (hkr : (k ≤ 1 ∧ (r = 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)) :
    GeodesicallyHConvexOn (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) := by
  rw [geodesicallyHConvexOn_real_iff_hConvexOn (convex_Icc 0 1)]
  refine ⟨convex_Icc 0 1, fun x hx y hy t ht ↦ ?_⟩
  rcases hkr with ⟨hk, rfl | hr⟩ | ⟨hr0, hr1, hkr⟩
  · simp only [Real.rpow_zero]
    have ht' : 1 - t ≤ (1 - t) ^ k := by
      rcases eq_or_lt_of_le (sub_nonneg.2 ht.2) with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg le_rfl k
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hpos (sub_le_self _ ht.1) hk
    have ht_le : t ≤ t ^ k := by
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg le_rfl k
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos ht.2 hk
    linarith
  · have hk' : HConvexOn (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) :=
      hConvexOn_Ioi_rpow_rpow (Or.inl ⟨hk, Or.inr hr⟩)
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos <;>
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp [Real.zero_rpow (by linarith : r ≠ 0)]
    · have h0r : (0 : ℝ) ^ r = 0 := Real.zero_rpow (by linarith)
      change ((1 - t) * 0 + t * y) ^ r ≤ (1 - t) ^ k * 0 ^ r + t ^ k * y ^ r
      rw [h0r, mul_zero, mul_zero, zero_add, zero_add, Real.mul_rpow ht.1 hy_pos.le]
      have hpow : t ^ r ≤ t ^ k := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [Real.zero_rpow (by linarith)]
          exact Real.rpow_nonneg le_rfl k
        · exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (hk.trans hr)
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy_pos.le r)
    · have h0r : (0 : ℝ) ^ r = 0 := Real.zero_rpow (by linarith)
      change ((1 - t) * x + t * 0) ^ r ≤ (1 - t) ^ k * x ^ r + t ^ k * 0 ^ r
      rw [h0r, mul_zero, mul_zero, add_zero, add_zero,
        Real.mul_rpow (sub_nonneg.2 ht.2) hx_pos.le]
      have hpow : (1 - t) ^ r ≤ (1 - t) ^ k := by
        rcases eq_or_lt_of_le (sub_nonneg.2 ht.2) with h0 | ht0
        · rw [← h0, Real.zero_rpow (by linarith)]
          exact Real.rpow_nonneg le_rfl k
        · exact Real.rpow_le_rpow_of_exponent_ge ht0 (sub_le_self _ ht.1) (hk.trans hr)
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx_pos.le r)
    · exact hk'.2 hx_pos hy_pos ht
  · have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hsub : ((1 - t) * x + t * y) ^ r ≤ ((1 - t) * x) ^ r + (t * y) ^ r :=
      Real.rpow_add_le_add_rpow (mul_nonneg h1t hx.1) (mul_nonneg ht.1 hy.1) hr0.le hr1.le
    rw [Real.mul_rpow h1t hx.1, Real.mul_rpow ht.1 hy.1] at hsub
    have hrpow_le : ∀ u ∈ Icc (0 : ℝ) 1, u ^ r ≤ u ^ k := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [Real.zero_rpow hr0.ne']
        exact Real.rpow_nonneg le_rfl k
      · exact Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 hkr
    exact hsub.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hrpow_le (1 - t) ⟨h1t, sub_le_self _ ht.1⟩)
        (Real.rpow_nonneg hx.1 r))
      (mul_le_mul_of_nonneg_right (hrpow_le t ht) (Real.rpow_nonneg hy.1 r)))

/-- Negative separation witness for Varošanec's power-function classification: for `k = 2 > 1`
and `r = 2`, `x ↦ x ^ 2` fails geodesic `h_2`-convexity on `(0, 1]`. -/
theorem not_geodesicallyHConvexOn_Ioc_rpow_two_rpow_two :
    ¬ GeodesicallyHConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ (2 : ℝ))
        (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
  rw [geodesicallyHConvexOn_Ioc_rpow_rpow_iff]
  norm_num

/-- Negative separation witness in the sublinear regime `0 < r = 1 / 2 < k = 3 / 4 ≤ 1`:
`x ↦ x ^ (1 / 2)` fails geodesic `h_{3/4}`-convexity on `(0, 1]`. -/
theorem not_geodesicallyHConvexOn_Ioc_rpow_half_rpow_three_fourths :
    ¬ GeodesicallyHConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ (3 / 4 : ℝ))
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
  rw [geodesicallyHConvexOn_Ioc_rpow_rpow_iff]
  norm_num

/-- Distance-power geodesic `h`-convexity in any `CAT(0)` pseudometric space: for `1 ≤ r` and
`t ≤ h t` on `[0, 1]`, `x ↦ dist x p ^ r` is geodesically `h`-convex on `Set.univ`. -/
theorem GeodesicallyHConvexOn.dist_rpow_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    (p : X) {r : ℝ} (hr : 1 ≤ r) {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t) :
    GeodesicallyHConvexOn (univ : Set X) h (fun x ↦ dist x p ^ r) :=
  (Metric.geodesicallyConvexOn_dist_rpow p
    hr).nonneg_geodesicallyHConvexOn_of_geodesicallyConvexOn hh
      fun _ _ ↦ Real.rpow_nonneg dist_nonneg r

end GeodesicHConvexity

/-! ### Section 2 (Theorem 2.7, Lemma 2.8, Theorem 2.9): Hermite--Hadamard Bridges -/

section SarikayaAndConde

/-- **Sarikaya--Saglam--Yildirim Hermite--Hadamard inequality**: for `a < b`, an `$h$`-convex
function `f` on `[a, b]` that is interval-integrable on `a..b`, with `0 < h (1 / 2)` and `h`
interval-integrable on `0..1`, `f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x`
and `(b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in 0..1, h t`. -/
theorem HConvexOn.sarikaya_hermiteHadamard {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) h f) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t :=
  hf.hermiteHadamard_bounds hab hh hfi hhi

/-- Specialization of the `$h$`-convex Hermite--Hadamard inequality at `h = id`, recovering
`hermiteHadamard_convex_Icc` without an extra integrability hypothesis on `f`. -/
theorem HConvexOn.hermiteHadamard_id_recovers_classical {a b : ℝ} {f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) id f) (hab : a < b) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 := by
  have hconv : ConvexOn ℝ (Icc a b) f := hConvexOn_id_iff_convexOn.mp hf
  have hfi : IntervalIntegrable f volume a b := convexOn_intervalIntegrable_Icc hab.le hconv
  have hhi : IntervalIntegrable (id : ℝ → ℝ) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hbounds := HConvexOn.sarikaya_hermiteHadamard hf hab (by norm_num) hfi hhi
  have hint_id : ∫ t in (0 : ℝ)..1, (id : ℝ → ℝ) t = 1 / 2 := by
    simp only [id_eq]
    rw [integral_id]
    norm_num
  rw [id_eq, hint_id] at hbounds
  norm_num at hbounds
  exact ⟨hbounds.1, by linarith [hbounds.2]⟩

/-- Restricted geodesic segment and uniqueness: in a `CAT(0)` metric space
`[MetricSpace X] [TauCeti.IsCATZeroSpace X]`, for a geodesically convex set `K ⊆ X`, a geodesic
segment `γ` between endpoints `x, y ∈ K`, and `t₁, t₂ ∈ [0, 1]`, the restricted curve
`r ↦ γ ((1 - r) * t₁ + r * t₂)` is the unique geodesic segment connecting `γ t₁` to `γ t₂`,
and its image lies in `K`. -/
theorem IsGeodesicSegment.restrict_isGeodesicSegment_eqOn {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {K : Set X} (hK : IsGeodesicallyConvex K) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    let γ_sub : ℝ → X := fun r ↦ γ ((1 - r) * t₁ + r * t₂)
    TauCeti.IsGeodesicSegment γ_sub (γ t₁) (γ t₂) ∧
      MapsTo γ_sub (Icc 0 1) K ∧
      ∀ ⦃σ : ℝ → X⦄, TauCeti.IsGeodesicSegment σ (γ t₁) (γ t₂) → EqOn σ γ_sub (Icc 0 1) := by
  intro γ_sub
  have hline : ∀ r : ℝ, (1 - r) * t₁ + r * t₂ = AffineMap.lineMap t₁ t₂ r := fun r ↦ by
    rw [AffineMap.lineMap_apply_ring']; ring
  have hsub : TauCeti.IsGeodesicSegment γ_sub (γ t₁) (γ t₂) := by
    simpa only [γ_sub, hline] using hγ.comp_lineMap ht₁ ht₂
  have hmaps : MapsTo γ_sub (Icc 0 1) K := fun r hr ↦ by
    have hmem : (1 - r) * t₁ + r * t₂ ∈ Icc (0 : ℝ) 1 := by
      rw [hline]
      exact (convex_Icc (0 : ℝ) 1).lineMap_mem ht₁ ht₂ hr
    exact isGeodesicallyConvex_iff.1 hK hγ hx hy _ hmem
  exact ⟨hsub, hmaps, fun σ hσ ↦ hσ.eqOn hsub⟩

/-- Midpoint uniqueness along a geodesic segment: in a `CAT(0)` metric space, for any geodesic
segment `γ` and `t₀ ∈ [0, 1]`, `γ (1 / 2)` is the unique metric midpoint between `γ t₀` and
`γ (1 - t₀)`. -/
theorem IsGeodesicSegment.existsUnique_isMetricMidpoint_apply_sub_one_sub {X : Type*}
    [MetricSpace X] [TauCeti.IsCATZeroSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    (∃! m : X, IsMetricMidpoint (γ t₀) m (γ (1 - t₀))) ∧
      IsMetricMidpoint (γ t₀) (γ (1 / 2)) (γ (1 - t₀)) := by
  have hm := hγ.isMetricMidpoint_apply_sub_one_sub ht₀
  refine ⟨⟨γ (1 / 2), hm, fun m hm' ↦ ?_⟩, hm⟩
  have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm'.dist_left hm'.dist_right
    (γ (1 / 2))
  rw [dist_comm (γ (1 / 2)) (γ t₀), hm.dist_left, hm.dist_right, dist_comm (γ (1 / 2)) m] at hcn
  have hsq0 : dist m (γ (1 / 2)) ^ 2 ≤ 0 := by linarith
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))

/-- Integral reflection symmetry and automatic integrability: for any geodesically convex function
`f` on a geodesically convex subset `K ⊆ X` of a pseudometric space and any geodesic segment `γ`
joining `x, y ∈ K`, `t ↦ f (γ t)` is interval-integrable on `0..1` and satisfies
`∫ u in 0..1, f (γ u) = ∫ t in 0..1, f (γ (1 - t))`. -/
theorem GeodesicallyConvexOn.integral_comp_eq_one_sub {X : Type*} [PseudoMetricSpace X]
    {K : Set X} {f : X → ℝ} {γ : ℝ → X} {x y : X}
    (hf : GeodesicallyConvexOn K f) (hK : IsGeodesicallyConvex K)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K) :
    IntervalIntegrable (fun t ↦ f (γ t)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, f (γ u) = ∫ t in (0 : ℝ)..1, f (γ (1 - t)) :=
  ⟨hf.intervalIntegrable_comp hK hγ hx hy,
    Metric.intervalIntegral_comp_one_sub (fun u ↦ f (γ u))⟩

/-- **Conde's Geodesic Hermite--Hadamard Inequality**: in any pseudometric space `X`, for any
geodesically convex subset `K ⊆ X`, any geodesically convex function `f : X → ℝ` on `K`, and any
geodesic segment `γ` joining endpoints `x, y ∈ K`,
`f (γ (1 / 2)) ≤ ∫ t in 0..1, f (γ t) ≤ (f (γ 0) + f (γ 1)) / 2`. -/
theorem GeodesicallyConvexOn.conde_hermiteHadamard {X : Type*} [PseudoMetricSpace X]
    {K : Set X} {f : X → ℝ} {γ : ℝ → X} {x y : X}
    (hf : GeodesicallyConvexOn K f) (hK : IsGeodesicallyConvex K)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K) :
    f (γ (1 / 2)) ≤ ∫ t in (0 : ℝ)..1, f (γ t) ∧
      ∫ t in (0 : ℝ)..1, f (γ t) ≤ (f (γ 0) + f (γ 1)) / 2 :=
  hf.hermiteHadamard_bounds hK hγ hx hy

/-- Curved hyperbolic witness for the geodesic Hermite--Hadamard inequality on
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`: for `f(x) = dist x origin ^ 2` along a
unit-speed geodesic segment issuing from `origin`, `f (γ (1 / 2)) = 1 / 4`,
`∫ t in 0..1, f (γ t) = 1 / 3`, and `(f (γ 0) + f (γ 1)) / 2 = 1 / 2`, so both bounds hold
strictly. -/
theorem conde_hermiteHadamard_hyperboloid_witness :
    let H := HyperboloidSpace (EuclideanSpace ℝ (Fin 2))
    let f : H → ℝ := fun x ↦ dist x HyperboloidSpace.origin ^ 2
    ∃ γ : ℝ → H, TauCeti.IsGeodesicSegment γ HyperboloidSpace.origin (γ 1) ∧
      GeodesicallyConvexOn (univ : Set H) f ∧
      f (γ (1 / 2)) = 1 / 4 ∧
      (∫ t in (0 : ℝ)..1, f (γ t)) = 1 / 3 ∧
      (f (γ 0) + f (γ 1)) / 2 = 1 / 2 ∧
      f (γ (1 / 2)) < (∫ t in (0 : ℝ)..1, f (γ t)) ∧
      (∫ t in (0 : ℝ)..1, f (γ t)) < (f (γ 0) + f (γ 1)) / 2 := by
  intro H f
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmem : ((0 : ℝ), e) ∈
      TauCeti.Hyperboloid.tangent
        (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]
    simp
  have hv : TauCeti.lorentzForm ((0 : ℝ), e) ((0 : ℝ), e) = 1 := by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [e, Fin.sum_univ_two]
  let γ : ℝ → H :=
    HyperboloidSpace.geodesicLine HyperboloidSpace.origin ⟨(0, e), hmem⟩ hv
  have h01 : dist (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) (γ 1) = 1 := by
    simpa [γ, HyperboloidSpace.geodesicLine_zero] using
      HyperboloidSpace.dist_geodesicLine
        (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv 0 1
  have hγ : TauCeti.IsGeodesicSegment γ HyperboloidSpace.origin (γ 1) :=
    { source := HyperboloidSpace.geodesicLine_zero _ _ _
      target := rfl
      dist_eq := fun s _ t _ ↦ by
        rw [h01, mul_one]
        exact HyperboloidSpace.dist_geodesicLine
          (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv s t }
  have hf_conv : GeodesicallyConvexOn (univ : Set H) f :=
    (geodesicallyStrictlyConvexOn_dist_sq_hyperboloidSpace
      HyperboloidSpace.origin).geodesicallyConvexOn
  have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = t ^ 2 := fun t ht ↦ by
    dsimp only [f, γ]
    have h0 := HyperboloidSpace.dist_geodesicLine
      (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv t 0
    rw [HyperboloidSpace.geodesicLine_zero, sub_zero, abs_of_nonneg ht.1] at h0
    rw [h0]
  have hf_half : f (γ (1 / 2)) = 1 / 4 := by
    rw [hf_eq (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
  have hf_ends : (f (γ 0) + f (γ 1)) / 2 = 1 / 2 := by
    rw [hf_eq 0 (left_mem_Icc.2 zero_le_one), hf_eq 1 (right_mem_Icc.2 zero_le_one)]
    norm_num
  have hint_eq : (∫ t in (0 : ℝ)..1, f (γ t)) = 1 / 3 := by
    have hcongr : ∫ t in (0 : ℝ)..1, f (γ t) = ∫ t in (0 : ℝ)..1, t ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact hf_eq t ht
    rw [hcongr, integral_pow]
    norm_num
  refine ⟨γ, hγ, hf_conv, hf_half, hint_eq, hf_ends, ?_, ?_⟩
  · rw [hf_half, hint_eq]; norm_num
  · rw [hint_eq, hf_ends]; norm_num

/-- Euclidean witness for the geodesic Hermite--Hadamard inequality on `EuclideanSpace ℝ (Fin 2)`:
for `f(x) = dist x 0 ^ 2` along the segment from `e₀ = (1, 0)` to `e₁ = (0, 1)`,
`f (γ (1 / 2)) = 1 / 2 < 2 / 3 = ∫ t in 0..1, f (γ t) < 1 = (f (γ 0) + f (γ 1)) / 2`. -/
theorem conde_hermiteHadamard_euclidean_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ dist x 0 ^ 2
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap e₀ e₁
    GeodesicallyConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) f ∧
      TauCeti.IsGeodesicSegment γ e₀ e₁ ∧
      f (γ (1 / 2)) = 1 / 2 ∧
      (∫ t in (0 : ℝ)..1, f (γ t)) = 2 / 3 ∧
      (f (γ 0) + f (γ 1)) / 2 = 1 ∧
      f (γ (1 / 2)) < (∫ t in (0 : ℝ)..1, f (γ t)) ∧
      (∫ t in (0 : ℝ)..1, f (γ t)) < (f (γ 0) + f (γ 1)) / 2 := by
  intro e₀ e₁ f γ
  have hf_conv : GeodesicallyConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) f :=
    (geodesicallyStrictlyConvexOn_dist_sq_euclideanSpace 0).geodesicallyConvexOn
  have hγ : TauCeti.IsGeodesicSegment γ e₀ e₁ := TauCeti.isGeodesicSegment_lineMap e₀ e₁
  have hf_eq : ∀ t : ℝ, f (γ t) = (1 - t) ^ 2 + t ^ 2 := fun t ↦ by
    dsimp only [f, γ]
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq, AffineMap.lineMap_apply_module,
      Fin.sum_univ_two]
    simp [e₀, e₁]
  have hf_half : f (γ (1 / 2)) = 1 / 2 := by rw [hf_eq]; norm_num
  have hf_ends : (f (γ 0) + f (γ 1)) / 2 = 1 := by rw [hf_eq, hf_eq]; norm_num
  have hint_eq : (∫ t in (0 : ℝ)..1, f (γ t)) = 2 / 3 := by
    simp_rw [hf_eq]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) 1]
    simp only [sub_zero, sub_self, integral_pow]
    norm_num
  refine ⟨hf_conv, hγ, hf_half, hint_eq, hf_ends, ?_, ?_⟩
  · rw [hf_half, hint_eq]; norm_num
  · rw [hint_eq, hf_ends]; norm_num

end SarikayaAndConde

end Papers.arxiv_2404_09400
