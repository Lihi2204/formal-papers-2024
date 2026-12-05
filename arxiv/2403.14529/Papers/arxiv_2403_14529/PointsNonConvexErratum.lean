module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Independent
public import Papers.arxiv_2403_14529.PointsHull

import PaperLib.Geometry.Polygon.SignedArea
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 3 (Part 4): Convex-Dependent Point Sets — True Cases (`n ≤ 3`) and Erratum 2 (`n = 4`)

Formalization and erratum analysis of the convex-dependence proposition in Section 3 of Marko
Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 465–491):
* **True partial cases (`n ≤ 3` and collinear sets)**:
  - `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_two`: any $3$
    distinct convex-dependent points in $\mathbb{C}$ are collinear, hence $2$-polynomially convex.
  - `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_three`: any $4$
    distinct convex-dependent points in $\mathbb{C}$ are $3$-polynomially convex (covering both
    collinear configurations, boundary-edge configurations, and strict-interior configurations).
* **Erratum 2 (`n = 4` counterexample and Remark 10 literal equality refutation)**:
  - `Papers.arxiv_2403_14529.erratum2Points`: the $5$-point configuration
    $(1, i s, -i s, -5/3 + 4 i s, -5/3 - 4 i s)$ with $s = (3 \sqrt{3})^{-1}$, which is injective
    and convex-dependent (`not_convexIndependent_erratum2Points`), yet satisfies
    $0 \in \mathcal{P}_4(\mathrm{range}\,\mathrm{erratum2Points}) \setminus
    \mathrm{range}\,\mathrm{erratum2Points}$ (`zero_mem_polyHullDeg₁_erratum2Points`) with exact
    positive rational Lagrange weights $1/64, 39/80, 39/80, 3/640, 3/640$
    (`lagrangeEval_erratum2Points_zero`). Thus the proposition at `main.tex:467–469` is false for
    $n = 4$ (and hence for $n \ge 4$).
  - `Papers.arxiv_2403_14529.erratum_remark10_edge_angle_sum_ne_pi` and
    `Papers.arxiv_2403_14529.refute_remark10_literal`: on `erratum2Points` with chord $z_0 z_3$
    and $w = 0$, all hypotheses of Remark 10 (`main.tex:446–455`) hold (with all $\epsilon_j = +1$),
    yet the literal $\mathbb{R}$-valued signed angle sum equals $3\pi \neq \pi$ (whereas
    `angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁` in `PointsHull.lean` holds modulo $2\pi$).

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Proposition (`main.tex:467–469`) for $n = 2$ and $n = 3$ (true):
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_two`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_three`.
* Counterexample to `main.tex:467–469` for $n = 4$:
  `Papers.arxiv_2403_14529.erratum2Points`,
  `Papers.arxiv_2403_14529.erratum2Points_injective`,
  `Papers.arxiv_2403_14529.not_convexIndependent_erratum2Points`,
  `Papers.arxiv_2403_14529.lagrangeEval_erratum2Points_zero`,
  `Papers.arxiv_2403_14529.zero_mem_polyHullDeg₁_erratum2Points`,
  `Papers.arxiv_2403_14529.not_isPolynomiallyConvexDeg₁_erratum2Points`,
  `Papers.arxiv_2403_14529.refute_convexDependent_proposition`.
* Refutation of Remark 10 literal real-valued equality (`main.tex:446–455`):
  `Papers.arxiv_2403_14529.erratum_remark10_edge_angle_sum_ne_pi`,
  `Papers.arxiv_2403_14529.refute_remark10_literal`.

## Formalization Notes

In `arXiv:2403.14529v1`, Remark 10 (`main.tex:446–455`) writes the chordal signed angle sum
$\beta + \sum \epsilon_k \alpha_k = \pi$ as a literal real equality rather than modulo $2\pi$, and
the proposition at `main.tex:467–469` claims that every set $K$ of $n + 1$ distinct points in
$\mathbb{C}$ that is not convex independent is $n$-polynomially convex. The proof
(`main.tex:470–491`) treats Lemma 8 as forcing the chordal angle sum on every
boundary edge of $\mathrm{conv}(K)$ to equal $\pi$ (`main.tex:478`), whereas Lemma 8 only
determines the sum modulo $2\pi$. When $n - k = 1$ ($n = 3$ non-collinear), there are only $3$
angle terms per edge (strictly in $(0, 3\pi)$), which does force equality to $\pi$ (and the
overlooked case where the dependent point lies on a boundary edge of $\mathrm{conv}(K)$ is also
impossible for $n = 3$). However, once $n - k \ge 2$ ($n \ge 4$), there are $n \ge 4$ angle terms
per edge, allowing the angle sum on two boundary edges to jump to $3\pi$ instead of $\pi$ (so the
total sum can reach $3\pi + 3\pi + \pi = 7\pi$). Theorems
`Papers.arxiv_2403_14529.erratum_remark10_edge_angle_sum_ne_pi` and
`Papers.arxiv_2403_14529.refute_remark10_literal` refute the literal equality in Remark 10 on
the $n = 4$ configuration `erratum2Points`, and
`Papers.arxiv_2403_14529.not_isPolynomiallyConvexDeg₁_erratum2Points` refutes the
convex-dependence proposition; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polynomial Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.6: True Partial Cases (`n ≤ 3` and Collinear Configurations) -/

private lemma affineIndependent_convexIndependent {ι : Type*} {p : ι → ℂ}
    (hp : AffineIndependent ℝ p) : ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hmem
  exact hp.notMem_affineSpan_sdiff i s (convexHull_subset_affineSpan (p '' (s \ {i})) hmem)

/-- Any set of $3$ distinct points in $\mathbb{C}$ that is not convex independent is collinear and
therefore $2$-polynomially convex (`main.tex:467–469`, case $n = 2$). -/
theorem isPolynomiallyConvexDeg₁_of_not_convexIndependent_two {z : Fin 3 → ℂ}
    (_hz : Function.Injective z) (hdep : ¬ ConvexIndependent ℝ z) :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z) := by
  have hcol : Collinear ℝ (Set.range z) := by
    by_contra hnot
    exact hdep (affineIndependent_convexIndependent (affineIndependent_iff_not_collinear.mpr hnot))
  exact isPolynomiallyConvexDeg₁_two_of_collinear (Set.finite_range z).isCompact hcol

private lemma areaForm_barycentric_edges {a b c p : ℂ} {ua ub uc : ℝ}
    (hsum : ua + ub + uc = 1) (hp : p = ua • a + ub • b + uc • c) :
    Complex.orientation.areaForm (b - a) (p - a) =
      uc * Complex.orientation.areaForm (b - a) (c - a) ∧
    Complex.orientation.areaForm (c - b) (p - b) =
      ua * Complex.orientation.areaForm (b - a) (c - a) ∧
    Complex.orientation.areaForm (a - c) (p - c) =
      ub * Complex.orientation.areaForm (b - a) (c - a) := by
  have hpa : p - a = ub • (b - a) + uc • (c - a) := by
    rw [hp]
    have h1 : a = (ua + ub + uc) • a := by rw [hsum, one_smul]
    conv_lhs => rhs; rw [h1]
    module
  have hpb : p - b = ua • (a - b) + uc • (c - b) := by
    rw [hp]
    have h1 : b = (ua + ub + uc) • b := by rw [hsum, one_smul]
    conv_lhs => rhs; rw [h1]
    module
  have hpc : p - c = ua • (a - c) + ub • (b - c) := by
    rw [hp]
    have h1 : c = (ua + ub + uc) • c := by rw [hsum, one_smul]
    conv_lhs => rhs; rw [h1]
    module
  have ha_bc : Complex.orientation.areaForm (c - b) (a - b) =
      Complex.orientation.areaForm (b - a) (c - a) := by
    rw [Complex.areaForm, Complex.areaForm, starRingEnd_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have ha_ca : Complex.orientation.areaForm (a - c) (b - c) =
      Complex.orientation.areaForm (b - a) (c - a) := by
    rw [Complex.areaForm, Complex.areaForm, starRingEnd_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpa, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.orientation.areaForm_apply_self, mul_zero, zero_add]
  · rw [hpb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.orientation.areaForm_apply_self, mul_zero, add_zero, ha_bc]
  · rw [hpc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.orientation.areaForm_apply_self, mul_zero, zero_add, ha_ca]

private lemma im_div_eq_areaForm_div_normSq {u v : ℂ} (hu : u ≠ 0) :
    (v / u).im = Complex.orientation.areaForm u v / Complex.normSq u := by
  rw [Complex.areaForm, starRingEnd_apply, Complex.div_im, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  have hnsq : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  field_simp [hnsq]
  ring

private lemma im_div_sub_eq_im_div_normSq {a b p : ℂ} (_hab : a ≠ b) (hap : a - p ≠ 0) :
    ((b - p) / (a - p)).im =
      ((p - a) / (b - a)).im / Complex.normSq ((p - a) / (b - a)) := by
  have hpa : p - a ≠ 0 := fun h0 ↦ hap (by linear_combination -h0)
  have hrel : (b - p) / (a - p) = 1 - ((p - a) / (b - a))⁻¹ := by
    rw [inv_div]
    field_simp [hap, hpa]
    ring
  rw [hrel, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im, neg_div, neg_neg]

private lemma false_of_mul_im_pos_and_prod_pos {A B : ℂ} (him_pos : 0 < A.im * B.im)
    (him0 : (A * B).im = 0) (hre_pos : 0 < (A * B).re) : False := by
  rw [Complex.mul_im] at him0
  rw [Complex.mul_re] at hre_pos
  have h1 : A.im * B.im * (A.re * B.re - A.im * B.im) =
      -(A.im * B.re) ^ 2 - (A.im * B.im) ^ 2 := by
    linear_combination (A.im * B.re) * him0
  nlinarith [mul_pos him_pos hre_pos, sq_nonneg (A.im * B.re), sq_pos_of_ne_zero him_pos.ne']

private lemma false_of_boundary_edge {u v r d w : ℂ}
    (hz' : Function.Injective ![u, v, r, d])
    (hnoncol : ¬ Collinear ℝ ({u, v, r} : Set ℂ))
    (hw : w ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (![u, v, r, d] : Fin 4 → ℂ)) \
      Set.range (![u, v, r, d] : Fin 4 → ℂ))
    (tu tv μu μv μr : ℝ) (htu : 0 < tu) (htv : 0 < tv) (ht_sum : tu + tv = 1)
    (hd : d = tu • u + tv • v)
    (hμr : 0 < μr) (hμ_sum : μu + μv + μr = 1)
    (hw_eq : w = μu • u + μv • v + μr • r) : False := by
  have huv : u ≠ v := hz'.ne (by decide : (0 : Fin 4) ≠ 1)
  have hA_ne : Complex.orientation.areaForm (v - u) (r - u) ≠ 0 := by
    have hind : AffineIndependent ℝ ![u, v, r] :=
      affineIndependent_iff_not_collinear_set.mpr hnoncol
    exact (Complex.orientation.areaForm_ne_zero_iff_affineIndependent u v r).mpr hind
  have hwu : w - u = μv • (v - u) + μr • (r - u) := by
    rw [hw_eq]
    have h1 : u = (μu + μv + μr) • u := by rw [hμ_sum, one_smul]
    conv_lhs => rhs; rw [h1]
    module
  have har_w : Complex.orientation.areaForm (v - u) (w - u) =
      μr * Complex.orientation.areaForm (v - u) (r - u) := by
    rw [hwu, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.orientation.areaForm_apply_self, mul_zero, zero_add]
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have huw_ne : u - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw.2 ⟨0, h⟩
  have hur_ne : u - r ≠ 0 := sub_ne_zero.mpr (hz'.ne (by decide : (0 : Fin 4) ≠ 2))
  have him_prod_base :
      0 < ((w - u) / (v - u)).im * ((r - u) / (v - u)).im := by
    rw [im_div_eq_areaForm_div_normSq hvu_ne, im_div_eq_areaForm_div_normSq hvu_ne, har_w]
    have hnsq_pos : 0 < Complex.normSq (v - u) := Complex.normSq_pos.mpr hvu_ne
    have hsq_pos :
        0 < (Complex.orientation.areaForm (v - u) (r - u) / Complex.normSq (v - u)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero hA_ne hnsq_pos.ne')
    calc 0 < μr * (Complex.orientation.areaForm (v - u) (r - u) / Complex.normSq (v - u)) ^ 2 :=
          mul_pos hμr hsq_pos
      _ = (μr * Complex.orientation.areaForm (v - u) (r - u) / Complex.normSq (v - u)) *
          (Complex.orientation.areaForm (v - u) (r - u) / Complex.normSq (v - u)) := by ring
  have hwu_ne : w - u ≠ 0 := fun h ↦ huw_ne (by linear_combination -h)
  have hru_ne : r - u ≠ 0 := fun h ↦ hur_ne (by linear_combination -h)
  have him_prod : 0 < ((v - w) / (u - w)).im * ((v - r) / (u - r)).im := by
    rw [im_div_sub_eq_im_div_normSq huv huw_ne, im_div_sub_eq_im_div_normSq huv hur_ne,
      div_mul_div_comm]
    exact div_pos him_prod_base
      (mul_pos (Complex.normSq_pos.mpr (div_ne_zero hwu_ne hvu_ne))
        (Complex.normSq_pos.mpr (div_ne_zero hru_ne hvu_ne)))
  have hray := (mem_polyHullDeg₁_range_iff_sameRay hz' hw.2).mp hw.1 1 0
  have hpos := (sameRay_iff_div_pos_real (nodalProd_ne_zero hz' hw.2 1)
    (nodalProd_ne_zero hz' hw.2 0)).mp hray
  rw [ratio_nodalProd_eq hz' hw.2 0 1 (by decide)] at hpos
  have he : ((Finset.univ.erase (0 : Fin 4)).erase 1) = {2, 3} := by decide
  rw [he, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at hpos
  change (-((v - w) / (u - w)) * (((v - r) / (u - r)) * ((v - d) / (u - d)))).im = 0 ∧
    0 < (-((v - w) / (u - w)) * (((v - r) / (u - r)) * ((v - d) / (u - d)))).re at hpos
  have hvd : v - d = tu • (v - u) := by
    rw [hd]
    have h1 : v = (tu + tv) • v := by rw [ht_sum, one_smul]
    conv_lhs => lhs; rw [h1]
    module
  have hud : u - d = -(tv • (v - u)) := by
    rw [hd]
    have h1 : u = (tu + tv) • u := by rw [ht_sum, one_smul]
    conv_lhs => lhs; rw [h1]
    module
  have hud_ne : u - d ≠ 0 := sub_ne_zero.mpr (hz'.ne (by decide : (0 : Fin 4) ≠ 3))
  have hd_ratio : (v - d) / (u - d) = -((tu / tv : ℝ) : ℂ) := by
    rw [hvd, hud, Complex.real_smul, Complex.real_smul]
    have htvC : (tv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htv.ne'
    push_cast
    field_simp [htvC, hvu_ne]
  rw [hd_ratio] at hpos
  have hprod_eq : -((v - w) / (u - w)) * (((v - r) / (u - r)) * (-((tu / tv : ℝ) : ℂ))) =
      ((tu / tv : ℝ) : ℂ) * (((v - w) / (u - w)) * ((v - r) / (u - r))) := by ring
  rw [hprod_eq] at hpos
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero, sub_zero] at hpos
  have htr_pos : 0 < tu / tv := div_pos htu htv
  have him0 : (((v - w) / (u - w)) * ((v - r) / (u - r))).im = 0 := by
    rw [Complex.mul_im]
    exact (mul_eq_zero.mp hpos.1).resolve_left htr_pos.ne'
  have hre_pos : 0 < (((v - w) / (u - w)) * ((v - r) / (u - r))).re := by
    rw [Complex.mul_re]
    exact (mul_pos_iff_of_pos_left htr_pos).mp hpos.2
  exact false_of_mul_im_pos_and_prod_pos him_prod him0 hre_pos

private lemma angle_eq_pi_of_coe_eq_pi {x : ℝ} (hx0 : 0 < x) (hx3 : x < 3 * π)
    (hcoe : (x : Real.Angle) = (π : Real.Angle)) : x = π := by
  by_cases hle : x ≤ π
  · have h1 : (x : Real.Angle).toReal = (π : Real.Angle).toReal := congrArg Real.Angle.toReal hcoe
    rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [Real.pi_pos], hle⟩,
      Real.Angle.toReal_pi] at h1
    exact h1
  · have hgt : π < x := lt_of_not_ge hle
    have h2 : (x : Real.Angle).toReal = x - 2 * π :=
      Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hgt, hx3.le⟩
    have h1 : (x : Real.Angle).toReal = (π : Real.Angle).toReal := congrArg Real.Angle.toReal hcoe
    rw [h2, Real.Angle.toReal_pi] at h1
    linarith

private lemma angle_eq_two_pi_of_coe_eq_zero {x : ℝ} (hx0 : 0 < x) (hx3 : x < 3 * π)
    (hcoe : (x : Real.Angle) = 0) : x = 2 * π := by
  by_cases hle : x ≤ π
  · have h1 : (x : Real.Angle).toReal = (0 : Real.Angle).toReal := congrArg Real.Angle.toReal hcoe
    rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [Real.pi_pos], hle⟩,
      Real.Angle.toReal_zero] at h1
    linarith
  · have hgt : π < x := lt_of_not_ge hle
    have h2 : (x : Real.Angle).toReal = x - 2 * π :=
      Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hgt, hx3.le⟩
    have h1 : (x : Real.Angle).toReal = (0 : Real.Angle).toReal := congrArg Real.Angle.toReal hcoe
    rw [h2, Real.Angle.toReal_zero] at h1
    linarith

private lemma arg_pos_and_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    0 < u.arg ∧ u.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le) fun h0 ↦ ?_,
    lt_of_le_of_ne (Complex.arg_le_pi u) fun hpi ↦ ?_⟩
  · exact hu.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  · exact hu.ne' (Complex.arg_eq_pi_iff.mp hpi).2

private lemma neg_arg_pos_and_lt_pi_of_im_neg {u : ℂ} (hu : u.im < 0) :
    0 < -u.arg ∧ -u.arg < π := by
  have hneg : u.arg < 0 := Complex.arg_neg_iff.mpr hu
  have hgt : -π < u.arg := Complex.neg_pi_lt_arg u
  exact ⟨by linarith, by linarith⟩

private lemma sum_central_angles_of_pos_barycentric {a b c p : ℂ}
    (hnoncol : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    {ua ub uc : ℝ} (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hsum : ua + ub + uc = 1)
    (hp : p = ua • a + ub • b + uc • c) :
    ∠ a p b + ∠ b p c + ∠ c p a = 2 * π := by
  have hind : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.mpr hnoncol
  have hab : a ≠ b := hind.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hbc : b ≠ c := hind.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hca : c ≠ a := hind.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hA_ne : Complex.orientation.areaForm (b - a) (c - a) ≠ 0 :=
    (Complex.orientation.areaForm_ne_zero_iff_affineIndependent a b c).mpr hind
  obtain ⟨har0, har1, har2⟩ := areaForm_barycentric_edges hsum hp
  have hp_not_ab : ((p - a) / (b - a)).im ≠ 0 := by
    rw [im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hab.symm), har0]
    exact div_ne_zero (mul_ne_zero huc.ne' hA_ne)
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)).ne'
  have hp_not_bc : ((p - b) / (c - b)).im ≠ 0 := by
    rw [im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hbc.symm), har1]
    exact div_ne_zero (mul_ne_zero hua.ne' hA_ne)
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hbc.symm)).ne'
  have hp_not_ca : ((p - c) / (a - c)).im ≠ 0 := by
    rw [im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hca.symm), har2]
    exact div_ne_zero (mul_ne_zero hub.ne' hA_ne)
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hca.symm)).ne'
  have hap : a - p ≠ 0 := fun h0 ↦ by
    have hp_a : p = a := (sub_eq_zero.mp h0).symm
    simp [hp_a] at hp_not_ab
  have hbp : b - p ≠ 0 := fun h0 ↦ by
    have hp_b : p = b := (sub_eq_zero.mp h0).symm
    simp [hp_b] at hp_not_bc
  have hcp : c - p ≠ 0 := fun h0 ↦ by
    have hp_c : p = c := (sub_eq_zero.mp h0).symm
    simp [hp_c] at hp_not_ca
  let r₁ : ℂ := (b - p) / (a - p)
  let r₂ : ℂ := (c - p) / (b - p)
  let r₃ : ℂ := (a - p) / (c - p)
  have hr₁_ne : r₁ ≠ 0 := div_ne_zero hbp hap
  have hr₂_ne : r₂ ≠ 0 := div_ne_zero hcp hbp
  have hr₃_ne : r₃ ≠ 0 := div_ne_zero hap hcp
  have hr_prod : r₁ * r₂ * r₃ = 1 := by
    dsimp [r₁, r₂, r₃]; field_simp [hap, hbp, hcp]
  have hr_coe : ((r₁.arg : Real.Angle) + r₂.arg + r₃.arg) = 0 := by
    rw [← Complex.arg_mul_coe_angle hr₁_ne hr₂_ne,
      ← Complex.arg_mul_coe_angle (mul_ne_zero hr₁_ne hr₂_ne) hr₃_ne,
      hr_prod, Complex.arg_one, Real.Angle.coe_zero]
  have him₁ : r₁.im =
      (uc * Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (b - a)) /
        Complex.normSq ((p - a) / (b - a)) := by
    dsimp [r₁]
    rw [im_div_sub_eq_im_div_normSq hab hap,
      im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hab.symm), har0]
  have him₂ : r₂.im =
      (ua * Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (c - b)) /
        Complex.normSq ((p - b) / (c - b)) := by
    dsimp [r₂]
    rw [im_div_sub_eq_im_div_normSq hbc hbp,
      im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hbc.symm), har1]
  have him₃ : r₃.im =
      (ub * Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (a - c)) /
        Complex.normSq ((p - c) / (a - c)) := by
    dsimp [r₃]
    rw [im_div_sub_eq_im_div_normSq hca hcp,
      im_div_eq_areaForm_div_normSq (sub_ne_zero.mpr hca.symm), har2]
  have hq₁ : 0 < Complex.normSq (b - a) * Complex.normSq ((p - a) / (b - a)) :=
    mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm))
      (Complex.normSq_pos.mpr (div_ne_zero (fun h ↦ hap (by linear_combination -h))
        (sub_ne_zero.mpr hab.symm)))
  have hq₂ : 0 < Complex.normSq (c - b) * Complex.normSq ((p - b) / (c - b)) :=
    mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr hbc.symm))
      (Complex.normSq_pos.mpr (div_ne_zero (fun h ↦ hbp (by linear_combination -h))
        (sub_ne_zero.mpr hbc.symm)))
  have hq₃ : 0 < Complex.normSq (a - c) * Complex.normSq ((p - c) / (a - c)) :=
    mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr hca.symm))
      (Complex.normSq_pos.mpr (div_ne_zero (fun h ↦ hcp (by linear_combination -h))
        (sub_ne_zero.mpr hca.symm)))
  rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
  · have h1 : r₁.im < 0 := by
      rw [him₁, div_div]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg huc hA_neg) hq₁
    have h2 : r₂.im < 0 := by
      rw [him₂, div_div]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hua hA_neg) hq₂
    have h3 : r₃.im < 0 := by
      rw [him₃, div_div]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hub hA_neg) hq₃
    rw [angle_eq_neg_arg_of_im_neg h1, angle_eq_neg_arg_of_im_neg h2,
      angle_eq_neg_arg_of_im_neg h3]
    obtain ⟨h1a, h1b⟩ := neg_arg_pos_and_lt_pi_of_im_neg h1
    obtain ⟨h2a, h2b⟩ := neg_arg_pos_and_lt_pi_of_im_neg h2
    obtain ⟨h3a, h3b⟩ := neg_arg_pos_and_lt_pi_of_im_neg h3
    refine angle_eq_two_pi_of_coe_eq_zero (by linarith) (by linarith) ?_
    have hcoe_neg : ((-r₁.arg + -r₂.arg + -r₃.arg : ℝ) : Real.Angle) =
        -((r₁.arg : Real.Angle) + r₂.arg + r₃.arg) := by
      simp only [Real.Angle.coe_add, Real.Angle.coe_neg]; abel
    rw [hcoe_neg, hr_coe, neg_zero]
  · have h1 : 0 < r₁.im := by
      rw [him₁, div_div]; exact div_pos (mul_pos huc hA_pos) hq₁
    have h2 : 0 < r₂.im := by
      rw [him₂, div_div]; exact div_pos (mul_pos hua hA_pos) hq₂
    have h3 : 0 < r₃.im := by
      rw [him₃, div_div]; exact div_pos (mul_pos hub hA_pos) hq₃
    rw [angle_eq_arg_of_im_pos h1, angle_eq_arg_of_im_pos h2, angle_eq_arg_of_im_pos h3]
    obtain ⟨h1a, h1b⟩ := arg_pos_and_lt_pi_of_im_pos h1
    obtain ⟨h2a, h2b⟩ := arg_pos_and_lt_pi_of_im_pos h2
    obtain ⟨h3a, h3b⟩ := arg_pos_and_lt_pi_of_im_pos h3
    refine angle_eq_two_pi_of_coe_eq_zero (by linarith) (by linarith) ?_
    simpa only [Real.Angle.coe_add] using hr_coe

private lemma angle_lt_pi_of_im_div_ne_zero {u v x : ℂ} (huv : u ≠ v)
    (hx : ((x - u) / (v - u)).im ≠ 0) : ∠ u x v < π := by
  have hxu : u - x ≠ 0 := fun h0 ↦ by
    have hxu' : x = u := (sub_eq_zero.mp h0).symm
    simp [hxu'] at hx
  have him : ((v - x) / (u - x)).im ≠ 0 := by
    rw [im_div_sub_eq_im_div_normSq huv hxu]
    exact div_ne_zero hx
      (Complex.normSq_pos.mpr (div_ne_zero (fun h ↦ hxu (by linear_combination -h))
        (sub_ne_zero.mpr huv.symm))).ne'
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rw [angle_eq_neg_arg_of_im_neg hneg]
    exact (neg_arg_pos_and_lt_pi_of_im_neg hneg).2
  · rw [angle_eq_arg_of_im_pos hpos]
    exact (arg_pos_and_lt_pi_of_im_pos hpos).2

private lemma angle_pos_of_im_div_ne_zero {u v x : ℂ} (huv : u ≠ v)
    (hx : ((x - u) / (v - u)).im ≠ 0) : 0 < ∠ u x v := by
  have hxu : u - x ≠ 0 := fun h0 ↦ by
    have hxu' : x = u := (sub_eq_zero.mp h0).symm
    simp [hxu'] at hx
  have him : ((v - x) / (u - x)).im ≠ 0 := by
    rw [im_div_sub_eq_im_div_normSq huv hxu]
    exact div_ne_zero hx
      (Complex.normSq_pos.mpr (div_ne_zero (fun h ↦ hxu (by linear_combination -h))
        (sub_ne_zero.mpr huv.symm))).ne'
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rw [angle_eq_neg_arg_of_im_neg hneg]
    exact (neg_arg_pos_and_lt_pi_of_im_neg hneg).1
  · rw [angle_eq_arg_of_im_pos hpos]
    exact (arg_pos_and_lt_pi_of_im_pos hpos).1

private lemma edge_angle_sum_eq_pi_of_same_side {a b c d w : ℂ}
    (hz : Function.Injective ![a, b, c, d])
    (hw_hull : w ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (![a, b, c, d] : Fin 4 → ℂ)))
    (hw_not : w ∉ Set.range (![a, b, c, d] : Fin 4 → ℂ))
    (hw_pos : 0 < ((w - a) / (b - a)).im * ((c - a) / (b - a)).im)
    (hd_pos : 0 < ((w - a) / (b - a)).im * ((d - a) / (b - a)).im) :
    ∠ a w b + ∠ a c b + ∠ a d b = π := by
  have hab : a ≠ b := hz.ne (by decide : (0 : Fin 4) ≠ 1)
  have hw_ne : ((w - a) / (b - a)).im ≠ 0 := left_ne_zero_of_mul hw_pos.ne'
  have hc_ne : ((c - a) / (b - a)).im ≠ 0 := right_ne_zero_of_mul hw_pos.ne'
  have hd_ne : ((d - a) / (b - a)).im ≠ 0 := right_ne_zero_of_mul hd_pos.ne'
  have hrem := angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁ (n := 3) hz hw_hull hw_not
    (i := 0) (k := 1) (by decide) hw_ne (fun j hj ↦ by
      have hj' : j ∈ ({2, 3} : Finset (Fin 4)) := by
        have hset : (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} := by decide
        rwa [hset] at hj
      rcases Finset.mem_insert.mp hj' with rfl | hj''
      · exact hc_ne
      · rw [Finset.mem_singleton.mp hj'']; exact hd_ne)
  have hset : (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} := by decide
  rw [hset, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at hrem
  change ((∠ a w b +
    ((if 0 < ((w - a) / (b - a)).im * ((c - a) / (b - a)).im then (1 : ℝ) else -1) * ∠ a c b +
     (if 0 < ((w - a) / (b - a)).im * ((d - a) / (b - a)).im then (1 : ℝ) else -1) * ∠ a d b) :
      ℝ) : Real.Angle) = (π : Real.Angle) at hrem
  simp only [hw_pos, hd_pos, ↓reduceIte, one_mul, ← add_assoc] at hrem
  have h0 : 0 < ∠ a w b + ∠ a c b + ∠ a d b :=
    add_pos (add_pos (angle_pos_of_im_div_ne_zero hab hw_ne)
      (angle_pos_of_im_div_ne_zero hab hc_ne)) (angle_pos_of_im_div_ne_zero hab hd_ne)
  have h3 : ∠ a w b + ∠ a c b + ∠ a d b < 3 * π := by
    have h1 := angle_lt_pi_of_im_div_ne_zero hab hw_ne
    have h2 := angle_lt_pi_of_im_div_ne_zero hab hc_ne
    have h3' := angle_lt_pi_of_im_div_ne_zero hab hd_ne
    linarith
  exact angle_eq_pi_of_coe_eq_pi h0 h3 hrem

/-- Any set of $4$ distinct points in $\mathbb{C}$ that is not convex independent is
$3$-polynomially convex (`main.tex:467–469`, case $n = 3$). -/
theorem isPolynomiallyConvexDeg₁_of_not_convexIndependent_three {z : Fin 4 → ℂ}
    (hz : Function.Injective z) (hdep : ¬ ConvexIndependent ℝ z) :
    IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (Set.range z) := by
  by_cases hcol : Collinear ℝ (Set.range z)
  · exact isPolynomiallyConvexDeg₁_of_collinear (by omega : 2 ≤ 3) (Set.finite_range z) hcol
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hdep
  push Not at hdep
  obtain ⟨i₀, s, hi₀_mem⟩ := hdep
  let p : Fin 3 → ℂ := z ∘ i₀.succAbove
  let d : ℂ := z i₀
  have hp_inj : Function.Injective p := hz.comp (Fin.succAbove_right_injective)
  have hp_range : Set.range p = z '' ({i₀}ᶜ : Set (Fin 4)) := by
    ext x
    simp only [p, Function.comp_apply, Set.mem_range, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨i₀.succAbove j, Fin.succAbove_ne i₀ j, rfl⟩
    · rintro ⟨k, hki, rfl⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      exact ⟨j, rfl⟩
  have hd_mem_hull : d ∈ convexHull ℝ (Set.range p) := by
    rw [hp_range]
    exact convexHull_mono (Set.image_mono fun _ (hx : _ ∈ s \ {i₀}) ↦ hx.2) hi₀_mem
  have hd_not_range : d ∉ Set.range p := by
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne i₀ j (hz hj)
  have hp_noncol : ¬ Collinear ℝ (Set.range p) := by
    intro hp_col
    have hrange_z : Set.range z = insert d (Set.range p) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, d, p, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hki : k = i₀
        · left; rw [hki]
        · right; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨i₀, rfl⟩
        · exact ⟨i₀.succAbove j, rfl⟩
    have hdir : vectorSpan ℝ (Set.range z) = vectorSpan ℝ (Set.range p) := by
      rw [← direction_affineSpan ℝ (Set.range z), ← direction_affineSpan ℝ (Set.range p),
        hrange_z, affineSpan_insert_eq_affineSpan ℝ (convexHull_subset_affineSpan _ hd_mem_hull)]
    rw [collinear_iff_rank_le_one, hdir, ← collinear_iff_rank_le_one] at hcol
    exact hcol hp_col
  have hp_set : Set.range p = {p 0, p 1, p 2} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [convexHull_range_eq_exists_affineCombination] at hd_mem_hull
  obtain ⟨sd, wd, hwd_nn, hwd_sum, hwd_eq⟩ := hd_mem_hull
  let t : Fin 3 → ℝ := fun j ↦ if j ∈ sd then wd j else 0
  have ht_nn : ∀ j : Fin 3, 0 ≤ t j := fun j ↦ by
    dsimp [t]; split_ifs with h
    · exact hwd_nn j h
    · exact le_rfl
  have ht_sum : t 0 + t 1 + t 2 = 1 := by
    have hs : ∑ j : Fin 3, t j = ∑ j ∈ sd, wd j := by
      dsimp [t]; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j hj ↦ rfl
    rw [Fin.sum_univ_three] at hs
    linarith
  have hd_comb : d = t 0 • p 0 + t 1 • p 1 + t 2 • p 2 := by
    rw [← hwd_eq, Finset.affineCombination_eq_linear_combination _ _ _ hwd_sum]
    have hite : ∀ j : Fin 3, t j • p j = if j ∈ sd then wd j • p j else 0 := fun j ↦ by
      dsimp [t]; split_ifs <;> simp
    have hs : ∑ j : Fin 3, t j • p j = ∑ j ∈ sd, wd j • p j := by
      simp_rw [hite]; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j hj ↦ rfl
    rw [Fin.sum_univ_three] at hs
    exact hs.symm
  intro w hw_hull
  by_contra hw_not
  have hlag := (mem_polyHullDeg₁_range_iff_lagrange_pos hz hw_not).mp hw_hull
  let L : Fin 4 → ℝ := fun k ↦ (lagrangeEval z w k).re
  have hL_pos : ∀ k : Fin 4, 0 < L k := fun k ↦ (hlag k).2
  have hL_sum : ∑ k : Fin 4, L k = 1 := by
    have := congrArg Complex.re (sum_lagrangeEval_eq_one hz w)
    simpa [L] using this
  have hw_comb : w = ∑ k : Fin 4, L k • z k := by
    have hpoly : Polynomial.X =
        Lagrange.interpolate Finset.univ z (fun k : Fin 4 ↦ z k) := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hz.injOn ?_
        (Lagrange.degree_interpolate_lt _ hz.injOn) (fun k hk ↦ ?_)
      · rw [Polynomial.degree_X]; decide
      · rw [Polynomial.eval_X, Lagrange.eval_interpolate_at_node _ hz.injOn hk]
    have hev := congrArg (Polynomial.eval w) hpoly
    simp only [Polynomial.eval_X, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : lagrangeEval z w k = (L k : ℂ) := Complex.ext rfl (hlag k).1
    rw [Complex.real_smul, ← hk_eq, mul_comm]; rfl
  rw [Fin.sum_univ_succAbove _ i₀, Fin.sum_univ_three] at hw_comb hL_sum
  change w = L i₀ • d + (L (i₀.succAbove 0) • p 0 + L (i₀.succAbove 1) • p 1 +
    L (i₀.succAbove 2) • p 2) at hw_comb
  let μ : Fin 3 → ℝ := fun j ↦ L (i₀.succAbove j) + L i₀ * t j
  have hμ_pos : ∀ j : Fin 3, 0 < μ j := fun j ↦ by
    dsimp [μ]; exact add_pos_of_pos_of_nonneg (hL_pos _) (mul_nonneg (hL_pos _).le (ht_nn j))
  have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
    dsimp [μ]
    calc (L (i₀.succAbove 0) + L i₀ * t 0) + (L (i₀.succAbove 1) + L i₀ * t 1) +
          (L (i₀.succAbove 2) + L i₀ * t 2)
        = (L i₀) * (t 0 + t 1 + t 2) +
            (L (i₀.succAbove 0) + L (i₀.succAbove 1) + L (i₀.succAbove 2)) := by ring
      _ = 1 := by rw [ht_sum, mul_one]; exact hL_sum
  have hw_tri : w = μ 0 • p 0 + μ 1 • p 1 + μ 2 • p 2 := by
    rw [hw_comb, hd_comb]
    simp only [μ, add_smul, smul_add, mul_smul]
    abel
  have hz_perm : ∀ {u v r : ℂ} (hur : u ∈ Set.range p) (hvr : v ∈ Set.range p)
      (hrr : r ∈ Set.range p) (huv : u ≠ v) (hur' : u ≠ r) (hvr' : v ≠ r),
      Set.range (![u, v, r, d] : Fin 4 → ℂ) = Set.range z ∧
      Function.Injective (![u, v, r, d] : Fin 4 → ℂ) := by
    intro u v r hur hvr hrr huv hur' hvr'
    have hset_p : ({u, v, r} : Set ℂ) = Set.range p := by
      have hsub : ({u, v, r} : Set ℂ) ⊆ Set.range p := by
        intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hcard_p : (Set.range p).ncard = 3 := by
        rw [Set.ncard_range_of_injective hp_inj, Nat.card_fin]
      have hcard_uvr : ({u, v, r} : Set ℂ).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [huv, hur']),
          Set.ncard_insert_of_notMem (by simp [hvr']), Set.ncard_singleton]
      exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_range p)
    have hrange_eq : Set.range (![u, v, r, d] : Fin 4 → ℂ) = Set.range z := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · obtain ⟨j, hj⟩ := hur; exact ⟨i₀.succAbove j, hj⟩
        · obtain ⟨j, hj⟩ := hvr; exact ⟨i₀.succAbove j, hj⟩
        · obtain ⟨j, hj⟩ := hrr; exact ⟨i₀.succAbove j, hj⟩
        · exact ⟨i₀, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k = i₀
        · exact ⟨3, by simp [hk, d]⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          have hmem : p j ∈ ({u, v, r} : Set ℂ) := by rw [hset_p]; exact Set.mem_range_self j
          rcases hmem with h | h | h
          · exact ⟨0, h.symm⟩
          · exact ⟨1, h.symm⟩
          · rw [Set.mem_singleton_iff] at h; exact ⟨2, h.symm⟩
    have hd_u : d ≠ u := fun h ↦ hd_not_range (h ▸ hur)
    have hd_v : d ≠ v := fun h ↦ hd_not_range (h ▸ hvr)
    have hd_r : d ≠ r := fun h ↦ hd_not_range (h ▸ hrr)
    have hinj : Function.Injective (![u, v, r, d] : Fin 4 → ℂ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact huv hij
      · exfalso; exact hur' hij
      · exfalso; exact hd_u hij.symm
      · exfalso; exact huv.symm hij
      · rfl
      · exfalso; exact hvr' hij
      · exfalso; exact hd_v hij.symm
      · exfalso; exact hur'.symm hij
      · exfalso; exact hvr'.symm hij
      · rfl
      · exfalso; exact hd_r hij.symm
      · exfalso; exact hd_u hij
      · exfalso; exact hd_v hij
      · exfalso; exact hd_r hij
      · rfl
    exact ⟨hrange_eq, hinj⟩
  by_cases ht2 : t 2 = 0
  · have ht0_pos : 0 < t 0 := by
      refine lt_of_le_of_ne (ht_nn 0) fun h0 ↦ hd_not_range ⟨1, ?_⟩
      rw [hd_comb, ← h0, ht2, zero_smul, zero_smul, zero_add, add_zero,
        show t 1 = 1 by linarith, one_smul]
    have ht1_pos : 0 < t 1 := by
      refine lt_of_le_of_ne (ht_nn 1) fun h1 ↦ hd_not_range ⟨0, ?_⟩
      rw [hd_comb, ← h1, ht2, zero_smul, zero_smul, add_zero, add_zero,
        show t 0 = 1 by linarith, one_smul]
    obtain ⟨hrange_eq, hinj⟩ := hz_perm ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
      (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
    refine false_of_boundary_edge (w := w) hinj (hp_set ▸ hp_noncol) ?_
      (t 0) (t 1) (μ 0) (μ 1) (μ 2) ht0_pos ht1_pos (by linarith) ?_ (hμ_pos 2) hμ_sum hw_tri
    · rw [hrange_eq]; exact ⟨hw_hull, hw_not⟩
    · rw [hd_comb, ht2, zero_smul, add_zero]
  by_cases ht1 : t 1 = 0
  · have ht0_pos : 0 < t 0 := by
      refine lt_of_le_of_ne (ht_nn 0) fun h0 ↦ hd_not_range ⟨2, ?_⟩
      rw [hd_comb, ← h0, ht1, zero_smul, zero_smul, zero_add, zero_add,
        show t 2 = 1 by linarith, one_smul]
    have ht2_pos : 0 < t 2 := lt_of_le_of_ne (ht_nn 2) (Ne.symm ht2)
    obtain ⟨hrange_eq, hinj⟩ := hz_perm ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨1, rfl⟩
      (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
    have hnoncol' : ¬ Collinear ℝ ({p 0, p 2, p 1} : Set ℂ) := by
      have : ({p 0, p 2, p 1} : Set ℂ) = Set.range p := by
        rw [hp_set]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [this]
    refine false_of_boundary_edge (w := w) hinj hnoncol' ?_
      (t 0) (t 2) (μ 0) (μ 2) (μ 1) ht0_pos ht2_pos (by linarith) ?_ (hμ_pos 1)
      (by linarith) (by rw [hw_tri]; abel)
    · rw [hrange_eq]; exact ⟨hw_hull, hw_not⟩
    · rw [hd_comb, ht1, zero_smul, add_zero]
  by_cases ht0 : t 0 = 0
  · have ht1_pos : 0 < t 1 := lt_of_le_of_ne (ht_nn 1) (Ne.symm ht1)
    have ht2_pos : 0 < t 2 := lt_of_le_of_ne (ht_nn 2) (Ne.symm ht2)
    obtain ⟨hrange_eq, hinj⟩ := hz_perm ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩
      (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
    have hnoncol' : ¬ Collinear ℝ ({p 1, p 2, p 0} : Set ℂ) := by
      have : ({p 1, p 2, p 0} : Set ℂ) = Set.range p := by
        rw [hp_set]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [this]
    refine false_of_boundary_edge (w := w) hinj hnoncol' ?_
      (t 1) (t 2) (μ 1) (μ 2) (μ 0) ht1_pos ht2_pos (by linarith) ?_ (hμ_pos 0)
      (by linarith) (by rw [hw_tri]; abel)
    · rw [hrange_eq]; exact ⟨hw_hull, hw_not⟩
    · rw [hd_comb, ht0, zero_smul, zero_add]
  have ht0_pos : 0 < t 0 := lt_of_le_of_ne (ht_nn 0) (Ne.symm ht0)
  have ht1_pos : 0 < t 1 := lt_of_le_of_ne (ht_nn 1) (Ne.symm ht1)
  have ht2_pos : 0 < t 2 := lt_of_le_of_ne (ht_nn 2) (Ne.symm ht2)
  let a := p 0
  let b := p 1
  let c := p 2
  have hnoncol_abc : ¬ Collinear ℝ ({a, b, c} : Set ℂ) := by rwa [hp_set] at hp_noncol
  have hw_sum2pi : ∠ a w b + ∠ b w c + ∠ c w a = 2 * π :=
    sum_central_angles_of_pos_barycentric hnoncol_abc (hμ_pos 0) (hμ_pos 1) (hμ_pos 2)
      hμ_sum hw_tri
  have hd_sum2pi : ∠ a d b + ∠ b d c + ∠ c d a = 2 * π :=
    sum_central_angles_of_pos_barycentric hnoncol_abc ht0_pos ht1_pos ht2_pos
      ht_sum hd_comb
  have htri_sum : ∠ a c b + ∠ b a c + ∠ c b a = π := by
    have h1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c
      (hp_inj.ne (by decide : (1 : Fin 3) ≠ 0))
    linarith [EuclideanGeometry.angle_comm a b c, EuclideanGeometry.angle_comm b c a,
      EuclideanGeometry.angle_comm c a b]
  have hind_abc : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.mpr hnoncol_abc
  have hA_ne : Complex.orientation.areaForm (b - a) (c - a) ≠ 0 :=
    (Complex.orientation.areaForm_ne_zero_iff_affineIndependent a b c).mpr hind_abc
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (hp_inj.ne (by decide : (1 : Fin 3) ≠ 0))
  have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr (hp_inj.ne (by decide : (2 : Fin 3) ≠ 1))
  have hac_ne : a - c ≠ 0 := sub_ne_zero.mpr (hp_inj.ne (by decide : (0 : Fin 3) ≠ 2))
  obtain ⟨haw, hbw, hcw⟩ := areaForm_barycentric_edges hμ_sum hw_tri
  obtain ⟨had, hbd, hcd⟩ := areaForm_barycentric_edges ht_sum hd_comb
  have ha_bc : Complex.orientation.areaForm (c - b) (a - b) =
      Complex.orientation.areaForm (b - a) (c - a) := by
    rw [Complex.areaForm, Complex.areaForm, starRingEnd_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have ha_ca : Complex.orientation.areaForm (a - c) (b - c) =
      Complex.orientation.areaForm (b - a) (c - a) := by
    rw [Complex.areaForm, Complex.areaForm, starRingEnd_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq_ab : 0 < (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (b - a)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hA_ne (Complex.normSq_pos.mpr hba_ne).ne')
  have hsq_bc : 0 < (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (c - b)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hA_ne (Complex.normSq_pos.mpr hcb_ne).ne')
  have hsq_ca : 0 < (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (a - c)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hA_ne (Complex.normSq_pos.mpr hac_ne).ne')
  obtain ⟨hr_ab, hinj_ab⟩ := hz_perm ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
    (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
  have he_ab : ∠ a w b + ∠ a c b + ∠ a d b = π := by
    refine edge_angle_sum_eq_pi_of_same_side hinj_ab (hr_ab ▸ hw_hull) (hr_ab ▸ hw_not) ?_ ?_
    · rw [im_div_eq_areaForm_div_normSq hba_ne, im_div_eq_areaForm_div_normSq hba_ne, haw]
      calc 0 < μ 2 * (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (b - a)) ^ 2 :=
            mul_pos (hμ_pos 2) hsq_ab
        _ = _ := by ring
    · rw [im_div_eq_areaForm_div_normSq hba_ne, im_div_eq_areaForm_div_normSq hba_ne, haw, had]
      calc 0 < μ 2 * t 2 *
              (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (b - a)) ^ 2 :=
            mul_pos (mul_pos (hμ_pos 2) ht2_pos) hsq_ab
        _ = _ := by ring
  obtain ⟨hr_bc, hinj_bc⟩ := hz_perm ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩
    (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
  have he_bc : ∠ b w c + ∠ b a c + ∠ b d c = π := by
    refine edge_angle_sum_eq_pi_of_same_side hinj_bc (hr_bc ▸ hw_hull) (hr_bc ▸ hw_not) ?_ ?_
    · rw [im_div_eq_areaForm_div_normSq hcb_ne, im_div_eq_areaForm_div_normSq hcb_ne, hbw, ha_bc]
      calc 0 < μ 0 * (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (c - b)) ^ 2 :=
            mul_pos (hμ_pos 0) hsq_bc
        _ = _ := by ring
    · rw [im_div_eq_areaForm_div_normSq hcb_ne, im_div_eq_areaForm_div_normSq hcb_ne, hbw, hbd]
      calc 0 < μ 0 * t 0 *
              (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (c - b)) ^ 2 :=
            mul_pos (mul_pos (hμ_pos 0) ht0_pos) hsq_bc
        _ = _ := by ring
  obtain ⟨hr_ca, hinj_ca⟩ := hz_perm ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩
    (hp_inj.ne (by decide)) (hp_inj.ne (by decide)) (hp_inj.ne (by decide))
  have he_ca : ∠ c w a + ∠ c b a + ∠ c d a = π := by
    refine edge_angle_sum_eq_pi_of_same_side hinj_ca (hr_ca ▸ hw_hull) (hr_ca ▸ hw_not) ?_ ?_
    · rw [im_div_eq_areaForm_div_normSq hac_ne, im_div_eq_areaForm_div_normSq hac_ne, hcw, ha_ca]
      calc 0 < μ 1 * (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (a - c)) ^ 2 :=
            mul_pos (hμ_pos 1) hsq_ca
        _ = _ := by ring
    · rw [im_div_eq_areaForm_div_normSq hac_ne, im_div_eq_areaForm_div_normSq hac_ne, hcw, hcd]
      calc 0 < μ 1 * t 1 *
              (Complex.orientation.areaForm (b - a) (c - a) / Complex.normSq (a - c)) ^ 2 :=
            mul_pos (mul_pos (hμ_pos 1) ht1_pos) hsq_ca
        _ = _ := by ring
  linarith [Real.pi_pos]

/-! ### Section 3.7: Erratum 2 — Explicit `n = 4` Counterexample -/

/-- Scale parameter $s = (3\sqrt{3})^{-1}$ for the $5$-point counterexample to `main.tex:467–469`.
-/
@[expose] noncomputable def erratum2Scale : ℝ := 1 / (3 * Real.sqrt 3)

theorem erratum2Scale_def : erratum2Scale = 1 / (3 * Real.sqrt 3) := rfl

theorem erratum2Scale_pos : 0 < erratum2Scale := by
  rw [erratum2Scale_def]; positivity

theorem erratum2Scale_sq : erratum2Scale ^ 2 = 1 / 27 := by
  rw [erratum2Scale_def, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Explicit $5$-point configuration in $\mathbb{C}$ ($n = 4$) disproving the convex-dependence
proposition at `main.tex:467–469`:
$$z = (1,\ i s,\ -i s,\ -5/3 + 4 i s,\ -5/3 - 4 i s), \qquad s = \frac{1}{3\sqrt{3}}.$$ -/
@[expose] noncomputable def erratum2Points : Fin 5 → ℂ :=
  ![1, (erratum2Scale : ℂ) * I, -(erratum2Scale : ℂ) * I,
    -5 / 3 + 4 * (erratum2Scale : ℂ) * I, -5 / 3 - 4 * (erratum2Scale : ℂ) * I]

theorem erratum2Points_def :
    erratum2Points =
      ![1, (erratum2Scale : ℂ) * I, -(erratum2Scale : ℂ) * I,
        -5 / 3 + 4 * (erratum2Scale : ℂ) * I, -5 / 3 - 4 * (erratum2Scale : ℂ) * I] :=
  rfl

@[simp, grind =]
theorem erratum2Points_apply (i : Fin 5) :
    erratum2Points i =
      ![1, (erratum2Scale : ℂ) * I, -(erratum2Scale : ℂ) * I,
        -5 / 3 + 4 * (erratum2Scale : ℂ) * I, -5 / 3 - 4 * (erratum2Scale : ℂ) * I] i :=
  rfl

private lemma erratum2Points_re_im (i : Fin 5) :
    (erratum2Points i).re = ![1, 0, 0, -5 / 3, -5 / 3] i ∧
    (erratum2Points i).im =
      ![0, erratum2Scale, -erratum2Scale, 4 * erratum2Scale, -4 * erratum2Scale] i := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [erratum2Points_apply]

/-- The five points of `erratum2Points` are pairwise distinct. -/
theorem erratum2Points_injective : Function.Injective erratum2Points := by
  have hs_pos : 0 < erratum2Scale := erratum2Scale_pos
  intro i j hij
  have hre := congrArg Complex.re hij
  have him := congrArg Complex.im hij
  rw [(erratum2Points_re_im i).1, (erratum2Points_re_im j).1] at hre
  rw [(erratum2Points_re_im i).2, (erratum2Points_re_im j).2] at him
  fin_cases i <;> fin_cases j <;> dsimp at hre him
  all_goals first | rfl | (exfalso; linarith)

/-- The configuration `erratum2Points` is not convex independent:
$z_1 = \frac{5}{8} z_0 + \frac{5}{16} z_3 + \frac{1}{16} z_4$. -/
theorem not_convexIndependent_erratum2Points : ¬ ConvexIndependent ℝ erratum2Points := by
  intro hci
  rw [convexIndependent_iff_finset] at hci
  have hw_mem : erratum2Points 1 ∈
      convexHull ℝ (({0, 3, 4} : Finset (Fin 5)).image erratum2Points : Set ℂ) := by
    have heq : erratum2Points 1 =
        (5 / 8 : ℝ) • erratum2Points 0 + (5 / 16 : ℝ) • erratum2Points 3 +
          (1 / 16 : ℝ) • erratum2Points 4 := by
      apply Complex.ext <;>
        simp [erratum2Points_apply, Complex.real_smul] <;> ring
    let w : Fin 5 → ℝ := ![5 / 8, 0, 0, 5 / 16, 1 / 16]
    have hcm : ({0, 3, 4} : Finset (Fin 5)).centerMass w erratum2Points ∈
        convexHull ℝ (({0, 3, 4} : Finset (Fin 5)).image erratum2Points : Set ℂ) := by
      refine Finset.centerMass_mem_convexHull _ ?_ ?_ fun i hi ↦ by
        rw [Finset.coe_image]
        exact Set.mem_image_of_mem _ hi
      · intro i hi
        fin_cases i <;> simp [w] <;> norm_num
      · simp [w]; norm_num
    have hcm_eq : ({0, 3, 4} : Finset (Fin 5)).centerMass w erratum2Points = erratum2Points 1 := by
      have h0_not : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) := by decide
      have h34 : (3 : Fin 5) ≠ 4 := by decide
      rw [Finset.centerMass, Finset.sum_insert h0_not, Finset.sum_pair h34,
        Finset.sum_insert h0_not, Finset.sum_pair h34]
      have hwsum : w 0 + (w 3 + w 4) = 1 := by simp [w]; norm_num
      rw [hwsum, inv_one, one_smul, heq]
      simp [w, add_assoc]
    rwa [← hcm_eq]
  have h1_mem := hci {0, 3, 4} 1 hw_mem
  revert h1_mem; decide

/-- $0$ is not one of the five points of `erratum2Points`. -/
theorem zero_notMem_range_erratum2Points : (0 : ℂ) ∉ Set.range erratum2Points := by
  rintro ⟨i, hi⟩
  have hre := congrArg Complex.re hi
  have him := congrArg Complex.im hi
  have hs := erratum2Scale_pos
  fin_cases i <;>
    simp [erratum2Points_apply, Complex.mul_re, Complex.mul_im] at hre him <;>
    linarith

private lemma lagrangeEval_five_formula (z : Fin 5 → ℂ) (w : ℂ) (i : Fin 5) :
    lagrangeEval z w i =
      (∏ j ∈ Finset.univ.erase i, (w - z j)) / (∏ j ∈ Finset.univ.erase i, (z i - z j)) := by
  rw [lagrangeEval_apply, Lagrange.basis, Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]

/-- Exact rational Lagrange basis evaluations at $w = 0$ for `erratum2Points`:
$(L_0(0), L_1(0), L_2(0), L_3(0), L_4(0)) = (1/64, 39/80, 39/80, 3/640, 3/640)$. -/
theorem lagrangeEval_erratum2Points_zero (i : Fin 5) :
    lagrangeEval erratum2Points 0 i =
      (![(1 / 64 : ℝ), 39 / 80, 39 / 80, 3 / 640, 3 / 640] i : ℂ) := by
  have hs2 : erratum2Scale ^ 2 = 1 / 27 := erratum2Scale_sq
  have hs3 : erratum2Scale ^ 3 = erratum2Scale / 27 := by rw [pow_succ, hs2]; ring
  have hs4 : erratum2Scale ^ 4 = 1 / 729 := by
    rw [show erratum2Scale ^ 4 = (erratum2Scale ^ 2) ^ 2 by ring, hs2]; norm_num
  have hden_ne : ∀ k : Fin 5,
      ∏ j ∈ Finset.univ.erase k, (erratum2Points k - erratum2Points j) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (erratum2Points_injective.ne (Finset.mem_erase.mp hj).1.symm)
  have hcheck : ∀ (k : Fin 5) (r : ℝ),
      (∏ j ∈ Finset.univ.erase k, ((0 : ℂ) - erratum2Points j)) =
        (r : ℂ) * ∏ j ∈ Finset.univ.erase k, (erratum2Points k - erratum2Points j) →
      lagrangeEval erratum2Points 0 k = (r : ℂ) := by
    intro k r hr
    rw [lagrangeEval_five_formula, hr, mul_div_cancel_right₀ _ (hden_ne k)]
  fin_cases i
  · refine hcheck 0 (1 / 64) ?_
    have he : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
    rw [he, Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)]
    apply Complex.ext
    · simp [erratum2Points_apply]; ring_nf; simp only [hs2, hs4]; ring
    · simp [erratum2Points_apply]; ring
  · refine hcheck 1 (39 / 80) ?_
    have he : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
    rw [he, Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)]
    apply Complex.ext <;> simp [erratum2Points_apply] <;>
      ring_nf <;> simp only [hs2, hs3, hs4] <;> ring
  · refine hcheck 2 (39 / 80) ?_
    have he : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
    rw [he, Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 3, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)]
    apply Complex.ext <;> simp [erratum2Points_apply] <;>
      ring_nf <;> simp only [hs2, hs3, hs4] <;> ring
  · refine hcheck 3 (3 / 640) ?_
    have he : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
    rw [he, Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 4} : Finset (Fin 5))),
      Finset.prod_pair (by decide : (2 : Fin 5) ≠ 4)]
    apply Complex.ext <;> simp [erratum2Points_apply] <;>
      ring_nf <;> simp only [hs2, hs3, hs4] <;> ring
  · refine hcheck 4 (3 / 640) ?_
    have he : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
    rw [he, Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
      Finset.prod_pair (by decide : (2 : Fin 5) ≠ 3)]
    apply Complex.ext <;> simp [erratum2Points_apply] <;>
      ring_nf <;> simp only [hs2, hs3, hs4] <;> ring

/-- The origin $0$ belongs to the $4$-polynomial hull of `Set.range erratum2Points`. -/
theorem zero_mem_polyHullDeg₁_erratum2Points :
    (0 : ℂ) ∈ polyHullDeg₁ (4 : ℕ∞) (Set.range erratum2Points) := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl,
    mem_polyHullDeg₁_range_iff_lagrange_pos erratum2Points_injective
      zero_notMem_range_erratum2Points]
  intro i
  rw [lagrangeEval_erratum2Points_zero i, Complex.ofReal_im, Complex.ofReal_re]
  fin_cases i <;> norm_num

/-- **Erratum 2 counterexample** (`main.tex:467–469`, `arXiv:2403.14529v1`): `erratum2Points`
provides $5$ pairwise distinct points in $\mathbb{C}$ that are not convex independent, yet fail to
be $4$-polynomially convex ($0 \in \mathcal{P}_4(K) \setminus K$). -/
theorem not_isPolynomiallyConvexDeg₁_erratum2Points :
    Function.Injective erratum2Points ∧
    ¬ ConvexIndependent ℝ erratum2Points ∧
    (0 : ℂ) ∈ polyHullDeg₁ (4 : ℕ∞) (Set.range erratum2Points) \ Set.range erratum2Points ∧
    ¬ IsPolynomiallyConvexDeg₁ (4 : ℕ∞) (Set.range erratum2Points) := by
  refine ⟨erratum2Points_injective, not_convexIndependent_erratum2Points,
    ⟨zero_mem_polyHullDeg₁_erratum2Points, zero_notMem_range_erratum2Points⟩, ?_⟩
  intro hconv
  exact zero_notMem_range_erratum2Points (hconv zero_mem_polyHullDeg₁_erratum2Points)

/-- **Universal refutation of the convex-dependence proposition** (`main.tex:467–469`,
`arXiv:2403.14529v1`): it is false that every $(n + 1)$-point distinct non-convex-independent
configuration in $\mathbb{C}$ is $n$-polynomially convex, failing already at $n = 4$. -/
theorem refute_convexDependent_proposition :
    ¬ ∀ (n : ℕ) (_hn : 1 ≤ n) (z : Fin (n + 1) → ℂ)
        (_hz : Function.Injective z) (_hdep : ¬ ConvexIndependent ℝ z),
      IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range z) := by
  intro h
  obtain ⟨hinj, hdep, _, hnconv⟩ := not_isPolynomiallyConvexDeg₁_erratum2Points
  exact hnconv (h 4 (by decide) erratum2Points hinj hdep)

private lemma pi_div_two_lt_angle_of_inner_neg {a p b : ℂ}
    (h : inner ℝ (a - p) (b - p) < 0) : π / 2 < ∠ a p b := by
  have hap : a - p ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at h
    exact lt_irrefl 0 h
  have hbp : b - p ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at h
    exact lt_irrefl 0 h
  have hden : 0 < ‖a - p‖ * ‖b - p‖ := mul_pos (norm_pos_iff.mpr hap) (norm_pos_iff.mpr hbp)
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    Real.pi_div_two_lt_arccos]
  exact div_neg_of_neg_of_pos h hden

private lemma angle_eq_three_pi_of_coe_eq_pi {x : ℝ} (hx_gt : 3 * π / 2 < x) (hx_lt : x < 4 * π)
    (hcoe : (x : Real.Angle) = (π : Real.Angle)) : x = 3 * π := by
  by_cases hle : x ≤ 3 * π
  · have hmem : x - 2 * π ∈ Set.Ioc (-π) π := ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcoe2 : ((x - 2 * π : ℝ) : Real.Angle) = (π : Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero, hcoe]
    have h1 : ((x - 2 * π : ℝ) : Real.Angle).toReal = (π : Real.Angle).toReal :=
      congrArg Real.Angle.toReal hcoe2
    rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem, Real.Angle.toReal_pi] at h1
    linarith
  · exfalso
    have hgt : 3 * π < x := lt_of_not_ge hle
    have hmem : x - 4 * π ∈ Set.Ioc (-π) π := ⟨by linarith, by linarith⟩
    have h4pi : ((4 * π : ℝ) : Real.Angle) = 0 := by
      rw [show (4 * π : ℝ) = 2 * π + 2 * π by ring, Real.Angle.coe_add,
        Real.Angle.coe_two_pi, add_zero]
    have hcoe4 : ((x - 4 * π : ℝ) : Real.Angle) = (π : Real.Angle) := by
      rw [Real.Angle.coe_sub, h4pi, sub_zero, hcoe]
    have h1 : ((x - 4 * π : ℝ) : Real.Angle).toReal = (π : Real.Angle).toReal :=
      congrArg Real.Angle.toReal hcoe4
    rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem, Real.Angle.toReal_pi] at h1
    linarith [Real.pi_pos]

/-- Explicit Remark 10 edge counterexample on `erratum2Points` (`main.tex:446–455`,
`arXiv:2403.14529v1`): taking $w = 0$ and the chord $z_0 z_3$, all half-plane non-collinearity
hypotheses hold (with all $\epsilon_j = +1$), yet the literal $\mathbb{R}$-valued signed angle sum
equals $3\pi \neq \pi$. -/
theorem erratum_remark10_edge_angle_sum_ne_pi :
    Function.Injective erratum2Points ∧
    (0 : ℂ) ∈ polyHullDeg₁ (4 : ℕ∞) (Set.range erratum2Points) \ Set.range erratum2Points ∧
    (0 : Fin 5) ≠ 3 ∧
    ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im ≠ 0 ∧
    (∀ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
      ((erratum2Points j - erratum2Points 0) /
        (erratum2Points 3 - erratum2Points 0)).im ≠ 0) ∧
    (∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
      ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
        (if 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
              ((erratum2Points j - erratum2Points 0) /
                (erratum2Points 3 - erratum2Points 0)).im
          then (1 : ℝ) else -1) *
          ∠ (erratum2Points 0) (erratum2Points j) (erratum2Points 3) = 3 * π) ∧
    (∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
      ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
        (if 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
              ((erratum2Points j - erratum2Points 0) /
                (erratum2Points 3 - erratum2Points 0)).im
          then (1 : ℝ) else -1) *
          ∠ (erratum2Points 0) (erratum2Points j) (erratum2Points 3) ≠ π) := by
  have hs_pos : 0 < erratum2Scale := erratum2Scale_pos
  have hs2 : erratum2Scale ^ 2 = 1 / 27 := erratum2Scale_sq
  have hz03 : erratum2Points 0 ≠ erratum2Points 3 := erratum2Points_injective.ne (by decide)
  have hz30_ne : erratum2Points 3 - erratum2Points 0 ≠ 0 := sub_ne_zero.mpr hz03.symm
  have hnsq_pos : 0 < Complex.normSq (erratum2Points 3 - erratum2Points 0) :=
    Complex.normSq_pos.mpr hz30_ne
  have him_area : ∀ p : ℂ,
      ((p - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im =
        Complex.orientation.areaForm (erratum2Points 3 - erratum2Points 0)
          (p - erratum2Points 0) / Complex.normSq (erratum2Points 3 - erratum2Points 0) :=
    fun _ ↦ im_div_eq_areaForm_div_normSq hz30_ne
  have harea_val : ∀ p : ℂ,
      Complex.orientation.areaForm (erratum2Points 3 - erratum2Points 0)
        (p - erratum2Points 0) =
        (-8 / 3 : ℝ) * p.im - 4 * erratum2Scale * (p.re - 1) := by
    intro p
    rw [Complex.areaForm, starRingEnd_apply]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    rw [(erratum2Points_re_im 3).1, (erratum2Points_re_im 3).2,
      (erratum2Points_re_im 0).1, (erratum2Points_re_im 0).2]
    dsimp
    ring
  have hw_pos : 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im := by
    rw [him_area, harea_val]
    refine div_pos ?_ hnsq_pos
    simp only [Complex.zero_im, Complex.zero_re]
    linarith
  have h1_pos :
      0 < ((erratum2Points 1 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im := by
    rw [him_area, harea_val, (erratum2Points_re_im 1).1, (erratum2Points_re_im 1).2]
    refine div_pos ?_ hnsq_pos
    dsimp
    linarith
  have h2_pos :
      0 < ((erratum2Points 2 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im := by
    rw [him_area, harea_val, (erratum2Points_re_im 2).1, (erratum2Points_re_im 2).2]
    refine div_pos ?_ hnsq_pos
    dsimp
    linarith
  have h4_pos :
      0 < ((erratum2Points 4 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im := by
    rw [him_area, harea_val, (erratum2Points_re_im 4).1, (erratum2Points_re_im 4).2]
    refine div_pos ?_ hnsq_pos
    dsimp
    linarith
  have hw_ne : ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im ≠ 0 :=
    hw_pos.ne'
  have hz_side : ∀ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
      ((erratum2Points j - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im ≠ 0 := by
    intro j hj
    have hj' : j ∈ ({1, 2, 4} : Finset (Fin 5)) := by
      have hset : (Finset.univ.erase (0 : Fin 5)).erase 3 = {1, 2, 4} := by decide
      rwa [hset] at hj
    rcases Finset.mem_insert.mp hj' with rfl | hj''
    · exact h1_pos.ne'
    · rcases Finset.mem_insert.mp hj'' with rfl | hj'''
      · exact h2_pos.ne'
      · rw [Finset.mem_singleton.mp hj''']
        exact h4_pos.ne'
  have hmod := angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁ (n := 4) erratum2Points_injective
    zero_mem_polyHullDeg₁_erratum2Points zero_notMem_range_erratum2Points
    (i := 0) (k := 3) (by decide) hw_ne hz_side
  have hset : (Finset.univ.erase (0 : Fin 5)).erase 3 = {1, 2, 4} := by decide
  have hsum_eq :
      ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
        ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
          (if 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
                ((erratum2Points j - erratum2Points 0) /
                  (erratum2Points 3 - erratum2Points 0)).im
            then (1 : ℝ) else -1) *
            ∠ (erratum2Points 0) (erratum2Points j) (erratum2Points 3) =
        ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
          (∠ (erratum2Points 0) (erratum2Points 1) (erratum2Points 3) +
            (∠ (erratum2Points 0) (erratum2Points 2) (erratum2Points 3) +
              ∠ (erratum2Points 0) (erratum2Points 4) (erratum2Points 3))) := by
    rw [hset, Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 4} : Finset (Fin 5))),
      Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4)]
    have hp1 : 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
        ((erratum2Points 1 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im :=
      mul_pos hw_pos h1_pos
    have hp2 : 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
        ((erratum2Points 2 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im :=
      mul_pos hw_pos h2_pos
    have hp4 : 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
        ((erratum2Points 4 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im :=
      mul_pos hw_pos h4_pos
    simp only [hp1, hp2, hp4, ↓reduceIte, one_mul]
  have hw_gt : π / 2 < ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) := by
    refine pi_div_two_lt_angle_of_inner_neg ?_
    rw [Complex.inner, starRingEnd_apply]
    simp [erratum2Points_apply]
    norm_num
  have h1_gt : π / 2 < ∠ (erratum2Points 0) (erratum2Points 1) (erratum2Points 3) := by
    refine pi_div_two_lt_angle_of_inner_neg ?_
    rw [Complex.inner, starRingEnd_apply]
    simp [erratum2Points_apply]
    nlinarith [hs2]
  have h2_gt : π / 2 < ∠ (erratum2Points 0) (erratum2Points 2) (erratum2Points 3) := by
    refine pi_div_two_lt_angle_of_inner_neg ?_
    rw [Complex.inner, starRingEnd_apply]
    simp [erratum2Points_apply]
    nlinarith [hs2]
  have h4_nn : 0 ≤ ∠ (erratum2Points 0) (erratum2Points 4) (erratum2Points 3) :=
    (angle_pos_of_im_div_ne_zero hz03 h4_pos.ne').le
  have hw_lt : ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) < π :=
    angle_lt_pi_of_im_div_ne_zero hz03 hw_ne
  have h1_lt : ∠ (erratum2Points 0) (erratum2Points 1) (erratum2Points 3) < π :=
    angle_lt_pi_of_im_div_ne_zero hz03 h1_pos.ne'
  have h2_lt : ∠ (erratum2Points 0) (erratum2Points 2) (erratum2Points 3) < π :=
    angle_lt_pi_of_im_div_ne_zero hz03 h2_pos.ne'
  have h4_lt : ∠ (erratum2Points 0) (erratum2Points 4) (erratum2Points 3) < π :=
    angle_lt_pi_of_im_div_ne_zero hz03 h4_pos.ne'
  have hS_eq :
      ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
        ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
          (if 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
                ((erratum2Points j - erratum2Points 0) /
                  (erratum2Points 3 - erratum2Points 0)).im
            then (1 : ℝ) else -1) *
            ∠ (erratum2Points 0) (erratum2Points j) (erratum2Points 3) = 3 * π := by
    refine angle_eq_three_pi_of_coe_eq_pi ?_ ?_ hmod
    · rw [hsum_eq]; linarith
    · rw [hsum_eq]; linarith
  have hS_ne :
      ∠ (erratum2Points 0) (0 : ℂ) (erratum2Points 3) +
        ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 3,
          (if 0 < ((0 - erratum2Points 0) / (erratum2Points 3 - erratum2Points 0)).im *
                ((erratum2Points j - erratum2Points 0) /
                  (erratum2Points 3 - erratum2Points 0)).im
            then (1 : ℝ) else -1) *
            ∠ (erratum2Points 0) (erratum2Points j) (erratum2Points 3) ≠ π := by
    rw [hS_eq]
    linarith [Real.pi_pos]
  exact ⟨erratum2Points_injective,
    ⟨zero_mem_polyHullDeg₁_erratum2Points, zero_notMem_range_erratum2Points⟩,
    by decide, hw_ne, hz_side, hS_eq, hS_ne⟩

/-- **Refutation of the literal real-valued Remark 10 equality** (`main.tex:446–455`,
`arXiv:2403.14529v1`): while the signed chordal angle sum equals $\pi$ modulo $2\pi$
(`angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁`), the literal $\mathbb{R}$-valued equality
$\beta + \sum_{j \neq i, k} \epsilon_j \alpha_j = \pi$ fails for $n = 4$ on `erratum2Points`
with $w = 0$ and chord $z_0 z_3$ (where the real sum equals $3\pi$). -/
theorem refute_remark10_literal :
    ¬ ∀ (n : ℕ) (z : Fin (n + 1) → ℂ) (_hz : Function.Injective z)
        (w : ℂ) (_hw_hull : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range z))
        (_hw_not : w ∉ Set.range z) (i k : Fin (n + 1)) (_hik : i ≠ k)
        (_hw_side : ((w - z i) / (z k - z i)).im ≠ 0)
        (_hz_side : ∀ j ∈ (Finset.univ.erase i).erase k, ((z j - z i) / (z k - z i)).im ≠ 0),
      ∠ (z i) w (z k) +
        ∑ j ∈ (Finset.univ.erase i).erase k,
          (if 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im
            then (1 : ℝ) else -1) * ∠ (z i) (z j) (z k) = π := by
  intro h
  obtain ⟨hinj, ⟨hhull, hnot⟩, hik, hw_side, hz_side, _, hne⟩ :=
    erratum_remark10_edge_angle_sum_ne_pi
  exact hne (h 4 erratum2Points hinj 0 hhull hnot 0 3 hik hw_side hz_side)

end Papers.arxiv_2403_14529
