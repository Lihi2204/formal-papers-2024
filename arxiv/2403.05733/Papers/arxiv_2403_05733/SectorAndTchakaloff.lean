module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05733.EllipticalSector
public import Papers.arxiv_2403_05733.PolynomialDimAndQR

import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Sector Polynomial Cubature, Near-Algebraic Eq. (1), and Carathéodory–Tchakaloff Compression

Formalization of the Section 2 cubature parity, `1/g` polynomial approximation, near-algebraic
error analysis, and Carathéodory–Tchakaloff compression results from Alvise Sommariva,
*"Numerical cubature and hyperinterpolation over Spherical Polygons"* (`arXiv:2403.05733`,
`sphpoly.tex`):

1. **Monomial parity and polynomial pullback**: parity splitting of
   `x ^ α * y ^ β * g(x, y) ^ γ / g(x, y)` into an exact degree-`≤ n` bivariate polynomial when
   `γ` is odd and `(g x y)⁻¹` times a degree-`≤ n` bivariate polynomial when `γ` is even, together
   with the general total-degree-`≤ n` trivariate splitting theorem.
2. **Vertex height bound, Weierstrass `1/g` polynomial approximation, and near-algebraic Eq. (1)**:
   proof that every point of a closed northern-hemisphere spherical triangle `△(a, b, c)` has
   `xy`-norm squared bounded by `max {‖projXY a‖², ‖projXY b‖², ‖projXY c‖²} < 1`, Stone–Weierstrass
   construction of `p_ε(x, y) = q_ε(x² + y²)` satisfying `|p_ε - 1/g| ≤ ε / g` on `T^⊥`, exactness
   of Eq. (1) on odd-`z` polynomials, quantitative error bounds for the `p_ε`-rule and Eq. (1), and
   direct assembly from circular-sector cubature rules.
3. **Carathéodory–Tchakaloff discrete measure compression**: compression of any positive spherical
   rule on a nonempty finite index set (preserving internal nodes and exactness of degree `n` on
   `Ω`) to a positive rule with at most `(n + 1) ^ 2` nodes drawn from the original node set, with
   sharpness witnesses when weights vanish or fail positivity.

## Main declarations

* `Papers.arxiv_2403_05733.bivarHemiFactorPoly`,
  `Papers.arxiv_2403_05733.totalDegree_bivarHemiFactorPoly_le`,
  `Papers.arxiv_2403_05733.monomial_pullback_odd`,
  `Papers.arxiv_2403_05733.monomial_pullback_even`,
  `Papers.arxiv_2403_05733.exists_bivar_split_of_totalDegree_le`.
* `Papers.arxiv_2403_05733.apply_two_ge_min_of_mem_closedSphericalTriangle`,
  `Papers.arxiv_2403_05733.norm_sq_projXY_le_max_vertices`,
  `Papers.arxiv_2403_05733.exists_inv_hemiHeight_poly_approx`,
  `Papers.arxiv_2403_05733.near_algebraic_eq_one_exact_of_odd`,
  `Papers.arxiv_2403_05733.near_algebraic_poly_approx_error_le`,
  `Papers.arxiv_2403_05733.near_algebraic_eq_one_error_le`,
  `Papers.arxiv_2403_05733.near_algebraic_triangle_cubature_of_circularSectors`.
* `Papers.arxiv_2403_05733.exists_caratheodoryTchakaloff_compression`,
  `Papers.arxiv_2403_05733.exists_caratheodoryTchakaloff_compression_of_isExactOfDegreeOn`,
  `Papers.arxiv_2403_05733.not_caratheodoryTchakaloff_empty_rule`,
  `Papers.arxiv_2403_05733.not_isPositive_signed_compression_witness`.

## Source correspondence

* `sphpoly.tex` (Section 2, lines 188–222, 243–253):
  monomial parity, `1/g` polynomial approximation, Eq. (1) near-algebraic cubature error,
  and Carathéodory–Tchakaloff discrete measure compression.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_05733

/-! ### 1. Monomial Parity and Bivariate Polynomial Pullback -/

section MonomialParity

/-- Bivariate polynomial factor `x ^ α * y ^ β * (1 - x ^ 2 - y ^ 2) ^ k` arising from pulling
back a spherical monomial `x ^ α * y ^ β * z ^ γ` (`γ = 2 * k + 1` or `γ = 2 * k`). -/
def bivarHemiFactorPoly (α β k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ α * MvPolynomial.X 1 ^ β *
    (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ k

/-- Definitional unfolding of `bivarHemiFactorPoly`. -/
theorem bivarHemiFactorPoly_def (α β k : ℕ) :
    bivarHemiFactorPoly α β k =
      MvPolynomial.X 0 ^ α * MvPolynomial.X 1 ^ β *
        (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ k := rfl

private lemma norm_sq_e2_local (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma totalDegree_sum_finset_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Total degree bound `(bivarHemiFactorPoly α β k).totalDegree ≤ α + β + 2 * k`. -/
theorem totalDegree_bivarHemiFactorPoly_le (α β k : ℕ) :
    (bivarHemiFactorPoly α β k).totalDegree ≤ α + β + 2 * k := by
  rw [bivarHemiFactorPoly_def]
  have hq :
      (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
        2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hxy : (MvPolynomial.X 0 ^ α * MvPolynomial.X 1 ^ β : MvPolynomial (Fin 2) ℝ).totalDegree ≤
      α + β := by
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hpow :
      ((1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) ℝ) ^ k).totalDegree ≤ 2 * k := by
    calc ((1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) ℝ) ^ k).totalDegree
        ≤ k * (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) ℝ).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ k * 2 := Nat.mul_le_mul_left k hq
      _ = 2 * k := mul_comm k 2
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hxy hpow)

/-- Evaluation identity for `bivarHemiFactorPoly` on any `w ∈ E2`. -/
@[simp, grind =]
theorem eval_bivarHemiFactorPoly (α β k : ℕ) (w : E2) :
    MvPolynomial.eval w (bivarHemiFactorPoly α β k) =
      w 0 ^ α * w 1 ^ β * (1 - w 0 ^ 2 - w 1 ^ 2) ^ k := by
  simp [bivarHemiFactorPoly_def]

/-- **Odd-`z` monomial pullback**: if `γ = 2 * k + 1` is odd and `w ∈ Metric.ball (0 : E2) 1`,
then `x ^ α * y ^ β * g(x, y) ^ γ / g(x, y)` equals the bivariate polynomial evaluation
`MvPolynomial.eval w (bivarHemiFactorPoly α β k)`, of total degree `≤ α + β + γ - 1`. -/
theorem monomial_pullback_odd {α β γ : ℕ} (hγ : Odd γ) {w : E2}
    (hw : w ∈ Metric.ball (0 : E2) 1) :
    (hemiHeight w)⁻¹ * (w 0 ^ α * w 1 ^ β * hemiHeight w ^ γ) =
      MvPolynomial.eval w (bivarHemiFactorPoly α β (γ / 2)) ∧
      (bivarHemiFactorPoly α β (γ / 2)).totalDegree ≤ α + β + γ - 1 := by
  rcases hγ with ⟨k, rfl⟩
  have hk : (2 * k + 1) / 2 = k := by omega
  have hg_pos : 0 < hemiHeight w := hemiHeight_pos_of_mem_ball hw
  have hg_sq : hemiHeight w ^ 2 = 1 - w 0 ^ 2 - w 1 ^ 2 := by
    rw [hemiHeight_sq_of_mem_closedBall (ball_subset_closedBall hw), norm_sq_e2_local]
    ring
  refine ⟨?_, ?_⟩
  · rw [hk, eval_bivarHemiFactorPoly]
    calc (hemiHeight w)⁻¹ * (w 0 ^ α * w 1 ^ β * hemiHeight w ^ (2 * k + 1))
        = (hemiHeight w)⁻¹ * (w 0 ^ α * w 1 ^ β * (hemiHeight w ^ (2 * k) * hemiHeight w)) := by
            rw [pow_succ]
      _ = ((hemiHeight w)⁻¹ * hemiHeight w) * (w 0 ^ α * w 1 ^ β * (hemiHeight w ^ 2) ^ k) := by
            rw [pow_mul]; ring
      _ = w 0 ^ α * w 1 ^ β * (1 - w 0 ^ 2 - w 1 ^ 2) ^ k := by
            rw [inv_mul_cancel₀ hg_pos.ne', one_mul, hg_sq]
  · rw [hk]
    exact (totalDegree_bivarHemiFactorPoly_le α β k).trans (by omega)

/-- **Even-`z` monomial pullback**: if `γ = 2 * k` is even and `w ∈ Metric.closedBall (0 : E2) 1`,
then `(hemiHeight w)⁻¹ * (x ^ α * y ^ β * g(x, y) ^ γ)` equals
`(hemiHeight w)⁻¹ * MvPolynomial.eval w (bivarHemiFactorPoly α β (γ / 2))`, where the polynomial
factor has total degree `≤ α + β + γ`. -/
theorem monomial_pullback_even {α β γ : ℕ} (hγ : Even γ) {w : E2}
    (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    (hemiHeight w)⁻¹ * (w 0 ^ α * w 1 ^ β * hemiHeight w ^ γ) =
      (hemiHeight w)⁻¹ * MvPolynomial.eval w (bivarHemiFactorPoly α β (γ / 2)) ∧
      (bivarHemiFactorPoly α β (γ / 2)).totalDegree ≤ α + β + γ := by
  rcases even_iff_exists_two_mul.mp hγ with ⟨k, rfl⟩
  have hk : (2 * k) / 2 = k := by omega
  have hg_sq : hemiHeight w ^ 2 = 1 - w 0 ^ 2 - w 1 ^ 2 := by
    rw [hemiHeight_sq_of_mem_closedBall hw, norm_sq_e2_local]
    ring
  refine ⟨?_, ?_⟩
  · rw [hk, eval_bivarHemiFactorPoly, pow_mul, hg_sq]
  · rw [hk]
    exact (totalDegree_bivarHemiFactorPoly_le α β k).trans (by omega)

/-- **General polynomial parity splitting**: every trivariate polynomial
`p : MvPolynomial (Fin 3) ℝ` with `p.totalDegree ≤ n` admits bivariate polynomials `pOdd`
(`totalDegree ≤ n - 1`) and `pEven` (`totalDegree ≤ n`) such that on `Metric.closedBall (0 : E2) 1`,
`p(x, y, g(x, y)) = g(x, y) * pOdd(x, y) + pEven(x, y)`, and on `Metric.ball (0 : E2) 1`,
`p(x, y, g(x, y)) / g(x, y) = pOdd(x, y) + pEven(x, y) / g(x, y)`. -/
theorem exists_bivar_split_of_totalDegree_le {n : ℕ} (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.totalDegree ≤ n) :
    ∃ pOdd pEven : MvPolynomial (Fin 2) ℝ,
      pOdd.totalDegree ≤ n - 1 ∧ pEven.totalDegree ≤ n ∧
      (∀ w ∈ Metric.closedBall (0 : E2) 1,
        MvPolynomial.eval (upperHemiMap w) p =
          hemiHeight w * MvPolynomial.eval w pOdd + MvPolynomial.eval w pEven) ∧
      (∀ w ∈ Metric.ball (0 : E2) 1,
        (hemiHeight w)⁻¹ * MvPolynomial.eval (upperHemiMap w) p =
          MvPolynomial.eval w pOdd + (hemiHeight w)⁻¹ * MvPolynomial.eval w pEven) := by
  classical
  let sOdd : Finset (Fin 3 →₀ ℕ) := p.support.filter fun m ↦ Odd (m 2)
  let sEven : Finset (Fin 3 →₀ ℕ) := p.support.filter fun m ↦ Even (m 2)
  let pOdd : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ sOdd, MvPolynomial.C (p.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
  let pEven : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ sEven, MvPolynomial.C (p.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
  have hm_deg (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) : m 0 + m 1 + m 2 ≤ n := by
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
    exact h1.trans hp
  have hpOdd_deg : pOdd.totalDegree ≤ n - 1 := by
    refine totalDegree_sum_finset_le sOdd _ fun m hm ↦ ?_
    have hm_supp : m ∈ p.support := (Finset.mem_filter.mp hm).1
    have hm_odd : Odd (m 2) := (Finset.mem_filter.mp hm).2
    have hbd := hm_deg m hm_supp
    rcases hm_odd with ⟨k, hk⟩
    have hdiv : m 2 / 2 = k := by omega
    calc (MvPolynomial.C (p.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)).totalDegree
        ≤ (MvPolynomial.C (p.coeff m)).totalDegree +
            (bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (bivarHemiFactorPoly (m 0) (m 1) k).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add, hdiv]
      _ ≤ m 0 + m 1 + 2 * k := totalDegree_bivarHemiFactorPoly_le (m 0) (m 1) k
      _ ≤ n - 1 := by omega
  have hpEven_deg : pEven.totalDegree ≤ n := by
    refine totalDegree_sum_finset_le sEven _ fun m hm ↦ ?_
    have hm_supp : m ∈ p.support := (Finset.mem_filter.mp hm).1
    have hm_even : Even (m 2) := (Finset.mem_filter.mp hm).2
    have hbd := hm_deg m hm_supp
    rcases even_iff_exists_two_mul.mp hm_even with ⟨k, hk⟩
    have hdiv : m 2 / 2 = k := by omega
    calc (MvPolynomial.C (p.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)).totalDegree
        ≤ (MvPolynomial.C (p.coeff m)).totalDegree +
            (bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (bivarHemiFactorPoly (m 0) (m 1) k).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add, hdiv]
      _ ≤ m 0 + m 1 + 2 * k := totalDegree_bivarHemiFactorPoly_le (m 0) (m 1) k
      _ ≤ n := by omega
  have hclosed (w : E2) (hw : w ∈ Metric.closedBall (0 : E2) 1) :
      MvPolynomial.eval (upperHemiMap w) p =
        hemiHeight w * MvPolynomial.eval w pOdd + MvPolynomial.eval w pEven := by
    have hhg : hemiHeight w ^ 2 = 1 - w 0 ^ 2 - w 1 ^ 2 := by
      rw [hemiHeight_sq_of_mem_closedBall hw, norm_sq_e2_local]; ring
    have hpart :
        MvPolynomial.eval (upperHemiMap w) p =
          (∑ m ∈ sOdd, p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2)) +
          (∑ m ∈ sEven, p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2)) := by
      rw [MvPolynomial.eval_eq']
      have hterm (m : Fin 3 →₀ ℕ) :
          p.coeff m * ∏ i : Fin 3, (upperHemiMap w i) ^ m i =
            p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2) := by
        rw [Fin.prod_univ_three, upperHemiMap_apply_zero, upperHemiMap_apply_one,
          upperHemiMap_apply_two, mul_assoc]
      simp_rw [hterm]
      have hs := Finset.sum_filter_add_sum_filter_not p.support (fun m ↦ Odd (m 2))
        (fun m ↦ p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2))
      have hnot : (p.support.filter fun m ↦ ¬ Odd (m 2)) = sEven := by
        ext m; simp [sEven, Nat.not_odd_iff_even]
      rw [hnot] at hs
      exact hs.symm
    rw [hpart]
    have hOdd_eq :
        (∑ m ∈ sOdd, p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2)) =
          hemiHeight w * MvPolynomial.eval w pOdd := by
      rw [_root_.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_odd : Odd (m 2) := (Finset.mem_filter.mp hm).2
      rcases hm_odd with ⟨k, hk⟩
      have hdiv : m 2 / 2 = k := by omega
      simp only [map_mul, MvPolynomial.eval_C, eval_bivarHemiFactorPoly, hdiv]
      rw [hk, pow_succ, pow_mul, hhg]
      ring
    have hEven_eq :
        (∑ m ∈ sEven, p.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * hemiHeight w ^ m 2)) =
          MvPolynomial.eval w pEven := by
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_even : Even (m 2) := (Finset.mem_filter.mp hm).2
      rcases even_iff_exists_two_mul.mp hm_even with ⟨k, hk⟩
      have hdiv : m 2 / 2 = k := by omega
      simp only [map_mul, MvPolynomial.eval_C, eval_bivarHemiFactorPoly, hdiv]
      rw [hk, pow_mul, hhg]
    rw [hOdd_eq, hEven_eq]
  refine ⟨pOdd, pEven, hpOdd_deg, hpEven_deg, hclosed, fun w hw ↦ ?_⟩
  have hg_pos : 0 < hemiHeight w := hemiHeight_pos_of_mem_ball hw
  rw [hclosed w (ball_subset_closedBall hw), mul_add, ← mul_assoc,
    inv_mul_cancel₀ hg_pos.ne', one_mul]

end MonomialParity

/-! ### 2. Vertex Height Bound, Weierstrass `1/g` Approximation, and Near-Algebraic Eq. (1) -/

section NearAlgebraicCubature

private lemma apply_two_eq_inner_northPole (x : E3) : x 2 = ⟪x, (northPole : E3)⟫ := by
  rw [northPole_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp

private lemma openHemisphere_northPole_of_pos {v : Metric.sphere (0 : E3) 1} (hv : 0 < v.1 2) :
    v ∈ openHemisphere (northPole : E3) := by
  simpa [Metric.mem_openHemisphere, apply_two_eq_inner_northPole] using hv

private lemma measurableSet_projXY_image_local {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    MeasurableSet (projXY '' ((↑) '' S)) := by
  have himg : projXY '' ((↑) '' S) =
      Metric.ball (0 : E2) 1 ∩ upperHemiMap ⁻¹' ((↑) '' S) := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨projXY_mem_ball_of_apply_two_pos (hS_sub hu), u, hu, ?_⟩
      exact (upperHemiMap_projXY_of_apply_two_nonneg (hS_sub hu).le).symm
    · rintro ⟨_, u, hu, hwu⟩
      refine ⟨u.1, ⟨u, hu, rfl⟩, ?_⟩
      rw [hwu, projXY_upperHemiMap]
  rw [himg]
  have hS_img : MeasurableSet (((↑) : Metric.sphere (0 : E3) 1 → E3) '' S) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hS_meas
  exact measurableSet_ball.inter (hS_img.preimage continuous_upperHemiMap.measurable)

/-- Every point `x` in the closed northern-hemisphere spherical triangle
`closedSphericalTriangle a b c` satisfies `min (a.1 2) (min (b.1 2) (c.1 2)) ≤ x.1 2`. -/
theorem apply_two_ge_min_of_mem_closedSphericalTriangle {a b c x : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hx : x ∈ closedSphericalTriangle a b c) :
    min (a.1 2) (min (b.1 2) (c.1 2)) ≤ x.1 2 ∧ 0 < x.1 2 := by
  rcases mem_closedSphericalTriangle.mp hx with ⟨c₁, c₂, c₃, hc1, hc2, hc3, _, hx_eq⟩
  set v : E3 := c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)
  set m : ℝ := min (a.1 2) (min (b.1 2) (c.1 2))
  have hm_pos : 0 < m := lt_min ha (lt_min hb hc)
  have hvn_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
    rw [hx_eq] at h1
    change ‖‖v‖⁻¹ • v‖ = 1 at h1
    rw [h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
    norm_num at h1
  have hv_le : ‖v‖ ≤ c₁ + c₂ + c₃ := by
    calc ‖v‖ ≤ ‖c₁ • (a : E3) + c₂ • (b : E3)‖ + ‖c₃ • (c : E3)‖ := norm_add_le _ _
      _ ≤ (‖c₁ • (a : E3)‖ + ‖c₂ • (b : E3)‖) + ‖c₃ • (c : E3)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = c₁ + c₂ + c₃ := by
          simp only [norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2,
            Real.norm_of_nonneg hc3, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b,
            norm_eq_of_mem_sphere c, mul_one]
  have hv2 : m * (c₁ + c₂ + c₃) ≤ v 2 := by
    have hma : m ≤ a.1 2 := min_le_left _ _
    have hmb : m ≤ b.1 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ c.1 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hv_coord : v 2 = c₁ * a.1 2 + c₂ * b.1 2 + c₃ * c.1 2 := by simp [v]
    rw [hv_coord]
    nlinarith
  have hx2 : m ≤ x.1 2 := by
    rw [hx_eq]
    change m ≤ ‖v‖⁻¹ * v 2
    rw [← div_eq_inv_mul, le_div_iff₀ hvn_pos]
    calc m * ‖v‖ ≤ m * (c₁ + c₂ + c₃) := mul_le_mul_of_nonneg_left hv_le hm_pos.le
      _ ≤ v 2 := hv2
  exact ⟨hx2, lt_of_lt_of_le hm_pos hx2⟩

/-- Vertex `xy`-norm-squared upper bound (`sphpoly.tex` lines 244–245): for any northern-hemisphere
vertices `a, b, c`, letting `M₀ = max (‖projXY a.1‖²) (max (‖projXY b.1‖²) (‖projXY c.1‖²))`, we
have `0 ≤ M₀ < 1`, every `w ∈ projXY '' ((↑) '' closedSphericalTriangle a b c)` satisfies
`‖w‖ ^ 2 ≤ M₀`, and the same bound holds on each sector `ellipticalSector a.1 b.1`,
`ellipticalSector b.1 c.1`, and `ellipticalSector c.1 a.1`. -/
theorem norm_sq_projXY_le_max_vertices {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) :
    let M₀ : ℝ := max (‖projXY a.1‖ ^ 2) (max (‖projXY b.1‖ ^ 2) (‖projXY c.1‖ ^ 2))
    0 ≤ M₀ ∧ M₀ < 1 ∧
      (∀ w ∈ projXY '' ((↑) '' closedSphericalTriangle a b c), ‖w‖ ^ 2 ≤ M₀) ∧
      (∀ w ∈ ellipticalSector a.1 b.1 ∪ ellipticalSector b.1 c.1 ∪ ellipticalSector c.1 a.1,
        ‖w‖ ^ 2 ≤ M₀) := by
  intro M₀
  have hM0_nonneg : 0 ≤ M₀ := le_trans (sq_nonneg _) (le_max_left _ _)
  have hlt1 (v : Metric.sphere (0 : E3) 1) (hv : 0 < v.1 2) : ‖projXY v.1‖ ^ 2 < 1 := by
    have hsq := norm_sq_projXY_add_sq_apply_two v.1
    rw [norm_eq_of_mem_sphere v, one_pow] at hsq
    linarith [sq_pos_of_pos hv]
  have hM0_lt : M₀ < 1 := max_lt (hlt1 a ha) (max_lt (hlt1 b hb) (hlt1 c hc))
  have hsq_vertex (v : Metric.sphere (0 : E3) 1) : ‖projXY v.1‖ ^ 2 = 1 - v.1 2 ^ 2 := by
    have hsq := norm_sq_projXY_add_sq_apply_two v.1
    rw [norm_eq_of_mem_sphere v, one_pow] at hsq
    linarith
  have htri_bound : ∀ {p q r : Metric.sphere (0 : E3) 1}, 0 < p.1 2 → 0 < q.1 2 → 0 < r.1 2 →
      ∀ w ∈ projXY '' ((↑) '' closedSphericalTriangle p q r),
        ‖w‖ ^ 2 ≤ max (‖projXY p.1‖ ^ 2) (max (‖projXY q.1‖ ^ 2) (‖projXY r.1‖ ^ 2)) := by
    intro p q r hp hq hr w hw
    rcases hw with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hx_ge, _⟩ := apply_two_ge_min_of_mem_closedSphericalTriangle hp hq hr hx
    have hx_le : ‖projXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := hsq_vertex x
    set m : ℝ := min (p.1 2) (min (q.1 2) (r.1 2))
    have hm_pos : 0 < m := lt_min hp (lt_min hq hr)
    have hm_sq : m ^ 2 ≤ x.1 2 ^ 2 := pow_le_pow_left₀ hm_pos.le hx_ge 2
    have hx_m : ‖projXY x.1‖ ^ 2 ≤ 1 - m ^ 2 := by linarith
    have hm_cases : m = p.1 2 ∨ m = q.1 2 ∨ m = r.1 2 := by
      rcases min_cases (p.1 2) (min (q.1 2) (r.1 2)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · rcases min_cases (q.1 2) (r.1 2) with ⟨h', _⟩ | ⟨h', _⟩
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hm_cases with hp_m | hq_m | hr_m
    · exact hx_m.trans (by rw [hp_m, ← hsq_vertex p]; exact le_max_left _ _)
    · exact hx_m.trans (by
        rw [hq_m, ← hsq_vertex q]; exact (le_max_left _ _).trans (le_max_right _ _))
    · exact hx_m.trans (by
        rw [hr_m, ← hsq_vertex r]; exact (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hM0_nonneg, hM0_lt, htri_bound ha hb hc, fun w hw ↦ ?_⟩
  have hN2 : (northPole : E3) 2 = 1 := rfl
  have hN_proj : ‖projXY (northPole : E3)‖ ^ 2 = 0 := by rw [hsq_vertex northPole, hN2]; norm_num
  have hN_pos : 0 < (northPole : E3) 2 := by rw [hN2]; norm_num
  rcases hw with ((hab | hbc) | hca)
  · rw [← projXY_closedSphericalTriangle_eq_ellipticalSector ha hb] at hab
    have hbd := htri_bound ha hb hN_pos w hab
    refine hbd.trans (max_le (le_max_left _ _)
      (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_))
    rw [hN_proj]
    exact hM0_nonneg
  · rw [← projXY_closedSphericalTriangle_eq_ellipticalSector hb hc] at hbc
    have hbd := htri_bound hb hc hN_pos w hbc
    refine hbd.trans (max_le ((le_max_left _ _).trans (le_max_right _ _))
      (max_le ((le_max_right _ _).trans (le_max_right _ _)) ?_))
    rw [hN_proj]
    exact hM0_nonneg
  · rw [← projXY_closedSphericalTriangle_eq_ellipticalSector hc ha] at hca
    have hbd := htri_bound hc ha hN_pos w hca
    refine hbd.trans (max_le ((le_max_right _ _).trans (le_max_right _ _))
      (max_le (le_max_left _ _) ?_))
    rw [hN_proj]
    exact hM0_nonneg

/-- **Weierstrass `1/g` polynomial approximation (`sphpoly.tex` lines 210, 243–246)**:
for any `M₀ < 1` and `ε > 0`, there exists a bivariate polynomial `p_ε : MvPolynomial (Fin 2) ℝ`
(constructed as `q(x² + y²)`) approximating `(hemiHeight w)⁻¹` with relative error at most `ε` for
all `w : E2` with `‖w‖ ^ 2 ≤ M₀`. -/
theorem exists_inv_hemiHeight_poly_approx {M₀ ε : ℝ} (hM1 : M₀ < 1) (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 2) ℝ, ∀ w : E2, ‖w‖ ^ 2 ≤ M₀ →
      |MvPolynomial.eval w p - (hemiHeight w)⁻¹| ≤ ε * (hemiHeight w)⁻¹ := by
  let gInv : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - t))⁻¹
  have hg_cont : ContinuousOn gInv (Set.Icc 0 M₀) := by
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    exact (Real.sqrt_pos.mpr hpos).ne'
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 M₀ gInv hg_cont ε hε
  let r : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let p : MvPolynomial (Fin 2) ℝ := Polynomial.eval₂ MvPolynomial.C r q
  refine ⟨p, fun w hw ↦ ?_⟩
  have hmem : ‖w‖ ^ 2 ∈ Set.Icc 0 M₀ := ⟨sq_nonneg _, hw⟩
  have heval : MvPolynomial.eval w p = q.eval (‖w‖ ^ 2) := by
    rw [show p = Polynomial.eval₂ MvPolynomial.C r q from rfl, Polynomial.hom_eval₂]
    have hr : MvPolynomial.eval w r = ‖w‖ ^ 2 := by simp [r, norm_sq_e2_local]
    rw [hr, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp only [RingHom.comp_apply, MvPolynomial.eval_C]
  have hdist : |q.eval (‖w‖ ^ 2) - gInv (‖w‖ ^ 2)| < ε := hq (‖w‖ ^ 2) hmem
  have hg_inv_ge_one : 1 ≤ (hemiHeight w)⁻¹ := by
    have hw_lt : ‖w‖ ^ 2 < 1 := hw.trans_lt hM1
    have hg_pos : 0 < hemiHeight w := by
      rw [hemiHeight_apply]
      exact Real.sqrt_pos.mpr (by linarith)
    exact (one_le_inv₀ hg_pos).mpr (hemiHeight_le_one w)
  have hg_eq : gInv (‖w‖ ^ 2) = (hemiHeight w)⁻¹ := rfl
  rw [heval, ← hg_eq]
  exact hdist.le.trans (by rw [hg_eq]; exact le_mul_of_one_le_right hε.le hg_inv_ge_one)

/-- Surface integral pullback over `closedSphericalTriangle a b c` to `projXY '' ((↑) '' T)`. -/
theorem setIntegral_closedSphericalTriangle_eq_setIntegral_projXY
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    ∫ u in closedSphericalTriangle a b c, f u ∂(volume : Measure E3).toSphere =
      ∫ w in projXY '' ((↑) '' closedSphericalTriangle a b c),
        (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume :=
  setIntegral_toSphere_eq_setIntegral_projXY
    (measurableSet_closedSphericalTriangle (openHemisphere_northPole_of_pos ha)
      (openHemisphere_northPole_of_pos hb) (openHemisphere_northPole_of_pos hc))
    (fun _ hx ↦ (apply_two_ge_min_of_mem_closedSphericalTriangle ha hb hc hx).2) f

/-- **Exact integration of odd-`z` monomials by Eq. (1)** (`sphpoly.tex` lines 201, 220):
if `Q2 = (z, w)` is exact of degree `n` on `T^⊥ = projXY '' ((↑) '' T)` with `∀ j, z j ∈ T^⊥`,
then lifting nodes via `upperHemiSphereMap` and setting weights `w j / hemiHeight (z j)`
integrates every odd-`z` monomial `x^α y^β z^γ` (`α + β + γ ≤ n`, `Odd γ`) over `T` **with zero
error**. -/
theorem near_algebraic_eq_one_exact_of_odd {κ : Type*} [Fintype κ]
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    {n : ℕ} (z : κ → E2) (w : κ → ℝ)
    (hz : ∀ j, z j ∈ projXY '' ((↑) '' closedSphericalTriangle a b c))
    (hexact : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n →
      ∑ j : κ, w j * MvPolynomial.eval (z j) q =
        ∫ x in projXY '' ((↑) '' closedSphericalTriangle a b c), MvPolynomial.eval x q ∂volume)
    {α β γ : ℕ} (hdeg : α + β + γ ≤ n) (hγ : Odd γ) :
    ∑ j : κ, (w j / hemiHeight (z j)) *
        ((upperHemiSphereMap (z j)).1 0 ^ α * (upperHemiSphereMap (z j)).1 1 ^ β *
          (upperHemiSphereMap (z j)).1 2 ^ γ) =
      ∫ u in closedSphericalTriangle a b c,
        (u.1 0 ^ α * u.1 1 ^ β * u.1 2 ^ γ) ∂(volume : Measure E3).toSphere := by
  let T := closedSphericalTriangle a b c
  let Tperp := projXY '' ((↑) '' T)
  have hT_sub : T ⊆ {u | 0 < u.1 2} :=
    fun _ hx ↦ (apply_two_ge_min_of_mem_closedSphericalTriangle ha hb hc hx).2
  have hTperp_sub : Tperp ⊆ Metric.ball (0 : E2) 1 := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact projXY_mem_ball_of_apply_two_pos (hT_sub hu)
  have hsum :
      ∑ j : κ, (w j / hemiHeight (z j)) *
          ((upperHemiSphereMap (z j)).1 0 ^ α * (upperHemiSphereMap (z j)).1 1 ^ β *
            (upperHemiSphereMap (z j)).1 2 ^ γ) =
        ∑ j : κ, w j * MvPolynomial.eval (z j) (bivarHemiFactorPoly α β (γ / 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ball : z j ∈ Metric.ball (0 : E2) 1 := hTperp_sub (hz j)
    have hcoe : (upperHemiSphereMap (z j) : E3) = upperHemiMap (z j) :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall hj_ball)
    have hmono := (monomial_pullback_odd (α := α) (β := β) hγ hj_ball).1
    rw [hcoe, upperHemiMap_apply_zero, upperHemiMap_apply_one, upperHemiMap_apply_two,
      div_eq_mul_inv, mul_assoc, hmono]
  have hT_meas : MeasurableSet T := measurableSet_closedSphericalTriangle
    (openHemisphere_northPole_of_pos ha) (openHemisphere_northPole_of_pos hb)
    (openHemisphere_northPole_of_pos hc)
  have hTperp_meas : MeasurableSet Tperp := measurableSet_projXY_image_local hT_meas hT_sub
  have hint_eq :
      ∫ u in T, (u.1 0 ^ α * u.1 1 ^ β * u.1 2 ^ γ) ∂(volume : Measure E3).toSphere =
        ∫ x in Tperp, MvPolynomial.eval x (bivarHemiFactorPoly α β (γ / 2)) ∂volume := by
    rw [setIntegral_closedSphericalTriangle_eq_setIntegral_projXY ha hb hc]
    refine setIntegral_congr_fun hTperp_meas fun x hx ↦ ?_
    have hx_ball : x ∈ Metric.ball (0 : E2) 1 := hTperp_sub hx
    have hcoe : (upperHemiSphereMap x : E3) = upperHemiMap x :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall hx_ball)
    have hmono := (monomial_pullback_odd (α := α) (β := β) hγ hx_ball).1
    rw [hcoe, upperHemiMap_apply_zero, upperHemiMap_apply_one, upperHemiMap_apply_two, hmono]
  rcases hγ with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hdeg_bivar : (bivarHemiFactorPoly α β ((2 * k + 1) / 2)).totalDegree ≤ n := by
    rw [hdiv]
    exact (totalDegree_bivarHemiFactorPoly_le α β k).trans (by omega)
  rw [hsum, hint_eq, hexact _ hdeg_bivar]

private lemma closedSphericalTriangle_subset_pos_two {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) :
    closedSphericalTriangle a b c ⊆ {u | 0 < u.1 2} :=
  fun _ hx ↦ (apply_two_ge_min_of_mem_closedSphericalTriangle ha hb hc hx).2

private lemma measurableSet_closedSphericalTriangle_pos {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) :
    MeasurableSet (closedSphericalTriangle a b c) :=
  measurableSet_closedSphericalTriangle
    (openHemisphere_northPole_of_pos ha) (openHemisphere_northPole_of_pos hb)
    (openHemisphere_northPole_of_pos hc)

private lemma measurableSet_projXY_closedSphericalTriangle {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) :
    MeasurableSet (projXY '' ((↑) '' closedSphericalTriangle a b c)) :=
  measurableSet_projXY_image_local (measurableSet_closedSphericalTriangle_pos ha hb hc)
    (closedSphericalTriangle_subset_pos_two ha hb hc)

private lemma projXY_closedSphericalTriangle_subset_ball {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) :
    projXY '' ((↑) '' closedSphericalTriangle a b c) ⊆ Metric.ball (0 : E2) 1 := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact projXY_mem_ball_of_apply_two_pos (closedSphericalTriangle_subset_pos_two ha hb hc hu)

private lemma integrableOn_projXY_continuous {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    {g : E2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x : E2 ↦ (hemiHeight x)⁻¹ * g x)
      (projXY '' ((↑) '' closedSphericalTriangle a b c)) volume := by
  let T := closedSphericalTriangle a b c
  have hT_sub : T ⊆ {u | 0 < u.1 2} := closedSphericalTriangle_subset_pos_two ha hb hc
  have hT_meas : MeasurableSet T := measurableSet_closedSphericalTriangle_pos ha hb hc
  have hcont_sph : Continuous (fun u : Metric.sphere (0 : E3) 1 ↦ g (projXY u.1)) :=
    hg.comp (continuous_projXY.comp continuous_subtype_val)
  have hint_sph : IntegrableOn (fun u : Metric.sphere (0 : E3) 1 ↦ g (projXY u.1)) T
      (volume : Measure E3).toSphere :=
    (hcont_sph.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [integrableOn_toSphere_iff_integrableOn_projXY hT_meas hT_sub] at hint_sph
  refine hint_sph.congr_fun (fun x hx ↦ ?_)
    (measurableSet_projXY_closedSphericalTriangle ha hb hc)
  rcases hx with ⟨_, ⟨u, _, rfl⟩, rfl⟩
  have hball : projXY u.1 ∈ Metric.closedBall (0 : E2) 1 := projXY_mem_closedBall u
  dsimp only
  rw [coe_upperHemiSphereMap_of_mem_closedBall hball, projXY_upperHemiMap]

private lemma continuous_eval_bivar (q : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : E2 ↦ MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (PiLp.continuous_apply 2 _ i)

private lemma integrableOn_projXY_bivar {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2) (q : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x : E2 ↦ MvPolynomial.eval x q)
      (projXY '' ((↑) '' closedSphericalTriangle a b c)) volume := by
  have hg : Continuous (fun x : E2 ↦ hemiHeight x * MvPolynomial.eval x q) :=
    continuous_hemiHeight.mul (continuous_eval_bivar q)
  have hint := integrableOn_projXY_continuous ha hb hc hg
  refine hint.congr_fun (fun x hx ↦ ?_)
    (measurableSet_projXY_closedSphericalTriangle ha hb hc)
  rcases hx with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hball : projXY u.1 ∈ Metric.ball (0 : E2) 1 :=
    projXY_mem_ball_of_apply_two_pos (closedSphericalTriangle_subset_pos_two ha hb hc hu)
  have hpos : 0 < hemiHeight (projXY u.1) := hemiHeight_pos_of_mem_ball hball
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Polynomial replacement error bound (`sphpoly.tex` line 210)**:
replacing `f(x, y, g(x, y)) / g(x, y)` by `fOdd(x, y) + p_ε(x, y) * fEven(x, y)` inside a
bivariate cubature rule `(z, w)` of degree `n + m` on `T^⊥` incurs error at most
`ε * ∫ x in T^⊥, (hemiHeight x)⁻¹ * |eval x fEven| ∂volume`. -/
theorem near_algebraic_poly_approx_error_le {κ : Type*} [Fintype κ]
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    {n m : ℕ} {ε : ℝ} (z : κ → E2) (w : κ → ℝ)
    (hexact : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ, w j * MvPolynomial.eval (z j) q =
        ∫ x in projXY '' ((↑) '' closedSphericalTriangle a b c), MvPolynomial.eval x q ∂volume)
    (pEps : MvPolynomial (Fin 2) ℝ) (hpEps_deg : pEps.totalDegree ≤ m)
    (hpEps : ∀ x ∈ projXY '' ((↑) '' closedSphericalTriangle a b c),
      |MvPolynomial.eval x pEps - (hemiHeight x)⁻¹| ≤ ε * (hemiHeight x)⁻¹)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ n) :
    let T := closedSphericalTriangle a b c
    let Tperp := projXY '' ((↑) '' T)
    ∃ fOdd fEven : MvPolynomial (Fin 2) ℝ,
      fOdd.totalDegree ≤ n - 1 ∧ fEven.totalDegree ≤ n ∧
      |(∑ j : κ, w j * (MvPolynomial.eval (z j) fOdd +
          MvPolynomial.eval (z j) pEps * MvPolynomial.eval (z j) fEven)) -
          ∫ u in T, MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere| ≤
        ε * ∫ x in Tperp, (hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven| ∂volume := by
  intro T Tperp
  obtain ⟨fOdd, fEven, hOdd_deg, hEven_deg, _, hball⟩ :=
    exists_bivar_split_of_totalDegree_le f hf
  refine ⟨fOdd, fEven, hOdd_deg, hEven_deg, ?_⟩
  have hTperp_meas : MeasurableSet Tperp := measurableSet_projXY_closedSphericalTriangle ha hb hc
  have hTperp_ball : Tperp ⊆ Metric.ball (0 : E2) 1 :=
    projXY_closedSphericalTriangle_subset_ball ha hb hc
  have hsum_eq :
      ∑ j : κ, w j * (MvPolynomial.eval (z j) fOdd +
          MvPolynomial.eval (z j) pEps * MvPolynomial.eval (z j) fEven) =
        ∫ x in Tperp, (MvPolynomial.eval x fOdd +
          MvPolynomial.eval x pEps * MvPolynomial.eval x fEven) ∂volume := by
    have hdeg_prod : (fOdd + pEps * fEven).totalDegree ≤ n + m := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hex := hexact (fOdd + pEps * fEven) hdeg_prod
    simpa [map_add, map_mul] using hex
  have hint_sph :
      ∫ u in T, MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere =
        ∫ x in Tperp, (MvPolynomial.eval x fOdd +
          (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven) ∂volume := by
    rw [setIntegral_closedSphericalTriangle_eq_setIntegral_projXY ha hb hc]
    refine setIntegral_congr_fun hTperp_meas fun x hx ↦ ?_
    have hcoe : (upperHemiSphereMap x : E3) = upperHemiMap x :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall (hTperp_ball hx))
    rw [hcoe]
    exact hball x (hTperp_ball hx)
  have hI1 : IntegrableOn (fun x : E2 ↦ MvPolynomial.eval x fOdd +
      MvPolynomial.eval x pEps * MvPolynomial.eval x fEven) Tperp volume :=
    (integrableOn_projXY_bivar ha hb hc fOdd).add
      (by simpa [map_mul] using integrableOn_projXY_bivar ha hb hc (pEps * fEven))
  have hI2 : IntegrableOn (fun x : E2 ↦ MvPolynomial.eval x fOdd +
      (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven) Tperp volume :=
    (integrableOn_projXY_bivar ha hb hc fOdd).add
      (integrableOn_projXY_continuous ha hb hc (continuous_eval_bivar fEven))
  have hIabs : IntegrableOn (fun x : E2 ↦ ε * ((hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven|))
      Tperp volume :=
    (integrableOn_projXY_continuous ha hb hc (continuous_eval_bivar fEven).abs).const_mul ε
  rw [hsum_eq, hint_sph, ← integral_sub hI1 hI2]
  have hdiff_eq :
      ∫ x in Tperp, ((MvPolynomial.eval x fOdd +
          MvPolynomial.eval x pEps * MvPolynomial.eval x fEven) -
          (MvPolynomial.eval x fOdd + (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven)) ∂volume =
        ∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
          MvPolynomial.eval x fEven ∂volume := by
    refine setIntegral_congr_fun hTperp_meas fun _ _ ↦ by ring
  rw [hdiff_eq]
  have hIdiff : IntegrableOn (fun x : E2 ↦ (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
      MvPolynomial.eval x fEven) Tperp volume := by
    refine (hI1.sub hI2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) hTperp_meas
  have hpt :
      ∀ x ∈ Tperp, ‖(MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) * MvPolynomial.eval x fEven‖ ≤
        ε * ((hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven|) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |MvPolynomial.eval x pEps - (hemiHeight x)⁻¹| * |MvPolynomial.eval x fEven|
        ≤ (ε * (hemiHeight x)⁻¹) * |MvPolynomial.eval x fEven| :=
          mul_le_mul_of_nonneg_right (hpEps x hx) (abs_nonneg _)
      _ = ε * ((hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven|) := by ring
  calc |∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
          MvPolynomial.eval x fEven ∂volume|
      = ‖∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
          MvPolynomial.eval x fEven ∂volume‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Tperp, ‖(MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
          MvPolynomial.eval x fEven‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Tperp, ε * ((hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven|) ∂volume :=
        setIntegral_mono_on hIdiff.norm hIabs hTperp_meas hpt
    _ = ε * ∫ x in Tperp, (hemiHeight x)⁻¹ * |MvPolynomial.eval x fEven| ∂volume :=
        integral_const_mul ε _

/-- **Near-algebraic Eq. (1) error bound (`sphpoly.tex` line 220)**:
if `(z, w)` is a nonnegative bivariate rule on `T^⊥` exact of degree `n + m` (where `p_ε` of
degree `≤ m` satisfies `|p_ε - 1/g| ≤ ε / g` on `T^⊥` with `0 ≤ ε < 1`), then the lifted
spherical rule `Q(j) = (upperHemiSphereMap (z j), w j / hemiHeight (z j))` approximates
`∫_T f dσ` for every trivariate polynomial `f` of total degree `≤ n` within
`(2 * ε / (1 - ε)) * M_f * σ(T)`, where `M_f` bounds `|fEven|` uniformly on `T^⊥`. -/
theorem near_algebraic_eq_one_error_le {κ : Type*} [Fintype κ]
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    {n m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (z : κ → E2) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, z j ∈ projXY '' ((↑) '' closedSphericalTriangle a b c))
    (hexact : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ, w j * MvPolynomial.eval (z j) q =
        ∫ x in projXY '' ((↑) '' closedSphericalTriangle a b c), MvPolynomial.eval x q ∂volume)
    (pEps : MvPolynomial (Fin 2) ℝ) (hpEps_deg : pEps.totalDegree ≤ m)
    (hpEps : ∀ x ∈ projXY '' ((↑) '' closedSphericalTriangle a b c),
      |MvPolynomial.eval x pEps - (hemiHeight x)⁻¹| ≤ ε * (hemiHeight x)⁻¹)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ n) :
    let T := closedSphericalTriangle a b c
    let Tperp := projXY '' ((↑) '' T)
    ∃ fEven : MvPolynomial (Fin 2) ℝ,
      fEven.totalDegree ≤ n ∧
      ∀ {M_f : ℝ}, 0 ≤ M_f → (∀ x ∈ Tperp, |MvPolynomial.eval x fEven| ≤ M_f) →
        |(∑ j : κ, (w j / hemiHeight (z j)) *
            MvPolynomial.eval (upperHemiSphereMap (z j)).1 f) -
            ∫ u in T, MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere| ≤
          (2 * ε / (1 - ε)) * M_f * (volume : Measure E3).toSphere.real T := by
  intro T Tperp
  obtain ⟨fOdd, fEven, hOdd_deg, hEven_deg, _, hball⟩ :=
    exists_bivar_split_of_totalDegree_le f hf
  refine ⟨fEven, hEven_deg, ?_⟩
  intro M_f hMf hbound
  have hTperp_meas : MeasurableSet Tperp := measurableSet_projXY_closedSphericalTriangle ha hb hc
  have hTperp_ball : Tperp ⊆ Metric.ball (0 : E2) 1 :=
    projXY_closedSphericalTriangle_subset_ball ha hb hc
  have harea_eq :
      ∫ x in Tperp, (hemiHeight x)⁻¹ ∂volume = (volume : Measure E3).toSphere.real T := by
    have h1 := setIntegral_closedSphericalTriangle_eq_setIntegral_projXY ha hb hc (fun _ ↦ 1)
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    simp only [mul_one] at h1
    exact h1.symm
  have hsum_split :
      ∑ j : κ, (w j / hemiHeight (z j)) * MvPolynomial.eval (upperHemiSphereMap (z j)).1 f =
        (∑ j : κ, w j * MvPolynomial.eval (z j) fOdd) +
          ∑ j : κ, w j * ((hemiHeight (z j))⁻¹ * MvPolynomial.eval (z j) fEven) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ball : z j ∈ Metric.ball (0 : E2) 1 := hTperp_ball (hz j)
    have hcoe : (upperHemiSphereMap (z j) : E3) = upperHemiMap (z j) :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall hj_ball)
    rw [hcoe, div_eq_mul_inv, mul_assoc, hball (z j) hj_ball, mul_add]
  have hint_split :
      ∫ u in T, MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere =
        (∫ x in Tperp, MvPolynomial.eval x fOdd ∂volume) +
          ∫ x in Tperp, (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven ∂volume := by
    rw [setIntegral_closedSphericalTriangle_eq_setIntegral_projXY ha hb hc]
    have hcongr :
        ∫ x in Tperp, (hemiHeight x)⁻¹ * MvPolynomial.eval (upperHemiSphereMap x).1 f ∂volume =
          ∫ x in Tperp, (MvPolynomial.eval x fOdd +
            (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven) ∂volume := by
      refine setIntegral_congr_fun hTperp_meas fun x hx ↦ ?_
      have hcoe : (upperHemiSphereMap x : E3) = upperHemiMap x :=
        coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall (hTperp_ball hx))
      rw [hcoe]
      exact hball x (hTperp_ball hx)
    rw [hcongr, integral_add (integrableOn_projXY_bivar ha hb hc fOdd)
      (integrableOn_projXY_continuous ha hb hc (continuous_eval_bivar fEven))]
  have hOdd_cancel :
      ∑ j : κ, w j * MvPolynomial.eval (z j) fOdd =
        ∫ x in Tperp, MvPolynomial.eval x fOdd ∂volume :=
    hexact fOdd (by omega)
  have hprod_exact :
      ∑ j : κ, w j * (MvPolynomial.eval (z j) pEps * MvPolynomial.eval (z j) fEven) =
        ∫ x in Tperp, MvPolynomial.eval x pEps * MvPolynomial.eval x fEven ∂volume := by
    have hex := hexact (pEps * fEven) ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
    simpa [map_mul] using hex
  have hI1 : IntegrableOn (fun x : E2 ↦ MvPolynomial.eval x pEps * MvPolynomial.eval x fEven)
      Tperp volume := by
    simpa [map_mul] using integrableOn_projXY_bivar ha hb hc (pEps * fEven)
  have hI2 : IntegrableOn (fun x : E2 ↦ (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven)
      Tperp volume :=
    integrableOn_projXY_continuous ha hb hc (continuous_eval_bivar fEven)
  have hdiff_decomp :
      (∑ j : κ, (w j / hemiHeight (z j)) * MvPolynomial.eval (upperHemiSphereMap (z j)).1 f) -
          ∫ u in T, MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere =
        (∑ j : κ, w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
            MvPolynomial.eval (z j) fEven) +
          ∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
            MvPolynomial.eval x fEven ∂volume := by
    rw [hsum_split, hint_split, hOdd_cancel]
    have hsub_int :
        (∫ x in Tperp, MvPolynomial.eval x pEps * MvPolynomial.eval x fEven ∂volume) -
            (∫ x in Tperp, (hemiHeight x)⁻¹ * MvPolynomial.eval x fEven ∂volume) =
          ∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
            MvPolynomial.eval x fEven ∂volume := by
      rw [← integral_sub hI1 hI2]
      refine setIntegral_congr_fun hTperp_meas fun _ _ ↦ by ring
    have hsub_sum :
        (∑ j : κ, w j * ((hemiHeight (z j))⁻¹ * MvPolynomial.eval (z j) fEven)) -
            (∑ j : κ, w j * (MvPolynomial.eval (z j) pEps * MvPolynomial.eval (z j) fEven)) =
          ∑ j : κ, w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
            MvPolynomial.eval (z j) fEven := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hprod_exact, hsub_int, hsub_sum]
  have hE2 :
      |∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
          MvPolynomial.eval x fEven ∂volume| ≤
        ε * M_f * (volume : Measure E3).toSphere.real T := by
    have hIbound : IntegrableOn (fun x : E2 ↦ ε * M_f * (hemiHeight x)⁻¹) Tperp volume := by
      have h1 := integrableOn_projXY_continuous ha hb hc
        (continuous_const : Continuous (fun _ : E2 ↦ (1 : ℝ)))
      exact IntegrableOn.congr_fun (h1.const_mul (ε * M_f))
        (fun _ _ ↦ by ring) hTperp_meas
    have hIdiff : IntegrableOn (fun x : E2 ↦ (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
        MvPolynomial.eval x fEven) Tperp volume := by
      refine (hI1.sub hI2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) hTperp_meas
    have hpt : ∀ x ∈ Tperp,
        ‖(MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) * MvPolynomial.eval x fEven‖ ≤
          ε * M_f * (hemiHeight x)⁻¹ := by
      intro x hx
      have hg_nonneg : 0 ≤ (hemiHeight x)⁻¹ := inv_nonneg.mpr (hemiHeight_nonneg x)
      rw [Real.norm_eq_abs, abs_mul]
      calc |MvPolynomial.eval x pEps - (hemiHeight x)⁻¹| * |MvPolynomial.eval x fEven|
          ≤ (ε * (hemiHeight x)⁻¹) * M_f :=
            mul_le_mul (hpEps x hx) (hbound x hx) (abs_nonneg _) (mul_nonneg hε0 hg_nonneg)
        _ = ε * M_f * (hemiHeight x)⁻¹ := by ring
    calc |∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
            MvPolynomial.eval x fEven ∂volume|
        = ‖∫ x in Tperp, (MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
            MvPolynomial.eval x fEven ∂volume‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Tperp, ‖(MvPolynomial.eval x pEps - (hemiHeight x)⁻¹) *
            MvPolynomial.eval x fEven‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Tperp, ε * M_f * (hemiHeight x)⁻¹ ∂volume :=
          setIntegral_mono_on hIdiff.norm hIbound hTperp_meas hpt
      _ = ε * M_f * ∫ x in Tperp, (hemiHeight x)⁻¹ ∂volume := integral_const_mul (ε * M_f) _
      _ = ε * M_f * (volume : Measure E3).toSphere.real T := by rw [harea_eq]
  have hpEps_le_int :
      ∑ j : κ, w j * MvPolynomial.eval (z j) pEps ≤
        (1 + ε) * (volume : Measure E3).toSphere.real T := by
    rw [hexact pEps (hpEps_deg.trans (Nat.le_add_left m n)), ← harea_eq, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_projXY_bivar ha hb hc pEps) ?_ hTperp_meas ?_
    · have h1 := (integrableOn_projXY_continuous ha hb hc
        (continuous_const : Continuous (fun _ : E2 ↦ (1 : ℝ)))).const_mul (1 + ε)
      exact IntegrableOn.congr_fun h1 (fun _ _ ↦ by ring) hTperp_meas
    · intro x hx
      have hbd := (abs_le.mp (hpEps x hx)).2
      linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hE1 :
      |∑ j : κ, w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
          MvPolynomial.eval (z j) fEven| ≤
        (ε * (1 + ε) / (1 - ε)) * M_f * (volume : Measure E3).toSphere.real T := by
    have hterm (j : κ) :
        |w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
            MvPolynomial.eval (z j) fEven| ≤
          (ε / (1 - ε)) * M_f * (w j * MvPolynomial.eval (z j) pEps) := by
      have hj_err : |(hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps| ≤
          ε * (hemiHeight (z j))⁻¹ := by
        rw [abs_sub_comm]
        exact hpEps (z j) (hz j)
      have hj_low : (1 - ε) * (hemiHeight (z j))⁻¹ ≤ MvPolynomial.eval (z j) pEps := by
        have h1 := (abs_le.mp (hpEps (z j) (hz j))).1
        linarith
      have hj_div : |(hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps| ≤
          (ε / (1 - ε)) * MvPolynomial.eval (z j) pEps := by
        calc |(hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps|
            ≤ ε * (hemiHeight (z j))⁻¹ := hj_err
          _ ≤ ε * (MvPolynomial.eval (z j) pEps * (1 - ε)⁻¹) :=
              mul_le_mul_of_nonneg_left ((le_mul_inv_iff₀ h1mε_pos).mpr (by linarith)) hε0
          _ = (ε / (1 - ε)) * MvPolynomial.eval (z j) pEps := by ring
      rw [abs_mul, abs_mul, abs_of_nonneg (hw j)]
      calc w j * |(hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps| *
              |MvPolynomial.eval (z j) fEven|
          ≤ w j * ((ε / (1 - ε)) * MvPolynomial.eval (z j) pEps) * M_f :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj_div (hw j)) (hbound (z j) (hz j))
              (abs_nonneg _) (mul_nonneg (hw j) (mul_nonneg (div_nonneg hε0 h1mε_pos.le)
                (hj_low.trans' (mul_nonneg h1mε_pos.le (inv_nonneg.mpr (hemiHeight_nonneg _))))))
        _ = (ε / (1 - ε)) * M_f * (w j * MvPolynomial.eval (z j) pEps) := by ring
    calc |∑ j : κ, w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
            MvPolynomial.eval (z j) fEven|
        ≤ ∑ j : κ, |w j * ((hemiHeight (z j))⁻¹ - MvPolynomial.eval (z j) pEps) *
            MvPolynomial.eval (z j) fEven| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : κ, (ε / (1 - ε)) * M_f * (w j * MvPolynomial.eval (z j) pEps) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ε / (1 - ε)) * M_f * ∑ j : κ, w j * MvPolynomial.eval (z j) pEps := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / (1 - ε)) * M_f * ((1 + ε) * (volume : Measure E3).toSphere.real T) :=
          mul_le_mul_of_nonneg_left hpEps_le_int (mul_nonneg (div_nonneg hε0 h1mε_pos.le) hMf)
      _ = (ε * (1 + ε) / (1 - ε)) * M_f * (volume : Measure E3).toSphere.real T := by ring
  have hsum_bound :
      (ε * (1 + ε) / (1 - ε)) * M_f * (volume : Measure E3).toSphere.real T +
          ε * M_f * (volume : Measure E3).toSphere.real T =
        (2 * ε / (1 - ε)) * M_f * (volume : Measure E3).toSphere.real T := by
    field_simp [h1mε_pos.ne']
    ring
  rw [hdiff_decomp]
  exact (abs_add_le _ _).trans ((add_le_add hE1 hE2).trans_eq hsum_bound)

private lemma setIntegral_projXY_eq_sum_ellipticalSectors
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c)
    (q : MvPolynomial (Fin 2) ℝ) :
    ∫ x in projXY '' ((↑) '' closedSphericalTriangle a b c), MvPolynomial.eval x q ∂volume =
      (∫ w in ellipticalSector a.1 b.1, MvPolynomial.eval w q ∂volume) +
      (∫ w in ellipticalSector b.1 c.1, MvPolynomial.eval w q ∂volume) +
      (∫ w in ellipticalSector c.1 a.1, MvPolynomial.eval w q ∂volume) := by
  let T := closedSphericalTriangle a b c
  let f : Metric.sphere (0 : E3) 1 → ℝ := fun u ↦ u.1 2 * MvPolynomial.eval (projXY u.1) q
  have hf_cont : Continuous f :=
    ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).mul
      ((continuous_eval_bivar q).comp (continuous_projXY.comp continuous_subtype_val))
  have hf_int : IntegrableOn f T (volume : Measure E3).toSphere :=
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hsplit := setIntegral_sphericalTriangle_eq_sum_ellipticalSectors ha hb hc hli hN hf_int
  have hTperp_meas : MeasurableSet (projXY '' ((↑) '' T)) :=
    measurableSet_projXY_closedSphericalTriangle ha hb hc
  have hTperp_ball : projXY '' ((↑) '' T) ⊆ Metric.ball (0 : E2) 1 :=
    projXY_closedSphericalTriangle_subset_ball ha hb hc
  have hlhs :
      ∫ u in T, f u ∂(volume : Measure E3).toSphere =
        ∫ x in projXY '' ((↑) '' T), MvPolynomial.eval x q ∂volume := by
    rw [setIntegral_closedSphericalTriangle_eq_setIntegral_projXY ha hb hc]
    refine setIntegral_congr_fun hTperp_meas fun x hx ↦ ?_
    have hball : x ∈ Metric.ball (0 : E2) 1 := hTperp_ball hx
    have hcoe : (upperHemiSphereMap x : E3) = upperHemiMap x :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall hball)
    have hpos : 0 < hemiHeight x := hemiHeight_pos_of_mem_ball hball
    dsimp only [f]
    rw [hcoe, upperHemiMap_apply_two, projXY_upperHemiMap, hemiHeight_apply, ← mul_assoc,
      inv_mul_cancel₀ (by simpa [hemiHeight_apply] using hpos.ne'), one_mul]
  have hN_pos : 0 < (northPole : E3) 2 := by simp [northPole_def]
  have hsec : ∀ {p r : Metric.sphere (0 : E3) 1}, 0 < p.1 2 → 0 < r.1 2 →
      ∫ w in ellipticalSector p.1 r.1, (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume =
        ∫ w in ellipticalSector p.1 r.1, MvPolynomial.eval w q ∂volume := by
    intro p r hp hr
    have hS_sub : closedSphericalTriangle p r northPole ⊆ {u | 0 < u.1 2} :=
      fun _ hx ↦ (apply_two_ge_min_of_mem_closedSphericalTriangle hp hr hN_pos hx).2
    have hS_meas : MeasurableSet (closedSphericalTriangle p r northPole) :=
      measurableSet_closedSphericalTriangle (openHemisphere_northPole_of_pos hp)
        (openHemisphere_northPole_of_pos hr) (openHemisphere_northPole_of_pos hN_pos)
    have hsec_meas : MeasurableSet (ellipticalSector p.1 r.1) := by
      rw [← projXY_closedSphericalTriangle_eq_ellipticalSector hp hr]
      exact measurableSet_projXY_image_local hS_meas hS_sub
    have hsec_ball : ellipticalSector p.1 r.1 ⊆ Metric.ball (0 : E2) 1 := by
      rw [← projXY_closedSphericalTriangle_eq_ellipticalSector hp hr]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact projXY_mem_ball_of_apply_two_pos (hS_sub hu)
    refine setIntegral_congr_fun hsec_meas fun x hx ↦ ?_
    have hball : x ∈ Metric.ball (0 : E2) 1 := hsec_ball hx
    have hcoe : (upperHemiSphereMap x : E3) = upperHemiMap x :=
      coe_upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall hball)
    have hpos : 0 < hemiHeight x := hemiHeight_pos_of_mem_ball hball
    dsimp only [f]
    rw [hcoe, upperHemiMap_apply_two, projXY_upperHemiMap, hemiHeight_apply, ← mul_assoc,
      inv_mul_cancel₀ (by simpa [hemiHeight_apply] using hpos.ne'), one_mul]
  rw [← hlhs, hsplit, hsec ha hb, hsec hb hc, hsec hc ha]

/-- **End-to-end triangle cubature via elliptical sectors (`sphpoly.tex` lines 175–177, 210–226)**:
given a northern-hemisphere spherical triangle `T = closedSphericalTriangle a b c` containing
`northPole`, an `1/g`-approximating polynomial `p_ε` of degree `≤ m` with relative error
`ε ∈ (0, 1)`, and three positive degree-`(n + m)` exact bivariate rules on the corresponding
circular sectors `circularSector (angle · ·)`, pushing them forward via `linearSectorMap` and
lifting via `upperHemiSphereMap` produces a positive internal-node cubature rule on `T` satisfying
exact integration of odd-`z` degree-`≤ n` monomials and the Eq. (1) error bound
`(2 * ε / (1 - ε)) * M_f * σ(T)`. -/
theorem near_algebraic_triangle_cubature_of_circularSectors
    {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c)
    {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (pEps : MvPolynomial (Fin 2) ℝ) (hpEps_deg : pEps.totalDegree ≤ m)
    (hpEps : ∀ w : E2,
      w ∈ Metric.closedBall (0 : E2)
        (Real.sqrt (max (‖projXY a.1‖ ^ 2) (max (‖projXY b.1‖ ^ 2) (‖projXY c.1‖ ^ 2)))) →
      |MvPolynomial.eval w pEps - (hemiHeight w)⁻¹| ≤ ε * (hemiHeight w)⁻¹)
    (z₁ : κ₁ → E2) (w₁ : κ₁ → ℝ) (hw₁ : ∀ j, 0 < w₁ j)
    (hz₁ : ∀ j, z₁ j ∈ circularSector (InnerProductGeometry.angle a.1 b.1))
    (hex₁ : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ₁, w₁ j * MvPolynomial.eval (z₁ j) q =
        ∫ y in circularSector (InnerProductGeometry.angle a.1 b.1), MvPolynomial.eval y q ∂volume)
    (z₂ : κ₂ → E2) (w₂ : κ₂ → ℝ) (hw₂ : ∀ j, 0 < w₂ j)
    (hz₂ : ∀ j, z₂ j ∈ circularSector (InnerProductGeometry.angle b.1 c.1))
    (hex₂ : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ₂, w₂ j * MvPolynomial.eval (z₂ j) q =
        ∫ y in circularSector (InnerProductGeometry.angle b.1 c.1), MvPolynomial.eval y q ∂volume)
    (z₃ : κ₃ → E2) (w₃ : κ₃ → ℝ) (hw₃ : ∀ j, 0 < w₃ j)
    (hz₃ : ∀ j, z₃ j ∈ circularSector (InnerProductGeometry.angle c.1 a.1))
    (hex₃ : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ₃, w₃ j * MvPolynomial.eval (z₃ j) q =
        ∫ y in circularSector (InnerProductGeometry.angle c.1 a.1), MvPolynomial.eval y q ∂volume) :
    ∃ (Q : Quadrature.SphericalQuadratureRule (κ₁ ⊕ κ₂ ⊕ κ₃)),
      Q.IsPositive ∧ HasNodesIn Q (closedSphericalTriangle a b c) ∧
      (∀ {α β γ : ℕ}, α + β + γ ≤ n → Odd γ →
        ∑ j : κ₁ ⊕ κ₂ ⊕ κ₃, Q.weights j *
            ((Q.nodes j).1 0 ^ α * (Q.nodes j).1 1 ^ β * (Q.nodes j).1 2 ^ γ) =
          ∫ u in closedSphericalTriangle a b c,
            (u.1 0 ^ α * u.1 1 ^ β * u.1 2 ^ γ) ∂(volume : Measure E3).toSphere) ∧
      (∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ n →
        ∃ fEven : MvPolynomial (Fin 2) ℝ, fEven.totalDegree ≤ n ∧
          ∀ {M_f : ℝ}, 0 ≤ M_f →
            (∀ x ∈ projXY '' ((↑) '' closedSphericalTriangle a b c),
              |MvPolynomial.eval x fEven| ≤ M_f) →
            |(∑ j : κ₁ ⊕ κ₂ ⊕ κ₃, Q.weights j * MvPolynomial.eval (Q.nodes j).1 f) -
                ∫ u in closedSphericalTriangle a b c,
                  MvPolynomial.eval u.1 f ∂(volume : Measure E3).toSphere| ≤
              (2 * ε / (1 - ε)) * M_f *
                (volume : Measure E3).toSphere.real (closedSphericalTriangle a b c)) := by
  have hli_bca : LinearIndependent ℝ ![b.1, c.1, a.1] := by
    have h := hli.comp ![1, 2, 0] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![1, 2, 0] : Fin 3 → E3) = ![b.1, c.1, a.1] by
      ext i; fin_cases i <;> rfl] at h
  have hli_cab : LinearIndependent ℝ ![c.1, a.1, b.1] := by
    have h := hli.comp ![2, 0, 1] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![2, 0, 1] : Fin 3 → E3) = ![c.1, a.1, b.1] by
      ext i; fin_cases i <;> rfl] at h
  have hN_bca : northPole ∈ InnerProductGeometry.sphericalTriangle b c a := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN
  have hN_cab : northPole ∈ InnerProductGeometry.sphericalTriangle c a b := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN_bca
  have hlin_abN : LinearIndependent ℝ ![a.1, b.1, (northPole : E3)] :=
    linearIndependent_pair_northPole_of_posCone_aux hli hN
  have hlin_bcN : LinearIndependent ℝ ![b.1, c.1, (northPole : E3)] :=
    linearIndependent_pair_northPole_of_posCone_aux hli_bca hN_bca
  have hlin_caN : LinearIndependent ℝ ![c.1, a.1, (northPole : E3)] :=
    linearIndependent_pair_northPole_of_posCone_aux hli_cab hN_cab
  have hs1 := ellipticalSector_cubature_of_circularSector (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b) hlin_abN (n + m) z₁ w₁ hw₁ hz₁ hex₁
  have hs2 := ellipticalSector_cubature_of_circularSector (norm_eq_of_mem_sphere b)
    (norm_eq_of_mem_sphere c) hlin_bcN (n + m) z₂ w₂ hw₂ hz₂ hex₂
  have hs3 := ellipticalSector_cubature_of_circularSector (norm_eq_of_mem_sphere c)
    (norm_eq_of_mem_sphere a) hlin_caN (n + m) z₃ w₃ hw₃ hz₃ hex₃
  let z : κ₁ ⊕ κ₂ ⊕ κ₃ → E2 := Sum.elim (fun j ↦ linearSectorMap a.1 b.1 (z₁ j))
    (Sum.elim (fun j ↦ linearSectorMap b.1 c.1 (z₂ j))
      (fun j ↦ linearSectorMap c.1 a.1 (z₃ j)))
  let w : κ₁ ⊕ κ₂ ⊕ κ₃ → ℝ := Sum.elim (fun j ↦ |LinearMap.det (linearSectorMap a.1 b.1)| * w₁ j)
    (Sum.elim (fun j ↦ |LinearMap.det (linearSectorMap b.1 c.1)| * w₂ j)
      (fun j ↦ |LinearMap.det (linearSectorMap c.1 a.1)| * w₃ j))
  have hw_pos : ∀ j, 0 < w j := by
    rintro (j | (j | j))
    · exact hs1.1 j
    · exact hs2.1 j
    · exact hs3.1 j
  have hz_mem : ∀ j, z j ∈ projXY '' ((↑) '' closedSphericalTriangle a b c) := by
    rw [projXY_closedSphericalTriangle_eq_union_ellipticalSectors ha hb hc hli hN]
    rintro (j | (j | j))
    · exact Or.inl (Or.inl (hs1.2.1 j))
    · exact Or.inl (Or.inr (hs2.2.1 j))
    · exact Or.inr (hs3.2.1 j)
  have hex_comb : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ n + m →
      ∑ j : κ₁ ⊕ κ₂ ⊕ κ₃, w j * MvPolynomial.eval (z j) q =
        ∫ x in projXY '' ((↑) '' closedSphericalTriangle a b c), MvPolynomial.eval x q ∂volume := by
    intro q hq
    rw [setIntegral_projXY_eq_sum_ellipticalSectors ha hb hc hli hN,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [z, w, Sum.elim_inl, Sum.elim_inr]
    rw [hs1.2.2 q hq, hs2.2.2 q hq, hs3.2.2 q hq, add_assoc]
  have hT_sub : closedSphericalTriangle a b c ⊆ {u | 0 < u.1 2} :=
    fun _ hx ↦ (apply_two_ge_min_of_mem_closedSphericalTriangle ha hb hc hx).2
  have hTperp_ball : projXY '' ((↑) '' closedSphericalTriangle a b c) ⊆ Metric.ball (0 : E2) 1 := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact projXY_mem_ball_of_apply_two_pos (hT_sub hu)
  have hz_nodes : ∀ j, upperHemiSphereMap (z j) ∈ closedSphericalTriangle a b c := by
    intro j
    rcases hz_mem j with ⟨_, ⟨u, hu, rfl⟩, hzeq⟩
    have hball : u ∈ {v : Metric.sphere (0 : E3) 1 | 0 ≤ v.1 2} := by
      rw [Set.mem_ofPred_eq]
      exact (hT_sub hu).le
    have hrev : upperHemiSphereMap (z j) = u := by
      rw [← hzeq]
      exact upperHemiSphereMap_projXY_of_apply_two_nonneg hball
    rwa [hrev]
  have hpEps_on : ∀ x ∈ projXY '' ((↑) '' closedSphericalTriangle a b c),
      |MvPolynomial.eval x pEps - (hemiHeight x)⁻¹| ≤ ε * (hemiHeight x)⁻¹ := by
    intro x hx
    have hbd := (norm_sq_projXY_le_max_vertices ha hb hc).2.2.1 x hx
    refine hpEps x ?_
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (max (‖projXY a.1‖ ^ 2) (max (‖projXY b.1‖ ^ 2) (‖projXY c.1‖ ^ 2))) :=
          Real.sqrt_le_sqrt hbd
  refine ⟨⟨fun j ↦ upperHemiSphereMap (z j), fun j ↦ w j / hemiHeight (z j)⟩,
    fun j ↦ div_pos (hw_pos j) (hemiHeight_pos_of_mem_ball (hTperp_ball (hz_mem j))),
    hz_nodes, ?_, ?_⟩
  · intro α β γ hdeg hγ
    exact near_algebraic_eq_one_exact_of_odd ha hb hc z w hz_mem
      (fun q hq ↦ hex_comb q (hq.trans (Nat.le_add_right n m))) hdeg hγ
  · intro f hf
    exact near_algebraic_eq_one_error_le ha hb hc hε0.le hε1 z w (fun j ↦ (hw_pos j).le) hz_mem
      hex_comb pEps hpEps_deg hpEps_on hf
where
  linearIndependent_pair_northPole_of_posCone_aux {p q r : Metric.sphere (0 : E3) 1}
      (hli : LinearIndependent ℝ ![p.1, q.1, r.1])
      (hN : northPole ∈ InnerProductGeometry.sphericalTriangle p q r) :
      LinearIndependent ℝ ![p.1, q.1, (northPole : E3)] := by
    rw [sphericalTriangle_eq_posCone hli, mem_ofPred_eq] at hN
    rcases hN with ⟨α₁, α₂, α₃, hα1, hα2, hα3, hN_eq⟩
    let vN : E3 := α₁ • p.1 + α₂ • q.1 + α₃ • r.1
    have hvN_eq : vN = α₁ • p.1 + α₂ • q.1 + α₃ • r.1 := rfl
    have hvn_pos : 0 < ‖vN‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h1 : ‖(northPole : E3)‖ = 1 := norm_eq_of_mem_sphere northPole
      rw [← hvN_eq] at hN_eq
      rw [hN_eq, h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
      norm_num at h1
    let β₁ := ‖vN‖⁻¹ * α₁
    let β₂ := ‖vN‖⁻¹ * α₂
    let β₃ := ‖vN‖⁻¹ * α₃
    have hβ3 : β₃ ≠ 0 := (mul_pos (inv_pos.mpr hvn_pos) hα3).ne'
    have hN_lin : (northPole : E3) = β₁ • p.1 + β₂ • q.1 + β₃ • r.1 := by
      rw [hN_eq]
      simp only [vN, β₁, β₂, β₃, smul_add, smul_smul]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb :
        ∑ i : Fin 3, ![g 0 + g 2 * β₁, g 1 + g 2 * β₂, g 2 * β₃] i • ![p.1, q.1, r.1] i = 0 := by
      calc ∑ i : Fin 3, ![g 0 + g 2 * β₁, g 1 + g 2 * β₂, g 2 * β₃] i • ![p.1, q.1, r.1] i
          = (g 0 + g 2 * β₁) • p.1 + (g 1 + g 2 * β₂) • q.1 + (g 2 * β₃) • r.1 := by
            rw [Fin.sum_univ_three]; rfl
        _ = g 0 • p.1 + g 1 • q.1 + g 2 • (β₁ • p.1 + β₂ • q.1 + β₃ • r.1) := by module
        _ = g 0 • p.1 + g 1 • q.1 + g 2 • (northPole : E3) := by rw [← hN_lin]
        _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hg
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hcomb
    have hg2 : g 2 = 0 := (mul_eq_zero.mp (hcoeff 2)).resolve_right hβ3
    have hc0 : g 0 + g 2 * β₁ = 0 := hcoeff 0
    have hc1 : g 1 + g 2 * β₂ = 0 := hcoeff 1
    have hg0 : g 0 = 0 := by rw [hg2, zero_mul, add_zero] at hc0; exact hc0
    have hg1 : g 1 = 0 := by rw [hg2, zero_mul, add_zero] at hc1; exact hc1
    intro i
    fin_cases i <;> simp [hg0, hg1, hg2]

end NearAlgebraicCubature

/-! ### 3. Carathéodory–Tchakaloff Discrete Measure Compression -/

section CaratheodoryTchakaloff

/-- **Carathéodory–Tchakaloff discrete measure compression (`sphpoly.tex` lines 251–253)**:
given any nonempty finite positive spherical quadrature rule `Q : SphericalQuadratureRule κ`,
there exists a positive rule `Q' : SphericalQuadratureRule (Fin N)` with `1 ≤ N ≤ (n + 1) ^ 2`
whose nodes are drawn from `Set.range Q.nodes` and whose quadrature functional agrees identically
with `Q` on all polynomials of total degree at most `n`. -/
theorem exists_caratheodoryTchakaloff_compression {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Quadrature.SphericalQuadratureRule κ) (hpos : Q.IsPositive) (n : ℕ) :
    ∃ (N : ℕ) (Q' : Quadrature.SphericalQuadratureRule (Fin N)),
      1 ≤ N ∧ N ≤ (n + 1) ^ 2 ∧ Q'.IsPositive ∧
      (∀ i : Fin N, ∃ k : κ, Q'.nodes i = Q.nodes k) ∧
      (∑ i : Fin N, Q'.weights i = ∑ k : κ, Q.weights k) ∧
      (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n →
        ∑ i : Fin N, Q'.weights i * MvPolynomial.eval (Q'.nodes i).1 p =
          ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 p) := by
  classical
  let W : ℝ := ∑ k : κ, Q.weights k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hpos k) Finset.univ_nonempty
  let X := Set.range Q.nodes
  have hX_fin : X.Finite := Set.finite_range Q.nodes
  have hX_comp : IsCompact X := hX_fin.isCompact
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  let probWeights : κ → ℝ := fun k ↦ Q.weights k / W
  have hpw_nonneg (k : κ) : 0 ≤ probWeights k := div_nonneg (hpos k).le hW_pos.le
  have hpw_sum : ∑ k : κ, probWeights k = 1 := by
    simp only [probWeights, ← Finset.sum_div]
    exact div_self hW_pos.ne'
  let μ : Measure X :=
    Measure.sum fun k : κ ↦ ENNReal.ofReal (probWeights k) •
      Measure.dirac ⟨Q.nodes k, Set.mem_range_self k⟩
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    calc μ Set.univ
        = ∑' k : κ, (ENNReal.ofReal (probWeights k) •
            Measure.dirac (⟨Q.nodes k, Set.mem_range_self k⟩ : X)) Set.univ :=
          Measure.sum_apply _ MeasurableSet.univ
      _ = ∑ k : κ, ENNReal.ofReal (probWeights k) *
            (Measure.dirac (⟨Q.nodes k, Set.mem_range_self k⟩ : X)) Set.univ := by
          rw [tsum_fintype]
          simp [smul_apply]
      _ = ∑ k : κ, ENNReal.ofReal (probWeights k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Measure.dirac_apply' _ MeasurableSet.univ]
      _ = ENNReal.ofReal (∑ k : κ, probWeights k) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hpw_nonneg k).symm
      _ = 1 := by rw [hpw_sum, ENNReal.ofReal_one]
  let res : Quadrature.spherePolySubmodule n →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun f ↦
        ⟨fun x ↦ f.1 x.1,
          (Quadrature.continuous_of_mem_spherePolySubmodule f.2).comp continuous_subtype_val⟩
      map_add' := fun f g ↦ by ext x; rfl
      map_smul' := fun c f ↦ by ext x; rfl }
  let V : Submodule ℝ C(X, ℝ) := LinearMap.range res
  have : FiniteDimensional ℝ (Quadrature.spherePolySubmodule n) :=
    finiteDimensional_spherePolySubmodule n
  have : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range res
  have hdim_le : Module.finrank ℝ V ≤ (n + 1) ^ 2 :=
    (LinearMap.finrank_range_le res).trans (finrank_spherePolySubmodule n).le
  have h1_mem : (1 : C(X, ℝ)) ∈ V := by
    refine ⟨⟨fun _ ↦ 1, Quadrature.one_mem_spherePolySubmodule n⟩, ?_⟩
    ext x
    rfl
  obtain ⟨N, nodes, weights, hN1, hN_le, hw_pos, hw_sum1, hexact⟩ :=
    Quadrature.exists_pos_exactQuadrature_of_one_mem (μ := μ) V h1_mem
  let Q' : Quadrature.SphericalQuadratureRule (Fin N) :=
    ⟨fun i ↦ (nodes i).1, fun i ↦ W * weights i⟩
  have hQ'_pos : Q'.IsPositive := fun i ↦ mul_pos hW_pos (hw_pos i)
  have hQ'_nodes : ∀ i : Fin N, ∃ k : κ, Q'.nodes i = Q.nodes k := fun i ↦ by
    rcases (nodes i).2 with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  have hQ'_sum : ∑ i : Fin N, Q'.weights i = ∑ k : κ, Q.weights k := by
    change ∑ i : Fin N, W * weights i = W
    rw [← Finset.mul_sum, hw_sum1, mul_one]
  refine ⟨N, Q', hN1, hN_le.trans hdim_le, hQ'_pos, hQ'_nodes, hQ'_sum, fun p hp ↦ ?_⟩
  have hp_mem : (fun u : Metric.sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p) ∈
      Quadrature.spherePolySubmodule n :=
    Quadrature.mem_spherePolySubmodule_iff.mpr ⟨p, hp, fun _ ↦ rfl⟩
  let g : C(X, ℝ) := res ⟨_, hp_mem⟩
  have hg_mem : g ∈ V := ⟨⟨_, hp_mem⟩, rfl⟩
  have hq := hexact.apply hg_mem
  have hint_g : ∫ x, g x ∂μ =
      ∑ k : κ, probWeights k * g ⟨Q.nodes k, Set.mem_range_self k⟩ := by
    rw [integral_sum_dirac (fun k ↦ ENNReal.ofReal_ne_top), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hpw_nonneg k), smul_eq_mul]
  have hg_eval (u : X) : g u = MvPolynomial.eval u.1.1 p := rfl
  have hq_eq : ∑ i : Fin N, weights i * MvPolynomial.eval (nodes i).1.1 p =
      ∑ k : κ, probWeights k * MvPolynomial.eval (Q.nodes k).1 p := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hg_eval] using hq.trans hint_g
  have hscaled := congrArg (fun t : ℝ ↦ W * t) hq_eq
  rw [Finset.mul_sum, Finset.mul_sum] at hscaled
  calc ∑ i : Fin N, Q'.weights i * MvPolynomial.eval (Q'.nodes i).1 p
      = ∑ i : Fin N, W * (weights i * MvPolynomial.eval (nodes i).1.1 p) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change W * weights i * MvPolynomial.eval (nodes i).1.1 p = _
          ring
    _ = ∑ k : κ, W * (probWeights k * MvPolynomial.eval (Q.nodes k).1 p) := hscaled
    _ = ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 p := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [probWeights]
          rw [← mul_assoc, mul_div_cancel₀ _ hW_pos.ne']

/-- **Carathéodory–Tchakaloff rule compression on a spherical domain `Ω`**:
if `Q : SphericalQuadratureRule κ` (`[Nonempty κ]`) is a positive degree-`n` exact rule with
internal nodes in `Ω`, then there exists a compressed positive rule
`Q' : SphericalQuadratureRule (Fin N)` with `1 ≤ N ≤ (n + 1) ^ 2`, internal nodes in `Ω` (drawn from
`Set.range Q.nodes`), and exactness of degree `n` on `Ω`. -/
theorem exists_caratheodoryTchakaloff_compression_of_isExactOfDegreeOn
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (Metric.sphere (0 : E3) 1)} {n : ℕ}
    (hpos : Q.IsPositive) (hnodes : HasNodesIn Q Ω) (hexact : IsExactOfDegreeOn Q Ω n) :
    ∃ (N : ℕ) (Q' : Quadrature.SphericalQuadratureRule (Fin N)),
      1 ≤ N ∧ N ≤ (n + 1) ^ 2 ∧ Q'.IsPositive ∧ HasNodesIn Q' Ω ∧
      (∀ i : Fin N, ∃ k : κ, Q'.nodes i = Q.nodes k) ∧
      IsExactOfDegreeOn Q' Ω n := by
  obtain ⟨N, Q', hN1, hN_le, hpos', hsub, -, hmom⟩ :=
    exists_caratheodoryTchakaloff_compression Q hpos n
  refine ⟨N, Q', hN1, hN_le, hpos', fun i ↦ ?_, hsub, fun p hp ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hsub i
    rw [hk]
    exact hnodes k
  · rw [hmom p hp, hexact p hp]

/-- **Sharpness witness (nonempty index set)**: an empty `Fin 0` quadrature rule cannot match
a strictly positive quadrature weight sum on constants (`1 : MvPolynomial (Fin 3) ℝ`). -/
theorem not_caratheodoryTchakaloff_empty_rule :
    ¬ ∃ Q' : Quadrature.SphericalQuadratureRule (Fin 0),
      IsExactOfDegreeOn Q' Set.univ 0 := by
  rintro ⟨Q', hQ'⟩
  have h1 := hQ' 1 (by simp)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, map_one] at h1
  rw [setIntegral_const, smul_eq_mul, mul_one,
    EuclideanGeometry.toSphere_volume_finThree_real_univ] at h1
  linarith [Real.pi_pos]

/-- **Sharpness witness (weight positivity)**: a two-node `±e₂` rule with weights `(-1, 1)` fails
`SphericalQuadratureRule.IsPositive` even though its weights sum to `0` and vanish on constants. -/
theorem not_isPositive_signed_compression_witness :
    ¬ (⟨fun k : Fin 2 ↦ EuclideanGeometry.lebedevAxialNodes (if k = 0 then 4 else 5),
        fun k : Fin 2 ↦ if k = 0 then (-1 : ℝ) else 1⟩ :
      Quadrature.SphericalQuadratureRule (Fin 2)).IsPositive := by
  intro h
  have h0 := h 0
  norm_num at h0

end CaratheodoryTchakaloff

end Papers.arxiv_2403_05733

end
