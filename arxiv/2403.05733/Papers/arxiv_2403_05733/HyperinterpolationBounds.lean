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

public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import Papers.arxiv_2403_05733.PolynomialDimAndQR
public import Papers.arxiv_2403_05733.SectorAndTchakaloff

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Open-Set Vanishing on $S^2$, Domain QR Basis, and Hyperinterpolation Error Bounds

Formalization of open-set polynomial determination on $S^2$, domain quadrature exactness and
orthonormal QR bases over spherical domains $\Omega \subseteq S^2$, and the classical $L^2(\Omega)$
and $L^\infty(\Omega)$ hyperinterpolation error bounds with the Lebesgue constant from Section 3 of
Alvise Sommariva, "Numerical cubature and hyperinterpolation over Spherical Polygons"
(`arXiv:2403.05733`, `sphpoly.tex`):

1. **Open-set polynomial vanishing on $S^2$**: a trivariate real polynomial vanishing on a nonempty
   open subset of $S^2$ vanishes on all of $S^2$.
2. **Domain quadrature exactness, $\mathbb{P}_n(\Omega)$-determination, and $\Omega$-QR basis**:
   restriction of degree-$2n$ exactness to `volume.toSphere.restrict Ω`, determination on
   domains with nonempty interior (including `liftedPolygonRegion`), filtration span equality for
   discrete- or $L^2(\Omega)$-orthonormal triangular bases, and domain QR orthonormalization.
3. **Hyperinterpolation bounds and Lebesgue constant**: `domainSupNorm`, `bestApproxError` with
   existence of best approximants on compact domains with nonempty interior,
   `lebesgueKernelSum` and `lebesgueConstant`, operator-norm characterization, and the
   $L^2(\Omega)$ and $L^\infty(\Omega)$ hyperinterpolation error bounds.

## Main declarations

* `Papers.arxiv_2403_05733.eqOn_sphere_zero_of_eqOn_open`,
  `Papers.arxiv_2403_05733.spherePolySubmodule_eqOn_open_eq_zero`.
* `Papers.arxiv_2403_05733.isQuadratureExactOn_restrict_of_isExactOfDegreeOn`,
  `Papers.arxiv_2403_05733.isNodeDetermining_of_isExactOfDegreeOn`,
  `Papers.arxiv_2403_05733.isNodeDetermining_liftedPolygonRegion`,
  `Papers.arxiv_2403_05733.linearIndependent_of_isQuadOrthonormal`,
  `Papers.arxiv_2403_05733.span_filter_le_of_isQuadOrthonormal_triangular`,
  `Papers.arxiv_2403_05733.linearIndependent_of_l2_orthonormal`,
  `Papers.arxiv_2403_05733.span_filter_le_of_l2_orthonormal_triangular`,
  `Papers.arxiv_2403_05733.sphericalQRBasis_domain_orthonormal_and_degree`.
* `Papers.arxiv_2403_05733.domainSupNorm`, `Papers.arxiv_2403_05733.bestApproxError`,
  `Papers.arxiv_2403_05733.exists_bestApprox_of_isCompact_nonempty_interior`,
  `Papers.arxiv_2403_05733.lebesgueKernelSum`, `Papers.arxiv_2403_05733.lebesgueConstant`,
  `Papers.arxiv_2403_05733.hyperinterp_eq_self_of_mem_spherePolySubmodule`,
  `Papers.arxiv_2403_05733.hyperinterp_l2_error_le`,
  `Papers.arxiv_2403_05733.domainSupNorm_hyperinterp_le`,
  `Papers.arxiv_2403_05733.lebesgueConstant_eq_sSup_opNorm`,
  `Papers.arxiv_2403_05733.hyperinterp_sup_error_le`.

## Source correspondence

* `sphpoly.tex` (`Section 3`): QR orthonormal basis construction
  on $\Omega$, triangular degree preservation, classical $L^2(\Omega)$ and $L^\infty(\Omega)$
  hyperinterpolation error bounds, and Lebesgue constant characterization.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Open-Set Polynomial Vanishing on $S^2$ -/

section OpenSetVanishing

private lemma eval_sphere_split (q : MvPolynomial (Fin 3) ℝ) (u : Metric.sphere (0 : E3) 1) :
    let qOdd : MvPolynomial (Fin 2) ℝ :=
      ∑ m ∈ q.support.filter (fun m ↦ Odd (m 2)),
        MvPolynomial.C (q.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
    let qEven : MvPolynomial (Fin 2) ℝ :=
      ∑ m ∈ q.support.filter (fun m ↦ Even (m 2)),
        MvPolynomial.C (q.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
    MvPolynomial.eval u.1 q =
      u.1 2 * MvPolynomial.eval (projXY u.1) qOdd + MvPolynomial.eval (projXY u.1) qEven := by
  classical
  intro qOdd qEven
  have hu_sq : u.1 2 ^ 2 = 1 - u.1 0 ^ 2 - u.1 1 ^ 2 := by
    have hnorm : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
      have h1 : ‖u.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    linarith
  have hpart :
      MvPolynomial.eval u.1 q =
        (∑ m ∈ q.support.filter (fun m ↦ Odd (m 2)),
            q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2)) +
          (∑ m ∈ q.support.filter (fun m ↦ Even (m 2)),
            q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2)) := by
    rw [MvPolynomial.eval_eq']
    have hterm (m : Fin 3 →₀ ℕ) :
        q.coeff m * ∏ i : Fin 3, u.1 i ^ m i =
          q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2) := by
      rw [Fin.prod_univ_three, mul_assoc]
    simp_rw [hterm]
    have hs := Finset.sum_filter_add_sum_filter_not q.support (fun m ↦ Odd (m 2))
      (fun m ↦ q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2))
    have hnot :
        (q.support.filter fun m ↦ ¬ Odd (m 2)) = q.support.filter (fun m ↦ Even (m 2)) := by
      ext m
      simp [Nat.not_odd_iff_even]
    rw [hnot] at hs
    exact hs.symm
  have hOdd_eq :
      (∑ m ∈ q.support.filter (fun m ↦ Odd (m 2)),
          q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2)) =
        u.1 2 * MvPolynomial.eval (projXY u.1) qOdd := by
    dsimp only [qOdd]
    rw [_root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases (Finset.mem_filter.mp hm).2 with ⟨k, hk⟩
    have hdiv : m 2 / 2 = k := by omega
    simp only [map_mul, MvPolynomial.eval_C, eval_bivarHemiFactorPoly, projXY_apply_zero,
      projXY_apply_one, hdiv]
    rw [hk, pow_succ, pow_mul, ← hu_sq]
    ring
  have hEven_eq :
      (∑ m ∈ q.support.filter (fun m ↦ Even (m 2)),
          q.coeff m * (u.1 0 ^ m 0 * u.1 1 ^ m 1 * u.1 2 ^ m 2)) =
        MvPolynomial.eval (projXY u.1) qEven := by
    dsimp only [qEven]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases even_iff_exists_two_mul.mp (Finset.mem_filter.mp hm).2 with ⟨k, hk⟩
    have hdiv : m 2 / 2 = k := by omega
    simp only [map_mul, MvPolynomial.eval_C, eval_bivarHemiFactorPoly, projXY_apply_zero,
      projXY_apply_one, hdiv]
    rw [hk, pow_mul, ← hu_sq]
  rw [hpart, hOdd_eq, hEven_eq]

private lemma mvPoly_finOne_eq_zero_of_eqOn_Ioo {Q : MvPolynomial (Fin 1) ℝ} {r : ℝ} (hr : 0 < r)
    (hQ : ∀ y ∈ Set.Ioo (-r) r, MvPolynomial.eval (fun _ ↦ y) Q = 0) : Q = 0 := by
  let p : Polynomial ℝ := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) Q
  have hinf : Set.Infinite { y : ℝ | p.IsRoot y } := by
    refine (Set.Ioo_infinite (neg_lt_self hr)).mono fun y hy ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    change p.eval₂ (RingHom.id ℝ) y = 0
    have hev := MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℝ) (σ := Fin 1)
      (f := Q) (φ := RingHom.id ℝ) (a := y)
    simpa [p, MvPolynomial.eval] using hev.trans (hQ y hy)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  exact (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective (by simpa [p] using hp0)

private lemma mvPoly_finTwo_eq_zero_of_eqOn_ball {R : MvPolynomial (Fin 2) ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ w ∈ Metric.ball (0 : E2) δ, MvPolynomial.eval w R = 0) : R = 0 := by
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let P : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 R
  have hmem_ball (x y : ℝ) (hx : x ∈ Set.Ioo (-r) r) (hy : y ∈ Set.Ioo (-r) r) :
      WithLp.toLp 2 ![x, y] ∈ Metric.ball (0 : E2) δ := by
    rw [mem_ball_zero_iff]
    have hx_abs : |x| < r := abs_lt.mpr hx
    have hy_abs : |y| < r := abs_lt.mpr hy
    have hsq : ‖(WithLp.toLp 2 ![x, y] : E2)‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hx2 : x ^ 2 < r ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
      have hy2 : y ^ 2 < r ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have hdr : 2 * r ^ 2 < δ ^ 2 := by dsimp [r]; nlinarith
      dsimp
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y] : E2)]
  have hP_eval (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      P.map (MvPolynomial.eval (fun _ : Fin 1 ↦ y)) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine (Set.Ioo_infinite (neg_lt_self hr)).mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← MvPolynomial.eval_eq_eval_mv_eval']
    have hcons : (Fin.cons x (fun _ : Fin 1 ↦ y) : Fin 2 → ℝ) =
        (WithLp.toLp 2 ![x, y] : E2) := by
      ext i
      fin_cases i <;> rfl
    rw [hcons]
    exact hR _ (hmem_ball x y hx hy)
  have hP0 : P = 0 := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
    simp only [Polynomial.coeff_zero]
    refine mvPoly_finOne_eq_zero_of_eqOn_Ioo hr fun y hy ↦ ?_
    have hk := congrArg (fun f : Polynomial ℝ ↦ f.coeff k) (hP_eval y hy)
    simpa [Polynomial.coeff_map] using hk
  exact (MvPolynomial.finSuccEquiv ℝ 1).injective (by simpa [P] using hP0)

private lemma eq_zero_of_one_sub_sq_mul_sq_eq_sq {a b : Polynomial ℝ}
    (h : (1 - Polynomial.X ^ 2) * a ^ 2 = b ^ 2) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, eq_comm,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at h
    exact ⟨rfl, h⟩
  · exfalso
    have hp1_ne : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
      intro h0
      have h0' := congrArg (Polynomial.eval 0) h0
      simp at h0'
    have hlhs_ne : (1 - Polynomial.X ^ 2) * a ^ 2 ≠ 0 :=
      mul_ne_zero hp1_ne (pow_ne_zero 2 ha)
    have hb_ne : b ≠ 0 := by
      intro hb
      rw [hb, zero_pow (by norm_num)] at h
      exact hlhs_ne h
    have hp1_fac :
        (1 - Polynomial.X ^ 2 : Polynomial ℝ) = -(Polynomial.X + 1) * (Polynomial.X - 1) := by
      ring
    have hrm_fac : Polynomial.rootMultiplicity 1 (-(Polynomial.X + 1) : Polynomial ℝ) = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero ?_
      rw [Polynomial.IsRoot.def]
      norm_num
    have hrm_p1 : Polynomial.rootMultiplicity 1 (1 - Polynomial.X ^ 2 : Polynomial ℝ) = 1 := by
      rw [hp1_fac, Polynomial.rootMultiplicity_mul (hp1_fac ▸ hp1_ne), hrm_fac, zero_add]
      simpa using (Polynomial.rootMultiplicity_X_sub_C :
        Polynomial.rootMultiplicity (1 : ℝ) (Polynomial.X - Polynomial.C 1) = _)
    have hrm_lhs :
        Polynomial.rootMultiplicity 1 ((1 - Polynomial.X ^ 2) * a ^ 2) =
          1 + 2 * Polynomial.rootMultiplicity 1 a := by
      rw [Polynomial.rootMultiplicity_mul hlhs_ne, hrm_p1, sq,
        Polynomial.rootMultiplicity_mul (mul_ne_zero ha ha)]
      omega
    have hrm_rhs :
        Polynomial.rootMultiplicity 1 (b ^ 2) = 2 * Polynomial.rootMultiplicity 1 b := by
      rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hb_ne hb_ne)]
      omega
    have hrm_eq := congrArg (Polynomial.rootMultiplicity 1) h
    rw [hrm_lhs, hrm_rhs] at hrm_eq
    omega

/-- **Open-set polynomial vanishing on $S^2$**: any trivariate real polynomial vanishing on a
nonempty open subset of the unit sphere `S² ⊆ E3` vanishes identically on all of `S²`. -/
theorem eqOn_sphere_zero_of_eqOn_open {p : MvPolynomial (Fin 3) ℝ}
    {U : Set (Metric.sphere (0 : E3) 1)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hp : ∀ u ∈ U, MvPolynomial.eval u.1 p = 0) :
    ∀ u : Metric.sphere (0 : E3) 1, MvPolynomial.eval u.1 p = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨e, he⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
    (𝕜 := ℝ) x₀.2 northPole.2
  let U' : Set (Metric.sphere (0 : E3) 1) := (e.symm.sphereHomeomorph 1) ⁻¹' U
  have hU'_open : IsOpen U' := hU_open.preimage (e.symm.sphereHomeomorph 1).continuous
  have hN_U' : northPole ∈ U' := by
    rw [Set.mem_preimage]
    have hback : e.symm.sphereHomeomorph 1 northPole = x₀ := by
      apply Subtype.ext
      rw [LinearIsometryEquiv.coe_sphereHomeomorph_apply, ← he,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [hback]
  let g : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i ↦
    ∑ k : Fin 3, MvPolynomial.C (e.symm (WithLp.toLp 2 (Pi.single k 1)) i) * MvPolynomial.X k
  let q : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval g p
  have hq_eval (y : E3) : MvPolynomial.eval y q = MvPolynomial.eval (e.symm y) p := by
    have hbasis : y = ∑ k : Fin 3, y k • (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : E3) := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three]
    have hcomp : (fun i : Fin 3 ↦ MvPolynomial.eval y (g i)) = e.symm y := by
      ext i
      calc MvPolynomial.eval y (g i)
          = ∑ k : Fin 3, e.symm (WithLp.toLp 2 (Pi.single k (1 : ℝ))) i * y k := by
              simp [g]
        _ = (∑ k : Fin 3, y k • e.symm (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) i := by
              simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
                smul_eq_mul]
              refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = (e.symm y) i := by
              conv_rhs => rw [hbasis, _root_.map_sum]
              simp
    have haeval : ∀ P : MvPolynomial (Fin 3) ℝ,
        MvPolynomial.eval y (MvPolynomial.aeval g P) =
          MvPolynomial.eval (fun i : Fin 3 ↦ MvPolynomial.eval y (g i)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X P i ih => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]
    rw [← hcomp]
    exact haeval p
  have hq_U' : ∀ u ∈ U', MvPolynomial.eval u.1 q = 0 := by
    intro u hu
    rw [hq_eval]
    have hu_eq : e.symm u.1 = (e.symm.sphereHomeomorph 1 u).1 :=
      (LinearIsometryEquiv.coe_sphereHomeomorph_apply e.symm 1 u).symm
    rw [hu_eq]
    exact hp (e.symm.sphereHomeomorph 1 u) hu
  have hN_eq : upperHemiSphereMap (0 : E2) = northPole := by
    apply Subtype.ext
    rw [coe_upperHemiSphereMap_of_mem_closedBall (mem_closedBall_self zero_le_one)]
    ext i
    fin_cases i <;> simp [northPole_def, hemiHeight_apply]
  have hpre_open : IsOpen (upperHemiSphereMap ⁻¹' U') :=
    hU'_open.preimage continuous_upperHemiSphereMap
  have h0_mem : (0 : E2) ∈ upperHemiSphereMap ⁻¹' U' := by
    rw [Set.mem_preimage, hN_eq]
    exact hN_U'
  obtain ⟨δ₀, hδ₀_pos, hball0⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  let qOdd : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ q.support.filter (fun m ↦ Odd (m 2)),
      MvPolynomial.C (q.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
  let qEven : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ q.support.filter (fun m ↦ Even (m 2)),
      MvPolynomial.C (q.coeff m) * bivarHemiFactorPoly (m 0) (m 1) (m 2 / 2)
  let R : MvPolynomial (Fin 2) ℝ :=
    (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) * qOdd ^ 2 - qEven ^ 2
  have hR_van : ∀ w ∈ Metric.ball (0 : E2) δ, MvPolynomial.eval w R = 0 := by
    intro w hw
    have hw_U' : upperHemiSphereMap w ∈ U' :=
      hball0 (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hw_ball1 : w ∈ Metric.ball (0 : E2) 1 := Metric.ball_subset_ball hδ_le hw
    have hw_cball : w ∈ Metric.closedBall (0 : E2) 1 := ball_subset_closedBall hw_ball1
    have hsplit := eval_sphere_split q (upperHemiSphereMap w)
    have hcoe : (upperHemiSphereMap w : E3) = upperHemiMap w :=
      coe_upperHemiSphereMap_of_mem_closedBall hw_cball
    have hproj : projXY (upperHemiSphereMap w).1 = w := by
      rw [hcoe, projXY_upperHemiMap]
    have htwo : (upperHemiSphereMap w).1 2 = hemiHeight w := by
      rw [hcoe, upperHemiMap_apply_two]
    have hsum0 : hemiHeight w * MvPolynomial.eval w qOdd + MvPolynomial.eval w qEven = 0 := by
      have h0 := hq_U' (upperHemiSphereMap w) hw_U'
      dsimp only at hsplit
      rwa [hproj, htwo, h0, eq_comm] at hsplit
    have hsq_height : hemiHeight w ^ 2 = 1 - w 0 ^ 2 - w 1 ^ 2 := by
      rw [hemiHeight_sq_of_mem_closedBall hw_cball, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      ring
    have heq_sq : (hemiHeight w * MvPolynomial.eval w qOdd) ^ 2 =
        (-MvPolynomial.eval w qEven) ^ 2 := by
      rw [eq_neg_of_add_eq_zero_left hsum0]
    simp only [R, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X]
    rw [← hsq_height]
    linarith [heq_sq]
  have hR_zero : R = 0 := mvPoly_finTwo_eq_zero_of_eqOn_ball hδ_pos hR_van
  have hpoly_id : (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) * qOdd ^ 2 = qEven ^ 2 :=
    sub_eq_zero.mp hR_zero
  have hline : ∀ (w₀ : E2), ‖w₀‖ = 1 → ∀ r : ℝ,
      MvPolynomial.eval (r • w₀) qOdd = 0 ∧ MvPolynomial.eval (r • w₀) qEven = 0 := by
    intro w₀ hw₀ r
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
      MvPolynomial.aeval (fun i : Fin 2 ↦ Polynomial.C (w₀ i) * Polynomial.X)
    let a : Polynomial ℝ := φ qOdd
    let b : Polynomial ℝ := φ qEven
    have hw₀_sq : w₀ 0 ^ 2 + w₀ 1 ^ 2 = 1 := by
      have h1 : ‖w₀‖ ^ 2 = 1 := by rw [hw₀, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have hfac : φ (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) = 1 - Polynomial.X ^ 2 := by
      simp only [φ, map_sub, map_one, map_pow, MvPolynomial.aeval_X]
      have hc : (Polynomial.C (w₀ 0) * Polynomial.X) ^ 2 +
          (Polynomial.C (w₀ 1) * Polynomial.X) ^ 2 = Polynomial.X ^ 2 := by
        calc (Polynomial.C (w₀ 0) * Polynomial.X) ^ 2 +
              (Polynomial.C (w₀ 1) * Polynomial.X) ^ 2
            = Polynomial.C (w₀ 0 ^ 2 + w₀ 1 ^ 2) * Polynomial.X ^ 2 := by
                simp only [mul_pow, map_add, map_pow]
                ring
          _ = Polynomial.X ^ 2 := by rw [hw₀_sq, map_one, one_mul]
      linear_combination -hc
    have hpoly_eq : (1 - Polynomial.X ^ 2) * a ^ 2 = b ^ 2 := by
      have hid := congrArg φ hpoly_id
      simp only [map_mul, map_pow, hfac] at hid
      exact hid
    obtain ⟨ha0, hb0⟩ := eq_zero_of_one_sub_sq_mul_sq_eq_sq hpoly_eq
    have heval_ray (P : MvPolynomial (Fin 2) ℝ) :
        MvPolynomial.eval (r • w₀) P = (φ P).eval r := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add P₁ P₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
      | mul_X P i ih =>
        simp only [map_mul, MvPolynomial.eval_X, φ, MvPolynomial.aeval_X, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, PiLp.smul_apply, smul_eq_mul] at ih ⊢
        rw [ih]
        ring
    refine ⟨?_, ?_⟩
    · rw [heval_ray]
      change a.eval r = 0
      rw [ha0, Polynomial.eval_zero]
    · rw [heval_ray]
      change b.eval r = 0
      rw [hb0, Polynomial.eval_zero]
  have hvan_E2 (w : E2) : MvPolynomial.eval w qOdd = 0 ∧ MvPolynomial.eval w qEven = 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      let e0 : E2 := WithLp.toLp 2 ![1, 0]
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          norm_num [e0]
        nlinarith [norm_nonneg e0]
      simpa using hline e0 he0_norm 0
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let w₀ : E2 := ‖w‖⁻¹ • w
      have hw₀_norm : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hw_eq : ‖w‖ • w₀ = w := smul_inv_smul₀ hnorm_pos.ne' w
      simpa [hw_eq] using hline w₀ hw₀_norm ‖w‖
  have hq_all (v : Metric.sphere (0 : E3) 1) : MvPolynomial.eval v.1 q = 0 := by
    have hsplit := eval_sphere_split q v
    dsimp only at hsplit
    rw [(hvan_E2 (projXY v.1)).1, (hvan_E2 (projXY v.1)).2, mul_zero, add_zero] at hsplit
    exact hsplit
  intro u
  let v : Metric.sphere (0 : E3) 1 := e.sphereHomeomorph 1 u
  have hv_back : e.symm v.1 = u.1 := by
    rw [LinearIsometryEquiv.coe_sphereHomeomorph_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← hv_back, ← hq_eval]
  exact hq_all v

/-- Any polynomial function `f ∈ Quadrature.spherePolySubmodule n` vanishing on a nonempty open
subset `U ⊆ S²` is identically zero on `S²`. -/
theorem spherePolySubmodule_eqOn_open_eq_zero {n : ℕ}
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : f ∈ Quadrature.spherePolySubmodule n)
    {U : Set (Metric.sphere (0 : E3) 1)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hzero : ∀ u ∈ U, f u = 0) : f = 0 := by
  rcases Quadrature.mem_spherePolySubmodule_iff.mp hf with ⟨p, _, hfeq⟩
  have hp_U : ∀ u ∈ U, MvPolynomial.eval u.1 p = 0 := fun u hu ↦ by
    rw [← hfeq u]
    exact hzero u hu
  ext u
  rw [hfeq u, Pi.zero_apply]
  exact eqOn_sphere_zero_of_eqOn_open hU_open hU_ne hp_U u

end OpenSetVanishing

/-! ### Section 2: Domain Exactness, $\mathbb{P}_n(\Omega)$-Determination, and QR Basis -/

section DomainQRBasis

/-- **Domain quadrature exactness bridge**: if `Q` is exact of degree `L` on `Ω ⊆ S²`, then
`(Q.weights, Q.nodes)` is quadrature-exact for `volume.toSphere.restrict Ω` on
`Quadrature.spherePolySubmodule d` whenever `2 * d ≤ L`. -/
theorem isQuadratureExactOn_restrict_of_isExactOfDegreeOn {κ : Type*} [Fintype κ]
    {L d : ℕ} {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hQ : IsExactOfDegreeOn Q Ω L) (hd : 2 * d ≤ L) :
    Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      ((volume : Measure E3).toSphere.restrict Ω) (Quadrature.spherePolySubmodule d) := by
  intro u hu v hv
  rcases Quadrature.mem_spherePolySubmodule_iff.mp hu with ⟨p, hp, hup⟩
  rcases Quadrature.mem_spherePolySubmodule_iff.mp hv with ⟨q, hq, hvq⟩
  have hcont : Continuous (fun x : Metric.sphere (0 : E3) 1 ↦ u x * v x) :=
    (Quadrature.continuous_of_mem_spherePolySubmodule hu).mul
      (Quadrature.continuous_of_mem_spherePolySubmodule hv)
  refine ⟨(hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).integrableOn, ?_⟩
  have hdeg : (p * q).totalDegree ≤ L := (MvPolynomial.totalDegree_mul p q).trans (by omega)
  have hexact := hQ (p * q) hdeg
  have hlhs : Quadrature.quadInner Q.weights Q.nodes u v =
      ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 (p * q) := by
    rw [Quadrature.quadInner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← hup (Q.nodes k), ← hvq (Q.nodes k), mul_assoc]
  have hrhs :
      (∫ x in Ω, MvPolynomial.eval x.1 (p * q) ∂(volume : Measure E3).toSphere) =
        ∫ x in Ω, u x * v x ∂(volume : Measure E3).toSphere :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [map_mul, ← hup x, ← hvq x])
  rw [hlhs, hexact, hrhs]

/-- **$\mathbb{P}_n(\Omega)$-determination**: if `(interior Ω).Nonempty` and `Q` is exact of
degree `2 * n` on `Ω`, then `Q.nodes` is `P`-determining for `sphericalHarmonicTriangularBasis n`.
-/
theorem isNodeDetermining_of_isExactOfDegreeOn {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)} {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hΩ_int : (interior Ω).Nonempty) (hQ : IsExactOfDegreeOn Q Ω (2 * n)) :
    IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) := by
  rw [isNodeDetermining_iff]
  intro c₁ c₂ hce
  have hdiff : ∀ i : Fin M,
      ∑ j : Fin ((n + 1) ^ 2),
        (c₁ j - c₂ j) * sphericalHarmonicTriangularBasis n j (Q.nodes i) = 0 := by
    intro i
    have hi := congrFun hce i
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hi
  let q : C(Metric.sphere (0 : E3) 1, ℝ) :=
    ∑ j : Fin ((n + 1) ^ 2), (c₁ j - c₂ j) • sphericalHarmonicTriangularCMap j.1
  have hq_mem : (q : _ → ℝ) ∈ Quadrature.spherePolySubmodule n := by
    have hq_sum : (q : _ → ℝ) =
        ∑ j : Fin ((n + 1) ^ 2),
          (c₁ j - c₂ j) • (sphericalHarmonicTriangularCMap j.1 : _ → ℝ) := by
      ext u
      simp [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    rw [hq_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule
      (triangularDeg_le j) (sphericalHarmonicTriangularCMap_mem j.1)
  have hq_nodes (i : Fin M) : q (Q.nodes i) = 0 := by
    simpa [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      sphericalHarmonicTriangularBasis_apply] using hdiff i
  have hquad0 : Quadrature.quadInner Q.weights Q.nodes q q = 0 := by
    rw [Quadrature.quadInner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hq_nodes i]
  have hexact_n : Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      ((volume : Measure E3).toSphere.restrict Ω) (Quadrature.spherePolySubmodule n) :=
    isQuadratureExactOn_restrict_of_isExactOfDegreeOn hQ le_rfl
  have hint0 : ∫ u in Ω, q u * q u ∂(volume : Measure E3).toSphere = 0 := by
    rw [← hexact_n.quadInner_eq_integral hq_mem hq_mem, hquad0]
  have hq_ae : ∀ᵐ u ∂((volume : Measure E3).toSphere.restrict Ω), q u * q u = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ mul_self_nonneg (q u))
      (hexact_n.integrable_mul hq_mem hq_mem)).mp hint0
  have hq_int : ∀ u ∈ interior Ω, (q : _ → ℝ) u = 0 := by
    intro u hu
    by_contra hne
    let V : Set (Metric.sphere (0 : E3) 1) := interior Ω ∩ {x | q x * q x ≠ 0}
    have hV_open : IsOpen V :=
      isOpen_interior.inter (isOpen_ne.preimage (q.continuous.mul q.continuous))
    have hu_V : u ∈ V := ⟨hu, mul_self_ne_zero.mpr hne⟩
    have hpos_meas : (volume : Measure E3).toSphere.IsOpenPosMeasure :=
      MvPolynomial.instIsOpenPosMeasureToSphereVolume
    have hV_pos : 0 < (volume : Measure E3).toSphere V := hV_open.measure_pos _ ⟨u, hu_V⟩
    have hV_sub_Ω : V ⊆ Ω := fun _ hx ↦ interior_subset hx.1
    have hV_sub_nz : V ⊆ {x | q x * q x ≠ 0} := fun _ hx ↦ hx.2
    have hrest_zero : ((volume : Measure E3).toSphere.restrict Ω) {x | q x * q x ≠ 0} = 0 :=
      ae_iff.mp hq_ae
    have hV_zero : (volume : Measure E3).toSphere V = 0 := by
      have hle : ((volume : Measure E3).toSphere.restrict Ω) V ≤
          ((volume : Measure E3).toSphere.restrict Ω) {x | q x * q x ≠ 0} :=
        measure_mono hV_sub_nz
      have hres : ((volume : Measure E3).toSphere.restrict Ω) V =
          (volume : Measure E3).toSphere V := by
        rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr hV_sub_Ω]
      rw [← hres]
      exact le_antisymm (hle.trans_eq hrest_zero) bot_le
    exact hV_pos.ne' hV_zero
  have hq_zero : (q : _ → ℝ) = 0 :=
    spherePolySubmodule_eqOn_open_eq_zero hq_mem isOpen_interior hΩ_int hq_int
  have hsum0 :
      ∑ j : Fin ((n + 1) ^ 2), (c₁ j - c₂ j) • sphericalHarmonicTriangularBasis n j = 0 := by
    ext u
    have hu := congrFun hq_zero u
    simpa [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.smul_apply] using hu
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (sphericalHarmonicTriangularBasis_linearIndependent n)) (fun j ↦ c₁ j - c₂ j) hsum0
  ext j
  exact sub_eq_zero.mp (hcoeff j)

/-- Specialization of `isNodeDetermining_of_isExactOfDegreeOn` to any simple spherical polygon
`liftedPolygonRegion u e poly`. -/
theorem isNodeDetermining_liftedPolygonRegion {m M n : ℕ} [NeZero m]
    (u : Metric.sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    {poly : Polygon ℂ m} (hpoly : poly.IsSimple ℝ)
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    (hQ : IsExactOfDegreeOn Q (liftedPolygonRegion u e poly) (2 * n)) :
    IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) :=
  isNodeDetermining_of_isExactOfDegreeOn (nonempty_interior_liftedPolygonRegion u e hpoly) hQ

/-- Any finite family that is quadrature-orthonormal with respect to `(w, x)` is `ℝ`-linearly
independent. -/
theorem linearIndependent_of_isQuadOrthonormal {α κ ι : Type*} [Fintype κ]
    {w : κ → ℝ} {x : κ → α} {p : ι → (α → ℝ)} (hp : Quadrature.IsQuadOrthonormal w x p) :
    LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s g hg i his
  have hlin : Quadrature.quadInner w x (∑ j ∈ s, g j • p j) (p i) = 0 := by
    rw [hg, Quadrature.quadInner_zero_left]
  rw [Quadrature.quadInner_sum_left] at hlin
  have hsingle : (∑ j ∈ s, Quadrature.quadInner w x (g j • p j) (p i)) = g i := by
    rw [Finset.sum_eq_single_of_mem i his]
    · rw [Quadrature.quadInner_smul_left, hp.quadInner_self i, mul_one]
    · intro j _ hji
      rw [Quadrature.quadInner_smul_left, hp.quadInner_ne hji, mul_zero]
  exact hsingle.symm.trans hlin

/-- Any family `p` that is $L^2(\Omega)$-orthonormal with `p i * p j` integrable on `Ω` is
`ℝ`-linearly independent. -/
theorem linearIndependent_of_l2_orthonormal {ι : Type*} [DecidableEq ι]
    {Ω : Set (Metric.sphere (0 : E3) 1)} {p : ι → (Metric.sphere (0 : E3) 1 → ℝ)}
    (hp_int : ∀ i j, IntegrableOn (fun u ↦ p i u * p j u) Ω (volume : Measure E3).toSphere)
    (hp_orth : ∀ i j, ∫ u in Ω, p i u * p j u ∂(volume : Measure E3).toSphere =
      if i = j then 1 else 0) :
    LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s g hg i his
  have hsum_zero : ∫ u in Ω, (∑ j ∈ s, (g j • p j) u) * p i u ∂(volume : Measure E3).toSphere =
      0 := by
    have hfun : (fun u ↦ (∑ j ∈ s, (g j • p j) u) * p i u) = fun _ ↦ 0 := by
      ext u
      have hu := congrFun hg u
      rw [Finset.sum_apply, Pi.zero_apply] at hu
      rw [hu, zero_mul]
    rw [hfun, integral_zero]
  have hsum_split :
      ∫ u in Ω, (∑ j ∈ s, (g j • p j) u) * p i u ∂(volume : Measure E3).toSphere =
        ∑ j ∈ s, g j * ∫ u in Ω, p j u * p i u ∂(volume : Measure E3).toSphere := by
    have hfun : (fun u ↦ (∑ j ∈ s, (g j • p j) u) * p i u) =
        ∑ j ∈ s, fun u ↦ g j * (p j u * p i u) := by
      ext u
      simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hfun]
    have hind : ∀ t : Finset ι,
        IntegrableOn (∑ j ∈ t, fun u ↦ g j * (p j u * p i u)) Ω (volume : Measure E3).toSphere ∧
          ∫ u in Ω, (∑ j ∈ t, fun u ↦ g j * (p j u * p i u)) u ∂(volume : Measure E3).toSphere =
            ∑ j ∈ t, g j * ∫ u in Ω, p j u * p i u ∂(volume : Measure E3).toSphere := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨integrableOn_zero, by simp⟩
      | @insert a t hat ih =>
        have ha_int : IntegrableOn (fun u ↦ g a * (p a u * p i u)) Ω
            (volume : Measure E3).toSphere := (hp_int a i).const_mul (g a)
        have hadd : (∑ j ∈ insert a t, fun u ↦ g j * (p j u * p i u)) =
            (fun u ↦ g a * (p a u * p i u)) +
              (∑ j ∈ t, fun u ↦ g j * (p j u * p i u)) :=
          Finset.sum_insert hat
        refine ⟨hadd ▸ ha_int.add ih.1, ?_⟩
        rw [hadd, Finset.sum_insert hat]
        change (∫ u in Ω, ((fun u ↦ g a * (p a u * p i u)) u +
            (∑ j ∈ t, fun u ↦ g j * (p j u * p i u)) u) ∂(volume : Measure E3).toSphere) = _
        rw [integral_add ha_int ih.1, integral_const_mul, ih.2]
    exact (hind s).2
  rw [hsum_split] at hsum_zero
  have hsingle : (∑ j ∈ s, g j * ∫ u in Ω, p j u * p i u ∂(volume : Measure E3).toSphere) =
      g i := by
    rw [Finset.sum_eq_single_of_mem i his]
    · simp [hp_orth i i]
    · intro j _ hji
      simp [hp_orth j i, hji]
  exact hsingle.symm.trans hsum_zero

private lemma span_filter_le_of_linearIndependent_triangular {n : ℕ}
    {p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ)} (hp_li : LinearIndependent ℝ p)
    (hp_deg : ∀ j : Fin ((n + 1) ^ 2), p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1)) :
    ∀ k ≤ n, Submodule.span ℝ (Set.range fun j :
      {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k} ↦ p j.1) =
        Quadrature.spherePolySubmodule k := by
  intro k hk
  let S := {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k}
  let q : S → Quadrature.spherePolySubmodule k := fun j ↦
    ⟨p j.1, Quadrature.spherePolySubmodule_mono j.2 (hp_deg j.1)⟩
  have hq_li : LinearIndependent ℝ q := by
    have hcomp : (Quadrature.spherePolySubmodule k).subtype ∘ q = fun j : S ↦ p j.1 := rfl
    refine LinearIndependent.of_comp (Quadrature.spherePolySubmodule k).subtype ?_
    rw [hcomp]
    exact hp_li.comp Subtype.val Subtype.val_injective
  have heq_card : S ≃ Fin ((k + 1) ^ 2) :=
    { toFun := fun j ↦ ⟨j.1.1, by
        have hlt : j.1.1 < (triangularDeg j.1.1 + 1) ^ 2 := Nat.lt_succ_sqrt' j.1.1
        have hle : (triangularDeg j.1.1 + 1) ^ 2 ≤ (k + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right j.2 1) 2
        exact lt_of_lt_of_le hlt hle⟩
      invFun := fun m ↦
        ⟨⟨m.1, lt_of_lt_of_le m.isLt (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2)⟩,
          Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr m.isLt)⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun m ↦ Fin.ext rfl }
  have hcard : Fintype.card S = (k + 1) ^ 2 :=
    (Fintype.card_congr heq_card).trans (Fintype.card_fin _)
  have : FiniteDimensional ℝ (Quadrature.spherePolySubmodule k) :=
    finiteDimensional_spherePolySubmodule k
  have hfinrank : Module.finrank ℝ (Quadrature.spherePolySubmodule k) = Fintype.card S := by
    rw [hcard, finrank_spherePolySubmodule]
  have htop : Submodule.span ℝ (Set.range q) = ⊤ :=
    hq_li.span_eq_top_of_card_eq_finrank' hfinrank.symm
  have hmap := congrArg (Submodule.map (Quadrature.spherePolySubmodule k).subtype) htop
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
  exact hmap

/-- Any `Quadrature.IsQuadOrthonormal` family `p : Fin ((n + 1) ^ 2) → (S² → ℝ)` respecting
`triangularDeg` spans `Quadrature.spherePolySubmodule k` on `{j | triangularDeg j ≤ k}` for every
`k ≤ n`. -/
theorem span_filter_le_of_isQuadOrthonormal_triangular {M n : ℕ}
    {w : Fin M → ℝ} {x : Fin M → Metric.sphere (0 : E3) 1}
    {p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ)}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p)
    (hp_deg : ∀ j : Fin ((n + 1) ^ 2), p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1)) :
    ∀ k ≤ n, Submodule.span ℝ (Set.range fun j :
      {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k} ↦ p j.1) =
        Quadrature.spherePolySubmodule k :=
  span_filter_le_of_linearIndependent_triangular (linearIndependent_of_isQuadOrthonormal hp_orth)
    hp_deg

/-- Any $L^2(\Omega)$-orthonormal family `p : Fin ((n + 1) ^ 2) → (S² → ℝ)` respecting
`triangularDeg` spans `Quadrature.spherePolySubmodule k` on `{j | triangularDeg j ≤ k}` for every
`k ≤ n`. -/
theorem span_filter_le_of_l2_orthonormal_triangular {n : ℕ}
    {Ω : Set (Metric.sphere (0 : E3) 1)}
    {p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ)}
    (hp_orth : ∀ i j, ∫ u in Ω, p i u * p j u ∂(volume : Measure E3).toSphere =
      if i = j then 1 else 0)
    (hp_deg : ∀ j : Fin ((n + 1) ^ 2), p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1)) :
    ∀ k ≤ n, Submodule.span ℝ (Set.range fun j :
      {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k} ↦ p j.1) =
        Quadrature.spherePolySubmodule k := by
  have hp_int : ∀ i j, IntegrableOn (fun u ↦ p i u * p j u) Ω (volume : Measure E3).toSphere := by
    intro i j
    have hcont : Continuous (fun u ↦ p i u * p j u) :=
      (Quadrature.continuous_of_mem_spherePolySubmodule (hp_deg i)).mul
        (Quadrature.continuous_of_mem_spherePolySubmodule (hp_deg j))
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  exact span_filter_le_of_linearIndependent_triangular
    (linearIndependent_of_l2_orthonormal hp_int hp_orth) hp_deg

/-- **Domain QR orthonormal basis theorem**: given a positive spherical cubature rule `Q` exact
of degree `2 * n` on a domain `Ω ⊆ S²` with nonempty interior, QR orthonormalizing
`sphericalHarmonicTriangularBasis n` produces an invertible upper-triangular factor `R` and a
transformed basis `p = qrTransformedBasis (sphericalHarmonicTriangularBasis n) R` that is both
`Q`-orthonormal and $L^2(\Omega)$-orthonormal, spans `Quadrature.spherePolySubmodule k` on
`{j | triangularDeg j ≤ k}` for every `k ≤ n`, and strictly preserves `triangularDeg`. -/
theorem sphericalQRBasis_domain_orthonormal_and_degree {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)} {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hpos : Q.IsPositive) (hΩ_int : (interior Ω).Nonempty)
    (hQ : IsExactOfDegreeOn Q Ω (2 * n)) :
    let R := qrFactorR Q.weights Q.nodes (sphericalHarmonicTriangularBasis n)
    let p := qrTransformedBasis (sphericalHarmonicTriangularBasis n) R
    IsUnit R ∧
      Quadrature.IsQuadOrthonormal Q.weights Q.nodes p ∧
      (∀ i j, ∫ u in Ω, p i u * p j u ∂(volume : Measure E3).toSphere =
        if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n ∧
      (∀ k ≤ n, Submodule.span ℝ (Set.range fun j :
        {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k} ↦ p j.1) =
          Quadrature.spherePolySubmodule k) ∧
      (∀ j : Fin ((n + 1) ^ 2),
        p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) ∧
          (0 < triangularDeg j.1 →
            p j ∉ Quadrature.spherePolySubmodule (triangularDeg j.1 - 1))) := by
  intro R p
  have hw : ∀ i, 0 < Q.weights i := fun i ↦ hpos.weights_pos i
  have hdet : IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) :=
    isNodeDetermining_of_isExactOfDegreeOn hΩ_int hQ
  have hRunit : IsUnit R := qrFactorR_isUnit hw hdet
  have hQR := qrFactor_mul hw hdet
  have hQmat := qrFactorQ_transpose_mul_self hw hdet
  have hbase := sphericalQRBasis_orthonormal_and_degree hw hdet
  have hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p := hbase.1
  have hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n := hbase.2.1
  have hp_deg : ∀ j : Fin ((n + 1) ^ 2),
      p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) ∧
        (0 < triangularDeg j.1 →
          p j ∉ Quadrature.spherePolySubmodule (triangularDeg j.1 - 1)) := hbase.2.2
  have hexact_span : Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      ((volume : Measure E3).toSphere.restrict Ω)
      (Submodule.span ℝ (Set.range (sphericalHarmonicTriangularBasis n))) := by
    rw [span_sphericalHarmonicTriangularBasis]
    exact isQuadratureExactOn_restrict_of_isExactOfDegreeOn hQ le_rfl
  have hp_l2 : ∀ i j, ∫ u in Ω, p i u * p j u ∂(volume : Measure E3).toSphere =
      if i = j then 1 else 0 :=
    integral_qrTransformedBasis_mul_of_isQuadratureExactOn (fun i ↦ (hw i).le) hQR hQmat hRunit
      hexact_span
  have hp_filt : ∀ k ≤ n, Submodule.span ℝ (Set.range fun j :
      {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ k} ↦ p j.1) =
        Quadrature.spherePolySubmodule k :=
    span_filter_le_of_isQuadOrthonormal_triangular hp_orth (fun j ↦ (hp_deg j).1)
  exact ⟨hRunit, hp_orth, hp_l2, hp_span, hp_filt, hp_deg⟩

end DomainQRBasis

/-! ### Section 3: Hyperinterpolation Error Bounds ($L^2(\Omega)$, $L^\infty(\Omega)$) and
Lebesgue Constant -/

section HyperinterpolationBounds

section DomainSupNorm

/-- Uniform supremum norm `‖f‖_{∞, Ω} = sSup (|f| '' Ω)` over a spherical domain `Ω ⊆ S²`. -/
def domainSupNorm (Ω : Set (Metric.sphere (0 : E3) 1))
    (f : Metric.sphere (0 : E3) 1 → ℝ) : ℝ :=
  sSup ((fun u ↦ |f u|) '' Ω)

/-- Definitional unfolding of `domainSupNorm`. -/
theorem domainSupNorm_def (Ω : Set (Metric.sphere (0 : E3) 1))
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    domainSupNorm Ω f = sSup ((fun u ↦ |f u|) '' Ω) := rfl

/-- Nonnegativity of `domainSupNorm`. -/
theorem domainSupNorm_nonneg (Ω : Set (Metric.sphere (0 : E3) 1))
    (f : Metric.sphere (0 : E3) 1 → ℝ) : 0 ≤ domainSupNorm Ω f :=
  Real.sSup_nonneg fun _ ⟨u, _, hu⟩ ↦ hu ▸ abs_nonneg (f u)

/-- `domainSupNorm Ω 0 = 0`. -/
@[simp]
theorem domainSupNorm_zero (Ω : Set (Metric.sphere (0 : E3) 1)) :
    domainSupNorm Ω 0 = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, hu⟩ ↦ hu ▸ by simp) le_rfl) (domainSupNorm_nonneg Ω 0)

private lemma bddAbove_abs_image_of_isCompact {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hΩ_comp : IsCompact Ω) {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    BddAbove ((fun u ↦ |f u|) '' Ω) :=
  (hΩ_comp.image_of_continuousOn hf.abs).bddAbove

/-- Pointwise bound `|f u| ≤ domainSupNorm Ω f` for `u ∈ Ω`. -/
theorem abs_le_domainSupNorm {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) {u : Metric.sphere (0 : E3) 1}
    (hu : u ∈ Ω) : |f u| ≤ domainSupNorm Ω f :=
  le_csSup (bddAbove_abs_image_of_isCompact hΩ_comp hf) ⟨u, hu, rfl⟩

/-- Upper bound on `domainSupNorm Ω f` from a uniform pointwise bound on `Ω`. -/
theorem domainSupNorm_le_of_forall {Ω : Set (Metric.sphere (0 : E3) 1)}
    {f : Metric.sphere (0 : E3) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ u ∈ Ω, |f u| ≤ M) :
    domainSupNorm Ω f ≤ M :=
  Real.sSup_le (fun _ ⟨u, hu, hr⟩ ↦ hr ▸ hf u hu) hM

/-- Upper bound on `domainSupNorm Ω f` on a nonempty domain `Ω`. -/
theorem domainSupNorm_le_of_forall_of_nonempty {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hΩ_ne : Ω.Nonempty) {f : Metric.sphere (0 : E3) 1 → ℝ} {M : ℝ}
    (hf : ∀ u ∈ Ω, |f u| ≤ M) : domainSupNorm Ω f ≤ M :=
  let ⟨u₀, hu₀⟩ := hΩ_ne
  domainSupNorm_le_of_forall ((abs_nonneg (f u₀)).trans (hf u₀ hu₀)) hf

/-- Triangle inequality for `domainSupNorm`. -/
theorem domainSupNorm_add_le {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    {f g : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
    domainSupNorm Ω (f + g) ≤ domainSupNorm Ω f + domainSupNorm Ω g := by
  refine domainSupNorm_le_of_forall
    (add_nonneg (domainSupNorm_nonneg Ω f) (domainSupNorm_nonneg Ω g)) fun u hu ↦ ?_
  calc |f u + g u| ≤ |f u| + |g u| := abs_add_le (f u) (g u)
    _ ≤ domainSupNorm Ω f + domainSupNorm Ω g :=
        add_le_add (abs_le_domainSupNorm hΩ_comp hf hu) (abs_le_domainSupNorm hΩ_comp hg hu)

/-- Subtraction triangle inequality for `domainSupNorm`. -/
theorem domainSupNorm_sub_triangle {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    {f g h : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hh : ContinuousOn h Ω) :
    domainSupNorm Ω (f - h) ≤ domainSupNorm Ω (f - g) + domainSupNorm Ω (g - h) := by
  rw [show f - h = (f - g) + (g - h) by ext u; simp]
  exact domainSupNorm_add_le hΩ_comp (hf.sub hg) (hg.sub hh)

/-- Symmetry `domainSupNorm Ω (f - g) = domainSupNorm Ω (g - f)`. -/
theorem domainSupNorm_sub_comm (Ω : Set (Metric.sphere (0 : E3) 1))
    (f g : Metric.sphere (0 : E3) 1 → ℝ) :
    domainSupNorm Ω (f - g) = domainSupNorm Ω (g - f) := by
  simp only [domainSupNorm_def, Pi.sub_apply]
  congr 1; ext r; simp [abs_sub_comm]

/-- Positive homogeneity of `domainSupNorm` under scalar multiplication. -/
theorem domainSupNorm_smul {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    (c : ℝ) {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    domainSupNorm Ω (c • f) = |c| * domainSupNorm Ω f := by
  by_cases hc : c = 0
  · subst hc; simp
  · rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
    · simp [domainSupNorm_def]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      refine le_antisymm ?_ ?_
      · refine domainSupNorm_le_of_forall_of_nonempty hΩ_ne fun u hu ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_domainSupNorm hΩ_comp hf hu) hc_pos.le
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le (hΩ_ne.image _) fun _ ⟨u, hu, hr⟩ ↦ hr ▸ ?_
        rw [le_div_iff₀' hc_pos, ← abs_mul]
        simpa [domainSupNorm_def, smul_eq_mul] using
          abs_le_domainSupNorm hΩ_comp (hf.const_smul c) hu

/-- Attainment of `domainSupNorm` on any compact nonempty domain `Ω`. -/
theorem domainSupNorm_attained {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    (hΩ_ne : Ω.Nonempty) {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    ∃ u ∈ Ω, domainSupNorm Ω f = |f u| := by
  obtain ⟨u, hu, hmax⟩ := hΩ_comp.exists_isMaxOn hΩ_ne hf.abs
  exact ⟨u, hu, le_antisymm (domainSupNorm_le_of_forall_of_nonempty hΩ_ne fun v hv ↦ hmax hv)
    (abs_le_domainSupNorm hΩ_comp hf hu)⟩

end DomainSupNorm

section BestApproximation

/-- Best uniform polynomial approximation error
`E_n(f, Ω) = inf_{p ∈ ℙ_n(S²)} ‖f - p‖_{∞, Ω}`. -/
def bestApproxError (Ω : Set (Metric.sphere (0 : E3) 1)) (n : ℕ)
    (f : Metric.sphere (0 : E3) 1 → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p ∈ Quadrature.spherePolySubmodule n, r = domainSupNorm Ω (f - p)}

/-- Definitional unfolding of `bestApproxError`. -/
theorem bestApproxError_def (Ω : Set (Metric.sphere (0 : E3) 1)) (n : ℕ)
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    bestApproxError Ω n f =
      sInf {r : ℝ | ∃ p ∈ Quadrature.spherePolySubmodule n, r = domainSupNorm Ω (f - p)} := rfl

/-- Nonnegativity of `bestApproxError`. -/
theorem bestApproxError_nonneg (Ω : Set (Metric.sphere (0 : E3) 1)) (n : ℕ)
    (f : Metric.sphere (0 : E3) 1 → ℝ) : 0 ≤ bestApproxError Ω n f :=
  Real.sInf_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ domainSupNorm_nonneg Ω (f - p)

/-- Upper bound `bestApproxError Ω n f ≤ domainSupNorm Ω (f - p)` for every
`p ∈ Quadrature.spherePolySubmodule n`. -/
theorem bestApproxError_le {Ω : Set (Metric.sphere (0 : E3) 1)} {n : ℕ}
    {f p : Metric.sphere (0 : E3) 1 → ℝ} (hp : p ∈ Quadrature.spherePolySubmodule n) :
    bestApproxError Ω n f ≤ domainSupNorm Ω (f - p) :=
  csInf_le ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ domainSupNorm_nonneg Ω (f - q)⟩ ⟨p, hp, rfl⟩

/-- Exact zero best approximation error for `f ∈ Quadrature.spherePolySubmodule n`. -/
theorem bestApproxError_eq_zero_of_mem {Ω : Set (Metric.sphere (0 : E3) 1)} {n : ℕ}
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : f ∈ Quadrature.spherePolySubmodule n) :
    bestApproxError Ω n f = 0 :=
  le_antisymm ((bestApproxError_le hf).trans_eq (by simp)) (bestApproxError_nonneg Ω n f)

/-- **Existence of a best uniform polynomial approximant**: on any compact domain `Ω ⊆ S²` with
nonempty interior, any function `f` continuous on `Ω` admits `p* ∈ Quadrature.spherePolySubmodule n`
attaining `domainSupNorm Ω (f - p*) = bestApproxError Ω n f`. -/
theorem exists_bestApprox_of_isCompact_nonempty_interior
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {f : Metric.sphere (0 : E3) 1 → ℝ}
    (hf : ContinuousOn f Ω) (n : ℕ) :
    ∃ p ∈ Quadrature.spherePolySubmodule n,
      domainSupNorm Ω (f - p) = bestApproxError Ω n f := by
  classical
  let Ndim : ℕ := (n + 1) ^ 2
  let V := EuclideanSpace ℝ (Fin Ndim)
  let evalPoly : V → (Metric.sphere (0 : E3) 1 → ℝ) := fun c ↦
    ∑ j : Fin Ndim, c j • sphericalHarmonicTriangularBasis n j
  have heval_mem (c : V) : evalPoly c ∈ Quadrature.spherePolySubmodule n :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <|
      Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule
        (triangularDeg_le j) (sphericalHarmonicTriangularCMap_mem j.1)
  have heval_cont (c : V) : Continuous (evalPoly c) :=
    Quadrature.continuous_of_mem_spherePolySubmodule (heval_mem c)
  have heval_add (c₁ c₂ : V) : evalPoly (c₁ + c₂) = evalPoly c₁ + evalPoly c₂ := by
    simp only [evalPoly, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (c₁ j + c₂ j) • _ = _
    rw [add_smul]
  have heval_sub (c₁ c₂ : V) : evalPoly (c₁ - c₂) = evalPoly c₁ - evalPoly c₂ := by
    simp only [evalPoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (c₁ j - c₂ j) • _ = _
    rw [sub_smul]
  have heval_smul (t : ℝ) (c : V) : evalPoly (t • c) = t • evalPoly c := by
    simp only [evalPoly, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (t * c j) • _ = _
    rw [smul_smul]
  have heval_surj : ∀ p ∈ Quadrature.spherePolySubmodule n, ∃ c : V, evalPoly c = p := by
    intro p hp
    rw [← span_sphericalHarmonicTriangularBasis n] at hp
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp with ⟨c, rfl⟩
    exact ⟨WithLp.toLp 2 c, rfl⟩
  have heval_inj : ∀ c : V, evalPoly c = 0 → c = 0 := fun c hc ↦ by
    have hcoeff := (Fintype.linearIndependent_iff.mp
      (sphericalHarmonicTriangularBasis_linearIndependent n)) (fun j ↦ c j) hc
    ext j; exact hcoeff j
  let normP : V → ℝ := fun c ↦ domainSupNorm Ω (evalPoly c)
  have hnormP_pos : ∀ c : V, c ≠ 0 → 0 < normP c := by
    intro c hc
    by_contra hle
    have h0 : normP c = 0 := le_antisymm (not_lt.mp hle) (domainSupNorm_nonneg Ω _)
    have hvan : ∀ u ∈ interior Ω, evalPoly c u = 0 := fun u hu ↦ abs_nonpos_iff.mp <|
      (abs_le_domainSupNorm hΩ_comp (heval_cont c).continuousOn (interior_subset hu)).trans_eq h0
    exact hc (heval_inj c
      (spherePolySubmodule_eqOn_open_eq_zero (heval_mem c) isOpen_interior hΩ_int hvan))
  let C : ℝ := ∑ j : Fin Ndim, domainSupNorm Ω (sphericalHarmonicTriangularBasis n j)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ domainSupNorm_nonneg Ω _
  have hC1_pos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC0 zero_lt_one
  have hnormP_bound (c : V) : normP c ≤ C * ‖c‖ := by
    refine domainSupNorm_le_of_forall (mul_nonneg hC0 (norm_nonneg c)) fun u hu ↦ ?_
    calc |evalPoly c u|
        = |∑ j : Fin Ndim, c j * sphericalHarmonicTriangularBasis n j u| := by
            simp [evalPoly, Finset.sum_apply, smul_eq_mul]
      _ ≤ ∑ j : Fin Ndim, |c j * sphericalHarmonicTriangularBasis n j u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin Ndim, ‖c‖ * domainSupNorm Ω (sphericalHarmonicTriangularBasis n j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c j)
            (abs_le_domainSupNorm hΩ_comp (Quadrature.continuous_of_mem_spherePolySubmodule
              (sphericalHarmonicTriangularBasis_mem_spherePolySubmodule n j)).continuousOn hu)
            (abs_nonneg _) (norm_nonneg c)
      _ = C * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
  have hcont_of_lip : ∀ φ : V → ℝ, (∀ x y : V, |φ x - φ y| ≤ C * ‖x - y‖) → Continuous φ := by
    intro φ hφ
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε / (C + 1), div_pos hε hC1_pos, fun x hx ↦ ?_⟩
    rw [dist_eq_norm] at hx; rw [Real.dist_eq]
    calc |φ x - φ c| ≤ C * ‖x - c‖ := hφ x c
      _ ≤ (C + 1) * ‖x - c‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hx hC1_pos
      _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
  have hnormP_neg (c : V) : normP (-c) = normP c := by
    dsimp only [normP]
    rw [show evalPoly (-c) = (-1 : ℝ) • evalPoly c by rw [← heval_smul, neg_one_smul],
      domainSupNorm_smul hΩ_comp (-1) (heval_cont c).continuousOn]
    simp
  have hnormP_cont : Continuous normP := hcont_of_lip normP fun c₁ c₂ ↦ by
    have h1 : normP c₁ ≤ normP c₂ + normP (c₁ - c₂) := by
      have hsum : evalPoly c₁ = evalPoly (c₁ - c₂) + evalPoly c₂ := by
        rw [← heval_add, sub_add_cancel]
      dsimp only [normP]; rw [hsum]
      linarith [domainSupNorm_add_le hΩ_comp (heval_cont (c₁ - c₂)).continuousOn
        (heval_cont c₂).continuousOn]
    have h2 : normP c₂ ≤ normP c₁ + normP (c₁ - c₂) := by
      have hsum : evalPoly c₂ = evalPoly (c₂ - c₁) + evalPoly c₁ := by
        rw [← heval_add, sub_add_cancel]
      have hneg : normP (c₂ - c₁) = normP (c₁ - c₂) := by
        rw [← neg_sub c₁ c₂, hnormP_neg]
      dsimp only [normP]; rw [hsum]
      linarith [domainSupNorm_add_le hΩ_comp (heval_cont (c₂ - c₁)).continuousOn
        (heval_cont c₁).continuousOn, hneg]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hnormP_bound (c₁ - c₂)], by linarith [hnormP_bound (c₁ - c₂)]⟩
  have hsph_ne : (Metric.sphere (0 : V) 1).Nonempty := by
    let idx0 : Fin Ndim := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    let e0 : V := WithLp.toLp 2 (Pi.single idx0 (1 : ℝ))
    refine ⟨e0, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single_of_mem idx0 (Finset.mem_univ idx0)]
      · simp [e0]
      · intro k _ hk; simp [e0, hk]
    nlinarith [norm_nonneg e0]
  obtain ⟨c₁, hc₁_mem, hc₁_min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hsph_ne hnormP_cont.continuousOn
  let m : ℝ := normP c₁
  have hm_pos : 0 < m := hnormP_pos c₁ fun h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hc₁_mem; norm_num at hc₁_mem
  have hm_le : ∀ c : V, m * ‖c‖ ≤ normP c := fun c ↦ by
    by_cases hc : c = 0
    · subst hc
      simp [normP, evalPoly]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hunit : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcn.le),
          inv_mul_cancel₀ hcn.ne']
      have hmin := hc₁_min hunit
      have hsc : normP (‖c‖⁻¹ • c) = ‖c‖⁻¹ * normP c := by
        dsimp only [normP]
        rw [heval_smul, domainSupNorm_smul hΩ_comp ‖c‖⁻¹ (heval_cont c).continuousOn,
          abs_of_nonneg (inv_nonneg.mpr hcn.le)]
      change m ≤ normP (‖c‖⁻¹ • c) at hmin
      rw [hsc, mul_comm ‖c‖⁻¹, le_mul_inv_iff₀ hcn] at hmin
      exact hmin
  let obj : V → ℝ := fun c ↦ domainSupNorm Ω (f - evalPoly c)
  have hobj_cont : Continuous obj := hcont_of_lip obj fun x y ↦ by
    have h1 : obj x ≤ obj y + normP (x - y) := by
      have htri := domainSupNorm_sub_triangle hΩ_comp hf (heval_cont y).continuousOn
        (heval_cont x).continuousOn
      have hny : domainSupNorm Ω (evalPoly y - evalPoly x) = normP (x - y) := by
        rw [← heval_sub, ← neg_sub x y]
        change normP (-(x - y)) = normP (x - y)
        rw [hnormP_neg]
      linarith
    have h2 : obj y ≤ obj x + normP (x - y) := by
      have htri := domainSupNorm_sub_triangle hΩ_comp hf (heval_cont x).continuousOn
        (heval_cont y).continuousOn
      have hnx : domainSupNorm Ω (evalPoly x - evalPoly y) = normP (x - y) := by
        dsimp only [normP]; rw [← heval_sub]
      linarith
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hnormP_bound (x - y)], by linarith [hnormP_bound (x - y)]⟩
  let R : ℝ := (2 * domainSupNorm Ω f + 1) / m
  have hR_nonneg : 0 ≤ R := div_nonneg (by linarith [domainSupNorm_nonneg Ω f]) hm_pos.le
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ :=
    (isCompact_closedBall (0 : V) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR_nonneg⟩ hobj_cont.continuousOn
  have hglobal : ∀ c : V, obj cStar ≤ obj c := fun c ↦ by
    by_cases hc_ball : c ∈ Metric.closedBall (0 : V) R
    · exact hcStar_min hc_ball
    · have hc_gt : R < ‖c‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hc_ball)
      have hcStar_le0 : obj cStar ≤ domainSupNorm Ω f := by
        have h0 : evalPoly 0 = 0 := by simp [evalPoly]
        simpa [obj, h0] using hcStar_min (mem_closedBall_self hR_nonneg)
      have htri : normP c ≤ obj c + domainSupNorm Ω f := by
        have heq : evalPoly c = (evalPoly c - f) + f := by ext u; simp
        have hadd := domainSupNorm_add_le hΩ_comp ((heval_cont c).continuousOn.sub hf) hf
        rwa [← heq, domainSupNorm_sub_comm Ω (evalPoly c) f] at hadd
      have hmR : 2 * domainSupNorm Ω f + 1 < m * ‖c‖ := by
        calc 2 * domainSupNorm Ω f + 1 = m * R := by dsimp only [R]; field_simp [hm_pos.ne']
          _ < m * ‖c‖ := mul_lt_mul_of_pos_left hc_gt hm_pos
      linarith [hm_le c]
  refine ⟨evalPoly cStar, heval_mem cStar, le_antisymm ?_ (bestApproxError_le (heval_mem cStar))⟩
  refine le_csInf ⟨domainSupNorm Ω f, ⟨0, Submodule.zero_mem _, by simp⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c, rfl⟩ := heval_surj p hp
  exact hglobal c

end BestApproximation

section LebesgueConstant

/-- Lebesgue kernel sum `Λ_{Q, p}(x) = ∑ i, |Q.weights i * reproducingKernel p (Q.nodes i) x|`.
-/
def lebesgueKernelSum {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (x : Metric.sphere (0 : E3) 1) : ℝ :=
  ∑ i : Fin M, |Q.weights i * reproducingKernel p (Q.nodes i) x|

/-- Definitional unfolding of `lebesgueKernelSum`. -/
theorem lebesgueKernelSum_def {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (x : Metric.sphere (0 : E3) 1) :
    lebesgueKernelSum Q p x =
      ∑ i : Fin M, |Q.weights i * reproducingKernel p (Q.nodes i) x| := rfl

/-- Evaluation equation for `lebesgueKernelSum`. -/
@[simp, grind =]
theorem lebesgueKernelSum_apply {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (x : Metric.sphere (0 : E3) 1) :
    lebesgueKernelSum Q p x =
      ∑ i : Fin M, |Q.weights i * reproducingKernel p (Q.nodes i) x| := rfl

/-- Nonnegativity of `lebesgueKernelSum`. -/
theorem lebesgueKernelSum_nonneg {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (x : Metric.sphere (0 : E3) 1) :
    0 ≤ lebesgueKernelSum Q p x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma continuous_sum_local {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      rw [Finset.sum_insert hat]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `lebesgueKernelSum` whenever each basis function `p j` is continuous. -/
theorem continuous_lebesgueKernelSum {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)} (hp : ∀ j, Continuous (p j)) :
    Continuous (lebesgueKernelSum Q p) := by
  refine continuous_sum_local Finset.univ _ fun i _ ↦ Continuous.abs ?_
  refine continuous_const.mul ?_
  refine continuous_sum_local Finset.univ _ fun j _ ↦ ?_
  exact continuous_const.mul (hp j)

/-- Lebesgue constant `‖L_n‖ = sup_{x ∈ Ω} ∑ i, |w_i K(x_i, x)|` on `Ω ⊆ S²`. -/
def lebesgueConstant {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (Ω : Set (Metric.sphere (0 : E3) 1)) : ℝ :=
  sSup (lebesgueKernelSum Q p '' Ω)

/-- Definitional unfolding of `lebesgueConstant`. -/
theorem lebesgueConstant_def {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (Ω : Set (Metric.sphere (0 : E3) 1)) :
    lebesgueConstant Q p Ω = sSup (lebesgueKernelSum Q p '' Ω) := rfl

/-- Nonnegativity of `lebesgueConstant`. -/
theorem lebesgueConstant_nonneg {M N : ℕ} (Q : Quadrature.SphericalQuadratureRule (Fin M))
    (p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)) (Ω : Set (Metric.sphere (0 : E3) 1)) :
    0 ≤ lebesgueConstant Q p Ω := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lebesgueKernelSum_nonneg Q p x

/-- Pointwise bound `lebesgueKernelSum Q p x ≤ lebesgueConstant Q p Ω` for `x ∈ Ω`. -/
theorem lebesgueKernelSum_le_lebesgueConstant {M N : ℕ}
    (Q : Quadrature.SphericalQuadratureRule (Fin M))
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)} (hp : ∀ j, Continuous (p j))
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    {x : Metric.sphere (0 : E3) 1} (hx : x ∈ Ω) :
    lebesgueKernelSum Q p x ≤ lebesgueConstant Q p Ω :=
  le_csSup (hΩ_comp.image (continuous_lebesgueKernelSum Q hp)).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of `lebesgueConstant` on any compact nonempty domain `Ω`. -/
theorem lebesgueConstant_attained {M N : ℕ}
    (Q : Quadrature.SphericalQuadratureRule (Fin M))
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)} (hp : ∀ j, Continuous (p j))
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ x ∈ Ω, lebesgueConstant Q p Ω = lebesgueKernelSum Q p x := by
  obtain ⟨x, hx, hmax⟩ :=
    hΩ_comp.exists_isMaxOn hΩ_ne (continuous_lebesgueKernelSum Q hp).continuousOn
  refine ⟨x, hx, le_antisymm ?_ (lebesgueKernelSum_le_lebesgueConstant Q hp hΩ_comp hx)⟩
  refine Real.sSup_le ?_ (lebesgueKernelSum_nonneg Q p x)
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

end LebesgueConstant

section ErrorBounds

/-- **Polynomial reproduction**: under `Quadrature.IsQuadOrthonormal Q.weights Q.nodes p` and
`Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n`, hyperinterpolation reproduces
every `f ∈ Quadrature.spherePolySubmodule n` identically on `S²`. -/
theorem hyperinterp_eq_self_of_mem_spherePolySubmodule {M N n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n)
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : f ∈ Quadrature.spherePolySubmodule n) :
    Quadrature.hyperinterp Q.weights Q.nodes p f = f :=
  Quadrature.hyperinterp_eq_self_of_mem_span hp_orth (hp_span ▸ hf)

/-- **Classical $L^2(\Omega)$ hyperinterpolation error bound** (`hi1`):
if `Ω ⊆ S²` is compact and nonempty, `Q` has nonnegative weights, nodes in `Ω`, and degree
`2 * n` exactness on `Ω`, `p` is `Q`-orthonormal spanning `Quadrature.spherePolySubmodule n`, and
`ContinuousOn f Ω`, then `‖f - L_n f‖_{L^2(Ω)} ≤ 2 * √(σ(Ω)) * E_n(f, Ω)`. -/
theorem hyperinterp_l2_error_le {M N n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hw : ∀ i, 0 ≤ Q.weights i) (hnodes : HasNodesIn Q Ω)
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n)
    (hQ : IsExactOfDegreeOn Q Ω (2 * n))
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    Real.sqrt (∫ u in Ω, (f u - Quadrature.hyperinterp Q.weights Q.nodes p f u) ^ 2
        ∂(volume : Measure E3).toSphere) ≤
      2 * Real.sqrt ((volume : Measure E3).toSphere.real Ω) * bestApproxError Ω n f := by
  classical
  have hone : (fun _ : Metric.sphere (0 : E3) 1 ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p) := by
    rw [hp_span]; exact Quadrature.one_mem_spherePolySubmodule n
  have hexact : Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      ((volume : Measure E3).toSphere.restrict Ω) (Submodule.span ℝ (Set.range p)) := by
    rw [hp_span]; exact isQuadratureExactOn_restrict_of_isExactOfDegreeOn hQ le_rfl
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hbound_q : ∀ q ∈ Quadrature.spherePolySubmodule n,
      Real.sqrt (∫ u in Ω, (f u - Quadrature.hyperinterp Q.weights Q.nodes p f u) ^ 2
          ∂(volume : Measure E3).toSphere) ≤
        2 * Real.sqrt ((volume : Measure E3).toSphere.real Ω) * domainSupNorm Ω (f - q) := by
    intro q hq
    let fΩ : Metric.sphere (0 : E3) 1 → ℝ := fun u ↦ if u ∈ Ω then f u else q u
    have hfΩ_eq : fΩ =ᶠ[ae ((volume : Measure E3).toSphere.restrict Ω)] f := by
      filter_upwards [ae_restrict_mem hΩ_meas] with u hu
      simp only [fΩ]; split_ifs <;> [rfl; exact absurd hu ‹_›]
    have hfΩ_meas : AEStronglyMeasurable fΩ ((volume : Measure E3).toSphere.restrict Ω) :=
      (hf.aestronglyMeasurable hΩ_meas).congr hfΩ_eq.symm
    have hq_cont : Continuous q := Quadrature.continuous_of_mem_spherePolySubmodule hq
    have hf_sub_q : ContinuousOn (f - q) Ω := hf.sub hq_cont.continuousOn
    obtain ⟨_, _, hM_eq⟩ := domainSupNorm_attained hΩ_comp hΩ_ne hf_sub_q
    have hM : 0 ≤ domainSupNorm Ω (f - q) := hM_eq ▸ abs_nonneg _
    have hpt : ∀ u : Metric.sphere (0 : E3) 1, |fΩ u - q u| ≤ domainSupNorm Ω (f - q) := by
      intro u
      by_cases hu : u ∈ Ω
      · dsimp only [fΩ]; split_ifs; exact abs_le_domainSupNorm hΩ_comp hf_sub_q hu
      · dsimp only [fΩ]; split_ifs; simpa using hM
    have hhyp_eq :
        Quadrature.hyperinterp Q.weights Q.nodes p fΩ =
          Quadrature.hyperinterp Q.weights Q.nodes p f := by
      ext u
      simp only [Quadrature.hyperinterp_apply, Quadrature.quadInner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * p j u)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [fΩ]; split_ifs with h
      · rfl
      · exact absurd (hnodes i) h
    have hint_eq :
        ∫ u in Ω, (fΩ u - Quadrature.hyperinterp Q.weights Q.nodes p fΩ u) ^ 2
            ∂(volume : Measure E3).toSphere =
          ∫ u in Ω, (f u - Quadrature.hyperinterp Q.weights Q.nodes p f u) ^ 2
            ∂(volume : Measure E3).toSphere := by
      rw [hhyp_eq]
      refine setIntegral_congr_fun hΩ_meas fun u hu ↦ ?_
      dsimp only [fΩ]; split_ifs <;> [rfl; exact absurd hu ‹_›]
    have hmeas_real :
        ((volume : Measure E3).toSphere.restrict Ω).real Set.univ =
          (volume : Measure E3).toSphere.real Ω := by simp [Measure.real_def]
    have hsloan := Quadrature.l2_error_sub_hyperinterp_le_of_aestronglyMeasurable hw hexact
      hp_orth hone hfΩ_meas (hp_span ▸ hq) hM hpt
    rwa [hint_eq, hmeas_real] at hsloan
  let C : ℝ := 2 * Real.sqrt ((volume : Measure E3).toSphere.real Ω)
  by_cases hC0 : C = 0
  · have h0 := hbound_q 0 (Submodule.zero_mem _)
    change Real.sqrt _ ≤ C * domainSupNorm Ω (f - 0) at h0
    change Real.sqrt _ ≤ C * bestApproxError Ω n f
    rw [hC0, zero_mul] at h0; rw [hC0, zero_mul]; exact h0
  · have hC_pos : 0 < C := lt_of_le_of_ne (by positivity) (Ne.symm hC0)
    rw [← div_le_iff₀' hC_pos]
    refine le_csInf ⟨domainSupNorm Ω (f - 0), ⟨0, Submodule.zero_mem _, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [div_le_iff₀' hC_pos]; exact hbound_q q hq

/-- **Operator bound**: under `IsCompact Ω`, `Ω.Nonempty`, `HasNodesIn Q Ω`,
`∀ j, Continuous (p j)`, and `ContinuousOn f Ω`, `domainSupNorm Ω (hyperinterp ... f) ≤
lebesgueConstant Q p Ω * domainSupNorm Ω f`. -/
theorem domainSupNorm_hyperinterp_le {M N : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hnodes : HasNodesIn Q Ω) (hp : ∀ j, Continuous (p j))
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    domainSupNorm Ω (Quadrature.hyperinterp Q.weights Q.nodes p f) ≤
      lebesgueConstant Q p Ω * domainSupNorm Ω f := by
  have hhyp_cont : Continuous (Quadrature.hyperinterp Q.weights Q.nodes p f) :=
    continuous_sum_local Finset.univ _ fun j _ ↦ continuous_const.mul (hp j)
  obtain ⟨x, hx, hx_eq⟩ := domainSupNorm_attained hΩ_comp hΩ_ne hhyp_cont.continuousOn
  rw [hx_eq, hyperinterp_eq_sum_reproducingKernel]
  calc |∑ i : Fin M, Q.weights i * f (Q.nodes i) * reproducingKernel p (Q.nodes i) x|
      ≤ ∑ i : Fin M, |Q.weights i * f (Q.nodes i) * reproducingKernel p (Q.nodes i) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin M, |f (Q.nodes i)| * |Q.weights i * reproducingKernel p (Q.nodes i) x| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← abs_mul]; congr 1; ring
    _ ≤ ∑ i : Fin M, domainSupNorm Ω f * |Q.weights i * reproducingKernel p (Q.nodes i) x| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_le_domainSupNorm hΩ_comp hf (hnodes i)) (abs_nonneg _)
    _ = domainSupNorm Ω f * lebesgueKernelSum Q p x := by
        rw [← Finset.mul_sum, lebesgueKernelSum_apply]
    _ ≤ domainSupNorm Ω f * lebesgueConstant Q p Ω :=
        mul_le_mul_of_nonneg_left (lebesgueKernelSum_le_lebesgueConstant Q hp hΩ_comp hx)
          (domainSupNorm_nonneg Ω f)
    _ = lebesgueConstant Q p Ω * domainSupNorm Ω f := mul_comm _ _

/-- **Lebesgue constant as $C(\Omega)$ operator norm**: when `Ω` is compact and nonempty,
`∀ i, 0 ≤ Q.weights i`, `HasNodesIn Q Ω`, and `∀ j, Continuous (p j)`, the operator norm of
`hyperinterp` on `C(S², ℝ)` equipped with `domainSupNorm Ω` equals `lebesgueConstant Q p Ω`. -/
theorem lebesgueConstant_eq_sSup_opNorm {M N : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hw : ∀ i, 0 ≤ Q.weights i) (hnodes : HasNodesIn Q Ω) (hp : ∀ j, Continuous (p j)) :
    sSup {r : ℝ | ∃ f : C(Metric.sphere (0 : E3) 1, ℝ),
        0 < domainSupNorm Ω f ∧
          r = domainSupNorm Ω (Quadrature.hyperinterp Q.weights Q.nodes p f) /
            domainSupNorm Ω f} =
      lebesgueConstant Q p Ω := by
  let S : Set ℝ := {r : ℝ | ∃ f : C(Metric.sphere (0 : E3) 1, ℝ),
    0 < domainSupNorm Ω f ∧
      r = domainSupNorm Ω (Quadrature.hyperinterp Q.weights Q.nodes p f) / domainSupNorm Ω f}
  let oneC : C(Metric.sphere (0 : E3) 1, ℝ) := 1
  have h1_norm : domainSupNorm Ω oneC = 1 := by
    obtain ⟨u₀, hu₀⟩ := hΩ_ne
    refine le_antisymm (domainSupNorm_le_of_forall zero_le_one fun u _ ↦ by simp [oneC]) ?_
    simpa [oneC] using abs_le_domainSupNorm hΩ_comp oneC.continuous.continuousOn hu₀
  have h1_pos : 0 < domainSupNorm Ω oneC := by rw [h1_norm]; exact zero_lt_one
  have hS_ne : S.Nonempty := ⟨_, ⟨oneC, h1_pos, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨lebesgueConstant Q p Ω, by
    rintro _ ⟨f, hf_pos, rfl⟩
    rw [div_le_iff₀ hf_pos]
    exact domainSupNorm_hyperinterp_le hΩ_comp hΩ_ne hnodes hp f.continuous.continuousOn⟩
  refine le_antisymm (csSup_le hS_ne fun r ⟨f, hf_pos, hreq⟩ ↦ by
    rw [hreq, div_le_iff₀ hf_pos]
    exact domainSupNorm_hyperinterp_le hΩ_comp hΩ_ne hnodes hp f.continuous.continuousOn) ?_
  by_cases hlam : lebesgueConstant Q p Ω = 0
  · rw [hlam]
    exact (div_nonneg (domainSupNorm_nonneg Ω _) (domainSupNorm_nonneg Ω _)).trans
      (le_csSup hS_bdd ⟨oneC, h1_pos, rfl⟩)
  · have hlam_pos : 0 < lebesgueConstant Q p Ω :=
      lt_of_le_of_ne (lebesgueConstant_nonneg Q p Ω) (Ne.symm hlam)
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := lebesgueConstant_attained Q hp hΩ_comp hΩ_ne
    let φ : Metric.sphere (0 : E3) 1 → ℝ := fun y ↦ reproducingKernel p y x₀
    have hφ_cont : Continuous φ :=
      continuous_sum_local Finset.univ _ fun j _ ↦ (hp j).mul continuous_const
    let nz : Finset (Fin M) := Finset.univ.filter fun i ↦ φ (Q.nodes i) ≠ 0
    have hnz : nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : lebesgueKernelSum Q p x₀ = 0 := by
        rw [lebesgueKernelSum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : i ∉ nz := hempty ▸ Finset.notMem_empty i
        simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [φ] at hi; simp [hi]
      linarith
    let S_abs : Finset ℝ := nz.image fun i ↦ |φ (Q.nodes i)|
    have hS_abs : S_abs.Nonempty := hnz.image _
    let δ : ℝ := S_abs.min' hS_abs
    have hδ_pos : 0 < δ := by
      obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_abs hS_abs)
      dsimp only [δ]
      rw [← hi₁_eq]
      exact abs_pos.mpr (Finset.mem_filter.mp hi₁).2
    let f : C(Metric.sphere (0 : E3) 1, ℝ) :=
      ⟨fun y ↦ max (-1) (min 1 (φ y / δ)),
        continuous_const.max (continuous_const.min (hφ_cont.div_const δ))⟩
    have hf_le1 : ∀ y : Metric.sphere (0 : E3) 1, |f y| ≤ 1 := fun y ↦
      abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩
    have hf_sign : ∀ i ∈ nz, (φ (Q.nodes i) < 0 → f (Q.nodes i) = -1) ∧
        (0 < φ (Q.nodes i) → f (Q.nodes i) = 1) := fun i hi ↦ by
      have hle_abs : δ ≤ |φ (Q.nodes i)| :=
        Finset.min'_le S_abs _ (Finset.mem_image_of_mem _ hi)
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · have hdiv : φ (Q.nodes i) / δ ≤ -1 := by
          rw [div_le_iff₀ hδ_pos]; rw [abs_of_neg hlt] at hle_abs; linarith
        dsimp [f]; rw [min_eq_right (hdiv.trans (by norm_num)), max_eq_left hdiv]
      · have hdiv : 1 ≤ φ (Q.nodes i) / δ := by
          rw [le_div_iff₀ hδ_pos, one_mul]; rwa [abs_of_pos hgt] at hle_abs
        dsimp [f]; rw [min_eq_left hdiv, max_eq_right (by norm_num)]
    obtain ⟨i₀, hi₀⟩ := hnz
    have hi₀_abs : |f (Q.nodes i₀)| = 1 := by
      rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi₀).2 with hlt | hgt
      · rw [(hf_sign i₀ hi₀).1 hlt]; norm_num
      · rw [(hf_sign i₀ hi₀).2 hgt]; norm_num
    have hf_norm : domainSupNorm Ω f = 1 := by
      refine le_antisymm (domainSupNorm_le_of_forall zero_le_one fun y _ ↦ hf_le1 y) ?_
      calc (1 : ℝ) = |f (Q.nodes i₀)| := hi₀_abs.symm
        _ ≤ domainSupNorm Ω f := abs_le_domainSupNorm hΩ_comp f.continuous.continuousOn (hnodes i₀)
    have hf_pos : 0 < domainSupNorm Ω f := by rw [hf_norm]; exact zero_lt_one
    have hhyp_x0 :
        Quadrature.hyperinterp Q.weights Q.nodes p f x₀ = lebesgueConstant Q p Ω := by
      rw [hx₀_eq, lebesgueKernelSum_apply, hyperinterp_eq_sum_reproducingKernel]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Q.weights i * f (Q.nodes i) * φ (Q.nodes i) = |Q.weights i * φ (Q.nodes i)|
      by_cases hi : i ∈ nz
      · rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with hlt | hgt
        · rw [(hf_sign i hi).1 hlt, mul_neg_one, neg_mul,
            abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hw i) hlt.le)]
        · rw [(hf_sign i hi).2 hgt, mul_one, abs_of_nonneg (mul_nonneg (hw i) hgt.le)]
      · have hzero : φ (Q.nodes i) = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hzero]
    have hhyp_cont : Continuous (Quadrature.hyperinterp Q.weights Q.nodes p f) :=
      continuous_sum_local Finset.univ _ fun j _ ↦ continuous_const.mul (hp j)
    have hle_op : lebesgueConstant Q p Ω ≤
        domainSupNorm Ω (Quadrature.hyperinterp Q.weights Q.nodes p f) / domainSupNorm Ω f := by
      rw [hf_norm, div_one, ← hhyp_x0]
      exact (le_abs_self _).trans (abs_le_domainSupNorm hΩ_comp hhyp_cont.continuousOn hx₀)
    exact hle_op.trans (le_csSup hS_bdd ⟨f, hf_pos, rfl⟩)

/-- **Classical $L^\infty(\Omega)$ hyperinterpolation error bound** (`hi2`):
if `Ω ⊆ S²` is compact and nonempty, `Q` has nodes in `Ω`, `p` is `Q`-orthonormal spanning
`Quadrature.spherePolySubmodule n`, and `ContinuousOn f Ω`, then `domainSupNorm Ω (f -
hyperinterp Q.weights Q.nodes p f) ≤ (1 + lebesgueConstant Q p Ω) * bestApproxError Ω n f`. -/
theorem hyperinterp_sup_error_le {M N n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hnodes : HasNodesIn Q Ω)
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n)
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    domainSupNorm Ω (f - Quadrature.hyperinterp Q.weights Q.nodes p f) ≤
      (1 + lebesgueConstant Q p Ω) * bestApproxError Ω n f := by
  have hp_cont : ∀ j : Fin N, Continuous (p j) := fun j ↦
    @Quadrature.continuous_of_mem_spherePolySubmodule n (p j)
      (hp_span ▸ Submodule.subset_span ⟨j, rfl⟩)
  have hhyp_cont (g : Metric.sphere (0 : E3) 1 → ℝ) :
      Continuous (Quadrature.hyperinterp Q.weights Q.nodes p g) :=
    continuous_sum_local Finset.univ _ fun j _ ↦ continuous_const.mul (hp_cont j)
  let C : ℝ := 1 + lebesgueConstant Q p Ω
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (lebesgueConstant_nonneg Q p Ω)
  have hbound_q : ∀ q ∈ Quadrature.spherePolySubmodule n,
      domainSupNorm Ω (f - Quadrature.hyperinterp Q.weights Q.nodes p f) ≤
        C * domainSupNorm Ω (f - q) := by
    intro q hq
    have hq_cont : Continuous q := Quadrature.continuous_of_mem_spherePolySubmodule hq
    have hsplit : f - Quadrature.hyperinterp Q.weights Q.nodes p f =
        (f - q) - Quadrature.hyperinterp Q.weights Q.nodes p (f - q) := by
      rw [Quadrature.hyperinterp_sub,
        hyperinterp_eq_self_of_mem_spherePolySubmodule hp_orth hp_span hq]
      ext u; simp
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := domainSupNorm_attained hΩ_comp hΩ_ne
      (hf.sub (hhyp_cont f).continuousOn)
    rw [hx₀_eq, hsplit]
    have h1 : |(f - q) x₀| ≤ domainSupNorm Ω (f - q) :=
      abs_le_domainSupNorm hΩ_comp (hf.sub hq_cont.continuousOn) hx₀
    have h2 : |Quadrature.hyperinterp Q.weights Q.nodes p (f - q) x₀| ≤
        lebesgueConstant Q p Ω * domainSupNorm Ω (f - q) :=
      (abs_le_domainSupNorm hΩ_comp (hhyp_cont (f - q)).continuousOn hx₀).trans
        (domainSupNorm_hyperinterp_le hΩ_comp hΩ_ne hnodes hp_cont (hf.sub hq_cont.continuousOn))
    calc |((f - q) - Quadrature.hyperinterp Q.weights Q.nodes p (f - q)) x₀|
        ≤ |(f - q) x₀| + |Quadrature.hyperinterp Q.weights Q.nodes p (f - q) x₀| := abs_sub _ _
      _ ≤ domainSupNorm Ω (f - q) + lebesgueConstant Q p Ω * domainSupNorm Ω (f - q) :=
          add_le_add h1 h2
      _ = C * domainSupNorm Ω (f - q) := by ring
  rw [← div_le_iff₀' hC_pos]
  refine le_csInf ⟨domainSupNorm Ω (f - 0), ⟨0, Submodule.zero_mem _, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [div_le_iff₀' hC_pos]; exact hbound_q q hq

/-- Operator-norm `sSup` variant of `hyperinterp_sup_error_le` under nonnegative weights
`∀ i, 0 ≤ Q.weights i`. -/
theorem hyperinterp_sup_error_le_opNorm {M N n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hw : ∀ i, 0 ≤ Q.weights i) (hnodes : HasNodesIn Q Ω)
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n)
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f Ω) :
    domainSupNorm Ω (f - Quadrature.hyperinterp Q.weights Q.nodes p f) ≤
      (1 + sSup {r : ℝ | ∃ g : C(Metric.sphere (0 : E3) 1, ℝ),
          0 < domainSupNorm Ω g ∧
            r = domainSupNorm Ω (Quadrature.hyperinterp Q.weights Q.nodes p g) /
              domainSupNorm Ω g}) *
        bestApproxError Ω n f := by
  have hp_cont : ∀ j : Fin N, Continuous (p j) := fun j ↦
    @Quadrature.continuous_of_mem_spherePolySubmodule n (p j)
      (hp_span ▸ Submodule.subset_span ⟨j, rfl⟩)
  rw [lebesgueConstant_eq_sSup_opNorm hΩ_comp hΩ_ne hw hnodes hp_cont]
  exact hyperinterp_sup_error_le hΩ_comp hΩ_ne hnodes hp_orth hp_span hf

end ErrorBounds

end HyperinterpolationBounds

end Papers.arxiv_2403_05733

end
