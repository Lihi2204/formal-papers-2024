module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.Homotopy.Lifting
public import Papers.arxiv_2409_01651.RealDessin
public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Discs
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
public import TauCeti.Analysis.Polynomial.Order
public import TauCeti.Topology.Covering.Convex

/-!
# Coprime Real Rational Maps on `OnePoint ℂ` and Slit-Hemisphere Trivialization

This module constructs the finite holomorphic branched cover
`f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)` associated to a coprime pair of real
polynomials `A, B : Polynomial ℝ` with `1 ≤ max A.natDegree B.natDegree`, establishes its complex
conjugation equivariance, local multiplicities at zeros and poles, and degree formula, and builds
the star-convex slit-hemisphere trivialization and local monodromy cycle correspondences needed to
extract a combinatorial real dessin (`arXiv:2409.01651v1`, Section 3, lines 433–476).

## Main declarations

* `Papers.arxiv_2409_01651.ratHolomorphicMap`: finite holomorphic map on `OnePoint ℂ` induced by
  a coprime real polynomial pair `(A, B)` of positive maximum degree.
* `Papers.arxiv_2409_01651.ratHolomorphicMap_conjProj`,
  `Papers.arxiv_2409_01651.degree_ratHolomorphicMap`: conjugation equivariance and degree
  formula `degree = max A.natDegree B.natDegree`.
* `Papers.arxiv_2409_01651.localMultiplicity_ratHolomorphicMap_of_num_zero`,
  `Papers.arxiv_2409_01651.localMultiplicity_ratHolomorphicMap_of_denom_zero`: local
  multiplicities at finite zeros and poles.

## Formalization Notes

* None.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Filter Function Metric OnePoint Polynomial Set Topology TauCeti
open TauCeti.RiemannSurface
open scoped Manifold

/-! ### 1. Local Holomorphicity and Multiplicity of Coprime Polynomial Fractions -/

/-- Evaluation of a complex polynomial fraction `P(z) / Q(z)` into `OnePoint ℂ`, sending poles
`Q(z) = 0` to `∞`. -/
def evalComplexFrac (P Q : Polynomial ℂ) (z : ℂ) : OnePoint ℂ :=
  if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ)

@[simp]
theorem evalComplexFrac_of_eq_zero {P Q : Polynomial ℂ} {z : ℂ} (hz : Q.eval z = 0) :
    evalComplexFrac P Q z = ∞ := by
  simp [evalComplexFrac, hz]

theorem evalComplexFrac_of_ne_zero {P Q : Polynomial ℂ} {z : ℂ} (hz : Q.eval z ≠ 0) :
    evalComplexFrac P Q z = ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ) := by
  simp [evalComplexFrac, hz]

private theorem mdifferentiableAt_evalComplexFrac {P Q : Polynomial ℂ} {z₀ : ℂ}
    (hPQ : ¬ (P.eval z₀ = 0 ∧ Q.eval z₀ = 0)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (evalComplexFrac P Q) z₀ := by
  by_cases hQ0 : Q.eval z₀ = 0
  · have hP0 : P.eval z₀ ≠ 0 := fun hP0 ↦ hPQ ⟨hP0, hQ0⟩
    have hev : evalComplexFrac P Q =ᶠ[𝓝 z₀]
        fun z ↦ (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm (Q.eval z / P.eval z) := by
      have hopen : IsOpen {z : ℂ | P.eval z ≠ 0} := isOpen_ne.preimage P.continuous
      filter_upwards [hopen.mem_nhds hP0] with z hz
      by_cases hQz : Q.eval z = 0
      · simp [evalComplexFrac, hQz]
      · have hquot : Q.eval z / P.eval z ≠ 0 := div_ne_zero hQz hz
        rw [evalComplexFrac_of_ne_zero hQz, invChart_symm_of_ne_zero hquot, inv_div]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hdiv : DifferentiableAt ℂ (fun z ↦ Q.eval z / P.eval z) z₀ :=
      Q.differentiableAt.div P.differentiableAt hP0
    exact ((contMDiff_invChart_symm _).mdifferentiableAt (by simp)).comp z₀ hdiv.mdifferentiableAt
  · have hev : evalComplexFrac P Q =ᶠ[𝓝 z₀]
        fun z ↦ ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ) := by
      have hopen : IsOpen {z : ℂ | Q.eval z ≠ 0} := isOpen_ne.preimage Q.continuous
      filter_upwards [hopen.mem_nhds hQ0] with z hz
      exact evalComplexFrac_of_ne_zero hz
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hdiv : DifferentiableAt ℂ (fun z ↦ P.eval z / Q.eval z) z₀ :=
      P.differentiableAt.div Q.differentiableAt hQ0
    exact ((contMDiff_coe _).mdifferentiableAt (by simp)).comp z₀ hdiv.mdifferentiableAt

private theorem analyticOrderNatAt_div_poly {P Q : Polynomial ℂ} {z₀ : ℂ}
    (hP : P ≠ 0) (hQ0 : Q.eval z₀ ≠ 0) :
    analyticOrderNatAt (fun z ↦ P.eval z / Q.eval z) z₀ = P.rootMultiplicity z₀ := by
  have hP_an : AnalyticAt ℂ (fun z ↦ P.eval z) z₀ := (AnalyticOnNhd.eval_polynomial P) z₀ trivial
  have hQ_inv : AnalyticAt ℂ (fun z ↦ (Q.eval z)⁻¹) z₀ :=
    ((AnalyticOnNhd.eval_polynomial Q) z₀ trivial).inv hQ0
  have hordP : analyticOrderAt (fun z ↦ P.eval z) z₀ = P.rootMultiplicity z₀ :=
    Polynomial.analyticOrderAt_eval hP z₀
  have hordQ : analyticOrderAt (fun z ↦ (Q.eval z)⁻¹) z₀ = 0 :=
    hQ_inv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hQ0)
  have hdiv_eq : (fun z ↦ P.eval z / Q.eval z) = (fun z ↦ P.eval z) * (fun z ↦ (Q.eval z)⁻¹) := by
    ext z; exact div_eq_mul_inv _ _
  have hord : analyticOrderAt (fun z ↦ P.eval z / Q.eval z) z₀ = P.rootMultiplicity z₀ := by
    rw [hdiv_eq, analyticOrderAt_mul hP_an hQ_inv, hordP, hordQ, add_zero]
  simp [analyticOrderNatAt, hord]

private theorem localMultiplicity_evalComplexFrac_of_num_zero {P Q : Polynomial ℂ} {z₀ : ℂ}
    (hP : P ≠ 0) (hP0 : P.eval z₀ = 0) (hQ0 : Q.eval z₀ ≠ 0) :
    localMultiplicity (evalComplexFrac P Q) z₀ = P.rootMultiplicity z₀ := by
  have hf0 : evalComplexFrac P Q z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    rw [evalComplexFrac_of_ne_zero hQ0, hP0, zero_div]
  have hev : (fun z ↦ chartAt ℂ (evalComplexFrac P Q z₀)
        (evalComplexFrac P Q ((chartAt ℂ z₀).symm z)) -
        chartAt ℂ (evalComplexFrac P Q z₀) (evalComplexFrac P Q z₀)) =ᶠ[𝓝 (chartAt ℂ z₀ z₀)]
      fun z ↦ P.eval z / Q.eval z := by
    have hopen : IsOpen {z : ℂ | Q.eval z ≠ 0} := isOpen_ne.preimage Q.continuous
    filter_upwards [hopen.mem_nhds hQ0] with z hz
    simp [hf0, chartAt_coe, evalComplexFrac_of_ne_zero hz]
  rw [localMultiplicity_def, TauCeti.analyticOrderNatAt_congr hev]
  simpa using analyticOrderNatAt_div_poly hP hQ0

private theorem localMultiplicity_evalComplexFrac_of_denom_zero {P Q : Polynomial ℂ} {z₀ : ℂ}
    (hQ : Q ≠ 0) (hP0 : P.eval z₀ ≠ 0) (hQ0 : Q.eval z₀ = 0) :
    localMultiplicity (evalComplexFrac P Q) z₀ = Q.rootMultiplicity z₀ := by
  have hf0 : evalComplexFrac P Q z₀ = ∞ := evalComplexFrac_of_eq_zero hQ0
  have hev : (fun z ↦ chartAt ℂ (evalComplexFrac P Q z₀)
        (evalComplexFrac P Q ((chartAt ℂ z₀).symm z)) -
        chartAt ℂ (evalComplexFrac P Q z₀) (evalComplexFrac P Q z₀)) =ᶠ[𝓝 (chartAt ℂ z₀ z₀)]
      fun z ↦ Q.eval z / P.eval z := by
    have hopen : IsOpen {z : ℂ | P.eval z ≠ 0} := isOpen_ne.preimage P.continuous
    filter_upwards [hopen.mem_nhds hP0] with z hz
    by_cases hQz : Q.eval z = 0
    · simp [hf0, chartAt_infty, hQz]
    · simp [hf0, chartAt_infty, evalComplexFrac_of_ne_zero hQz]
  rw [localMultiplicity_def, TauCeti.analyticOrderNatAt_congr hev]
  simpa using analyticOrderNatAt_div_poly hQ hP0

/-! ### 2. Coprime Real Polynomial Pair on `OnePoint ℂ` -/

/-- Complexification of a real polynomial via `algebraMap ℝ ℂ`. -/
abbrev complexifyPoly (P : Polynomial ℝ) : Polynomial ℂ :=
  P.map (algebraMap ℝ ℂ)

theorem complexifyPoly_ne_zero {P : Polynomial ℝ} (hP : P ≠ 0) :
    complexifyPoly P ≠ 0 :=
  Polynomial.map_ne_zero hP

theorem natDegree_complexifyPoly (P : Polynomial ℝ) :
    (complexifyPoly P).natDegree = P.natDegree :=
  P.natDegree_map_eq_of_injective (RingHom.injective _)

private theorem isCoprime_complexifyPoly {A B : Polynomial ℝ} (hCop : IsCoprime A B) :
    IsCoprime (complexifyPoly A) (complexifyPoly B) :=
  hCop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))

theorem not_both_eval_zero_of_isCoprime {A B : Polynomial ℝ} (hCop : IsCoprime A B)
    (z : ℂ) : ¬ ((complexifyPoly A).eval z = 0 ∧ (complexifyPoly B).eval z = 0) := by
  rintro ⟨hAz, hBz⟩
  obtain ⟨u, v, huv⟩ := isCoprime_complexifyPoly hCop
  have hev := congrArg (Polynomial.eval z) huv
  simp [hAz, hBz] at hev

private theorem eval_complexifyPoly_conj (P : Polynomial ℝ) (z : ℂ) :
    Polynomial.eval (starRingEnd ℂ z) (complexifyPoly P) =
      starRingEnd ℂ (Polynomial.eval z (complexifyPoly P)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.map_monomial]

theorem eval_complexifyPoly_real (P : Polynomial ℝ) (x : ℝ) :
    Polynomial.eval (x : ℂ) (complexifyPoly P) = ((Polynomial.eval x P : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.map_monomial]

/-- Sphere-valued rational map `(A / B) : OnePoint ℂ → OnePoint ℂ` associated to real polynomials
`A, B : Polynomial ℝ`. -/
def ratSphereFun (A B : Polynomial ℝ) (p : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec
    (evalComplexFrac ((complexifyPoly A).reflect (max A.natDegree B.natDegree))
      ((complexifyPoly B).reflect (max A.natDegree B.natDegree)) 0)
    (fun z ↦ evalComplexFrac (complexifyPoly A) (complexifyPoly B) z) p

@[simp] theorem ratSphereFun_infty (A B : Polynomial ℝ) :
    ratSphereFun A B ∞ = evalComplexFrac ((complexifyPoly A).reflect (max A.natDegree B.natDegree))
      ((complexifyPoly B).reflect (max A.natDegree B.natDegree)) 0 := by rfl

@[simp] theorem ratSphereFun_coe (A B : Polynomial ℝ) (z : ℂ) :
    ratSphereFun A B (z : OnePoint ℂ) =
      evalComplexFrac (complexifyPoly A) (complexifyPoly B) z := by rfl

private theorem eval_reflect_zero (P : Polynomial ℂ) (d : ℕ) :
    Polynomial.eval 0 (P.reflect d) = P.coeff d := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, revAt_zero]

private theorem ratSphereFun_invChart_symm (A B : Polynomial ℝ) (w : ℂ) :
    ratSphereFun A B (invChart.symm w) =
      evalComplexFrac ((complexifyPoly A).reflect (max A.natDegree B.natDegree))
        ((complexifyPoly B).reflect (max A.natDegree B.natDegree)) w := by
  let d := max A.natDegree B.natDegree
  have hAd : (complexifyPoly A).natDegree ≤ d := by simp [d]
  have hBd : (complexifyPoly B).natDegree ≤ d := by simp [d]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [invChart_symm_of_ne_zero hw, ratSphereFun_coe]
    have hB0 : ((complexifyPoly B).reflect d).eval w = 0 ↔ (complexifyPoly B).eval w⁻¹ = 0 := by
      simpa using (complexifyPoly B).eval₂_inv_reflect_eq_zero_iff (RingHom.id ℂ)
        (inv_ne_zero hw) hBd
    by_cases hBw : (complexifyPoly B).eval w⁻¹ = 0
    · rw [evalComplexFrac_of_eq_zero hBw, evalComplexFrac_of_eq_zero (hB0.mpr hBw)]
    · have hBw' : ((complexifyPoly B).reflect d).eval w ≠ 0 := mt hB0.mp hBw
      rw [evalComplexFrac_of_ne_zero hBw, evalComplexFrac_of_ne_zero hBw']
      congr 1
      have hA_mul : ((complexifyPoly A).reflect d).eval w * (w⁻¹) ^ d =
          (complexifyPoly A).eval w⁻¹ := by
        simpa using (complexifyPoly A).eval₂_inv_reflect_mul_pow (RingHom.id ℂ)
          (inv_ne_zero hw) hAd
      have hB_mul : ((complexifyPoly B).reflect d).eval w * (w⁻¹) ^ d =
          (complexifyPoly B).eval w⁻¹ := by
        simpa using (complexifyPoly B).eval₂_inv_reflect_mul_pow (RingHom.id ℂ)
          (inv_ne_zero hw) hBd
      rw [← hA_mul, ← hB_mul, mul_div_mul_right _ _ (pow_ne_zero d (inv_ne_zero hw))]

private theorem not_both_reflect_zero {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    let d := max A.natDegree B.natDegree
    ¬ (((complexifyPoly A).reflect d).eval 0 = 0 ∧
       ((complexifyPoly B).reflect d).eval 0 = 0) := by
  intro d ⟨hA0, hB0⟩
  rw [eval_reflect_zero] at hA0 hB0
  rcases le_total A.natDegree B.natDegree with hle | hle
  · have hd : d = (complexifyPoly B).natDegree := by simp [d, max_eq_right hle]
    rw [hd, Polynomial.coeff_natDegree] at hB0
    exact leadingCoeff_ne_zero.mpr (complexifyPoly_ne_zero hB) hB0
  · have hd : d = (complexifyPoly A).natDegree := by simp [d, max_eq_left hle]
    rw [hd, Polynomial.coeff_natDegree] at hA0
    exact leadingCoeff_ne_zero.mpr (complexifyPoly_ne_zero hA) hA0

private theorem mdifferentiable_ratSphereFun {A B : Polynomial ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ratSphereFun A B) := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    have hev : ratSphereFun A B =ᶠ[𝓝 (∞ : OnePoint ℂ)]
        fun x ↦ evalComplexFrac
          ((complexifyPoly A).reflect (max A.natDegree B.natDegree))
          ((complexifyPoly B).reflect (max A.natDegree B.natDegree)) (invChart x) := by
      filter_upwards [invChart.open_source.mem_nhds (by simp)] with x hx
      rw [← ratSphereFun_invChart_symm A B (invChart x), invChart.left_inv hx]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (mdifferentiableAt_evalComplexFrac (not_both_reflect_zero hA hB)).comp_of_eq ∞
      (mdifferentiableAt_atlas (Or.inr rfl) (by simp)) (by simp)
  | coe z =>
    have hev : ratSphereFun A B =ᶠ[𝓝 (z : OnePoint ℂ)]
        fun x ↦ evalComplexFrac (complexifyPoly A) (complexifyPoly B) (affineChart x) := by
      filter_upwards [affineChart.open_source.mem_nhds (by simp)] with x hx
      induction x using OnePoint.rec with
      | infty => simp at hx
      | coe w => simp
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (mdifferentiableAt_evalComplexFrac (not_both_eval_zero_of_isCoprime hCop z)).comp_of_eq
      (z : OnePoint ℂ) (mdifferentiableAt_atlas (Or.inl rfl) (by simp)) (by simp)

private theorem exists_ne_ratSphereFun {A B : Polynomial ℝ}
    (hB : B ≠ 0) (hDeg : 1 ≤ max A.natDegree B.natDegree) :
    ∃ p q : OnePoint ℂ, ratSphereFun A B p ≠ ratSphereFun A B q := by
  have hBℂ : complexifyPoly B ≠ 0 := complexifyPoly_ne_zero hB
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, (complexifyPoly B).eval z₁ ≠ 0 := by
    by_contra! hall
    exact hBℂ (Polynomial.funext fun z ↦ by simp [hall z])
  have hfz₁ : ratSphereFun A B (z₁ : OnePoint ℂ) ≠ ∞ := by
    simp [evalComplexFrac_of_ne_zero hz₁]
  by_cases hBdeg : 1 ≤ B.natDegree
  · have hd_pos : 0 < (complexifyPoly B).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [natDegree_complexifyPoly]; omega)
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hd_pos
    refine ⟨(z₀ : OnePoint ℂ), (z₁ : OnePoint ℂ), ?_⟩
    rw [ratSphereFun_coe, evalComplexFrac_of_eq_zero hz₀]
    exact hfz₁.symm
  · have hB0 : B.natDegree = 0 := by omega
    have hAdeg : 1 ≤ A.natDegree := by omega
    have hd : max A.natDegree B.natDegree = A.natDegree := max_eq_left (by omega)
    have hB_inf : ((complexifyPoly B).reflect (max A.natDegree B.natDegree)).eval 0 = 0 := by
      rw [eval_reflect_zero, hd]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_complexifyPoly, hB0]; omega)
    refine ⟨∞, (z₁ : OnePoint ℂ), ?_⟩
    rw [ratSphereFun_infty, evalComplexFrac_of_eq_zero hB_inf]
    exact hfz₁.symm

/-- The finite holomorphic branched cover `OnePoint ℂ → OnePoint ℂ` induced by a coprime pair of
nonzero real polynomials `(A, B)` with `1 ≤ max A.natDegree B.natDegree`. -/
def ratHolomorphicMap (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B)
    (hDeg : 1 ≤ max A.natDegree B.natDegree) : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  FiniteHolomorphicMap.ofMDifferentiable (mdifferentiable_ratSphereFun hA hB hCop)
    (exists_ne_ratSphereFun hB hDeg)

@[simp]
theorem coe_ratHolomorphicMap (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) :
    ⇑(ratHolomorphicMap A B hA hB hCop hDeg) = ratSphereFun A B :=
  FiniteHolomorphicMap.coe_ofMDifferentiable _ _

theorem ratHolomorphicMap_coe_of_ne_zero {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) {z : ℂ}
    (hz : (complexifyPoly B).eval z ≠ 0) :
    ratHolomorphicMap A B hA hB hCop hDeg (z : OnePoint ℂ) =
      (((complexifyPoly A).eval z / (complexifyPoly B).eval z : ℂ) : OnePoint ℂ) := by
  rw [coe_ratHolomorphicMap, ratSphereFun_coe, evalComplexFrac_of_ne_zero hz]

theorem ratHolomorphicMap_coe_of_eq_zero {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) {z : ℂ}
    (hz : (complexifyPoly B).eval z = 0) :
    ratHolomorphicMap A B hA hB hCop hDeg (z : OnePoint ℂ) = ∞ := by
  rw [coe_ratHolomorphicMap, ratSphereFun_coe, evalComplexFrac_of_eq_zero hz]

theorem ratHolomorphicMap_real_of_ne_zero {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) {x : ℝ}
    (hx : B.eval x ≠ 0) :
    ratHolomorphicMap A B hA hB hCop hDeg ((x : ℂ) : OnePoint ℂ) =
      (((A.eval x / B.eval x : ℝ) : ℂ) : OnePoint ℂ) := by
  have hxℂ : Polynomial.eval (x : ℂ) (complexifyPoly B) ≠ 0 := by
    rw [eval_complexifyPoly_real]; exact Complex.ofReal_ne_zero.mpr hx
  rw [ratHolomorphicMap_coe_of_ne_zero hA hB hCop hDeg hxℂ,
    eval_complexifyPoly_real A x, eval_complexifyPoly_real B x, Complex.ofReal_div]

/-- Complex conjugation equivariance of `ratHolomorphicMap`. -/
theorem ratHolomorphicMap_conjProj (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) (p : OnePoint ℂ) :
    ratHolomorphicMap A B hA hB hCop hDeg (RealDessin.conjProj p) =
      RealDessin.conjProj (ratHolomorphicMap A B hA hB hCop hDeg p) := by
  rw [coe_ratHolomorphicMap]
  induction p using OnePoint.rec with
  | infty =>
    rw [RealDessin.conjProj_infty, ratSphereFun_infty]
    let d := max A.natDegree B.natDegree
    have hAc : ((complexifyPoly A).reflect d).eval 0 = (A.coeff d : ℂ) := by
      rw [eval_reflect_zero, Polynomial.coeff_map]; rfl
    have hBc : ((complexifyPoly B).reflect d).eval 0 = (B.coeff d : ℂ) := by
      rw [eval_reflect_zero, Polynomial.coeff_map]; rfl
    by_cases hB0 : B.coeff d = 0
    · have hB0' : ((complexifyPoly B).reflect d).eval 0 = 0 := by simp [hBc, hB0]
      rw [evalComplexFrac_of_eq_zero hB0', RealDessin.conjProj_infty]
    · have hB0' : ((complexifyPoly B).reflect d).eval 0 ≠ 0 := by
        rw [hBc]; exact Complex.ofReal_ne_zero.mpr hB0
      rw [evalComplexFrac_of_ne_zero hB0', hAc, hBc, ← Complex.ofReal_div,
        RealDessin.conjProj_coe, Complex.conj_ofReal]
  | coe z =>
    rw [RealDessin.conjProj_coe, ratSphereFun_coe, ratSphereFun_coe]
    by_cases hBz : Polynomial.eval z (complexifyPoly B) = 0
    · have hBc : Polynomial.eval (starRingEnd ℂ z) (complexifyPoly B) = 0 := by
        rw [eval_complexifyPoly_conj, hBz, map_zero]
      rw [evalComplexFrac_of_eq_zero hBc, evalComplexFrac_of_eq_zero hBz,
        RealDessin.conjProj_infty]
    · have hBc : Polynomial.eval (starRingEnd ℂ z) (complexifyPoly B) ≠ 0 := by
        rw [eval_complexifyPoly_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr hBz
      rw [evalComplexFrac_of_ne_zero hBc, evalComplexFrac_of_ne_zero hBz,
        eval_complexifyPoly_conj A z, eval_complexifyPoly_conj B z,
        RealDessin.conjProj_coe, map_div₀]

private theorem localMultiplicity_ratHolomorphicMap_coe {A B : Polynomial ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree)
    (z : ℂ) :
    localMultiplicity (ratHolomorphicMap A B hA hB hCop hDeg) (z : OnePoint ℂ) =
      localMultiplicity (evalComplexFrac (complexifyPoly A) (complexifyPoly B)) z := by
  let g : OnePoint ℂ → OnePoint ℂ := ratHolomorphicMap A B hA hB hCop hDeg
  have heq : g ∘ ((↑) : ℂ → OnePoint ℂ) =
      evalComplexFrac (complexifyPoly A) (complexifyPoly B) := by ext w; simp [g]
  have hcomp : localMultiplicity (g ∘ ((↑) : ℂ → OnePoint ℂ)) z =
      localMultiplicity g (z : OnePoint ℂ) * localMultiplicity ((↑) : ℂ → OnePoint ℂ) z :=
    localMultiplicity_comp_of_eventually_mdifferentiableAt
      (.of_forall (ratHolomorphicMap A B hA hB hCop hDeg).holomorphic)
      (.of_forall fun _ ↦ (contMDiff_coe _).mdifferentiableAt (by simp))
  have hcoe_mult : localMultiplicity ((↑) : ℂ → OnePoint ℂ) z = 1 := by
    simpa [localMultiplicity_def, chartAt_coe] using localMultiplicity_id z
  rw [heq, hcoe_mult, mul_one] at hcomp; exact hcomp.symm

/-- Local multiplicity at a finite root of the numerator `A`. -/
theorem localMultiplicity_ratHolomorphicMap_of_num_zero {A B : Polynomial ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree)
    {z : ℂ} (hAz : (complexifyPoly A).eval z = 0) :
    localMultiplicity (ratHolomorphicMap A B hA hB hCop hDeg) (z : OnePoint ℂ) =
      (complexifyPoly A).rootMultiplicity z :=
  (localMultiplicity_ratHolomorphicMap_coe hA hB hCop hDeg z).trans
    (localMultiplicity_evalComplexFrac_of_num_zero (complexifyPoly_ne_zero hA) hAz
      (fun hBz ↦ not_both_eval_zero_of_isCoprime hCop z ⟨hAz, hBz⟩))

/-- Local multiplicity at a finite root of the denominator `B`. -/
theorem localMultiplicity_ratHolomorphicMap_of_denom_zero {A B : Polynomial ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree)
    {z : ℂ} (hBz : (complexifyPoly B).eval z = 0) :
    localMultiplicity (ratHolomorphicMap A B hA hB hCop hDeg) (z : OnePoint ℂ) =
      (complexifyPoly B).rootMultiplicity z :=
  (localMultiplicity_ratHolomorphicMap_coe hA hB hCop hDeg z).trans
    (localMultiplicity_evalComplexFrac_of_denom_zero (complexifyPoly_ne_zero hB)
      (fun hAz ↦ not_both_eval_zero_of_isCoprime hCop z ⟨hAz, hBz⟩) hBz)

private theorem localMultiplicity_ratHolomorphicMap_infty_of_lt {A B : Polynomial ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree)
    (hlt : B.natDegree < A.natDegree) :
    ratHolomorphicMap A B hA hB hCop hDeg ∞ = ∞ ∧
      localMultiplicity (ratHolomorphicMap A B hA hB hCop hDeg) ∞ =
        A.natDegree - B.natDegree := by
  let d := max A.natDegree B.natDegree
  have hd : d = A.natDegree := max_eq_left hlt.le
  have hB0 : ((complexifyPoly B).reflect d).eval 0 = 0 := by
    rw [eval_reflect_zero, hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hlt)
  have hA0 : ((complexifyPoly A).reflect d).eval 0 ≠ 0 := by
    intro h0; exact not_both_reflect_zero hA hB ⟨h0, hB0⟩
  have hf_inf : ratHolomorphicMap A B hA hB hCop hDeg ∞ = ∞ := by
    rw [coe_ratHolomorphicMap, ratSphereFun_infty, evalComplexFrac_of_eq_zero hB0]
  refine ⟨hf_inf, ?_⟩
  let g : OnePoint ℂ → OnePoint ℂ := ratHolomorphicMap A B hA hB hCop hDeg
  let h : ℂ → OnePoint ℂ := invChart.symm
  have heq : g ∘ h =
      evalComplexFrac ((complexifyPoly A).reflect d) ((complexifyPoly B).reflect d) := by
    ext w
    change ratHolomorphicMap A B hA hB hCop hDeg (invChart.symm w) = _
    rw [coe_ratHolomorphicMap, ratSphereFun_invChart_symm]
  have hm : localMultiplicity (g ∘ h) 0 = localMultiplicity g (h 0) * localMultiplicity h 0 :=
    localMultiplicity_comp_of_eventually_mdifferentiableAt
      (.of_forall (ratHolomorphicMap A B hA hB hCop hDeg).holomorphic)
      (.of_forall fun _ ↦ (contMDiff_invChart_symm _).mdifferentiableAt (by simp))
  have hh0 : h 0 = ∞ := invChart_symm_zero
  have hinv_mult : localMultiplicity h 0 = 1 := by
    have h1 : (fun z : ℂ ↦ chartAt ℂ (h 0) (h z) - chartAt ℂ (h 0) (h 0)) = fun z ↦ z := by
      ext z; simp [h, chartAt_infty]
    have hid := localMultiplicity_id (0 : ℂ)
    rw [localMultiplicity_def] at hid ⊢
    simpa [h1] using hid
  rw [heq, hh0, hinv_mult, mul_one] at hm
  rw [← hm, localMultiplicity_evalComplexFrac_of_denom_zero
    (Polynomial.reflect_eq_zero_iff.not.mpr (complexifyPoly_ne_zero hB)) hA0 hB0,
    Polynomial.rootMultiplicity_reflect_zero _ (complexifyPoly_ne_zero hB) (by simp [d]),
    hd, natDegree_complexifyPoly]

theorem sum_rootMultiplicity_eq_natDegree (P : Polynomial ℂ) :
    ∑ z ∈ P.roots.toFinset, P.rootMultiplicity z = P.natDegree := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  rw [hsplit.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq P.roots]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Polynomial.count_roots]

/-- The topological degree of `ratHolomorphicMap A B` is `max A.natDegree B.natDegree`. -/
theorem degree_ratHolomorphicMap (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hCop : IsCoprime A B) (hDeg : 1 ≤ max A.natDegree B.natDegree) :
    degree (ratHolomorphicMap A B hA hB hCop hDeg) = max A.natDegree B.natDegree := by
  classical
  let f := ratHolomorphicMap A B hA hB hCop hDeg
  have hBℂ : complexifyPoly B ≠ 0 := complexifyPoly_ne_zero hB
  rw [degree_eq_fiber_sum f ∞]
  let S_fin : Finset (OnePoint ℂ) :=
    (complexifyPoly B).roots.toFinset.map ⟨((↑) : ℂ → OnePoint ℂ), OnePoint.coe_injective⟩
  have hcoe_iff (z : ℂ) : f (z : OnePoint ℂ) = ∞ ↔ z ∈ (complexifyPoly B).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hBℂ, Polynomial.IsRoot.def]
    by_cases hBz : (complexifyPoly B).eval z = 0
    · exact ⟨fun _ ↦ hBz, fun _ ↦ ratHolomorphicMap_coe_of_eq_zero hA hB hCop hDeg hBz⟩
    · rw [show f (z : OnePoint ℂ) = _ from ratHolomorphicMap_coe_of_ne_zero hA hB hCop hDeg hBz]
      exact ⟨fun h ↦ absurd h (OnePoint.coe_ne_infty _), fun h ↦ absurd h hBz⟩
  have hsum_fin : ∑ p ∈ S_fin, localMultiplicity f p = B.natDegree := by
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ z ∈ (complexifyPoly B).roots.toFinset, localMultiplicity f (z : OnePoint ℂ)
      _ = ∑ z ∈ (complexifyPoly B).roots.toFinset, (complexifyPoly B).rootMultiplicity z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hBℂ] at hz
          exact localMultiplicity_ratHolomorphicMap_of_denom_zero hA hB hCop hDeg hz
      _ = (complexifyPoly B).natDegree := sum_rootMultiplicity_eq_natDegree (complexifyPoly B)
      _ = B.natDegree := natDegree_complexifyPoly B
  by_cases hlt : B.natDegree < A.natDegree
  · obtain ⟨hf_inf, hm_inf⟩ := localMultiplicity_ratHolomorphicMap_infty_of_lt hA hB hCop hDeg hlt
    have hfib : (f.finite_fiber ∞).toFinset = insert ∞ S_fin := by
      ext p
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_insert, S_fin, Finset.mem_map, Function.Embedding.coeFn_mk]
      induction p using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hf_inf⟩
      | coe z => simp [hcoe_iff z]
    have hnotMem : (∞ : OnePoint ℂ) ∉ S_fin := by simp [S_fin]
    rw [hfib, Finset.sum_insert hnotMem, hm_inf, hsum_fin, max_eq_left hlt.le]
    omega
  · have hle : A.natDegree ≤ B.natDegree := not_lt.mp hlt
    have hf_inf : f ∞ ≠ ∞ := by
      let d := max A.natDegree B.natDegree
      have hd : d = (complexifyPoly B).natDegree := by simp [d, max_eq_right hle]
      have hB0 : ((complexifyPoly B).reflect d).eval 0 ≠ 0 := by
        rw [eval_reflect_zero, hd, Polynomial.coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hBℂ
      change ratHolomorphicMap A B hA hB hCop hDeg ∞ ≠ ∞
      rw [coe_ratHolomorphicMap, ratSphereFun_infty, evalComplexFrac_of_ne_zero hB0]
      exact OnePoint.coe_ne_infty _
    have hfib : (f.finite_fiber ∞).toFinset = S_fin := by
      ext p
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        S_fin, Finset.mem_map, Function.Embedding.coeFn_mk]
      induction p using OnePoint.rec with
      | infty => simp [hf_inf]
      | coe z => simp [hcoe_iff z]
    rw [hfib, hsum_fin, max_eq_right hle]

/-! ### 3. Conjugation-Equivariant Covers, Target Critical Sets, and Star-Convex Basepoint -/

/-- A finite holomorphic branched cover of `OnePoint ℂ` commuting with complex conjugation
`RealDessin.conjProj`. -/
structure RealHolomorphicCover where
  /-- Underlying finite holomorphic map on the Riemann sphere. -/
  map : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)
  /-- Equivariance under `RealDessin.conjProj`. -/
  map_conjProj : ∀ p : OnePoint ℂ, map (RealDessin.conjProj p) = RealDessin.conjProj (map p)

/-- Package `ratHolomorphicMap` together with its conjugation equivariance. -/
@[expose] def ratRealCover (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hCop : IsCoprime A B)
    (hDeg : 1 ≤ max A.natDegree B.natDegree) : RealHolomorphicCover where
  map := ratHolomorphicMap A B hA hB hCop hDeg
  map_conjProj := ratHolomorphicMap_conjProj A B hA hB hCop hDeg

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

private theorem isLocalPowerAt_conjProj {p : OnePoint ℂ} {e : ℕ}
    (h : TauCeti.IsLocalPowerAt Φ.map p e) :
    TauCeti.IsLocalPowerAt Φ.map (RealDessin.conjProj p) e := by
  obtain ⟨φ, ψ, hp, hmaps, hφp, hψp, hpow⟩ := TauCeti.isLocalPowerAt_iff.mp h
  let cH : OpenPartialHomeomorph ℂ ℂ := Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph
  let cP : OpenPartialHomeomorph (OnePoint ℂ) (OnePoint ℂ) :=
    RealDessin.conjProjHomeomorph.toOpenPartialHomeomorph
  refine TauCeti.isLocalPowerAt_iff.mpr ⟨cP.trans (φ.trans cH), cP.trans (ψ.trans cH), ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa [cP, cH, RealDessin.conjProjHomeomorph_apply, RealDessin.conjProj_conjProj] using hp
  · intro q hq
    have hq' : RealDessin.conjProj q ∈ φ.source := by
      simpa [cP, cH, RealDessin.conjProjHomeomorph_apply] using hq
    have hfq : Φ.map (RealDessin.conjProj q) ∈ ψ.source := hmaps hq'
    rw [Φ.map_conjProj] at hfq
    simpa [cP, cH, RealDessin.conjProjHomeomorph_apply] using hfq
  · simp [cP, cH, RealDessin.conjProjHomeomorph_apply, RealDessin.conjProj_conjProj, hφp]
  · have hcp : RealDessin.conjProj (Φ.map (RealDessin.conjProj p)) = Φ.map p := by
      rw [Φ.map_conjProj, RealDessin.conjProj_conjProj]
    simp [cP, cH, RealDessin.conjProjHomeomorph_apply, hcp, hψp]
  · intro w hw
    have hcs (z : ℂ) : Complex.conjCLE.symm z = starRingEnd ℂ z := rfl
    have hw' : starRingEnd ℂ w ∈ φ.target := by simpa [cP, cH, hcs] using hw
    have hsymm : (cP.trans (φ.trans cH)).symm w =
        RealDessin.conjProj (φ.symm (starRingEnd ℂ w)) := by
      simp [cP, cH, hcs, RealDessin.conjProjHomeomorph_symm, RealDessin.conjProjHomeomorph_apply]
    have happ (q : OnePoint ℂ) : (cP.trans (ψ.trans cH)) q =
        starRingEnd ℂ (ψ (RealDessin.conjProj q)) := by
      simp [cP, cH, RealDessin.conjProjHomeomorph_apply]
    rw [hsymm, happ, Φ.map_conjProj, RealDessin.conjProj_conjProj, hpow _ hw', ← map_pow]
    simp

theorem localMultiplicity_conjProj (p : OnePoint ℂ) :
    localMultiplicity Φ.map (RealDessin.conjProj p) = localMultiplicity Φ.map p :=
  ((Φ.isLocalPowerAt_conjProj
    (isLocalPowerAt_localMultiplicity (.of_forall Φ.map.holomorphic)
      (Φ.map.not_eventuallyConst p))).unique
    (isLocalPowerAt_localMultiplicity (.of_forall Φ.map.holomorphic)
      (Φ.map.not_eventuallyConst (RealDessin.conjProj p)))).symm

theorem conjProj_mem_branchValues_iff (y : OnePoint ℂ) :
    RealDessin.conjProj y ∈ Φ.map.branchValues ↔ y ∈ Φ.map.branchValues := by
  simp only [FiniteHolomorphicMap.mem_branchValues_iff]
  refine ⟨fun ⟨x, hx, hm⟩ ↦ ⟨RealDessin.conjProj x, ?_, ?_⟩,
    fun ⟨x, hx, hm⟩ ↦ ⟨RealDessin.conjProj x, ?_, ?_⟩⟩
  · rw [Φ.map_conjProj, hx, RealDessin.conjProj_conjProj]
  · rwa [Φ.localMultiplicity_conjProj]
  · rw [Φ.map_conjProj, hx]
  · rwa [Φ.localMultiplicity_conjProj]

theorem map_mem_realProjLine {p : OnePoint ℂ} (hp : p ∈ RealDessin.realProjLine) :
    Φ.map p ∈ RealDessin.realProjLine := by
  rw [RealDessin.mem_realProjLine_iff_conjProj_eq] at hp ⊢; rw [← Φ.map_conjProj, hp]

/-- Finite set of branch values of `Φ` in the open upper half-plane `{w : ℂ | 0 < w.im}`. -/
def upperBranchFinset : Finset ℂ :=
  (Φ.map.finite_branchValues.preimage OnePoint.coe_injective.injOn).toFinset.filter
    fun w : ℂ ↦ 0 < w.im

theorem mem_upperBranchFinset_iff (w : ℂ) :
    w ∈ Φ.upperBranchFinset ↔ 0 < w.im ∧ (w : OnePoint ℂ) ∈ Φ.map.branchValues := by
  simp [upperBranchFinset, and_comm]

private def finiteRealPartOpt (p : OnePoint ℂ) : Option ℝ :=
  OnePoint.rec none (fun z : ℂ ↦ Option.some z.re) p

private theorem coe_finiteRealPartOpt {p : OnePoint ℂ} (hp : p ∈ RealDessin.realProjLine)
    (hne : p ≠ ∞) : ∃ y : ℝ, finiteRealPartOpt p = Option.some y ∧ p = ((y : ℂ) : OnePoint ℂ) := by
  lift p to ℂ using hne
  have him : p.im = 0 := (RealDessin.coe_mem_realProjLine_iff p).mp hp
  exact ⟨p.re, rfl, congrArg ((↑) : ℂ → OnePoint ℂ) (by apply Complex.ext <;> simp [him])⟩

/-- Finite set of distinguished real target values: `{0, 1}`, all finite real branch values, and
all finite real values among `{Φ(0), Φ(1), Φ(∞)}`. -/
def realValueFinset : Finset ℝ :=
  ({0, 1} : Finset ℝ) ∪
    ([Φ.map ((0 : ℂ) : OnePoint ℂ), Φ.map ((1 : ℂ) : OnePoint ℂ), Φ.map ∞].filterMap
      finiteRealPartOpt).toFinset ∪
    (((Φ.map.finite_branchValues.preimage OnePoint.coe_injective.injOn).toFinset.filter
      fun w : ℂ ↦ w.im = 0).image Complex.re)

theorem zero_mem_realValueFinset : (0 : ℝ) ∈ Φ.realValueFinset := by simp [realValueFinset]
theorem one_mem_realValueFinset : (1 : ℝ) ∈ Φ.realValueFinset := by simp [realValueFinset]

theorem real_branchValue_mem_realValueFinset {y : ℝ}
    (hy : ((y : ℂ) : OnePoint ℂ) ∈ Φ.map.branchValues) : y ∈ Φ.realValueFinset := by
  rw [realValueFinset, Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨(y : ℂ), by simp [hy], Complex.ofReal_re y⟩)

/-- Number of finite distinguished real target values (`≥ 2`). -/
abbrev numRealVals : ℕ := Φ.realValueFinset.card

theorem two_le_numRealVals : 2 ≤ Φ.numRealVals := by
  have hsub : ({0, 1} : Finset ℝ) ⊆ Φ.realValueFinset := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Φ.zero_mem_realValueFinset
    · exact Finset.mem_singleton.mp hx1 ▸ Φ.one_mem_realValueFinset
  exact (by norm_num : 2 = ({0, 1} : Finset ℝ).card).trans_le (Finset.card_le_card hsub)

/-- Strictly increasing enumeration `y_0 < y_1 < ... < y_{K-1}` of `realValueFinset`. -/
def realVal : Fin Φ.numRealVals ≃o Φ.realValueFinset := Φ.realValueFinset.orderIsoOfFin rfl

/-- Real critical value locus `{∞} ∪ realValueFinset` on `OnePoint ℂ`. -/
@[expose] def realCritSet : Set (OnePoint ℂ) :=
  {∞} ∪ (fun y : ℝ ↦ ((y : ℂ) : OnePoint ℂ)) '' (Φ.realValueFinset : Set ℝ)

/-- Full target vertex set `{∞} ∪ realValueFinset ∪ upperBranchFinset ∪ conj(upperBranchFinset)`. -/
@[expose] def allCritSet : Set (OnePoint ℂ) :=
  Φ.realCritSet ∪ ((↑) '' (Φ.upperBranchFinset : Set ℂ)) ∪
    (fun b : ℂ ↦ ((starRingEnd ℂ b : ℂ) : OnePoint ℂ)) '' (Φ.upperBranchFinset : Set ℂ)

theorem realCritSet_subset_allCritSet : Φ.realCritSet ⊆ Φ.allCritSet :=
  fun _ hp ↦ Or.inl (Or.inl hp)
theorem infty_mem_realCritSet : (∞ : OnePoint ℂ) ∈ Φ.realCritSet := Or.inl rfl
theorem infty_mem_allCritSet : (∞ : OnePoint ℂ) ∈ Φ.allCritSet :=
  Φ.realCritSet_subset_allCritSet Φ.infty_mem_realCritSet

private theorem mem_preimage_realCritSet_of_mem {q : OnePoint ℂ} (hq : q ∈ RealDessin.realProjLine)
    (hm : Φ.map q ∈ [Φ.map ((0 : ℂ) : OnePoint ℂ), Φ.map ((1 : ℂ) : OnePoint ℂ), Φ.map ∞]) :
    q ∈ Φ.map ⁻¹' Φ.realCritSet := by
  rcases eq_or_ne (Φ.map q) ∞ with hinf | hne
  · exact Or.inl hinf
  · obtain ⟨y, hy_opt, hy_eq⟩ := coe_finiteRealPartOpt (Φ.map_mem_realProjLine hq) hne
    refine Or.inr ⟨y, ?_, hy_eq.symm⟩
    rw [Finset.mem_coe, realValueFinset, Finset.mem_union, Finset.mem_union]
    exact Or.inl (Or.inr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨Φ.map q, hm, hy_opt⟩)))

theorem zero_mem_preimage_realCritSet : ((0 : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.realCritSet :=
  Φ.mem_preimage_realCritSet_of_mem ((RealDessin.coe_mem_realProjLine_iff 0).mpr Complex.zero_im)
    (by simp)

theorem one_mem_preimage_realCritSet : ((1 : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.realCritSet :=
  Φ.mem_preimage_realCritSet_of_mem ((RealDessin.coe_mem_realProjLine_iff 1).mpr Complex.one_im)
    (by simp)

theorem infty_mem_preimage_realCritSet : (∞ : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.realCritSet :=
  Φ.mem_preimage_realCritSet_of_mem RealDessin.infty_mem_realProjLine (by simp)

theorem branchValues_subset_allCritSet : Φ.map.branchValues ⊆ Φ.allCritSet := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact Φ.infty_mem_allCritSet
  | coe z =>
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · refine Or.inr ⟨starRingEnd ℂ z, (Φ.mem_upperBranchFinset_iff _).mpr ⟨by simpa using hlt, ?_⟩,
        by simp⟩
      rwa [← RealDessin.conjProj_coe, Φ.conjProj_mem_branchValues_iff]
    · have hz_eq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [heq]
      exact Or.inl (Or.inl (Or.inr ⟨z.re, Φ.real_branchValue_mem_realValueFinset (hz_eq.symm ▸ hw),
        congrArg ((↑) : ℂ → OnePoint ℂ) hz_eq⟩))
    · exact Or.inl (Or.inr ⟨z, (Φ.mem_upperBranchFinset_iff z).mpr ⟨hgt, hw⟩, rfl⟩)

theorem finite_allCritSet : Φ.allCritSet.Finite :=
  ((((Set.finite_singleton ∞).union (Φ.realValueFinset.finite_toSet.image _)).union
    (Φ.upperBranchFinset.finite_toSet.image _)).union
    (Φ.upperBranchFinset.finite_toSet.image _))

theorem ncard_allCritSet :
    Φ.allCritSet.ncard = 1 + Φ.numRealVals + 2 * Φ.upperBranchFinset.card := by
  classical
  let fR : ℝ ↪ OnePoint ℂ := ⟨fun y ↦ ((y : ℂ) : OnePoint ℂ),
    fun _ _ h ↦ Complex.ofReal_injective (OnePoint.coe_injective h)⟩
  let fU : ℂ ↪ OnePoint ℂ := ⟨((↑) : ℂ → OnePoint ℂ), OnePoint.coe_injective⟩
  let fL : ℂ ↪ OnePoint ℂ := ⟨fun b ↦ ((starRingEnd ℂ b : ℂ) : OnePoint ℂ),
    fun _ _ h ↦ (starRingEnd ℂ).injective (OnePoint.coe_injective h)⟩
  let sInf : Finset (OnePoint ℂ) := {∞}
  let sR := Φ.realValueFinset.map fR
  let sU := Φ.upperBranchFinset.map fU
  let sL := Φ.upperBranchFinset.map fL
  have hall : Φ.allCritSet = ((sInf ∪ sR ∪ sU ∪ sL : Finset (OnePoint ℂ)) : Set (OnePoint ℂ)) := by
    ext p; dsimp only [sInf, sR, sU, sL, fR, fU, fL]
    simp only [allCritSet, realCritSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
      Finset.mem_coe, Finset.coe_union, Finset.coe_singleton, Finset.coe_map, or_assoc]; rfl
  have hd1 : Disjoint sInf sR := Finset.disjoint_left.mpr fun p hp hmem ↦ by
    rcases Finset.mem_map.mp (Finset.mem_singleton.mp hp ▸ hmem) with ⟨y, _, hy⟩
    exact OnePoint.coe_ne_infty (y : ℂ) hy
  have hd2 : Disjoint (sInf ∪ sR) sU := Finset.disjoint_right.mpr fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨b, hb, rfl⟩
    have hbim : 0 < b.im := (Φ.mem_upperBranchFinset_iff b).mp hb |>.1
    simp only [Finset.mem_union, sInf, Finset.mem_singleton, sR, Finset.mem_map, not_or]
    refine ⟨OnePoint.coe_ne_infty b, fun ⟨y, _, heq⟩ ↦ ?_⟩
    have := congrArg Complex.im (OnePoint.coe_injective heq)
    change (y : ℂ).im = b.im at this; simp at this; linarith
  have hd3 : Disjoint (sInf ∪ sR ∪ sU) sL := Finset.disjoint_right.mpr fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨b, hb, rfl⟩
    have hbim : 0 < b.im := (Φ.mem_upperBranchFinset_iff b).mp hb |>.1
    simp only [Finset.mem_union, sInf, Finset.mem_singleton, sR, sU, Finset.mem_map, not_or]
    refine ⟨⟨OnePoint.coe_ne_infty _, fun ⟨y, _, heq⟩ ↦ ?_⟩, fun ⟨b', hb', heq⟩ ↦ ?_⟩
    · have := congrArg Complex.im (OnePoint.coe_injective heq)
      change (y : ℂ).im = (starRingEnd ℂ b).im at this; simp at this; linarith
    · have hb'im : 0 < b'.im := (Φ.mem_upperBranchFinset_iff b').mp hb' |>.1
      have := congrArg Complex.im (OnePoint.coe_injective heq)
      change b'.im = (starRingEnd ℂ b).im at this; simp at this; linarith
  rw [hall, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  simp only [sInf, Finset.card_singleton, sR, sU, sL, Finset.card_map, numRealVals]; omega

/-- Imaginary part of the upper-hemisphere basepoint `w₀`. -/
def baseIm : ℝ :=
  if h : Φ.upperBranchFinset.Nonempty then
    (Φ.upperBranchFinset.image Complex.im).min' (h.image _) / 2
  else 1

theorem baseIm_pos : 0 < Φ.baseIm := by
  unfold baseIm; split_ifs with h
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Φ.upperBranchFinset.image Complex.im) (h.image _))
    linarith [(Φ.mem_upperBranchFinset_iff y).mp hy |>.1]
  · norm_num

theorem baseIm_lt_of_mem {b : ℂ} (hb : b ∈ Φ.upperBranchFinset) : Φ.baseIm < b.im := by
  have hne : Φ.upperBranchFinset.Nonempty := ⟨b, hb⟩
  have hle : (Φ.upperBranchFinset.image Complex.im).min' (hne.image _) ≤ b.im :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem Complex.im hb)
  have hdef : Φ.baseIm = (Φ.upperBranchFinset.image Complex.im).min' (hne.image _) / 2 := by
    simp [baseIm, hne]
  linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1]

private def badReFinset : Finset ℝ :=
  ((Φ.upperBranchFinset ×ˢ Φ.upperBranchFinset).filter fun p : ℂ × ℂ ↦ p.1.im ≠ p.2.im).image
    fun p : ℂ × ℂ ↦
      (p.2.re * (p.1.im - Φ.baseIm) - p.1.re * (p.2.im - Φ.baseIm)) / (p.1.im - p.2.im)

/-- Real part of the upper-hemisphere basepoint `w₀`, avoiding all pairwise collinearity lines. -/
def baseRe : ℝ := 1 + ∑ x ∈ Φ.badReFinset, |x|

/-- Star-convexity basepoint `w₀` in the open upper half-plane. -/
@[expose] def basePoint : ℂ := ⟨Φ.baseRe, Φ.baseIm⟩

@[simp] theorem basePoint_re : Φ.basePoint.re = Φ.baseRe := by rfl
@[simp] theorem basePoint_im : Φ.basePoint.im = Φ.baseIm := by rfl

/-- Inverse slope `(z.re - w₀.re) / (z.im - w₀.im)` of the ray from `w₀` through `z`. -/
@[expose] def raySlope (z : ℂ) : ℝ := (z.re - Φ.baseRe) / (z.im - Φ.baseIm)

theorem raySlope_def (z : ℂ) : Φ.raySlope z = (z.re - Φ.baseRe) / (z.im - Φ.baseIm) := rfl

theorem raySlope_injOn : Set.InjOn Φ.raySlope (Φ.upperBranchFinset : Set ℂ) := by
  intro b₁ hb₁ b₂ hb₂ heq
  have h₁ : 0 < b₁.im - Φ.baseIm := sub_pos.mpr (Φ.baseIm_lt_of_mem hb₁)
  have h₂ : 0 < b₂.im - Φ.baseIm := sub_pos.mpr (Φ.baseIm_lt_of_mem hb₂)
  dsimp only [raySlope] at heq; rw [div_eq_div_iff h₁.ne' h₂.ne'] at heq
  by_cases him : b₁.im = b₂.im
  · rw [him] at heq; exact Complex.ext (by linarith [mul_right_cancel₀ h₂.ne' heq]) him
  · exfalso
    have hmem : Φ.baseRe ∈ Φ.badReFinset := Finset.mem_image.mpr ⟨(b₁, b₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, him⟩,
      by rw [div_eq_iff (sub_ne_zero.mpr him)]; linarith⟩
    have hle : Φ.baseRe ≤ ∑ x ∈ Φ.badReFinset, |x| :=
      (le_abs_self Φ.baseRe).trans (Finset.single_le_sum (fun x _ ↦ abs_nonneg x) hmem)
    linarith [show Φ.baseRe = 1 + ∑ x ∈ Φ.badReFinset, |x| from rfl]

/-- Number of upper-hemisphere branch values. -/
abbrev numSlits : ℕ := Φ.upperBranchFinset.card

theorem card_image_raySlope : (Φ.upperBranchFinset.image Φ.raySlope).card = Φ.numSlits :=
  Finset.card_image_of_injOn Φ.raySlope_injOn

/-- Upper branch values ordered by strictly increasing `raySlope`. -/
def upperVal (i : Fin Φ.numSlits) : ℂ :=
  (Finset.mem_image.mp
    ((Φ.upperBranchFinset.image Φ.raySlope).orderIsoOfFin Φ.card_image_raySlope i).2).choose

theorem upperVal_mem (i : Fin Φ.numSlits) : Φ.upperVal i ∈ Φ.upperBranchFinset :=
  (Finset.mem_image.mp ((Φ.upperBranchFinset.image Φ.raySlope).orderIsoOfFin
    Φ.card_image_raySlope i).2).choose_spec.1

theorem raySlope_upperVal (i : Fin Φ.numSlits) :
    Φ.raySlope (Φ.upperVal i) =
      ((Φ.upperBranchFinset.image Φ.raySlope).orderIsoOfFin Φ.card_image_raySlope i).1 :=
  (Finset.mem_image.mp ((Φ.upperBranchFinset.image Φ.raySlope).orderIsoOfFin
    Φ.card_image_raySlope i).2).choose_spec.2

theorem strictMono_raySlope_upperVal :
    StrictMono (fun i : Fin Φ.numSlits ↦ Φ.raySlope (Φ.upperVal i)) := fun _ _ hij ↦ by
  dsimp only; rw [Φ.raySlope_upperVal, Φ.raySlope_upperVal]
  exact ((Φ.upperBranchFinset.image Φ.raySlope).orderIsoOfFin Φ.card_image_raySlope).strictMono hij

theorem upperVal_injective : Function.Injective Φ.upperVal := fun _ _ hij ↦
  Φ.strictMono_raySlope_upperVal.injective (congrArg Φ.raySlope hij)

theorem image_upperVal_eq : Finset.univ.image Φ.upperVal = Φ.upperBranchFinset := by
  refine Finset.eq_of_subset_of_card_le
    (fun b hb ↦ by rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; exact Φ.upperVal_mem i) ?_
  rw [Finset.card_image_of_injective _ Φ.upperVal_injective, Finset.card_fin]

/-! ### 4. Star-Convex Slit Upper Hemisphere and Global Covering Sections -/

/-- Closed radial slit ray `{w₀ + t • (b_i - w₀) | 1 ≤ t}` emanating from `upperVal i`. -/
@[expose] def slitRay (i : Fin Φ.numSlits) : Set ℂ :=
  {w : ℂ | (w.re - Φ.baseRe) * ((Φ.upperVal i).im - Φ.baseIm) =
    (w.im - Φ.baseIm) * ((Φ.upperVal i).re - Φ.baseRe) ∧ (Φ.upperVal i).im ≤ w.im}

theorem slitRay_def (i : Fin Φ.numSlits) :
    Φ.slitRay i =
      {w : ℂ | (w.re - Φ.baseRe) * ((Φ.upperVal i).im - Φ.baseIm) =
        (w.im - Φ.baseIm) * ((Φ.upperVal i).re - Φ.baseRe) ∧ (Φ.upperVal i).im ≤ w.im} := rfl

theorem isClosed_slitRay (i : Fin Φ.numSlits) : IsClosed (Φ.slitRay i) :=
  (isClosed_eq ((Complex.continuous_re.sub continuous_const).mul continuous_const)
    ((Complex.continuous_im.sub continuous_const).mul continuous_const)).inter
    (isClosed_le continuous_const Complex.continuous_im)

theorem upperVal_mem_slitRay (i : Fin Φ.numSlits) : Φ.upperVal i ∈ Φ.slitRay i :=
  ⟨mul_comm _ _, le_rfl⟩

theorem mem_slitRay_iff (i : Fin Φ.numSlits) (w : ℂ) :
    w ∈ Φ.slitRay i ↔ ∃ t : ℝ, 1 ≤ t ∧ w = Φ.basePoint + t • (Φ.upperVal i - Φ.basePoint) := by
  have hbi : 0 < (Φ.upperVal i).im - Φ.baseIm :=
    sub_pos.mpr (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))
  constructor
  · rintro ⟨heq, him⟩
    refine ⟨(w.im - Φ.baseIm) / ((Φ.upperVal i).im - Φ.baseIm), (le_div_iff₀ hbi).mpr
      (by linarith), ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.sub_re, Complex.ofReal_im, Complex.sub_im, zero_mul, sub_zero, basePoint_re]
      have hdiv : w.re - Φ.baseRe =
          (w.im - Φ.baseIm) / ((Φ.upperVal i).im - Φ.baseIm) *
            ((Φ.upperVal i).re - Φ.baseRe) := by
        rw [div_mul_eq_mul_div, eq_div_iff hbi.ne']; exact heq
      linarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, Complex.sub_re, zero_mul, add_zero, basePoint_im]
      rw [div_mul_cancel₀ _ hbi.ne']; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        zero_mul, sub_zero, add_zero, basePoint_re, basePoint_im]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.sub_re, zero_mul, add_zero, basePoint_im]
      nlinarith

theorem raySlope_of_mem_slitRay {i : Fin Φ.numSlits} {w : ℂ} (hw : w ∈ Φ.slitRay i) :
    Φ.baseIm < w.im ∧ Φ.raySlope w = Φ.raySlope (Φ.upperVal i) := by
  have hbi : 0 < (Φ.upperVal i).im - Φ.baseIm :=
    sub_pos.mpr (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))
  have hwi : 0 < w.im - Φ.baseIm := by linarith [hw.2]
  refine ⟨by linarith, ?_⟩
  dsimp only [raySlope]; rw [div_eq_div_iff hwi.ne' hbi.ne']; linarith [hw.1]

theorem disjoint_slitRay {i j : Fin Φ.numSlits} (hij : i ≠ j) :
    Disjoint (Φ.slitRay i) (Φ.slitRay j) :=
  Set.disjoint_left.mpr fun _ hwi hwj ↦ hij (Φ.strictMono_raySlope_upperVal.injective
    ((Φ.raySlope_of_mem_slitRay hwi).2.symm.trans (Φ.raySlope_of_mem_slitRay hwj).2))

/-- The star-convex slit upper hemisphere `ℍ \ ⋃_i R_i`. -/
@[expose] def slitUpperSet : Set ℂ := {w : ℂ | 0 < w.im} \ ⋃ i : Fin Φ.numSlits, Φ.slitRay i

theorem slitUpperSet_def :
    Φ.slitUpperSet = {w : ℂ | 0 < w.im} \ ⋃ i : Fin Φ.numSlits, Φ.slitRay i := rfl

theorem isOpen_slitUpperSet : IsOpen Φ.slitUpperSet :=
  (isOpen_lt continuous_const Complex.continuous_im).sdiff
    (isClosed_iUnion_of_finite Φ.isClosed_slitRay)

theorem basePoint_mem_slitUpperSet : Φ.basePoint ∈ Φ.slitUpperSet :=
  ⟨Φ.baseIm_pos, fun h ↦ by
    rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
    exact (lt_irrefl Φ.baseIm) (Φ.raySlope_of_mem_slitRay hi).1⟩

theorem starConvex_slitUpperSet : StarConvex ℝ Φ.basePoint Φ.slitUpperSet := by
  intro w hw a b ha hb hab
  have hw_im : 0 < w.im := hw.1
  have hab_im : 0 < (a • Φ.basePoint + b • w).im := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, basePoint_im]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith [Φ.baseIm_pos]
  refine ⟨hab_im, fun h ↦ ?_⟩
  rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
  obtain ⟨t, ht, heq⟩ := (Φ.mem_slitRay_iff i _).mp hi
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
    have ha_eq : a = 1 := by linarith
    rw [hb_eq, ha_eq, one_smul, zero_smul, add_zero] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.sub_re, zero_mul, add_zero, basePoint_im] at him
    nlinarith [Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)]
  have hw_ray : w ∈ Φ.slitRay i := by
    rw [Φ.mem_slitRay_iff]
    refine ⟨t / b, (le_div_iff₀ hb_pos).mpr (by linarith), ?_⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at heq
    have hsub : b • (w - Φ.basePoint) = t • (Φ.upperVal i - Φ.basePoint) := by
      calc b • (w - Φ.basePoint)
        _ = ((1 - b) • Φ.basePoint + b • w) - Φ.basePoint := by module
        _ = (Φ.basePoint + t • (Φ.upperVal i - Φ.basePoint)) - Φ.basePoint := by rw [heq]
        _ = t • (Φ.upperVal i - Φ.basePoint) := add_sub_cancel_left _ _
    have hdiv := congrArg (b⁻¹ • ·) hsub
    rw [inv_smul_smul₀ hb_pos.ne', smul_smul, inv_mul_eq_div] at hdiv
    rw [← hdiv, add_sub_cancel]
  exact hw.2 (Set.mem_iUnion.mpr ⟨i, hw_ray⟩)

theorem slitUpperSet_notMem_allCritSet {w : ℂ} (hw : w ∈ Φ.slitUpperSet) :
    (w : OnePoint ℂ) ∉ Φ.allCritSet := by
  have hw_im : 0 < w.im := hw.1
  rintro (((hinf | ⟨y, _, hy⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩)
  · exact OnePoint.coe_ne_infty w hinf
  · have := congrArg Complex.im (OnePoint.coe_injective hy); simp at this; linarith
  · obtain rfl := OnePoint.coe_injective hb_eq
    have hbu : b ∈ Finset.univ.image Φ.upperVal := by rwa [Φ.image_upperVal_eq]
    rcases Finset.mem_image.mp hbu with ⟨i, _, rfl⟩
    exact hw.2 (Set.mem_iUnion.mpr ⟨i, Φ.upperVal_mem_slitRay i⟩)
  · have := congrArg Complex.im (OnePoint.coe_injective hb_eq); simp at this
    linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1]

theorem slitUpperSet_notMem_branchValues {w : ℂ} (hw : w ∈ Φ.slitUpperSet) :
    (w : OnePoint ℂ) ∉ Φ.map.branchValues :=
  fun h ↦ Φ.slitUpperSet_notMem_allCritSet hw (Φ.branchValues_subset_allCritSet h)

private theorem exists_liftOfStarConvex {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ}
    (hu₀ : u₀ ∈ U) (hStar : StarConvex ℝ u₀ U)
    (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (e : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)}) :
    ∃ F : C(U, OnePoint ℂ),
      F ⟨u₀, hu₀⟩ = e.1 ∧ ∀ w : U, Φ.map (F w) = (w.1 : OnePoint ℂ) := by
  let _ : ContractibleSpace U := hStar.contractibleSpace ⟨u₀, hu₀⟩
  let _ : LocallyPathConnectedSpace U := hOpen.locallyPathConnectedSpace
  have hCov : IsCoveringMap (Φ.map.branchValuesᶜ.restrictPreimage Φ.map) :=
    Φ.map.isCoveringMap_restrictPreimage_compl subset_rfl
  let g : C(U, ↥Φ.map.branchValuesᶜ) :=
    ⟨fun w ↦ ⟨(w.1 : OnePoint ℂ), hReg w.1 w.2⟩,
      Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtype_val) _⟩
  let e' : ↥(Φ.map ⁻¹' Φ.map.branchValuesᶜ) :=
    ⟨e.1, by rw [Set.mem_preimage, e.2]; exact hReg u₀ hu₀⟩
  have he' : Φ.map.branchValuesᶜ.restrictPreimage Φ.map e' = g ⟨u₀, hu₀⟩ := Subtype.ext e.2
  obtain ⟨F₀, ⟨hF₀, hcomp⟩, -⟩ := hCov.existsUnique_continuousMap_lifts g ⟨u₀, hu₀⟩ e' he'
  exact ⟨(ContinuousMap.subtypeVal _).comp F₀, congrArg Subtype.val hF₀,
    fun w ↦ congrArg Subtype.val (congrFun hcomp w)⟩

/-- Unique global continuous section of `Φ.map` over any open star-convex region `U ⊆ ℂ` avoiding
branch values. -/
def liftSectionOfStarConvex {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hStar : StarConvex ℝ u₀ U) (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (e : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)}) : C(U, OnePoint ℂ) :=
  (Φ.exists_liftOfStarConvex hOpen hu₀ hStar hReg e).choose

theorem liftSectionOfStarConvex_base {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hStar : StarConvex ℝ u₀ U) (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (e : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)}) :
    Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e ⟨u₀, hu₀⟩ = e.1 :=
  (Φ.exists_liftOfStarConvex hOpen hu₀ hStar hReg e).choose_spec.1

theorem map_liftSectionOfStarConvex {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hStar : StarConvex ℝ u₀ U) (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (e : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)}) (w : U) :
    Φ.map (Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e w) = (w.1 : OnePoint ℂ) :=
  (Φ.exists_liftOfStarConvex hOpen hu₀ hStar hReg e).choose_spec.2 w

/-- Uniqueness of continuous lifts on any preconnected space mapping into `branchValuesᶜ`. -/
theorem eq_of_continuous_lifts {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {γ : A → OnePoint ℂ} (hReg : ∀ a : A, γ a ∉ Φ.map.branchValues)
    {g₁ g₂ : A → OnePoint ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hl₁ : ∀ a : A, Φ.map (g₁ a) = γ a) (hl₂ : ∀ a : A, Φ.map (g₂ a) = γ a)
    {a₀ : A} (ha₀ : g₁ a₀ = g₂ a₀) (a : A) : g₁ a = g₂ a := by
  have hCov : IsCoveringMap (Φ.map.branchValuesᶜ.restrictPreimage Φ.map) :=
    Φ.map.isCoveringMap_restrictPreimage_compl subset_rfl
  have hm₁ (x : A) : g₁ x ∈ Φ.map ⁻¹' Φ.map.branchValuesᶜ := by
    rw [Set.mem_preimage, hl₁ x]; exact hReg x
  have hm₂ (x : A) : g₂ x ∈ Φ.map ⁻¹' Φ.map.branchValuesᶜ := by
    rw [Set.mem_preimage, hl₂ x]; exact hReg x
  let G₁ : A → ↥(Φ.map ⁻¹' Φ.map.branchValuesᶜ) := fun x ↦ ⟨g₁ x, hm₁ x⟩
  let G₂ : A → ↥(Φ.map ⁻¹' Φ.map.branchValuesᶜ) := fun x ↦ ⟨g₂ x, hm₂ x⟩
  have hcomp : Φ.map.branchValuesᶜ.restrictPreimage Φ.map ∘ G₁ =
      Φ.map.branchValuesᶜ.restrictPreimage Φ.map ∘ G₂ := by
    ext x; exact (hl₁ x).trans (hl₂ x).symm
  have hEq := hCov.eq_of_comp_eq (g₁ := G₁) (g₂ := G₂)
    (Continuous.subtype_mk hg₁ hm₁) (Continuous.subtype_mk hg₂ hm₂)
    hcomp a₀ (Subtype.ext ha₀)
  exact congrArg Subtype.val (congrFun hEq a)

/-- Finite fiber instance at any target point on `OnePoint ℂ`. -/
@[instance_reducible]
def fintypeFiber (y : OnePoint ℂ) : Fintype {p : OnePoint ℂ // Φ.map p = y} :=
  Set.Finite.fintype (Φ.map.finite_fiber y)

theorem card_fintypeFiber_of_notMem_branchValues {y : OnePoint ℂ} (hy : y ∉ Φ.map.branchValues) :
    @Fintype.card _ (Φ.fintypeFiber y) = degree Φ.map := by
  rw [← (Φ.map.card_fiber_eq_degree_iff y).mpr hy]
  exact (@Set.toFinset_card _ (Φ.map ⁻¹' {y}) (Φ.fintypeFiber y)).symm

/-- Canonical fiber equivalence induced by `liftSectionOfStarConvex`. -/
def fiberEquivOfStarConvex {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hStar : StarConvex ℝ u₀ U) (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (w : U) :
    {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)} ≃
      {p : OnePoint ℂ // Φ.map p = (w.1 : OnePoint ℂ)} := by
  let fU₀ := Φ.fintypeFiber (u₀ : OnePoint ℂ)
  let fW := Φ.fintypeFiber (w.1 : OnePoint ℂ)
  let F : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)} →
      {p : OnePoint ℂ // Φ.map p = (w.1 : OnePoint ℂ)} :=
    fun e ↦ ⟨Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e w,
      Φ.map_liftSectionOfStarConvex hOpen hu₀ hStar hReg e w⟩
  have hConn : PreconnectedSpace U := by
    let : ContractibleSpace U := hStar.contractibleSpace ⟨u₀, hu₀⟩
    infer_instance
  have hinj : Function.Injective F := by
    intro e₁ e₂ heq
    have hval := congrArg Subtype.val heq
    change Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e₁ w =
      Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e₂ w at hval
    apply Subtype.ext
    rw [← Φ.liftSectionOfStarConvex_base hOpen hu₀ hStar hReg e₁,
      ← Φ.liftSectionOfStarConvex_base hOpen hu₀ hStar hReg e₂]
    exact Φ.eq_of_continuous_lifts (fun x : U ↦ hReg x.1 x.2)
      (Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e₁).continuous
      (Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e₂).continuous
      (Φ.map_liftSectionOfStarConvex hOpen hu₀ hStar hReg e₁)
      (Φ.map_liftSectionOfStarConvex hOpen hu₀ hStar hReg e₂)
      hval ⟨u₀, hu₀⟩
  have hcard : @Fintype.card _ fU₀ = @Fintype.card _ fW := by
    rw [Φ.card_fintypeFiber_of_notMem_branchValues (hReg u₀ hu₀),
      Φ.card_fintypeFiber_of_notMem_branchValues (hReg w.1 w.2)]
  exact Equiv.ofBijective F ((@Fintype.bijective_iff_injective_and_card _ _ fU₀ fW F).mpr
    ⟨hinj, hcard⟩)

@[simp]
theorem fiberEquivOfStarConvex_apply_val {U : Set ℂ} (hOpen : IsOpen U) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hStar : StarConvex ℝ u₀ U) (hReg : ∀ w ∈ U, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (w : U) (e : {p : OnePoint ℂ // Φ.map p = (u₀ : OnePoint ℂ)}) :
    (Φ.fiberEquivOfStarConvex hOpen hu₀ hStar hReg w e).1 =
      Φ.liftSectionOfStarConvex hOpen hu₀ hStar hReg e w := by
  rfl

/-! ### 5. Basepoint Sheets, Real-Interval Strips, and Slit-Crossing Permutations -/

theorem hemisphere_iff_of_notMem_realProjLine {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {g : A → OnePoint ℂ} (hg : Continuous g)
    (hnot : ∀ a : A, g a ∉ RealDessin.realProjLine) (a b : A) :
    g a ∈ RealDessin.upperHalfProj ↔ g b ∈ RealDessin.upperHalfProj := by
  have hcompl : (g ⁻¹' RealDessin.upperHalfProj)ᶜ = g ⁻¹' RealDessin.lowerHalfProj := by
    ext x
    have hx : g x ∈ RealDessin.realProjLineᶜ := hnot x
    rw [RealDessin.compl_realProjLine_eq] at hx
    simp only [Set.mem_compl_iff, Set.mem_preimage]
    exact ⟨fun hn ↦ hx.resolve_left hn,
      fun hl hu ↦ RealDessin.disjoint_upperHalfProj_lowerHalfProj.le_bot ⟨hu, hl⟩⟩
  have hclopen : IsClopen (g ⁻¹' RealDessin.upperHalfProj) :=
    ⟨isOpen_compl_iff.mp (hcompl.symm ▸ RealDessin.isOpen_lowerHalfProj.preimage hg),
      RealDessin.isOpen_upperHalfProj.preimage hg⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have ha : a ∉ g ⁻¹' RealDessin.upperHalfProj := by simp [hemp]
    have hb : b ∉ g ⁻¹' RealDessin.upperHalfProj := by simp [hemp]
    exact iff_of_false ha hb
  · have ha : a ∈ g ⁻¹' RealDessin.upperHalfProj := by simp [huniv]
    have hb : b ∈ g ⁻¹' RealDessin.upperHalfProj := by simp [huniv]
    exact iff_of_true ha hb

/-- Fiber of `Φ.map` over `basePoint`, indexing the sheets over `slitUpperSet`. -/
abbrev Sheet : Type := {p : OnePoint ℂ // Φ.map p = (Φ.basePoint : OnePoint ℂ)}

instance instFintypeSheet : Fintype Φ.Sheet := Φ.fintypeFiber (Φ.basePoint : OnePoint ℂ)
instance instDecidableEqSheet : DecidableEq Φ.Sheet := Classical.decEq _

theorem card_sheet : Fintype.card Φ.Sheet = degree Φ.map :=
  Φ.card_fintypeFiber_of_notMem_branchValues
    (Φ.slitUpperSet_notMem_branchValues Φ.basePoint_mem_slitUpperSet)

/-- Global continuous section over `slitUpperSet` indexed by `s : Φ.Sheet`. -/
def secUpper (s : Φ.Sheet) : C(Φ.slitUpperSet, OnePoint ℂ) :=
  Φ.liftSectionOfStarConvex Φ.isOpen_slitUpperSet Φ.basePoint_mem_slitUpperSet
    Φ.starConvex_slitUpperSet (fun _ hw ↦ Φ.slitUpperSet_notMem_branchValues hw) s

/-- Fiber equivalence from `Φ.Sheet` to the fiber over any `w ∈ Φ.slitUpperSet`. -/
def upperEquiv (w : Φ.slitUpperSet) :
    Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = (w.1 : OnePoint ℂ)} :=
  Φ.fiberEquivOfStarConvex Φ.isOpen_slitUpperSet Φ.basePoint_mem_slitUpperSet
    Φ.starConvex_slitUpperSet (fun _ hw ↦ Φ.slitUpperSet_notMem_branchValues hw) w

@[simp] theorem secUpper_base (s : Φ.Sheet) :
    Φ.secUpper s ⟨Φ.basePoint, Φ.basePoint_mem_slitUpperSet⟩ = s.1 :=
  Φ.liftSectionOfStarConvex_base _ _ _ _ s

@[simp] theorem map_secUpper (s : Φ.Sheet) (w : Φ.slitUpperSet) :
    Φ.map (Φ.secUpper s w) = (w.1 : OnePoint ℂ) :=
  Φ.map_liftSectionOfStarConvex _ _ _ _ s w

@[simp] theorem upperEquiv_apply_val (w : Φ.slitUpperSet) (s : Φ.Sheet) :
    (Φ.upperEquiv w s).1 = Φ.secUpper s w := by rfl

/-- Whether the source sheet `s` lies in the upper hemisphere `RealDessin.upperHalfProj`. -/
def inUpperSheet (s : Φ.Sheet) : Bool :=
  @decide (s.1 ∈ RealDessin.upperHalfProj) (Classical.propDecidable _)

theorem inUpperSheet_eq_true_iff (s : Φ.Sheet) :
    Φ.inUpperSheet s = true ↔ s.1 ∈ RealDessin.upperHalfProj :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem secUpper_notMem_realProjLine (s : Φ.Sheet) (w : Φ.slitUpperSet) :
    Φ.secUpper s w ∉ RealDessin.realProjLine := fun hr ↦ by
  have hm := Φ.map_mem_realProjLine hr
  rw [Φ.map_secUpper, RealDessin.coe_mem_realProjLine_iff] at hm
  exact w.2.1.ne' hm

theorem secUpper_mem_upperHalfProj_iff (s : Φ.Sheet) (w : Φ.slitUpperSet) :
    Φ.secUpper s w ∈ RealDessin.upperHalfProj ↔ Φ.inUpperSheet s = true := by
  let _ : ContractibleSpace Φ.slitUpperSet :=
    Φ.starConvex_slitUpperSet.contractibleSpace ⟨Φ.basePoint, Φ.basePoint_mem_slitUpperSet⟩
  rw [Φ.inUpperSheet_eq_true_iff, ← Φ.secUpper_base s]
  exact hemisphere_iff_of_notMem_realProjLine (Φ.secUpper s).continuous
    (Φ.secUpper_notMem_realProjLine s) w ⟨Φ.basePoint, Φ.basePoint_mem_slitUpperSet⟩

/-- `j`-th open real interval of `ℝ \ realValueFinset` (`0 ≤ j ≤ numRealVals`). -/
@[expose] def realIntervalSet (j : Fin (Φ.numRealVals + 1)) : Set ℝ :=
  if _ : j.1 = 0 then Set.Iio (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1
  else if hK : j.1 < Φ.numRealVals then
    Set.Ioo (Φ.realVal ⟨j.1 - 1, by omega⟩).1 (Φ.realVal ⟨j.1, hK⟩).1
  else Set.Ioi (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1

theorem realIntervalSet_def (j : Fin (Φ.numRealVals + 1)) :
    Φ.realIntervalSet j =
      if _ : j.1 = 0 then Set.Iio (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1
      else if hK : j.1 < Φ.numRealVals then
        Set.Ioo (Φ.realVal ⟨j.1 - 1, by omega⟩).1 (Φ.realVal ⟨j.1, hK⟩).1
      else Set.Ioi (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1 := rfl

/-- Sample real point inside `realIntervalSet j`. -/
@[expose] def realSample (j : Fin (Φ.numRealVals + 1)) : ℝ :=
  if _ : j.1 = 0 then (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1 - 1
  else if hK : j.1 < Φ.numRealVals then
    ((Φ.realVal ⟨j.1 - 1, by omega⟩).1 + (Φ.realVal ⟨j.1, hK⟩).1) / 2
  else (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1 + 1

theorem realSample_def (j : Fin (Φ.numRealVals + 1)) :
    Φ.realSample j =
      if _ : j.1 = 0 then (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1 - 1
      else if hK : j.1 < Φ.numRealVals then
        ((Φ.realVal ⟨j.1 - 1, by omega⟩).1 + (Φ.realVal ⟨j.1, hK⟩).1) / 2
      else (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1 + 1 := rfl

theorem realSample_mem (j : Fin (Φ.numRealVals + 1)) : Φ.realSample j ∈ Φ.realIntervalSet j := by
  unfold realSample realIntervalSet; split_ifs with h0 hK
  · simp
  · have hlt : (Φ.realVal ⟨j.1 - 1, by omega⟩).1 < (Φ.realVal ⟨j.1, hK⟩).1 :=
      Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨by linarith, by linarith⟩
  · simp

theorem isOpen_realIntervalSet (j : Fin (Φ.numRealVals + 1)) : IsOpen (Φ.realIntervalSet j) := by
  unfold realIntervalSet; split_ifs
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

theorem convex_realIntervalSet (j : Fin (Φ.numRealVals + 1)) : Convex ℝ (Φ.realIntervalSet j) := by
  unfold realIntervalSet; split_ifs
  · exact convex_Iio _
  · exact convex_Ioo _ _
  · exact convex_Ioi _

theorem realIntervalSet_notMem_realValueFinset {j : Fin (Φ.numRealVals + 1)} {x : ℝ}
    (hx : x ∈ Φ.realIntervalSet j) : x ∉ Φ.realValueFinset := by
  intro hmem
  let k : Fin Φ.numRealVals := Φ.realVal.symm ⟨x, hmem⟩
  have hxk : (Φ.realVal k).1 = x := congrArg Subtype.val (Φ.realVal.apply_symm_apply ⟨x, hmem⟩)
  unfold realIntervalSet at hx; split_ifs at hx with h0 hK
  · linarith [show (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1 ≤ (Φ.realVal k).1 from
      Φ.realVal.monotone (Nat.zero_le k.1), Set.mem_Iio.mp hx]
  · rcases hx with ⟨hl, hr⟩
    by_cases hkj : k.1 ≤ j.1 - 1
    · linarith [show (Φ.realVal k).1 ≤ (Φ.realVal ⟨j.1 - 1, by omega⟩).1 from
        Φ.realVal.monotone hkj]
    · linarith [show (Φ.realVal ⟨j.1, hK⟩).1 ≤ (Φ.realVal k).1 from
        Φ.realVal.monotone (show j.1 ≤ k.1 by omega)]
  · linarith [show (Φ.realVal k).1 ≤
        (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1 from
      Φ.realVal.monotone (show k.1 ≤ Φ.numRealVals - 1 by omega), Set.mem_Ioi.mp hx]

/-- Open slit-free rectangle `{w : ℂ | w.re ∈ realIntervalSet j ∧ |w.im| < baseIm}` over `I_j`. -/
@[expose] def realStrip (j : Fin (Φ.numRealVals + 1)) : Set ℂ :=
  {w : ℂ | w.re ∈ Φ.realIntervalSet j ∧ |w.im| < Φ.baseIm}

theorem realStrip_def (j : Fin (Φ.numRealVals + 1)) :
    Φ.realStrip j = {w : ℂ | w.re ∈ Φ.realIntervalSet j ∧ |w.im| < Φ.baseIm} := rfl

theorem isOpen_realStrip (j : Fin (Φ.numRealVals + 1)) : IsOpen (Φ.realStrip j) :=
  ((Φ.isOpen_realIntervalSet j).preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem convex_realStrip (j : Fin (Φ.numRealVals + 1)) : Convex ℝ (Φ.realStrip j) := by
  intro u hu v hv a b ha hb hab
  refine ⟨by simpa [Complex.add_re, Complex.real_smul] using
    (Φ.convex_realIntervalSet j) hu.1 hv.1 ha hb hab, ?_⟩
  have him := (convex_Ioo (-Φ.baseIm) Φ.baseIm) (abs_lt.mp hu.2) (abs_lt.mp hv.2) ha hb hab
  simpa [Complex.add_im, Complex.real_smul, abs_lt] using him

theorem realStrip_upper_mem_slitUpperSet {j : Fin (Φ.numRealVals + 1)} {w : ℂ}
    (hw : w ∈ Φ.realStrip j) (him : 0 < w.im) : w ∈ Φ.slitUpperSet := by
  refine ⟨him, fun h ↦ ?_⟩
  rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
  linarith [(Φ.raySlope_of_mem_slitRay hi).1, (abs_lt.mp hw.2).2]

theorem realStrip_notMem_allCritSet {j : Fin (Φ.numRealVals + 1)} {w : ℂ}
    (hw : w ∈ Φ.realStrip j) : (w : OnePoint ℂ) ∉ Φ.allCritSet := by
  rcases lt_trichotomy w.im 0 with hlt | heq | hgt
  · have hc : starRingEnd ℂ w ∈ Φ.slitUpperSet :=
      Φ.realStrip_upper_mem_slitUpperSet ⟨by simpa using hw.1, by simpa using hw.2⟩
        (by simpa using hlt)
    rintro (((hinf | ⟨y, _, hy⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩)
    · exact OnePoint.coe_ne_infty w hinf
    · have := congrArg Complex.im (OnePoint.coe_injective hy); simp at this; linarith
    · linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1,
        congrArg Complex.im (OnePoint.coe_injective hb_eq)]
    · exact Φ.slitUpperSet_notMem_allCritSet hc (Or.inl (Or.inr ⟨b, hb, by
        rw [← OnePoint.coe_injective hb_eq, starRingEnd_self_apply]⟩))
  · rintro (((hinf | ⟨y, hy, hy_eq⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩)
    · exact OnePoint.coe_ne_infty w hinf
    · have hyw : y = w.re := by simpa using congrArg Complex.re (OnePoint.coe_injective hy_eq)
      exact Φ.realIntervalSet_notMem_realValueFinset hw.1 (hyw ▸ hy)
    · linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1,
        congrArg Complex.im (OnePoint.coe_injective hb_eq)]
    · have := congrArg Complex.im (OnePoint.coe_injective hb_eq); simp at this
      linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1]
  · exact Φ.slitUpperSet_notMem_allCritSet (Φ.realStrip_upper_mem_slitUpperSet hw hgt)

theorem realStrip_notMem_branchValues {j : Fin (Φ.numRealVals + 1)} {w : ℂ}
    (hw : w ∈ Φ.realStrip j) : (w : OnePoint ℂ) ∉ Φ.map.branchValues :=
  fun h ↦ Φ.realStrip_notMem_allCritSet hw (Φ.branchValues_subset_allCritSet h)

/-- Upper anchor point `⟨realSample j, baseIm / 2⟩` inside `realStrip j ∩ slitUpperSet`. -/
@[expose] def realUpperAnchor (j : Fin (Φ.numRealVals + 1)) : ℂ := ⟨Φ.realSample j, Φ.baseIm / 2⟩

theorem realUpperAnchor_def (j : Fin (Φ.numRealVals + 1)) :
    Φ.realUpperAnchor j = ⟨Φ.realSample j, Φ.baseIm / 2⟩ := rfl

theorem realUpperAnchor_mem_realStrip (j : Fin (Φ.numRealVals + 1)) :
    Φ.realUpperAnchor j ∈ Φ.realStrip j := by
  refine ⟨Φ.realSample_mem j, ?_⟩
  change |Φ.baseIm / 2| < Φ.baseIm
  rw [abs_of_pos (half_pos Φ.baseIm_pos)]
  exact half_lt_self Φ.baseIm_pos

theorem realUpperAnchor_mem_slitUpperSet (j : Fin (Φ.numRealVals + 1)) :
    Φ.realUpperAnchor j ∈ Φ.slitUpperSet :=
  Φ.realStrip_upper_mem_slitUpperSet (Φ.realUpperAnchor_mem_realStrip j) (half_pos Φ.baseIm_pos)

/-- Section over `realStrip j` extending `secUpper s` across the real interval `I_j`. -/
def liftRealStrip (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) : C(Φ.realStrip j, OnePoint ℂ) :=
  Φ.liftSectionOfStarConvex (Φ.isOpen_realStrip j) (Φ.realUpperAnchor_mem_realStrip j)
    ((Φ.convex_realStrip j).starConvex (Φ.realUpperAnchor_mem_realStrip j))
    (fun _ hw ↦ Φ.realStrip_notMem_branchValues hw)
    (Φ.upperEquiv ⟨Φ.realUpperAnchor j, Φ.realUpperAnchor_mem_slitUpperSet j⟩ s)

@[simp] theorem map_liftRealStrip (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) (w : Φ.realStrip j) :
    Φ.map (Φ.liftRealStrip j s w) = (w.1 : OnePoint ℂ) :=
  Φ.map_liftSectionOfStarConvex _ _ _ _ _ w

theorem liftRealStrip_eq_secUpper (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) {w : ℂ}
    (hw : w ∈ Φ.realStrip j) (him : 0 < w.im) :
    Φ.liftRealStrip j s ⟨w, hw⟩ =
      Φ.secUpper s ⟨w, Φ.realStrip_upper_mem_slitUpperSet hw him⟩ := by
  let U := {z : ℂ | z ∈ Φ.realStrip j ∧ 0 < z.im}
  have hConv : Convex ℝ U :=
    (Φ.convex_realStrip j).inter (convex_halfSpace_gt Complex.imCLM.isLinear 0)
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConv.isPreconnected
  exact Φ.eq_of_continuous_lifts (A := U)
    (γ := fun z ↦ (z.1 : OnePoint ℂ)) (fun z ↦ Φ.realStrip_notMem_branchValues z.2.1)
    ((Φ.liftRealStrip j s).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    ((Φ.secUpper s).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun z ↦ Φ.map_liftRealStrip j s ⟨z.1, z.2.1⟩)
    (fun z ↦ Φ.map_secUpper s ⟨z.1, Φ.realStrip_upper_mem_slitUpperSet z.2.1 z.2.2⟩)
    (a₀ := ⟨Φ.realUpperAnchor j, Φ.realUpperAnchor_mem_realStrip j, half_pos Φ.baseIm_pos⟩)
    (Φ.liftSectionOfStarConvex_base _ _ _ _ _) ⟨w, hw, him⟩

/-- Fiber equivalence from `Φ.Sheet` to the fiber over `w ∈ realStrip j`. -/
def realStripEquiv (j : Fin (Φ.numRealVals + 1)) (w : Φ.realStrip j) :
    Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = (w.1 : OnePoint ℂ)} :=
  (Φ.upperEquiv ⟨Φ.realUpperAnchor j, Φ.realUpperAnchor_mem_slitUpperSet j⟩).trans
    (Φ.fiberEquivOfStarConvex (Φ.isOpen_realStrip j) (Φ.realUpperAnchor_mem_realStrip j)
      ((Φ.convex_realStrip j).starConvex (Φ.realUpperAnchor_mem_realStrip j))
      (fun _ hw ↦ Φ.realStrip_notMem_branchValues hw) w)

@[simp] theorem realStripEquiv_apply_val (j : Fin (Φ.numRealVals + 1)) (w : Φ.realStrip j)
    (s : Φ.Sheet) : (Φ.realStripEquiv j w s).1 = Φ.liftRealStrip j s w := by rfl

theorem coe_mem_realStrip_of_mem {j : Fin (Φ.numRealVals + 1)} {x : ℝ}
    (hx : x ∈ Φ.realIntervalSet j) : (x : ℂ) ∈ Φ.realStrip j :=
  ⟨by simpa using hx, by simpa using Φ.baseIm_pos⟩

theorem coe_realSample_mem_realStrip (j : Fin (Φ.numRealVals + 1)) :
    (Φ.realSample j : ℂ) ∈ Φ.realStrip j :=
  Φ.coe_mem_realStrip_of_mem (Φ.realSample_mem j)

/-- Sheet gluing involution across the `j`-th open real interval `I_j`. -/
def realGluePerm (j : Fin (Φ.numRealVals + 1)) : Equiv.Perm Φ.Sheet :=
  let w₀ : Φ.realStrip j := ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
  Function.Involutive.toPerm
    (fun s ↦ (Φ.realStripEquiv j w₀).symm ⟨RealDessin.conjProj (Φ.realStripEquiv j w₀ s).1, by
      rw [Φ.map_conjProj, (Φ.realStripEquiv j w₀ s).2, RealDessin.conjProj_coe,
        Complex.conj_ofReal]⟩)
    (fun s ↦ (Φ.realStripEquiv j w₀).injective
      (Subtype.ext (by simp [RealDessin.conjProj_conjProj])))

@[simp] theorem realGluePerm_apply_apply (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) :
    Φ.realGluePerm j (Φ.realGluePerm j s) = s :=
  (Φ.realGluePerm j).left_inv s

theorem realGluePerm_involutive (j : Fin (Φ.numRealVals + 1)) :
    Function.Involutive (Φ.realGluePerm j) :=
  Φ.realGluePerm_apply_apply j

theorem conj_mem_realStrip {j : Fin (Φ.numRealVals + 1)} {w : ℂ} (hw : w ∈ Φ.realStrip j) :
    starRingEnd ℂ w ∈ Φ.realStrip j :=
  ⟨by simpa using hw.1, by simpa using hw.2⟩

theorem conjProj_liftRealStrip (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) (w : Φ.realStrip j) :
    RealDessin.conjProj (Φ.liftRealStrip j (Φ.realGluePerm j s)
      ⟨starRingEnd ℂ w.1, Φ.conj_mem_realStrip w.2⟩) = Φ.liftRealStrip j s w := by
  let _ : PreconnectedSpace (Φ.realStrip j) :=
    isPreconnected_iff_preconnectedSpace.mp (Φ.convex_realStrip j).isPreconnected
  let w₀ : Φ.realStrip j := ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
  let g₁ : Φ.realStrip j → OnePoint ℂ := fun z ↦
    RealDessin.conjProj (Φ.liftRealStrip j (Φ.realGluePerm j s)
      ⟨starRingEnd ℂ z.1, Φ.conj_mem_realStrip z.2⟩)
  have hg₁ : Continuous g₁ := by
    have heq : g₁ = fun z ↦ RealDessin.conjProjHomeomorph
        (Φ.liftRealStrip j (Φ.realGluePerm j s)
          ⟨Complex.conjCLE z.1, Φ.conj_mem_realStrip z.2⟩) := by
      ext z; exact (RealDessin.conjProjHomeomorph_apply _).symm
    rw [heq]
    exact RealDessin.conjProjHomeomorph.continuous.comp
      ((Φ.liftRealStrip j (Φ.realGluePerm j s)).continuous.comp
        (Continuous.subtype_mk (Complex.conjCLE.continuous.comp continuous_subtype_val) _))
  refine Φ.eq_of_continuous_lifts (A := Φ.realStrip j) (g₁ := g₁)
    (γ := fun z ↦ (z.1 : OnePoint ℂ)) (fun z ↦ Φ.realStrip_notMem_branchValues z.2)
    hg₁ (Φ.liftRealStrip j s).continuous
    (fun z ↦ by
      dsimp only [g₁]
      rw [Φ.map_conjProj, Φ.map_liftRealStrip, RealDessin.conjProj_coe, starRingEnd_self_apply])
    (fun z ↦ Φ.map_liftRealStrip j s z) (a₀ := w₀) ?_ w
  dsimp only [g₁]
  have hw₀ : (⟨starRingEnd ℂ w₀.1, Φ.conj_mem_realStrip w₀.2⟩ : Φ.realStrip j) = w₀ := by
    apply Subtype.ext; simp [w₀]
  rw [hw₀]
  have hperm : Φ.realGluePerm j s = (Φ.realStripEquiv j w₀).symm
      ⟨RealDessin.conjProj (Φ.realStripEquiv j w₀ s).1, by
        rw [Φ.map_conjProj, (Φ.realStripEquiv j w₀ s).2, RealDessin.conjProj_coe,
          Complex.conj_ofReal]⟩ := by
    simp [realGluePerm, Function.Involutive.coe_toPerm]; rfl
  have happ : Φ.liftRealStrip j (Φ.realGluePerm j s) w₀ =
      RealDessin.conjProj (Φ.liftRealStrip j s w₀) := by
    rw [← Φ.realStripEquiv_apply_val, hperm, Equiv.apply_symm_apply]
    rfl
  rw [happ, RealDessin.conjProj_conjProj]

theorem realGluePerm_eq_self_iff (j : Fin (Φ.numRealVals + 1)) {x : ℝ}
    (hx : x ∈ Φ.realIntervalSet j) (s : Φ.Sheet) :
    Φ.realGluePerm j s = s ↔
      Φ.liftRealStrip j s ⟨(x : ℂ), Φ.coe_mem_realStrip_of_mem hx⟩ ∈ RealDessin.realProjLine := by
  let wx : Φ.realStrip j := ⟨(x : ℂ), Φ.coe_mem_realStrip_of_mem hx⟩
  have hwx : (⟨starRingEnd ℂ wx.1, Φ.conj_mem_realStrip wx.2⟩ : Φ.realStrip j) = wx := by
    apply Subtype.ext; simp [wx]
  have hconj := Φ.conjProj_liftRealStrip j s wx
  rw [hwx] at hconj
  change Φ.realGluePerm j s = s ↔ Φ.liftRealStrip j s wx ∈ RealDessin.realProjLine
  rw [RealDessin.mem_realProjLine_iff_conjProj_eq]
  refine ⟨fun hs ↦ ?_, fun hr ↦ (Φ.realStripEquiv j wx).injective (Subtype.ext ?_)⟩
  · rw [hs] at hconj; exact hconj
  · change Φ.liftRealStrip j (Φ.realGluePerm j s) wx = Φ.liftRealStrip j s wx
    have h1 := congrArg RealDessin.conjProj hconj
    rw [RealDessin.conjProj_conjProj, hr] at h1; exact h1

private theorem conjProj_mem_upperHalfProj_iff {q : OnePoint ℂ}
    (hq : q ∉ RealDessin.realProjLine) :
    RealDessin.conjProj q ∈ RealDessin.upperHalfProj ↔ q ∉ RealDessin.upperHalfProj := by
  lift q to ℂ using fun hinf ↦ hq (hinf ▸ RealDessin.infty_mem_realProjLine)
  have him : q.im ≠ 0 := (RealDessin.coe_mem_realProjLine_iff q).not.mp hq
  rw [RealDessin.conjProj_coe, RealDessin.coe_mem_upperHalfProj_iff,
    RealDessin.coe_mem_upperHalfProj_iff, Complex.conj_im]
  exact ⟨fun h hp ↦ by linarith, fun hn ↦ by cases lt_or_gt_of_ne him <;> linarith⟩

theorem inUpperSheet_realGluePerm_eq_iff (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) :
    Φ.inUpperSheet (Φ.realGluePerm j s) = Φ.inUpperSheet s ↔ Φ.realGluePerm j s = s := by
  refine ⟨fun heq ↦ ?_, fun hs ↦ congrArg Φ.inUpperSheet hs⟩
  by_contra hne
  have hnot0 : Φ.liftRealStrip j s ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩ ∉
      RealDessin.realProjLine :=
    (Φ.realGluePerm_eq_self_iff j (Φ.realSample_mem j) s).not.mp hne
  let I := Set.Ioo (-Φ.baseIm / 2) (Φ.baseIm / 2)
  let _ : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo _ _).isPreconnected
  have hmem (t : I) : ((Φ.realSample j : ℂ) + (t.1 : ℂ) * Complex.I) ∈ Φ.realStrip j := by
    refine ⟨by simpa using Φ.realSample_mem j, ?_⟩
    have ht := t.2
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, abs_lt]
    constructor <;> linarith [ht.1, ht.2, Φ.baseIm_pos]
  let γ : I → Φ.realStrip j := fun t ↦ ⟨(Φ.realSample j : ℂ) + (t.1 : ℂ) * Complex.I, hmem t⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const)) _
  let g : I → OnePoint ℂ := fun t ↦ Φ.liftRealStrip j s (γ t)
  have hg_not (t : I) : g t ∉ RealDessin.realProjLine := by
    rcases eq_or_ne t.1 0 with ht0 | htn
    · have hγ0 : γ t = ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩ := by
        apply Subtype.ext; simp [γ, ht0]
      simpa [g, hγ0] using hnot0
    · intro hr
      have hm := Φ.map_mem_realProjLine hr
      rw [Φ.map_liftRealStrip, RealDessin.coe_mem_realProjLine_iff] at hm
      exact htn (by simpa [γ] using hm)
  have hb4 : Φ.baseIm / 4 ∈ I := ⟨by linarith [Φ.baseIm_pos], by linarith [Φ.baseIm_pos]⟩
  have hnb4 : -Φ.baseIm / 4 ∈ I := ⟨by linarith [Φ.baseIm_pos], by linarith [Φ.baseIm_pos]⟩
  have hiff : g ⟨Φ.baseIm / 4, hb4⟩ ∈ RealDessin.upperHalfProj ↔
      g ⟨-Φ.baseIm / 4, hnb4⟩ ∈ RealDessin.upperHalfProj :=
    hemisphere_iff_of_notMem_realProjLine (g := g)
      ((Φ.liftRealStrip j s).continuous.comp hγ_cont) hg_not ⟨Φ.baseIm / 4, hb4⟩
      ⟨-Φ.baseIm / 4, hnb4⟩
  have him_pos : 0 < (γ ⟨Φ.baseIm / 4, hb4⟩).1.im := by simp [γ]; linarith [Φ.baseIm_pos]
  have hpos : g ⟨Φ.baseIm / 4, hb4⟩ ∈ RealDessin.upperHalfProj ↔ Φ.inUpperSheet s = true := by
    dsimp only [g]
    rw [Φ.liftRealStrip_eq_secUpper j s (hmem ⟨Φ.baseIm / 4, hb4⟩) him_pos,
      Φ.secUpper_mem_upperHalfProj_iff]
  have hconj_γ : (⟨starRingEnd ℂ (γ ⟨-Φ.baseIm / 4, hnb4⟩).1,
      Φ.conj_mem_realStrip (γ ⟨-Φ.baseIm / 4, hnb4⟩).2⟩ : Φ.realStrip j) =
      γ ⟨Φ.baseIm / 4, hb4⟩ := by
    apply Subtype.ext
    dsimp only [γ]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hneg : g ⟨-Φ.baseIm / 4, hnb4⟩ ∈ RealDessin.upperHalfProj ↔
      Φ.inUpperSheet (Φ.realGluePerm j s) = false := by
    dsimp only [g]
    rw [← Φ.conjProj_liftRealStrip j s (γ ⟨-Φ.baseIm / 4, hnb4⟩), hconj_γ,
      Φ.liftRealStrip_eq_secUpper j (Φ.realGluePerm j s) (hmem ⟨Φ.baseIm / 4, hb4⟩) him_pos,
      conjProj_mem_upperHalfProj_iff (Φ.secUpper_notMem_realProjLine _ _),
      Φ.secUpper_mem_upperHalfProj_iff]
    cases Φ.inUpperSheet (Φ.realGluePerm j s) <;> simp
  rw [hpos, hneg, heq] at hiff
  cases Φ.inUpperSheet s <;> simp at hiff

end RealHolomorphicCover

end Papers.arxiv_2409_01651
