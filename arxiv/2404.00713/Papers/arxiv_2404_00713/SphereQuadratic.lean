module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr

/-!
# Quadratic Optimization over a Euclidean Sphere

Formalization under standard Lean axioms of the global KKT characterization and the absence of
local-nonglobal minima for minimizing a possibly indefinite symmetric quadratic form with linear
term over a Euclidean sphere `{w : EuclideanSpace ℝ ι | ‖w‖ = r}` (`arXiv:2404.00713v1`).

## Main declarations

- **Objective & algebraic identities**: `Papers.arxiv_2404_00713.sphereQuadObj`,
  `Papers.arxiv_2404_00713.sphereQuadObj_def`,
  `Papers.arxiv_2404_00713.sphereQuadObj_zero`,
  `Papers.arxiv_2404_00713.sphereQuadObj_zero_matrix`,
  `Papers.arxiv_2404_00713.sphereQuadObj_zero_linear`,
  `Papers.arxiv_2404_00713.sphereQuadObj_sub_eq_of_isHermitian`,
  `Papers.arxiv_2404_00713.posSemidef_iff_dotProduct_euclideanSpace`.
- **Global KKT characterization on the sphere**:
  `Papers.arxiv_2404_00713.isMinOn_sphereQuadObj_iff`,
  `Papers.arxiv_2404_00713.taoAn_multiplier_unique`.
- **Absence of local-nonglobal minima**:
  `Papers.arxiv_2404_00713.exists_smallest_eigenpair_of_isHermitian`,
  `Papers.arxiv_2404_00713.isMinOn_sphereQuadObj_of_isLocalMinOn`.

## Source correspondence

- `MP_Main.tex` (`arXiv:2404.00713v1`, Section 3.2):
  - Global KKT optimality on the Euclidean sphere:
    `isMinOn_sphereQuadObj_iff`, `taoAn_multiplier_unique`.
  - Absence of local-nonglobal minima when the linear term is orthogonal to a smallest-eigenvalue
    eigenvector: `exists_smallest_eigenpair_of_isHermitian`,
    `isMinOn_sphereQuadObj_of_isLocalMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2404_00713

/-! ### Private Euclidean and Matrix Helpers -/

section PrivateHelpers

private lemma norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = dotProduct (WithLp.ofLp u) (WithLp.ofLp u) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, pow_two]

private lemma inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = dotProduct (WithLp.ofLp u) (WithLp.ofLp v) := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private lemma dotProduct_mulVec_comm_of_isHermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  have hHt : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  calc
    dotProduct u (H.mulVec v) = dotProduct (H.mulVec v) u := dotProduct_comm u _
    _ = dotProduct (v ᵥ* Hᵀ) u := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct (v ᵥ* H) u := by rw [hHt]
    _ = dotProduct v (H.mulVec u) := (dotProduct_mulVec v H u).symm

private lemma isHermitian_add_smul_one {ι : Type*} [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (lam : ℝ) :
    (H + lam • (1 : Matrix ι ι ℝ)).IsHermitian := by
  have h1 : (lam • (1 : Matrix ι ι ℝ)).IsHermitian :=
    Matrix.IsHermitian.smul Matrix.isHermitian_one (IsSelfAdjoint.all lam)
  exact Matrix.IsHermitian.add hH h1

private lemma dotProduct_shifted_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (lam : ℝ) (u : EuclideanSpace ℝ ι) :
    dotProduct (WithLp.ofLp u) ((H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp u)) =
      dotProduct (WithLp.ofLp u) (H.mulVec (WithLp.ofLp u)) + lam * ‖u‖ ^ 2 := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← norm_sq_eq_dotProduct]

private lemma continuous_dotProduct_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      dotProduct (WithLp.ofLp p.1) (M.mulVec (WithLp.ofLp p.2))) := by
  have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)
  have h1 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ WithLp.ofLp p.1) :=
    hof.comp continuous_fst
  have h2 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ WithLp.ofLp p.2) :=
    hof.comp continuous_snd
  have hdot : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      dotProduct (WithLp.ofLp p.1) (M.mulVec (WithLp.ofLp p.2))) =
      fun p ↦ ∑ i, (WithLp.ofLp p.1) i * ∑ j, M i j * (WithLp.ofLp p.2) j := by
    ext p
    simp [dotProduct, Matrix.mulVec]
  rw [hdot]
  fun_prop

end PrivateHelpers

/-! ### Quadratic Objective on Euclidean Space -/

section Objective

variable {ι : Type*} [Fintype ι]

/-- Quadratic objective `w ↦ (1 / 2) * (w ⬝ᵥ H *ᵥ w) + ⟪b, w⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
noncomputable def sphereQuadObj (H : Matrix ι ι ℝ) (b w : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (WithLp.ofLp w) (H.mulVec (WithLp.ofLp w)) + ⟪b, w⟫_ℝ

lemma sphereQuadObj_def (H : Matrix ι ι ℝ) (b w : EuclideanSpace ℝ ι) :
    sphereQuadObj H b w =
      (1 / 2 : ℝ) * dotProduct (WithLp.ofLp w) (H.mulVec (WithLp.ofLp w)) + ⟪b, w⟫_ℝ := rfl

@[simp, grind =]
lemma sphereQuadObj_zero (H : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    sphereQuadObj H b 0 = 0 := by
  simp [sphereQuadObj]

@[simp, grind =]
lemma sphereQuadObj_zero_matrix (b w : EuclideanSpace ℝ ι) :
    sphereQuadObj 0 b w = ⟪b, w⟫_ℝ := by
  simp [sphereQuadObj]

@[simp, grind =]
lemma sphereQuadObj_zero_linear (H : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    sphereQuadObj H 0 w = (1 / 2 : ℝ) * dotProduct (WithLp.ofLp w) (H.mulVec (WithLp.ofLp w)) := by
  simp [sphereQuadObj]

/-- Second-order Taylor expansion of `sphereQuadObj H b` around `wStar` for symmetric `H`. -/
lemma sphereQuadObj_sub_eq_add_quad {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (b wStar w : EuclideanSpace ℝ ι) :
    sphereQuadObj H b w - sphereQuadObj H b wStar =
      ⟪WithLp.toLp 2 (H.mulVec (WithLp.ofLp wStar)) + b, w - wStar⟫_ℝ +
        (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (w - wStar))
          (H.mulVec (WithLp.ofLp (w - wStar))) := by
  have hsym := dotProduct_mulVec_comm_of_isHermitian hH (WithLp.ofLp wStar) (WithLp.ofLp w)
  have hcomm_wwStar :
      dotProduct (H.mulVec (WithLp.ofLp wStar)) (WithLp.ofLp w) =
        dotProduct (WithLp.ofLp wStar) (H.mulVec (WithLp.ofLp w)) := by
    rw [dotProduct_comm, hsym]
  have hcomm_self :
      dotProduct (H.mulVec (WithLp.ofLp wStar)) (WithLp.ofLp wStar) =
        dotProduct (WithLp.ofLp wStar) (H.mulVec (WithLp.ofLp wStar)) :=
    dotProduct_comm _ _
  have hinner_grad :
      ⟪WithLp.toLp 2 (H.mulVec (WithLp.ofLp wStar)) + b, w - wStar⟫_ℝ =
        dotProduct (H.mulVec (WithLp.ofLp wStar)) (WithLp.ofLp (w - wStar)) +
          dotProduct (WithLp.ofLp b) (WithLp.ofLp (w - wStar)) := by
    rw [inner_eq_dotProduct, WithLp.ofLp_add, add_dotProduct]
  rw [sphereQuadObj, sphereQuadObj, hinner_grad, inner_eq_dotProduct b w,
    inner_eq_dotProduct b wStar]
  simp only [WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, mulVec_sub] at hcomm_wwStar ⊢
  linarith

/-- Exact shifted quadratic identity on equal-norm vectors when `wStar` satisfies
`(H + lam • 1) *ᵥ wStar = -b`. -/
theorem sphereQuadObj_sub_eq_of_isHermitian [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {b wStar w : EuclideanSpace ℝ ι} {lam : ℝ}
    (hstat : (H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp wStar) = -WithLp.ofLp b)
    (hnorm : ‖w‖ = ‖wStar‖) :
    sphereQuadObj H b w - sphereQuadObj H b wStar =
      (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (w - wStar))
        ((H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp (w - wStar))) := by
  rw [sphereQuadObj_sub_eq_add_quad hH, dotProduct_shifted_mulVec]
  have hgrad : H.mulVec (WithLp.ofLp wStar) + WithLp.ofLp b = -(lam • WithLp.ofLp wStar) := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hstat
    ext i
    have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have hinner_grad :
      ⟪WithLp.toLp 2 (H.mulVec (WithLp.ofLp wStar)) + b, w - wStar⟫_ℝ =
        -lam * dotProduct (WithLp.ofLp wStar) (WithLp.ofLp w) + lam * ‖wStar‖ ^ 2 := by
    rw [inner_eq_dotProduct, WithLp.ofLp_add, show WithLp.ofLp (WithLp.toLp 2
      (H.mulVec (WithLp.ofLp wStar))) = H.mulVec (WithLp.ofLp wStar) from rfl, hgrad,
      neg_dotProduct, smul_dotProduct, smul_eq_mul, WithLp.ofLp_sub, dotProduct_sub,
      norm_sq_eq_dotProduct wStar]
    ring
  have hsq : ‖w - wStar‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * dotProduct (WithLp.ofLp wStar) (WithLp.ofLp w) + ‖wStar‖ ^ 2 := by
    rw [norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct,
      WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (WithLp.ofLp w) (WithLp.ofLp wStar)]
    ring
  rw [hinner_grad, hsq, hnorm]
  ring

/-- Equivalence between `Matrix.PosSemidef M` and nonnegativity of the quadratic form on
`EuclideanSpace ℝ ι` for a real matrix `M`. -/
theorem posSemidef_iff_dotProduct_euclideanSpace (M : Matrix ι ι ℝ) :
    M.PosSemidef ↔
      M.IsHermitian ∧
        ∀ u : EuclideanSpace ℝ ι, 0 ≤ dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hM, hpos⟩
    refine ⟨hM, fun u ↦ ?_⟩
    simpa only [star_trivial] using hpos (WithLp.ofLp u)
  · rintro ⟨hM, hpos⟩
    refine ⟨hM, fun x ↦ ?_⟩
    simpa only [star_trivial] using hpos (WithLp.toLp 2 x)

end Objective

/-! ### Sphere Perturbation Curve and First-Order Stationarity -/

section FirstOrder

private noncomputable def sphereCurveCoeff {ι : Type*} [Fintype ι]
    (r : ℝ) (v : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  r / Real.sqrt (r ^ 2 + t ^ 2 * ‖v‖ ^ 2)

private noncomputable def sphereCurve {ι : Type*} [Fintype ι]
    (r : ℝ) (wStar v : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  sphereCurveCoeff r v t • (wStar + t • v)

private lemma sphereCurveCoeff_pos {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ ι) (t : ℝ) :
    0 < sphereCurveCoeff r v t := by
  have hden_pos : 0 < r ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by positivity
  exact div_pos hr (Real.sqrt_pos.mpr hden_pos)

private lemma norm_sphereCurve {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) {wStar v : EuclideanSpace ℝ ι}
    (hwStar : ‖wStar‖ = r) (hv : ⟪v, wStar⟫_ℝ = 0) (t : ℝ) :
    ‖sphereCurve r wStar v t‖ = r := by
  have hden_pos : 0 < r ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by positivity
  have hnorm_sq : ‖wStar + t • v‖ ^ 2 = r ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, hwStar, real_inner_smul_right, real_inner_comm, hv, mul_zero,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_eq : ‖wStar + t • v‖ = Real.sqrt (r ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hc_pos : 0 < sphereCurveCoeff r v t := sphereCurveCoeff_pos hr v t
  rw [sphereCurve, norm_smul, Real.norm_of_nonneg hc_pos.le, sphereCurveCoeff, hnorm_eq,
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hden_pos)]

private lemma tendsto_sphereCurveCoeff {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ ι) :
    Tendsto (sphereCurveCoeff r v) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hrad : Tendsto (fun t : ℝ ↦ r ^ 2 + t ^ 2 * ‖v‖ ^ 2) (𝓝 0) (𝓝 (r ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ r ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by fun_prop
    simpa using hcont.tendsto 0
  have hsqrt :
      Tendsto (fun t : ℝ ↦ Real.sqrt (r ^ 2 + t ^ 2 * ‖v‖ ^ 2)) (𝓝 0) (𝓝 r) := by
    have h := (Real.continuous_sqrt.tendsto (r ^ 2)).comp hrad
    rw [Real.sqrt_sq hr.le] at h
    exact h
  have hdiv := (tendsto_const_nhds (x := r)).div hsqrt hr.ne'
  rw [div_self hr.ne'] at hdiv
  exact hdiv

private lemma tendsto_sphereCurve {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (wStar v : EuclideanSpace ℝ ι) :
    Tendsto (sphereCurve r wStar v) (𝓝 (0 : ℝ)) (𝓝 wStar) := by
  have hvec : Tendsto (fun t : ℝ ↦ wStar + t • v) (𝓝 (0 : ℝ)) (𝓝 wStar) := by
    have hcont : Continuous (fun t : ℝ ↦ wStar + t • v) := by fun_prop
    simpa using hcont.tendsto 0
  have hsmul := (tendsto_sphereCurveCoeff hr v).smul hvec
  rw [one_smul] at hsmul
  exact hsmul

private lemma tendsto_sphereCurveCoeff_sub_one_div {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ (sphereCurveCoeff r v t - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hsub_eq : ∀ t ≠ (0 : ℝ),
      (sphereCurveCoeff r v t - 1) / t =
        -(t * ‖v‖ ^ 2) /
          ((sphereCurveCoeff r v t + 1) * (r ^ 2 + t ^ 2 * ‖v‖ ^ 2)) := by
    intro t ht
    have hc_pos : 0 < sphereCurveCoeff r v t := sphereCurveCoeff_pos hr v t
    have hc1_ne : sphereCurveCoeff r v t + 1 ≠ 0 := by linarith
    have hden_pos : 0 < r ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by positivity
    have hsq : sphereCurveCoeff r v t ^ 2 = r ^ 2 / (r ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by
      rw [sphereCurveCoeff, div_pow, Real.sq_sqrt hden_pos.le]
    have hc2 : sphereCurveCoeff r v t ^ 2 - 1 =
        -(t ^ 2 * ‖v‖ ^ 2) / (r ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by
      rw [hsq]
      field_simp [hden_pos.ne']
      ring
    have hdiff : sphereCurveCoeff r v t - 1 =
        (sphereCurveCoeff r v t ^ 2 - 1) / (sphereCurveCoeff r v t + 1) := by
      field_simp [hc1_ne]
      ring
    rw [hdiff, hc2]
    field_simp [ht, hc1_ne, hden_pos.ne']
  have hnum : Tendsto (fun t : ℝ ↦ -(t * ‖v‖ ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ -(t * ‖v‖ ^ 2)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc1 : Tendsto (fun t : ℝ ↦ sphereCurveCoeff r v t + 1) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have h : Tendsto (fun t : ℝ ↦ sphereCurveCoeff r v t + 1) (𝓝[≠] (0 : ℝ)) (𝓝 (1 + 1)) :=
      ((tendsto_sphereCurveCoeff hr v).mono_left nhdsWithin_le_nhds).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    exact h
  have hrad : Tendsto (fun t : ℝ ↦ r ^ 2 + t ^ 2 * ‖v‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (r ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ r ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto
      (fun t : ℝ ↦ (sphereCurveCoeff r v t + 1) * (r ^ 2 + t ^ 2 * ‖v‖ ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 * r ^ 2)) := hc1.mul hrad
  have hden_ne : 2 * r ^ 2 ≠ 0 := by positivity
  have hlim := hnum.div hden_lim hden_ne
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hsub_eq t ht).symm

private lemma tendsto_inv_smul_sphereCurve_sub {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (wStar v : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (sphereCurve r wStar v t - wStar)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  have hrew : ∀ t ≠ (0 : ℝ),
      t⁻¹ • (sphereCurve r wStar v t - wStar) =
        ((sphereCurveCoeff r v t - 1) / t) • wStar + sphereCurveCoeff r v t • v := by
    intro t ht
    rw [sphereCurve, smul_add, smul_smul]
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [ht]
    ring
  have h1 :
      Tendsto (fun t : ℝ ↦ ((sphereCurveCoeff r v t - 1) / t) • wStar)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ ι)) := by
    simpa using (tendsto_sphereCurveCoeff_sub_one_div hr v).smul_const wStar
  have h2 :
      Tendsto (fun t : ℝ ↦ sphereCurveCoeff r v t • v) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa using ((tendsto_sphereCurveCoeff hr v).mono_left nhdsWithin_le_nhds).smul_const v
  have hlim := h1.add h2
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hrew t ht).symm

private lemma eventually_sphereQuadObj_le_sphereCurve {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} {b wStar v : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hwStar : ‖wStar‖ = r) (hv : ⟪v, wStar⟫_ℝ = 0)
    (hloc : IsLocalMinOn (sphereQuadObj H b) {w : EuclideanSpace ℝ ι | ‖w‖ = r} wStar) :
    ∀ᶠ t in 𝓝 (0 : ℝ), sphereQuadObj H b wStar ≤ sphereQuadObj H b (sphereCurve r wStar v t) := by
  have htend :
      Tendsto (sphereCurve r wStar v) (𝓝 (0 : ℝ)) (𝓝[{w : EuclideanSpace ℝ ι | ‖w‖ = r}] wStar) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_sphereCurve hr wStar v, Eventually.of_forall (norm_sphereCurve hr hwStar hv)⟩
  exact htend.eventually hloc

/-- First-order stationarity on the sphere: every local minimizer `wStar` of `sphereQuadObj H b` on
`{w | ‖w‖ = r}` satisfies `(H + lam • 1) *ᵥ wStar = -b` for some `lam : ℝ`. -/
theorem exists_multiplier_of_isLocalMinOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {b : EuclideanSpace ℝ ι}
    {r : ℝ} (hr : 0 < r) {wStar : EuclideanSpace ℝ ι} (hwStar : ‖wStar‖ = r)
    (hloc : IsLocalMinOn (sphereQuadObj H b) {w : EuclideanSpace ℝ ι | ‖w‖ = r} wStar) :
    ∃ lam : ℝ, (H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp wStar) = -WithLp.ofLp b := by
  let g : EuclideanSpace ℝ ι := WithLp.toLp 2 (H.mulVec (WithLp.ofLp wStar)) + b
  have horth : ∀ v : EuclideanSpace ℝ ι, ⟪v, wStar⟫_ℝ = 0 → ⟪g, v⟫_ℝ = 0 := by
    intro v hv
    let q : ℝ → ℝ := fun t ↦
      (sphereQuadObj H b (sphereCurve r wStar v t) - sphereQuadObj H b wStar) / t
    have hq_expr : ∀ t ≠ (0 : ℝ),
        q t = ⟪g, t⁻¹ • (sphereCurve r wStar v t - wStar)⟫_ℝ +
          (1 / 2 : ℝ) * dotProduct
            (WithLp.ofLp (t⁻¹ • (sphereCurve r wStar v t - wStar)))
            (H.mulVec (WithLp.ofLp (sphereCurve r wStar v t - wStar))) := by
      intro t ht
      dsimp [q]
      rw [sphereQuadObj_sub_eq_add_quad hH b wStar (sphereCurve r wStar v t)]
      have h1 : ⟪g, sphereCurve r wStar v t - wStar⟫_ℝ / t =
          ⟪g, t⁻¹ • (sphereCurve r wStar v t - wStar)⟫_ℝ := by
        rw [real_inner_smul_right, div_eq_inv_mul]
      have h2 :
          ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp (sphereCurve r wStar v t - wStar))
            (H.mulVec (WithLp.ofLp (sphereCurve r wStar v t - wStar)))) / t =
            (1 / 2 : ℝ) * dotProduct
              (WithLp.ofLp (t⁻¹ • (sphereCurve r wStar v t - wStar)))
              (H.mulVec (WithLp.ofLp (sphereCurve r wStar v t - wStar))) := by
        rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [add_div, h1, h2]
      rfl
    have hδ : Tendsto (fun t : ℝ ↦ sphereCurve r wStar v t - wStar) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ ↦ sphereCurve r wStar v t - wStar)
          (𝓝[≠] (0 : ℝ)) (𝓝 (wStar - wStar)) :=
        ((tendsto_sphereCurve hr wStar v).sub (tendsto_const_nhds (x := wStar))).mono_left
          nhdsWithin_le_nhds
      rw [sub_self] at h
      exact h
    have hinvδ := tendsto_inv_smul_sphereCurve_sub hr wStar v
    have hlin :
        Tendsto (fun t : ℝ ↦ ⟪g, t⁻¹ • (sphereCurve r wStar v t - wStar)⟫_ℝ)
          (𝓝[≠] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hinvδ
    have hquad_cont :
        Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          (1 / 2 : ℝ) * dotProduct (WithLp.ofLp p.1) (H.mulVec (WithLp.ofLp p.2))) :=
      continuous_const.mul (continuous_dotProduct_mulVec H)
    have hquad :
        Tendsto (fun t : ℝ ↦
          (1 / 2 : ℝ) * dotProduct
            (WithLp.ofLp (t⁻¹ • (sphereCurve r wStar v t - wStar)))
            (H.mulVec (WithLp.ofLp (sphereCurve r wStar v t - wStar))))
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hpair :
          Tendsto (fun t : ℝ ↦
            (t⁻¹ • (sphereCurve r wStar v t - wStar), sphereCurve r wStar v t - wStar))
            (𝓝[≠] (0 : ℝ)) (𝓝 (v, (0 : EuclideanSpace ℝ ι))) := by
        rw [nhds_prod_eq]
        exact hinvδ.prodMk hδ
      have hcomp := (hquad_cont.tendsto (v, 0)).comp hpair
      have hzero :
          (1 / 2 : ℝ) * dotProduct (WithLp.ofLp v)
            (H.mulVec (WithLp.ofLp (0 : EuclideanSpace ℝ ι))) = 0 := by
        simp
      rw [hzero] at hcomp
      exact hcomp
    have hq_tendsto : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) := by
      have hsum := hlin.add hquad
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hq_expr t ht).symm
    have hev := eventually_sphereQuadObj_le_sphereCurve hr hwStar hv hloc
    have hpos : 0 ≤ ⟪g, v⟫_ℝ := by
      have hle_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ q t := by
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hgt
        exact div_nonneg (sub_nonneg.mpr ht) (le_of_lt hgt)
      exact ge_of_tendsto
        (hq_tendsto.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)) hle_pos
    have hneg : ⟪g, v⟫_ℝ ≤ 0 := by
      have hle_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), q t ≤ 0 := by
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hlt
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (le_of_lt hlt)
      exact le_of_tendsto
        (hq_tendsto.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)) hle_neg
    linarith
  let lam : ℝ := -⟪g, wStar⟫_ℝ / r ^ 2
  refine ⟨lam, ?_⟩
  let v : EuclideanSpace ℝ ι := g + lam • wStar
  have hv_orth : ⟪v, wStar⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwStar]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    dsimp [lam]
    field_simp [hr2]
    ring
  have hgv : ⟪g, v⟫_ℝ = 0 := horth v hv_orth
  have hvv : ⟪v, v⟫_ℝ = 0 := by
    calc
      ⟪v, v⟫_ℝ = ⟪g + lam • wStar, v⟫_ℝ := rfl
      _ = ⟪g, v⟫_ℝ + lam * ⟪wStar, v⟫_ℝ := by rw [inner_add_left, real_inner_smul_left]
      _ = 0 := by rw [hgv, real_inner_comm, hv_orth, mul_zero, add_zero]
  have hv0 : v = 0 := inner_self_eq_zero.mp hvv
  have hof := congrArg WithLp.ofLp hv0
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero] at hof
  rw [add_mulVec, smul_mulVec, one_mulVec]
  ext i
  have hi := congrFun hof i
  simp only [g, WithLp.ofLp_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  change H.mulVec (WithLp.ofLp wStar) i + lam * WithLp.ofLp wStar i = -WithLp.ofLp b i
  change H.mulVec (WithLp.ofLp wStar) i + WithLp.ofLp b i + lam * WithLp.ofLp wStar i = 0 at hi
  linarith

end FirstOrder

/-! ### Global KKT Characterization on the Sphere (`lemma:Tao-An`) -/

section GlobalKKT

/-- Global KKT characterization for minimizing `sphereQuadObj H b` over the Euclidean sphere
`{w : EuclideanSpace ℝ ι | ‖w‖ = r}` for symmetric `H` and `0 < r`. -/
theorem isMinOn_sphereQuadObj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (b : EuclideanSpace ℝ ι)
    {r : ℝ} (hr : 0 < r) {wStar : EuclideanSpace ℝ ι} (hwStar : ‖wStar‖ = r) :
    IsMinOn (sphereQuadObj H b) {w : EuclideanSpace ℝ ι | ‖w‖ = r} wStar ↔
      ∃ lam : ℝ, (H + lam • (1 : Matrix ι ι ℝ)).PosSemidef ∧
        (H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp wStar) = -WithLp.ofLp b ∧
        ‖wStar‖ = r := by
  constructor
  · intro hmin
    obtain ⟨lam, hstat⟩ := exists_multiplier_of_isLocalMinOn hH hr hwStar hmin.isLocalMinOn
    refine ⟨lam, ?_, hstat, hwStar⟩
    let M : Matrix ι ι ℝ := H + lam • (1 : Matrix ι ι ℝ)
    have hM_herm : M.IsHermitian := isHermitian_add_smul_one hH lam
    have hpos_nonorth :
        ∀ u : EuclideanSpace ℝ ι, ⟪u, wStar⟫_ℝ ≠ 0 →
          0 ≤ dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u)) := by
      intro u hu_orth
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hu_orth
        simp [hu0]
      have hu_norm_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      let c : ℝ := 2 * ⟪u, wStar⟫_ℝ / ‖u‖ ^ 2
      have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hu_orth) hu_norm_sq.ne'
      let w : EuclideanSpace ℝ ι := wStar - c • u
      have hw_norm_sq : ‖w‖ ^ 2 = r ^ 2 := by
        rw [show w = wStar - c • u from rfl, norm_sub_sq_real, hwStar,
          real_inner_smul_right, real_inner_comm u wStar, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        have hcancel : -2 * (c * ⟪u, wStar⟫_ℝ) + c ^ 2 * ‖u‖ ^ 2 = 0 := by
          dsimp [c]
          field_simp [hu_norm_sq.ne']
          ring
        linarith
      have hw_norm : ‖w‖ = r := by
        nlinarith [norm_nonneg w, hr]
      have hdiff_nonneg : 0 ≤ sphereQuadObj H b w - sphereQuadObj H b wStar :=
        sub_nonneg.mpr (hmin hw_norm)
      have hsub := sphereQuadObj_sub_eq_of_isHermitian hH hstat (hw_norm.trans hwStar.symm)
      have hw_sub : w - wStar = (-c) • u := by
        dsimp [w]
        rw [neg_smul]
        abel
      have hquad_eq :
          dotProduct (WithLp.ofLp (w - wStar)) (M.mulVec (WithLp.ofLp (w - wStar))) =
            c ^ 2 * dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u)) := by
        rw [hw_sub, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        ring
      have hcomb :
          0 ≤ ((1 / 2 : ℝ) * c ^ 2) * dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u)) := by
        nlinarith [hdiff_nonneg, hsub, hquad_eq]
      have hc2_pos : 0 < (1 / 2 : ℝ) * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hc_ne)
      exact nonneg_of_mul_nonneg_right hcomb hc2_pos
    refine (posSemidef_iff_dotProduct_euclideanSpace M).mpr ⟨hM_herm, fun u ↦ ?_⟩
    by_cases hu : ⟪u, wStar⟫_ℝ = 0
    · have hcont :
          Continuous (fun t : ℝ ↦
            dotProduct (WithLp.ofLp (u + t • wStar)) (M.mulVec (WithLp.ofLp (u + t • wStar)))) := by
        have harg : Continuous (fun t : ℝ ↦ (u + t • wStar, u + t • wStar)) := by fun_prop
        exact (continuous_dotProduct_mulVec M).comp harg
      have hlim :
          Tendsto (fun t : ℝ ↦
            dotProduct (WithLp.ofLp (u + t • wStar)) (M.mulVec (WithLp.ofLp (u + t • wStar))))
            (𝓝[≠] (0 : ℝ)) (𝓝 (dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u)))) := by
        have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
        simpa using h
      have hev :
          ∀ᶠ t in 𝓝[≠] (0 : ℝ),
            0 ≤ dotProduct (WithLp.ofLp (u + t • wStar))
              (M.mulVec (WithLp.ofLp (u + t • wStar))) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine hpos_nonorth (u + t • wStar) ?_
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hwStar,
          zero_add]
        exact mul_ne_zero ht (pow_ne_zero 2 hr.ne')
      exact ge_of_tendsto hlim hev
    · exact hpos_nonorth u hu
  · rintro ⟨lam, hpsd, hstat, -⟩ w hw
    have hw' : ‖w‖ = ‖wStar‖ := hw.trans hwStar.symm
    have hsub := sphereQuadObj_sub_eq_of_isHermitian hH hstat hw'
    have hnonneg :
        0 ≤ dotProduct (WithLp.ofLp (w - wStar))
          ((H + lam • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp (w - wStar))) :=
      ((posSemidef_iff_dotProduct_euclideanSpace _).mp hpsd).2 (w - wStar)
    have hdiff_nonneg : 0 ≤ sphereQuadObj H b w - sphereQuadObj H b wStar := by
      rw [hsub]
      exact mul_nonneg (by norm_num) hnonneg
    exact sub_nonneg.mp hdiff_nonneg

/-- Uniqueness of the Lagrange multiplier `lam` in the sphere KKT stationarity equation when
`‖wStar‖ = r > 0`. -/
theorem taoAn_multiplier_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {b wStar : EuclideanSpace ℝ ι} {r lam₁ lam₂ : ℝ} (hr : 0 < r)
    (hwStar : ‖wStar‖ = r)
    (h₁ : (H + lam₁ • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp wStar) = -WithLp.ofLp b)
    (h₂ : (H + lam₂ • (1 : Matrix ι ι ℝ)).mulVec (WithLp.ofLp wStar) = -WithLp.ofLp b) :
    lam₁ = lam₂ := by
  have hw_ne : WithLp.ofLp wStar ≠ 0 := by
    intro h0
    have hw0 : wStar = 0 := (WithLp.ofLp_eq_zero 2).mp h0
    rw [hw0, norm_zero] at hwStar
    linarith
  have hsub : (lam₁ - lam₂) • WithLp.ofLp wStar = 0 := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at h₁ h₂
    ext i
    have hi₁ := congrFun h₁ i
    have hi₂ := congrFun h₂ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi₁ hi₂ ⊢
    linarith
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)

end GlobalKKT

/-! ### Smallest Eigenpair and Absence of Local-Nonglobal Minima (`lemma:Tao-An2`) -/

section LocalImpliesGlobal

/-- Every real Hermitian matrix on a finite nonempty index type admits a smallest eigenvalue `μ₀`
with a nonzero eigenvector `v₀` satisfying the Rayleigh quotient lower bound. -/
theorem exists_smallest_eigenpair_of_isHermitian {ι : Type*} [Fintype ι]
    [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ (μ₀ : ℝ) (v₀ : EuclideanSpace ℝ ι), v₀ ≠ 0 ∧
      H.mulVec (WithLp.ofLp v₀) = μ₀ • WithLp.ofLp v₀ ∧
      ∀ u : EuclideanSpace ℝ ι,
        μ₀ * ‖u‖ ^ 2 ≤ dotProduct (WithLp.ofLp u) (H.mulVec (WithLp.ofLp u)) := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨hH.eigenvalues i₀, hH.eigenvectorBasis i₀,
    hH.eigenvectorBasis.orthonormal.ne_zero i₀, hH.mulVec_eigenvectorBasis i₀, fun u ↦ ?_⟩
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    have hmem := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, hstar] using hmem
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hH.spectral_theorem
  let y : ι → ℝ := Uᵀ.mulVec (WithLp.ofLp u)
  have hy_norm : dotProduct y y = ‖u‖ ^ 2 := by
    calc
      dotProduct y y = dotProduct (Uᵀ.mulVec (WithLp.ofLp u)) (Uᵀ.mulVec (WithLp.ofLp u)) := rfl
      _ = dotProduct ((WithLp.ofLp u) ᵥ* U) (Uᵀ.mulVec (WithLp.ofLp u)) := by
        rw [← mulVec_transpose]
      _ = dotProduct (WithLp.ofLp u) (U.mulVec (Uᵀ.mulVec (WithLp.ofLp u))) :=
        (dotProduct_mulVec (WithLp.ofLp u) U _).symm
      _ = dotProduct (WithLp.ofLp u) ((U * Uᵀ).mulVec (WithLp.ofLp u)) := by rw [mulVec_mulVec]
      _ = dotProduct (WithLp.ofLp u) (WithLp.ofLp u) := by rw [hUUt, one_mulVec]
      _ = ‖u‖ ^ 2 := (norm_sq_eq_dotProduct u).symm
  have hquad :
      dotProduct (WithLp.ofLp u) (H.mulVec (WithLp.ofLp u)) =
        ∑ i, hH.eigenvalues i * (y i) ^ 2 := by
    calc
      dotProduct (WithLp.ofLp u) (H.mulVec (WithLp.ofLp u))
          = dotProduct (WithLp.ofLp u)
              ((U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec (WithLp.ofLp u)) := by
            conv_lhs => rw [hspec]
      _ = dotProduct (WithLp.ofLp u) (U.mulVec ((Matrix.diagonal hH.eigenvalues).mulVec y)) := by
        simp only [y, Matrix.mul_assoc, mulVec_mulVec]
      _ = dotProduct ((WithLp.ofLp u) ᵥ* U) ((Matrix.diagonal hH.eigenvalues).mulVec y) :=
        dotProduct_mulVec (WithLp.ofLp u) U _
      _ = dotProduct y ((Matrix.diagonal hH.eigenvalues).mulVec y) := by
        rw [← mulVec_transpose]
      _ = ∑ i, hH.eigenvalues i * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  have hbound : ∑ i, hH.eigenvalues i₀ * (y i) ^ 2 ≤ ∑ i, hH.eigenvalues i * (y i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
  have hleft : ∑ i, hH.eigenvalues i₀ * (y i) ^ 2 = hH.eigenvalues i₀ * ‖u‖ ^ 2 := by
    rw [← Finset.mul_sum, ← hy_norm]
    simp only [dotProduct, pow_two]
  linarith

/-- Absence of local-nonglobal minima on the sphere: if `b` is orthogonal to a smallest-eigenvalue
eigenvector `v₀` of `H`, then every local minimizer of `sphereQuadObj H b` on `{w | ‖w‖ = r}` is
a global minimizer. -/
theorem isMinOn_sphereQuadObj_of_isLocalMinOn {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {b : EuclideanSpace ℝ ι}
    {r : ℝ} (hr : 0 < r) {wStar : EuclideanSpace ℝ ι} (hwStar : ‖wStar‖ = r)
    (hloc : IsLocalMinOn (sphereQuadObj H b) {w : EuclideanSpace ℝ ι | ‖w‖ = r} wStar)
    {μ₀ : ℝ} {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ≠ 0)
    (heig : H.mulVec (WithLp.ofLp v₀) = μ₀ • WithLp.ofLp v₀)
    (hmin_eig : ∀ u : EuclideanSpace ℝ ι,
      μ₀ * ‖u‖ ^ 2 ≤ dotProduct (WithLp.ofLp u) (H.mulVec (WithLp.ofLp u)))
    (hbv₀ : ⟪b, v₀⟫_ℝ = 0) :
    IsMinOn (sphereQuadObj H b) {w : EuclideanSpace ℝ ι | ‖w‖ = r} wStar := by
  classical
  obtain ⟨lam, hstat⟩ := exists_multiplier_of_isLocalMinOn hH hr hwStar hloc
  let M : Matrix ι ι ℝ := H + lam • (1 : Matrix ι ι ℝ)
  have hM_herm : M.IsHermitian := isHermitian_add_smul_one hH lam
  have hM_eig : M.mulVec (WithLp.ofLp v₀) = (μ₀ + lam) • WithLp.ofLp v₀ := by
    dsimp [M]
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, add_smul]
  have hμlam : 0 ≤ μ₀ + lam := by
    by_cases hinner : ⟪v₀, wStar⟫_ℝ = 0
    · have hquad_v₀ :
          dotProduct (WithLp.ofLp v₀) (M.mulVec (WithLp.ofLp v₀)) = (μ₀ + lam) * ‖v₀‖ ^ 2 := by
        rw [hM_eig, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dotProduct, mul_comm]
      have hev := eventually_sphereQuadObj_le_sphereCurve hr hwStar hinner hloc
      have hdiv_nonneg :
          ∀ᶠ t in 𝓝[≠] (0 : ℝ),
            0 ≤ (sphereQuadObj H b (sphereCurve r wStar v₀ t) - sphereQuadObj H b wStar) /
              t ^ 2 := by
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
        exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)
      have hrew :
          ∀ t ≠ (0 : ℝ),
            (sphereQuadObj H b (sphereCurve r wStar v₀ t) - sphereQuadObj H b wStar) / t ^ 2 =
              (1 / 2 : ℝ) * dotProduct
                (WithLp.ofLp (t⁻¹ • (sphereCurve r wStar v₀ t - wStar)))
                (M.mulVec (WithLp.ofLp (t⁻¹ • (sphereCurve r wStar v₀ t - wStar)))) := by
        intro t ht
        have hnorm_t : ‖sphereCurve r wStar v₀ t‖ = ‖wStar‖ :=
          (norm_sphereCurve hr hwStar hinner t).trans hwStar.symm
        rw [sphereQuadObj_sub_eq_of_isHermitian hH hstat hnorm_t]
        change (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (sphereCurve r wStar v₀ t - wStar))
            (M.mulVec (WithLp.ofLp (sphereCurve r wStar v₀ t - wStar))) / t ^ 2 = _
        rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        field_simp [ht]
      have hcont_M :
          Continuous (fun u : EuclideanSpace ℝ ι ↦
            (1 / 2 : ℝ) * dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u))) :=
        continuous_const.mul
          ((continuous_dotProduct_mulVec M).comp (continuous_id.prodMk continuous_id))
      have hlim :
          Tendsto (fun t : ℝ ↦
            (sphereQuadObj H b (sphereCurve r wStar v₀ t) - sphereQuadObj H b wStar) / t ^ 2)
            (𝓝[≠] (0 : ℝ))
            (𝓝 ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp v₀) (M.mulVec (WithLp.ofLp v₀)))) := by
        have hcomp := (hcont_M.tendsto v₀).comp (tendsto_inv_smul_sphereCurve_sub hr wStar v₀)
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hrew t ht).symm
      have hnonneg_quad :
          0 ≤ (1 / 2 : ℝ) * ((μ₀ + lam) * ‖v₀‖ ^ 2) := by
        rw [← hquad_v₀]
        exact ge_of_tendsto hlim hdiv_nonneg
      have hv₀_sq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
      exact nonneg_of_mul_nonneg_left (by linarith) hv₀_sq_pos
    · have hprod_eq :
          (μ₀ + lam) * ⟪wStar, v₀⟫_ℝ = 0 := by
        calc
          (μ₀ + lam) * ⟪wStar, v₀⟫_ℝ
              = dotProduct (WithLp.ofLp wStar) ((μ₀ + lam) • WithLp.ofLp v₀) := by
                rw [dotProduct_smul, smul_eq_mul, inner_eq_dotProduct]
          _ = dotProduct (WithLp.ofLp wStar) (M.mulVec (WithLp.ofLp v₀)) := by rw [hM_eig]
          _ = dotProduct (WithLp.ofLp v₀) (M.mulVec (WithLp.ofLp wStar)) :=
            dotProduct_mulVec_comm_of_isHermitian hM_herm _ _
          _ = dotProduct (WithLp.ofLp v₀) (-WithLp.ofLp b) := by rw [hstat]
          _ = -⟪b, v₀⟫_ℝ := by
            rw [dotProduct_neg, inner_eq_dotProduct, dotProduct_comm]
          _ = 0 := by rw [hbv₀, neg_zero]
      have hne : ⟪wStar, v₀⟫_ℝ ≠ 0 := by
        rw [real_inner_comm]
        exact hinner
      have hzero : μ₀ + lam = 0 := (mul_eq_zero.mp hprod_eq).resolve_right hne
      linarith
  have hM_psd : M.PosSemidef := by
    refine (posSemidef_iff_dotProduct_euclideanSpace M).mpr ⟨hM_herm, fun u ↦ ?_⟩
    rw [show M = H + lam • (1 : Matrix ι ι ℝ) from rfl, dotProduct_shifted_mulVec]
    have h1 := hmin_eig u
    have h2 : 0 ≤ (μ₀ + lam) * ‖u‖ ^ 2 := mul_nonneg hμlam (sq_nonneg _)
    linarith
  exact (isMinOn_sphereQuadObj_iff hH b hr hwStar).mpr ⟨lam, hM_psd, hstat, hwStar⟩

end LocalImpliesGlobal

end Papers.arxiv_2404_00713
