module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On boundedness of
   Hausdorff-type operators on Sobolev spaces", arXiv:2406.10668v1,
   https://arxiv.org/abs/2406.10668v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10668.SobolevBoundedness
public import PaperLib.Analysis.MvPolynomial.SchurOrthogonality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Instances.Matrix

/-!
# Applications, Necessity Criteria, and Gradient Display Counterexample

Formalizes Remark 2, Example 1, and Corollary 6 of A. R. Mirotin's
*On boundedness of Hausdorff-type operators on Sobolev spaces* (`arXiv:2406.10668v1`), together with
a concrete counterexample to the omitted Jacobian transpose in the unnumbered gradient display
of Theorem 5(ii):

- `Papers.arxiv_2406_10668.constOneComplexW1p`: the constant function `1` in `ComplexW1p Ω p`
  when `volume.restrict Ω` is finite.
- `Papers.arxiv_2406_10668.remark_2_5_bounded_domain_necessity`: Remark 2 (necessity of
  `Φ ∈ L¹(μ)` when `Ω` is bounded).
- `Papers.arxiv_2406_10668.euclidBall`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_ball_W1p`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_top_W1p`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_ball_partialDeriv_ae`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_top_partialDeriv_ae`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_subset_ball_W11`,
  `Papers.arxiv_2406_10668.example_1_orthogonalGroup_subset_top_W11`,
  `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_Lp`,
  `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_W11`,
  `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_partialDeriv_ae`,
  `Papers.arxiv_2406_10668.example_2_6_subset_averaging_W11`: Example 1 (concrete `O(n)` Haar
  averaging on Euclidean balls and `ℝⁿ`, plus parametric forms).
- `Papers.arxiv_2406_10668.corollary_2_7_i_Lp`, `Papers.arxiv_2406_10668.corollary_2_7_i_W11`:
  Corollary 6(i) (boundedness on `W^{1,p}(ℝⁿ)` and `W^{1,1}(ℝⁿ)`).
- `Papers.arxiv_2406_10668.gaussianComplexW1p`, `Papers.arxiv_2406_10668.corollary_2_7_ii`:
  Corollary 6(ii) (Gaussian test function `y ↦ exp(-‖y‖²)` in `W^{1,p}(ℝⁿ)` and necessity of
  `Φ ∈ L¹(μ)` when `u ↦ b_u` is bounded).
- `Papers.arxiv_2406_10668.erratum_gradient_counterexample`: counterexample to the omitted
  Jacobian transpose `(dA(u)(x))ᵀ` in the unnumbered gradient display of Theorem 5(ii).

## Main declarations

- `Papers.arxiv_2406_10668.remark_2_5_bounded_domain_necessity`
- `Papers.arxiv_2406_10668.euclidBall`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_ball_W1p`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_top_W1p`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_ball_partialDeriv_ae`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_top_partialDeriv_ae`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_subset_ball_W11`
- `Papers.arxiv_2406_10668.example_1_orthogonalGroup_subset_top_W11`
- `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_Lp`
- `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_W11`
- `Papers.arxiv_2406_10668.example_2_6_orthogonal_averaging_partialDeriv_ae`
- `Papers.arxiv_2406_10668.example_2_6_subset_averaging_W11`
- `Papers.arxiv_2406_10668.corollary_2_7_i_Lp`
- `Papers.arxiv_2406_10668.corollary_2_7_i_W11`
- `Papers.arxiv_2406_10668.gaussianComplexW1p`
- `Papers.arxiv_2406_10668.corollary_2_7_ii`
- `Papers.arxiv_2406_10668.erratum_gradient_counterexample`

## Source correspondence

Corresponds to `arXiv:2406.10668v1`, Section 2: Remark 2, Example 1, and Corollary 6.

## Implementation notes

`Papers.arxiv_2406_10668.erratum_gradient_counterexample` exhibits the failure of the unnumbered
formula `∇ ℋ_{μ,Φ,A} f(x) = ∫_T Φ(u) ∇ f(A(u)(x)) dμ(u)` in Theorem 5(ii) when `n = 1`,
`A(x) = -x`, and `f(x) = exp(-x²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_10668

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

private theorem value_ofRealW1p_ae {n : ℕ} {Ω : Opens (Euclid n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    (ComplexW1p.ofRealW1p u).value =ᵐ[volume.restrict (Ω : Set (Euclid n))]
      fun x ↦ ((TauCeti.W1p.value u x : ℝ) : ℂ) := by
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [ComplexW1p.value_apply_ae (ComplexW1p.ofRealW1p u),
    Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Euclid n)))] with x hx1 hx2
  rw [hx1, ComplexW1p.re_ofRealW1p, ComplexW1p.im_ofRealW1p, h0, hx2, Pi.zero_apply]
  simp

/-! ### Remark 2: Bounded Domains and Necessity of `Φ ∈ L¹(μ)` -/

section Remark25

/-- A bounded open subset `Ω ⊆ ℝⁿ` has finite Lebesgue measure. -/
theorem isFiniteMeasure_of_isBounded {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Euclid n))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Euclid n))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨r, hr⟩ := hΩ_bdd.subset_closedBall (0 : Euclid n)
  exact lt_of_le_of_lt (measure_mono hr) measure_closedBall_lt_top

/-- When `Ω` has finite Lebesgue measure, the constant function `1` belongs to `ComplexW1p Ω p`. -/
def constOneComplexW1p {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euclid n)))] :
    ComplexW1p Ω p :=
  ComplexW1p.ofRealW1p (TauCeti.W1p.const (1 : ℝ))

/-- Almost everywhere on `Ω`, `(constOneComplexW1p Ω p).value` equals `1 : ℂ`. -/
theorem constOneComplexW1p_value_ae {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euclid n)))] :
    (constOneComplexW1p Ω p).value =ᵐ[volume.restrict (Ω : Set (Euclid n))] fun _ ↦ (1 : ℂ) := by
  have hre : TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) :
      TauCeti.W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set (Euclid n))] fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const p (volume.restrict (Ω : Set (Euclid n))) (1 : ℝ)
  filter_upwards [value_ofRealW1p_ae
    (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω p), hre] with x hx1 hx2
  dsimp only [constOneComplexW1p]
  rw [hx1, hx2]
  norm_num

/-- **Remark 2**: if `Ω ⊆ ℝⁿ` is bounded, then `1 ∈ W^{1,p}(Ω)`, and convergence of the
Hausdorff integral `∫_T Φ(u) · 1 dμ(u)` implies `Φ ∈ L¹(μ)`. -/
theorem remark_2_5_bounded_domain_necessity {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Euclid n)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ : T → ℂ} (hconv : Integrable (fun u ↦ Φ u * (1 : ℂ)) μ) :
    ∃ f : ComplexW1p Ω p,
      (f.value =ᵐ[volume.restrict (Ω : Set (Euclid n))] fun _ ↦ (1 : ℂ)) ∧
      Integrable Φ μ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euclid n))) :=
    isFiniteMeasure_of_isBounded hΩ_bdd
  refine ⟨constOneComplexW1p Ω p, constOneComplexW1p_value_ae Ω p, ?_⟩
  simpa only [mul_one] using hconv

end Remark25

/-! ### Example 1: Averaging Operators over Orthogonal Transformations -/

section Example26

private def topIsometryEquiv {n : ℕ} (e : Euclid n ≃ᵢ Euclid n) :
    (⊤ : Opens (Euclid n)) ≃ᵢ (⊤ : Opens (Euclid n)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, trivial⟩
      invFun := fun y ↦ ⟨e.symm y.1, trivial⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  isometry_toFun := fun x y ↦ e.isometry x.1 y.1

/-- Every matrix entry `(U e_j)_k` of an orthogonal transformation `U : Euclid n ≃ₗᵢ[ℝ] Euclid n`
satisfies `|(U e_j)_k| ≤ 1`. -/
theorem abs_orthogonal_entry_le_one {n : ℕ} (U : Euclid n ≃ₗᵢ[ℝ] Euclid n) (k j : Fin n) :
    |(U (EuclideanSpace.single j (1 : ℝ))) k| ≤ 1 := by
  let A : (⊤ : Opens (Euclid n)) ≃ᵢ (⊤ : Opens (Euclid n)) :=
    topIsometryEquiv U.toIsometryEquiv
  have hlin : (extendAffineIsometry (isEuclideanDomain_top n) A).linearIsometryEquiv = U := by
    ext v i
    have h0 := extendAffineIsometry_apply (isEuclideanDomain_top n) A ⟨0, trivial⟩
    have hv := extendAffineIsometry_apply (isEuclideanDomain_top n) A ⟨v, trivial⟩
    let gA := extendAffineIsometry (isEuclideanDomain_top n) A
    have hmap : gA v = gA 0 + gA.linearIsometryEquiv v := by
      calc gA v = gA (v +ᵥ (0 : Euclid n)) := by rw [vadd_eq_add, add_zero]
        _ = gA.linearIsometryEquiv v +ᵥ gA 0 := gA.map_vadd 0 v
        _ = gA 0 + gA.linearIsometryEquiv v := by rw [vadd_eq_add, add_comm]
    have h0U : gA 0 = 0 := by
      dsimp only [gA]
      simpa [A, topIsometryEquiv] using h0
    have hvU : gA v = U v := by
      dsimp only [gA]
      simpa [A, topIsometryEquiv] using hv
    have heq : gA.linearIsometryEquiv v = U v := by
      rw [h0U, zero_add] at hmap
      rw [← hmap, hvU]
    rw [heq]
  have hjac : domainIsoJacobianEntry (isEuclideanDomain_top n) A k j =
      (U (EuclideanSpace.single j (1 : ℝ))) k := by
    rw [domainIsoJacobianEntry_apply, hlin]
  rw [← hjac]
  exact abs_domainIsoJacobianEntry_le_one (isEuclideanDomain_top n) A k j

/-- **Example 1 (`W^{1,p}` boundedness of `𝒜`)**: for a measurable family `(U_u)_{u ∈ T}` of
orthogonal transformations preserving a `W^{1,p}`-extension domain `Ω` (`1 < p < ∞`) on a
probability space `(T, μ)` (such as `T = O(n)` with normalized Haar measure), the averaging
operator `𝒜 f(x) = ∫_T f(U_u x) dμ(u)` is bounded on `ComplexW1p Ω p`. -/
theorem example_2_6_orthogonal_averaging_Lp {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_one : 1 < p) (hp_top : p ≠ ∞)
    (hExt : IsW1pExtensionDomain Ω p)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ∃ c > 0,
      ‖hausdorffW1pOp hΩ p hp_top (integrable_const (μ := μ) (1 : ℂ)) hA‖ ≤ c := by
  obtain ⟨c, hc_pos, hbound⟩ := theorem_2_4_i hΩ p hp_one hp_top hExt
  have hbound' := hbound (integrable_const (μ := μ) (1 : ℂ)) hA
  refine ⟨c, hc_pos, ?_⟩
  have hint1 : ∫ u, ‖(1 : ℂ)‖ ∂μ = 1 := by simp
  rw [hint1, mul_one] at hbound'
  exact hbound'

/-- **Example 1 (`W^{1,1}` norm bound `‖𝒜‖ ≤ n + 1`)**: under the hypotheses of Example 1,
the averaging operator `𝒜` is bounded on `ComplexW1p Ω 1` with operator norm at most `n + 1`. -/
theorem example_2_6_orthogonal_averaging_W11 {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ‖hausdorffW1pOp hΩ 1 ENNReal.one_ne_top (integrable_const (μ := μ) (1 : ℂ)) hA‖ ≤
      (n + 1 : ℝ) := by
  have hjac : ∀ u : T, ∀ k j : Fin n, |domainIsoJacobianEntry hΩ (A u) k j| ≤ 1 :=
    fun u k j ↦ abs_domainIsoJacobianEntry_le_one hΩ (A u) k j
  have hbound :=
    (theorem_2_4_ii hΩ (integrable_const (μ := μ) (1 : ℂ)) hA zero_lt_one hjac).1
  have hint1 : ∫ u, ‖(1 : ℂ)‖ ∂μ = 1 := by simp
  rw [hint1] at hbound
  linarith

/-- **Example 1 (Partial derivative formula for `𝒜`)**: for an orthogonal family
`U : T → (Euclid n ≃ₗᵢ[ℝ] Euclid n)` restricting to `A : T → (Ω ≃ᵢ Ω)` on `Ω` and `Φ ≡ 1`,
`∂(𝒜 f)/∂x_j(x) = ∫_T ∑_{k=1}^n (∂f/∂y_k)(U_u x) (U_u e_j)_k dμ(u)` a.e. on `Ω`. -/
theorem example_2_6_orthogonal_averaging_partialDeriv_ae {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (U : T → (Euclid n ≃ₗᵢ[ℝ] Euclid n))
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (hAU : ∀ u : T, ∀ x : Ω, ((A u x : Ω) : Euclid n) = U u x.1)
    (f : ComplexW1p Ω p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n, f_partial_rep k =ᵐ[volume.restrict (Ω : Set (Euclid n))]
      f.partialDeriv k)
    (j : Fin n) :
    (hausdorffW1pOp hΩ p hp_top (integrable_const (μ := μ) (1 : ℂ)) hA f).partialDeriv j =ᵐ[
      volume.restrict (Ω : Set (Euclid n))]
      fun x ↦ ∫ u, ∑ k : Fin n,
        f_partial_rep k (U u x) *
          (((U u (EuclideanSpace.single j (1 : ℝ))) k : ℝ) : ℂ) ∂μ := by
  have hlin_eq : ∀ u : T,
      (extendAffineIsometry hΩ (A u)).linearIsometryEquiv = U u := by
    intro u
    let x₀ : Euclid n := hΩ.1.some
    have hx₀ : x₀ ∈ (Ω : Set (Euclid n)) := hΩ.1.some_mem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp Ω.2 x₀ hx₀
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    ext v i
    have hbasis : v = ∑ m : Fin n, ((v m) * δ⁻¹) • (δ • EuclideanSpace.single m (1 : ℝ)) := by
      ext l
      simp [Pi.single_apply, mul_assoc, inv_mul_cancel₀ hδ_ne]
    have hstep : ∀ m : Fin n,
        (extendAffineIsometry hΩ (A u)).linearIsometryEquiv (δ • EuclideanSpace.single m (1 : ℝ)) =
          U u (δ • EuclideanSpace.single m (1 : ℝ)) := by
      intro m
      have hm_mem : x₀ + δ • EuclideanSpace.single m (1 : ℝ) ∈ (Ω : Set (Euclid n)) := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        have hnorm1 : ‖(EuclideanSpace.single m (1 : ℝ) : Euclid n)‖ = 1 := by
          have hsq : ‖(EuclideanSpace.single m (1 : ℝ) : Euclid n)‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single m]
            · simp
            · intro l _ hl
              simp [hl]
            · intro hm
              exact (hm (Finset.mem_univ m)).elim
          nlinarith [norm_nonneg (EuclideanSpace.single m (1 : ℝ) : Euclid n)]
        rw [hnorm1, mul_one]
        exact half_lt_self hr_pos
      let gA := extendAffineIsometry hΩ (A u)
      have haff : gA (x₀ + δ • EuclideanSpace.single m (1 : ℝ)) =
          gA x₀ + gA.linearIsometryEquiv (δ • EuclideanSpace.single m (1 : ℝ)) := by
        calc gA (x₀ + δ • EuclideanSpace.single m (1 : ℝ))
            = gA ((δ • EuclideanSpace.single m (1 : ℝ)) +ᵥ x₀) := by rw [vadd_eq_add, add_comm]
          _ = gA.linearIsometryEquiv (δ • EuclideanSpace.single m (1 : ℝ)) +ᵥ gA x₀ :=
                gA.map_vadd x₀ _
          _ = gA x₀ + gA.linearIsometryEquiv (δ • EuclideanSpace.single m (1 : ℝ)) := by
                rw [vadd_eq_add, add_comm]
      have h1 := (extendAffineIsometry_apply hΩ (A u) ⟨x₀, hx₀⟩).trans (hAU u ⟨x₀, hx₀⟩)
      have h2 := (extendAffineIsometry_apply hΩ (A u)
        ⟨x₀ + δ • EuclideanSpace.single m (1 : ℝ), hm_mem⟩).trans
        (hAU u ⟨x₀ + δ • EuclideanSpace.single m (1 : ℝ), hm_mem⟩)
      have hsub : gA.linearIsometryEquiv (δ • EuclideanSpace.single m (1 : ℝ)) =
          U u (x₀ + δ • EuclideanSpace.single m (1 : ℝ)) - U u x₀ := by
        rw [← h2, ← h1, haff, add_sub_cancel_left]
      rw [hsub, map_add, add_sub_cancel_left]
    have hmap_eq : (extendAffineIsometry hΩ (A u)).linearIsometryEquiv v = U u v := by
      conv_lhs => rw [hbasis]
      conv_rhs => rw [hbasis]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, hstep m, ← map_smul]
    rw [hmap_eq]
  have hpoint : ∀ x ∈ (Ω : Set (Euclid n)),
      (∫ u, (1 : ℂ) * ∑ k : Fin n,
        f_partial_rep k (extendAffineIsometry hΩ (A u) x) *
          ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ) ∂μ) =
      ∫ u, ∑ k : Fin n,
        f_partial_rep k (U u x) *
          (((U u (EuclideanSpace.single j (1 : ℝ))) k : ℝ) : ℂ) ∂μ := by
    intro x hx
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hAx : extendAffineIsometry hΩ (A u) x = U u x :=
      (extendAffineIsometry_apply hΩ (A u) ⟨x, hx⟩).trans (hAU u ⟨x, hx⟩)
    simp only [one_mul, domainIsoJacobianEntry_apply, hlin_eq u, hAx]
  have hae := partialDeriv_hausdorffW1pOp_ae hΩ p hp_top (integrable_const (μ := μ) (1 : ℂ)) hA f
    hf_meas hf_ae
  filter_upwards [hae, ae_restrict_mem Ω.2.measurableSet] with x h1 hx
  rw [h1 j, hpoint x hx]

/-- **Example 1 (Averaging over a measurable subset `S ⊆ T` with `0 < μ(S) < ∞`)**: for
`𝒜_S f(x) = μ(S)⁻¹ ∫_S f(A(u)(x)) dμ(u)` with `Φ_S = S.indicator (fun _ ↦ (μ S).toReal⁻¹)`,
`‖𝒜_S‖ ≤ n + 1` in `ComplexW1p Ω 1`. -/
theorem example_2_6_subset_averaging_W11 {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {S : Set T} (hS_meas : MeasurableSet S) (hS_pos : 0 < μ S) (hS_fin : μ S < ∞)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ∃ hΦ_S : Integrable (S.indicator (fun _ ↦ (((μ S).toReal)⁻¹ : ℂ))) μ,
      ‖hausdorffW1pOp hΩ 1 ENNReal.one_ne_top hΦ_S hA‖ ≤ (n + 1 : ℝ) := by
  have hΦ_S : Integrable (S.indicator (fun _ ↦ (((μ S).toReal)⁻¹ : ℂ))) μ :=
    (integrableOn_const (hs := hS_fin.ne)).integrable_indicator hS_meas
  refine ⟨hΦ_S, ?_⟩
  have hjac : ∀ u : T, ∀ k j : Fin n, |domainIsoJacobianEntry hΩ (A u) k j| ≤ 1 :=
    fun u k j ↦ abs_domainIsoJacobianEntry_le_one hΩ (A u) k j
  have hbound := (theorem_2_4_ii hΩ hΦ_S hA zero_lt_one hjac).1
  have hint_norm : ∫ u, ‖S.indicator (fun _ ↦ (((μ S).toReal)⁻¹ : ℂ)) u‖ ∂μ = 1 := by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hS_meas]
    simp only [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hS_ne0 : (μ S).toReal ≠ 0 :=
      (ENNReal.toReal_pos hS_pos.ne' hS_fin.ne).ne'
    exact mul_inv_cancel₀ hS_ne0
  rw [hint_norm] at hbound
  linarith

section ConcreteExample1

open scoped Matrix

/-- Open Euclidean ball `B(0, R) ⊆ ℝⁿ` of radius `R`. -/
@[expose]
def euclidBall (n : ℕ) (R : ℝ) : Opens (Euclid n) :=
  ⟨Metric.ball (0 : Euclid n) R, Metric.isOpen_ball⟩

theorem euclidBall_coe (n : ℕ) (R : ℝ) :
    ((euclidBall n R : Opens (Euclid n)) : Set (Euclid n)) = Metric.ball (0 : Euclid n) R :=
  rfl

/-- Every nonempty open ball `B(0, R)` (`0 < R`) is a Euclidean domain. -/
theorem isEuclideanDomain_euclidBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsEuclideanDomain (euclidBall n R) := by
  rw [isEuclideanDomain_iff, euclidBall_coe]
  exact (convex_ball (0 : Euclid n) R).isConnected ⟨0, Metric.mem_ball_self hR⟩

private theorem orthogonalGroupToLinearIsometryEquiv_coord {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Euclid n) (k : Fin n) :
    (MvPolynomial.orthogonalGroupToLinearIsometryEquiv U x) k = ∑ m : Fin n, U.1 k m * x m := by
  rw [MvPolynomial.orthogonalGroupToLinearIsometryEquiv_def]
  simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]

theorem orthogonalGroupToLinearIsometryEquiv_single {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (k j : Fin n) :
    (MvPolynomial.orthogonalGroupToLinearIsometryEquiv U
      (EuclideanSpace.single j (1 : ℝ))) k = U.1 k j := by
  rw [orthogonalGroupToLinearIsometryEquiv_coord]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Restriction of `U ∈ O(n)` to a surjective isometry of the ball `B(0, R)`. -/
@[expose]
def orthogonalGroupBallIso {n : ℕ} {R : ℝ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    euclidBall n R ≃ᵢ euclidBall n R where
  toEquiv :=
    { toFun := fun x ↦ ⟨MvPolynomial.orthogonalGroupToLinearIsometryEquiv U x.1, by
        simpa [euclidBall, Metric.mem_ball, dist_zero_right] using x.2⟩
      invFun := fun y ↦ ⟨(MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).symm y.1, by
        simpa [euclidBall, Metric.mem_ball, dist_zero_right] using y.2⟩
      left_inv := fun x ↦ Subtype.ext
        ((MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext
        ((MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).apply_symm_apply y.1) }
  isometry_toFun :=
    fun x y ↦ (MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).isometry x.1 y.1

@[simp]
theorem orthogonalGroupBallIso_apply {n : ℕ} {R : ℝ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : euclidBall n R) :
    ((orthogonalGroupBallIso U x : euclidBall n R) : Euclid n) =
      MvPolynomial.orthogonalGroupToLinearIsometryEquiv U x.1 :=
  rfl

/-- Action of `U ∈ O(n)` as a surjective isometry of `ℝⁿ` (`⊤ : Opens (Euclid n)`). -/
@[expose]
def orthogonalGroupTopIso {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (⊤ : Opens (Euclid n)) ≃ᵢ (⊤ : Opens (Euclid n)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨MvPolynomial.orthogonalGroupToLinearIsometryEquiv U x.1, trivial⟩
      invFun := fun y ↦
        ⟨(MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).symm y.1, trivial⟩
      left_inv := fun x ↦ Subtype.ext
        ((MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext
        ((MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).apply_symm_apply y.1) }
  isometry_toFun :=
    fun x y ↦ (MvPolynomial.orthogonalGroupToLinearIsometryEquiv U).isometry x.1 y.1

@[simp]
theorem orthogonalGroupTopIso_apply {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : (⊤ : Opens (Euclid n))) :
    ((orthogonalGroupTopIso U x : (⊤ : Opens (Euclid n))) : Euclid n) =
      MvPolynomial.orthogonalGroupToLinearIsometryEquiv U x.1 :=
  rfl

private theorem continuous_finset_sum_euclid {X Y ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (s : Finset ι) (f : ι → X → Y) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha hs =>
    have hf' : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hf'

private theorem continuous_orthogonalGroup_action {n : ℕ} {Ω : Opens (Euclid n)} :
    Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦
      MvPolynomial.orthogonalGroupToLinearIsometryEquiv p.1 p.2.1) := by
  have heq : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦
      MvPolynomial.orthogonalGroupToLinearIsometryEquiv p.1 p.2.1) =
      fun p ↦ ∑ k : Fin n,
        (∑ m : Fin n, p.1.1 k m * p.2.1 m) • EuclideanSpace.single k (1 : ℝ) := by
    ext p i
    simp [orthogonalGroupToLinearIsometryEquiv_coord, Pi.single_apply]
  rw [heq]
  refine continuous_finset_sum_euclid Finset.univ _ fun k _ ↦ ?_
  have hscal : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦
      ∑ m : Fin n, p.1.1 k m * p.2.1 m) := by
    refine continuous_finset_sum_euclid Finset.univ _ fun m _ ↦ ?_
    have h0 : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦ p.1.1 k m) :=
      (continuous_apply m).comp ((continuous_apply k).comp h0)
    have h2 : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Ω ↦ p.2.1 m) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) m).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    exact h1.mul h2
  exact hscal.smul continuous_const

theorem isMeasurableIsoFamily_orthogonalGroupBallIso (n : ℕ) (R : ℝ) :
    IsMeasurableIsoFamily (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthogonalGroupBallIso (R := R) U) := by
  let _ : MeasurableSpace C(euclidBall n R, euclidBall n R) :=
    borel C(euclidBall n R, euclidBall n R)
  have _ : BorelSpace C(euclidBall n R, euclidBall n R) := ⟨rfl⟩
  have _ : LocallyCompactSpace (euclidBall n R) := (euclidBall n R).2.locallyCompactSpace
  have hcont_uncurry :
      Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × euclidBall n R ↦
        orthogonalGroupBallIso (R := R) p.1 p.2) := by
    rw [IsInducing.subtypeVal.continuous_iff]
    exact continuous_orthogonalGroup_action
  have hcont :
      Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        toCompactOpenMap (orthogonalGroupBallIso (R := R) U)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hcont_uncurry
  exact hcont.measurable

theorem isMeasurableIsoFamily_orthogonalGroupTopIso (n : ℕ) :
    IsMeasurableIsoFamily (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthogonalGroupTopIso U) := by
  let _ : MeasurableSpace C((⊤ : Opens (Euclid n)), (⊤ : Opens (Euclid n))) :=
    borel C((⊤ : Opens (Euclid n)), (⊤ : Opens (Euclid n)))
  have _ : BorelSpace C((⊤ : Opens (Euclid n)), (⊤ : Opens (Euclid n))) := ⟨rfl⟩
  have _ : LocallyCompactSpace (⊤ : Opens (Euclid n)) :=
    (⊤ : Opens (Euclid n)).2.locallyCompactSpace
  have hcont_uncurry :
      Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × (⊤ : Opens (Euclid n)) ↦
        orthogonalGroupTopIso p.1 p.2) := by
    rw [IsInducing.subtypeVal.continuous_iff]
    exact continuous_orthogonalGroup_action
  have hcont :
      Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        toCompactOpenMap (orthogonalGroupTopIso U)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hcont_uncurry
  exact hcont.measurable

/-- **Example 1 (`O(n)` Haar averaging on finite Euclidean balls `B(0, R)`)**: for `R > 0` and
`1 ≤ p < ∞`, the averaging operator `𝒜 f(x) = ∫_{O(n)} f(u x) dμ(u)` with normalized Haar
measure `μ = MvPolynomial.orthogonalGroupProbMeasure n` on `O(n)` is bounded on
`W^{1,p}(B(0, R))` with `‖𝒜‖ ≤ n + 1`. -/
theorem example_1_orthogonalGroup_ball_W1p (n : ℕ) {R : ℝ} (hR : 0 < R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ‖hausdorffW1pOp (isEuclideanDomain_euclidBall hR) p hp_top
      (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
      (isMeasurableIsoFamily_orthogonalGroupBallIso n R)‖ ≤ (n + 1 : ℝ) := by
  have hbound := norm_hausdorffW1pOp_le (isEuclideanDomain_euclidBall hR) p hp_top
    (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
    (isMeasurableIsoFamily_orthogonalGroupBallIso n R)
  have hint1 : ∫ _u : Matrix.orthogonalGroup (Fin n) ℝ, ‖(1 : ℂ)‖
      ∂(MvPolynomial.orthogonalGroupProbMeasure n) = 1 := by
    simp
  rw [hint1, mul_one] at hbound
  exact hbound

/-- **Example 1 (`O(n)` Haar averaging on `ℝⁿ`)**: for `1 ≤ p < ∞`, the averaging operator
`𝒜 f(x) = ∫_{O(n)} f(u x) dμ(u)` with normalized Haar measure
`μ = MvPolynomial.orthogonalGroupProbMeasure n` on `O(n)` is bounded on `W^{1,p}(ℝⁿ)` with
`‖𝒜‖ ≤ n + 1`. -/
theorem example_1_orthogonalGroup_top_W1p (n : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ‖hausdorffW1pOp (isEuclideanDomain_top n) p hp_top
      (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
      (isMeasurableIsoFamily_orthogonalGroupTopIso n)‖ ≤ (n + 1 : ℝ) := by
  have hbound := norm_hausdorffW1pOp_le (isEuclideanDomain_top n) p hp_top
    (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
    (isMeasurableIsoFamily_orthogonalGroupTopIso n)
  have hint1 : ∫ _u : Matrix.orthogonalGroup (Fin n) ℝ, ‖(1 : ℂ)‖
      ∂(MvPolynomial.orthogonalGroupProbMeasure n) = 1 := by
    simp
  rw [hint1, mul_one] at hbound
  exact hbound

/-- **Example 1 (explicit `O(n)` partial derivative formula on `B(0, R)`)**:
`∂(𝒜 f)/∂x_j(x) = ∫_{O(n)} ∑_{k=1}^n (∂f/∂y_k)(u x) u_{kj} dμ(u)` a.e. on `B(0, R)`. -/
theorem example_1_orthogonalGroup_ball_partialDeriv_ae (n : ℕ) {R : ℝ} (hR : 0 < R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : ComplexW1p (euclidBall n R) p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n,
      f_partial_rep k =ᵐ[volume.restrict ((euclidBall n R : Opens (Euclid n)) : Set (Euclid n))]
        f.partialDeriv k)
    (j : Fin n) :
    (hausdorffW1pOp (isEuclideanDomain_euclidBall hR) p hp_top
      (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
      (isMeasurableIsoFamily_orthogonalGroupBallIso n R) f).partialDeriv j =ᵐ[
      volume.restrict ((euclidBall n R : Opens (Euclid n)) : Set (Euclid n))]
      fun x ↦ ∫ u : Matrix.orthogonalGroup (Fin n) ℝ, ∑ k : Fin n,
        f_partial_rep k (MvPolynomial.orthogonalGroupToLinearIsometryEquiv u x) * (u.1 k j : ℂ)
        ∂(MvPolynomial.orthogonalGroupProbMeasure n) := by
  have h := example_2_6_orthogonal_averaging_partialDeriv_ae
    (μ := MvPolynomial.orthogonalGroupProbMeasure n) (isEuclideanDomain_euclidBall hR)
    p hp_top MvPolynomial.orthogonalGroupToLinearIsometryEquiv
    (isMeasurableIsoFamily_orthogonalGroupBallIso n R)
    (fun u x ↦ rfl) f hf_meas hf_ae j
  refine h.mono fun x hx ↦ ?_
  rw [hx]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orthogonalGroupToLinearIsometryEquiv_single]

/-- **Example 1 (explicit `O(n)` partial derivative formula on `ℝⁿ`)**:
`∂(𝒜 f)/∂x_j(x) = ∫_{O(n)} ∑_{k=1}^n (∂f/∂y_k)(u x) u_{kj} dμ(u)` a.e. on `ℝⁿ`. -/
theorem example_1_orthogonalGroup_top_partialDeriv_ae (n : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : ComplexW1p (⊤ : Opens (Euclid n)) p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n,
      f_partial_rep k =ᵐ[volume.restrict ((⊤ : Opens (Euclid n)) : Set (Euclid n))]
        f.partialDeriv k)
    (j : Fin n) :
    (hausdorffW1pOp (isEuclideanDomain_top n) p hp_top
      (integrable_const (μ := MvPolynomial.orthogonalGroupProbMeasure n) (1 : ℂ))
      (isMeasurableIsoFamily_orthogonalGroupTopIso n) f).partialDeriv j =ᵐ[
      volume.restrict ((⊤ : Opens (Euclid n)) : Set (Euclid n))]
      fun x ↦ ∫ u : Matrix.orthogonalGroup (Fin n) ℝ, ∑ k : Fin n,
        f_partial_rep k (MvPolynomial.orthogonalGroupToLinearIsometryEquiv u x) * (u.1 k j : ℂ)
        ∂(MvPolynomial.orthogonalGroupProbMeasure n) := by
  have h := example_2_6_orthogonal_averaging_partialDeriv_ae
    (μ := MvPolynomial.orthogonalGroupProbMeasure n) (isEuclideanDomain_top n)
    p hp_top MvPolynomial.orthogonalGroupToLinearIsometryEquiv
    (isMeasurableIsoFamily_orthogonalGroupTopIso n)
    (fun u x ↦ rfl) f hf_meas hf_ae j
  refine h.mono fun x hx ↦ ?_
  rw [hx]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orthogonalGroupToLinearIsometryEquiv_single]

/-- **Example 1 (averaging over a measurable subset `S ⊆ O(n)` with `μ(S) > 0` on `B(0, R)`)**:
`𝒜_S f(x) = μ(S)⁻¹ ∫_S f(u x) dμ(u)` satisfies `‖𝒜_S‖ ≤ n + 1` in `W^{1,1}(B(0, R))`. -/
theorem example_1_orthogonalGroup_subset_ball_W11 (n : ℕ) {R : ℝ} (hR : 0 < R)
    {S : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < MvPolynomial.orthogonalGroupProbMeasure n S) :
    let μ := MvPolynomial.orthogonalGroupProbMeasure n
    ∃ hΦ_S : Integrable (S.indicator (fun _ ↦ (((μ S).toReal)⁻¹ : ℂ))) μ,
      ‖hausdorffW1pOp (isEuclideanDomain_euclidBall hR) 1 ENNReal.one_ne_top hΦ_S
        (isMeasurableIsoFamily_orthogonalGroupBallIso n R)‖ ≤ (n + 1 : ℝ) :=
  example_2_6_subset_averaging_W11 (isEuclideanDomain_euclidBall hR)
    hS_meas hS_pos (measure_lt_top _ _) (isMeasurableIsoFamily_orthogonalGroupBallIso n R)

/-- **Example 1 (averaging over a measurable subset `S ⊆ O(n)` with `μ(S) > 0` on `ℝⁿ`)**:
`𝒜_S f(x) = μ(S)⁻¹ ∫_S f(u x) dμ(u)` satisfies `‖𝒜_S‖ ≤ n + 1` in `W^{1,1}(ℝⁿ)`. -/
theorem example_1_orthogonalGroup_subset_top_W11 (n : ℕ)
    {S : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < MvPolynomial.orthogonalGroupProbMeasure n S) :
    let μ := MvPolynomial.orthogonalGroupProbMeasure n
    ∃ hΦ_S : Integrable (S.indicator (fun _ ↦ (((μ S).toReal)⁻¹ : ℂ))) μ,
      ‖hausdorffW1pOp (isEuclideanDomain_top n) 1 ENNReal.one_ne_top hΦ_S
        (isMeasurableIsoFamily_orthogonalGroupTopIso n)‖ ≤ (n + 1 : ℝ) :=
  example_2_6_subset_averaging_W11 (isEuclideanDomain_top n)
    hS_meas hS_pos (measure_lt_top _ _) (isMeasurableIsoFamily_orthogonalGroupTopIso n)

end ConcreteExample1

end Example26

/-! ### Corollary 6: Hausdorff Operators on `W^{1,p}(ℝⁿ)` -/

section Corollary27

/-- The Euclidean motion `x ↦ V x + b` on `ℝⁿ` (`V ∈ O(n)`, `b ∈ ℝⁿ`) as a surjective isometry of
`⊤ : Opens (Euclid n)`. -/
def euclidMotionIso {n : ℕ} (V : Euclid n ≃ₗᵢ[ℝ] Euclid n) (b : Euclid n) :
    (⊤ : Opens (Euclid n)) ≃ᵢ (⊤ : Opens (Euclid n)) :=
  topIsometryEquiv (V.toIsometryEquiv.trans (IsometryEquiv.addRight b))

@[simp]
theorem euclidMotionIso_apply {n : ℕ} (V : Euclid n ≃ₗᵢ[ℝ] Euclid n) (b : Euclid n)
    (x : (⊤ : Opens (Euclid n))) :
    ((euclidMotionIso V b x : (⊤ : Opens (Euclid n))) : Euclid n) = V x.1 + b := by
  simp [euclidMotionIso, topIsometryEquiv]

theorem extendAffineIsometry_euclidMotionIso {n : ℕ}
    (V : Euclid n ≃ₗᵢ[ℝ] Euclid n) (b : Euclid n) (x : Euclid n) :
    extendAffineIsometry (isEuclideanDomain_top n) (euclidMotionIso V b) x = V x + b :=
  (extendAffineIsometry_apply (isEuclideanDomain_top n) (euclidMotionIso V b) ⟨x, trivial⟩).trans
    (euclidMotionIso_apply V b ⟨x, trivial⟩)

theorem linearIsometryEquiv_extendAffineIsometry_euclidMotionIso {n : ℕ}
    (V : Euclid n ≃ₗᵢ[ℝ] Euclid n) (b : Euclid n) :
    (extendAffineIsometry (isEuclideanDomain_top n) (euclidMotionIso V b)).linearIsometryEquiv =
      V := by
  ext v i
  let gA := extendAffineIsometry (isEuclideanDomain_top n) (euclidMotionIso V b)
  have hmap : gA v = gA 0 + gA.linearIsometryEquiv v := by
    calc gA v = gA (v +ᵥ (0 : Euclid n)) := by rw [vadd_eq_add, add_zero]
      _ = gA.linearIsometryEquiv v +ᵥ gA 0 := gA.map_vadd 0 v
      _ = gA 0 + gA.linearIsometryEquiv v := by rw [vadd_eq_add, add_comm]
  have h0 : gA 0 = b := by
    rw [extendAffineIsometry_euclidMotionIso]
    simp
  have hv : gA v = V v + b := extendAffineIsometry_euclidMotionIso V b v
  have heq : gA.linearIsometryEquiv v = V v := by
    rw [h0, add_comm] at hmap
    exact add_right_cancel (hmap.symm.trans hv)
  rw [heq]

/-- **Corollary 6(i) (`W^{1,p}(ℝⁿ)` boundedness for `1 < p < ∞`)**: for a measurable family
`A(u)(x) = V_u x + b_u` of Euclidean motions of `ℝⁿ` and `Φ ∈ L¹(μ)`, `ℋ_{μ, Φ, A}` is bounded on
`ComplexW1p (⊤ : Opens (Euclid n)) p` with `‖ℋ_{μ, Φ, A}‖ ≤ c ‖Φ‖_{L¹(μ)}` for some
`c = c(n, p) > 0` uniform in `T, μ, Φ, V, b`. -/
theorem corollary_2_7_i_Lp {n : ℕ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_one : 1 < p) (hp_top : p ≠ ∞) :
    ∃ c > 0,
      ∀ {T : Type*} [MeasurableSpace T] {μ : Measure T}
        {Φ : T → ℂ} (hΦ : Integrable Φ μ)
        (V : T → (Euclid n ≃ₗᵢ[ℝ] Euclid n)) (b : T → Euclid n)
        (hA : IsMeasurableIsoFamily (fun u ↦ euclidMotionIso (V u) (b u))),
        ‖hausdorffW1pOp (isEuclideanDomain_top n) p hp_top hΦ hA‖ ≤ c * ∫ u, ‖Φ u‖ ∂μ := by
  obtain ⟨c, hc, hbound⟩ :=
    theorem_2_4_i (isEuclideanDomain_top n) p hp_one hp_top (isW1pExtensionDomain_top n p)
  exact ⟨c, hc, fun {_} _ {_} {_} hΦ _ _ hA ↦ hbound hΦ hA⟩

/-- **Corollary 6(i) (`W^{1,1}(ℝⁿ)` norm bound `≤ (n + 1) ‖Φ‖_{L¹(μ)}`)**: under the hypotheses
of Corollary 6(i), `ℋ_{μ, Φ, A}` is bounded on `ComplexW1p (⊤ : Opens (Euclid n)) 1` with norm at
most `(n + 1) * ∫ u, ‖Φ u‖ ∂μ`. -/
theorem corollary_2_7_i_W11 {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    (V : T → (Euclid n ≃ₗᵢ[ℝ] Euclid n)) (b : T → Euclid n)
    (hA : IsMeasurableIsoFamily (fun u ↦ euclidMotionIso (V u) (b u))) :
    ‖hausdorffW1pOp (isEuclideanDomain_top n) 1 ENNReal.one_ne_top hΦ hA‖ ≤
      (n + 1 : ℝ) * ∫ u, ‖Φ u‖ ∂μ := by
  have hjac : ∀ u : T, ∀ k j : Fin n,
      |domainIsoJacobianEntry (isEuclideanDomain_top n) (euclidMotionIso (V u) (b u)) k j| ≤ 1 := by
    intro u k j
    rw [domainIsoJacobianEntry_apply, linearIsometryEquiv_extendAffineIsometry_euclidMotionIso]
    exact abs_orthogonal_entry_le_one (V u) k j
  simpa only [one_mul] using
    (theorem_2_4_ii (isEuclideanDomain_top n) hΦ hA zero_lt_one hjac).1

private theorem integrable_exp_neg_mul_sq_euclid {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : Euclid n ↦ Real.exp (-a * ‖y‖ ^ 2)) volume := by
  have hcexp :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euclid n) (b := (a : ℂ))
      (by simpa using ha) (0 : ℂ) (0 : Euclid n)
  refine hcexp.norm.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  have hre : (-(a : ℂ) * (‖y‖ : ℂ) ^ 2).re = -a * ‖y‖ ^ 2 := by
    norm_cast
  rw [hre]

private theorem contDiff_gaussian_euclid (n : ℕ) :
    ContDiff ℝ 1 (fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2)) :=
  (contDiff_norm_sq ℝ).neg.exp

private theorem hasGradientAt_gaussian_euclid {n : ℕ} (y : Euclid n) :
    HasGradientAt (fun z : Euclid n ↦ Real.exp (-‖z‖ ^ 2))
      ((-2 * Real.exp (-‖y‖ ^ 2)) • y) y := by
  have hexp := (hasFDerivAt_id y).norm_sq.neg.exp
  refine hasGradientAt_iff_hasFDerivAt.mpr (hexp.congr_fderiv ?_)
  ext v
  simp
  ring

private theorem gradient_gaussian_euclid {n : ℕ} (y : Euclid n) :
    ∇ (fun z : Euclid n ↦ Real.exp (-‖z‖ ^ 2)) y = (-2 * Real.exp (-‖y‖ ^ 2)) • y :=
  (hasGradientAt_gaussian_euclid y).gradient

private theorem memLp_gaussian_euclid (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    MemLp (fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2)) p volume := by
  have hp1 : (1 : ℝ) ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← integrable_norm_rpow_iff
    (contDiff_gaussian_euclid n).continuous.aestronglyMeasurable hp_ne0 hp_top]
  refine (integrable_exp_neg_mul_sq_euclid hp_pos).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_mul]
  ring_nf

private theorem memLp_gradient_gaussian_euclid (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    MemLp (∇ (fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2))) p volume := by
  have hp1 : (1 : ℝ) ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hcont : Continuous (∇ (fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2))) := by
    have heq : (∇ (fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2))) =
        fun y ↦ (-2 * Real.exp (-‖y‖ ^ 2)) • y :=
      funext gradient_gaussian_euclid
    rw [heq]
    fun_prop
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hp_ne0 hp_top]
  have hdom : Integrable (fun y : Euclid n ↦
      (2 : ℝ) ^ p.toReal * Real.exp (-(p.toReal / 2) * ‖y‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq_euclid (half_pos hp_pos)).const_mul _
  refine hdom.mono' (hcont.norm.rpow_const (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), gradient_gaussian_euclid,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
  have hlin_le_exp : ‖y‖ ≤ Real.exp (‖y‖ ^ 2 / 2) := by
    have hsq : ‖y‖ ≤ ‖y‖ ^ 2 / 2 + 1 := by
      nlinarith [sq_nonneg (‖y‖ - 1)]
    exact hsq.trans (Real.add_one_le_exp _)
  have hbase : 2 * Real.exp (-‖y‖ ^ 2) * ‖y‖ ≤ 2 * Real.exp (-‖y‖ ^ 2 / 2) := by
    calc 2 * Real.exp (-‖y‖ ^ 2) * ‖y‖
        ≤ 2 * Real.exp (-‖y‖ ^ 2) * Real.exp (‖y‖ ^ 2 / 2) := by gcongr
      _ = 2 * (Real.exp (-‖y‖ ^ 2) * Real.exp (‖y‖ ^ 2 / 2)) := by ring
      _ = 2 * Real.exp (-‖y‖ ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 2
            ring
  calc (2 * Real.exp (-‖y‖ ^ 2) * ‖y‖) ^ p.toReal
      ≤ (2 * Real.exp (-‖y‖ ^ 2 / 2)) ^ p.toReal :=
          Real.rpow_le_rpow (by positivity) hbase hp_pos.le
    _ = (2 : ℝ) ^ p.toReal * (Real.exp (-‖y‖ ^ 2 / 2)) ^ p.toReal :=
          Real.mul_rpow zero_le_two (Real.exp_nonneg _)
    _ = (2 : ℝ) ^ p.toReal * Real.exp (-(p.toReal / 2) * ‖y‖ ^ 2) := by
          rw [← Real.exp_mul]
          congr 2
          ring

/-- The real-valued Gaussian `y ↦ exp(-‖y‖²)` as an element of `TauCeti.W1p volume ⊤ p`. -/
def gaussianRealW1p (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TauCeti.W1p (volume : Measure (Euclid n)) (⊤ : Opens (Euclid n)) p :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (contDiff_gaussian_euclid n).contDiffOn
    (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact memLp_gaussian_euclid n p hp_top)
    (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact memLp_gradient_gaussian_euclid n p hp_top)).choose

theorem gaussianRealW1p_value_ae (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TauCeti.W1p.value (gaussianRealW1p n p hp_top) =ᵐ[
      volume.restrict ((⊤ : Opens (Euclid n)) : Set (Euclid n))]
      fun y : Euclid n ↦ Real.exp (-‖y‖ ^ 2) :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (contDiff_gaussian_euclid n).contDiffOn
    (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact memLp_gaussian_euclid n p hp_top)
    (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact memLp_gradient_gaussian_euclid n p hp_top)).choose_spec.1

/-- The Gaussian `y ↦ exp(-‖y‖²)` in `ComplexW1p (⊤ : Opens (Euclid n)) p` (`1 ≤ p < ∞`). -/
def gaussianComplexW1p (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ComplexW1p (⊤ : Opens (Euclid n)) p :=
  ComplexW1p.ofRealW1p (gaussianRealW1p n p hp_top)

theorem gaussianComplexW1p_value_ae (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (gaussianComplexW1p n p hp_top).value =ᵐ[
      volume.restrict ((⊤ : Opens (Euclid n)) : Set (Euclid n))]
      fun y : Euclid n ↦ ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) := by
  filter_upwards [value_ofRealW1p_ae (gaussianRealW1p n p hp_top),
    gaussianRealW1p_value_ae n p hp_top] with y hy1 hy2
  simp [gaussianComplexW1p, hy1, hy2]

/-- **Corollary 6(ii) (Necessity of `Φ ∈ L¹(μ)` on `W^{1,p}(ℝⁿ)` when `u ↦ b_u` is bounded)**:
if `‖b_u‖ ≤ C₁` for all `u ∈ T`, `Φ` is `μ`-measurable, and the Hausdorff integral on `ℝⁿ`
evaluated on the Gaussian `f(y) = exp(-‖y‖²) ∈ W^{1,p}(ℝⁿ)` converges at some `x ∈ ℝⁿ`, then
`Φ ∈ L¹(μ)`. -/
theorem corollary_2_7_ii {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ_meas : AEStronglyMeasurable Φ μ)
    (V : T → (Euclid n ≃ₗᵢ[ℝ] Euclid n)) (b : T → Euclid n)
    (C₁ : ℝ) (hb : ∀ u : T, ‖b u‖ ≤ C₁) (x : Euclid n)
    (hconv : Integrable
      (fun u ↦ Φ u * ((Real.exp (-‖V u x + b u‖ ^ 2) : ℝ) : ℂ)) μ) :
    ∃ f : ComplexW1p (⊤ : Opens (Euclid n)) p,
      (f.value =ᵐ[volume.restrict ((⊤ : Opens (Euclid n)) : Set (Euclid n))]
        fun y : Euclid n ↦ ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) ∧
      Integrable Φ μ := by
  refine ⟨gaussianComplexW1p n p hp_top, gaussianComplexW1p_value_ae n p hp_top, ?_⟩
  let c₀ : ℝ := Real.exp (-2 * (‖x‖ ^ 2 + C₁ ^ 2))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hlower : ∀ u : T, c₀ ≤ Real.exp (-‖V u x + b u‖ ^ 2) := by
    intro u
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖V u x + b u‖ ≤ ‖x‖ + C₁ := by
      calc ‖V u x + b u‖ ≤ ‖V u x‖ + ‖b u‖ := norm_add_le _ _
        _ = ‖x‖ + ‖b u‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖x‖ + C₁ := add_le_add_right (hb u) ‖x‖
    have hsq1 : ‖V u x + b u‖ ^ 2 ≤ (‖x‖ + C₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖x‖ + C₁) ^ 2 ≤ 2 * (‖x‖ ^ 2 + C₁ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - C₁)]
    linarith
  have hdom : Integrable (fun u ↦
      c₀⁻¹ * ‖Φ u * ((Real.exp (-‖V u x + b u‖ ^ 2) : ℝ) : ℂ)‖) μ :=
    hconv.norm.const_mul c₀⁻¹
  refine hdom.mono' hΦ_meas ?_
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 : c₀ * ‖Φ u‖ ≤ ‖Φ u‖ * Real.exp (-‖V u x + b u‖ ^ 2) := by
    rw [mul_comm c₀]
    exact mul_le_mul_of_nonneg_left (hlower u) (norm_nonneg _)
  calc ‖Φ u‖ = c₀⁻¹ * (c₀ * ‖Φ u‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
    _ ≤ c₀⁻¹ * (‖Φ u‖ * Real.exp (-‖V u x + b u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₀_pos.le)

end Corollary27

/-! ### Gradient Display Counterexample: Omitted Jacobian Transpose in Theorem 5(ii) -/

section ErratumCounterexample

/-- **Counterexample to the unnumbered gradient display in Theorem 5(ii)**: for `n = 1`, `Ω = ℝ`,
`A(x) = -x`, and `f(x) = exp(-x²) ∈ W^{1,2}(ℝ)`, at `x = 1` the derivative of `x ↦ f(A(x))` is
`-2 e⁻¹`, whereas `(df/dy)(A(x))` is `+2 e⁻¹ ≠ -2 e⁻¹`. Omitting the transpose Jacobian matrix
`(dA(u)(x))ᵀ` from the partial-derivative chain-rule identity makes the unnumbered display
`∇ ℋ_{μ,Φ,A} f(x) = ∫_T Φ(u) ∇ f(A(u)(x)) dμ(u)` false. -/
theorem erratum_gradient_counterexample :
    let f : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2)
    let A : ℝ → ℝ := fun y ↦ -y
    deriv (fun x ↦ f (A x)) 1 = -2 * Real.exp (-1) ∧
    deriv f (A 1) = 2 * Real.exp (-1) ∧
    deriv (fun x ↦ f (A x)) 1 ≠ deriv f (A 1) := by
  dsimp only
  have hcomp_eq : (fun x : ℝ ↦ Real.exp (-(-x) ^ 2)) = fun x : ℝ ↦ Real.exp (-x ^ 2) := by
    ext x
    ring_nf
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ Real.exp (-y ^ 2)) x = -2 * x * Real.exp (-x ^ 2) := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x :=
      (hasDerivAt_pow 2 x).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * (-(2 * x))) x :=
      h1.exp
    rw [h2.deriv]
    ring
  have h1 : deriv (fun x : ℝ ↦ Real.exp (-(-x) ^ 2)) 1 = -2 * Real.exp (-1) := by
    rw [hcomp_eq, hderiv]
    norm_num
  have h2 : deriv (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-1) = 2 * Real.exp (-1) := by
    rw [hderiv]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  linarith

end ErratumCounterexample

end Papers.arxiv_2406_10668
