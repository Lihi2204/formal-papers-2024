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

public import Papers.arxiv_2406_10668.BochnerAndLp

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Boundedness of Hausdorff-Type Operators on Sobolev Spaces

Formalizes Theorem 5 of A. R. Mirotin's *On boundedness of Hausdorff-type
operators on Sobolev spaces* (`arXiv:2406.10668v1`):

- `Papers.arxiv_2406_10668.aestronglyMeasurable_compIsoComplexW1p`: strong `μ`-measurability of
  `u ↦ f ∘ A(u)` in `ComplexW1p Ω p` (`1 ≤ p < ∞`) for a measurable family of domain isometries.
- `Papers.arxiv_2406_10668.hausdorffW1pOp`: bounded `ℂ`-linear Hausdorff-type operator
  `ℋ_{μ, Φ, A} : ComplexW1p Ω p →L[ℂ] ComplexW1p Ω p` (`1 ≤ p < ∞`) defined via the Bochner
  integral `f ↦ ∫ u, Φ(u) • (f ∘ A(u)) ∂μ`.
- `Papers.arxiv_2406_10668.norm_hausdorffW1pOp_le` and `norm_hausdorffW1pOp_le_of_jacobian_bound`:
  operator norm bounds `‖ℋ_{μ, Φ, A}‖ ≤ (n + 1) * ‖Φ‖_{L¹(μ)}` and
  `‖ℋ_{μ, Φ, A}‖ ≤ (C * n + 1) * ‖Φ‖_{L¹(μ)}` under uniform Jacobian entry bounds `|∂a_k/∂x_j| ≤ C`.
- `Papers.arxiv_2406_10668.value_hausdorffW1pOp` and `hausdorffW1pOp_value_ae`: identification
  `(ℋ_{μ, Φ, A} f).value = ℋ_{μ, Φ, A} (f.value)` and pointwise a.e. evaluation.
- `Papers.arxiv_2406_10668.partialDeriv_hausdorffW1pOp`, `partialDeriv_hausdorffW1pOp_ae`,
  `distributional_partialDeriv_hausdorffW1pOp`, and `gradient_hausdorffW1pOp_ae`: weak and
  distributional partial derivative formulas of Theorem 5(ii) and the corrected coordinatewise
  gradient formula with Jacobian transpose `(dA(u))ᵀ`.
- `Papers.arxiv_2406_10668.theorem_2_4_i` and `theorem_2_4_ii`: Theorem 5(i) (`W^{1,p}(Ω)`
  boundedness for `1 < p < ∞` on `W^{1,p}`-extension domains) and Theorem 5(ii) (`W^{1,1}(Ω)`
  boundedness with constant `C * n + 1` and the partial-derivative chain-rule identity).

## Main declarations

- `Papers.arxiv_2406_10668.hausdorffW1pOp`
- `Papers.arxiv_2406_10668.norm_hausdorffW1pOp_le`
- `Papers.arxiv_2406_10668.norm_hausdorffW1pOp_le_of_jacobian_bound`
- `Papers.arxiv_2406_10668.partialDeriv_hausdorffW1pOp_ae`
- `Papers.arxiv_2406_10668.distributional_partialDeriv_hausdorffW1pOp`
- `Papers.arxiv_2406_10668.gradient_hausdorffW1pOp_ae`
- `Papers.arxiv_2406_10668.theorem_2_4_i`
- `Papers.arxiv_2406_10668.theorem_2_4_ii`

## Source correspondence

Corresponds to `arXiv:2406.10668v1`, Section 2: Theorem 5 and the associated partial-derivative
and distributional identities.

## Implementation notes

The unnumbered vector gradient display immediately following the partial-derivative chain-rule
identity in Theorem 5(ii) of `arXiv:2406.10668v1` omits the transpose Jacobian matrix
`(dA(u)(x))ᵀ`. `Papers.arxiv_2406_10668.gradient_hausdorffW1pOp_ae` states the corrected
coordinatewise formula retaining the Jacobian transpose factors `∂a_k(u)/∂x_j`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_10668

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace Topology

/-! ### Strong Measurability and Bochner Integration in `ComplexW1p Ω p` -/

section W1pOperator

private def w1pJetEmbed {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : ComplexW1p Ω p) :
    Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) ×
      (Fin n → Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :=
  (u.value, fun j ↦ u.partialDeriv j)

private theorem w1pJetEmbed_sub {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u v : ComplexW1p Ω p) :
    w1pJetEmbed Ω p u - w1pJetEmbed Ω p v = w1pJetEmbed Ω p (u - v) := by
  have hneg : -v = (-1 : ℂ) • v := by
    apply ComplexW1p.ext <;> simp
  have hval_sub : (u - v).value = u.value - v.value := by
    rw [sub_eq_add_neg, ComplexW1p.value_add, hneg, ComplexW1p.value_smul]
    simp [sub_eq_add_neg]
  have hpd_sub : ∀ j : Fin n, (u - v).partialDeriv j = u.partialDeriv j - v.partialDeriv j := by
    intro j
    rw [sub_eq_add_neg, ComplexW1p.partialDeriv_add, hneg, ComplexW1p.partialDeriv_smul]
    simp [sub_eq_add_neg]
  ext
  · simp [w1pJetEmbed, hval_sub]
  · simp [w1pJetEmbed, hpd_sub]

private theorem dist_w1pJetEmbed_le {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u v : ComplexW1p Ω p) :
    dist (w1pJetEmbed Ω p u) (w1pJetEmbed Ω p v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, w1pJetEmbed_sub, Prod.norm_def, max_le_iff]
  dsimp only [w1pJetEmbed]
  refine ⟨ComplexW1p.norm_value_le (u - v), ?_⟩
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))]
  intro j
  exact ComplexW1p.norm_partialDeriv_le (u - v) j

private theorem dist_le_mul_dist_w1pJetEmbed {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u v : ComplexW1p Ω p) :
    dist u v ≤ (n + 1 : ℝ) * dist (w1pJetEmbed Ω p u) (w1pJetEmbed Ω p v) := by
  rw [dist_eq_norm, dist_eq_norm, w1pJetEmbed_sub, ComplexW1p.norm_def, Prod.norm_def]
  dsimp only [w1pJetEmbed]
  have hval : ‖(u - v).value‖ ≤
      max ‖(u - v).value‖ ‖fun j : Fin n ↦ (u - v).partialDeriv j‖ :=
    le_max_left _ _
  have hpart : ∀ j : Fin n, ‖(u - v).partialDeriv j‖ ≤
      max ‖(u - v).value‖ ‖fun j : Fin n ↦ (u - v).partialDeriv j‖ := fun j ↦
    (norm_le_pi_norm (fun i : Fin n ↦ (u - v).partialDeriv i) j).trans (le_max_right _ _)
  have hsum : ∑ j : Fin n, ‖(u - v).partialDeriv j‖ ≤
      (n : ℝ) * max ‖(u - v).value‖ ‖fun j : Fin n ↦ (u - v).partialDeriv j‖ := by
    calc ∑ j : Fin n, ‖(u - v).partialDeriv j‖
        ≤ ∑ _ : Fin n, max ‖(u - v).value‖ ‖fun j : Fin n ↦ (u - v).partialDeriv j‖ :=
          Finset.sum_le_sum fun j _ ↦ hpart j
      _ = (n : ℝ) * max ‖(u - v).value‖ ‖fun j : Fin n ↦ (u - v).partialDeriv j‖ := by simp
  linarith

private theorem isEmbedding_w1pJetEmbed {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsEmbedding (w1pJetEmbed Ω p) := by
  refine ⟨isInducing_iff_nhds.mpr fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [Metric.nhds_basis_ball.le_basis_iff
        (Metric.nhds_basis_ball.comap (w1pJetEmbed Ω p))]
      intro ε hε
      refine ⟨ε, hε, fun v hv ↦ ?_⟩
      simp only [Set.mem_preimage, Metric.mem_ball] at hv ⊢
      exact (dist_w1pJetEmbed_le Ω p v u).trans_lt hv
    · rw [(Metric.nhds_basis_ball.comap (w1pJetEmbed Ω p)).le_basis_iff
        Metric.nhds_basis_ball]
      intro ε hε
      refine ⟨ε / (n + 1 : ℝ), div_pos hε (by positivity), fun v hv ↦ ?_⟩
      simp only [Set.mem_preimage, Metric.mem_ball] at hv ⊢
      have hle := dist_le_mul_dist_w1pJetEmbed Ω p v u
      have hmul : (n + 1 : ℝ) * dist (w1pJetEmbed Ω p v) (w1pJetEmbed Ω p u) <
          (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) :=
        mul_lt_mul_of_pos_left hv (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      exact hle.trans_lt hmul
  · have hd0 : dist (w1pJetEmbed Ω p u) (w1pJetEmbed Ω p v) = 0 := by simp [huv]
    have hle := dist_le_mul_dist_w1pJetEmbed Ω p u v
    rw [hd0, mul_zero] at hle
    exact dist_le_zero.mp hle

private theorem aestronglyMeasurable_pi_fin {n : ℕ} {T α : Type*} [MeasurableSpace T]
    [NormedAddCommGroup α] {μ : Measure T}
    {g : T → Fin n → α} (hg : ∀ j : Fin n, AEStronglyMeasurable (fun u ↦ g u j) μ) :
    AEStronglyMeasurable g μ := by
  classical
  let g' : Fin n → T → α := fun j ↦ (hg j).mk (fun u ↦ g u j)
  have hg'_sm : ∀ j : Fin n, StronglyMeasurable (g' j) := fun j ↦ (hg j).stronglyMeasurable_mk
  have hg'_ae : ∀ᵐ u ∂μ, ∀ j : Fin n, g u j = g' j u := by
    rw [eventually_all]
    intro j
    exact (hg j).ae_eq_mk
  refine ⟨fun u ↦ ∑ j : Fin n, Pi.single j (g' j u), ?_, ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (continuous_single j).comp_stronglyMeasurable (hg'_sm j)
  · filter_upwards [hg'_ae] with u hu
    ext j
    simp [hu j]

private theorem measurable_extendAffineIsometry_eval {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) (x : Euclid n) :
    Measurable (fun u ↦ extendAffineIsometry hΩ (A u) x) := by
  let x₀ : Euclid n := hΩ.1.some
  have hx₀ : x₀ ∈ (Ω : Set (Euclid n)) := hΩ.1.some_mem
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp Ω.2 x₀ hx₀
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hp_mem : ∀ j : Fin n, x₀ + δ • EuclideanSpace.single j (1 : ℝ) ∈
      (Ω : Set (Euclid n)) := by
    intro j
    refine hr_ball ?_
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hnorm1 : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid n)‖ = 1 := by
      have hsq : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid n)‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [hi]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ) : Euclid n)]
    rw [hnorm1, mul_one]
    exact half_lt_self hr_pos
  have heq : (fun u ↦ extendAffineIsometry hΩ (A u) x) = fun u ↦
      ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n) +
        ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
          (((A u ⟨x₀ + δ • EuclideanSpace.single j (1 : ℝ), hp_mem j⟩ : Ω) : Euclid n) -
            ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n)) := by
    funext u
    let gA := extendAffineIsometry hΩ (A u)
    have hlin : ∀ j : Fin n,
        gA (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) - gA x₀ =
          gA.linearIsometryEquiv (δ • EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
      let w : Euclid n := δ • EuclideanSpace.single j (1 : ℝ)
      have hm : gA (x₀ + w) = gA x₀ + gA.linearIsometryEquiv w := by
        calc gA (x₀ + w)
            = gA (w +ᵥ x₀) := by rw [vadd_eq_add, add_comm]
          _ = gA.linearIsometryEquiv w +ᵥ gA x₀ := gA.map_vadd x₀ w
          _ = gA x₀ + gA.linearIsometryEquiv w := by rw [vadd_eq_add, add_comm]
      rw [hm, add_sub_cancel_left]
    have heuc : x - x₀ =
        ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) • (δ • EuclideanSpace.single j (1 : ℝ)) := by
      ext i
      simp [Pi.single_apply, mul_assoc, inv_mul_cancel₀ hδ_pos.ne']
    calc gA x
        = gA ((x - x₀) +ᵥ x₀) := by rw [vadd_eq_add, sub_add_cancel]
      _ = gA.linearIsometryEquiv (x - x₀) +ᵥ gA x₀ := gA.map_vadd x₀ (x - x₀)
      _ = gA x₀ + gA.linearIsometryEquiv (x - x₀) := by rw [vadd_eq_add, add_comm]
      _ = gA x₀ + gA.linearIsometryEquiv
            (∑ j : Fin n, (((x - x₀) j) * δ⁻¹) • (δ • EuclideanSpace.single j (1 : ℝ))) := by
            congr 2
      _ = gA x₀ + ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
            (gA (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) - gA x₀) := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, hlin j]
      _ = _ := by
            rw [extendAffineIsometry_apply hΩ (A u) ⟨x₀, hx₀⟩]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [extendAffineIsometry_apply hΩ (A u)
              ⟨x₀ + δ • EuclideanSpace.single i (1 : ℝ), hp_mem i⟩]
  rw [heq]
  have hx₀_meas : Measurable (fun u ↦ ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n)) :=
    continuous_subtype_val.measurable.comp (hA.measurable_eval ⟨x₀, hx₀⟩)
  have hsum_meas : Measurable (fun u ↦ ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
      (((A u ⟨x₀ + δ • EuclideanSpace.single j (1 : ℝ), hp_mem j⟩ : Ω) : Euclid n) -
        ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n))) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hpj_meas : Measurable
          (fun u ↦ ((A u ⟨x₀ + δ • EuclideanSpace.single a (1 : ℝ), hp_mem a⟩ : Ω) :
            Euclid n)) :=
        continuous_subtype_val.measurable.comp
          (hA.measurable_eval ⟨x₀ + δ • EuclideanSpace.single a (1 : ℝ), hp_mem a⟩)
      exact ((hpj_meas.sub hx₀_meas).const_smul (((x - x₀) a) * δ⁻¹)).add ih
  exact hx₀_meas.add hsum_meas

private theorem measurable_domainIsoJacobianEntry {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) (k j : Fin n) :
    Measurable (fun u ↦ domainIsoJacobianEntry hΩ (A u) k j) := by
  have heq : (fun u ↦ domainIsoJacobianEntry hΩ (A u) k j) = fun u ↦
      (extendAffineIsometry hΩ (A u) (EuclideanSpace.single j (1 : ℝ)) -
        extendAffineIsometry hΩ (A u) 0) k := by
    funext u
    let gA := extendAffineIsometry hΩ (A u)
    have h0 : gA (EuclideanSpace.single j (1 : ℝ)) =
        gA 0 + gA.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)) := by
      calc gA (EuclideanSpace.single j (1 : ℝ))
          = gA ((EuclideanSpace.single j (1 : ℝ)) +ᵥ (0 : Euclid n)) := by
              rw [vadd_eq_add, add_zero]
        _ = gA.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)) +ᵥ gA 0 :=
              gA.map_vadd 0 _
        _ = gA 0 + gA.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)) := by
              rw [vadd_eq_add, add_comm]
    rw [domainIsoJacobianEntry_apply, h0, add_sub_cancel_left]
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.measurable.comp
    ((measurable_extendAffineIsometry_eval hΩ hA _).sub
      (measurable_extendAffineIsometry_eval hΩ hA 0))

/-- **Strong measurability of `u ↦ f ∘ A(u)` in `ComplexW1p Ω p` (`1 ≤ p < ∞`)**: for a measurable
family `(A(u))_{u ∈ T}` of surjective isometries of a Euclidean domain `Ω ⊆ ℝⁿ`, the map
`u ↦ compIsoComplexW1p hΩ p (A u) f` is `μ`-strongly measurable. -/
theorem aestronglyMeasurable_compIsoComplexW1p {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p) (μ : Measure T) :
    AEStronglyMeasurable (fun u ↦ compIsoComplexW1p hΩ p (A u) f) μ := by
  let emb := w1pJetEmbed Ω p
  have hemb : IsEmbedding emb := isEmbedding_w1pJetEmbed Ω p
  have hval : AEStronglyMeasurable (fun u ↦ (compIsoComplexW1p hΩ p (A u) f).value) μ := by
    simp_rw [value_compIsoComplexW1p]
    exact aestronglyMeasurable_compIsoLp hΩ p hp_top hA f.value μ
  have hpart : AEStronglyMeasurable
      (fun u (j : Fin n) ↦ (compIsoComplexW1p hΩ p (A u) f).partialDeriv j) μ := by
    refine aestronglyMeasurable_pi_fin fun j ↦ ?_
    simp_rw [partialDeriv_compIsoComplexW1p]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hcoeff : AEStronglyMeasurable
        (fun u ↦ ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_domainIsoJacobianEntry hΩ hA k j)).aestronglyMeasurable
    exact hcoeff.smul (aestronglyMeasurable_compIsoLp hΩ p hp_top hA (f.partialDeriv k) μ)
  have hprod : AEStronglyMeasurable (fun u ↦ emb (compIsoComplexW1p hΩ p (A u) f)) μ :=
    hval.prodMk hpart
  let ψ := hprod.mk (fun u ↦ emb (compIsoComplexW1p hΩ p (A u) f))
  have hψ_sm : StronglyMeasurable ψ := hprod.stronglyMeasurable_mk
  have hψ_ae : (fun u ↦ emb (compIsoComplexW1p hΩ p (A u) f)) =ᵐ[μ] ψ := hprod.ae_eq_mk
  let N : Set T := toMeasurable μ {u | emb (compIsoComplexW1p hΩ p (A u) f) ≠ ψ u}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable]
    exact hψ_ae
  let ψ' : T → _ := fun u ↦ @ite _ (u ∈ N) (Classical.propDecidable _) (emb 0) (ψ u)
  have hψ'_sm : StronglyMeasurable ψ' :=
    StronglyMeasurable.ite hN_meas stronglyMeasurable_const hψ_sm
  have hψ'_mem : ∀ u : T, ψ' u ∈ Set.range emb := by
    intro u
    dsimp only [ψ']
    split_ifs with huN
    · exact ⟨0, rfl⟩
    · have hnot : emb (compIsoComplexW1p hΩ p (A u) f) = ψ u := by
        by_contra hne
        exact huN (subset_toMeasurable μ _ hne)
      exact ⟨compIsoComplexW1p hΩ p (A u) f, hnot⟩
  let f' : T → ComplexW1p Ω p := fun u ↦ Classical.choose (hψ'_mem u)
  have hf'_ae : (fun u ↦ compIsoComplexW1p hΩ p (A u) f) =ᵐ[μ] f' := by
    have hNc : ∀ᵐ u ∂μ, u ∉ N := by
      rw [ae_iff]
      simpa using hN_zero
    filter_upwards [hNc] with u huN
    have h1 : emb (f' u) = ψ' u := Classical.choose_spec (hψ'_mem u)
    have h2 : ψ' u = ψ u := by simp [ψ', huN]
    have h3 : emb (compIsoComplexW1p hΩ p (A u) f) = ψ u := by
      by_contra hne
      exact huN (subset_toMeasurable μ _ hne)
    exact hemb.injective (h3.trans (h1.trans h2).symm)
  have hemb_f'_sm : StronglyMeasurable (fun u ↦ emb (f' u)) := by
    have hEq : (fun u ↦ emb (f' u)) = ψ' := funext fun u ↦ Classical.choose_spec (hψ'_mem u)
    rw [hEq]
    exact hψ'_sm
  exact ⟨f', (Embedding.comp_stronglyMeasurable_iff hemb).mp hemb_f'_sm, hf'_ae⟩

private theorem integrable_smul_compIsoComplexW1p {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p) :
    Integrable (fun u ↦ Φ u • compIsoComplexW1p hΩ p (A u) f) μ := by
  have haesm : AEStronglyMeasurable (fun u ↦ Φ u • compIsoComplexW1p hΩ p (A u) f) μ :=
    hΦ.aestronglyMeasurable.smul
      (aestronglyMeasurable_compIsoComplexW1p hΩ p hp_top hA f μ)
  have hfin : HasFiniteIntegral (fun u ↦ Φ u • compIsoComplexW1p hΩ p (A u) f) μ := by
    rw [HasFiniteIntegral]
    calc ∫⁻ u, ‖Φ u • compIsoComplexW1p hΩ p (A u) f‖ₑ ∂μ
        ≤ ∫⁻ u, ‖Φ u‖ₑ * ENNReal.ofReal ((n + 1 : ℝ) * ‖f‖) ∂μ := by
            refine lintegral_mono fun u ↦ ?_
            rw [eNorm_smul, ← ofReal_norm (compIsoComplexW1p hΩ p (A u) f)]
            exact mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (norm_compIsoComplexW1p_le hΩ p (A u) f)) zero_le
      _ = (∫⁻ u, ‖Φ u‖ₑ ∂μ) * ENNReal.ofReal ((n + 1 : ℝ) * ‖f‖) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top hΦ.hasFiniteIntegral ENNReal.ofReal_lt_top
  exact ⟨haesm, hfin⟩

/-- **The Hausdorff-type operator `ℋ_{μ, Φ, A}` on `ComplexW1p Ω p` (`1 ≤ p < ∞`)**, defined via
the Bochner integral `f ↦ ∫ u, Φ(u) • (f ∘ A(u)) ∂μ`. -/
def hausdorffW1pOp {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ComplexW1p Ω p →L[ℂ] ComplexW1p Ω p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u, Φ u • compIsoComplexW1p hΩ p (A u) f ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have h1 := integrable_smul_compIsoComplexW1p hΩ p hp_top hΦ hA f₁
        have h2 := integrable_smul_compIsoComplexW1p hΩ p hp_top hΦ hA f₂
        simp_rw [map_add, smul_add]
        exact integral_add h1 h2
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm (Φ _) c]
        exact integral_smul c (fun u ↦ Φ u • compIsoComplexW1p hΩ p (A u) f) }
    ((n + 1 : ℝ) * ∫ u, ‖Φ u‖ ∂μ)
    (fun f ↦ by
      calc ‖∫ u, Φ u • compIsoComplexW1p hΩ p (A u) f ∂μ‖
          ≤ ∫ u, ‖Φ u • compIsoComplexW1p hΩ p (A u) f‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ u, ‖Φ u‖ * ((n + 1 : ℝ) * ‖f‖) ∂μ := by
              refine integral_mono_of_nonneg
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hΦ.norm.mul_const ((n + 1 : ℝ) * ‖f‖))
                (Eventually.of_forall fun u ↦ ?_)
              dsimp only
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left
                (norm_compIsoComplexW1p_le hΩ p (A u) f) (norm_nonneg _)
        _ = (∫ u, ‖Φ u‖ ∂μ) * ((n + 1 : ℝ) * ‖f‖) := integral_mul_const _ _
        _ = (n + 1 : ℝ) * (∫ u, ‖Φ u‖ ∂μ) * ‖f‖ := by ring)

/-- Evaluation formula for `hausdorffW1pOp`. -/
@[simp]
theorem hausdorffW1pOp_apply {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p) :
    hausdorffW1pOp hΩ p hp_top hΦ hA f = ∫ u, Φ u • compIsoComplexW1p hΩ p (A u) f ∂μ := by
  simp [hausdorffW1pOp]

/-- Universal Sobolev operator norm bound `‖ℋ_{μ, Φ, A}‖ ≤ (n + 1) * ‖Φ‖_{L¹(μ)}` for all
`1 ≤ p < ∞` and any Euclidean domain `Ω ⊆ ℝⁿ`. -/
theorem norm_hausdorffW1pOp_le {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ‖hausdorffW1pOp hΩ p hp_top hΦ hA‖ ≤ (n + 1 : ℝ) * ∫ u, ‖Φ u‖ ∂μ := by
  have hnonneg : 0 ≤ (n + 1 : ℝ) * ∫ u, ‖Φ u‖ ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  exact LinearMap.mkContinuous_norm_le _ hnonneg _

/-- Operator norm bound `‖ℋ_{μ, Φ, A}‖ ≤ (C * n + 1) * ‖Φ‖_{L¹(μ)}` under the uniform Jacobian
entry bound `|∂a_k(u)/∂x_j| ≤ C`. -/
theorem norm_hausdorffW1pOp_le_of_jacobian_bound {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (u : T) (k j : Fin n), |domainIsoJacobianEntry hΩ (A u) k j| ≤ C) :
    ‖hausdorffW1pOp hΩ p hp_top hΦ hA‖ ≤ (C * n + 1) * ∫ u, ‖Φ u‖ ∂μ := by
  have hnonneg : 0 ≤ (C * n + 1) * ∫ u, ‖Φ u‖ ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun f ↦ ?_
  rw [hausdorffW1pOp_apply]
  calc ‖∫ u, Φ u • compIsoComplexW1p hΩ p (A u) f ∂μ‖
      ≤ ∫ u, ‖Φ u • compIsoComplexW1p hΩ p (A u) f‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, ‖Φ u‖ * ((C * n + 1) * ‖f‖) ∂μ := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hΦ.norm.mul_const ((C * n + 1) * ‖f‖))
            (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (norm_compIsoComplexW1p_le_of_jacobian_bound hΩ p (A u) hC0 (hC u) f) (norm_nonneg _)
    _ = (∫ u, ‖Φ u‖ ∂μ) * ((C * n + 1) * ‖f‖) := integral_mul_const _ _
    _ = (C * n + 1) * (∫ u, ‖Φ u‖ ∂μ) * ‖f‖ := by ring

end W1pOperator

/-! ### Value, Weak Partial Derivatives, and Theorem 5 -/

section PartialDerivAndMain

private theorem integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (s : Finset ι) (f : ι → T → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_bochner {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (s : Finset ι) (f : ι → T → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ u, ∑ i ∈ s, f i u ∂μ = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `Φ(u) * (∂a_k(u)/∂x_j)` for `Φ ∈ L¹(μ)`. -/
theorem integrable_kernel_mul_jacobian {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) (k j : Fin n) :
    Integrable (fun u ↦ Φ u * ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) μ := by
  have hmeas : AEStronglyMeasurable
      (fun u ↦ ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_domainIsoJacobianEntry hΩ hA k j)).aestronglyMeasurable
  refine hΦ.norm.mono' (hΦ.aestronglyMeasurable.mul hmeas) ?_
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_domainIsoJacobianEntry_le_one hΩ (A u) k j)

/-- The `Lᵖ(Ω; ℂ)` value of `hausdorffW1pOp hΩ p hp_top hΦ hA f` agrees with
`hausdorffLpOp hΩ p hp_top hΦ hA f.value`. -/
theorem value_hausdorffW1pOp {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p) :
    (hausdorffW1pOp hΩ p hp_top hΦ hA f).value = hausdorffLpOp hΩ p hp_top hΦ hA f.value := by
  have hint := integrable_smul_compIsoComplexW1p hΩ p hp_top hΦ hA f
  rw [hausdorffW1pOp_apply, hausdorffLpOp_apply, ← ComplexW1p.valueL_apply,
    ← ComplexW1p.valueL.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [ComplexW1p.valueL_apply, value_compIsoComplexW1p]

/-- Pointwise a.e. evaluation of `(hausdorffW1pOp hΩ p hp_top hΦ hA f).value`. -/
theorem hausdorffW1pOp_value_ae {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p)
    {f_rep : Euclid n → ℂ} (hf_meas : Measurable f_rep)
    (hf_ae : f_rep =ᵐ[volume.restrict (Ω : Set (Euclid n))] f.value) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      (hausdorffW1pOp hΩ p hp_top hΦ hA f).value x =
        ∫ u, Φ u * f_rep (extendAffineIsometry hΩ (A u) x) ∂μ := by
  rw [value_hausdorffW1pOp]
  exact hausdorffLpOp_apply_ae hΩ p hp_top hΦ hA f.value hf_meas hf_ae

/-- Weak `j`-th partial derivative in `Lᵖ(Ω; ℂ)` of `hausdorffW1pOp hΩ p hp_top hΦ hA f`. -/
theorem partialDeriv_hausdorffW1pOp {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p) (j : Fin n) :
    (hausdorffW1pOp hΩ p hp_top hΦ hA f).partialDeriv j =
      ∑ k : Fin n,
        hausdorffLpOp hΩ p hp_top (integrable_kernel_mul_jacobian hΩ hΦ hA k j) hA
          (f.partialDeriv k) := by
  have hint := integrable_smul_compIsoComplexW1p hΩ p hp_top hΦ hA f
  rw [hausdorffW1pOp_apply, ← ComplexW1p.partialDerivL_apply,
    ← (ComplexW1p.partialDerivL j).integral_comp_comm hint]
  have hrew : (fun u ↦ (ComplexW1p.partialDerivL j) (Φ u • compIsoComplexW1p hΩ p (A u) f)) =
      fun u ↦ ∑ k : Fin n,
        (Φ u * ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) •
          compIsoLp hΩ p (A u) (f.partialDeriv k) := by
    funext u
    simp only [ComplexW1p.partialDerivL_apply, map_smul, partialDeriv_compIsoComplexW1p,
      Finset.smul_sum, smul_smul]
  rw [hrew, integral_finset_sum_bochner Finset.univ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hausdorffLpOp_apply]
  · intro k _
    exact integrable_smul_compIsoLp hΩ p hp_top
      (integrable_kernel_mul_jacobian hΩ hΦ hA k j) hA (f.partialDeriv k)

/-- **Integrability of `u ↦ Ψ(u) * g_rep(A(u)(x))` for Lebesgue-a.e. `x ∈ Ω`**: by Tonelli's
theorem and Hölder's inequality on finite-measure subsets of `Ω`, for `Ψ ∈ L¹(μ)` and
`g ∈ Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`), `u ↦ Ψ(u) * g_rep(A(u)(x))` is `μ`-integrable for a.e. `x ∈ Ω`. -/
theorem integrable_kernel_mul_comp_ae {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Ψ : T → ℂ} (hΨ : Integrable Ψ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (g : Lp ℂ p (volume.restrict (Ω : Set (Euclid n))))
    {g_rep : Euclid n → ℂ} (hg_meas : Measurable g_rep)
    (hg_ae : g_rep =ᵐ[volume.restrict (Ω : Set (Euclid n))] g) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      Integrable (fun u ↦ Ψ u * g_rep (extendAffineIsometry hΩ (A u) x)) μ := by
  let ν := volume.restrict (Ω : Set (Euclid n))
  let Ψ₀ : T → ℂ := AEStronglyMeasurable.mk Ψ hΨ.1
  have hΨ_eq : Ψ =ᵐ[μ] Ψ₀ := AEStronglyMeasurable.ae_eq_mk hΨ.1
  have hΨ₀_sm : StronglyMeasurable Ψ₀ := AEStronglyMeasurable.stronglyMeasurable_mk hΨ.1
  have hΨ₀_int : Integrable Ψ₀ μ := hΨ.congr hΨ_eq
  let S : Set T := {u | Ψ₀ u ≠ 0}
  have hS_meas : MeasurableSet S := hΨ₀_sm.measurable (measurableSet_singleton 0).compl
  have hS_sigma : SigmaFinite (μ.restrict S) := by
    let A_set : ℕ → Set T := fun k ↦ {u | ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) ≤ ‖Ψ₀ u‖ₑ}
    have hA_meas : ∀ k, MeasurableSet (A_set k) := fun k ↦
      hΨ₀_sm.measurable.eNorm measurableSet_Ici
    have hA_union : (⋃ k, A_set k) = S := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S, A_set]
      constructor
      · rintro ⟨k, hk⟩ hu0
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        rw [hu0, eNorm_zero] at hk
        exact not_lt_of_ge hk hpos
      · intro hu0
        have hpos : 0 < ‖Ψ₀ u‖ := norm_pos_iff.mpr hu0
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine ⟨k, ?_⟩
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hk.le
    have hA_fin : ∀ k, (μ.restrict S) (A_set k) < ∞ := by
      intro k
      rw [Measure.restrict_apply (hA_meas k)]
      have hsub : A_set k ∩ S ⊆ {u | ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) ≤ ‖Ψ₀ u‖ₑ} :=
        Set.inter_subset_left
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      have hc_ne0 : ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hΨ₀_sm.measurable.eNorm.aemeasurable
        (ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)))
      have hmul_lt : ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) *
          μ {u | ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) ≤ ‖Ψ₀ u‖ₑ} < ∞ :=
        lt_of_le_of_lt hmarkov hΨ₀_int.2
      rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
      · exact hlt
      · exact (hc_ne0 h0).elim
      · rw [h0]
        simp
    let B_set : ℕ → Set T := fun k ↦ A_set k ∪ Sᶜ
    have hB_union : (⋃ k, B_set k) = Set.univ := by
      dsimp only [B_set]
      rw [Set.iUnion_union_distrib, Set.iUnion_const, hA_union, Set.union_compl_self]
    have hB_fin : ∀ k, (μ.restrict S) (B_set k) < ∞ := by
      intro k
      dsimp only [B_set]
      have hnull : (μ.restrict S) Sᶜ = 0 := by
        rw [Measure.restrict_apply' hS_meas]
        simp
      calc (μ.restrict S) (A_set k ∪ Sᶜ)
          ≤ (μ.restrict S) (A_set k) + (μ.restrict S) Sᶜ := measure_union_le _ _
        _ = (μ.restrict S) (A_set k) := by rw [hnull, add_zero]
        _ < ∞ := hA_fin k
    exact ⟨⟨⟨B_set, fun _ ↦ Set.mem_univ _, hB_fin, hB_union⟩⟩⟩
  have : SigmaFinite (μ.restrict S) := hS_sigma
  have hS_zero_ae : ∀ᵐ u ∂μ, u ∈ Sᶜ → Ψ₀ u = 0 :=
    Filter.Eventually.of_forall fun u hu ↦ not_not.mp hu
  have hA_uncurry : Measurable (fun q : T × Euclid n ↦ extendAffineIsometry hΩ (A q.1) q.2) := by
    have hswap :
        Measurable (Function.uncurry fun x u ↦ extendAffineIsometry hΩ (A u) x) := by
      refine measurable_uncurry_of_continuous_of_measurable
        (fun u ↦ (extendAffineIsometry hΩ (A u)).continuous)
        (measurable_extendAffineIsometry_eval hΩ hA)
    exact hswap.comp measurable_swap
  let F : T → Euclid n → ℂ := fun u x ↦ Ψ₀ u * g_rep (extendAffineIsometry hΩ (A u) x)
  have hF_meas : Measurable (Function.uncurry F) :=
    (hΨ₀_sm.measurable.comp measurable_fst).mul (hg_meas.comp hA_uncurry)
  have hEm_ae : ∀ m : ℕ, ∀ᵐ x ∂(ν.restrict (spanningSets ν m)),
      Integrable (fun u ↦ Ψ u * g_rep (extendAffineIsometry hΩ (A u) x)) μ := by
    intro m
    let E := spanningSets ν m
    have hE_fin : ν E < ∞ := measure_spanningSets_lt_top ν m
    have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE_fin⟩
    let C_E : ℝ := (ν E).toReal ^ (1 - 1 / p.toReal)
    have hlint_lt :
        ∫⁻ x, ∫⁻ u, ‖F u x‖ₑ ∂(μ.restrict S) ∂(ν.restrict E) < ∞ := by
      rw [← lintegral_prod_symm (μ := μ.restrict S) (ν := ν.restrict E)
        (fun z : T × Euclid n ↦ ‖F z.1 z.2‖ₑ) hF_meas.eNorm.aemeasurable,
        lintegral_prod (fun z : T × Euclid n ↦ ‖F z.1 z.2‖ₑ) hF_meas.eNorm.aemeasurable]
      have hinner : ∀ u : T, ∫⁻ x, ‖F u x‖ₑ ∂(ν.restrict E) ≤
          ‖Ψ₀ u‖ₑ * ENNReal.ofReal (C_E * ‖g‖) := by
        intro u
        have hmp := measurePreserving_extendAffineIsometry hΩ (A u)
        have hcomp_ae : (fun x ↦ g_rep (extendAffineIsometry hΩ (A u) x)) =ᵐ[ν]
            fun x ↦ (compIsoLp hΩ p (A u) g) x := by
          filter_upwards [hmp.quasiMeasurePreserving.ae hg_ae,
            compIsoLp_apply_ae hΩ p (A u) g] with x hx1 hx2
          rw [hx1, hx2]
        have hcomp_mem : MemLp (compIsoLp hΩ p (A u) g) p (ν.restrict E) :=
          (Lp.memLp _).restrict E
        have h1 : eLpNorm (compIsoLp hΩ p (A u) g) 1 (ν.restrict E) ≤
            eLpNorm (compIsoLp hΩ p (A u) g) p (ν.restrict E) *
              (ν.restrict E Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
            hcomp_mem.aestronglyMeasurable
        have huniv : ν.restrict E Set.univ = ν E := Measure.restrict_apply_univ E
        have hp_le : eLpNorm (compIsoLp hΩ p (A u) g) p (ν.restrict E) ≤
            eLpNorm (compIsoLp hΩ p (A u) g) p ν := eLpNorm_restrict_le _ p ν E
        have hlp_norm : eLpNorm (compIsoLp hΩ p (A u) g) p ν = ENNReal.ofReal ‖g‖ := by
          rw [← norm_compIsoLp hΩ p (A u) g, Lp.norm_def,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        have he1 : eLpNorm (compIsoLp hΩ p (A u) g) 1 (ν.restrict E) ≤
            ENNReal.ofReal (C_E * ‖g‖) := by
          calc eLpNorm (compIsoLp hΩ p (A u) g) 1 (ν.restrict E)
              ≤ eLpNorm (compIsoLp hΩ p (A u) g) p (ν.restrict E) *
                  (ν.restrict E Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) := h1
            _ ≤ eLpNorm (compIsoLp hΩ p (A u) g) p ν * (ν E) ^ (1 - 1 / p.toReal) := by
                  rw [huniv, one_div_one]
                  exact mul_le_mul_of_nonneg_right hp_le zero_le
            _ = ENNReal.ofReal ‖g‖ * (ν E) ^ (1 - 1 / p.toReal) := by rw [hlp_norm]
            _ = ENNReal.ofReal (‖g‖ * C_E) := by
                  dsimp only [C_E]
                  conv_lhs => rw [← ENNReal.ofReal_toReal hE_fin.ne]
                  rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg
                    ENNReal.toReal_nonneg (by
                      have hp1 : (1 : ℝ) ≤ p.toReal :=
                        ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
                      have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)
                      linarith)]
            _ = ENNReal.ofReal (C_E * ‖g‖) := by rw [mul_comm]
        calc ∫⁻ x, ‖F u x‖ₑ ∂(ν.restrict E)
            = ∫⁻ x, ‖Ψ₀ u‖ₑ * ‖g_rep (extendAffineIsometry hΩ (A u) x)‖ₑ ∂(ν.restrict E) := by
                refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
                dsimp only [F]
                rw [eNorm_mul]
          _ = ‖Ψ₀ u‖ₑ * ∫⁻ x, ‖g_rep (extendAffineIsometry hΩ (A u) x)‖ₑ ∂(ν.restrict E) :=
                lintegral_const_mul' _ _ eNorm_ne_top
          _ = ‖Ψ₀ u‖ₑ * ∫⁻ x, ‖(compIsoLp hΩ p (A u) g) x‖ₑ ∂(ν.restrict E) := by
                congr 1
                refine lintegral_congr_ae ((ae_restrict_of_ae hcomp_ae).mono fun x hx ↦ ?_)
                dsimp only at hx ⊢
                rw [hx]
          _ = ‖Ψ₀ u‖ₑ * eLpNorm (compIsoLp hΩ p (A u) g) 1 (ν.restrict E) := by
                symm
                exact congrArg (‖Ψ₀ u‖ₑ * ·)
                  (eLpNorm_one_eq_lintegral_eNorm hcomp_mem.aestronglyMeasurable)
          _ ≤ ‖Ψ₀ u‖ₑ * ENNReal.ofReal (C_E * ‖g‖) :=
                mul_le_mul_of_nonneg_left he1 zero_le
      have hS_le : ∫⁻ u, ‖Ψ₀ u‖ₑ ∂(μ.restrict S) ≤ ∫⁻ u, ‖Ψ₀ u‖ₑ ∂μ :=
        setLIntegral_le_lintegral S (fun u ↦ ‖Ψ₀ u‖ₑ)
      calc ∫⁻ u, ∫⁻ x, ‖Function.uncurry F (u, x)‖ₑ ∂(ν.restrict E) ∂(μ.restrict S)
          ≤ ∫⁻ u, ‖Ψ₀ u‖ₑ * ENNReal.ofReal (C_E * ‖g‖) ∂(μ.restrict S) :=
              lintegral_mono hinner
        _ = (∫⁻ u, ‖Ψ₀ u‖ₑ ∂(μ.restrict S)) * ENNReal.ofReal (C_E * ‖g‖) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ (∫⁻ u, ‖Ψ₀ u‖ₑ ∂μ) * ENNReal.ofReal (C_E * ‖g‖) :=
              mul_le_mul_of_nonneg_right hS_le zero_le
        _ < ∞ := ENNReal.mul_lt_top hΨ₀_int.hasFiniteIntegral ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂(ν.restrict E),
        ∫⁻ u, ‖F u x‖ₑ ∂(μ.restrict S) < ∞ :=
      ae_lt_top hF_meas.eNorm.lintegral_prod_left' hlint_lt.ne
    filter_upwards [hae_fin] with x hx_lt
    have hint_S : Integrable (fun u ↦ F u x) (μ.restrict S) :=
      ⟨(hF_meas.of_uncurry_right).aestronglyMeasurable, hx_lt⟩
    have hind : Integrable (S.indicator (fun u ↦ F u x)) μ :=
      (integrableOn_iff_integrable_of_support_subset
        (Set.support_indicator_subset)).mp (hint_S.indicator hS_meas)
    refine hind.congr ?_
    filter_upwards [hΨ_eq, hS_zero_ae] with u huΨ huS
    by_cases hu : u ∈ S
    · simp [hu, F, huΨ]
    · simp [hu, F, huΨ, huS hu]
  have hall : ∀ᵐ x ∂ν, ∀ m : ℕ, x ∈ spanningSets ν m →
      Integrable (fun u ↦ Ψ u * g_rep (extendAffineIsometry hΩ (A u) x)) μ := by
    rw [eventually_countable_forall]
    intro m
    have hm := hEm_ae m
    rw [ae_restrict_iff' (measurableSet_spanningSets ν m)] at hm
    exact hm
  filter_upwards [hall] with x hx
  have hunion : x ∈ ⋃ m : ℕ, spanningSets ν m := by
    rw [iUnion_spanningSets]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hunion with ⟨m, hm⟩
  exact hx m hm

/-- **Partial-derivative chain rule of Theorem 5(ii)**: for `1 ≤ p < ∞`, `Φ ∈ L¹(μ)`, and
measurable representatives `f_partial_rep k` of `∂_k f`, for Lebesgue-a.e. `x ∈ Ω` and all
`j : Fin n`,
`(∂_j ℋ_{μ, Φ, A} f)(x) = ∫ u, Φ(u) ∑_{k=1}^n (∂_k f)(A(u)(x)) ∂a_k(u)/∂x_j dμ(u)`. -/
theorem partialDeriv_hausdorffW1pOp_ae {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n, f_partial_rep k =ᵐ[volume.restrict (Ω : Set (Euclid n))]
      f.partialDeriv k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), ∀ j : Fin n,
      (hausdorffW1pOp hΩ p hp_top hΦ hA f).partialDeriv j x =
        ∫ u, Φ u * ∑ k : Fin n,
          f_partial_rep k (extendAffineIsometry hΩ (A u) x) *
            ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ) ∂μ := by
  rw [eventually_all]
  intro j
  let ν := volume.restrict (Ω : Set (Euclid n))
  let term : Fin n → Lp ℂ p ν := fun k ↦
    hausdorffLpOp hΩ p hp_top (integrable_kernel_mul_jacobian hΩ hΦ hA k j) hA (f.partialDeriv k)
  have hsum_ae : ∀ᵐ x ∂ν, (∑ k : Fin n, term k) x = ∑ k : Fin n, term k x := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ p ν] with x hx
      rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
    | @insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (term a) (∑ k ∈ s, term k), ih] with x hadd hsum
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]
  have hterm_ae : ∀ᵐ x ∂ν, ∀ k : Fin n,
      term k x = ∫ u, (Φ u * ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) *
        f_partial_rep k (extendAffineIsometry hΩ (A u) x) ∂μ := by
    rw [eventually_all]
    intro k
    exact hausdorffLpOp_apply_ae hΩ p hp_top
      (integrable_kernel_mul_jacobian hΩ hΦ hA k j) hA (f.partialDeriv k)
      (hf_meas k) (hf_ae k)
  have hint_ae : ∀ᵐ x ∂ν, ∀ k : Fin n,
      Integrable (fun u ↦ (Φ u * ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ)) *
        f_partial_rep k (extendAffineIsometry hΩ (A u) x)) μ := by
    rw [eventually_all]
    intro k
    exact integrable_kernel_mul_comp_ae hΩ p hp_top
      (integrable_kernel_mul_jacobian hΩ hΦ hA k j) hA (f.partialDeriv k)
      (hf_meas k) (hf_ae k)
  filter_upwards [hsum_ae, hterm_ae, hint_ae] with x hsum hterm hint
  rw [partialDeriv_hausdorffW1pOp, hsum]
  simp_rw [hterm]
  rw [← integral_finset_sum_bochner Finset.univ _ (fun k _ ↦ hint k)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Integration by parts for weak partial derivatives of `u : ComplexW1p Ω p` against real-valued
test functions `φ : 𝓓(Ω, ℝ)`. -/
theorem integral_value_mul_lineDeriv_eq_neg_integral_partialDeriv
    {n : ℕ} {Ω : Opens (Euclid n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ComplexW1p Ω p) (φ : 𝓓(Ω, ℝ)) (j : Fin n) :
    ∫ x in (Ω : Set (Euclid n)),
      u.value x * ((lineDeriv ℝ (φ : Euclid n → ℝ) x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) =
    - ∫ x in (Ω : Set (Euclid n)), u.partialDeriv j x * (φ x : ℂ) := by
  let v : Euclid n := EuclideanSpace.single j (1 : ℝ)
  have hre :=
    ((TauCeti.W1p.hasWeakFDerivOn u.re).hasWeakLineDerivOn
      v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have him :=
    ((TauCeti.W1p.hasWeakFDerivOn u.im).hasWeakLineDerivOn
      v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul] at hre him
  have hinner_re : ∀ x : Euclid n,
      (innerSL ℝ (TauCeti.W1p.gradient u.re x)) v = TauCeti.W1p.gradient u.re x j := fun x ↦ by
    simp [v, EuclideanSpace.inner_single_right]
  have hinner_im : ∀ x : Euclid n,
      (innerSL ℝ (TauCeti.W1p.gradient u.im x)) v = TauCeti.W1p.gradient u.im x j := fun x ↦ by
    simp [v, EuclideanSpace.inner_single_right]
  simp_rw [smul_eq_mul, hinner_re] at hre
  simp_rw [smul_eq_mul, hinner_im] at him
  have hlhs_ae : (fun x ↦ u.value x * ((lineDeriv ℝ (φ : Euclid n → ℝ) x v : ℝ) : ℂ)) =ᵐ[
      volume.restrict (Ω : Set (Euclid n))]
      fun x ↦ ((lineDeriv ℝ (φ : Euclid n → ℝ) x v * TauCeti.W1p.value u.re x : ℝ) : ℂ) +
        Complex.I * ((lineDeriv ℝ (φ : Euclid n → ℝ) x v * TauCeti.W1p.value u.im x : ℝ) : ℂ) := by
    filter_upwards [u.value_apply_ae] with x hx
    rw [hx]
    push_cast
    ring
  have hrhs_ae : (fun x ↦ u.partialDeriv j x * (φ x : ℂ)) =ᵐ[
      volume.restrict (Ω : Set (Euclid n))]
      fun x ↦ ((φ x * TauCeti.W1p.gradient u.re x j : ℝ) : ℂ) +
        Complex.I * ((φ x * TauCeti.W1p.gradient u.im x j : ℝ) : ℂ) := by
    filter_upwards [u.partialDeriv_apply_ae j] with x hx
    rw [hx]
    push_cast
    ring
  have hint_re1 : Integrable (fun x ↦ lineDeriv ℝ (φ : Euclid n → ℝ) x v * TauCeti.W1p.value u.re x)
      (volume.restrict (Ω : Set (Euclid n))) := by
    simpa [smul_eq_mul] using
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        (TauCeti.W1p.hasWeakFDerivOn u.re).locallyIntegrableOn φ v).restrict
  have hint_im1 : Integrable (fun x ↦ lineDeriv ℝ (φ : Euclid n → ℝ) x v * TauCeti.W1p.value u.im x)
      (volume.restrict (Ω : Set (Euclid n))) := by
    simpa [smul_eq_mul] using
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        (TauCeti.W1p.hasWeakFDerivOn u.im).locallyIntegrableOn φ v).restrict
  have hint_re2 : Integrable (fun x ↦ φ x * TauCeti.W1p.gradient u.re x j)
      (volume.restrict (Ω : Set (Euclid n))) := by
    have hloc : LocallyIntegrableOn (fun x ↦ TauCeti.W1p.gradient u.re x j)
        (Ω : Set (Euclid n)) volume := by
      simpa [hinner_re] using
        ((TauCeti.W1p.hasWeakFDerivOn u.re).hasWeakLineDerivOn v).locallyIntegrableOn_deriv
    have hK_comp : IsCompact (tsupport (φ : Euclid n → ℝ)) := φ.hasCompactSupport
    have h1 : IntegrableOn (fun x ↦ TauCeti.W1p.gradient u.re x j)
        (tsupport (φ : Euclid n → ℝ)) volume :=
      (hloc.mono_set φ.tsupport_subset).integrableOn_isCompact hK_comp
    have hm : IntegrableOn (fun x ↦ TauCeti.W1p.gradient u.re x j * φ x)
        (tsupport (φ : Euclid n → ℝ)) volume :=
      h1.mul_continuousOn_of_subset φ.contDiff.continuous.continuousOn
        hK_comp.measurableSet hK_comp (Set.Subset.refl _)
    have hsupp : Function.support (fun x ↦ TauCeti.W1p.gradient u.re x j * φ x) ⊆
        tsupport (φ : Euclid n → ℝ) := by
      intro x hx
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      exact subset_tsupport _ hx.2
    have hmul : (fun x ↦ φ x * TauCeti.W1p.gradient u.re x j) =
        fun x ↦ TauCeti.W1p.gradient u.re x j * φ x := funext fun x ↦ mul_comm _ _
    rw [hmul]
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hm).restrict
  have hint_im2 : Integrable (fun x ↦ φ x * TauCeti.W1p.gradient u.im x j)
      (volume.restrict (Ω : Set (Euclid n))) := by
    have hloc : LocallyIntegrableOn (fun x ↦ TauCeti.W1p.gradient u.im x j)
        (Ω : Set (Euclid n)) volume := by
      simpa [hinner_im] using
        ((TauCeti.W1p.hasWeakFDerivOn u.im).hasWeakLineDerivOn v).locallyIntegrableOn_deriv
    have hK_comp : IsCompact (tsupport (φ : Euclid n → ℝ)) := φ.hasCompactSupport
    have h1 : IntegrableOn (fun x ↦ TauCeti.W1p.gradient u.im x j)
        (tsupport (φ : Euclid n → ℝ)) volume :=
      (hloc.mono_set φ.tsupport_subset).integrableOn_isCompact hK_comp
    have hm : IntegrableOn (fun x ↦ TauCeti.W1p.gradient u.im x j * φ x)
        (tsupport (φ : Euclid n → ℝ)) volume :=
      h1.mul_continuousOn_of_subset φ.contDiff.continuous.continuousOn
        hK_comp.measurableSet hK_comp (Set.Subset.refl _)
    have hsupp : Function.support (fun x ↦ TauCeti.W1p.gradient u.im x j * φ x) ⊆
        tsupport (φ : Euclid n → ℝ) := by
      intro x hx
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      exact subset_tsupport _ hx.2
    have hmul : (fun x ↦ φ x * TauCeti.W1p.gradient u.im x j) =
        fun x ↦ TauCeti.W1p.gradient u.im x j * φ x := funext fun x ↦ mul_comm _ _
    rw [hmul]
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hm).restrict
  have hint_re1_c : Integrable (fun x ↦ ((lineDeriv ℝ (φ : Euclid n → ℝ) x v *
      TauCeti.W1p.value u.re x : ℝ) : ℂ)) (volume.restrict (Ω : Set (Euclid n))) := hint_re1.ofReal
  have hint_im1_c : Integrable (fun x ↦ Complex.I * ((lineDeriv ℝ (φ : Euclid n → ℝ) x v *
      TauCeti.W1p.value u.im x : ℝ) : ℂ)) (volume.restrict (Ω : Set (Euclid n))) :=
    hint_im1.ofReal.const_mul Complex.I
  have hint_re2_c : Integrable (fun x ↦ ((φ x * TauCeti.W1p.gradient u.re x j : ℝ) : ℂ))
      (volume.restrict (Ω : Set (Euclid n))) := hint_re2.ofReal
  have hint_im2_c : Integrable (fun x ↦ Complex.I *
      ((φ x * TauCeti.W1p.gradient u.im x j : ℝ) : ℂ))
      (volume.restrict (Ω : Set (Euclid n))) := hint_im2.ofReal.const_mul Complex.I
  have h1 : ∫ x in (Ω : Set (Euclid n)),
      (u.value x * ((lineDeriv ℝ (φ : Euclid n → ℝ) x v : ℝ) : ℂ)) =
      ((∫ x in (Ω : Set (Euclid n)), lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.re x : ℝ) : ℂ) +
      Complex.I * ((∫ x in (Ω : Set (Euclid n)), lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.im x : ℝ) : ℂ) := by
    rw [integral_congr_ae hlhs_ae, integral_add hint_re1_c hint_im1_c]
    change (∫ x in (Ω : Set (Euclid n)), RCLike.ofReal (lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.re x)) +
      (∫ x in (Ω : Set (Euclid n)), Complex.I * RCLike.ofReal (lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.im x)) =
      RCLike.ofReal (∫ x in (Ω : Set (Euclid n)), lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.re x) +
      Complex.I * RCLike.ofReal (∫ x in (Ω : Set (Euclid n)), lineDeriv ℝ (φ : Euclid n → ℝ) x v *
        TauCeti.W1p.value u.im x)
    simp only [integral_const_mul, integral_ofReal]
  have h2 : ∫ x in (Ω : Set (Euclid n)),
      (ComplexW1p.partialDeriv j u x * ((φ x : ℝ) : ℂ)) =
      ((∫ x in (Ω : Set (Euclid n)), φ x * TauCeti.W1p.gradient u.re x j : ℝ) : ℂ) +
      Complex.I * ((∫ x in (Ω : Set (Euclid n)), φ x * TauCeti.W1p.gradient u.im x j : ℝ) : ℂ) := by
    rw [integral_congr_ae hrhs_ae, integral_add hint_re2_c hint_im2_c]
    change (∫ x in (Ω : Set (Euclid n)), RCLike.ofReal (φ x * TauCeti.W1p.gradient u.re x j)) +
      (∫ x in (Ω : Set (Euclid n)), Complex.I * RCLike.ofReal (φ x *
        TauCeti.W1p.gradient u.im x j)) =
      RCLike.ofReal (∫ x in (Ω : Set (Euclid n)), φ x * TauCeti.W1p.gradient u.re x j) +
      Complex.I * RCLike.ofReal (∫ x in (Ω : Set (Euclid n)), φ x *
        TauCeti.W1p.gradient u.im x j)
    simp only [integral_const_mul, integral_ofReal]
  rw [h1, h2, hre, him]
  push_cast
  ring

/-- **Distributional partial derivative identity**: for every test function `φ : 𝓓(Ω, ℝ)` and
`j : Fin n`, pairing `(ℋ_{μ, Φ, A} f)` with `∂φ/∂x_j` equals minus the pairing of the
partial-derivative chain-rule identity against `φ`. -/
theorem distributional_partialDeriv_hausdorffW1pOp {n : ℕ} {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n, f_partial_rep k =ᵐ[volume.restrict (Ω : Set (Euclid n))]
      f.partialDeriv k)
    (φ : 𝓓(Ω, ℝ)) (j : Fin n) :
    ∫ x in (Ω : Set (Euclid n)),
      (hausdorffW1pOp hΩ p hp_top hΦ hA f).value x *
        ((lineDeriv ℝ (φ : Euclid n → ℝ) x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) =
    - ∫ x in (Ω : Set (Euclid n)),
      (∫ u, Φ u * ∑ k : Fin n,
        f_partial_rep k (extendAffineIsometry hΩ (A u) x) *
          ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ) ∂μ) * (φ x : ℂ) := by
  rw [integral_value_mul_lineDeriv_eq_neg_integral_partialDeriv]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [partialDeriv_hausdorffW1pOp_ae hΩ p hp_top hΦ hA f hf_meas hf_ae] with x hx
  rw [hx j]

/-- **Corrected gradient formula for `ℋ_{μ, Φ, A} f`**: for Lebesgue-a.e. `x ∈ Ω`, the weak
gradient coordinates `(∂_j ℋ_{μ, Φ, A} f)(x)` equal `∫ u, Φ(u) ((dA(u))ᵀ (∇f)(A(u)(x)))_j dμ(u)`
(retaining the transpose Jacobian factors `∂a_k(u)/∂x_j` omitted in the unnumbered gradient
display of Theorem 5(ii)). -/
theorem gradient_hausdorffW1pOp_ae {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : ComplexW1p Ω p)
    {f_partial_rep : Fin n → Euclid n → ℂ}
    (hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
    (hf_ae : ∀ k : Fin n, f_partial_rep k =ᵐ[volume.restrict (Ω : Set (Euclid n))]
      f.partialDeriv k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      (fun j : Fin n ↦ (hausdorffW1pOp hΩ p hp_top hΦ hA f).partialDeriv j x) =
        fun j : Fin n ↦ ∫ u, Φ u * ∑ k : Fin n,
          f_partial_rep k (extendAffineIsometry hΩ (A u) x) *
            ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ) ∂μ := by
  filter_upwards [partialDeriv_hausdorffW1pOp_ae hΩ p hp_top hΦ hA f hf_meas hf_ae] with x hx
  funext j
  exact hx j

/-- **Theorem 5(i)**: for `1 < p < ∞`, a `W^{1,p}`-extension domain `Ω ⊆ ℝⁿ`,
a measurable family `(A(u))_{u ∈ T} ⊆ Iso(Ω)`, and `Φ ∈ L¹(μ)`, the Hausdorff-type operator
`ℋ_{μ, Φ, A}` is bounded on `ComplexW1p Ω p` and there exists `c > 0` such that
`‖ℋ_{μ, Φ, A}‖ ≤ c * ‖Φ‖_{L¹(μ)}`. -/
theorem theorem_2_4_i {n : ℕ}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hp1 : 1 < p) (hp_top : p ≠ ∞)
    (_hExt : IsW1pExtensionDomain Ω p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {T : Type*} [MeasurableSpace T] {μ : Measure T}
        {Φ : T → ℂ} (hΦ : Integrable Φ μ)
        {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A),
        ‖hausdorffW1pOp hΩ p hp_top hΦ hA‖ ≤ c * ∫ u, ‖Φ u‖ ∂μ :=
  ⟨(n + 1 : ℝ), by positivity,
    fun {_} _ {_} {_} hΦ {_} hA ↦ norm_hausdorffW1pOp_le hΩ p hp_top hΦ hA⟩

/-- **Theorem 5(ii)**: if in addition `|∂a_k(u)/∂x_j| ≤ C` uniformly in
`u ∈ T` and `k, j : Fin n` (`C > 0`), then `ℋ_{μ, Φ, A}` is bounded on `W^{1,1}(Ω)` with
`‖ℋ_{μ, Φ, A}‖ ≤ (C * n + 1) * ‖Φ‖_{L¹(μ)}`, and for every `1 ≤ p < ∞` and `f ∈ W^{1,p}(Ω)`, the
weak partial derivatives satisfy the partial-derivative chain-rule identity. -/
theorem theorem_2_4_ii {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (u : T) (k j : Fin n), |domainIsoJacobianEntry hΩ (A u) k j| ≤ C) :
    ‖hausdorffW1pOp hΩ 1 ENNReal.one_ne_top hΦ hA‖ ≤ (C * n + 1) * ∫ u, ‖Φ u‖ ∂μ ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (f : ComplexW1p Ω p)
        {f_partial_rep : Fin n → Euclid n → ℂ}
        (_hf_meas : ∀ k : Fin n, Measurable (f_partial_rep k))
        (_hf_ae : ∀ k : Fin n, f_partial_rep k =ᵐ[volume.restrict (Ω : Set (Euclid n))]
          f.partialDeriv k),
        ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), ∀ j : Fin n,
          (hausdorffW1pOp hΩ p hp_top hΦ hA f).partialDeriv j x =
            ∫ u, Φ u * ∑ k : Fin n,
              f_partial_rep k (extendAffineIsometry hΩ (A u) x) *
                ((domainIsoJacobianEntry hΩ (A u) k j : ℝ) : ℂ) ∂μ := by
  refine ⟨norm_hausdorffW1pOp_le_of_jacobian_bound hΩ 1 ENNReal.one_ne_top hΦ hA hC0.le hC, ?_⟩
  intro p _ hp_top f f_partial_rep hf_meas hf_ae
  exact partialDeriv_hausdorffW1pOp_ae hΩ p hp_top hΦ hA f hf_meas hf_ae

end PartialDerivAndMain

end Papers.arxiv_2406_10668
