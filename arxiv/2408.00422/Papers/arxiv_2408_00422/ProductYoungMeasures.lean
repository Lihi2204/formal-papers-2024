module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.YoungMeasures

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Narrow Convergence of Product Young Measures

This module proves that narrow convergence of Young measures passes to product Young measures
(`prodYoungMeasure`), corresponding to `\label{lem: narrow convergence of products}` in
Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in the Large-Graph Limit*,
`arXiv:2408.00422v2`).

## Main declarations

- `Papers.arxiv_2408_00422.exists_tensorBCF_near_clamped`: Stone--Weierstrass uniform
  approximation of any `f : ℝ × ℝ →ᵇ ℝ` on `[-R, R]^2` by finite sums of tensor products of
  bounded continuous functions.
- `Papers.arxiv_2408_00422.tendstoNarrowly_prod`: narrow convergence of `(ν₁ n, ν₂ n)` to
  `(η₁, η₂)` over a finite measure `μ` implies narrow convergence of
  `prodYoungMeasure (ν₁ n) (ν₂ n)` to `prodYoungMeasure η₁ η₂` over `μ.prod μ`.
- `Papers.arxiv_2408_00422.tendstoNarrowly_prod_self`: self-product specialization
  `ν n ⊗ ν n → η ⊗ η`.
- `Papers.arxiv_2408_00422.tendstoNarrowly_prod_of_isBoundedYoungMeasure`: bounded Young measure
  specialization in `BoundedYoungMeasure`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Section 4.4, Lemma `\label{lem: narrow convergence of products}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

section StoneWeierstrass

private noncomputable def tensorSubalgebra : Subalgebra ℝ C(ℝ × ℝ, ℝ) where
  carrier := {g | ∃ (m : ℕ) (a b : Fin m → ℝ →ᵇ ℝ),
    ∀ p : ℝ × ℝ, g p = ∑ i : Fin m, a i p.1 * b i p.2}
  mul_mem' := by
    rintro g₁ g₂ ⟨m₁, a₁, b₁, hg₁⟩ ⟨m₂, a₂, b₂, hg₂⟩
    let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
    refine ⟨m₁ * m₂, fun r ↦ a₁ (e.symm r).1 * a₂ (e.symm r).2,
      fun r ↦ b₁ (e.symm r).1 * b₂ (e.symm r).2, fun p ↦ ?_⟩
    rw [ContinuousMap.mul_apply, hg₁ p, hg₂ p, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [FunLike.coe_mul, Pi.mul_apply]
    ring
  add_mem' := by
    rintro g₁ g₂ ⟨m₁, a₁, b₁, hg₁⟩ ⟨m₂, a₂, b₂, hg₂⟩
    refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun p ↦ ?_⟩
    rw [ContinuousMap.add_apply, hg₁ p, hg₂ p, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨1, fun _ ↦ BoundedContinuousFunction.const ℝ r,
    fun _ ↦ BoundedContinuousFunction.const ℝ 1, fun p ↦ by simp⟩

private lemma tensorSubalgebra_separatesPoints : tensorSubalgebra.SeparatesPoints := by
  intro p₁ p₂ hp
  let R : ℝ := max |p₁.1| (max |p₂.1| (max |p₁.2| |p₂.2|))
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  let c : ℝ →ᵇ ℝ := clampToBCF hR continuous_id
  have hc_mem : ∀ {t : ℝ}, |t| ≤ R → c t = t := fun ht ↦
    clampToBCF_eq_of_mem_Icc hR continuous_id (abs_le.mp ht)
  by_cases h1 : p₁.1 = p₂.1
  · have h2 : p₁.2 ≠ p₂.2 := fun hc ↦ hp (Prod.ext h1 hc)
    let g : C(ℝ × ℝ, ℝ) := ⟨fun p ↦ (1 : ℝ) * c p.2,
      continuous_const.mul (c.continuous.comp continuous_snd)⟩
    refine ⟨g, ⟨g, ⟨1, fun _ ↦ BoundedContinuousFunction.const ℝ 1, fun _ ↦ c,
      fun p ↦ by simp [g]⟩, rfl⟩, ?_⟩
    change (1 : ℝ) * c p₁.2 ≠ (1 : ℝ) * c p₂.2
    rw [one_mul, one_mul, hc_mem ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
      hc_mem ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))]
    exact h2
  · let g : C(ℝ × ℝ, ℝ) := ⟨fun p ↦ c p.1 * (1 : ℝ),
      (c.continuous.comp continuous_fst).mul continuous_const⟩
    refine ⟨g, ⟨g, ⟨1, fun _ ↦ c, fun _ ↦ BoundedContinuousFunction.const ℝ 1,
      fun p ↦ by simp [g]⟩, rfl⟩, ?_⟩
    change c p₁.1 * (1 : ℝ) ≠ c p₂.1 * (1 : ℝ)
    rw [mul_one, mul_one, hc_mem (le_max_left _ _),
      hc_mem ((le_max_left _ _).trans (le_max_right _ _))]
    exact h1

/-- Uniform approximation on `[-R, R] × [-R, R]` of any bounded continuous function
`f : ℝ × ℝ →ᵇ ℝ` by a finite sum `∑ i, a i s * b i t` of products of `ℝ →ᵇ ℝ` functions. -/
theorem exists_tensorBCF_near_clamped {R : ℝ} (_hR : 0 ≤ R) (f : ℝ × ℝ →ᵇ ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (m : ℕ) (a b : Fin m → ℝ →ᵇ ℝ),
      ∀ s t : ℝ, s ∈ Set.Icc (-R) R → t ∈ Set.Icc (-R) R →
        |∑ i : Fin m, a i s * b i t - f (s, t)| < δ := by
  obtain ⟨g, hg_mem, hg_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      tensorSubalgebra_separatesPoints f.toContinuousMap (isCompact_Icc.prod isCompact_Icc) hδ
  rcases hg_mem with ⟨m, a, b, hg⟩
  refine ⟨m, a, b, fun s t hs ht ↦ ?_⟩
  have hmem : (s, t) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := ⟨hs, ht⟩
  have h0 : ‖g (s, t) - f (s, t)‖ < δ := hg_near (s, t) hmem
  rw [Real.norm_eq_abs, hg (s, t)] at h0
  exact h0

end StoneWeierstrass

section ProductNarrowConvergence

private lemma tendsto_fin_sum' : ∀ {k : ℕ} {f : Fin k → ℕ → ℝ} {a : Fin k → ℝ},
    (∀ i, Tendsto (f i) atTop (𝓝 (a i))) →
    Tendsto (fun n ↦ ∑ i : Fin k, f i n) atTop (𝓝 (∑ i : Fin k, a i))
  | 0, _, _, _ => by simp
  | _ + 1, f, a, h => by
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (tendsto_fin_sum' fun i ↦ h i.succ)

private lemma continuous_fin_sum : ∀ {k : ℕ} {f : Fin k → ℝ × ℝ → ℝ},
    (∀ i, Continuous (f i)) → Continuous (fun q : ℝ × ℝ ↦ ∑ i : Fin k, f i q)
  | 0, _, _ => by simp [continuous_const]
  | _ + 1, f, h => by
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (continuous_fin_sum fun i ↦ h i.succ)

private lemma integrable_youngPairing_mul_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {σ : α → Measure ℝ} (hσ : IsYoungMeasure σ)
    (φ : ℝ →ᵇ ℝ) {S : Set α} (hS : MeasurableSet S) :
    Integrable (fun x ↦ youngPairing (σ x) φ * S.indicator (fun _ ↦ (1 : ℝ)) x) μ := by
  refine Integrable.of_bound
    (((hσ.stronglyMeasurable_youngPairing φ.continuous.stronglyMeasurable).aestronglyMeasurable).mul
      (measurable_one.indicator hS).aestronglyMeasurable)
    ‖φ‖ (.of_forall fun x ↦ ?_)
  have := hσ.isProbabilityMeasure x
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_youngPairing_boundedContinuousFunction_le (σ x) φ
  have h2 : |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  calc |youngPairing (σ x) φ| * |S.indicator (fun _ ↦ (1 : ℝ)) x|
      ≤ ‖φ‖ * 1 := by gcongr
    _ = ‖φ‖ := mul_one _

private lemma integral_prod_tensorBCF_rect {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {σ₁ σ₂ : α → Measure ℝ}
    (hσ₁ : IsYoungMeasure σ₁) (hσ₂ : IsYoungMeasure σ₂) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {m : ℕ} (a b : Fin m → ℝ →ᵇ ℝ) :
    ∫ p, (∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂(prodYoungMeasure σ₁ σ₂ p)) *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) =
      ∑ i : Fin m, (∫ x, youngPairing (σ₁ x) (a i) * A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) *
        (∫ y, youngPairing (σ₂ y) (b i) * B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) := by
  have hinner : ∀ p : α × α,
      ∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂(prodYoungMeasure σ₁ σ₂ p) =
        ∑ i : Fin m, youngPairing (σ₁ p.1) (a i) * youngPairing (σ₂ p.2) (b i) := fun p ↦ by
    have := hσ₁.isProbabilityMeasure p.1
    have := hσ₂.isProbabilityMeasure p.2
    rw [prodYoungMeasure_apply]
    have hi : ∀ i : Fin m, Integrable (fun q : ℝ × ℝ ↦ a i q.1 * b i q.2)
        ((σ₁ p.1).prod (σ₂ p.2)) := fun i ↦ by
      refine Integrable.of_bound
        (((a i).continuous.comp continuous_fst).mul
          ((b i).continuous.comp continuous_snd)).aestronglyMeasurable
        (‖a i‖ * ‖b i‖) (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((a i).norm_coe_le_norm q.1) ((b i).norm_coe_le_norm q.2)
        (abs_nonneg _) (norm_nonneg _)
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [youngPairing_apply, youngPairing_apply, integral_prod_mul]
  have heq : (fun p : α × α ↦
        (∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂(prodYoungMeasure σ₁ σ₂ p)) *
          (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2)) =
      fun p ↦ ∑ i : Fin m,
        (youngPairing (σ₁ p.1) (a i) * A.indicator (fun _ ↦ (1 : ℝ)) p.1) *
          (youngPairing (σ₂ p.2) (b i) * B.indicator (fun _ ↦ (1 : ℝ)) p.2) := by
    ext p
    rw [hinner p, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_prod_mul
      (fun x ↦ youngPairing (σ₁ x) (a i) * A.indicator (fun _ ↦ (1 : ℝ)) x)
      (fun y ↦ youngPairing (σ₂ y) (b i) * B.indicator (fun _ ↦ (1 : ℝ)) y)
  · have hi1 := integrable_youngPairing_mul_indicator (μ := μ) hσ₁ (a i) hA
    have hi2 := integrable_youngPairing_mul_indicator (μ := μ) hσ₂ (b i) hB
    exact Integrable.op_fst_snd continuous_mul
      ⟨1, fun x y ↦ by rw [one_mul]; exact norm_mul_le x y⟩ hi1 hi2

private lemma integrable_one_sub_plateauBCF_youngPairing {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {σ : α → Measure ℝ} (hσ : IsYoungMeasure σ) (K : ℝ) :
    Integrable (fun x ↦ 1 - youngPairing (σ x) (plateauBCF K)) μ := by
  refine Integrable.of_bound
    (aestronglyMeasurable_const.sub
      (hσ.stronglyMeasurable_youngPairing
        (plateauBCF K).continuous.stronglyMeasurable).aestronglyMeasurable)
    2 (.of_forall fun x ↦ ?_)
  have := hσ.isProbabilityMeasure x
  have hle : |youngPairing (σ x) (plateauBCF K)| ≤ 1 :=
    (abs_youngPairing_boundedContinuousFunction_le (σ x) _).trans
      ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
        exact plateauBCF_le_one _ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [abs_le.mp hle]

private lemma integral_prod_one_sub_plateauBCF {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {σ₁ σ₂ : α → Measure ℝ}
    (hσ₁ : IsYoungMeasure σ₁) (hσ₂ : IsYoungMeasure σ₂) (K : ℝ)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ p, (1 - youngPairing (σ₁ p.1) (plateauBCF K) +
          (1 - youngPairing (σ₂ p.2) (plateauBCF K))) *
        |A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2| ∂(μ.prod μ) ≤
      μ.real univ * ∫ x, (1 - youngPairing (σ₁ x) (plateauBCF K)) ∂μ +
        μ.real univ * ∫ y, (1 - youngPairing (σ₂ y) (plateauBCF K)) ∂μ := by
  let g₁ : α → ℝ := fun x ↦ 1 - youngPairing (σ₁ x) (plateauBCF K)
  let g₂ : α → ℝ := fun y ↦ 1 - youngPairing (σ₂ y) (plateauBCF K)
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := zero_le_one_sub_youngPairing_plateauBCF hσ₁ K
  have hg₂_nn : ∀ y, 0 ≤ g₂ y := zero_le_one_sub_youngPairing_plateauBCF hσ₂ K
  have hg₁_int : Integrable g₁ μ := integrable_one_sub_plateauBCF_youngPairing hσ₁ K
  have hg₂_int : Integrable g₂ μ := integrable_one_sub_plateauBCF_youngPairing hσ₂ K
  have hind_le : ∀ p : α × α,
      |A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2| ≤ 1 := fun p ↦ by
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [h1, h2]
  have hsm_ind : AEStronglyMeasurable
      (fun p : α × α ↦ |A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2|)
      (μ.prod μ) :=
    continuous_abs.comp_aestronglyMeasurable
      (((measurable_one.indicator hA).comp measurable_fst).mul
        ((measurable_one.indicator hB).comp measurable_snd)).aestronglyMeasurable
  have h1_int : Integrable (fun p : α × α ↦ g₁ p.1) (μ.prod μ) := hg₁_int.comp_fst μ
  have h2_int : Integrable (fun p : α × α ↦ g₂ p.2) (μ.prod μ) := hg₂_int.comp_snd μ
  have hlhs_int : Integrable (fun p : α × α ↦ (g₁ p.1 + g₂ p.2) *
      |A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2|) (μ.prod μ) := by
    refine Integrable.mono' (h1_int.add h2_int)
      ((h1_int.add h2_int).aestronglyMeasurable.mul hsm_ind) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (add_nonneg (hg₁_nn p.1) (hg₂_nn p.2))]
    exact mul_le_of_le_one_right (add_nonneg (hg₁_nn p.1) (hg₂_nn p.2)) (hind_le p)
  calc ∫ p, (g₁ p.1 + g₂ p.2) *
          |A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2| ∂(μ.prod μ)
      ≤ ∫ p, (g₁ p.1 + g₂ p.2) ∂(μ.prod μ) :=
        integral_mono hlhs_int (h1_int.add h2_int) fun p ↦
          mul_le_of_le_one_right (add_nonneg (hg₁_nn p.1) (hg₂_nn p.2)) (hind_le p)
    _ = (∫ p, g₁ p.1 ∂(μ.prod μ)) + ∫ p, g₂ p.2 ∂(μ.prod μ) := integral_add h1_int h2_int
    _ = μ.real univ * ∫ x, g₁ x ∂μ + μ.real univ * ∫ y, g₂ y ∂μ := by
        rw [integral_fun_fst, integral_fun_snd, smul_eq_mul, smul_eq_mul]

private lemma prod_tail_approx_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {σ₁ σ₂ : α → Measure ℝ}
    (hσ₁ : IsYoungMeasure σ₁) (hσ₂ : IsYoungMeasure σ₂) (f : ℝ × ℝ →ᵇ ℝ) (K : ℕ)
    {m : ℕ} {a b : Fin m → ℝ →ᵇ ℝ} {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ s t : ℝ, s ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      |∑ i : Fin m, a i s * b i t - f (s, t)| < δ)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |∫ p, youngPairing (prodYoungMeasure σ₁ σ₂ p) f *
          (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) -
        ∫ p, (∫ q, (∑ i : Fin m, (a i * plateauBCF (K : ℝ)) q.1 *
            (b i * plateauBCF (K : ℝ)) q.2) ∂(prodYoungMeasure σ₁ σ₂ p)) *
          (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2)
          ∂(μ.prod μ)| ≤
      (μ.real univ) ^ 2 * δ + ‖f‖ * (μ.real univ *
        ∫ x, (1 - youngPairing (σ₁ x) (plateauBCF (K : ℝ))) ∂μ +
        μ.real univ * ∫ y, (1 - youngPairing (σ₂ y) (plateauBCF (K : ℝ))) ∂μ) := by
  have hprod := IsYoungMeasure.prod hσ₁ hσ₂
  let Ptilde : ℝ × ℝ → ℝ := fun q ↦
    ∑ i : Fin m, (a i * plateauBCF (K : ℝ)) q.1 * (b i * plateauBCF (K : ℝ)) q.2
  have hPtilde_cont : Continuous Ptilde :=
    continuous_fin_sum fun i ↦
      ((a i * plateauBCF (K : ℝ)).continuous.comp continuous_fst).mul
        ((b i * plateauBCF (K : ℝ)).continuous.comp continuous_snd)
  let Bnd : ℝ := ∑ i : Fin m, ‖a i * plateauBCF (K : ℝ)‖ * ‖b i * plateauBCF (K : ℝ)‖
  have hPtilde_bdd : ∀ q : ℝ × ℝ, |Ptilde q| ≤ Bnd := fun q ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((a i * plateauBCF (K : ℝ)).norm_coe_le_norm q.1)
      ((b i * plateauBCF (K : ℝ)).norm_coe_le_norm q.2) (abs_nonneg _) (norm_nonneg _)
  have hPt_int : ∀ p, Integrable Ptilde (prodYoungMeasure σ₁ σ₂ p) := fun p ↦ by
    have := hprod.isProbabilityMeasure p
    exact Integrable.of_bound hPtilde_cont.aestronglyMeasurable Bnd
      (.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hPtilde_bdd q)
  have h_ptwise : ∀ q : ℝ × ℝ,
      |f q - Ptilde q| ≤ δ + ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) +
        (1 - plateauBCF (K : ℝ) q.2)) := fun q ↦ by
    have hPeq : Ptilde q = (∑ i : Fin m, a i q.1 * b i q.2) *
        (plateauBCF (K : ℝ) q.1 * plateauBCF (K : ℝ) q.2) := by
      simp only [Ptilde, FunLike.coe_mul, Pi.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    set χ₁ := plateauBCF (K : ℝ) q.1
    set χ₂ := plateauBCF (K : ℝ) q.2
    have hχ₁_nn : 0 ≤ χ₁ := plateauBCF_nonneg _ _
    have hχ₁_le : χ₁ ≤ 1 := plateauBCF_le_one _ _
    have hχ₂_nn : 0 ≤ χ₂ := plateauBCF_nonneg _ _
    have hχ₂_le : χ₂ ≤ 1 := plateauBCF_le_one _ _
    have hχ_nn : 0 ≤ χ₁ * χ₂ := mul_nonneg hχ₁_nn hχ₂_nn
    have hχ_le : χ₁ * χ₂ ≤ 1 := (mul_le_mul hχ₁_le hχ₂_le hχ₂_nn zero_le_one).trans_eq (mul_one 1)
    have h1mχ : 1 - χ₁ * χ₂ ≤ (1 - χ₁) + (1 - χ₂) := by nlinarith
    have h1nn : 0 ≤ 1 - χ₁ * χ₂ := by linarith
    have hfirst : |(f q - ∑ i : Fin m, a i q.1 * b i q.2) * (χ₁ * χ₂)| ≤ δ := by
      by_cases hq1 : (K : ℝ) + 1 ≤ |q.1|
      · have h0 : χ₁ = 0 := plateauBCF_eq_zero_of_abs_ge hq1
        simpa [h0] using hδ.le
      · by_cases hq2 : (K : ℝ) + 1 ≤ |q.2|
        · have h0 : χ₂ = 0 := plateauBCF_eq_zero_of_abs_ge hq2
          simpa [h0] using hδ.le
        · push Not at hq1 hq2
          have hnear := happrox q.1 q.2 (abs_le.mp hq1.le) (abs_le.mp hq2.le)
          rw [abs_sub_comm] at hnear
          rw [abs_mul, abs_of_nonneg hχ_nn]
          exact (mul_le_of_le_one_right (abs_nonneg _) hχ_le).trans hnear.le
    have hdecomp : f q - Ptilde q =
        (f q - ∑ i : Fin m, a i q.1 * b i q.2) * (χ₁ * χ₂) + f q * (1 - χ₁ * χ₂) := by
      rw [hPeq]; ring
    have hsecond : |f q * (1 - χ₁ * χ₂)| ≤ ‖f‖ * ((1 - χ₁) + (1 - χ₂)) := by
      have hfq : |f q| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q
      rw [abs_mul, abs_of_nonneg h1nn]
      exact mul_le_mul hfq h1mχ h1nn (norm_nonneg f)
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  have h_fiber : ∀ p : α × α,
      |youngPairing (prodYoungMeasure σ₁ σ₂ p) f - ∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)| ≤
        δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
          (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)))) := fun p ↦ by
    have := hprod.isProbabilityMeasure p
    have := hσ₁.isProbabilityMeasure p.1
    have := hσ₂.isProbabilityMeasure p.2
    rw [youngPairing_apply, ← integral_sub (f.integrable _) (hPt_int p)]
    refine abs_integral_le_integral_abs.trans ?_
    have hp1_int : Integrable (fun q : ℝ × ℝ ↦ 1 - plateauBCF (K : ℝ) q.1)
        (prodYoungMeasure σ₁ σ₂ p) := by
      refine Integrable.of_bound
        (aestronglyMeasurable_const.sub
          ((plateauBCF (K : ℝ)).continuous.comp continuous_fst).aestronglyMeasurable)
        2 (.of_forall fun q ↦ ?_)
      have h0 : 0 ≤ plateauBCF (K : ℝ) q.1 := plateauBCF_nonneg _ _
      have h1 : plateauBCF (K : ℝ) q.1 ≤ 1 := plateauBCF_le_one _ _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hp2_int : Integrable (fun q : ℝ × ℝ ↦ 1 - plateauBCF (K : ℝ) q.2)
        (prodYoungMeasure σ₁ σ₂ p) := by
      refine Integrable.of_bound
        (aestronglyMeasurable_const.sub
          ((plateauBCF (K : ℝ)).continuous.comp continuous_snd).aestronglyMeasurable)
        2 (.of_forall fun q ↦ ?_)
      have h0 : 0 ≤ plateauBCF (K : ℝ) q.2 := plateauBCF_nonneg _ _
      have h1 : plateauBCF (K : ℝ) q.2 ≤ 1 := plateauBCF_le_one _ _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hrhs_int : Integrable (fun q : ℝ × ℝ ↦
        δ + ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2)))
        (prodYoungMeasure σ₁ σ₂ p) :=
      (integrable_const δ).add ((hp1_int.add hp2_int).const_mul ‖f‖)
    have hmono := integral_mono ((f.integrable _).sub (hPt_int p)).abs hrhs_int h_ptwise
    refine hmono.trans_eq ?_
    have hsum : ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1 + (1 - plateauBCF (K : ℝ) q.2))
        ∂(prodYoungMeasure σ₁ σ₂ p) =
        (∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1) ∂(prodYoungMeasure σ₁ σ₂ p)) +
          ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.2) ∂(prodYoungMeasure σ₁ σ₂ p) :=
      integral_add hp1_int hp2_int
    have hconst_mul : ∫ q : ℝ × ℝ,
          ‖f‖ * (1 - plateauBCF (K : ℝ) q.1 + (1 - plateauBCF (K : ℝ) q.2))
          ∂(prodYoungMeasure σ₁ σ₂ p) =
        ‖f‖ * ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1 + (1 - plateauBCF (K : ℝ) q.2))
          ∂(prodYoungMeasure σ₁ σ₂ p) :=
      integral_const_mul _ _
    have houter : ∫ q : ℝ × ℝ,
          (δ + ‖f‖ * (1 - plateauBCF (K : ℝ) q.1 + (1 - plateauBCF (K : ℝ) q.2)))
          ∂(prodYoungMeasure σ₁ σ₂ p) =
        (∫ _ : ℝ × ℝ, δ ∂(prodYoungMeasure σ₁ σ₂ p)) +
          ∫ q : ℝ × ℝ, ‖f‖ * (1 - plateauBCF (K : ℝ) q.1 + (1 - plateauBCF (K : ℝ) q.2))
            ∂(prodYoungMeasure σ₁ σ₂ p) :=
      integral_add (integrable_const δ) ((hp1_int.add hp2_int).const_mul ‖f‖)
    rw [houter, hconst_mul, hsum, integral_const, smul_eq_mul, probReal_univ, one_mul,
      prodYoungMeasure_apply]
    have hq1 : ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1) ∂((σ₁ p.1).prod (σ₂ p.2)) =
        1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ)) := by
      let φ : ℝ → ℝ := fun t ↦ 1 - plateauBCF (K : ℝ) t
      have hfst : ∫ q : ℝ × ℝ, φ q.1 ∂((σ₁ p.1).prod (σ₂ p.2)) =
          (σ₂ p.2).real univ • ∫ t, φ t ∂(σ₁ p.1) :=
        integral_fun_fst φ
      change ∫ q : ℝ × ℝ, φ q.1 ∂((σ₁ p.1).prod (σ₂ p.2)) = _
      rw [hfst, smul_eq_mul, probReal_univ, one_mul]
      rw [integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
    have hq2 : ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.2) ∂((σ₁ p.1).prod (σ₂ p.2)) =
        1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)) := by
      let φ : ℝ → ℝ := fun t ↦ 1 - plateauBCF (K : ℝ) t
      have hsnd : ∫ q : ℝ × ℝ, φ q.2 ∂((σ₁ p.1).prod (σ₂ p.2)) =
          (σ₁ p.1).real univ • ∫ t, φ t ∂(σ₂ p.2) :=
        integral_fun_snd φ
      change ∫ q : ℝ × ℝ, φ q.2 ∂((σ₁ p.1).prod (σ₂ p.2)) = _
      rw [hsnd, smul_eq_mul, probReal_univ, one_mul]
      rw [integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
    rw [hq1, hq2]
  let rectInd : α × α → ℝ := fun p ↦
    A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hrectInd_le : ∀ p, |rectInd p| ≤ 1 := fun p ↦ by
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [rectInd, h1, h2]
  have hrectInd_meas : Measurable rectInd :=
    ((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hB).comp measurable_snd)
  have hf_int : Integrable (fun p : α × α ↦
      youngPairing (prodYoungMeasure σ₁ σ₂ p) f * rectInd p) (μ.prod μ) := by
    refine Integrable.of_bound
      ((hprod.stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable.mul
        hrectInd_meas.aestronglyMeasurable) ‖f‖ (.of_forall fun p ↦ ?_)
    have := hprod.isProbabilityMeasure p
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hrectInd_le p)).trans
      (abs_youngPairing_boundedContinuousFunction_le _ f)
  have hPt_outer_int : Integrable (fun p : α × α ↦
      (∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)) * rectInd p) (μ.prod μ) := by
    let PtildeBCF : ℝ × ℝ →ᵇ ℝ :=
      ∑ i : Fin m, (BoundedContinuousFunction.compContinuous (a i * plateauBCF (K : ℝ))
          ⟨Prod.fst, continuous_fst⟩) *
        (BoundedContinuousFunction.compContinuous (b i * plateauBCF (K : ℝ))
          ⟨Prod.snd, continuous_snd⟩)
    have hPeq : (fun p : α × α ↦ (∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)) * rectInd p) =
        fun p ↦ youngPairing (prodYoungMeasure σ₁ σ₂ p) PtildeBCF * rectInd p := by
      ext p
      congr 1
      rw [youngPairing_apply]
      congr 1
      ext q
      simp [Ptilde, PtildeBCF]
    rw [hPeq]
    refine Integrable.of_bound
      ((hprod.stronglyMeasurable_youngPairing
          PtildeBCF.continuous.stronglyMeasurable).aestronglyMeasurable.mul
        hrectInd_meas.aestronglyMeasurable) ‖PtildeBCF‖ (.of_forall fun p ↦ ?_)
    have := hprod.isProbabilityMeasure p
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hrectInd_le p)).trans
      (abs_youngPairing_boundedContinuousFunction_le _ PtildeBCF)
  have hg₁_int : Integrable (fun p : α × α ↦ 1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ)))
      (μ.prod μ) := (integrable_one_sub_plateauBCF_youngPairing hσ₁ (K : ℝ)).comp_fst μ
  have hg₂_int : Integrable (fun p : α × α ↦ 1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)))
      (μ.prod μ) := (integrable_one_sub_plateauBCF_youngPairing hσ₂ (K : ℝ)).comp_snd μ
  have h_bound_int : Integrable (fun p : α × α ↦
      (δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
        (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ))))) * |rectInd p|) (μ.prod μ) := by
    have hbase : Integrable (fun p : α × α ↦
        δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
          (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ))))) (μ.prod μ) :=
      (integrable_const δ).add ((hg₁_int.add hg₂_int).const_mul ‖f‖)
    refine Integrable.mono' hbase (hbase.aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hrectInd_meas.aestronglyMeasurable))
      (.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
        (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)))) :=
      add_nonneg hδ.le (mul_nonneg (norm_nonneg f) (add_nonneg
        (zero_le_one_sub_youngPairing_plateauBCF hσ₁ (K : ℝ) p.1)
        (zero_le_one_sub_youngPairing_plateauBCF hσ₂ (K : ℝ) p.2)))
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (hrectInd_le p)
  rw [← integral_sub hf_int hPt_outer_int]
  refine abs_integral_le_integral_abs.trans ?_
  have hmono_outer : ∫ p, |youngPairing (prodYoungMeasure σ₁ σ₂ p) f * rectInd p -
        (∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)) * rectInd p| ∂(μ.prod μ) ≤
      ∫ p, (δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
        (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ))))) * |rectInd p| ∂(μ.prod μ) := by
    refine integral_mono (hf_int.sub hPt_outer_int).abs h_bound_int fun p ↦ ?_
    have heq : youngPairing (prodYoungMeasure σ₁ σ₂ p) f * rectInd p -
        (∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)) * rectInd p =
        (youngPairing (prodYoungMeasure σ₁ σ₂ p) f -
          ∫ q, Ptilde q ∂(prodYoungMeasure σ₁ σ₂ p)) * rectInd p := by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (h_fiber p) (abs_nonneg _)
  refine hmono_outer.trans ?_
  have hsplit : (fun p : α × α ↦
        (δ + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ))) +
          (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ))))) * |rectInd p|) =
      fun p ↦ δ * |rectInd p| + ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ)) +
        (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)))) * |rectInd p|) := by
    ext p; ring
  have hrect_abs_int : Integrable (fun p : α × α ↦ δ * |rectInd p|) (μ.prod μ) :=
    Integrable.of_bound
      (aestronglyMeasurable_const.mul
        (continuous_abs.comp_aestronglyMeasurable hrectInd_meas.aestronglyMeasurable))
      δ (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ.le, abs_abs]
        exact mul_le_of_le_one_right hδ.le (hrectInd_le p))
  have htail_int : Integrable (fun p : α × α ↦
      ‖f‖ * ((1 - youngPairing (σ₁ p.1) (plateauBCF (K : ℝ)) +
        (1 - youngPairing (σ₂ p.2) (plateauBCF (K : ℝ)))) * |rectInd p|)) (μ.prod μ) := by
    refine Integrable.mono' ((hg₁_int.add hg₂_int).const_mul ‖f‖)
      (aestronglyMeasurable_const.mul
        (((hg₁_int.add hg₂_int).aestronglyMeasurable).mul
          (continuous_abs.comp_aestronglyMeasurable hrectInd_meas.aestronglyMeasurable)))
      (.of_forall fun p ↦ ?_)
    have hnn := add_nonneg (zero_le_one_sub_youngPairing_plateauBCF hσ₁ (K : ℝ) p.1)
      (zero_le_one_sub_youngPairing_plateauBCF hσ₂ (K : ℝ) p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg f),
      abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hnn (hrectInd_le p)) (norm_nonneg f)
  rw [hsplit, integral_add hrect_abs_int htail_int, integral_const_mul, integral_const_mul]
  have hδ_le : δ * ∫ p : α × α, |rectInd p| ∂(μ.prod μ) ≤ (μ.real univ) ^ 2 * δ := by
    have h1 : ∫ p : α × α, |rectInd p| ∂(μ.prod μ) ≤ ∫ _p : α × α, (1 : ℝ) ∂(μ.prod μ) :=
      integral_mono (Integrable.of_bound
        (continuous_abs.comp_aestronglyMeasurable hrectInd_meas.aestronglyMeasurable) 1
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hrectInd_le p))
        (integrable_const 1) hrectInd_le
    have h2 : ∫ _p : α × α, (1 : ℝ) ∂(μ.prod μ) = (μ.real univ) ^ 2 := by
      rw [integral_const, smul_eq_mul, mul_one, ← Set.univ_prod_univ,
        MeasureTheory.measureReal_prod_prod, ← sq]
    rw [h2] at h1
    calc δ * ∫ p, |rectInd p| ∂(μ.prod μ) ≤ δ * (μ.real univ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hδ.le
      _ = (μ.real univ) ^ 2 * δ := mul_comm _ _
  have htail_le := mul_le_mul_of_nonneg_left
    (integral_prod_one_sub_plateauBCF (μ := μ) hσ₁ hσ₂ (K : ℝ) hA hB) (norm_nonneg f)
  exact add_le_add hδ_le htail_le

/-- **Lemma:** if `ν₁ n → η₁` and `ν₂ n → η₂`
narrowly on a finite measure space `(α, μ)`, then the product Young measures
`(x, y) ↦ ν₁ n x ⊗ ν₂ n y` converge narrowly on `(α × α, μ.prod μ)` to
`(x, y) ↦ η₁ x ⊗ η₂ y`. -/
theorem tendstoNarrowly_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ν₁ ν₂ : ℕ → α → Measure ℝ} {η₁ η₂ : α → Measure ℝ}
    (hν₁ : ∀ n, IsYoungMeasure (ν₁ n)) (hν₂ : ∀ n, IsYoungMeasure (ν₂ n))
    (hη₁ : IsYoungMeasure η₁) (hη₂ : IsYoungMeasure η₂)
    (hconv₁ : TendstoNarrowly μ ν₁ η₁) (hconv₂ : TendstoNarrowly μ ν₂ η₂) :
    TendstoNarrowly (μ.prod μ) (fun n ↦ prodYoungMeasure (ν₁ n) (ν₂ n))
      (prodYoungMeasure η₁ η₂) := by
  intro f
  refine tendstoWeakStarLInf_prod_of_rect μ _ _ ‖f‖ (norm_nonneg f)
    (fun n ↦ ((IsYoungMeasure.prod (hν₁ n) (hν₂ n)).stronglyMeasurable_youngPairing
      f.continuous.stronglyMeasurable).aestronglyMeasurable)
    (((IsYoungMeasure.prod hη₁ hη₂).stronglyMeasurable_youngPairing
      f.continuous.stronglyMeasurable).aestronglyMeasurable)
    (fun n ↦ .of_forall fun p ↦ by
      have := (IsYoungMeasure.prod (hν₁ n) (hν₂ n)).isProbabilityMeasure p
      exact abs_youngPairing_boundedContinuousFunction_le _ f)
    (.of_forall fun p ↦ by
      have := (IsYoungMeasure.prod hη₁ hη₂).isProbabilityMeasure p
      exact abs_youngPairing_boundedContinuousFunction_le _ f)
    fun A B hA hB ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ‖f‖ + 1
  let M : ℝ := μ.real univ
  have hC : 0 < C := by positivity
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let η₁_lim := tendsto_integral_one_sub_plateauBCF (μ := μ) hη₁
  let η₂_lim := tendsto_integral_one_sub_plateauBCF (μ := μ) hη₂
  let τ : ℝ := ε / (24 * C * (M + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 η₁_lim τ hτ
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 η₂_lim τ hτ
  let K : ℕ := max K₁ K₂
  have hη₁_tail : ∫ x, (1 - youngPairing (η₁ x) (plateauBCF (K : ℝ))) ∂μ < τ := by
    have hk := hK₁ K (le_max_left K₁ K₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
      zero_le_one_sub_youngPairing_plateauBCF hη₁ (K : ℝ) x)] at hk
  have hη₂_tail : ∫ y, (1 - youngPairing (η₂ y) (plateauBCF (K : ℝ))) ∂μ < τ := by
    have hk := hK₂ K (le_max_right K₁ K₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦
      zero_le_one_sub_youngPairing_plateauBCF hη₂ (K : ℝ) y)] at hk
  have htail_tendsto : ∀ {ν : ℕ → α → Measure ℝ} {η : α → Measure ℝ},
      (∀ n, IsYoungMeasure (ν n)) → IsYoungMeasure η → TendstoNarrowly μ ν η →
      Tendsto (fun n ↦ ∫ x, (1 - youngPairing (ν n x) (plateauBCF (K : ℝ))) ∂μ)
        atTop (𝓝 (∫ x, (1 - youngPairing (η x) (plateauBCF (K : ℝ))) ∂μ)) := by
    intro ν η hν hη hconv
    have heq : ∀ {σ : α → Measure ℝ}, IsYoungMeasure σ →
        ∫ x, (1 - youngPairing (σ x) (plateauBCF (K : ℝ))) ∂μ =
          μ.real univ - ∫ x, youngPairing (σ x) (plateauBCF (K : ℝ)) * 1 ∂μ := fun {σ} hσ ↦ by
      have hint1 : Integrable (fun x ↦ youngPairing (σ x) (plateauBCF (K : ℝ))) μ := by
        refine Integrable.of_bound
          (hσ.stronglyMeasurable_youngPairing
            (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable
          1 (.of_forall fun x ↦ ?_)
        have := hσ.isProbabilityMeasure x
        rw [Real.norm_eq_abs]
        exact (abs_youngPairing_boundedContinuousFunction_le (σ x) _).trans
          ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
            exact plateauBCF_le_one _ _)
      rw [integral_sub (integrable_const 1) hint1, integral_const, smul_eq_mul, mul_one]
      simp_rw [mul_one]
    simp_rw [heq (hν _), heq hη]
    exact tendsto_const_nhds.sub (hconv (plateauBCF (K : ℝ)) (fun _ ↦ 1) (integrable_const 1))
  have hconv_tail₁ := htail_tendsto hν₁ hη₁ hconv₁
  have hconv_tail₂ := htail_tendsto hν₂ hη₂ hconv₂
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hconv_tail₁ τ hτ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hconv_tail₂ τ hτ
  let δ : ℝ := ε / (6 * (M ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, a, b, happrox⟩ :=
    exists_tensorBCF_near_clamped (R := (K : ℝ) + 1) (by positivity) f hδ
  let ã : Fin m → ℝ →ᵇ ℝ := fun i ↦ a i * plateauBCF (K : ℝ)
  let btilde : Fin m → ℝ →ᵇ ℝ := fun i ↦ b i * plateauBCF (K : ℝ)
  have hP_tendsto :
      Tendsto (fun n ↦ ∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2)
          ∂(prodYoungMeasure (ν₁ n) (ν₂ n) p)) *
          (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))
        atTop (𝓝 (∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2)
          ∂(prodYoungMeasure η₁ η₂ p)) *
          (A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))) := by
    simp_rw [integral_prod_tensorBCF_rect (hν₁ _) (hν₂ _) hA hB ã btilde,
      integral_prod_tensorBCF_rect hη₁ hη₂ hA hB ã btilde]
    refine tendsto_fin_sum' fun i ↦ ?_
    have hA_int : Integrable (A.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hA).2 (integrableOn_const (hs := measure_ne_top μ A))
    have hB_int : Integrable (B.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hB).2 (integrableOn_const (hs := measure_ne_top μ B))
    exact (hconv₁ (ã i) _ hA_int).mul (hconv₂ (btilde i) _ hB_int)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hP_tendsto (ε / 3) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hν₁_tail : ∫ x, (1 - youngPairing (ν₁ n x) (plateauBCF (K : ℝ))) ∂μ < 2 * τ := by
    have hdist := hN₁ n hn₁
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_lt_iff.mp hdist]
  have hν₂_tail : ∫ y, (1 - youngPairing (ν₂ n y) (plateauBCF (K : ℝ))) ∂μ < 2 * τ := by
    have hdist := hN₂ n hn₂
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_lt_iff.mp hdist]
  have hM2δ : M ^ 2 * δ < ε / 6 := by
    simp only [δ, M]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    nlinarith [sq_nonneg (μ.real univ)]
  have h4MCτ : ‖f‖ * (M * (2 * τ) + M * (2 * τ)) ≤ ε / 6 := by
    have h4 : 4 * M * τ ≤ ε / (6 * C) := by
      simp only [τ]
      have heq : 4 * M * (ε / (24 * C * (M + 1))) = (M / (M + 1)) * (ε / (6 * C)) := by
        field_simp [hC.ne']
        ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have hfC : ‖f‖ ≤ C := by simp [C]
    calc ‖f‖ * (M * (2 * τ) + M * (2 * τ)) = ‖f‖ * (4 * M * τ) := by ring
      _ ≤ C * (ε / (6 * C)) := mul_le_mul hfC h4 (by positivity) hC.le
      _ = ε / 6 := by field_simp [hC.ne']
  have h2MCτ : ‖f‖ * (M * τ + M * τ) ≤ ε / 6 := by
    have h1 : ‖f‖ * (M * τ + M * τ) ≤ ‖f‖ * (M * (2 * τ) + M * (2 * τ)) := by
      gcongr
      · linarith
      · linarith
    exact h1.trans h4MCτ
  have herr_n : |∫ p, youngPairing (prodYoungMeasure (ν₁ n) (ν₂ n) p) f *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) -
      ∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure (ν₁ n) (ν₂ n) p)) *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ)| <
      ε / 3 := by
    have hb := prod_tail_approx_bound (μ := μ) (hν₁ n) (hν₂ n) f K hδ happrox hA hB
    have htl : ‖f‖ * (M * ∫ x, (1 - youngPairing (ν₁ n x) (plateauBCF (K : ℝ))) ∂μ +
        M * ∫ y, (1 - youngPairing (ν₂ n y) (plateauBCF (K : ℝ))) ∂μ) ≤
        ‖f‖ * (M * (2 * τ) + M * (2 * τ)) := by
      gcongr
    have hsub : M ^ 2 * δ + ‖f‖ * (M * ∫ x, (1 - youngPairing (ν₁ n x) (plateauBCF (K : ℝ))) ∂μ +
        M * ∫ y, (1 - youngPairing (ν₂ n y) (plateauBCF (K : ℝ))) ∂μ) < ε / 3 := by
      linarith [htl.trans h4MCτ]
    exact hb.trans_lt hsub
  have herr_0 : |∫ p, youngPairing (prodYoungMeasure η₁ η₂ p) f *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) -
      ∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure η₁ η₂ p)) *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ)| <
      ε / 3 := by
    have hb := prod_tail_approx_bound (μ := μ) hη₁ hη₂ f K hδ happrox hA hB
    have htl : ‖f‖ * (M * ∫ x, (1 - youngPairing (η₁ x) (plateauBCF (K : ℝ))) ∂μ +
        M * ∫ y, (1 - youngPairing (η₂ y) (plateauBCF (K : ℝ))) ∂μ) ≤
        ‖f‖ * (M * τ + M * τ) := by
      gcongr
    have hsub : M ^ 2 * δ + ‖f‖ * (M * ∫ x, (1 - youngPairing (η₁ x) (plateauBCF (K : ℝ))) ∂μ +
        M * ∫ y, (1 - youngPairing (η₂ y) (plateauBCF (K : ℝ))) ∂μ) < ε / 3 := by
      linarith [htl.trans h2MCτ]
    exact hb.trans_lt hsub
  have herr_mid : |∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2)
        ∂(prodYoungMeasure (ν₁ n) (ν₂ n) p)) *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) -
      ∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure η₁ η₂ p)) *
        (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ)| <
      ε / 3 := by
    simpa only [Real.dist_eq] using hN₃ n hn₃
  rw [Real.dist_eq]
  rw [abs_sub_comm] at herr_0
  linarith [abs_sub_le
    (∫ p, youngPairing (prodYoungMeasure (ν₁ n) (ν₂ n) p) f *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))
    (∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure (ν₁ n) (ν₂ n) p)) *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))
    (∫ p, youngPairing (prodYoungMeasure η₁ η₂ p) f *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ)),
    abs_sub_le
    (∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure (ν₁ n) (ν₂ n) p)) *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))
    (∫ p, (∫ q, (∑ i : Fin m, ã i q.1 * btilde i q.2) ∂(prodYoungMeasure η₁ η₂ p)) *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))
    (∫ p, youngPairing (prodYoungMeasure η₁ η₂ p) f *
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ))]

/-- Self-product specialization of `tendstoNarrowly_prod`: narrow convergence `ν n → η` implies
narrow convergence of `prodYoungMeasure (ν n) (ν n)` to `prodYoungMeasure η η`. -/
theorem tendstoNarrowly_prod_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ν : ℕ → α → Measure ℝ} {η : α → Measure ℝ}
    (hν : ∀ n, IsYoungMeasure (ν n)) (hη : IsYoungMeasure η) (hconv : TendstoNarrowly μ ν η) :
    TendstoNarrowly (μ.prod μ) (fun n ↦ prodYoungMeasure (ν n) (ν n))
      (prodYoungMeasure η η) :=
  tendstoNarrowly_prod hν hν hη hη hconv hconv

/-- Bounded Young measure specialization of `tendstoNarrowly_prod_self`. -/
theorem tendstoNarrowly_prod_of_isBoundedYoungMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {R : ℝ} {ν : ℕ → BoundedYoungMeasure α μ R}
    {ν₀ : BoundedYoungMeasure α μ R} (hconv : Tendsto ν atTop (𝓝 ν₀)) :
    TendstoNarrowly (μ.prod μ) (fun n ↦ prodYoungMeasure (ν n).toFun (ν n).toFun)
      (prodYoungMeasure ν₀.toFun ν₀.toFun) :=
  tendstoNarrowly_prod_self (fun n ↦ (ν n).isBounded.isYoungMeasure)
    ν₀.isBounded.isYoungMeasure (BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mp hconv)

end ProductNarrowConvergence

end Papers.arxiv_2408_00422
