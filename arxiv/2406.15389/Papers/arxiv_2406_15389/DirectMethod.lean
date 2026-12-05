module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Lu, Y. Liu, Y. Jin, Q. Liu, "The
   stability of a biadditive functional equation via a new direct method", arXiv:2406.15389
   (v1), https://arxiv.org/abs/2406.15389. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Direct Method for Two-Variable Functional Equations and Biadditive Defect

This module formalizes the abstract Hyers-Ulam stability direct method for two-variable mappings
into a real Banach space, together with the algebraic theory of biadditive mappings and the
four-variable El-Fassi biadditive defect, under standard Lean axioms. We also establish an
explicit infinite-dimensional non-vacuity benchmark on the Banach space `ℕ →ᵇ ℝ` of bounded real
sequences.

## Main declarations

* `Papers.arxiv_2406_15389.finDirectOp`, `Papers.arxiv_2406_15389.finBoundingOp`,
  `Papers.arxiv_2406_15389.finSeriesBound`: finite-sum substitution operator, nonnegative
  bounding operator, and series error bound over an arbitrary `Fintype` index type.
* `Papers.arxiv_2406_15389.exists_tendsto_finDirectOp_fixedPoint`,
  `Papers.arxiv_2406_15389.existsUnique_finDirectOp_fixedPoint_norm_sub_le`: convergence of
  iterates, existence, and uniqueness of the fixed point for the finite-sum direct method.
* `Papers.arxiv_2406_15389.directOp`, `Papers.arxiv_2406_15389.boundingOp`,
  `Papers.arxiv_2406_15389.seriesBound`,
  `Papers.arxiv_2406_15389.existsUnique_fixedPoint_norm_sub_le`: two-term specialization of the
  direct method.
* `Papers.arxiv_2406_15389.IsBiadditive`, `Papers.arxiv_2406_15389.biadditiveDefect`,
  `Papers.arxiv_2406_15389.isBiadditive_iff_biadditiveDefect_eq_zero`: biadditive mappings,
  bundled `AddMonoidHom` bridge, rational scalar homogeneity, and characterization via vanishing
  four-variable defect.
* `Papers.arxiv_2406_15389.not_finiteDimensional_bcf_nat_real`,
  `Papers.arxiv_2406_15389.bcfCubicPerturb_fixedPoint_benchmark`: infinite-dimensionality of
  `ℕ →ᵇ ℝ` and concrete non-biadditive stability benchmark converging to pointwise multiplication.

## Source correspondence

* `main.tex` (`arXiv:2406.15389v1`), Section 2, Theorem 2.1
  (lines 134–205): `directOp`, `boundingOp`, `seriesBound`,
  `exists_tendsto_fixedPoint_norm_sub_le`, and `existsUnique_fixedPoint_norm_sub_le`.
* `main.tex` (`arXiv:2406.15389v1`), Section 2, Remark 2.2
  (lines 208–222): `finDirectOp`, `finBoundingOp`, `finSeriesBound`,
  `exists_tendsto_finDirectOp_fixedPoint`, and
  `existsUnique_finDirectOp_fixedPoint_norm_sub_le`.
* `main.tex` (`arXiv:2406.15389v1`), Section 3.1 preliminaries
  (lines 232–245): `IsBiadditive`, `biadditiveDefect`, and
  `isBiadditive_iff_biadditiveDefect_eq_zero`.
-/

public section

namespace Papers.arxiv_2406_15389

open scoped BoundedContinuousFunction

/-! ### Part 1: Finite-Sum Direct Method -/

section FinDirectDefs

variable {X Y ι : Type*} [Fintype ι]

/-- Finite-sum linear substitution operator sending `f : X × X → Y` to
`p ↦ ∑ i, a i • f (φ i p)`. -/
def finDirectOp [AddCommMonoid Y] [Module ℝ Y]
    (a : ι → ℝ) (φ : ι → X × X → X × X) (f : X × X → Y) (p : X × X) : Y :=
  ∑ i, a i • f (φ i p)

theorem finDirectOp_def [AddCommMonoid Y] [Module ℝ Y]
    (a : ι → ℝ) (φ : ι → X × X → X × X) (f : X × X → Y) :
    finDirectOp a φ f = fun p ↦ ∑ i, a i • f (φ i p) := by rfl

@[simp, grind =]
theorem finDirectOp_apply [AddCommMonoid Y] [Module ℝ Y]
    (a : ι → ℝ) (φ : ι → X × X → X × X) (f : X × X → Y) (p : X × X) :
    finDirectOp a φ f p = ∑ i, a i • f (φ i p) := by rfl

/-- Finite-sum nonnegative bounding operator sending `δ : X × X → ℝ` to
`p ↦ ∑ i, |a i| * δ (φ i p)`. -/
def finBoundingOp (a : ι → ℝ) (φ : ι → X × X → X × X) (δ : X × X → ℝ) (p : X × X) : ℝ :=
  ∑ i, |a i| * δ (φ i p)

theorem finBoundingOp_def (a : ι → ℝ) (φ : ι → X × X → X × X) (δ : X × X → ℝ) :
    finBoundingOp a φ δ = fun p ↦ ∑ i, |a i| * δ (φ i p) := by rfl

@[simp, grind =]
theorem finBoundingOp_apply (a : ι → ℝ) (φ : ι → X × X → X × X) (δ : X × X → ℝ) (p : X × X) :
    finBoundingOp a φ δ p = ∑ i, |a i| * δ (φ i p) := by rfl

/-- Series error bound `p ↦ ∑' n : ℕ, (finBoundingOp a φ)^[n] μ p` associated with `finBoundingOp`.
-/
noncomputable def finSeriesBound
    (a : ι → ℝ) (φ : ι → X × X → X × X) (μ : X × X → ℝ) (p : X × X) : ℝ :=
  ∑' n : ℕ, (finBoundingOp a φ)^[n] μ p

theorem finSeriesBound_def (a : ι → ℝ) (φ : ι → X × X → X × X) (μ : X × X → ℝ) :
    finSeriesBound a φ μ = fun p ↦ ∑' n : ℕ, (finBoundingOp a φ)^[n] μ p := by rfl

@[simp, grind =]
theorem finSeriesBound_apply (a : ι → ℝ) (φ : ι → X × X → X × X) (μ : X × X → ℝ) (p : X × X) :
    finSeriesBound a φ μ p = ∑' n : ℕ, (finBoundingOp a φ)^[n] μ p := by rfl

private lemma finBoundingOp_nonneg {a : ι → ℝ} {φ : ι → X × X → X × X} {δ : X × X → ℝ}
    (hδ : ∀ p, 0 ≤ δ p) (p : X × X) :
    0 ≤ finBoundingOp a φ δ p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg (a i)) (hδ (φ i p))

private lemma iterate_finBoundingOp_nonneg {a : ι → ℝ} {φ : ι → X × X → X × X} {δ : X × X → ℝ}
    (hδ : ∀ p, 0 ≤ δ p) :
    ∀ (n : ℕ) (p : X × X), 0 ≤ (finBoundingOp a φ)^[n] δ p
  | 0, p => hδ p
  | n + 1, p => by
    rw [Function.iterate_succ_apply']
    exact finBoundingOp_nonneg (iterate_finBoundingOp_nonneg hδ n) p

private lemma finBoundingOp_mono {a : ι → ℝ} {φ : ι → X × X → X × X} {δ₁ δ₂ : X × X → ℝ}
    (h : ∀ p, δ₁ p ≤ δ₂ p) (p : X × X) :
    finBoundingOp a φ δ₁ p ≤ finBoundingOp a φ δ₂ p :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h (φ i p)) (abs_nonneg (a i))

private lemma iterate_finBoundingOp_mono {a : ι → ℝ} {φ : ι → X × X → X × X} {δ₁ δ₂ : X × X → ℝ}
    (h : ∀ p, δ₁ p ≤ δ₂ p) :
    ∀ (n : ℕ) (p : X × X), (finBoundingOp a φ)^[n] δ₁ p ≤ (finBoundingOp a φ)^[n] δ₂ p
  | 0, p => h p
  | n + 1, p => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact finBoundingOp_mono (iterate_finBoundingOp_mono h n) p

private lemma finBoundingOp_const_mul (a : ι → ℝ) (φ : ι → X × X → X × X) (c : ℝ)
    (δ : X × X → ℝ) (p : X × X) :
    finBoundingOp a φ (fun q ↦ c * δ q) p = c * finBoundingOp a φ δ p := by
  simp only [finBoundingOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma iterate_finBoundingOp_const_mul (a : ι → ℝ) (φ : ι → X × X → X × X) (c : ℝ)
    (δ : X × X → ℝ) :
    ∀ (n : ℕ) (p : X × X),
      (finBoundingOp a φ)^[n] (fun q ↦ c * δ q) p = c * (finBoundingOp a φ)^[n] δ p
  | 0, _ => rfl
  | n + 1, p => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      funext (iterate_finBoundingOp_const_mul a φ c δ n), finBoundingOp_const_mul]

private lemma iterate_finBoundingOp_finSeriesBound_eq_tsum_add
    {a : ι → ℝ} {φ : ι → X × X → X × X} {μ : X × X → ℝ}
    (hμ_sum : ∀ p, Summable (fun n ↦ (finBoundingOp a φ)^[n] μ p)) :
    ∀ (m : ℕ) (p : X × X),
      (finBoundingOp a φ)^[m] (finSeriesBound a φ μ) p =
        ∑' k : ℕ, (finBoundingOp a φ)^[k + m] μ p
  | 0, p => by simp [finSeriesBound_apply]
  | m + 1, p => by
    rw [Function.iterate_succ_apply',
      funext (iterate_finBoundingOp_finSeriesBound_eq_tsum_add hμ_sum m), finBoundingOp_apply]
    have hsum_i : ∀ i : ι,
        Summable (fun k : ℕ ↦ |a i| * (finBoundingOp a φ)^[k + m] μ (φ i p)) :=
      fun i ↦ ((summable_nat_add_iff m).mpr (hμ_sum (φ i p))).mul_left |a i|
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ hsum_i i)]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_succ, Function.iterate_succ_apply', finBoundingOp_apply]

private lemma iterate_finBoundingOp_eq_pow_mul {a : ι → ℝ} {φ : ι → X × X → X × X}
    {μ : X × X → ℝ} {q : ℝ} (hμ_eq : ∀ p, finBoundingOp a φ μ p = q * μ p) :
    ∀ (n : ℕ) (p : X × X), (finBoundingOp a φ)^[n] μ p = q ^ n * μ p
  | 0, p => by simp
  | n + 1, p => by
    rw [Function.iterate_succ_apply, funext hμ_eq, iterate_finBoundingOp_const_mul,
      iterate_finBoundingOp_eq_pow_mul hμ_eq n p, pow_succ']
    ring

/-- If `finBoundingOp a φ μ` scales `μ` by a factor `q ∈ [0, 1)`, then the iterate series of `μ` is
summable at every point and `finSeriesBound a φ μ p = (1 - q)⁻¹ * μ p`. -/
theorem finSeriesBound_eq_of_finBoundingOp_eq_mul {a : ι → ℝ} {φ : ι → X × X → X × X}
    {μ : X × X → ℝ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hμ_eq : ∀ p, finBoundingOp a φ μ p = q * μ p) :
    (∀ p, Summable (fun n ↦ (finBoundingOp a φ)^[n] μ p)) ∧
      ∀ p, finSeriesBound a φ μ p = (1 - q)⁻¹ * μ p := by
  have h_hasSum : ∀ p, HasSum (fun n ↦ (finBoundingOp a φ)^[n] μ p) ((1 - q)⁻¹ * μ p) := fun p ↦ by
    simp_rw [iterate_finBoundingOp_eq_pow_mul hμ_eq _ p]
    exact (hasSum_geometric_of_lt_one hq₀ hq₁).mul_right (μ p)
  exact ⟨fun p ↦ (h_hasSum p).summable, fun p ↦ (h_hasSum p).tsum_eq⟩

end FinDirectDefs

section FinDirectNormed

variable {X Y ι : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pointwise norm Lipschitz bound for `finDirectOp` in terms of `finBoundingOp`. -/
theorem norm_finDirectOp_sub_le (a : ι → ℝ) (φ : ι → X × X → X × X)
    (ξ ζ : X × X → Y) (p : X × X) :
    ‖finDirectOp a φ ξ p - finDirectOp a φ ζ p‖ ≤
      finBoundingOp a φ (fun q ↦ ‖ξ q - ζ q‖) p := by
  calc
    ‖finDirectOp a φ ξ p - finDirectOp a φ ζ p‖
        = ‖∑ i, a i • (ξ (φ i p) - ζ (φ i p))‖ := by
          simp [finDirectOp_apply, ← Finset.sum_sub_distrib, smul_sub]
    _ ≤ ∑ i, ‖a i • (ξ (φ i p) - ζ (φ i p))‖ := norm_sum_le _ _
    _ = finBoundingOp a φ (fun q ↦ ‖ξ q - ζ q‖) p := by
          rw [finBoundingOp_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]

private lemma norm_iterate_finDirectOp_sub_le (a : ι → ℝ) (φ : ι → X × X → X × X)
    (ξ ζ : X × X → Y) :
    ∀ (n : ℕ) (p : X × X),
      ‖(finDirectOp a φ)^[n] ξ p - (finDirectOp a φ)^[n] ζ p‖ ≤
        (finBoundingOp a φ)^[n] (fun q ↦ ‖ξ q - ζ q‖) p
  | 0, _ => le_rfl
  | n + 1, p => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (norm_finDirectOp_sub_le a φ _ _ p).trans
      (finBoundingOp_mono (norm_iterate_finDirectOp_sub_le a φ ξ ζ n) p)

/-- Inductive bound on consecutive iterates of `finDirectOp` in terms of iterates of
`finBoundingOp`. -/
theorem norm_iterate_finDirectOp_sub_succ_le {a : ι → ℝ} {φ : ι → X × X → X × X}
    {μ : X × X → ℝ} {f : X × X → Y}
    (hf : ∀ p, ‖f p - finDirectOp a φ f p‖ ≤ μ p) (n : ℕ) (p : X × X) :
    ‖(finDirectOp a φ)^[n] f p - (finDirectOp a φ)^[n + 1] f p‖ ≤
      (finBoundingOp a φ)^[n] μ p := by
  rw [Function.iterate_succ_apply]
  exact (norm_iterate_finDirectOp_sub_le a φ f (finDirectOp a φ f) n p).trans
    (iterate_finBoundingOp_mono hf n p)

private lemma norm_sub_iterate_finDirectOp_le_sum {a : ι → ℝ} {φ : ι → X × X → X × X}
    {μ : X × X → ℝ} {f : X × X → Y}
    (hf : ∀ p, ‖f p - finDirectOp a φ f p‖ ≤ μ p) :
    ∀ (k : ℕ) (p : X × X),
      ‖f p - (finDirectOp a φ)^[k] f p‖ ≤
        ∑ i ∈ Finset.range k, (finBoundingOp a φ)^[i] μ p
  | 0, p => by simp
  | k + 1, p => by
    rw [Finset.sum_range_succ]
    calc
      ‖f p - (finDirectOp a φ)^[k + 1] f p‖
          = ‖(f p - (finDirectOp a φ)^[k] f p) +
              ((finDirectOp a φ)^[k] f p - (finDirectOp a φ)^[k + 1] f p)‖ := by abel_nf
      _ ≤ ‖f p - (finDirectOp a φ)^[k] f p‖ +
            ‖(finDirectOp a φ)^[k] f p - (finDirectOp a φ)^[k + 1] f p‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.range k, (finBoundingOp a φ)^[i] μ p) +
            (finBoundingOp a φ)^[k] μ p :=
            add_le_add (norm_sub_iterate_finDirectOp_le_sum hf k p)
              (norm_iterate_finDirectOp_sub_succ_le hf k p)

private lemma iterate_eq_of_finDirectOp_fixed {a : ι → ℝ} {φ : ι → X × X → X × X}
    {K : X × X → Y} (hK : ∀ p, K p = finDirectOp a φ K p) :
    ∀ (m : ℕ) (p : X × X), (finDirectOp a φ)^[m] K p = K p
  | 0, _ => rfl
  | m + 1, p => by
    rw [Function.iterate_succ_apply, funext fun q ↦ (hK q).symm,
      iterate_eq_of_finDirectOp_fixed hK m p]

/-- Pointwise convergence of iterates of `finDirectOp` to a fixed point `K` satisfying the series
error bound in a complete normed space. -/
theorem exists_tendsto_finDirectOp_fixedPoint [CompleteSpace Y]
    {a : ι → ℝ} {φ : ι → X × X → X × X} {μ : X × X → ℝ} {f : X × X → Y}
    (hμ_nonneg : ∀ p, 0 ≤ μ p)
    (hf : ∀ p, ‖f p - finDirectOp a φ f p‖ ≤ μ p)
    (hμ_sum : ∀ p, Summable (fun n ↦ (finBoundingOp a φ)^[n] μ p)) :
    ∃ K : X × X → Y,
      (∀ p, Filter.Tendsto (fun n ↦ (finDirectOp a φ)^[n] f p) Filter.atTop (nhds (K p))) ∧
      (∀ p, K p = finDirectOp a φ K p) ∧
      ∀ p, ‖f p - K p‖ ≤ finSeriesBound a φ μ p := by
  have hcauchy : ∀ p, CauchySeq (fun n ↦ (finDirectOp a φ)^[n] f p) := fun p ↦
    cauchySeq_of_dist_le_of_summable (fun n ↦ (finBoundingOp a φ)^[n] μ p)
      (fun n ↦ by rw [dist_eq_norm]; exact norm_iterate_finDirectOp_sub_succ_le hf n p)
      (hμ_sum p)
  choose K hK_lim using fun p ↦ cauchySeq_tendsto_of_complete (hcauchy p)
  refine ⟨K, hK_lim, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h_lhs : Filter.Tendsto (fun n ↦ (finDirectOp a φ)^[n + 1] f p)
        Filter.atTop (nhds (K p)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hK_lim p)
    have h_rhs : Filter.Tendsto (fun n ↦ (finDirectOp a φ)^[n + 1] f p)
        Filter.atTop (nhds (finDirectOp a φ K p)) := by
      simp_rw [Function.iterate_succ_apply', finDirectOp_apply]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ (hK_lim (φ i p)).const_smul (a i)
    exact tendsto_nhds_unique h_lhs h_rhs
  · refine le_of_tendsto ((tendsto_const_nhds.sub (hK_lim p)).norm)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    refine (norm_sub_iterate_finDirectOp_le_sum hf k p).trans ?_
    rw [finSeriesBound_apply]
    exact (hμ_sum p).sum_le_tsum (Finset.range k)
      fun i _ ↦ iterate_finBoundingOp_nonneg hμ_nonneg i p

/-- Existence and uniqueness of a fixed point `K` of `finDirectOp` within `finSeriesBound` of `f`
in a real Banach space. -/
theorem existsUnique_finDirectOp_fixedPoint_norm_sub_le [CompleteSpace Y]
    {a : ι → ℝ} {φ : ι → X × X → X × X} {μ : X × X → ℝ} {f : X × X → Y}
    (hμ_nonneg : ∀ p, 0 ≤ μ p)
    (hf : ∀ p, ‖f p - finDirectOp a φ f p‖ ≤ μ p)
    (hμ_sum : ∀ p, Summable (fun n ↦ (finBoundingOp a φ)^[n] μ p)) :
    ∃! K : X × X → Y,
      (∀ p, K p = finDirectOp a φ K p) ∧
      ∀ p, ‖f p - K p‖ ≤ finSeriesBound a φ μ p := by
  obtain ⟨K, _, hK_fix, hK_bound⟩ :=
    exists_tendsto_finDirectOp_fixedPoint hμ_nonneg hf hμ_sum
  refine ⟨K, ⟨hK_fix, hK_bound⟩, ?_⟩
  rintro K' ⟨hK'_fix, hK'_bound⟩
  funext p
  have h_diff_two : ∀ q, ‖K' q - K q‖ ≤ 2 * finSeriesBound a φ μ q := fun q ↦ by
    calc
      ‖K' q - K q‖ = ‖(f q - K q) - (f q - K' q)‖ := by abel_nf
      _ ≤ ‖f q - K q‖ + ‖f q - K' q‖ := norm_sub_le _ _
      _ ≤ finSeriesBound a φ μ q + finSeriesBound a φ μ q := add_le_add (hK_bound q) (hK'_bound q)
      _ = 2 * finSeriesBound a φ μ q := (two_mul _).symm
  have h_bound_m : ∀ m : ℕ,
      ‖K' p - K p‖ ≤ 2 * ∑' k : ℕ, (finBoundingOp a φ)^[k + m] μ p := fun m ↦ by
    calc
      ‖K' p - K p‖ = ‖(finDirectOp a φ)^[m] K' p - (finDirectOp a φ)^[m] K p‖ := by
          rw [iterate_eq_of_finDirectOp_fixed hK'_fix m p,
            iterate_eq_of_finDirectOp_fixed hK_fix m p]
      _ ≤ (finBoundingOp a φ)^[m] (fun q ↦ ‖K' q - K q‖) p :=
          norm_iterate_finDirectOp_sub_le a φ K' K m p
      _ ≤ (finBoundingOp a φ)^[m] (fun q ↦ 2 * finSeriesBound a φ μ q) p :=
          iterate_finBoundingOp_mono h_diff_two m p
      _ = 2 * (finBoundingOp a φ)^[m] (finSeriesBound a φ μ) p :=
          iterate_finBoundingOp_const_mul a φ 2 (finSeriesBound a φ μ) m p
      _ = 2 * ∑' k : ℕ, (finBoundingOp a φ)^[k + m] μ p := by
          rw [iterate_finBoundingOp_finSeriesBound_eq_tsum_add hμ_sum m p]
  have h_tail_zero : Filter.Tendsto
      (fun m : ℕ ↦ 2 * ∑' k : ℕ, (finBoundingOp a φ)^[k + m] μ p)
      Filter.atTop (nhds 0) := by
    let S : ℝ := ∑' n : ℕ, (finBoundingOp a φ)^[n] μ p
    have h_eq : ∀ m : ℕ, ∑' k : ℕ, (finBoundingOp a φ)^[k + m] μ p =
        S - ∑ i ∈ Finset.range m, (finBoundingOp a φ)^[i] μ p :=
      fun m ↦ by linarith [(hμ_sum p).sum_add_tsum_nat_add m]
    simp_rw [h_eq]
    have h_lim :=
      ((tendsto_const_nhds (x := S)).sub (hμ_sum p).hasSum.tendsto_sum_nat).const_mul 2
    simpa [S] using h_lim
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (ge_of_tendsto' h_tail_zero h_bound_m) (norm_nonneg _)))

end FinDirectNormed

/-! ### Part 2: Two-Term Direct Method -/

section TwoTermDirect

/-- Two-term linear substitution operator sending `f : X × X → Y` to
`p ↦ α • f (f₁ p) + β • f (f₂ p)`. -/
def directOp {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (α β : ℝ) (f₁ f₂ : X × X → X × X) (f : X × X → Y) (p : X × X) : Y :=
  α • f (f₁ p) + β • f (f₂ p)

theorem directOp_def {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (α β : ℝ) (f₁ f₂ : X × X → X × X) (f : X × X → Y) :
    directOp α β f₁ f₂ f = fun p ↦ α • f (f₁ p) + β • f (f₂ p) := by rfl

@[simp, grind =]
theorem directOp_apply {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (α β : ℝ) (f₁ f₂ : X × X → X × X) (f : X × X → Y) (p : X × X) :
    directOp α β f₁ f₂ f p = α • f (f₁ p) + β • f (f₂ p) := by rfl

/-- Two-term nonnegative bounding operator sending `δ : X × X → ℝ` to
`p ↦ |α| * δ (f₁ p) + |β| * δ (f₂ p)`. -/
def boundingOp {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X) (δ : X × X → ℝ) (p : X × X) : ℝ :=
  |α| * δ (f₁ p) + |β| * δ (f₂ p)

theorem boundingOp_def {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X) (δ : X × X → ℝ) :
    boundingOp α β f₁ f₂ δ = fun p ↦ |α| * δ (f₁ p) + |β| * δ (f₂ p) := by rfl

@[simp, grind =]
theorem boundingOp_apply {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X)
    (δ : X × X → ℝ) (p : X × X) :
    boundingOp α β f₁ f₂ δ p = |α| * δ (f₁ p) + |β| * δ (f₂ p) := by rfl

/-- Series error bound `p ↦ ∑' n : ℕ, (boundingOp α β f₁ f₂)^[n] μ p` for the two-term direct
method. -/
noncomputable def seriesBound {X : Type*}
    (α β : ℝ) (f₁ f₂ : X × X → X × X) (μ : X × X → ℝ) (p : X × X) : ℝ :=
  ∑' n : ℕ, (boundingOp α β f₁ f₂)^[n] μ p

theorem seriesBound_def {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X) (μ : X × X → ℝ) :
    seriesBound α β f₁ f₂ μ = fun p ↦ ∑' n : ℕ, (boundingOp α β f₁ f₂)^[n] μ p := by rfl

@[simp, grind =]
theorem seriesBound_apply {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X)
    (μ : X × X → ℝ) (p : X × X) :
    seriesBound α β f₁ f₂ μ p = ∑' n : ℕ, (boundingOp α β f₁ f₂)^[n] μ p := by rfl

private def twoCoeff (α β : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then α else β

private def twoMap {X : Type*} (f₁ f₂ : X × X → X × X) : Fin 2 → X × X → X × X :=
  fun i ↦ if i = 0 then f₁ else f₂

private lemma finDirectOp_two_eq {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (α β : ℝ) (f₁ f₂ : X × X → X × X) :
    finDirectOp (twoCoeff α β) (twoMap f₁ f₂) =
      (directOp α β f₁ f₂ : (X × X → Y) → X × X → Y) := by
  funext f p
  simp [finDirectOp_apply, Fin.sum_univ_two, twoCoeff, twoMap, directOp_apply]

private lemma finBoundingOp_two_eq {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X) :
    finBoundingOp (twoCoeff α β) (twoMap f₁ f₂) = boundingOp α β f₁ f₂ := by
  funext δ p
  simp [finBoundingOp_apply, Fin.sum_univ_two, twoCoeff, twoMap, boundingOp_apply]

private lemma finSeriesBound_two_eq {X : Type*} (α β : ℝ) (f₁ f₂ : X × X → X × X) :
    finSeriesBound (twoCoeff α β) (twoMap f₁ f₂) = seriesBound α β f₁ f₂ := by
  funext μ p
  rw [finSeriesBound_apply, finBoundingOp_two_eq, seriesBound_apply]

/-- Geometric-ratio evaluation of `seriesBound` when `boundingOp α β f₁ f₂ μ` scales `μ` by
`q ∈ [0, 1)`. -/
theorem seriesBound_eq_of_boundingOp_eq_mul {X : Type*}
    {α β : ℝ} {f₁ f₂ : X × X → X × X} {μ : X × X → ℝ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hμ_eq : ∀ p, boundingOp α β f₁ f₂ μ p = q * μ p) :
    (∀ p, Summable (fun n ↦ (boundingOp α β f₁ f₂)^[n] μ p)) ∧
      ∀ p, seriesBound α β f₁ f₂ μ p = (1 - q)⁻¹ * μ p := by
  rw [← finBoundingOp_two_eq α β f₁ f₂, ← finSeriesBound_two_eq α β f₁ f₂]
  refine finSeriesBound_eq_of_finBoundingOp_eq_mul hq₀ hq₁ fun p ↦ ?_
  rw [finBoundingOp_two_eq]; exact hμ_eq p

/-- Pointwise norm Lipschitz bound for `directOp` in terms of `boundingOp`. -/
theorem norm_directOp_sub_le {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α β : ℝ) (f₁ f₂ : X × X → X × X) (ξ ζ : X × X → Y) (p : X × X) :
    ‖directOp α β f₁ f₂ ξ p - directOp α β f₁ f₂ ζ p‖ ≤
      boundingOp α β f₁ f₂ (fun q ↦ ‖ξ q - ζ q‖) p := by
  rw [← finDirectOp_two_eq α β f₁ f₂, ← finBoundingOp_two_eq α β f₁ f₂]
  exact norm_finDirectOp_sub_le (twoCoeff α β) (twoMap f₁ f₂) ξ ζ p

/-- Inductive bound on consecutive iterates of `directOp` in terms of iterates of `boundingOp`. -/
theorem norm_iterate_directOp_sub_succ_le {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α β : ℝ} {f₁ f₂ : X × X → X × X} {μ : X × X → ℝ} {f : X × X → Y}
    (hf : ∀ x y, ‖f (x, y) - α • f (f₁ (x, y)) - β • f (f₂ (x, y))‖ ≤ μ (x, y))
    (n : ℕ) (p : X × X) :
    ‖(directOp α β f₁ f₂)^[n] f p - (directOp α β f₁ f₂)^[n + 1] f p‖ ≤
      (boundingOp α β f₁ f₂)^[n] μ p := by
  rw [← finDirectOp_two_eq α β f₁ f₂, ← finBoundingOp_two_eq α β f₁ f₂]
  refine norm_iterate_finDirectOp_sub_succ_le (fun ⟨x, y⟩ ↦ ?_) n p
  rw [finDirectOp_two_eq, directOp_apply, ← sub_sub]; exact hf x y

/-- Pointwise convergence of iterates of `directOp` to a fixed point `K` satisfying the series
error bound in a real Banach space. -/
theorem exists_tendsto_fixedPoint_norm_sub_le {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {α β : ℝ} {f₁ f₂ : X × X → X × X} {μ : X × X → ℝ} {f : X × X → Y}
    (hμ_nonneg : ∀ x y, 0 ≤ μ (x, y))
    (hf : ∀ x y, ‖f (x, y) - α • f (f₁ (x, y)) - β • f (f₂ (x, y))‖ ≤ μ (x, y))
    (hμ_sum : ∀ x y, Summable (fun n ↦ (boundingOp α β f₁ f₂)^[n] μ (x, y))) :
    ∃ K : X × X → Y,
      (∀ x y, Filter.Tendsto (fun n ↦ (directOp α β f₁ f₂)^[n] f (x, y))
        Filter.atTop (nhds (K (x, y)))) ∧
      (∀ x y, K (x, y) = α • K (f₁ (x, y)) + β • K (f₂ (x, y))) ∧
      ∀ x y, ‖f (x, y) - K (x, y)‖ ≤ seriesBound α β f₁ f₂ μ (x, y) := by
  obtain ⟨K, hK_lim, hK_fix, hK_le⟩ := exists_tendsto_finDirectOp_fixedPoint
    (a := twoCoeff α β) (φ := twoMap f₁ f₂) (μ := μ) (f := f) (fun ⟨x, y⟩ ↦ hμ_nonneg x y)
    (fun ⟨x, y⟩ ↦ by rw [finDirectOp_two_eq, directOp_apply, ← sub_sub]; exact hf x y)
    (fun ⟨x, y⟩ ↦ by rw [finBoundingOp_two_eq]; exact hμ_sum x y)
  refine ⟨K, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [← finDirectOp_two_eq α β f₁ f₂]; exact hK_lim (x, y)
  · have h := hK_fix (x, y); rwa [finDirectOp_two_eq, directOp_apply] at h
  · have h := hK_le (x, y); rwa [finSeriesBound_two_eq] at h

/-- Hyers-Ulam stability for the two-term two-variable functional equation: under a summable
iterated error bound, there exists a unique solution `K` of
`K (x, y) = α • K (f₁ (x, y)) + β • K (f₂ (x, y))` satisfying
`‖f (x, y) - K (x, y)‖ ≤ seriesBound α β f₁ f₂ μ (x, y)`. -/
theorem existsUnique_fixedPoint_norm_sub_le {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {α β : ℝ} {f₁ f₂ : X × X → X × X} {μ : X × X → ℝ} {f : X × X → Y}
    (hμ_nonneg : ∀ x y, 0 ≤ μ (x, y))
    (hf : ∀ x y, ‖f (x, y) - α • f (f₁ (x, y)) - β • f (f₂ (x, y))‖ ≤ μ (x, y))
    (hμ_sum : ∀ x y, Summable (fun n ↦ (boundingOp α β f₁ f₂)^[n] μ (x, y))) :
    ∃! K : X × X → Y,
      (∀ x y, K (x, y) = α • K (f₁ (x, y)) + β • K (f₂ (x, y))) ∧
      ∀ x y, ‖f (x, y) - K (x, y)‖ ≤ seriesBound α β f₁ f₂ μ (x, y) := by
  obtain ⟨K, ⟨hK_fix, hK_le⟩, hK_uniq⟩ := existsUnique_finDirectOp_fixedPoint_norm_sub_le
    (a := twoCoeff α β) (φ := twoMap f₁ f₂) (μ := μ) (f := f) (fun ⟨x, y⟩ ↦ hμ_nonneg x y)
    (fun ⟨x, y⟩ ↦ by rw [finDirectOp_two_eq, directOp_apply, ← sub_sub]; exact hf x y)
    (fun ⟨x, y⟩ ↦ by rw [finBoundingOp_two_eq]; exact hμ_sum x y)
  refine ⟨K, ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, ?_⟩
  · have h := hK_fix (x, y); rwa [finDirectOp_two_eq, directOp_apply] at h
  · have h := hK_le (x, y); rwa [finSeriesBound_two_eq] at h
  · rintro K' ⟨hK'_fix, hK'_le⟩
    refine hK_uniq K' ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
    · rw [finDirectOp_two_eq, directOp_apply]; exact hK'_fix x y
    · rw [finSeriesBound_two_eq]; exact hK'_le x y

end TwoTermDirect

/-! ### Part 3: Biadditive Mappings and the Four-Variable Defect -/

/-- A two-variable mapping `f : X × X → Y` is biadditive if it is additive in each variable
separately. -/
def IsBiadditive {X Y : Type*} [Add X] [Add Y] (f : X × X → Y) : Prop :=
  (∀ x y w, f (x + y, w) = f (x, w) + f (y, w)) ∧
    ∀ x z w, f (x, z + w) = f (x, z) + f (x, w)

theorem isBiadditive_def {X Y : Type*} [Add X] [Add Y] (f : X × X → Y) :
    IsBiadditive f =
      ((∀ x y w, f (x + y, w) = f (x, w) + f (y, w)) ∧
        ∀ x z w, f (x, z + w) = f (x, z) + f (x, w)) := by rfl

@[simp, grind =]
theorem isBiadditive_iff {X Y : Type*} [Add X] [Add Y] {f : X × X → Y} :
    IsBiadditive f ↔
      (∀ x y w, f (x + y, w) = f (x, w) + f (y, w)) ∧
        ∀ x z w, f (x, z + w) = f (x, z) + f (x, w) := by exact Iff.rfl

/-- Every bundled two-variable additive monoid homomorphism `X →+ X →+ Y` defines a biadditive map
on `X × X`. -/
theorem isBiadditive_of_addMonoidHom₂ {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    (B : X →+ X →+ Y) :
    IsBiadditive (fun p ↦ B p.1 p.2) :=
  ⟨fun x y w ↦ by simp [map_add], fun x z w ↦ map_add (B x) z w⟩

namespace IsBiadditive

/-- Additivity of a biadditive mapping in its first argument. -/
theorem map_add_left {X Y : Type*} [Add X] [Add Y] {f : X × X → Y}
    (hf : IsBiadditive f) (x y w : X) :
    f (x + y, w) = f (x, w) + f (y, w) := hf.1 x y w

/-- Additivity of a biadditive mapping in its second argument. -/
theorem map_add_right {X Y : Type*} [Add X] [Add Y] {f : X × X → Y}
    (hf : IsBiadditive f) (x z w : X) :
    f (x, z + w) = f (x, z) + f (x, w) := hf.2 x z w

/-- Swapping the two arguments preserves biadditivity. -/
theorem swap {X Y : Type*} [Add X] [Add Y] {f : X × X → Y} (hf : IsBiadditive f) :
    IsBiadditive (fun p ↦ f (p.2, p.1)) :=
  ⟨fun x y w ↦ hf.2 w x y, fun x z w ↦ hf.1 z w x⟩

/-- Bundled `X →+ X →+ Y` additive homomorphism constructed from a biadditive mapping into an
additive commutative group. -/
def toAddMonoidHom₂ {X Y : Type*} [AddCommMonoid X] [AddCommGroup Y]
    {f : X × X → Y} (hf : IsBiadditive f) : X →+ X →+ Y where
  toFun x :=
    { toFun := fun y ↦ f (x, y)
      map_zero' := add_left_cancel (by rw [← hf.2 x 0 0, zero_add, add_zero])
      map_add' := fun z w ↦ hf.2 x z w }
  map_zero' := by
    ext y
    change f (0, y) = 0
    exact add_left_cancel (by rw [← hf.1 0 0 y, zero_add, add_zero])
  map_add' x y := by ext w; exact hf.1 x y w

@[simp, grind =]
theorem toAddMonoidHom₂_apply {X Y : Type*} [AddCommMonoid X] [AddCommGroup Y]
    {f : X × X → Y} (hf : IsBiadditive f) (x y : X) :
    hf.toAddMonoidHom₂ x y = f (x, y) := by rfl

section AddCommMonoid

variable {X Y : Type*} [AddCommMonoid X] [AddCommGroup Y] {f : X × X → Y}

/-- A biadditive map vanishes when its first argument is `0`. -/
theorem map_zero_left (hf : IsBiadditive f) (y : X) : f (0, y) = 0 := by
  change (hf.toAddMonoidHom₂ 0) y = 0; rw [map_zero]; rfl

/-- A biadditive map vanishes when its second argument is `0`. -/
theorem map_zero_right (hf : IsBiadditive f) (x : X) : f (x, 0) = 0 :=
  map_zero (hf.toAddMonoidHom₂ x)

/-- Natural-number scalar homogeneity in the first argument of a biadditive map. -/
theorem map_nsmul_left (hf : IsBiadditive f) (n : ℕ) (x y : X) : f (n • x, y) = n • f (x, y) := by
  change (hf.toAddMonoidHom₂ (n • x)) y = n • (hf.toAddMonoidHom₂ x) y; rw [map_nsmul]; rfl

/-- Natural-number scalar homogeneity in the second argument of a biadditive map. -/
theorem map_nsmul_right (hf : IsBiadditive f) (n : ℕ) (x y : X) : f (x, n • y) = n • f (x, y) :=
  map_nsmul (hf.toAddMonoidHom₂ x) n y

end AddCommMonoid

section AddCommGroup

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {f : X × X → Y}

/-- Negation preservation in the first argument of a biadditive map. -/
theorem map_neg_left (hf : IsBiadditive f) (x y : X) : f (-x, y) = -f (x, y) := by
  change (hf.toAddMonoidHom₂ (-x)) y = -(hf.toAddMonoidHom₂ x) y; rw [map_neg]; rfl

/-- Negation preservation in the second argument of a biadditive map. -/
theorem map_neg_right (hf : IsBiadditive f) (x y : X) : f (x, -y) = -f (x, y) :=
  map_neg (hf.toAddMonoidHom₂ x) y

/-- Subtraction preservation in the first argument of a biadditive map. -/
theorem map_sub_left (hf : IsBiadditive f) (x y w : X) : f (x - y, w) = f (x, w) - f (y, w) := by
  change (hf.toAddMonoidHom₂ (x - y)) w = (hf.toAddMonoidHom₂ x) w - (hf.toAddMonoidHom₂ y) w
  rw [map_sub]; rfl

/-- Subtraction preservation in the second argument of a biadditive map. -/
theorem map_sub_right (hf : IsBiadditive f) (x z w : X) : f (x, z - w) = f (x, z) - f (x, w) :=
  map_sub (hf.toAddMonoidHom₂ x) z w

/-- Integer scalar homogeneity in the first argument of a biadditive map. -/
theorem map_zsmul_left (hf : IsBiadditive f) (n : ℤ) (x y : X) : f (n • x, y) = n • f (x, y) := by
  change (hf.toAddMonoidHom₂ (n • x)) y = n • (hf.toAddMonoidHom₂ x) y; rw [map_zsmul]; rfl

/-- Integer scalar homogeneity in the second argument of a biadditive map. -/
theorem map_zsmul_right (hf : IsBiadditive f) (n : ℤ) (x y : X) : f (x, n • y) = n • f (x, y) :=
  map_zsmul (hf.toAddMonoidHom₂ x) n y

/-- Rational scalar homogeneity in the first argument of a biadditive map between `ℚ`-modules. -/
theorem map_qsmul_left [Module ℚ X] [Module ℚ Y] (hf : IsBiadditive f) (q : ℚ) (x y : X) :
    f (q • x, y) = q • f (x, y) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h_eq : (q.den : ℚ) • f (q • x, y) = (q.den : ℚ) • (q • f (x, y)) := by
    rw [Nat.cast_smul_eq_nsmul ℚ q.den (f (q • x, y)), ← hf.map_nsmul_left,
      ← Nat.cast_smul_eq_nsmul ℚ q.den (q • x), ← mul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul ℚ q.num x, hf.map_zsmul_left,
      ← Int.cast_smul_eq_zsmul ℚ q.num (f (x, y)), ← mul_smul, Rat.den_mul_eq_num]
  simpa [inv_smul_smul₀ hden_ne] using congr_arg ((q.den : ℚ)⁻¹ • ·) h_eq

/-- Rational scalar homogeneity in the second argument of a biadditive map between `ℚ`-modules. -/
theorem map_qsmul_right [Module ℚ X] [Module ℚ Y] (hf : IsBiadditive f) (q : ℚ) (x y : X) :
    f (x, q • y) = q • f (x, y) :=
  hf.swap.map_qsmul_left q y x

/-- Rational real-scalar homogeneity in the first argument of a biadditive map between real vector
spaces. -/
theorem map_rat_smul_left [Module ℝ X] [Module ℝ Y] (hf : IsBiadditive f) (q : ℚ) (x y : X) :
    f ((q : ℝ) • x, y) = (q : ℝ) • f (x, y) := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, mul_div_cancel₀ _ hden_ne]
  have h_eq : (q.den : ℝ) • f ((q : ℝ) • x, y) = (q.den : ℝ) • ((q : ℝ) • f (x, y)) := by
    rw [Nat.cast_smul_eq_nsmul ℝ q.den (f ((q : ℝ) • x, y)), ← hf.map_nsmul_left,
      ← Nat.cast_smul_eq_nsmul ℝ q.den ((q : ℝ) • x), ← mul_smul, hmul,
      Int.cast_smul_eq_zsmul ℝ q.num x, hf.map_zsmul_left,
      ← Int.cast_smul_eq_zsmul ℝ q.num (f (x, y)), ← mul_smul, hmul]
  simpa [inv_smul_smul₀ hden_ne] using congr_arg ((q.den : ℝ)⁻¹ • ·) h_eq

/-- Rational real-scalar homogeneity in the second argument of a biadditive map between real vector
spaces. -/
theorem map_rat_smul_right [Module ℝ X] [Module ℝ Y] (hf : IsBiadditive f) (q : ℚ) (x y : X) :
    f (x, (q : ℝ) • y) = (q : ℝ) • f (x, y) :=
  hf.swap.map_rat_smul_left q y x

end AddCommGroup

end IsBiadditive

/-- Equivalence between `IsBiadditive f` and existence of a bundled `X →+ X →+ Y` homomorphism
representing `f`. -/
theorem isBiadditive_iff_exists_addMonoidHom₂ {X Y : Type*} [AddCommMonoid X] [AddCommGroup Y]
    {f : X × X → Y} :
    IsBiadditive f ↔ ∃ B : X →+ X →+ Y, ∀ x y, f (x, y) = B x y := by
  refine ⟨fun hf ↦ ⟨hf.toAddMonoidHom₂, fun x y ↦ rfl⟩, ?_⟩
  rintro ⟨B, hB⟩
  have hf_eq : f = fun p ↦ B p.1 p.2 := funext fun ⟨x, y⟩ ↦ hB x y
  rw [hf_eq]
  exact isBiadditive_of_addMonoidHom₂ B

/-- Four-variable El-Fassi biadditive defect
`f (x + y, z - w) + f (x - y, z + w) - 2 • f (x, z) + 2 • f (y, w)`. -/
def biadditiveDefect {X Y : Type*} [AddGroup X] [AddCommGroup Y]
    (f : X × X → Y) (x y z w : X) : Y :=
  f (x + y, z - w) + f (x - y, z + w) - 2 • f (x, z) + 2 • f (y, w)

theorem biadditiveDefect_def {X Y : Type*} [AddGroup X] [AddCommGroup Y] (f : X × X → Y) :
    biadditiveDefect f =
      fun x y z w ↦ f (x + y, z - w) + f (x - y, z + w) - 2 • f (x, z) + 2 • f (y, w) := by rfl

@[simp, grind =]
theorem biadditiveDefect_apply {X Y : Type*} [AddGroup X] [AddCommGroup Y]
    (f : X × X → Y) (x y z w : X) :
    biadditiveDefect f x y z w =
      f (x + y, z - w) + f (x - y, z + w) - 2 • f (x, z) + 2 • f (y, w) := by rfl

/-- Every biadditive mapping between additive commutative groups has identically zero four-variable
biadditive defect. -/
theorem IsBiadditive.biadditiveDefect_eq_zero {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X × X → Y} (hf : IsBiadditive f) (x y z w : X) :
    biadditiveDefect f x y z w = 0 := by
  rw [biadditiveDefect_apply, hf.map_add_left, hf.map_sub_left,
    hf.map_sub_right, hf.map_sub_right, hf.map_add_right, hf.map_add_right,
    two_nsmul, two_nsmul]
  abel

/-- Any mapping between real vector spaces whose four-variable El-Fassi biadditive defect vanishes
identically is biadditive. -/
theorem isBiadditive_of_biadditiveDefect_eq_zero {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {f : X × X → Y} (h : ∀ x y z w, biadditiveDefect f x y z w = 0) :
    IsBiadditive f := by
  have h00 : f (0, 0) = 0 := by
    have h0 := h 0 0 0 0
    simp only [biadditiveDefect_apply, add_zero, sub_self, sub_add_cancel] at h0
    have htwo : (2 : ℝ) • f (0, 0) = 0 := by rw [two_smul, h0]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hhalf_add : ∀ u : X, (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • u = u := fun u ↦ by
    rw [← add_smul]; norm_num
  have h0r : ∀ u : X, f (0, u) = 0 := fun u ↦ by
    simpa [biadditiveDefect_apply, h00, hhalf_add u] using
      h 0 0 ((2⁻¹ : ℝ) • u) ((2⁻¹ : ℝ) • u)
  have hl0 : ∀ u : X, f (u, 0) = 0 := fun u ↦ by
    simpa [biadditiveDefect_apply, h00, hhalf_add u] using
      h ((2⁻¹ : ℝ) • u) ((2⁻¹ : ℝ) • u) 0 0
  have hjensen_r : ∀ x z w : X, f (x, z - w) + f (x, z + w) = 2 • f (x, z) := fun x z w ↦ by
    have h1 := h x 0 z w
    simp only [biadditiveDefect_apply, add_zero, sub_zero, h0r w, smul_zero] at h1
    exact sub_eq_zero.mp h1
  have hdouble_r : ∀ x z : X, f (x, z + z) = 2 • f (x, z) := fun x z ↦ by
    simpa [sub_self, hl0 x] using hjensen_r x z z
  have hjensen_l : ∀ x y z : X, f (x + y, z) + f (x - y, z) = 2 • f (x, z) := fun x y z ↦ by
    have h1 := h x y z 0
    simp only [biadditiveDefect_apply, add_zero, sub_zero, hl0 y, smul_zero] at h1
    exact sub_eq_zero.mp h1
  have hdouble_l : ∀ x z : X, f (x + x, z) = 2 • f (x, z) := fun x z ↦ by
    simpa [sub_self, h0r z] using hjensen_l x x z
  refine ⟨fun u v w ↦ ?_, fun x u v ↦ ?_⟩
  · let x := (2⁻¹ : ℝ) • (u + v)
    let y := (2⁻¹ : ℝ) • (u - v)
    have hxy_add : x + y = u := by
      change (2⁻¹ : ℝ) • (u + v) + (2⁻¹ : ℝ) • (u - v) = u
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ u, smul_smul]; norm_num
    have hxy_sub : x - y = v := by
      change (2⁻¹ : ℝ) • (u + v) - (2⁻¹ : ℝ) • (u - v) = v
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
    calc
      f (u + v, w) = f (x + x, w) := by rw [hhalf_add (u + v)]
      _ = 2 • f (x, w) := hdouble_l x w
      _ = f (x + y, w) + f (x - y, w) := (hjensen_l x y w).symm
      _ = f (u, w) + f (v, w) := by rw [hxy_add, hxy_sub]
  · let z := (2⁻¹ : ℝ) • (u + v)
    let w := (2⁻¹ : ℝ) • (v - u)
    have hzw_sub : z - w = u := by
      change (2⁻¹ : ℝ) • (u + v) - (2⁻¹ : ℝ) • (v - u) = u
      have huv : (u + v) - (v - u) = (2 : ℝ) • u := by rw [two_smul]; abel
      rw [← smul_sub, huv, smul_smul]; norm_num
    have hzw_add : z + w = v := by
      change (2⁻¹ : ℝ) • (u + v) + (2⁻¹ : ℝ) • (v - u) = v
      have huv : (u + v) + (v - u) = (2 : ℝ) • v := by rw [two_smul]; abel
      rw [← smul_add, huv, smul_smul]; norm_num
    calc
      f (x, u + v) = f (x, z + z) := by rw [hhalf_add (u + v)]
      _ = 2 • f (x, z) := hdouble_r x z
      _ = f (x, z - w) + f (x, z + w) := (hjensen_r x z w).symm
      _ = f (x, u) + f (x, v) := by rw [hzw_sub, hzw_add]

/-- Characterization of biadditive mappings between real vector spaces by the vanishing of their
four-variable El-Fassi biadditive defect. -/
theorem isBiadditive_iff_biadditiveDefect_eq_zero {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {f : X × X → Y} :
    IsBiadditive f ↔ ∀ x y z w, biadditiveDefect f x y z w = 0 :=
  ⟨fun hf x y z w ↦ hf.biadditiveDefect_eq_zero x y z w, isBiadditive_of_biadditiveDefect_eq_zero⟩

/-- Pointwise convergence of a sequence of mappings implies convergence of their four-variable
biadditive defects. -/
theorem tendsto_biadditiveDefect_of_tendsto {X Y : Type*} [AddGroup X] [NormedAddCommGroup Y]
    {g : ℕ → X × X → Y} {K : X × X → Y}
    (hg : ∀ p, Filter.Tendsto (fun n ↦ g n p) Filter.atTop (nhds (K p)))
    (x y z w : X) :
    Filter.Tendsto (fun n ↦ biadditiveDefect (g n) x y z w)
      Filter.atTop (nhds (biadditiveDefect K x y z w)) := by
  simp_rw [biadditiveDefect_apply, two_nsmul]
  exact (((hg (x + y, z - w)).add (hg (x - y, z + w))).sub
    ((hg (x, z)).add (hg (x, z)))).add ((hg (y, w)).add (hg (y, w)))

/-- Commutation of `biadditiveDefect` with `finDirectOp` for componentwise real-linear
substitutions `p ↦ (c₁ i • p.1, c₂ i • p.2)`. -/
theorem biadditiveDefect_finDirectOp_smul {X Y ι : Type*} [Fintype ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (a c₁ c₂ : ι → ℝ) (g : X × X → Y) (x y z w : X) :
    biadditiveDefect (finDirectOp a (fun i p ↦ (c₁ i • p.1, c₂ i • p.2)) g) x y z w =
      ∑ i, a i • biadditiveDefect g (c₁ i • x) (c₁ i • y) (c₂ i • z) (c₂ i • w) := by
  simp only [biadditiveDefect_apply, finDirectOp_apply, smul_add, smul_sub, two_nsmul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ### Part 4: Infinite-Dimensional Non-Vacuity Benchmark on `ℕ →ᵇ ℝ` -/

private noncomputable def bcfIndicator (k : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ if n = k then (1 : ℝ) else 0) 1
    (fun _ ↦ by split_ifs <;> norm_num)

private lemma bcfIndicator_apply (k n : ℕ) :
    bcfIndicator k n = if n = k then 1 else 0 := rfl

private lemma linearIndependent_bcfIndicator :
    LinearIndependent ℝ bcfIndicator := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h_eval := DFunLike.congr_fun hc i
  simp only [FunLike.coe_zero, Pi.zero_apply, sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, bcfIndicator_apply] at h_eval
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hni ↦ absurd hi hni)] at h_eval
  simpa using h_eval

/-- The Banach space `ℕ →ᵇ ℝ` of bounded real sequences is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_bcf_nat_real :
    ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite bcfIndicator linearIndependent_bcfIndicator

/-- Concrete non-biadditive map `(x, z) ↦ x * z + z ^ 3` on `ℕ →ᵇ ℝ` used as an
infinite-dimensional benchmark for the two-term direct method. -/
noncomputable def bcfCubicPerturb (p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) : ℕ →ᵇ ℝ :=
  p.1 * p.2 + p.2 ^ 3

theorem bcfCubicPerturb_def :
    bcfCubicPerturb = fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2 + p.2 ^ 3 := by rfl

@[simp, grind =]
theorem bcfCubicPerturb_apply (p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :
    bcfCubicPerturb p = p.1 * p.2 + p.2 ^ 3 := by rfl

/-- Concrete non-vacuity benchmark on the infinite-dimensional Banach space `ℕ →ᵇ ℝ`: the
non-biadditive map `bcfCubicPerturb` satisfies all hypotheses of
`existsUnique_fixedPoint_norm_sub_le` with `α = 2`, `β = -2`,
`f₁ (x, z) = (2⁻¹ • x, 2⁻¹ • z)`, and `f₂ (x, z) = (2⁻¹ • x, -2⁻¹ • z)`, and its unique fixed
point is the non-zero biadditive multiplication map `(x, z) ↦ x * z`. -/
theorem bcfCubicPerturb_fixedPoint_benchmark :
    let f₁ : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) :=
      fun p ↦ ((2⁻¹ : ℝ) • p.1, (2⁻¹ : ℝ) • p.2)
    let f₂ : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) :=
      fun p ↦ ((2⁻¹ : ℝ) • p.1, -(2⁻¹ : ℝ) • p.2)
    let μ : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → ℝ := fun p ↦ ‖p.1‖ ^ 3 + ‖p.2‖ ^ 3
    ¬ IsBiadditive bcfCubicPerturb ∧
      (∀ x z, 0 ≤ μ (x, z)) ∧
      (∀ x z,
        ‖bcfCubicPerturb (x, z) - (2 : ℝ) • bcfCubicPerturb (f₁ (x, z)) -
          (-2 : ℝ) • bcfCubicPerturb (f₂ (x, z))‖ ≤ μ (x, z)) ∧
      (∀ x z, Summable (fun n ↦ (boundingOp 2 (-2) f₁ f₂)^[n] μ (x, z))) ∧
      IsBiadditive (fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2) ∧
      (fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2) ≠ 0 ∧
      ∃! K : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ),
        ((∀ x z, K (x, z) = (2 : ℝ) • K (f₁ (x, z)) + (-2 : ℝ) • K (f₂ (x, z))) ∧
          ∀ x z, ‖bcfCubicPerturb (x, z) - K (x, z)‖ ≤ seriesBound 2 (-2) f₁ f₂ μ (x, z)) ∧
        K = fun p ↦ p.1 * p.2 := by
  intro f₁ f₂ μ
  have hnot_biadd : ¬ IsBiadditive bcfCubicPerturb := by
    intro hbi
    have hval := DFunLike.congr_fun (hbi.map_zero_left 1) 0
    simp [bcfCubicPerturb_apply] at hval
  have hμ_nonneg : ∀ x z : ℕ →ᵇ ℝ, 0 ≤ μ (x, z) := fun x z ↦ by positivity
  have hcube_norm : ∀ z : ℕ →ᵇ ℝ, ‖z ^ 3‖ ≤ ‖z‖ ^ 3 := fun z ↦ norm_pow_le' z (by omega)
  have hf_bound : ∀ x z : ℕ →ᵇ ℝ,
      ‖bcfCubicPerturb (x, z) - (2 : ℝ) • bcfCubicPerturb (f₁ (x, z)) -
        (-2 : ℝ) • bcfCubicPerturb (f₂ (x, z))‖ ≤ μ (x, z) := by
    intro x z
    have h_alg : bcfCubicPerturb (x, z) - (2 : ℝ) • bcfCubicPerturb (f₁ (x, z)) -
        (-2 : ℝ) • bcfCubicPerturb (f₂ (x, z)) = (2⁻¹ : ℝ) • z ^ 3 := by
      ext n; simp [bcfCubicPerturb_apply, f₁, f₂]; ring
    rw [h_alg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    calc
      (2⁻¹ : ℝ) * ‖z ^ 3‖ ≤ 1 * ‖z ^ 3‖ :=
        mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
      _ ≤ ‖z‖ ^ 3 := by simpa using hcube_norm z
      _ ≤ ‖x‖ ^ 3 + ‖z‖ ^ 3 := le_add_of_nonneg_left (by positivity)
  have hμ_scale : ∀ p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ),
      boundingOp 2 (-2) f₁ f₂ μ p = (2⁻¹ : ℝ) * μ p := by
    rintro ⟨x, z⟩
    simp only [boundingOp_apply, f₁, f₂, μ, norm_neg, norm_smul, Real.norm_eq_abs]
    norm_num; ring
  obtain ⟨hμ_sum_p, hμ_series_p⟩ :=
    seriesBound_eq_of_boundingOp_eq_mul (by norm_num) (by norm_num) hμ_scale
  have hμ_sum : ∀ x z : ℕ →ᵇ ℝ,
      Summable (fun n ↦ (boundingOp 2 (-2) f₁ f₂)^[n] μ (x, z)) :=
    fun x z ↦ hμ_sum_p (x, z)
  let K₀ : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := fun p ↦ p.1 * p.2
  have hK₀_biadd : IsBiadditive K₀ :=
    ⟨fun x y w ↦ add_mul x y w, fun x z w ↦ mul_add x z w⟩
  have hK₀_ne : K₀ ≠ 0 := by
    intro hzero
    have h1 := DFunLike.congr_fun (congr_fun hzero (1, 1)) 0
    simp [K₀] at h1
  have hK₀_fix : ∀ x z : ℕ →ᵇ ℝ,
      K₀ (x, z) = (2 : ℝ) • K₀ (f₁ (x, z)) + (-2 : ℝ) • K₀ (f₂ (x, z)) := by
    intro x z; ext n; simp [K₀, f₁, f₂]; ring
  have hK₀_err : ∀ x z : ℕ →ᵇ ℝ,
      ‖bcfCubicPerturb (x, z) - K₀ (x, z)‖ ≤ seriesBound 2 (-2) f₁ f₂ μ (x, z) := by
    intro x z
    rw [hμ_series_p (x, z), (by simp [bcfCubicPerturb_apply, K₀] :
      bcfCubicPerturb (x, z) - K₀ (x, z) = z ^ 3), (by norm_num : ((1 : ℝ) - 2⁻¹)⁻¹ = 2)]
    have hx0 : 0 ≤ ‖x‖ ^ 3 := by positivity
    have hz0 : 0 ≤ ‖z‖ ^ 3 := by positivity
    linarith [hcube_norm z]
  obtain ⟨K, hK_spec, hK_uniq⟩ :=
    existsUnique_fixedPoint_norm_sub_le hμ_nonneg hf_bound hμ_sum
  have hK_eq_K₀ : K = K₀ := (hK_uniq K₀ ⟨hK₀_fix, hK₀_err⟩).symm
  refine ⟨hnot_biadd, hμ_nonneg, hf_bound, hμ_sum, hK₀_biadd, hK₀_ne, ?_⟩
  refine ⟨K, ⟨hK_spec, hK_eq_K₀⟩, ?_⟩
  rintro K' ⟨hK'_spec, _⟩
  exact hK_uniq K' hK'_spec

end Papers.arxiv_2406_15389
