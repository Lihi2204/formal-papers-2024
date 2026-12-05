module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Tanimoto, "Best Simultaneous
   Approximation of Functions and a Generalized Minimax Theorem", arXiv:2404.12662 (v1),
   https://arxiv.org/abs/2404.12662v1. Original paper copyright (c) 2024 Shinji Tanimoto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2404_12662.UniformCharacterization

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.Embedding

/-!
# Inner-Product BSA Characterization and Strong Unicity for Haar Subspaces

This module formalizes under standard Lean axioms Section 3 of Shinji Tanimoto, *Best
Simultaneous Approximation of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`).

When the target normed space `Y` is a real inner product space, minimizing the weighted pointwise
error functional `f ↦ ∑ i, lam i * ‖F (a i) (x i) - f (x i)‖` over a subspace `H ⊆ C(X, Y)` is
equivalent to each directional scalar map
`t ↦ ∑ i, lam i * ‖F (a i) (x i) - fStar (x i) + t • f (x i)‖` attaining its global minimum on `ℝ`
at `t = 0`. Because full simultaneous uniform-error attainment forces all active pointwise residual
norms `‖F (a i) (x i) - fStar (x i)‖` to share the common value `maxUniformError F fStar`, either
all active residuals vanish (when the optimal error is `0`) or all active residuals have strictly
positive norm `maxUniformError F fStar > 0`. In both regimes, weighted pointwise norm optimality is
equivalent to the orthogonality relation
`∑ i, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0` for all `f ∈ H`, yielding the
inner-product characterization of uniform best simultaneous approximation.

Specializing to real-valued continuous functions `C(X, ℝ)` and an `n`-dimensional Haar subspace
`H ⊆ C(X, ℝ)` (`n ≥ 1`), we establish the Lagrange interpolation equivalence and the explicit
one-dimensional (`g x ≠ 0`) and two-dimensional (`f x * g y ≠ f y * g x` for `x ≠ y`) spanning
criteria, followed by the strong unicity theorem: whenever `fStar ∈ H` admits `k` (`1 ≤ k ≤ n + 1`)
distinct extremal points `x : Fin k → X` with nonzero simultaneous error `maxUniformError F fStar`,
necessarily `k = n + 1` and there exists `γ > 0` such that
`maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h` for every `h ∈ H`. Strong unicity
implies strict uniqueness and Lipschitz stability of the best simultaneous approximation. We also
provide a concrete non-degenerate two-function, two-dimensional Haar benchmark on `[-1, 1]` and a
sharpness counterexample showing that strong unicity fails if distinctness of the extremal nodes is
dropped.

## Main declarations

* `Papers.arxiv_2404_12662.forall_le_sum_norm_sub_iff_forall_line_min` and
  `Papers.arxiv_2404_12662.forall_le_sum_norm_sub_iff_isMinOn_zero`: line-minimization
  reformulation of weighted pointwise error optimality along `t ↦ fStar - t • f`.
* `Papers.arxiv_2404_12662.min_sum_norm_iff_sum_inner_eq_zero`,
  `Papers.arxiv_2404_12662.isUniformBSA_of_inner_posSimplexWeight`,
  `Papers.arxiv_2404_12662.isUniformBSA_inner_iff_exists_posSimplexWeight`, and
  `Papers.arxiv_2404_12662.isUniformBSA_real_iff_exists_posSimplexWeight`: inner-product and
  scalar orthogonality characterizations of uniform BSA in `C(X, Y)` and `C(X, ℝ)`.
* `Papers.arxiv_2404_12662.isHaarSubspace_iff_finrank_and_existsUnique_eval`,
  `Papers.arxiv_2404_12662.isHaarSubspace_iff_existsUnique_eval_of_exists_injective`,
  `Papers.arxiv_2404_12662.isHaarSubspace_span_singleton_iff`,
  `Papers.arxiv_2404_12662.isHaarSubspace_one_iff_exists_span`,
  `Papers.arxiv_2404_12662.isHaarSubspace_span_pair_iff`, and
  `Papers.arxiv_2404_12662.isHaarSubspace_two_iff_exists_span_pair`: Lagrange interpolation and
  explicit `1`-dimensional and `2`-dimensional Haar subspace characterizations.
* `Papers.arxiv_2404_12662.eq_succ_of_isHaarSubspace_orth_extremal`,
  `Papers.arxiv_2404_12662.exists_strongUnicity_of_isHaarSubspace`, and
  `Papers.arxiv_2404_12662.exists_strongUnicity_mul_of_isHaarSubspace`: forced `(n + 1)`-point
  signature cardinality and the strong unicity theorem for Haar subspaces in `C(X, ℝ)`.
* `Papers.arxiv_2404_12662.isUniformBSA_of_strongUnicity`,
  `Papers.arxiv_2404_12662.eq_of_strongUnicity_of_isUniformBSA`,
  `Papers.arxiv_2404_12662.norm_sub_le_of_strongUnicity`, and
  `Papers.arxiv_2404_12662.strongUnicity_one_of_maxUniformError_eq_zero`: uniqueness,
  quantitative error stability, and complementary zero-error strong unicity.
* `Papers.arxiv_2404_12662.strongUnicityBenchmark_nonvacuous` and
  `Papers.arxiv_2404_12662.not_exists_strongUnicity_without_injective`: intended-domain `n = 2`
  two-function Haar benchmark on `[-1, 1]` and counterexample without distinct extremal nodes.

## Source correspondence

* Section 3, directional line-minimization equivalence (`main.tex`, lines 182–187):
  `forall_le_sum_norm_sub_iff_forall_line_min`, `forall_le_sum_norm_sub_iff_isMinOn_zero`, and
  `min_sum_norm_iff_sum_inner_eq_zero`.
* Section 3, Corollary 3 (`main.tex`, lines 189–196): `isUniformBSA_of_inner_posSimplexWeight`,
  `isUniformBSA_inner_iff_exists_posSimplexWeight`, and
  `isUniformBSA_real_iff_exists_posSimplexWeight`.
* Section 3, Haar subspace definition and low-dimensional characterizations (`main.tex`, lines
  199–208): `isHaarSubspace_iff_finrank_and_existsUnique_eval`,
  `isHaarSubspace_iff_existsUnique_eval_of_exists_injective`,
  `isHaarSubspace_span_singleton_iff`, `isHaarSubspace_one_iff_exists_span`,
  `isHaarSubspace_span_pair_iff`, and `isHaarSubspace_two_iff_exists_span_pair`.
* Section 3, Theorem 4 and proof (`main.tex`, lines 213–252):
  `eq_succ_of_isHaarSubspace_orth_extremal`, `exists_strongUnicity_of_isHaarSubspace`, and
  `exists_strongUnicity_mul_of_isHaarSubspace`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2404_12662

/-! ### Inner-product variational characterization of uniform BSA -/

/-- Weighted pointwise norm optimality of `fStar ∈ H` over a subspace `H ⊆ C(X, Y)` is equivalent
to the real-variable function `t ↦ ∑ i, lam i * ‖F (a i) (x i) - fStar (x i) + t • f (x i)‖`
attaining its minimum over `ℝ` at `t = 0` for every `f ∈ H`. -/
theorem forall_le_sum_norm_sub_iff_forall_line_min {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : A → C(X, Y)} {H : Submodule ℝ C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {k : ℕ} (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ) :
    (∀ f ∈ H,
      (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
        ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖) ↔
      ∀ f ∈ H, ∀ t : ℝ,
        (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
          ∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i) + t • f (x i)‖ := by
  constructor
  · intro hmin f hf t
    have hmem : fStar - t • f ∈ H := H.sub_mem hfStar (H.smul_mem t hf)
    refine (hmin (fStar - t • f) hmem).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, sub_sub_eq_add_sub, add_sub_right_comm]
  · intro hline f hf
    have hmem : fStar - f ∈ H := H.sub_mem hfStar hf
    refine (hline (fStar - f) hmem 1).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_smul, ContinuousMap.sub_apply, sub_add_sub_cancel]

/-- Reformulation of `forall_le_sum_norm_sub_iff_forall_line_min` using `IsMinOn` on `Set.univ` at
`0 : ℝ`. -/
theorem forall_le_sum_norm_sub_iff_isMinOn_zero {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : A → C(X, Y)} {H : Submodule ℝ C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {k : ℕ} (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ) :
    (∀ f ∈ H,
      (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
        ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖) ↔
      ∀ f ∈ H, IsMinOn
        (fun t : ℝ ↦ ∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i) + t • f (x i)‖)
        Set.univ 0 := by
  rw [forall_le_sum_norm_sub_iff_forall_line_min hfStar a x lam]
  refine forall₂_congr fun f _ ↦ ?_
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, zero_smul, add_zero,
    forall_true_left]

/-- In a real inner product space `Y`, when all active pointwise residuals
`F (a i) (x i) - fStar (x i)` share a common nonnegative norm `δ` and the weights `lam` are
nonnegative, minimizing `f ↦ ∑ i, lam i * ‖F (a i) (x i) - f (x i)‖` over a subspace `H` at
`fStar ∈ H` is equivalent to the orthogonality condition
`∑ i, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0` for all `f ∈ H`. -/
theorem min_sum_norm_iff_sum_inner_eq_zero {X Y A : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : A → C(X, Y)} {H : Submodule ℝ C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {k : ℕ} {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hnorm : ∀ i : Fin k, ‖F (a i) (x i) - fStar (x i)‖ = δ) :
    (∀ f ∈ H,
      (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
        ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖) ↔
      ∀ f ∈ H, ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0 := by
  let y : Fin k → Y := fun i ↦ F (a i) (x i) - fStar (x i)
  rcases eq_or_lt_of_le hδ_nonneg with rfl | hδ_pos
  · have hy0 : ∀ i : Fin k, y i = 0 := fun i ↦ norm_eq_zero.mp (hnorm i)
    constructor
    · intro _ f _
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change lam i * ⟪y i, f (x i)⟫ = 0
      rw [hy0 i, inner_zero_left, mul_zero]
    · intro _ f _
      have hlhs : ∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hnorm i, mul_zero]
      rw [hlhs]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (norm_nonneg _)
  · constructor
    · intro hmin
      have hline := (forall_le_sum_norm_sub_iff_forall_line_min hfStar a x lam).mp hmin
      have hnonneg : ∀ f ∈ H, 0 ≤ ∑ i : Fin k, lam i * ⟪y i, f (x i)⟫ := by
        intro f hf
        set S : ℝ := ∑ i : Fin k, lam i * ⟪y i, f (x i)⟫
        set C : ℝ := ∑ i : Fin k, lam i * ‖f (x i)‖ ^ 2
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _)
        have hquad : ∀ t : ℝ, 0 < t → 0 ≤ 2 * S + t * C := by
          intro t ht
          have hpt : ∀ i : Fin k,
              lam i * (2 * δ * (‖y i + t • f (x i)‖ - δ)) ≤
                lam i * (2 * t * ⟪y i, f (x i)⟫ + t ^ 2 * ‖f (x i)‖ ^ 2) := by
            intro i
            refine mul_le_mul_of_nonneg_left ?_ (hlam i)
            have hsq_alg :
                2 * δ * (‖y i + t • f (x i)‖ - δ) ≤ ‖y i + t • f (x i)‖ ^ 2 - δ ^ 2 := by
              have hnonneg_sq : 0 ≤ (‖y i + t • f (x i)‖ - δ) ^ 2 := sq_nonneg _
              linarith
            have hexpand :
                ‖y i + t • f (x i)‖ ^ 2 - δ ^ 2 =
                  2 * t * ⟪y i, f (x i)⟫ + t ^ 2 * ‖f (x i)‖ ^ 2 := by
              have hy_norm : ‖y i‖ = δ := hnorm i
              rw [norm_add_sq_real, hy_norm, inner_smul_right, norm_smul,
                Real.norm_of_nonneg ht.le]
              ring
            linarith
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
          have hlhs_nonneg :
              0 ≤ ∑ i : Fin k, lam i * (2 * δ * (‖y i + t • f (x i)‖ - δ)) := by
            have hrewrite :
                (∑ i : Fin k, lam i * (2 * δ * (‖y i + t • f (x i)‖ - δ))) =
                  2 * δ * ((∑ i : Fin k, lam i * ‖y i + t • f (x i)‖) -
                    ∑ i : Fin k, lam i * ‖y i‖) := by
              rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hy_norm : ‖y i‖ = δ := hnorm i
              rw [hy_norm]
              ring
            rw [hrewrite]
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (hline f hf t))
          have hrhs_eq :
              (∑ i : Fin k, lam i * (2 * t * ⟪y i, f (x i)⟫ + t ^ 2 * ‖f (x i)‖ ^ 2)) =
                t * (2 * S + t * C) := by
            dsimp [S, C]
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have ht_prod : 0 ≤ t * (2 * S + t * C) := by linarith
          exact nonneg_of_mul_nonneg_right ht_prod ht
        by_contra hlt
        push Not at hlt
        let t₀ : ℝ := -S / (C + 1)
        have hCp1 : 0 < C + 1 := by linarith
        have ht₀_pos : 0 < t₀ := div_pos (neg_pos.mpr hlt) hCp1
        have hval := hquad t₀ ht₀_pos
        have ht₀C : t₀ * C ≤ -S := by
          dsimp [t₀]
          rw [div_mul_eq_mul_div, div_le_iff₀ hCp1]
          nlinarith
        linarith
      intro f hf
      have h1 : 0 ≤ ∑ i : Fin k, lam i * ⟪y i, f (x i)⟫ := hnonneg f hf
      have h2 : 0 ≤ ∑ i : Fin k, lam i * ⟪y i, (-f) (x i)⟫ := hnonneg (-f) (H.neg_mem hf)
      have hneg :
          (∑ i : Fin k, lam i * ⟪y i, (-f) (x i)⟫) =
            -(∑ i : Fin k, lam i * ⟪y i, f (x i)⟫) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousMap.neg_apply, inner_neg_right, mul_neg]
      linarith
    · intro horth f hf
      have hdiff_mem : fStar - f ∈ H := H.sub_mem hfStar hf
      have horth_diff : ∑ i : Fin k, lam i * ⟪y i, (fStar - f) (x i)⟫ = 0 :=
        horth (fStar - f) hdiff_mem
      have hcs_each : ∀ i : Fin k,
          lam i * δ ^ 2 + lam i * ⟪y i, (fStar - f) (x i)⟫ ≤
            δ * (lam i * ‖F (a i) (x i) - f (x i)‖) := by
        intro i
        have hdecomp : y i + (fStar - f) (x i) = F (a i) (x i) - f (x i) := by
          dsimp [y]
          exact sub_add_sub_cancel _ _ _
        have hcs : ⟪y i, F (a i) (x i) - f (x i)⟫ ≤ δ * ‖F (a i) (x i) - f (x i)‖ := by
          calc
            ⟪y i, F (a i) (x i) - f (x i)⟫ ≤ ‖y i‖ * ‖F (a i) (x i) - f (x i)‖ :=
              real_inner_le_norm _ _
            _ = δ * ‖F (a i) (x i) - f (x i)‖ := by rw [hnorm i]
        have hexp : ⟪y i, F (a i) (x i) - f (x i)⟫ = δ ^ 2 + ⟪y i, (fStar - f) (x i)⟫ := by
          rw [← hdecomp, inner_add_right, real_inner_self_eq_norm_sq, hnorm i]
        have hmul := mul_le_mul_of_nonneg_left (hexp ▸ hcs) (hlam i)
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs_each i
      rw [Finset.sum_add_distrib, horth_diff, add_zero, ← Finset.mul_sum] at hsum
      have hlhs_eq :
          (∑ i : Fin k, lam i * δ ^ 2) =
            δ * ∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hnorm i]
        ring
      rw [hlhs_eq] at hsum
      exact le_of_mul_le_mul_left hsum hδ_pos

/-- Sufficiency direction of the inner-product BSA characterization: if positive simplex weights
`lam`, parameters `a : Fin k → A`, and evaluation points `x : Fin k → X` satisfy the orthogonality
relation and full simultaneous error attainment at `fStar ∈ H`, then `fStar` is a uniform BSA. -/
theorem isUniformBSA_of_inner_posSimplexWeight {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, Y)} (hF : Continuous F)
    {H : Submodule ℝ C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {k : ℕ} {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ}
    (hlam : IsPosSimplexWeight lam)
    (horth : ∀ f ∈ H, ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0)
    (hatt : ∀ i : Fin k,
      ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxUniformError F fStar) :
    IsUniformBSA H F fStar := by
  have hnorm : ∀ i : Fin k, ‖F (a i) (x i) - fStar (x i)‖ = maxUniformError F fStar :=
    fun i ↦ (hatt i).1.trans (hatt i).2
  have hmin := (min_sum_norm_iff_sum_inner_eq_zero hfStar (fun i ↦ (hlam.pos i).le)
    (maxUniformError_nonneg F fStar) hnorm).mpr horth
  exact isUniformBSA_of_posSimplexWeight hF hfStar hlam hmin hatt

/-- Inner-product characterization of uniform best simultaneous approximation in `C(X, Y)` from an
`n`-dimensional subspace `H`: when `Y` is a real inner product space, `fStar ∈ H` is a uniform BSA
to a continuous family `F : A → C(X, Y)` if and only if there exist `1 ≤ k ≤ n + 1` parameters
`a : Fin k → A`, evaluation points `x : Fin k → X`, and positive simplex weights `lam : Fin k → ℝ`
such that `∑ i, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0` for all `f ∈ H` and every
pair `(a i, x i)` attains both `‖F (a i) - fStar‖` and `maxUniformError F fStar`. -/
theorem isUniformBSA_inner_iff_exists_posSimplexWeight {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F)
    {H : Submodule ℝ C(X, Y)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : C(X, Y)} (hfStar : fStar ∈ H) :
    IsUniformBSA H F fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0) ∧
          (∀ i : Fin k,
            ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
              ‖F (a i) - fStar‖ = maxUniformError F fStar) := by
  rw [isUniformBSA_iff_exists_posSimplexWeight hF hn hfStar]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine exists₃_congr fun a x lam ↦ and_congr_right fun hlam ↦ ?_
  refine and_congr_left fun hatt ↦ ?_
  exact min_sum_norm_iff_sum_inner_eq_zero hfStar (fun i ↦ (hlam.pos i).le)
    (maxUniformError_nonneg F fStar) (fun i ↦ (hatt i).1.trans (hatt i).2)

/-- Scalar specialization (`Y = ℝ`) of the inner-product BSA characterization in `C(X, ℝ)` written
directly in terms of real multiplication `(F (a i) (x i) - fStar (x i)) * f (x i)`. -/
theorem isUniformBSA_real_iff_exists_posSimplexWeight {X A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, ℝ)} (hF : Continuous F)
    {H : Submodule ℝ C(X, ℝ)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : C(X, ℝ)} (hfStar : fStar ∈ H) :
    IsUniformBSA H F fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            ∑ i : Fin k, lam i * ((F (a i) (x i) - fStar (x i)) * f (x i)) = 0) ∧
          (∀ i : Fin k,
            ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
              ‖F (a i) - fStar‖ = maxUniformError F fStar) := by
  rw [isUniformBSA_inner_iff_exists_posSimplexWeight hF hn hfStar]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine exists₃_congr fun a x lam ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun f _ ↦ ?_
  have hinner : ∀ i : Fin k,
      ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ =
        (F (a i) (x i) - fStar (x i)) * f (x i) := by
    intro i
    simp [mul_comm]
  simp_rw [hinner]

/-! ### Haar subspace interpolation and low-dimensional characterizations -/

/-- Basis-free Lagrange interpolation characterization of `ContinuousMap.IsHaarSubspace`: a
subspace `H ⊆ C(X, ℝ)` is an `n`-dimensional Haar subspace if and only if `H` is finite-dimensional
of dimension `n` and every `n`-tuple of values on `n` distinct points in `X` has a unique
interpolant in `H`. -/
theorem isHaarSubspace_iff_finrank_and_existsUnique_eval {X : Type*} [TopologicalSpace X]
    (H : Submodule ℝ C(X, ℝ)) (n : ℕ) :
    ContinuousMap.IsHaarSubspace H n ↔
      FiniteDimensional ℝ H ∧ Module.finrank ℝ H = n ∧
        ∀ x : Fin n → X, Function.Injective x →
          ∀ r : Fin n → ℝ, ∃! f : H, ∀ k : Fin n, f.1 (x k) = r k := by
  constructor
  · intro hHaar
    let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
    have hdim : Module.finrank ℝ H = n := hHaar.finrank_eq
    let b : Module.Basis (Fin n) ℝ H := Module.finBasisOfFinrankEq ℝ H hdim
    exact ⟨hHaar.finiteDimensional, hdim,
      (ContinuousMap.isHaarSubspace_iff_existsUnique_eval b).mp hHaar⟩
  · rintro ⟨hfd, hdim, hinterp⟩
    let _ : FiniteDimensional ℝ H := hfd
    let b : Module.Basis (Fin n) ℝ H := Module.finBasisOfFinrankEq ℝ H hdim
    exact (ContinuousMap.isHaarSubspace_iff_existsUnique_eval b).mpr hinterp

/-- When `X` contains at least `n` distinct points, unique Lagrange interpolation at every `n`
distinct points in `X` already forces `H ≃ₗ[ℝ] (Fin n → ℝ)` and is equivalent to
`ContinuousMap.IsHaarSubspace H n`. -/
theorem isHaarSubspace_iff_existsUnique_eval_of_exists_injective {X : Type*} [TopologicalSpace X]
    {H : Submodule ℝ C(X, ℝ)} {n : ℕ} (hX : ∃ x₀ : Fin n → X, Function.Injective x₀) :
    ContinuousMap.IsHaarSubspace H n ↔
      ∀ x : Fin n → X, Function.Injective x →
        ∀ r : Fin n → ℝ, ∃! f : H, ∀ k : Fin n, f.1 (x k) = r k := by
  rw [isHaarSubspace_iff_finrank_and_existsUnique_eval]
  refine ⟨fun h ↦ h.2.2, fun hinterp ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hX
  have hbij : Function.Bijective (ContinuousMap.haarEvalLinearMap H x₀) := by
    rw [Function.bijective_iff_existsUnique]
    intro r
    simpa [funext_iff] using hinterp x₀ hx₀ r
  let e : H ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective (ContinuousMap.haarEvalLinearMap H x₀) hbij
  have hfd : FiniteDimensional ℝ H := Module.Finite.equiv e.symm
  have hdim : Module.finrank ℝ H = n := by simpa using e.finrank_eq
  exact ⟨hfd, hdim, hinterp⟩

/-- On a nonempty space `X`, the span `ℝ ∙ g` of `g : C(X, ℝ)` is a `1`-dimensional Haar subspace
if and only if `g` vanishes nowhere on `X`. -/
theorem isHaarSubspace_span_singleton_iff {X : Type*} [TopologicalSpace X] [Nonempty X]
    {g : C(X, ℝ)} :
    ContinuousMap.IsHaarSubspace (ℝ ∙ g) 1 ↔ ∀ x : X, g x ≠ 0 := by
  constructor
  · intro hHaar x
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hdim := hHaar.finrank_eq
      rw [Submodule.span_zero_singleton, finrank_bot] at hdim
      omega
    obtain ⟨j, hj⟩ := hHaar.2 (Submodule.mem_span_singleton_self g) hg0
      (Function.injective_of_subsingleton (fun _ : Fin 1 ↦ x))
    exact hj
  · intro hg
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hg0 : g ≠ 0 := fun h ↦ hg x₀ (by simp [h])
    have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ g) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_zero] at hc
      intro i
      rw [Subsingleton.elim i 0]
      exact hc.resolve_right hg0
    have hrange : Set.range (fun _ : Fin 1 ↦ g) = {g} := Set.range_const
    let b : Module.Basis (Fin 1) ℝ (ℝ ∙ g) :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℝ) hrange))
    refine ContinuousMap.isHaarSubspace_iff.mpr ⟨⟨b.equivFun⟩, ?_⟩
    intro v hv hv0 z _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv0 (zero_smul ℝ g)
    exact ⟨0, mul_ne_zero hc0 (hg (z 0))⟩

/-- On a nonempty space `X`, a subspace `H ⊆ C(X, ℝ)` is a `1`-dimensional Haar subspace if and
only if it is spanned by a function `g : C(X, ℝ)` that vanishes nowhere on `X`. -/
theorem isHaarSubspace_one_iff_exists_span {X : Type*} [TopologicalSpace X] [Nonempty X]
    {H : Submodule ℝ C(X, ℝ)} :
    ContinuousMap.IsHaarSubspace H 1 ↔
      ∃ g : C(X, ℝ), (∀ x : X, g x ≠ 0) ∧ H = ℝ ∙ g := by
  constructor
  · intro hHaar
    let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
    let b : Module.Basis (Fin 1) ℝ H := Module.finBasisOfFinrankEq ℝ H hHaar.finrank_eq
    let g : C(X, ℝ) := (b 0).1
    have hspan : H = ℝ ∙ g := by
      apply le_antisymm
      · intro v hv
        have hv_eq := b.sum_repr ⟨v, hv⟩
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hv_eq
        have hval := congrArg Subtype.val hv_eq
        change (b.repr ⟨v, hv⟩ 0) • g = v at hval
        exact hval ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (b 0).2
    rw [hspan] at hHaar
    exact ⟨g, isHaarSubspace_span_singleton_iff.mp hHaar, hspan⟩
  · rintro ⟨g, hg, rfl⟩
    exact isHaarSubspace_span_singleton_iff.mpr hg

/-- On a space `X` with at least two distinct points (`[Nontrivial X]`), `Submodule.span ℝ {f, g}`
is a `2`-dimensional Haar subspace of `C(X, ℝ)` if and only if `f x * g y ≠ f y * g x` whenever
`x ≠ y`. -/
theorem isHaarSubspace_span_pair_iff {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {f g : C(X, ℝ)} :
    ContinuousMap.IsHaarSubspace (Submodule.span ℝ {f, g}) 2 ↔
      ∀ ⦃x y : X⦄, x ≠ y → f x * g y ≠ f y * g x := by
  constructor
  · intro hHaar x y hxy heq
    let _ : FiniteDimensional ℝ (Submodule.span ℝ {f, g}) := hHaar.finiteDimensional
    let b : Module.Basis (Fin 2) ℝ (Submodule.span ℝ {f, g}) :=
      Module.finBasisOfFinrankEq ℝ _ hHaar.finrank_eq
    have hinj : Function.Injective ![x, y] := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy hij).elim
      · exact (hxy hij.symm).elim
      · rfl
    have hinterp := (ContinuousMap.isHaarSubspace_iff_existsUnique_eval b).mp hHaar ![x, y] hinj
    obtain ⟨w₁, hw₁, -⟩ := hinterp ![1, 0]
    obtain ⟨w₂, hw₂, -⟩ := hinterp ![0, 1]
    obtain ⟨a₁, b₁, hw₁_eq⟩ := Submodule.mem_span_pair.mp w₁.2
    obtain ⟨a₂, b₂, hw₂_eq⟩ := Submodule.mem_span_pair.mp w₂.2
    have hw₁x : a₁ * f x + b₁ * g x = 1 := by
      have h0 := hw₁ 0
      simp only [Matrix.cons_val_zero] at h0
      rw [← hw₁_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at h0
      exact h0
    have hw₁y : a₁ * f y + b₁ * g y = 0 := by
      have h1 := hw₁ 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [← hw₁_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have hw₂x : a₂ * f x + b₂ * g x = 0 := by
      have h0 := hw₂ 0
      simp only [Matrix.cons_val_zero] at h0
      rw [← hw₂_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at h0
      exact h0
    have hw₂y : a₂ * f y + b₂ * g y = 1 := by
      have h1 := hw₂ 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [← hw₂_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have hdet :
        (a₁ * f x + b₁ * g x) * (a₂ * f y + b₂ * g y) -
            (a₁ * f y + b₁ * g y) * (a₂ * f x + b₂ * g x) =
          (a₁ * b₂ - b₁ * a₂) * (f x * g y - f y * g x) := by
      ring
    rw [hw₁x, hw₂y, hw₁y, hw₂x, heq, sub_self, mul_zero] at hdet
    norm_num at hdet
  · intro hfg
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    have hli : LinearIndependent ℝ ![f, g] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hc
      have hcx : c 0 * f x₀ + c 1 * g x₀ = 0 := by
        simpa using DFunLike.congr_fun hc x₀
      have hcy : c 0 * f y₀ + c 1 * g y₀ = 0 := by
        simpa using DFunLike.congr_fun hc y₀
      have hdet_ne : f x₀ * g y₀ - f y₀ * g x₀ ≠ 0 := sub_ne_zero.mpr (hfg hxy₀)
      have hc0 : c 0 * (f x₀ * g y₀ - f y₀ * g x₀) = 0 := by
        calc
          c 0 * (f x₀ * g y₀ - f y₀ * g x₀) =
              (c 0 * f x₀ + c 1 * g x₀) * g y₀ - (c 0 * f y₀ + c 1 * g y₀) * g x₀ := by ring
          _ = 0 := by rw [hcx, hcy]; ring
      have hc1 : c 1 * (f x₀ * g y₀ - f y₀ * g x₀) = 0 := by
        calc
          c 1 * (f x₀ * g y₀ - f y₀ * g x₀) =
              f x₀ * (c 0 * f y₀ + c 1 * g y₀) - f y₀ * (c 0 * f x₀ + c 1 * g x₀) := by ring
          _ = 0 := by rw [hcx, hcy]; ring
      intro i
      fin_cases i
      · exact (mul_eq_zero.mp hc0).resolve_right hdet_ne
      · exact (mul_eq_zero.mp hc1).resolve_right hdet_ne
    have hrange : Set.range ![f, g] = {f, g} := by
      ext u
      simp [or_comm]
    let b : Module.Basis (Fin 2) ℝ (Submodule.span ℝ {f, g}) :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℝ) hrange))
    refine ContinuousMap.isHaarSubspace_iff.mpr ⟨⟨b.equivFun⟩, ?_⟩
    intro v hv hv0 z hz
    by_contra! hall
    obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hv
    have hz01 : z 0 ≠ z 1 := hz.ne (by decide)
    have hdet_ne : f (z 0) * g (z 1) - f (z 1) * g (z 0) ≠ 0 := sub_ne_zero.mpr (hfg hz01)
    have hvz0 : c₀ * f (z 0) + c₁ * g (z 0) = 0 := by simpa using hall 0
    have hvz1 : c₀ * f (z 1) + c₁ * g (z 1) = 0 := by simpa using hall 1
    have hc₀ : c₀ = 0 := by
      have hmul : c₀ * (f (z 0) * g (z 1) - f (z 1) * g (z 0)) = 0 := by
        calc
          c₀ * (f (z 0) * g (z 1) - f (z 1) * g (z 0)) =
              (c₀ * f (z 0) + c₁ * g (z 0)) * g (z 1) -
                (c₀ * f (z 1) + c₁ * g (z 1)) * g (z 0) := by ring
          _ = 0 := by rw [hvz0, hvz1]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
    have hc₁ : c₁ = 0 := by
      have hmul : c₁ * (f (z 0) * g (z 1) - f (z 1) * g (z 0)) = 0 := by
        calc
          c₁ * (f (z 0) * g (z 1) - f (z 1) * g (z 0)) =
              f (z 0) * (c₀ * f (z 1) + c₁ * g (z 1)) -
                f (z 1) * (c₀ * f (z 0) + c₁ * g (z 0)) := by ring
          _ = 0 := by rw [hvz0, hvz1]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
    exact hv0 (by simp [hc₀, hc₁])

/-- On a space `X` with at least two distinct points (`[Nontrivial X]`), a subspace `H ⊆ C(X, ℝ)` is
a `2`-dimensional Haar subspace if and only if `H = Submodule.span ℝ {f, g}` for some `f, g`
satisfying `f x * g y ≠ f y * g x` whenever `x ≠ y`. -/
theorem isHaarSubspace_two_iff_exists_span_pair {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {H : Submodule ℝ C(X, ℝ)} :
    ContinuousMap.IsHaarSubspace H 2 ↔
      ∃ f g : C(X, ℝ), (∀ ⦃x y : X⦄, x ≠ y → f x * g y ≠ f y * g x) ∧
        H = Submodule.span ℝ {f, g} := by
  constructor
  · intro hHaar
    let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
    let b : Module.Basis (Fin 2) ℝ H := Module.finBasisOfFinrankEq ℝ H hHaar.finrank_eq
    let f : C(X, ℝ) := (b 0).1
    let g : C(X, ℝ) := (b 1).1
    have hspan : H = Submodule.span ℝ {f, g} := by
      apply le_antisymm
      · intro v hv
        have hv_eq := b.sum_repr ⟨v, hv⟩
        rw [Fin.sum_univ_two] at hv_eq
        have hval := congrArg Subtype.val hv_eq
        change (b.repr ⟨v, hv⟩ 0) • f + (b.repr ⟨v, hv⟩ 1) • g = v at hval
        exact hval ▸ Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
      · rw [Submodule.span_le]
        rintro u (rfl | rfl)
        · exact (b 0).2
        · exact (b 1).2
    rw [hspan] at hHaar
    exact ⟨f, g, isHaarSubspace_span_pair_iff.mp hHaar, hspan⟩
  · rintro ⟨f, g, hfg, rfl⟩
    exact isHaarSubspace_span_pair_iff.mpr hfg

/-! ### Strong unicity theorem for Haar subspaces -/

/-- Continuity of finite supremum `u ↦ s.sup' hs (fun i ↦ φ i u)` on a topological space. -/
private theorem continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → α → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun u : α ↦ s.sup' hs (fun i ↦ φ i u)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa [Finset.sup'_singleton] using hφ i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    have hi : Continuous (φ i) := hφ i (Finset.mem_cons_self i t)
    have ht_cont : Continuous (fun u : α ↦ t.sup' ht (fun j ↦ φ j u)) :=
      ih fun j hj ↦ hφ j (Finset.mem_cons_of_mem hj)
    have heq : (fun u : α ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit) (fun j ↦ φ j u)) =
        fun u : α ↦ max (φ i u) (t.sup' ht (fun j ↦ φ j u)) := by
      ext u
      exact Finset.sup'_cons ht _
    rw [heq]
    exact hi.max ht_cont

/-- If `fStar` in an `n`-dimensional Haar subspace `H ⊆ C(X, ℝ)` satisfies the inner-product
orthogonality and extremal conditions at `k` (`1 ≤ k ≤ n + 1`) distinct points `x : Fin k → X` on a
space `X` with at least `n + 1` elements, and the common extremal error `maxUniformError F fStar` is
nonzero, then necessarily `k = n + 1`. -/
theorem eq_succ_of_isHaarSubspace_orth_extremal {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} (hX : ∃ z : Fin (n + 1) → X, Function.Injective z)
    {H : Submodule ℝ C(X, ℝ)} (hHaar : ContinuousMap.IsHaarSubspace H n)
    {F : A → C(X, ℝ)} {fStar : C(X, ℝ)}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
    {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ}
    (hlam : IsPosSimplexWeight lam)
    (horth : ∀ f ∈ H, ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0)
    (hatt : ∀ i : Fin k,
      ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxUniformError F fStar)
    (hx : Function.Injective x)
    (hδ : maxUniformError F fStar ≠ 0) :
    k = n + 1 := by
  by_contra hk_ne
  have hk_le_n : k ≤ n := by omega
  obtain ⟨z, hz⟩ := hX
  have hn_enat : (n : ENat) ≤ ENat.card X := by
    have hcard : ((n + 1 : ℕ) : ENat) ≤ ENat.card X := by
      simpa using ENat.card_le_card_of_injective hz
    exact (ENat.natCast_le_natCast.mpr (Nat.le_succ n)).trans hcard
  obtain ⟨x_ext, hx_ext⟩ :=
    Fin.Embedding.restrictSurjective_of_le_ENatCard hk_le_n hn_enat ⟨x, hx⟩
  let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
  let b : Module.Basis (Fin n) ℝ H := Module.finBasisOfFinrankEq ℝ H hHaar.finrank_eq
  let r : Fin n → ℝ := fun j ↦
    if hj : j.1 < k then F (a ⟨j.1, hj⟩) (x ⟨j.1, hj⟩) - fStar (x ⟨j.1, hj⟩) else 0
  obtain ⟨f_interp, hf_interp, -⟩ :=
    (ContinuousMap.isHaarSubspace_iff_existsUnique_eval b).mp hHaar x_ext x_ext.injective r
  have hf_at_x : ∀ i : Fin k, f_interp.1 (x i) = F (a i) (x i) - fStar (x i) := by
    intro i
    have hx_i : x_ext (Fin.castLE hk_le_n i) = x i := by
      have hcongr := congrArg (fun emb : Fin k ↪ X ↦ emb i) hx_ext
      simpa using hcongr
    have heval := hf_interp (Fin.castLE hk_le_n i)
    rw [hx_i] at heval
    simpa [r, i.2] using heval
  have hsum_zero := horth f_interp.1 f_interp.2
  have hterm : ∀ i : Fin k,
      lam i * ⟪F (a i) (x i) - fStar (x i), f_interp.1 (x i)⟫ =
        lam i * (maxUniformError F fStar) ^ 2 := by
    intro i
    have hnorm_i : |F (a i) (x i) - fStar (x i)| = maxUniformError F fStar := by
      simpa [Real.norm_eq_abs] using (hatt i).1.trans (hatt i).2
    rw [hf_at_x i, real_inner_self_eq_norm_sq, Real.norm_eq_abs, hnorm_i]
  simp_rw [hterm, ← Finset.sum_mul, hlam.sum_eq_one, one_mul] at hsum_zero
  have hi₀ : |F (a ⟨0, hk1⟩) (x ⟨0, hk1⟩) - fStar (x ⟨0, hk1⟩)| = maxUniformError F fStar := by
    simpa [Real.norm_eq_abs] using (hatt ⟨0, hk1⟩).1.trans (hatt ⟨0, hk1⟩).2
  have hδ0 : maxUniformError F fStar = 0 := sq_eq_zero_iff.mp hsum_zero
  exact hδ (hi₀.symm.trans (hi₀.trans hδ0))

/-- Strong unicity theorem for uniform best simultaneous approximation from an `n`-dimensional Haar
subspace (`n ≥ 1`): suppose `X` is a compact space containing at least `n + 1` distinct elements,
`F : A → C(X, ℝ)` is a continuous family on a compact space `A`, and a uniform BSA `fStar ∈ H` from
an `n`-dimensional Haar subspace `H ⊆ C(X, ℝ)` satisfies the inner-product orthogonality and
extremal conditions for `1 ≤ k ≤ n + 1` distinct points `x : Fin k → X` with nonzero common
extremal value `maxUniformError F fStar ≠ 0`. Then there exists `γ > 0` such that
`maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h` for every `h ∈ H`. -/
theorem exists_strongUnicity_of_isHaarSubspace {X A : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, ℝ)} (hF : Continuous F)
    {n : ℕ} (hn : 1 ≤ n) (hX : ∃ z : Fin (n + 1) → X, Function.Injective z)
    {H : Submodule ℝ C(X, ℝ)} (hHaar : ContinuousMap.IsHaarSubspace H n)
    {fStar : C(X, ℝ)} (hfStar : IsUniformBSA H F fStar)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
    {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ}
    (hlam : IsPosSimplexWeight lam)
    (horth : ∀ f ∈ H, ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0)
    (hatt : ∀ i : Fin k,
      ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxUniformError F fStar)
    (hx : Function.Injective x)
    (hδ : maxUniformError F fStar ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ H,
      maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h := by
  have hk_eq : k = n + 1 :=
    eq_succ_of_isHaarSubspace_orth_extremal hX hHaar hk1 hkn hlam horth hatt hx hδ
  have hn_le_k : n ≤ k := by omega
  set δ : ℝ := maxUniformError F fStar
  have hδ_pos : 0 < δ := lt_of_le_of_ne (maxUniformError_nonneg F fStar) (Ne.symm hδ)
  let σ : Fin k → ℝ := fun i ↦ (F (a i) (x i) - fStar (x i)) / δ
  have hσ_abs : ∀ i : Fin k, |σ i| = 1 := by
    intro i
    have hni : |F (a i) (x i) - fStar (x i)| = δ := by
      simpa [Real.norm_eq_abs] using (hatt i).1.trans (hatt i).2
    rw [abs_div, hni, abs_of_pos hδ_pos, div_self hδ]
  have hσ_ne : ∀ i : Fin k, σ i ≠ 0 := fun i hi ↦ by
    have h := hσ_abs i
    rw [hi, abs_zero] at h
    norm_num at h
  have hσ_res : ∀ i : Fin k, σ i * (F (a i) (x i) - fStar (x i)) = δ := by
    intro i
    have hni : |F (a i) (x i) - fStar (x i)| = δ := by
      simpa [Real.norm_eq_abs] using (hatt i).1.trans (hatt i).2
    have hsq : (F (a i) (x i) - fStar (x i)) ^ 2 = δ ^ 2 := by
      rw [← sq_abs, hni]
    dsimp [σ]
    rw [div_mul_eq_mul_div, ← sq, hsq, sq, mul_div_cancel_right₀ δ hδ]
  let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
  have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  let Φ : H → ℝ := fun u ↦ Finset.univ.sup' hfin_ne (fun i ↦ σ i * u.1 (x i))
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sup' hfin_ne fun i _ ↦ ?_
    have hev : Continuous (fun f : C(X, ℝ) ↦ f (x i)) :=
      (LipschitzWith.mk_one fun f g ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using (f - g).norm_coe_le_norm (x i)).continuous
    exact continuous_const.mul (hev.comp continuous_subtype_val)
  have hΦ_pos_on_sphere : ∀ u ∈ Metric.sphere (0 : H) 1, 0 < Φ u := by
    intro u hu
    have hu_norm : ‖u.1‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
    by_contra! hle
    have hi_le : ∀ i : Fin k, σ i * u.1 (x i) ≤ 0 := fun i ↦
      (Finset.le_sup' (fun j : Fin k ↦ σ j * u.1 (x j)) (Finset.mem_univ i)).trans hle
    have horth_u : ∑ i : Fin k, lam i * (σ i * u.1 (x i)) = 0 := by
      have hraw := horth u.1 u.2
      have hdiv : (∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), u.1 (x i)⟫) / δ = 0 := by
        rw [hraw, zero_div]
      rw [Finset.sum_div] at hdiv
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hdiv
      dsimp [σ]
      simp only [conj_trivial]
      ring
    have hall_zero : ∀ i : Fin k, u.1 (x i) = 0 := by
      intro i
      by_contra hui
      have hneg : σ i * u.1 (x i) < 0 :=
        lt_of_le_of_ne (hi_le i) (mul_ne_zero (hσ_ne i) hui)
      have hsum_neg : ∑ j : Fin k, lam j * (σ j * u.1 (x j)) < 0 := by
        refine (Finset.sum_lt_sum (g := fun _ ↦ (0 : ℝ))
          (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam.pos j).le (hi_le j))
          ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hlam.pos i) hneg⟩).trans_eq ?_
        simp
      linarith
    have hu_zero : u.1 = 0 :=
      hHaar.eq_zero_of_forall_eval_eq_zero u.2 (hx.comp (Fin.castLE_injective hn_le_k))
        fun j ↦ hall_zero (Fin.castLE hn_le_k j)
    rw [hu_zero, norm_zero] at hu_norm
    norm_num at hu_norm
  have hH_nontriv : Nontrivial H :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by have := hHaar.finrank_eq; omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hsphere_ne : (Metric.sphere (0 : H) 1).Nonempty := by
    refine ⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv₀_pos.ne']
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMinOn hsphere_ne hΦ_cont.continuousOn
  refine ⟨Φ u_min, hΦ_pos_on_sphere u_min hu_min_mem, fun h hh ↦ ?_⟩
  by_cases hh_eq : h = fStar
  · subst hh_eq
    simp [δ]
  · have hsub_ne : fStar - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh_eq)
    have hnorm_pos : 0 < ‖fStar - h‖ := norm_pos_iff.mpr hsub_ne
    let d : H := ⟨fStar - h, H.sub_mem hfStar.1 hh⟩
    let u : H := ‖d‖⁻¹ • d
    have hu_mem : u ∈ Metric.sphere (0 : H) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    have hge_min : Φ u_min ≤ Φ u := hu_min hu_mem
    obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun j : Fin k ↦ σ j * u.1 (x j))
    have hγ_le_u : Φ u_min ≤ σ i * u.1 (x i) := hge_min.trans_eq hi_eq
    have hγ_le_diff : Φ u_min * ‖fStar - h‖ ≤ σ i * (fStar (x i) - h (x i)) := by
      have hmul := mul_le_mul_of_nonneg_right hγ_le_u hnorm_pos.le
      refine hmul.trans_eq ?_
      have hd_norm : ‖d‖ = ‖fStar - h‖ := rfl
      change σ i * ((‖d‖⁻¹ • (fStar - h)) (x i)) * ‖fStar - h‖ = σ i * (fStar (x i) - h (x i))
      rw [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, hd_norm]
      calc
        σ i * (‖fStar - h‖⁻¹ * (fStar (x i) - h (x i))) * ‖fStar - h‖ =
            σ i * (fStar (x i) - h (x i)) * (‖fStar - h‖⁻¹ * ‖fStar - h‖) := by ring
        _ = σ i * (fStar (x i) - h (x i)) := by rw [inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    calc
      δ + Φ u_min * ‖fStar - h‖
        ≤ σ i * (F (a i) (x i) - fStar (x i)) + σ i * (fStar (x i) - h (x i)) :=
          add_le_add (hσ_res i).symm.le hγ_le_diff
      _ = σ i * (F (a i) (x i) - h (x i)) := by ring
      _ ≤ |σ i * (F (a i) (x i) - h (x i))| := le_abs_self _
      _ = |F (a i) (x i) - h (x i)| := by rw [abs_mul, hσ_abs i, one_mul]
      _ = ‖F (a i) (x i) - h (x i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ maxUniformError F h := norm_apply_sub_le_maxUniformError hF h (a i) (x i)

/-- Scalar-multiplication variant of `exists_strongUnicity_of_isHaarSubspace` requiring only
`fStar ∈ H` (since `IsUniformBSA H F fStar`, `1 ≤ k`, and `∃ z : Fin (n + 1) → X, Injective z`
follow from the remaining hypotheses). -/
theorem exists_strongUnicity_mul_of_isHaarSubspace {X A : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, ℝ)} (hF : Continuous F)
    {n : ℕ} (hn : 1 ≤ n)
    {H : Submodule ℝ C(X, ℝ)} (hHaar : ContinuousMap.IsHaarSubspace H n)
    {fStar : C(X, ℝ)} (hfStar : fStar ∈ H)
    {k : ℕ} (hkn : k ≤ n + 1)
    {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ}
    (hlam : IsPosSimplexWeight lam)
    (horth : ∀ f ∈ H, ∑ i : Fin k, lam i * ((F (a i) (x i) - fStar (x i)) * f (x i)) = 0)
    (hatt : ∀ i : Fin k,
      ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxUniformError F fStar)
    (hx : Function.Injective x)
    (hδ : maxUniformError F fStar ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ H,
      maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h := by
  have hk1 : 1 ≤ k := hlam.one_le_card
  have horth_inner :
      ∀ f ∈ H, ∑ i : Fin k, lam i * ⟪F (a i) (x i) - fStar (x i), f (x i)⟫ = 0 := by
    intro f hf
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (horth f hf)
    simp [mul_comm]
  have hBSA : IsUniformBSA H F fStar :=
    isUniformBSA_of_inner_posSimplexWeight hF hfStar hlam horth_inner hatt
  have hk_eq : k = n + 1 := by
    by_contra hk_ne
    have hk_le_n : k ≤ n := by omega
    have hn_enat : (n : ENat) ≤ ENat.card X := by
      rcases finite_or_infinite X with hfin | _
      · let _ : Fintype X := Fintype.ofFinite X
        rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
        exact_mod_cast hHaar.le_card_of_fintype
      · simp
    obtain ⟨x_ext, hx_ext⟩ :=
      Fin.Embedding.restrictSurjective_of_le_ENatCard hk_le_n hn_enat ⟨x, hx⟩
    let _ : FiniteDimensional ℝ H := hHaar.finiteDimensional
    let b : Module.Basis (Fin n) ℝ H := Module.finBasisOfFinrankEq ℝ H hHaar.finrank_eq
    let r : Fin n → ℝ := fun j ↦
      if hj : j.1 < k then F (a ⟨j.1, hj⟩) (x ⟨j.1, hj⟩) - fStar (x ⟨j.1, hj⟩) else 0
    obtain ⟨f_interp, hf_interp, -⟩ :=
      (ContinuousMap.isHaarSubspace_iff_existsUnique_eval b).mp hHaar x_ext x_ext.injective r
    have hf_at_x : ∀ i : Fin k, f_interp.1 (x i) = F (a i) (x i) - fStar (x i) := by
      intro i
      have hx_i : x_ext (Fin.castLE hk_le_n i) = x i := by
        have hcongr := congrArg (fun emb : Fin k ↪ X ↦ emb i) hx_ext
        simpa using hcongr
      have heval := hf_interp (Fin.castLE hk_le_n i)
      rw [hx_i] at heval
      simpa [r, i.2] using heval
    have hsum_zero := horth f_interp.1 f_interp.2
    have hterm : ∀ i : Fin k,
        lam i * ((F (a i) (x i) - fStar (x i)) * f_interp.1 (x i)) =
          lam i * (maxUniformError F fStar) ^ 2 := by
      intro i
      have hnorm_i : |F (a i) (x i) - fStar (x i)| = maxUniformError F fStar := by
        simpa [Real.norm_eq_abs] using (hatt i).1.trans (hatt i).2
      rw [hf_at_x i, ← sq, ← sq_abs, hnorm_i]
    simp_rw [hterm, ← Finset.sum_mul, hlam.sum_eq_one, one_mul] at hsum_zero
    exact hδ (sq_eq_zero_iff.mp hsum_zero)
  have hX : ∃ z : Fin (n + 1) → X, Function.Injective z :=
    ⟨x ∘ Fin.castOrderIso hk_eq.symm, hx.comp (Fin.castOrderIso hk_eq.symm).injective⟩
  exact exists_strongUnicity_of_isHaarSubspace hF hn hX hHaar hBSA hk1 hkn hlam horth_inner hatt hx
    hδ

/-! ### Uniqueness, stability, and zero-error strong unicity -/

/-- Any element `fStar ∈ H` satisfying a strong unicity inequality with `0 ≤ γ` is a uniform BSA. -/
theorem isUniformBSA_of_strongUnicity {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hstrong : ∀ h ∈ H, maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h) :
    IsUniformBSA H F fStar := by
  refine isUniformBSA_iff.mpr ⟨hfStar, fun h hh ↦ ?_⟩
  have hnonneg : 0 ≤ γ * ‖fStar - h‖ := mul_nonneg hγ (norm_nonneg _)
  linarith [hstrong h hh]

/-- Strong unicity with `0 < γ` implies strict uniqueness of the uniform best simultaneous
approximation in `H`. -/
theorem eq_of_strongUnicity_of_isUniformBSA {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} {fStar h : C(X, Y)}
    {γ : ℝ} (hγ : 0 < γ)
    (hstrong : ∀ g ∈ H, maxUniformError F fStar + γ * ‖fStar - g‖ ≤ maxUniformError F g)
    (hh : IsUniformBSA H F h) (hfStar : fStar ∈ H) :
    h = fStar := by
  have hle1 : maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h := hstrong h hh.1
  have hle2 : maxUniformError F h ≤ maxUniformError F fStar :=
    (isUniformBSA_iff.mp hh).2 fStar hfStar
  have hprod_le : γ * ‖fStar - h‖ ≤ 0 := by linarith
  have hnorm_zero : ‖fStar - h‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod_le hγ) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Quantitative error stability bound implied by strong unicity with constant `γ > 0`. -/
theorem norm_sub_le_of_strongUnicity {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} {fStar : C(X, Y)}
    {γ : ℝ} (hγ : 0 < γ)
    (hstrong : ∀ h ∈ H, maxUniformError F fStar + γ * ‖fStar - h‖ ≤ maxUniformError F h)
    {h : C(X, Y)} (hh : h ∈ H) :
    ‖fStar - h‖ ≤ (maxUniformError F h - maxUniformError F fStar) / γ := by
  rw [le_div_iff₀ hγ, mul_comm]
  linarith [hstrong h hh]

/-- Complementary zero-error regime: if `F : A → C(X, Y)` is continuous on a nonempty compact space
`A` and `maxUniformError F fStar = 0`, then `fStar` satisfies strong unicity with constant `γ = 1`
on all of `C(X, Y)` (and hence on any subspace `H`). -/
theorem strongUnicity_one_of_maxUniformError_eq_zero {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) {fStar : C(X, Y)}
    (hδ0 : maxUniformError F fStar = 0) (h : C(X, Y)) :
    maxUniformError F fStar + 1 * ‖fStar - h‖ ≤ maxUniformError F h := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hFa₀ : F a₀ = fStar := by
    have hle : ‖F a₀ - fStar‖ ≤ 0 := (norm_sub_le_maxUniformError hF fStar a₀).trans_eq hδ0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  rw [hδ0, zero_add, one_mul, ← hFa₀]
  exact norm_sub_le_maxUniformError hF h a₀

/-! ### Intended-domain Haar benchmark and distinctness sharpness -/

/-- Coordinate function `x ↦ (x : ℝ)` on `Set.Icc (-1 : ℝ) 1` as a continuous map. -/
@[expose]
def strongUnicityCoord : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ContinuousMap.restrict (Set.Icc (-1 : ℝ) 1) (ContinuousMap.id ℝ)

/-- Definitional unfolding of `strongUnicityCoord`. -/
theorem strongUnicityCoord_def :
    strongUnicityCoord = ContinuousMap.restrict (Set.Icc (-1 : ℝ) 1) (ContinuousMap.id ℝ) :=
  rfl

/-- Pointwise evaluation of `strongUnicityCoord`. -/
@[simp, grind =]
theorem strongUnicityCoord_apply (x : Set.Icc (-1 : ℝ) 1) :
    strongUnicityCoord x = (x : ℝ) :=
  rfl

/-- Two-function quadratic family `F : Bool → C(Set.Icc (-1 : ℝ) 1, ℝ)` given by
`F true x = x^2 + 1` and `F false x = x^2 - 1`. -/
@[expose]
def strongUnicityBenchmarkFamily (b : Bool) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  if b then strongUnicityCoord * strongUnicityCoord + 1
  else strongUnicityCoord * strongUnicityCoord - 1

/-- Definitional unfolding of `strongUnicityBenchmarkFamily`. -/
theorem strongUnicityBenchmarkFamily_def (b : Bool) :
    strongUnicityBenchmarkFamily b =
      (if b then strongUnicityCoord * strongUnicityCoord + 1
      else strongUnicityCoord * strongUnicityCoord - 1) :=
  rfl

/-- Pointwise evaluation of `strongUnicityBenchmarkFamily`. -/
@[simp, grind =]
theorem strongUnicityBenchmarkFamily_apply (b : Bool) (x : Set.Icc (-1 : ℝ) 1) :
    strongUnicityBenchmarkFamily b x =
      if b then (x : ℝ) * (x : ℝ) + 1 else (x : ℝ) * (x : ℝ) - 1 := by
  cases b <;> simp [strongUnicityBenchmarkFamily]

/-- Concrete intended-domain non-vacuity benchmark on `X = [-1, 1]` and `A = Bool`: the
`2`-dimensional affine-linear subspace `H = span ℝ {1, x}` is a Haar subspace of `C([-1, 1], ℝ)`,
and `fStar = 1 / 2` is the strongly unique uniform BSA to `strongUnicityBenchmarkFamily` with
optimal simultaneous error `3 / 2 ≠ 0` attained at `k = 3 = n + 1` distinct nodes `-1, 0, 1`,
jointly satisfying every hypothesis of `exists_strongUnicity_of_isHaarSubspace`. -/
theorem strongUnicityBenchmark_nonvacuous :
    let X := Set.Icc (-1 : ℝ) 1
    let H : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {(1 : C(X, ℝ)), strongUnicityCoord}
    let fStar : C(X, ℝ) := ContinuousMap.const X (1 / 2 : ℝ)
    Continuous strongUnicityBenchmarkFamily ∧
      (∃ z : Fin 3 → X, Function.Injective z) ∧
      ContinuousMap.IsHaarSubspace H 2 ∧
      IsUniformBSA H strongUnicityBenchmarkFamily fStar ∧
      maxUniformError strongUnicityBenchmarkFamily fStar = 3 / 2 ∧
      (∃ (a : Fin 3 → Bool) (x : Fin 3 → X) (lam : Fin 3 → ℝ),
        IsPosSimplexWeight lam ∧
        Function.Injective x ∧
        (∀ f ∈ H,
          ∑ i : Fin 3,
            lam i * ⟪strongUnicityBenchmarkFamily (a i) (x i) - fStar (x i), f (x i)⟫ = 0) ∧
        (∀ i : Fin 3,
          ‖strongUnicityBenchmarkFamily (a i) (x i) - fStar (x i)‖ =
            ‖strongUnicityBenchmarkFamily (a i) - fStar‖ ∧
          ‖strongUnicityBenchmarkFamily (a i) - fStar‖ =
            maxUniformError strongUnicityBenchmarkFamily fStar)) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ H,
        maxUniformError strongUnicityBenchmarkFamily fStar + γ * ‖fStar - h‖ ≤
          maxUniformError strongUnicityBenchmarkFamily h := by
  let X := Set.Icc (-1 : ℝ) 1
  let H : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {(1 : C(X, ℝ)), strongUnicityCoord}
  let fStar : C(X, ℝ) := ContinuousMap.const X (1 / 2 : ℝ)
  let xm1 : X := ⟨-1, by dsimp [X]; norm_num⟩
  let x0 : X := ⟨0, by dsimp [X]; norm_num⟩
  let xp1 : X := ⟨1, by dsimp [X]; norm_num⟩
  have _ : Nonempty X := ⟨x0⟩
  have _ : Nontrivial X := ⟨xm1, xp1, fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num [xm1, xp1] at hv⟩
  have hcont : Continuous strongUnicityBenchmarkFamily := continuous_of_discreteTopology
  let x : Fin 3 → X := ![xm1, x0, xp1]
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [x, xm1, x0, xp1] at hv ⊢ <;> norm_num at hv
  have hHaar : ContinuousMap.IsHaarSubspace H 2 := by
    refine isHaarSubspace_span_pair_iff.mpr fun u v huv heq ↦ huv ?_
    ext
    simpa [X, mul_comm] using heq.symm
  have hfStar_mem : fStar ∈ H := by
    have heq : fStar = (1 / 2 : ℝ) • (1 : C(X, ℝ)) + (0 : ℝ) • strongUnicityCoord := by
      ext u
      simp [fStar]
    exact heq ▸ Submodule.mem_span_pair.mpr ⟨1 / 2, 0, rfl⟩
  let a : Fin 3 → Bool := ![true, false, true]
  let lam : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hlam : IsPosSimplexWeight lam := by
    refine isPosSimplexWeight_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_three]
      norm_num [lam]
  have horth : ∀ f ∈ H,
      ∑ i : Fin 3,
        lam i * ⟪strongUnicityBenchmarkFamily (a i) (x i) - fStar (x i), f (x i)⟫ = 0 := by
    intro f hf
    obtain ⟨c, m, rfl⟩ := Submodule.mem_span_pair.mp hf
    rw [Fin.sum_univ_three]
    dsimp [X, a, x, lam, xm1, x0, xp1, fStar]
    simp [strongUnicityBenchmarkFamily_apply]
    ring
  have hnorm_true : ‖strongUnicityBenchmarkFamily true - fStar‖ = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · refine ((strongUnicityBenchmarkFamily true - fStar).norm_le_of_nonempty).mpr fun u ↦ ?_
      have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
      have hu2 : u.1 ≤ 1 := u.2.2
      have hsq : u.1 * u.1 ≤ 1 := by nlinarith
      have hnn : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
      change |(u.1 * u.1 + 1) - 1 / 2| ≤ 3 / 2
      rw [abs_le]
      constructor <;> linarith
    · have hle := (strongUnicityBenchmarkFamily true - fStar).norm_coe_le_norm xp1
      have hval : ‖(strongUnicityBenchmarkFamily true - fStar) xp1‖ = 3 / 2 := by
        dsimp [X, fStar, xp1]
        simp [strongUnicityBenchmarkFamily_apply]
        norm_num
      linarith
  have hnorm_false : ‖strongUnicityBenchmarkFamily false - fStar‖ = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · refine ((strongUnicityBenchmarkFamily false - fStar).norm_le_of_nonempty).mpr fun u ↦ ?_
      have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
      have hu2 : u.1 ≤ 1 := u.2.2
      have hsq : u.1 * u.1 ≤ 1 := by nlinarith
      have hnn : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
      change |(u.1 * u.1 - 1) - 1 / 2| ≤ 3 / 2
      rw [abs_le]
      constructor <;> linarith
    · have hle := (strongUnicityBenchmarkFamily false - fStar).norm_coe_le_norm x0
      have hval : ‖(strongUnicityBenchmarkFamily false - fStar) x0‖ = 3 / 2 := by
        dsimp [X, fStar, x0]
        simp [strongUnicityBenchmarkFamily_apply]
        norm_num
      linarith
  have herr : maxUniformError strongUnicityBenchmarkFamily fStar = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxUniformError_le_iff hcont]
      intro b
      cases b
      · exact hnorm_false.le
      · exact hnorm_true.le
    · linarith [norm_sub_le_maxUniformError hcont fStar true]
  have hatt : ∀ i : Fin 3,
      ‖strongUnicityBenchmarkFamily (a i) (x i) - fStar (x i)‖ =
        ‖strongUnicityBenchmarkFamily (a i) - fStar‖ ∧
      ‖strongUnicityBenchmarkFamily (a i) - fStar‖ =
        maxUniformError strongUnicityBenchmarkFamily fStar := by
    intro i
    fin_cases i <;> dsimp [X, a, x, xm1, x0, xp1]
    · refine ⟨?_, hnorm_true.trans herr.symm⟩
      rw [hnorm_true]
      dsimp [X, fStar]
      simp [strongUnicityBenchmarkFamily_apply]
      norm_num
    · refine ⟨?_, hnorm_false.trans herr.symm⟩
      rw [hnorm_false]
      dsimp [X, fStar]
      simp [strongUnicityBenchmarkFamily_apply]
      norm_num
    · refine ⟨?_, hnorm_true.trans herr.symm⟩
      rw [hnorm_true]
      dsimp [X, fStar]
      simp [strongUnicityBenchmarkFamily_apply]
      norm_num
  have hBSA : IsUniformBSA H strongUnicityBenchmarkFamily fStar :=
    isUniformBSA_of_inner_posSimplexWeight hcont hfStar_mem hlam horth hatt
  have hδ_ne : maxUniformError strongUnicityBenchmarkFamily fStar ≠ 0 := by linarith
  have hstrong := exists_strongUnicity_of_isHaarSubspace hcont (by decide : 1 ≤ 2) ⟨x, hx_inj⟩
    hHaar hBSA (by decide : 1 ≤ 3) (by decide : 3 ≤ 2 + 1) hlam horth hatt hx_inj hδ_ne
  exact ⟨hcont, ⟨x, hx_inj⟩, hHaar, hBSA, herr, ⟨a, x, lam, hlam, hx_inj, horth, hatt⟩, hstrong⟩

/-- Symmetric parabolic family `F' : Bool → C(Set.Icc (-1 : ℝ) 1, ℝ)` given by
`F' true x = 1 - x^2` and `F' false x = -1 + x^2`, used to witness sharpness of the distinct-nodes
hypothesis in the strong unicity theorem. -/
@[expose]
def coalescedExtremalFamily (b : Bool) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  if b then 1 - strongUnicityCoord * strongUnicityCoord
  else strongUnicityCoord * strongUnicityCoord - 1

/-- Definitional unfolding of `coalescedExtremalFamily`. -/
theorem coalescedExtremalFamily_def (b : Bool) :
    coalescedExtremalFamily b =
      (if b then 1 - strongUnicityCoord * strongUnicityCoord
      else strongUnicityCoord * strongUnicityCoord - 1) :=
  rfl

/-- Pointwise evaluation of `coalescedExtremalFamily`. -/
@[simp, grind =]
theorem coalescedExtremalFamily_apply (b : Bool) (x : Set.Icc (-1 : ℝ) 1) :
    coalescedExtremalFamily b x =
      if b then 1 - (x : ℝ) * (x : ℝ) else (x : ℝ) * (x : ℝ) - 1 := by
  cases b <;> simp [coalescedExtremalFamily]

/-- Sharpness of distinctness of the extremal points `x : Fin k → X` in
`exists_strongUnicity_of_isHaarSubspace`: on `X = [-1, 1]` with the `2`-dimensional Haar subspace
`H = span ℝ {1, x}`, `fStar = 0` is a uniform BSA to `coalescedExtremalFamily` with nonzero optimal
error `1` and satisfies the orthogonality and extremal conditions with `k = 2` repeated points
`x = ![0, 0]`, yet strong unicity fails because tilted linear perturbations `m • x` achieve
quadratic error growth `1 + m ^ 2 / 4`. -/
theorem not_exists_strongUnicity_without_injective :
    let X := Set.Icc (-1 : ℝ) 1
    let H : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {(1 : C(X, ℝ)), strongUnicityCoord}
    Continuous coalescedExtremalFamily ∧
      (∃ z : Fin 3 → X, Function.Injective z) ∧
      ContinuousMap.IsHaarSubspace H 2 ∧
      IsUniformBSA H coalescedExtremalFamily 0 ∧
      maxUniformError coalescedExtremalFamily 0 = 1 ∧
      (∃ (a : Fin 2 → Bool) (x : Fin 2 → X) (lam : Fin 2 → ℝ),
        IsPosSimplexWeight lam ∧
        (∀ f ∈ H,
          ∑ i : Fin 2, lam i * ⟪coalescedExtremalFamily (a i) (x i) - (0 : C(X, ℝ)) (x i),
            f (x i)⟫ = 0) ∧
        (∀ i : Fin 2,
          ‖coalescedExtremalFamily (a i) (x i) - (0 : C(X, ℝ)) (x i)‖ =
            ‖coalescedExtremalFamily (a i) - 0‖ ∧
          ‖coalescedExtremalFamily (a i) - 0‖ = maxUniformError coalescedExtremalFamily 0)) ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ H,
        maxUniformError coalescedExtremalFamily 0 + γ * ‖(0 : C(X, ℝ)) - h‖ ≤
          maxUniformError coalescedExtremalFamily h := by
  let X := Set.Icc (-1 : ℝ) 1
  let H : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {(1 : C(X, ℝ)), strongUnicityCoord}
  let xm1 : X := ⟨-1, by dsimp [X]; norm_num⟩
  let x0 : X := ⟨0, by dsimp [X]; norm_num⟩
  let xp1 : X := ⟨1, by dsimp [X]; norm_num⟩
  have _ : Nonempty X := ⟨x0⟩
  have _ : Nontrivial X := ⟨xm1, xp1, fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num [xm1, xp1] at hv⟩
  have hcont : Continuous coalescedExtremalFamily := continuous_of_discreteTopology
  let z : Fin 3 → X := ![xm1, x0, xp1]
  have hz_inj : Function.Injective z := by
    intro i j hij
    have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [z, xm1, x0, xp1] at hv ⊢ <;> norm_num at hv
  have hHaar : ContinuousMap.IsHaarSubspace H 2 := by
    refine isHaarSubspace_span_pair_iff.mpr fun u v huv heq ↦ huv ?_
    ext
    simpa [X, mul_comm] using heq.symm
  let a : Fin 2 → Bool := ![true, false]
  let x : Fin 2 → X := ![x0, x0]
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hlam : IsPosSimplexWeight lam := by
    refine isPosSimplexWeight_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_two]
      norm_num [lam]
  have horth : ∀ f ∈ H,
      ∑ i : Fin 2,
        lam i * ⟪coalescedExtremalFamily (a i) (x i) - (0 : C(X, ℝ)) (x i), f (x i)⟫ = 0 := by
    intro f _
    rw [Fin.sum_univ_two]
    dsimp [X, a, x, lam, x0]
    simp [coalescedExtremalFamily_apply]
  have hnorm_true : ‖coalescedExtremalFamily true - 0‖ = 1 := by
    rw [sub_zero]
    refine le_antisymm ?_ ?_
    · refine ((coalescedExtremalFamily true).norm_le_of_nonempty).mpr fun u ↦ ?_
      have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
      have hu2 : u.1 ≤ 1 := u.2.2
      have hsq : u.1 * u.1 ≤ 1 := by nlinarith
      have hnn : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
      change |1 - u.1 * u.1| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · have hle := (coalescedExtremalFamily true).norm_coe_le_norm x0
      have hval : ‖coalescedExtremalFamily true x0‖ = 1 := by
        dsimp [X, x0]
        simp
      linarith
  have hnorm_false : ‖coalescedExtremalFamily false - 0‖ = 1 := by
    rw [sub_zero]
    refine le_antisymm ?_ ?_
    · refine ((coalescedExtremalFamily false).norm_le_of_nonempty).mpr fun u ↦ ?_
      have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
      have hu2 : u.1 ≤ 1 := u.2.2
      have hsq : u.1 * u.1 ≤ 1 := by nlinarith
      have hnn : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
      change |u.1 * u.1 - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · have hle := (coalescedExtremalFamily false).norm_coe_le_norm x0
      have hval : ‖coalescedExtremalFamily false x0‖ = 1 := by
        dsimp [X, x0]
        simp
      linarith
  have herr : maxUniformError coalescedExtremalFamily 0 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxUniformError_le_iff hcont]
      intro b
      cases b
      · exact hnorm_false.le
      · exact hnorm_true.le
    · linarith [norm_sub_le_maxUniformError hcont (0 : C(X, ℝ)) true]
  have hatt : ∀ i : Fin 2,
      ‖coalescedExtremalFamily (a i) (x i) - (0 : C(X, ℝ)) (x i)‖ =
        ‖coalescedExtremalFamily (a i) - 0‖ ∧
      ‖coalescedExtremalFamily (a i) - 0‖ = maxUniformError coalescedExtremalFamily 0 := by
    intro i
    fin_cases i <;> dsimp [X, a, x, x0]
    · refine ⟨?_, hnorm_true.trans herr.symm⟩
      rw [hnorm_true]
      simp
    · refine ⟨?_, hnorm_false.trans herr.symm⟩
      rw [hnorm_false]
      simp
  have hBSA : IsUniformBSA H coalescedExtremalFamily 0 :=
    isUniformBSA_of_inner_posSimplexWeight hcont H.zero_mem hlam horth hatt
  have hno_strong : ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ H,
      maxUniformError coalescedExtremalFamily 0 + γ * ‖(0 : C(X, ℝ)) - h‖ ≤
        maxUniformError coalescedExtremalFamily h := by
    rintro ⟨γ, hγ_pos, hstrong⟩
    let m : ℝ := min 1 (2 * γ)
    have hm_pos : 0 < m := lt_min zero_lt_one (by positivity)
    have hm_le_one : m ≤ 1 := min_le_left _ _
    have hm_le_2γ : m ≤ 2 * γ := min_le_right _ _
    let h : C(X, ℝ) := m • strongUnicityCoord
    have hh_mem : h ∈ H := by
      have heq : h = (0 : ℝ) • (1 : C(X, ℝ)) + m • strongUnicityCoord := by simp [h]
      exact heq ▸ Submodule.mem_span_pair.mpr ⟨0, m, rfl⟩
    have hh_norm : ‖(0 : C(X, ℝ)) - h‖ = m := by
      rw [zero_sub, norm_neg]
      refine le_antisymm ?_ ?_
      · refine (h.norm_le_of_nonempty).mpr fun u ↦ ?_
        have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
        have hu2 : u.1 ≤ 1 := u.2.2
        change |m * u.1| ≤ m
        rw [abs_le]
        constructor <;> nlinarith
      · have hle := h.norm_coe_le_norm xp1
        have hval : ‖h xp1‖ = m := by
          dsimp [X, h, xp1]
          simp [abs_of_pos hm_pos]
        linarith
    have herr_h : maxUniformError coalescedExtremalFamily h ≤ 1 + m ^ 2 / 4 := by
      rw [maxUniformError_le_iff hcont]
      intro b
      refine ((coalescedExtremalFamily b - h).norm_le_of_nonempty).mpr fun u ↦ ?_
      have hu1 : (-1 : ℝ) ≤ u.1 := u.2.1
      have hu2 : u.1 ≤ 1 := u.2.2
      cases b
      · change |(u.1 * u.1 - 1) - m * u.1| ≤ 1 + m ^ 2 / 4
        rw [abs_le]
        constructor
        · have hsq : 0 ≤ (u.1 - m / 2) ^ 2 := sq_nonneg _
          nlinarith
        · nlinarith
      · change |(1 - u.1 * u.1) - m * u.1| ≤ 1 + m ^ 2 / 4
        rw [abs_le]
        constructor
        · nlinarith
        · have hsq : 0 ≤ (u.1 + m / 2) ^ 2 := sq_nonneg _
          nlinarith
    have hlow := hstrong h hh_mem
    rw [herr, hh_norm] at hlow
    nlinarith
  exact ⟨hcont, ⟨z, hz_inj⟩, hHaar, hBSA, herr, ⟨a, x, lam, hlam, horth, hatt⟩, hno_strong⟩

end Papers.arxiv_2404_12662
