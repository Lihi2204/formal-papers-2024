module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_17462.PairwiseCovariancePoly
public import Papers.arxiv_2402_17462.PiecewiseQuadratic
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Simplex Bilinear Quadratic Programming

Standard-simplex bilinear quadratic programming theory built atop
`Papers.«arxiv-2402.17462».PiecewiseQuadratic` and
`Papers.«arxiv-2402.17462».PairwiseCovariancePoly` (declared inside
`namespace Papers.«arxiv-2402.17462»`): symmetric matrix representation and indefiniteness witness
(`bilinearSimplexObj`, `bilinearSymmMatrix`), Sion minimax duality bridge to the 2D max-min-max
saddle problem, closed-form optimal value over the standard simplex, and explicit vertex and edge
primal maximizers (`qpEdgeWeight`, `qpEdgeOpt`).

## Main declarations (in `Papers.«arxiv-2402.17462»`)

* `bilinearSimplexObj`, `bilinearSymmMatrix`, `isSymm_bilinearSymmMatrix`,
  `bilinearSimplexObj_eq_sub_quadForm`, `bilinearSymmMatrix_example`,
  `indefinite_bilinearSymmMatrix_example`.
* `sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad`,
  `image_bilinearSimplexObj_simplex_eq_range_stdSimplex`,
  `isGreatest_image_bilinearSimplexObj_of_two_le`, `sSup_image_bilinearSimplexObj_of_two_le`,
  `isGreatest_image_bilinearSimplexObj`, `sSup_image_bilinearSimplexObj`.
* `qpEdgeWeight`, `qpEdgeOpt`, `single_mem_simplex_and_isMaxOn_of_sSup_eq`,
  `exists_lt_sSup_eq_qpPairQuad_of_forall_ne`, `qpEdgeOpt_mem_and_isMaxOn_of_sSup_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`):

* `\label{em51}` (lines 966–979): `bilinearSimplexObj`, `bilinearSymmMatrix`,
  `isSymm_bilinearSymmMatrix`, `bilinearSimplexObj_eq_sub_quadForm`, `bilinearSymmMatrix_example`,
  `indefinite_bilinearSymmMatrix_example`.
* `\label{th1}` (lines 985–1034): `sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad`,
  `image_bilinearSimplexObj_simplex_eq_range_stdSimplex`,
  `isGreatest_image_bilinearSimplexObj_of_two_le`, `sSup_image_bilinearSimplexObj_of_two_le`,
  `isGreatest_image_bilinearSimplexObj`, `sSup_image_bilinearSimplexObj`, `qpEdgeWeight`,
  `qpEdgeOpt`, `single_mem_simplex_and_isMaxOn_of_sSup_eq`,
  `exists_lt_sSup_eq_qpPairQuad_of_forall_ne`, `qpEdgeOpt_mem_and_isMaxOn_of_sSup_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open Optimization
open scoped Matrix

/-! ### Simplex bilinear quadratic programming and closed-form primal optima -/

section SimplexBilinearQP

/-- Objective function $l \mapsto l^T \kappa - (l^T \mu)(l^T \nu)$ of the bilinear quadratic program
on the standard simplex. -/
def bilinearSimplexObj {K : ℕ} (μ ν κ l : Fin K → ℝ) : ℝ :=
  (l ⬝ᵥ κ) - (l ⬝ᵥ μ) * (l ⬝ᵥ ν)

/-- Definitional formula for `Papers.«arxiv-2402.17462».bilinearSimplexObj`. -/
theorem bilinearSimplexObj_def {K : ℕ} (μ ν κ l : Fin K → ℝ) :
    bilinearSimplexObj μ ν κ l = (l ⬝ᵥ κ) - (l ⬝ᵥ μ) * (l ⬝ᵥ ν) :=
  rfl

@[simp, grind =]
theorem bilinearSimplexObj_apply {K : ℕ} (μ ν κ l : Fin K → ℝ) :
    bilinearSimplexObj μ ν κ l = (l ⬝ᵥ κ) - (l ⬝ᵥ μ) * (l ⬝ᵥ ν) :=
  rfl

/-- Evaluation of `bilinearSimplexObj` at a basis vertex $e_i = \mathrm{Pi.single}\, i\, 1$. -/
theorem bilinearSimplexObj_single {K : ℕ} (μ ν κ : Fin K → ℝ) (i : Fin K) :
    bilinearSimplexObj μ ν κ (Pi.single i (1 : ℝ)) = κ i - μ i * ν i := by
  simp [bilinearSimplexObj_apply, single_dotProduct]

/-- Symmetric matrix $Q = \frac{1}{2}(\mu \nu^T + \nu \mu^T)$ associated with the quadratic part
of `bilinearSimplexObj`. -/
noncomputable def bilinearSymmMatrix {K : ℕ} (μ ν : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / 2 : ℝ) • (Matrix.vecMulVec μ ν + Matrix.vecMulVec ν μ)

/-- Definitional formula for `Papers.«arxiv-2402.17462».bilinearSymmMatrix`. -/
theorem bilinearSymmMatrix_def {K : ℕ} (μ ν : Fin K → ℝ) :
    bilinearSymmMatrix μ ν = (1 / 2 : ℝ) • (Matrix.vecMulVec μ ν + Matrix.vecMulVec ν μ) :=
  rfl

@[simp, grind =]
theorem bilinearSymmMatrix_apply {K : ℕ} (μ ν : Fin K → ℝ) (i j : Fin K) :
    bilinearSymmMatrix μ ν i j = (1 / 2 : ℝ) * (μ i * ν j + ν i * μ j) := by
  simp [bilinearSymmMatrix_def, Matrix.vecMulVec_apply]

/-- `bilinearSymmMatrix μ ν` is always symmetric ($Q^T = Q$). -/
theorem isSymm_bilinearSymmMatrix {K : ℕ} (μ ν : Fin K → ℝ) :
    (bilinearSymmMatrix μ ν).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bilinearSymmMatrix_apply]
  ring

/-- Quadratic-form rewrite:
`bilinearSimplexObj μ ν κ l = (l ⬝ᵥ κ) - star l ⬝ᵥ (bilinearSymmMatrix μ ν *ᵥ l)`. -/
theorem bilinearSimplexObj_eq_sub_quadForm {K : ℕ} (μ ν κ l : Fin K → ℝ) :
    bilinearSimplexObj μ ν κ l = (l ⬝ᵥ κ) - star l ⬝ᵥ (bilinearSymmMatrix μ ν *ᵥ l) := by
  rw [bilinearSimplexObj_apply]
  congr 1
  simp only [dotProduct, Matrix.mulVec, bilinearSymmMatrix_apply, star_trivial, Finset.mul_sum,
    Finset.sum_mul]
  have hswap : (∑ x, ∑ i, l i * μ i * (l x * ν x)) =
      ∑ x, ∑ i, l x * μ x * (l i * ν i) := Finset.sum_comm
  calc (∑ x, ∑ i, l i * μ i * (l x * ν x))
      = (1 / 2 : ℝ) * ((∑ x, ∑ i, l i * μ i * (l x * ν x)) +
          ∑ x, ∑ i, l x * μ x * (l i * ν i)) := by rw [hswap]; ring
    _ = ∑ x, ∑ i, l x * (1 / 2 * (μ x * ν i + ν x * μ i) * l i) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For $\mu = (1, 1)^T$ and $\nu = (1, 0)^T$, the matrix `bilinearSymmMatrix μ ν` equals
$\begin{pmatrix} 1 & 1/2 \\ 1/2 & 0 \end{pmatrix}$. -/
theorem bilinearSymmMatrix_example :
    bilinearSymmMatrix (![1, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) =
      Matrix.of ![![1, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bilinearSymmMatrix_apply]

/-- For $\mu = (1, 1)^T$ and $\nu = (1, 0)^T$, `bilinearSymmMatrix μ ν` is indefinite: neither $Q$
nor $-Q$ is positive semidefinite. -/
theorem indefinite_bilinearSymmMatrix_example :
    ¬ (bilinearSymmMatrix (![1, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)).PosSemidef ∧
      ¬ (-bilinearSymmMatrix (![1, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)).PosSemidef := by
  rw [bilinearSymmMatrix_example]
  constructor
  · intro hpsd
    have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, -3]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnonneg
    norm_num at hnonneg
  · intro hpsd
    have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnonneg
    norm_num at hnonneg

private lemma simplexSet_eq_range_stdSimplex (K : ℕ) :
    {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} =
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin K) ↦ (s.weights : Fin K → ℝ)) := by
  ext l
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm

private lemma isCompact_simplexSet (K : ℕ) :
    IsCompact {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} := by
  rw [simplexSet_eq_range_stdSimplex]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous

private lemma convex_simplexSet (K : ℕ) :
    Convex ℝ {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} := by
  rw [simplexSet_eq_range_stdSimplex]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin K)

private lemma pi_single_mem_simplex {K : ℕ} (i : Fin K) :
    Pi.single i (1 : ℝ) ∈ {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1} :=
  ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp⟩

private lemma continuous_bilinearSimplexObj {K : ℕ} (μ ν κ : Fin K → ℝ) :
    Continuous (bilinearSimplexObj μ ν κ) := by
  change Continuous fun l : Fin K → ℝ ↦ (∑ i, l i * κ i) - (∑ i, l i * μ i) * ∑ i, l i * ν i
  fun_prop

private lemma saddle_sum_identity {K : ℕ} {u v κ l : Fin K → ℝ} (hl : ∑ i, l i = 1) (α β : ℝ) :
    (∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
      (α - (l ⬝ᵥ u)) ^ 2 - (l ⬝ᵥ u) ^ 2 - (β - (l ⬝ᵥ v)) ^ 2 + (l ⬝ᵥ v) ^ 2 + (l ⬝ᵥ κ) := by
  simp only [dotProduct, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i, l i * α ^ 2) = α ^ 2 := by rw [← Finset.sum_mul, hl, one_mul]
  have h2 : (∑ i, l i * (2 * u i * α)) = 2 * α * ∑ i, l i * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : (∑ i, l i * β ^ 2) = β ^ 2 := by rw [← Finset.sum_mul, hl, one_mul]
  have h4 : (∑ i, l i * (2 * v i * β)) = 2 * β * ∑ i, l i * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3, h4]
  ring

private lemma bilinearSimplexObj_eq_sSup_sInf_of_mem {K : ℕ} {μ ν κ l : Fin K → ℝ}
    (hl : ∑ i, l i = 1) :
    bilinearSimplexObj μ ν κ l =
      sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ∑ i, l i * (α ^ 2 - 2 * ((μ i + ν i) / 2) * α - β ^ 2 +
            2 * ((μ i - ν i) / 2) * β + κ i))) := by
  set u : Fin K → ℝ := fun i ↦ (μ i + ν i) / 2
  set v : Fin K → ℝ := fun i ↦ (μ i - ν i) / 2
  have hinner : ∀ β : ℝ,
      sInf (Set.range fun α : ℝ ↦ ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
        (-β ^ 2 + 2 * (l ⬝ᵥ v) * β) + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2) := by
    intro β
    have hleast :
        IsLeast
          (Set.range fun α : ℝ ↦
            ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))
          ((-β ^ 2 + 2 * (l ⬝ᵥ v) * β) + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2)) := by
      refine ⟨⟨l ⬝ᵥ u, ?_⟩, ?_⟩
      · dsimp only; rw [saddle_sum_identity hl]; ring
      · rintro _ ⟨α, rfl⟩; dsimp only; rw [saddle_sum_identity hl]
        linarith [sq_nonneg (α - (l ⬝ᵥ u))]
    exact hleast.csInf_eq
  have hfn :
      (fun β : ℝ ↦ sInf (Set.range fun α : ℝ ↦
        ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) =
      (fun β : ℝ ↦ (-β ^ 2 + 2 * (l ⬝ᵥ v) * β) + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2)) :=
    funext hinner
  rw [hfn]
  have hgreat :
      IsGreatest
        (Set.range fun β : ℝ ↦ (-β ^ 2 + 2 * (l ⬝ᵥ v) * β) + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2))
        ((l ⬝ᵥ v) ^ 2 + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2)) :=
    ⟨⟨l ⬝ᵥ v, by ring⟩, fun _ ⟨β, hβ⟩ ↦ hβ ▸ by linarith [sq_nonneg (β - (l ⬝ᵥ v))]⟩
  rw [hgreat.csSup_eq, bilinearSimplexObj_apply]
  have hu_eq : l ⬝ᵥ u = ((l ⬝ᵥ μ) + (l ⬝ᵥ ν)) / 2 := by
    simp only [dotProduct, u]
    rw [eq_div_iff two_ne_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hv_eq : l ⬝ᵥ v = ((l ⬝ᵥ μ) - (l ⬝ᵥ ν)) / 2 := by
    simp only [dotProduct, v]
    rw [eq_div_iff two_ne_zero, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hu_eq, hv_eq]
  ring

/-- **Sion minimax bridge for bilinear simplex programming**: for $K \ge 1$ and
$\mu, \nu, \kappa : \mathrm{Fin}\, K \to \mathbb{R}$, setting $u_i = (\mu_i + \nu_i)/2$ and
$v_i = (\mu_i - \nu_i)/2$, the supremum of `bilinearSimplexObj μ ν κ` over the standard simplex
equals the 2D max-min-max value
$\sup_{\beta \in \mathbb{R}} \inf_{\alpha \in \mathbb{R}} \max_i
(\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$. -/
theorem sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad {K : ℕ} [NeZero K]
    (μ ν κ : Fin K → ℝ) :
    sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) =
      sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ α ^ 2 - 2 * ((μ i + ν i) / 2) * α - β ^ 2 +
              2 * ((μ i - ν i) / 2) * β + κ i))) := by
  set S : Set (Fin K → ℝ) := {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}
  set u : Fin K → ℝ := fun i ↦ (μ i + ν i) / 2
  set v : Fin K → ℝ := fun i ↦ (μ i - ν i) / 2
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, pi_single_mem_simplex 0⟩
  obtain ⟨lStar, hlStar_mem, hlStar_max⟩ :=
    (isCompact_simplexSet K).exists_isMaxOn hS_ne (continuous_bilinearSimplexObj μ ν κ).continuousOn
  have hsup_S_eq : sSup (bilinearSimplexObj μ ν κ '' S) = bilinearSimplexObj μ ν κ lStar :=
    IsGreatest.csSup_eq ⟨⟨lStar, hlStar_mem, rfl⟩, fun _ ⟨l, hl, h⟩ ↦ h ▸ hlStar_max hl⟩
  have hbdd_l_α : ∀ (l : Fin K → ℝ) (_ : ∑ i, l i = 1) (β : ℝ),
      BddBelow (Set.range fun α : ℝ ↦
        ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) := by
    intro l hl β
    refine ⟨-(l ⬝ᵥ u) ^ 2 - (β - (l ⬝ᵥ v)) ^ 2 + (l ⬝ᵥ v) ^ 2 + (l ⬝ᵥ κ), ?_⟩
    rintro _ ⟨α, rfl⟩
    dsimp only; rw [saddle_sum_identity hl]; linarith [sq_nonneg (α - (l ⬝ᵥ u))]
  have h_fixed_β : ∀ β : ℝ,
      sSup ((fun l : Fin K → ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) '' S) =
      sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) := by
    intro β
    set L : (Fin K → ℝ) → ℝ → ℝ :=
      fun l α ↦ ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)
    set g : Fin K → ℝ → ℝ := fun i α ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i
    have hconv_α : ∀ l ∈ S, ConvexOn ℝ Set.univ (fun α ↦ L l α) := by
      refine fun l hl ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hpt : ∀ i : Fin K, g i (a • x + b • y) ≤ a * g i x + b * g i y := fun i ↦ by
        dsimp only [g]
        have hident : (a * x + b * y) ^ 2 - (a * x ^ 2 + b * y ^ 2) = -a * b * (x - y) ^ 2 := by
          rw [← one_mul (a * x ^ 2 + b * y ^ 2), ← hab]; ring
        have hconst : (a + b) * (-β ^ 2 + 2 * v i * β + κ i) = -β ^ 2 + 2 * v i * β + κ i := by
          rw [hab, one_mul]
        have hneg : -a * b * (x - y) ^ 2 ≤ 0 := by
          have hnonneg := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)); linarith
        simp only [smul_eq_mul]; linarith
      calc ∑ i, l i * g i (a • x + b • y)
          ≤ ∑ i, l i * (a * g i x + b * g i y) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hl.1 i)
        _ = a • (∑ i, l i * g i x) + b • (∑ i, l i * g i y) := by
            simp only [mul_add, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hconc_l : ∀ α ∈ (Set.univ : Set ℝ), ConcaveOn ℝ S (fun l ↦ L l α) := fun α _ ↦
      ⟨convex_simplexSet K, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
        simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring)⟩
    have hsion := maximinValue_eq_minimaxValue_of_convexOn_concaveOn Set.univ_nonempty hS_ne
      (isCompact_simplexSet K) (fun l hl ↦ by simpa [Set.image_univ] using hbdd_l_α l hl.2 β)
      (fun l _ ↦ Continuous.continuousOn (by
        change Continuous fun α : ℝ ↦ ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)
        fun_prop))
      hconv_α
      (fun α _ ↦ Continuous.continuousOn (by
        change Continuous fun l : Fin K → ℝ ↦
          ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)
        fun_prop))
      hconc_l
    rw [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at hsion
    have hlhs :
        sSup ((fun l ↦ sInf ((fun α ↦ L l α) '' Set.univ)) '' S) =
          sSup ((fun l : Fin K → ℝ ↦
            sInf (Set.range fun α : ℝ ↦
              ∑ i, l i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) '' S) := by
      congr 1; ext z; simp [L, Set.image_univ]
    have hrhs :
        sInf ((fun α ↦ sSup ((fun l ↦ L l α) '' S)) '' Set.univ) =
          sInf (Set.range fun α : ℝ ↦
            Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) := by
      rw [Set.image_univ]; congr 1; ext z; simp only [Set.mem_range]
      refine exists_congr fun α ↦ ?_
      have hsup_eq : sSup ((fun l ↦ L l α) '' S) =
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i α) := by
        refine IsGreatest.csSup_eq ?_
        obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ g i α)
        refine ⟨⟨Pi.single i₀ 1, pi_single_mem_simplex i₀, by
          dsimp only [L]
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          simpa using hi₀_eq.symm⟩, fun _ ⟨l, hl, h⟩ ↦ h ▸ ?_⟩
        calc ∑ i, l i * g i α
            ≤ ∑ i, l i * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ g j α) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun j ↦ g j α) (Finset.mem_univ i)) (hl.1 i)
          _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ g j α) := by
              rw [← Finset.sum_mul, hl.2, one_mul]
      rw [hsup_eq]
    rw [← hlhs, ← hrhs, hsion]
  have hbdd_rhs := bddAbove_range_sInf_sup'_saddleQuad u v κ
  refine le_antisymm ?_ ?_
  · rw [hsup_S_eq, bilinearSimplexObj_eq_sSup_sInf_of_mem hlStar_mem.2]
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨β, hβ⟩ ↦ hβ ▸ le_trans ?_ (le_csSup hbdd_rhs ⟨β, rfl⟩)
    change sInf (Set.range fun α : ℝ ↦
        ∑ i, lStar i * (α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) ≤
      sInf (Set.range fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))
    rw [← h_fixed_β β]
    refine le_csSup ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (v i) ^ 2 + κ i), ?_⟩
      ⟨lStar, hlStar_mem, rfl⟩
    rintro _ ⟨l, hl, rfl⟩
    refine (csInf_le (hbdd_l_α l hl.2 β) ⟨0, rfl⟩).trans ?_
    calc ∑ i, l i * ((0 : ℝ) ^ 2 - 2 * u i * 0 - β ^ 2 + 2 * v i * β + κ i)
        ≤ ∑ i, l i * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v j) ^ 2 + κ j) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((by linarith [sq_nonneg (β - v i)] :
                (0 : ℝ) ^ 2 - 2 * u i * 0 - β ^ 2 + 2 * v i * β + κ i ≤ (v i) ^ 2 + κ i).trans
              (Finset.le_sup' (fun j ↦ (v j) ^ 2 + κ j) (Finset.mem_univ i))) (hl.1 i)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v j) ^ 2 + κ j) := by
          rw [← Finset.sum_mul, hl.2, one_mul]
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨β, hβ⟩ ↦ hβ ▸ ?_
    change sInf (Set.range fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) ≤
      sSup (bilinearSimplexObj μ ν κ '' S)
    rw [← h_fixed_β β]
    refine csSup_le (let ⟨l₀, hl₀⟩ := hS_ne; ⟨_, l₀, hl₀, rfl⟩) fun _ ⟨l, hl, h⟩ ↦ h ▸ ?_
    have hbdd_l : BddAbove (Set.range fun β' : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ∑ i, l i * (α ^ 2 - 2 * u i * α - β' ^ 2 + 2 * v i * β' + κ i))) := by
      refine ⟨(l ⬝ᵥ v) ^ 2 + ((l ⬝ᵥ κ) - (l ⬝ᵥ u) ^ 2), ?_⟩
      rintro _ ⟨β', rfl⟩
      refine (csInf_le (hbdd_l_α l hl.2 β') ⟨l ⬝ᵥ u, rfl⟩).trans ?_
      dsimp only; rw [saddle_sum_identity hl.2]; linarith [sq_nonneg (β' - (l ⬝ᵥ v))]
    have hle_sup := le_csSup hbdd_l ⟨β, rfl⟩
    rw [← bilinearSimplexObj_eq_sSup_sInf_of_mem hl.2] at hle_sup
    rw [hsup_S_eq]
    exact hle_sup.trans (hlStar_max hl)

private lemma two_coord_bilinearSimplexObj {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K)
    (lam : ℝ) :
    bilinearSimplexObj μ ν κ ((1 - lam) • Pi.single i (1 : ℝ) + lam • Pi.single j (1 : ℝ)) =
      (1 - lam) * (κ i - μ i * ν i) + lam * (κ j - μ j * ν j) +
        lam * (1 - lam) * (μ j - μ i) * (ν j - ν i) := by
  have hsum_single : ∀ (f : Fin K → ℝ) (a b : ℝ),
      ((a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) ⬝ᵥ f) = a * f i + b * f j := by
    intro f a b
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
      smul_eq_mul, smul_eq_mul]; ring
  rw [bilinearSimplexObj_apply, hsum_single κ, hsum_single μ, hsum_single ν]; ring

private lemma sSup_image_fin_two_eq {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) :
    sSup (Set.range fun β : ℝ ↦
      sInf (Set.range fun α : ℝ ↦
        max (α ^ 2 - 2 * ((μ i + ν i) / 2) * α - β ^ 2 + 2 * ((μ i - ν i) / 2) * β + κ i)
          (α ^ 2 - 2 * ((μ j + ν j) / 2) * α - β ^ 2 + 2 * ((μ j - ν j) / 2) * β + κ j))) =
      max (max (κ i - μ i * ν i) (κ j - μ j * ν j))
        (qpPairQuad μ ν κ i j (qpPairClamp μ ν κ i j)) := by
  let μ2 : Fin 2 → ℝ := ![μ i, μ j]
  let ν2 : Fin 2 → ℝ := ![ν i, ν j]
  let κ2 : Fin 2 → ℝ := ![κ i, κ j]
  have hbridge := sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad μ2 ν2 κ2
  have hsup2 : ∀ f : Fin 2 → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
    intro f
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
    fin_cases t <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hfun2 :
      (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun t : Fin 2 ↦ α ^ 2 - 2 * ((μ2 t + ν2 t) / 2) * α - β ^ 2 +
              2 * ((μ2 t - ν2 t) / 2) * β + κ2 t))) =
      (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          max (α ^ 2 - 2 * ((μ i + ν i) / 2) * α - β ^ 2 + 2 * ((μ i - ν i) / 2) * β + κ i)
            (α ^ 2 - 2 * ((μ j + ν j) / 2) * α - β ^ 2 + 2 * ((μ j - ν j) / 2) * β + κ j))) := by
    simp_rw [hsup2]; rfl
  have hdom2 :
      bilinearSimplexObj μ2 ν2 κ2 '' {l : Fin 2 → ℝ | (∀ t, 0 ≤ l t) ∧ ∑ t, l t = 1} =
        (fun lam : ℝ ↦
          (1 - lam) * (κ i - μ i * ν i) + lam * (κ j - μ j * ν j) +
            lam * (1 - lam) * (μ j - μ i) * (ν j - ν i)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l 1, ⟨hl.1 1, hl.2 ▸ Finset.single_le_sum (fun t _ ↦ hl.1 t) (Finset.mem_univ 1)⟩, ?_⟩
      have hl0 : l 0 = 1 - l 1 := by have h := hl.2; rw [Fin.sum_univ_two] at h; linarith
      simp only [bilinearSimplexObj_apply, dotProduct, Fin.sum_univ_two, μ2, ν2, κ2,
        Matrix.cons_val_zero, Matrix.cons_val_one, hl0]; ring
    · rintro ⟨lam, hlam, rfl⟩
      refine ⟨![1 - lam, lam],
        ⟨fun t ↦ by fin_cases t <;> [exact sub_nonneg.mpr hlam.2; exact hlam.1],
        by simp [Fin.sum_univ_two]⟩, ?_⟩
      simp only [bilinearSimplexObj_apply, dotProduct, Fin.sum_univ_two, μ2, ν2, κ2,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [← hfun2, ← hbridge, hdom2, sSup_image_Icc_convexQuad, ← qpPairQuad_eq_pairCovQuad,
    ← qpPairClamp_eq_pairCovClamp]

/-- Image-set equivalence between the coordinate-predicate standard simplex
`{l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}` and `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem image_bilinearSimplexObj_simplex_eq_range_stdSimplex {K : ℕ} (μ ν κ : Fin K → ℝ) :
    bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} =
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin K) ↦
        bilinearSimplexObj μ ν κ (s.weights : Fin K → ℝ)) := by
  ext y; simp [simplexSet_eq_range_stdSimplex]

/-- **Exact closed-form simplex bilinear quadratic maximum ($K \ge 2$, strict pairs)**: for
$K \ge 2$ and $\mu, \nu, \kappa : \mathrm{Fin}\, K \to \mathbb{R}$, the maximum of
`bilinearSimplexObj μ ν κ` on the standard simplex is attained and equals
$\max\bigl(\max_i (\kappa_i - \mu_i \nu_i),\, \max_{i < j} q_{ij}(\tilde{\mu}_{ij})\bigr)$. -/
theorem isGreatest_image_bilinearSimplexObj_of_two_le {K : ℕ} (hK : 2 ≤ K)
    (μ ν κ : Fin K → ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    IsGreatest
      (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1})
      (max (Finset.univ.sup' hUniv (fun i ↦ κ i - μ i * ν i))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
          (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2)))) := by
  have : NeZero K := ⟨by omega⟩
  intro hUniv hPairs
  set S : Set (Fin K → ℝ) := {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}
  set V : ℝ :=
    max (Finset.univ.sup' hUniv (fun i ↦ κ i - μ i * ν i))
      ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2)))
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, pi_single_mem_simplex 0⟩
  obtain ⟨lStar, hlStar_mem, hlStar_max⟩ :=
    (isCompact_simplexSet K).exists_isMaxOn hS_ne (continuous_bilinearSimplexObj μ ν κ).continuousOn
  have hS_great : IsGreatest (bilinearSimplexObj μ ν κ '' S) (bilinearSimplexObj μ ν κ lStar) :=
    ⟨⟨lStar, hlStar_mem, rfl⟩, fun _ ⟨l, hl, h⟩ ↦ h ▸ hlStar_max hl⟩
  have hV_eq : sSup (bilinearSimplexObj μ ν κ '' S) = V := by
    let pairMax : Fin K × Fin K → ℝ := fun q ↦
      max (max (κ q.1 - μ q.1 * ν q.1) (κ q.2 - μ q.2 * ν q.2))
        (qpPairQuad μ ν κ q.1 q.2 (qpPairClamp μ ν κ q.1 q.2))
    rw [sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad, sSup_sInf_sup'_saddleQuad_eq_sup'_pairs hK,
      Finset.sup'_congr hPairs rfl fun p _ ↦ sSup_image_fin_two_eq μ ν κ p.1 p.2]
    refine le_antisymm (Finset.sup'_le hPairs _ fun p hp ↦ max_le (max_le
      ((Finset.le_sup' (fun i ↦ κ i - μ i * ν i) (Finset.mem_univ p.1)).trans (le_max_left _ _))
      ((Finset.le_sup' (fun i ↦ κ i - μ i * ν i) (Finset.mem_univ p.2)).trans (le_max_left _ _)))
      ((Finset.le_sup' (fun q : Fin K × Fin K ↦
        qpPairQuad μ ν κ q.1 q.2 (qpPairClamp μ ν κ q.1 q.2)) hp).trans (le_max_right _ _)))
      (max_le (Finset.sup'_le hUniv _ fun i _ ↦ ?_)
        (Finset.sup'_le hPairs _ fun p hp ↦ (le_max_right _ _).trans (Finset.le_sup' pairMax hp)))
    by_cases hi0 : (i : ℕ) = 0
    · refine (le_max_left _ _).trans ((le_max_left _ _).trans (Finset.le_sup' pairMax
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, ⟨1, by omega⟩),
          by change (i : ℕ) < 1; simp [hi0]⟩)))
    · refine (le_max_right _ _).trans ((le_max_left _ _).trans (Finset.le_sup' pairMax
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩, i),
          by change 0 < (i : ℕ); omega⟩)))
  rwa [← hV_eq, hS_great.csSup_eq]

/-- Closed-form `sSup` of `bilinearSimplexObj μ ν κ` on the standard simplex for $K \ge 2$ over
strict index pairs $i < j$. -/
theorem sSup_image_bilinearSimplexObj_of_two_le {K : ℕ} (hK : 2 ≤ K) (μ ν κ : Fin K → ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) =
      max (Finset.univ.sup' hUniv (fun i ↦ κ i - μ i * ν i))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
          (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))) :=
  (isGreatest_image_bilinearSimplexObj_of_two_le hK μ ν κ).csSup_eq

/-- **Closed-form bilinear QP maximum over all $K \ge 1$**: for any $K \ge 1$ (`[NeZero K]`) and
$\mu, \nu, \kappa : \mathrm{Fin}\, K \to \mathbb{R}$, `bilinearSimplexObj μ ν κ` attains its
maximum over the standard simplex with greatest value
$\max\bigl(\max_i (\kappa_i - \mu_i \nu_i),\, \max_{i \le j} q_{ij}(\tilde{\mu}_{ij})\bigr)$. -/
theorem isGreatest_image_bilinearSimplexObj {K : ℕ} [NeZero K] (μ ν κ : Fin K → ℝ) :
    IsGreatest
      (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1})
      (max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i * ν i))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup'
          ⟨(0, 0), by simp⟩
          (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2)))) := by
  have hK_pos : 0 < K := NeZero.pos K
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK_pos) with hK1 | hK2
  · subst hK1
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ p.1 ≤ p.2) = {(0, 0)} := by
      ext p; rcases p with ⟨a, b⟩; fin_cases a; fin_cases b; simp
    simp only [huniv, hfilt, Finset.sup'_singleton, qpPairQuad_apply, ne_eq, not_true_eq_false,
      and_self, ↓reduceIte, max_self]
    refine ⟨⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp⟩,
        by simp [bilinearSimplexObj_apply, dotProduct]⟩,
      fun _ ⟨l, hl, h⟩ ↦ h ▸ by
        have hl0 : l 0 = 1 := by simpa using hl.2
        simp [bilinearSimplexObj_apply, dotProduct, hl0]⟩
  · have hstrict := isGreatest_image_bilinearSimplexObj_of_two_le hK2 μ ν κ
    suffices hEq :
        max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i * ν i))
          ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup'
            ⟨(⟨0, by omega⟩, ⟨1, hK2⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩⟩
            (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))) =
        max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i * ν i))
          ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup' ⟨(0, 0), by simp⟩
            (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))) by
      rwa [← hEq]
    refine le_antisymm
      (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun p hp ↦ (Finset.le_sup'
        (fun q : Fin K × Fin K ↦ qpPairQuad μ ν κ q.1 q.2 (qpPairClamp μ ν κ q.1 q.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.le⟩)).trans
        (le_max_right _ _)))
      (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun p hp ↦ ?_))
    rcases eq_or_lt_of_le (Finset.mem_filter.mp hp).2 with hp_eq | hp_lt
    · rw [← hp_eq]; simp only [qpPairQuad_apply, ne_eq, not_true_eq_false, and_self, ↓reduceIte]
      exact (Finset.le_sup' (fun i ↦ κ i - μ i * ν i) (Finset.mem_univ p.1)).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun q : Fin K × Fin K ↦
        qpPairQuad μ ν κ q.1 q.2 (qpPairClamp μ ν κ q.1 q.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_lt⟩)).trans (le_max_right _ _)

/-- Closed-form `sSup` of `bilinearSimplexObj μ ν κ` on the standard simplex for all $K \ge 1$. -/
theorem sSup_image_bilinearSimplexObj {K : ℕ} [NeZero K] (μ ν κ : Fin K → ℝ) :
    sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) =
      max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i * ν i))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup'
          ⟨(0, 0), by simp⟩
          (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))) :=
  (isGreatest_image_bilinearSimplexObj μ ν κ).csSup_eq

/-- Closed-form optimal edge weight $\lambda_{i_0}^*$ placed at coordinate $i_0$ along an optimal
two-coordinate edge $(i_0, j_0)$:
$\lambda_{i_0}^* = \frac{1}{2} - \frac{\kappa_{j_0} - \mu_{j_0} \nu_{j_0} - \kappa_{i_0} +
\mu_{i_0} \nu_{i_0}}{2(\mu_{j_0} - \mu_{i_0})(\nu_{j_0} - \nu_{i_0})}$. -/
noncomputable def qpEdgeWeight {K : ℕ} (μ ν κ : Fin K → ℝ) (i₀ j₀ : Fin K) : ℝ :=
  1 / 2 - (κ j₀ - μ j₀ * ν j₀ - κ i₀ + μ i₀ * ν i₀) /
    (2 * (μ j₀ - μ i₀) * (ν j₀ - ν i₀))

/-- Definitional formula for `Papers.«arxiv-2402.17462».qpEdgeWeight`. -/
theorem qpEdgeWeight_def {K : ℕ} (μ ν κ : Fin K → ℝ) (i₀ j₀ : Fin K) :
    qpEdgeWeight μ ν κ i₀ j₀ =
      1 / 2 - (κ j₀ - μ j₀ * ν j₀ - κ i₀ + μ i₀ * ν i₀) /
        (2 * (μ j₀ - μ i₀) * (ν j₀ - ν i₀)) :=
  rfl

/-- Primal edge candidate vector $l^* \in \Delta^K$ placing weight `qpEdgeWeight μ ν κ i₀ j₀` at
$i_0$, weight $1 - \mathrm{qpEdgeWeight}\,\mu\,\nu\,\kappa\, i_0\, j_0$ at $j_0$, and $0$ at
all other coordinates. -/
noncomputable def qpEdgeOpt {K : ℕ} (μ ν κ : Fin K → ℝ) (i₀ j₀ : Fin K) : Fin K → ℝ :=
  qpEdgeWeight μ ν κ i₀ j₀ • Pi.single i₀ (1 : ℝ) +
    (1 - qpEdgeWeight μ ν κ i₀ j₀) • Pi.single j₀ (1 : ℝ)

/-- Unapplied definitional formula for `Papers.«arxiv-2402.17462».qpEdgeOpt`. -/
theorem qpEdgeOpt_def {K : ℕ} (μ ν κ : Fin K → ℝ) (i₀ j₀ : Fin K) :
    qpEdgeOpt μ ν κ i₀ j₀ =
      qpEdgeWeight μ ν κ i₀ j₀ • Pi.single i₀ (1 : ℝ) +
        (1 - qpEdgeWeight μ ν κ i₀ j₀) • Pi.single j₀ (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem qpEdgeOpt_apply {K : ℕ} (μ ν κ : Fin K → ℝ) (i₀ j₀ t : Fin K) :
    qpEdgeOpt μ ν κ i₀ j₀ t =
      (if t = i₀ then qpEdgeWeight μ ν κ i₀ j₀ else 0) +
        (if t = j₀ then 1 - qpEdgeWeight μ ν κ i₀ j₀ else 0) := by
  simp [qpEdgeOpt_def, Pi.single_apply, eq_comm]

/-- **Vertex optimal primal solution**: if the optimal value $V$ equals
$\kappa_{i_0} - \mu_{i_0} \nu_{i_0}$ for some vertex index $i_0$, then the Dirac vector
$\mathrm{Pi.single}\, i_0\, 1$ lies in the standard simplex and is a global maximizer (`IsMaxOn`)
of `bilinearSimplexObj μ ν κ` attaining $V$. -/
theorem single_mem_simplex_and_isMaxOn_of_sSup_eq {K : ℕ} [NeZero K]
    (μ ν κ : Fin K → ℝ) {i₀ : Fin K}
    (hi₀ : sSup (bilinearSimplexObj μ ν κ ''
      {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) = κ i₀ - μ i₀ * ν i₀) :
    Pi.single i₀ (1 : ℝ) ∈ {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} ∧
      IsMaxOn (bilinearSimplexObj μ ν κ)
        {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} (Pi.single i₀ (1 : ℝ)) ∧
      bilinearSimplexObj μ ν κ (Pi.single i₀ (1 : ℝ)) =
        sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) := by
  have hval : bilinearSimplexObj μ ν κ (Pi.single i₀ (1 : ℝ)) =
      sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) := by
    rw [bilinearSimplexObj_single, hi₀]
  exact ⟨pi_single_mem_simplex i₀,
    fun l hl ↦ hval ▸ le_csSup (isGreatest_image_bilinearSimplexObj μ ν κ).bddAbove ⟨l, hl, rfl⟩,
    hval⟩

/-- **Existence of strict optimal edge pair in the non-vertex case**: if no vertex
$\kappa_i - \mu_i \nu_i$ achieves the simplex quadratic maximum $V$, then there exists a strict
index pair $i_0 < j_0$ such that $V = q_{i_0 j_0}(\tilde{\mu}_{i_0 j_0})$. -/
theorem exists_lt_sSup_eq_qpPairQuad_of_forall_ne {K : ℕ} [NeZero K]
    (μ ν κ : Fin K → ℝ)
    (hno : ∀ i : Fin K,
      sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}) ≠
        κ i - μ i * ν i) :
    ∃ i₀ j₀ : Fin K, i₀ < j₀ ∧
      sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}) =
        qpPairQuad μ ν κ i₀ j₀ (qpPairClamp μ ν κ i₀ j₀) := by
  have hK_pos : 0 < K := NeZero.pos K
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK_pos) with hK1 | hK2
  · subst hK1
    have hEq := sSup_image_bilinearSimplexObj μ ν κ
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ p.1 ≤ p.2) = {(0, 0)} := by
      ext p; rcases p with ⟨a, b⟩; fin_cases a; fin_cases b; simp
    simp only [huniv, hfilt, Finset.sup'_singleton, qpPairQuad_apply, ne_eq, not_true_eq_false,
      and_self, ↓reduceIte, max_self] at hEq
    exact absurd hEq (hno 0)
  · have hEq := sSup_image_bilinearSimplexObj_of_two_le hK2 μ ν κ
    dsimp only at hEq
    set V := sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1})
    set hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, hK2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩⟩
    set M₁ := Finset.univ.sup' hUniv (fun i ↦ κ i - μ i * ν i)
    set M₂ := (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
      (fun p ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))
    have hM₁_ne : V ≠ M₁ := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hUniv (fun i ↦ κ i - μ i * ν i)
      change V ≠ Finset.univ.sup' hUniv (fun i ↦ κ i - μ i * ν i)
      rw [hi₀]; exact hno i₀
    have hV_eq_M₂ : V = M₂ := by
      rcases max_cases M₁ M₂ with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd (hEq.trans h1) hM₁_ne
      · exact hEq.trans h2
    obtain ⟨⟨i₀, j₀⟩, hij_mem, hij_eq⟩ := Finset.exists_mem_eq_sup' hPairs
      (fun p : Fin K × Fin K ↦ qpPairQuad μ ν κ p.1 p.2 (qpPairClamp μ ν κ p.1 p.2))
    exact ⟨i₀, j₀, (Finset.mem_filter.mp hij_mem).2, hV_eq_M₂.trans hij_eq⟩

/-- **Edge optimal primal solution in the non-vertex case**: whenever no vertex attains $V$ and
$i_0 < j_0$ attains $V = q_{i_0 j_0}(\tilde{\mu}_{i_0 j_0})$, we have
$\mu_{j_0} \ne \mu_{i_0}$, $\nu_{j_0} \ne \nu_{i_0}$, `qpEdgeOpt μ ν κ i₀ j₀` lies in the
standard simplex, and `qpEdgeOpt μ ν κ i₀ j₀` is a global maximizer (`IsMaxOn`) of
`bilinearSimplexObj μ ν κ` attaining $V$. -/
theorem qpEdgeOpt_mem_and_isMaxOn_of_sSup_eq {K : ℕ} [NeZero K]
    (μ ν κ : Fin K → ℝ)
    (hno : ∀ i : Fin K,
      sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}) ≠
        κ i - μ i * ν i)
    {i₀ j₀ : Fin K} (hij : i₀ < j₀)
    (heq : sSup (bilinearSimplexObj μ ν κ ''
      {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}) =
        qpPairQuad μ ν κ i₀ j₀ (qpPairClamp μ ν κ i₀ j₀)) :
    μ j₀ ≠ μ i₀ ∧ ν j₀ ≠ ν i₀ ∧
      qpEdgeOpt μ ν κ i₀ j₀ ∈ {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1} ∧
      IsMaxOn (bilinearSimplexObj μ ν κ)
        {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1} (qpEdgeOpt μ ν κ i₀ j₀) ∧
      bilinearSimplexObj μ ν κ (qpEdgeOpt μ ν κ i₀ j₀) =
        sSup (bilinearSimplexObj μ ν κ '' {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}) := by
  set S : Set (Fin K → ℝ) := {l : Fin K → ℝ | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1}
  set V : ℝ := sSup (bilinearSimplexObj μ ν κ '' S)
  have hbdd := (isGreatest_image_bilinearSimplexObj μ ν κ).bddAbove
  have hc_lt_V : ∀ i : Fin K, κ i - μ i * ν i < V := fun i ↦ lt_of_le_of_ne (by
    rw [← bilinearSimplexObj_single μ ν κ i]
    exact le_csSup hbdd ⟨Pi.single i 1, pi_single_mem_simplex i, rfl⟩) (hno i).symm
  have hne_pair : μ i₀ ≠ μ j₀ ∧ ν i₀ ≠ ν j₀ := by
    by_contra hnot
    have heq' := heq
    rw [qpPairQuad_apply, ite_eq_right hnot] at heq'
    exact (hc_lt_V i₀).ne heq'.symm
  have hμ_ne : μ j₀ ≠ μ i₀ := hne_pair.1.symm
  have hν_ne : ν j₀ ≠ ν i₀ := hne_pair.2.symm
  set c₁ : ℝ := κ i₀ - μ i₀ * ν i₀
  set c₂ : ℝ := κ j₀ - μ j₀ * ν j₀
  have hclamp_not_bdry :
      qpPairClamp μ ν κ i₀ j₀ ≠ ν i₀ ∧ qpPairClamp μ ν κ i₀ j₀ ≠ ν j₀ := by
    constructor
    · intro h
      have hq : qpPairQuad μ ν κ i₀ j₀ (ν i₀) = c₁ := by
        rw [qpPairQuad_apply, ite_eq_left hne_pair]; ring
      rw [h, hq] at heq; exact (hc_lt_V i₀).ne heq.symm
    · intro h
      have hq : qpPairQuad μ ν κ i₀ j₀ (ν j₀) = c₂ := by
        rw [qpPairQuad_apply, ite_eq_left hne_pair]
        have hsub : ν j₀ - ν i₀ ≠ 0 := sub_ne_zero.mpr hν_ne
        field_simp [hsub]; ring
      rw [h, hq] at heq; exact (hc_lt_V j₀).ne heq.symm
  have hclamp_interior :
      min (ν i₀) (ν j₀) < qpPairClamp μ ν κ i₀ j₀ ∧
        qpPairClamp μ ν κ i₀ j₀ < max (ν i₀) (ν j₀) := by
    have hmem := pairCovClamp_mem_Icc (μ i₀) (ν i₀) c₁ (μ j₀) (ν j₀) c₂
    rw [← qpPairClamp_eq_pairCovClamp] at hmem
    rcases le_total (ν i₀) (ν j₀) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hmem ⊢
      exact ⟨lt_of_le_of_ne hmem.1 hclamp_not_bdry.1.symm, lt_of_le_of_ne hmem.2 hclamp_not_bdry.2⟩
    · rw [min_eq_right hle, max_eq_left hle] at hmem ⊢
      exact ⟨lt_of_le_of_ne hmem.1 hclamp_not_bdry.2.symm, lt_of_le_of_ne hmem.2 hclamp_not_bdry.1⟩
  set r : ℝ := (c₂ - c₁) / (2 * (μ j₀ - μ i₀)) + (ν i₀ + ν j₀) / 2
  have hclamp_eq_r : qpPairClamp μ ν κ i₀ j₀ = r := by
    have hdef : qpPairClamp μ ν κ i₀ j₀ = (r ⊔ min (ν i₀) (ν j₀)) ⊓ max (ν i₀) (ν j₀) := by
      rw [qpPairClamp_apply, ite_eq_left hne_pair]
      dsimp only [r, c₁, c₂]; congr 3; ring
    rw [hdef] at hclamp_interior ⊢
    rcases le_total r (min (ν i₀) (ν j₀)) with hr_le | hr_ge
    · exact absurd (by rw [sup_eq_right.mpr hr_le, inf_eq_left.mpr min_le_max] :
        (r ⊔ min (ν i₀) (ν j₀)) ⊓ max (ν i₀) (ν j₀) = min (ν i₀) (ν j₀)) hclamp_interior.1.ne'
    · rcases le_or_gt (max (ν i₀) (ν j₀)) r with hr_max | hr_lt_max
      · exact absurd (by rw [sup_eq_left.mpr hr_ge, inf_eq_right.mpr hr_max] :
          (r ⊔ min (ν i₀) (ν j₀)) ⊓ max (ν i₀) (ν j₀) = max (ν i₀) (ν j₀)) hclamp_interior.2.ne
      · rw [sup_eq_left.mpr hr_ge, inf_eq_left.mpr hr_lt_max.le]
  have hr_interior : min (ν i₀) (ν j₀) < r ∧ r < max (ν i₀) (ν j₀) := by rwa [← hclamp_eq_r]
  have hw_eq : qpEdgeWeight μ ν κ i₀ j₀ = 1 - (r - ν i₀) / (ν j₀ - ν i₀) := by
    rw [qpEdgeWeight_def]; dsimp only [r, c₁, c₂]
    have h1 : 2 * (μ j₀ - μ i₀) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hμ_ne)
    have h2 : ν j₀ - ν i₀ ≠ 0 := sub_ne_zero.mpr hν_ne
    field_simp [h1, h2]; ring
  have hw_bounds : 0 < qpEdgeWeight μ ν κ i₀ j₀ ∧ qpEdgeWeight μ ν κ i₀ j₀ < 1 := by
    rw [hw_eq]
    rcases lt_or_gt_of_ne hne_pair.2 with hνlt | hνgt
    · rw [min_eq_left hνlt.le, max_eq_right hνlt.le] at hr_interior
      have hdiv_pos : 0 < (r - ν i₀) / (ν j₀ - ν i₀) :=
        div_pos (sub_pos.mpr hr_interior.1) (sub_pos.mpr hνlt)
      have hdiv_lt : (r - ν i₀) / (ν j₀ - ν i₀) < 1 :=
        (div_lt_one (sub_pos.mpr hνlt)).mpr (by linarith [hr_interior.2])
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hνgt.le, max_eq_left hνgt.le] at hr_interior
      have hdiv_pos : 0 < (r - ν i₀) / (ν j₀ - ν i₀) :=
        div_pos_of_neg_of_neg (sub_neg.mpr hr_interior.2) (sub_neg.mpr hνgt)
      have hdiv_lt : (r - ν i₀) / (ν j₀ - ν i₀) < 1 := by
        rw [div_lt_one_of_neg (sub_neg.mpr hνgt)]; linarith [hr_interior.1]
      exact ⟨by linarith, by linarith⟩
  have hmem_opt : qpEdgeOpt μ ν κ i₀ j₀ ∈ S := by
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [qpEdgeOpt_apply]
      by_cases hti : t = i₀
      · rw [ite_eq_left hti, ite_eq_right (hti ▸ hij.ne), add_zero]; exact hw_bounds.1.le
      · by_cases htj : t = j₀
        · rw [ite_eq_right hti, ite_eq_left htj, zero_add]; exact sub_nonneg.mpr hw_bounds.2.le
        · rw [ite_eq_right hti, ite_eq_right htj, add_zero]
    · simp only [qpEdgeOpt_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_pi_single', Finset.sum_pi_single']
      simp
  have hval_opt : bilinearSimplexObj μ ν κ (qpEdgeOpt μ ν κ i₀ j₀) = V := by
    set lam : ℝ := 1 - qpEdgeWeight μ ν κ i₀ j₀
    have hopt_rewrite : qpEdgeOpt μ ν κ i₀ j₀ =
        (1 - lam) • Pi.single i₀ (1 : ℝ) + lam • Pi.single j₀ (1 : ℝ) := by
      rw [qpEdgeOpt_def, show qpEdgeWeight μ ν κ i₀ j₀ = 1 - lam by dsimp only [lam]; ring]
      dsimp only [lam]; congr 1; ring_nf
    rw [hopt_rewrite, two_coord_bilinearSimplexObj μ ν κ i₀ j₀ lam]
    have hx_eq : ν i₀ + lam * (ν j₀ - ν i₀) = qpPairClamp μ ν κ i₀ j₀ := by
      rw [show lam = (r - ν i₀) / (ν j₀ - ν i₀) by dsimp only [lam]; linarith [hw_eq],
        hclamp_eq_r]
      have hsub : ν j₀ - ν i₀ ≠ 0 := sub_ne_zero.mpr hν_ne
      field_simp [hsub]; ring
    have hlin := pairCovQuad_linear_param (c₁ := c₁) (c₂ := c₂) hne_pair.1 hne_pair.2 lam
    rw [hx_eq, ← qpPairQuad_eq_pairCovQuad] at hlin
    exact hlin.symm.trans heq.symm
  exact ⟨hμ_ne, hν_ne, hmem_opt, fun l hl ↦ hval_opt ▸ le_csSup hbdd ⟨l, hl, rfl⟩, hval_opt⟩

end SimplexBilinearQP

end Papers.arxiv_2402_17462
