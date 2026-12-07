module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, "Effective Method with
Compression for Distributed and Federated Cocoercive Variational Inequalities",
arXiv:2412.14935 (arXiv:2412.14935v1), https://arxiv.org/abs/2412.14935v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_14935.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bilinear Saddle-Point Repairs, Counterexamples, and Witnesses (`arXiv:2412.14935v1`)

Formal counterexamples, repaired finite-sum bilinear saddle-point theorems, and concrete
intended-domain `MARINA` instantiations anchored to `arxiv.tex`
(`arXiv:2412.14935v1`):

1. **Omitted stepsize upper bound in Lemma 2 (`arxiv.tex:391-395`)**: the lemma
   omits the stepsize condition $\gamma < \frac{1}{\ell (1 + \alpha / n)}$. For both
   $\gamma > \frac{1}{\ell (1 + \alpha / n)}$ and the boundary value
   $\gamma = \frac{1}{\ell (1 + \alpha / n)}$, every standing and local assumption holds while the
   claimed upper bound fails (`erratum1_lemma2_counterexample`,
   `erratum1_lemma2_boundary_counterexample`).
2. **Bilinear saddle-point cocoercivity constant in Section 6 (`arxiv.tex:541`)**: for the
   finite-sum bilinear saddle-point problem with $n = 10$, $d = 100$, and $\lambda = 1$, the paper
   writes $\ell = \|A\|_2^2 / \lambda$, which fails cocoercivity of $F$ for every $\lambda > 0$
   (`erratum2_bilinear_cocoercivity_counterexample`). The sharp global cocoercivity modulus of $F$
   is $\lambda + \|A\|_2^2 / \lambda$, and every local operator $F_i$ is
   $(\lambda + \|A_i\|_2^2 / \lambda)$-cocoercive
   (`isCocoercive_finiteSumOp_matrixBilinearSaddleOp`, `local_cocoercive_matrixBilinearSaddleOp`,
   with universal sharpness in `section6_sharpness_for_arbitrary_matrices`).
3. **Bilinear saddle-point Lipschitz constant in Section 6 (`arxiv.tex:539`)**: for the same
   finite-sum bilinear saddle-point problem, the paper states that the problem is $L$-smooth with
   $L = \|A\|_2$. Both $F = (\nabla_x g, -\nabla_y g)$ and $\nabla g = (\nabla_x g, \nabla_y g)$
   fail to be $\|A\|_2$-Lipschitz (`erratum3_bilinear_lipschitz_counterexample`). The sharp
   Lipschitz modulus of both $F$ and $\nabla g$ is $\sqrt{\lambda^2 + \|A\|_2^2}$
   (`lipschitzWith_bilinearFiniteSumGrad`, `lipschitzWith_finiteSumOp_matrixBilinearSaddleOp`).
4. **Concrete intended-domain `MARINA` witnesses**: end-to-end joint instantiation of all
   convergence and communication-complexity theorems on a heterogeneous
   $n = 10, d = 100, \lambda = 1$ finite-sum bilinear saddle-point problem
   (`section6_marina_bilinear_witness`) and on a heterogeneous $n = 10, d = 110$ minimization
   problem with $\mathrm{Rand}\text{-}K$ sparsification (`remark_1_randK_minimization_witness`).

## Main declarations

- `Papers.arxiv_2412_14935.erratum1_lemma2_counterexample`
- `Papers.arxiv_2412_14935.erratum1_lemma2_boundary_counterexample`
- `Papers.arxiv_2412_14935.erratum2_bilinear_cocoercivity_counterexample`
- `Papers.arxiv_2412_14935.erratum3_bilinear_lipschitz_counterexample`
- `Papers.arxiv_2412_14935.bilinearFiniteSumObj`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumObj_def`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumObj_eq_avg`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumGrad`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumGrad_def`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumGrad_eq_avg`,
  `Papers.arxiv_2412_14935.finiteSumOp_matrixBilinearSaddleOp_eq_avg`,
  `Papers.arxiv_2412_14935.hasGradientAt_bilinearFiniteSumObj_fst`,
  `Papers.arxiv_2412_14935.hasGradientAt_bilinearFiniteSumObj_snd`,
  `Papers.arxiv_2412_14935.hasGradientAt_bilinearFiniteSumObj`,
  `Papers.arxiv_2412_14935.strongConvexOn_bilinearFiniteSumObj_fst`,
  `Papers.arxiv_2412_14935.strongConvexOn_neg_bilinearFiniteSumObj_snd`,
  `Papers.arxiv_2412_14935.isSaddlePointOn_univ_iff_bilinearFiniteSum_eq_zero`,
  `Papers.arxiv_2412_14935.norm_bilinearFiniteSumGrad_sub_sq_eq`,
  `Papers.arxiv_2412_14935.lipschitzWith_bilinearFiniteSumGrad`,
  `Papers.arxiv_2412_14935.lipschitzWith_finiteSumOp_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.isCocoercive_finiteSumOp_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.local_cocoercive_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.section6_sharpness_for_arbitrary_matrices`,
  `Papers.arxiv_2412_14935.section6_marina_bilinear_witness`,
  `Papers.arxiv_2412_14935.remark_1_randK_minimization_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

- Lemma 2 (`arxiv.tex:391-395`):
  `Papers.arxiv_2412_14935.erratum1_lemma2_counterexample`,
  `Papers.arxiv_2412_14935.erratum1_lemma2_boundary_counterexample`.
- Section 6 analytical finite-sum bilinear saddle-point setup (`arxiv.tex:535-542`):
  `Papers.arxiv_2412_14935.bilinearFiniteSumObj`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumGrad`,
  `Papers.arxiv_2412_14935.bilinearFiniteSumObj_eq_avg`,
  `Papers.arxiv_2412_14935.finiteSumOp_matrixBilinearSaddleOp_eq_avg`,
  `Papers.arxiv_2412_14935.hasGradientAt_bilinearFiniteSumObj`,
  `Papers.arxiv_2412_14935.strongConvexOn_bilinearFiniteSumObj_fst`,
  `Papers.arxiv_2412_14935.strongConvexOn_neg_bilinearFiniteSumObj_snd`,
  `Papers.arxiv_2412_14935.isSaddlePointOn_univ_iff_bilinearFiniteSum_eq_zero`,
  `Papers.arxiv_2412_14935.section6_marina_bilinear_witness`,
  `Papers.arxiv_2412_14935.remark_1_randK_minimization_witness`.
- Section 6 cocoercivity constant (`arxiv.tex:541`):
  `Papers.arxiv_2412_14935.erratum2_bilinear_cocoercivity_counterexample`,
  `Papers.arxiv_2412_14935.isCocoercive_finiteSumOp_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.local_cocoercive_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.section6_sharpness_for_arbitrary_matrices`.
- Section 6 smoothness / Lipschitz constant (`arxiv.tex:539`):
  `Papers.arxiv_2412_14935.erratum3_bilinear_lipschitz_counterexample`,
  `Papers.arxiv_2412_14935.lipschitzWith_bilinearFiniteSumGrad`,
  `Papers.arxiv_2412_14935.lipschitzWith_finiteSumOp_matrixBilinearSaddleOp`,
  `Papers.arxiv_2412_14935.section6_sharpness_for_arbitrary_matrices`.

## Formalization Notes

- Lemma 2 (`arxiv.tex:391-395`): omits $\gamma < \frac{1}{\ell (1 + \alpha / n)}$.
- Section 6 (`arxiv.tex:541`): writes $\ell = \|A\|_2^2 / \lambda$ instead of
  $\ell = \lambda + \|A\|_2^2 / \lambda$.
- Section 6 (`arxiv.tex:539`): writes $L = \|A\|_2$ instead of
  $L = \sqrt{\lambda^2 + \|A\|_2^2}$.
-/

public section

open MeasureTheory ProbabilityTheory Optimization
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2412_14935

/-! ### Helper Lemmas for Lemma 2 Counterexamples -/

private lemma finiteSumOp_id_finOne (z : ℝ) :
    finiteSumOp (fun (_ : Fin 1) (x : ℝ) ↦ x) z = z := by
  rw [finiteSumOp_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]

private lemma marinaEpoch_id_finOne_stepOne (γ : ℝ) (ξ : (ℕ × Fin 1) → Bool) :
    marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z) (Optimization.rademacherCompressor (H := ℝ))
      γ 1 (Function.curry ξ) 1 =
      (1 - γ, 1 + Optimization.rademacherCompressor (ξ (0, 0)) (-γ)) := by
  rw [marinaEpoch_succ, marinaEpoch_zero, finiteSumOp_id_finOne]
  refine Prod.ext ?_ ?_
  · rw [marinaStep_fst, smul_eq_mul, mul_one]
  · rw [marinaStep_snd, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul, mul_one, sub_sub_cancel_left]
    rfl

private lemma erratum1_cocoercive_id :
    ∀ i : Fin 1, ∀ u v : ℝ,
      ‖(fun (_ : Fin 1) (z : ℝ) ↦ z) i u - (fun (_ : Fin 1) (z : ℝ) ↦ z) i v‖ ^ 2 ≤
        (1 : ℝ) * ⟪(fun (_ : Fin 1) (z : ℝ) ↦ z) i u -
          (fun (_ : Fin 1) (z : ℝ) ↦ z) i v, u - v⟫_ℝ := by
  intro _ u v
  rw [one_mul, real_inner_self_eq_norm_sq]

private lemma erratum1_stronglyMonotone_id :
    IsStronglyMonotoneOperator (1 : ℝ)
      (finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z)) := by
  rw [isStronglyMonotoneOperator_iff]
  intro u v
  rw [finiteSumOp_id_finOne, finiteSumOp_id_finOne, one_mul, real_inner_self_eq_norm_sq]

private lemma integral_erratum1_lhs (γ : ℝ) :
    ∫ p : Unit × ((ℕ × Fin 1) → Bool),
      ‖finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z)
          (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (Optimization.rademacherCompressor (H := ℝ)) γ 1 (Function.curry p.snd) 1).fst -
        (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
          (Optimization.rademacherCompressor (H := ℝ)) γ 1 (Function.curry p.snd) 1).snd‖ ^ 2
      ∂((Measure.dirac ()).prod (marinaEpochMeasure Optimization.fairCoinMeasure 1)) = γ ^ 2 := by
  have hint : ∀ p : Unit × ((ℕ × Fin 1) → Bool),
      ‖finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z)
          (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (Optimization.rademacherCompressor (H := ℝ)) γ 1 (Function.curry p.snd) 1).fst -
        (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
          (Optimization.rademacherCompressor (H := ℝ)) γ 1 (Function.curry p.snd) 1).snd‖ ^ 2 =
        γ ^ 2 := by
    intro p
    rw [marinaEpoch_id_finOne_stepOne, finiteSumOp_id_finOne]
    cases p.snd (0, 0)
    · rw [Optimization.rademacherCompressor_false, add_zero, show (1 - γ) - 1 = -γ by ring,
        norm_neg, Real.norm_eq_abs, sq_abs]
    · rw [Optimization.rademacherCompressor_true, smul_eq_mul,
        show (1 - γ) - (1 + 2 * -γ) = γ by ring, Real.norm_eq_abs, sq_abs]
  simp_rw [hint]
  rw [integral_const, probReal_univ, one_smul]

/-! ### Erratum 1: Lemma 2 Counterexamples (`arxiv.tex:391-395`) -/

/-- Counterexample to the unguarded statement of Lemma 2 (`arxiv.tex:391-395`):
for $H = \mathbb{R}$, $n = 1$, $F_0(z) = z$, the Rademacher compressor under `fairCoinMeasure`,
$\ell = \mu = \alpha = 1$, $z_0 \equiv 1$, $\gamma = 1$, and $K = 1$, all standing and local
assumptions hold simultaneously while the claimed upper bound reverses (`RHS = -2 < 1 = LHS`). -/
theorem erratum1_lemma2_counterexample :
    let F : Fin 1 → ℝ → ℝ := fun _ z ↦ z
    let C := Optimization.rademacherCompressor (H := ℝ)
    let μC := Optimization.fairCoinMeasure
    let P₀ : Measure Unit := Measure.dirac ()
    let z₀ : Unit → ℝ := fun _ ↦ 1
    let rhs : ℝ :=
      ((1 : ℝ) * 1 * (1 + 1 / ((1 : ℕ) : ℝ))) / (1 - 1 * 1 * (1 + 1 / ((1 : ℕ) : ℝ))) *
        ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀
    let lhs : ℝ :=
      ∫ p : Unit × ((ℕ × Fin 1) → Bool),
        ‖finiteSumOp F (marinaEpoch F C 1 (z₀ p.fst) (Function.curry p.snd) 1).fst -
          (marinaEpoch F C 1 (z₀ p.fst) (Function.curry p.snd) 1).snd‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC 1))
    0 < (1 : ℝ) ∧
      (∀ i : Fin 1, ∀ u v : ℝ, ‖F i u - F i v‖ ^ 2 ≤ (1 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ) ∧
      IsStronglyMonotoneOperator (1 : ℝ) (finiteSumOp F) ∧
      (Optimization.IsUnbiasedCompressor C μC (1 : ℝ) ∧
        StronglyMeasurable (Function.uncurry C)) ∧
      MemLp z₀ 2 P₀ ∧
      rhs = -2 ∧ lhs = 1 ∧ rhs < lhs := by
  dsimp only
  have hrhs :
      ((1 : ℝ) * 1 * (1 + 1 / ((1 : ℕ) : ℝ))) / (1 - 1 * 1 * (1 + 1 / ((1 : ℕ) : ℝ))) *
          ∫ ω : Unit, ‖finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z) 1‖ ^ 2 ∂(Measure.dirac ()) =
        -2 := by
    simp_rw [finiteSumOp_id_finOne]
    rw [integral_dirac]
    norm_num
  have hlhs :
      ∫ p : Unit × ((ℕ × Fin 1) → Bool),
        ‖finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
              (Optimization.rademacherCompressor (H := ℝ)) 1 1 (Function.curry p.snd) 1).fst -
          (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (Optimization.rademacherCompressor (H := ℝ)) 1 1 (Function.curry p.snd) 1).snd‖ ^ 2
        ∂((Measure.dirac ()).prod (marinaEpochMeasure Optimization.fairCoinMeasure 1)) = 1 := by
    rw [integral_erratum1_lhs, one_pow]
  refine ⟨one_pos, erratum1_cocoercive_id, erratum1_stronglyMonotone_id,
    ⟨Optimization.isUnbiasedCompressor_rademacherCompressor,
      Optimization.stronglyMeasurable_uncurry_rademacherCompressor⟩,
    memLp_const 1, hrhs, hlhs, ?_⟩
  linarith

/-- Boundary counterexample to the unguarded statement of Lemma 2 (`arxiv.tex:391-395`) at
$\gamma = 2^{-1} = \frac{1}{\ell (1 + \alpha / n)}$: all standing and
local assumptions hold while the denominator $1 - \gamma \ell (1 + \alpha / n)$ vanishes and the
left-hand side equals $4^{-1} > 0$. -/
theorem erratum1_lemma2_boundary_counterexample :
    let F : Fin 1 → ℝ → ℝ := fun _ z ↦ z
    let C := Optimization.rademacherCompressor (H := ℝ)
    let μC := Optimization.fairCoinMeasure
    let P₀ : Measure Unit := Measure.dirac ()
    let z₀ : Unit → ℝ := fun _ ↦ 1
    let lhs : ℝ :=
      ∫ p : Unit × ((ℕ × Fin 1) → Bool),
        ‖finiteSumOp F (marinaEpoch F C (2⁻¹ : ℝ) (z₀ p.fst) (Function.curry p.snd) 1).fst -
          (marinaEpoch F C (2⁻¹ : ℝ) (z₀ p.fst) (Function.curry p.snd) 1).snd‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC 1))
    0 < (2⁻¹ : ℝ) ∧
      0 < (1 : ℝ) ∧
      (∀ i : Fin 1, ∀ u v : ℝ, ‖F i u - F i v‖ ^ 2 ≤ (1 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ) ∧
      IsStronglyMonotoneOperator (1 : ℝ) (finiteSumOp F) ∧
      (Optimization.IsUnbiasedCompressor C μC (1 : ℝ) ∧
        StronglyMeasurable (Function.uncurry C)) ∧
      MemLp z₀ 2 P₀ ∧
      1 - (2⁻¹ : ℝ) * 1 * (1 + 1 / ((1 : ℕ) : ℝ)) = 0 ∧
      lhs = 4⁻¹ ∧ (0 : ℝ) < lhs := by
  dsimp only
  have hlhs :
      ∫ p : Unit × ((ℕ × Fin 1) → Bool),
        ‖finiteSumOp (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
              (Optimization.rademacherCompressor (H := ℝ)) (2⁻¹ : ℝ) 1
              (Function.curry p.snd) 1).fst -
          (marinaEpoch (fun (_ : Fin 1) (z : ℝ) ↦ z)
            (Optimization.rademacherCompressor (H := ℝ)) (2⁻¹ : ℝ) 1
            (Function.curry p.snd) 1).snd‖ ^ 2
        ∂((Measure.dirac ()).prod (marinaEpochMeasure Optimization.fairCoinMeasure 1)) = 4⁻¹ := by
    rw [integral_erratum1_lhs]
    norm_num
  refine ⟨by norm_num, one_pos, erratum1_cocoercive_id, erratum1_stronglyMonotone_id,
    ⟨Optimization.isUnbiasedCompressor_rademacherCompressor,
      Optimization.stronglyMeasurable_uncurry_rademacherCompressor⟩,
    memLp_const 1, by norm_num, hlhs, ?_⟩
  rw [hlhs]
  norm_num

/-! ### Helper Lemmas for Section 6 Bilinear Saddle-Point Counterexamples -/

private lemma erratum_A_avg_eq_one :
    ((10 : ℕ) : ℝ)⁻¹ • ∑ _i : Fin 10, (1 : Matrix (Fin 100) (Fin 100) ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  norm_num

private lemma erratum_F_eq :
    finiteSumOp (fun (_ : Fin 10) ↦
        Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1) =
      Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 := by
  funext z
  rw [finiteSumOp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

private lemma erratum_one_clm_eq_id :
    (1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 100)) := by
  refine ContinuousLinearMap.ext fun y ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  change ((1 : Matrix (Fin 100) (Fin 100) ℝ) *ᵥ y.ofLp) i = y.ofLp i
  rw [Matrix.one_mulVec]

private lemma erratum_one_clm_norm :
    ‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  rw [erratum_one_clm_eq_id]
  have hne : Nontrivial (EuclideanSpace ℝ (Fin 100)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 100) ↦ v 0) h
      simp at h0⟩⟩
  exact ContinuousLinearMap.norm_id

private lemma erratum_matrixOp_zero :
    Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0 = 0 := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0).fst = 0
    rw [Optimization.matrixBilinearSaddleOp_fst]
    simp [Matrix.mulVec_zero]
  · change (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0).snd = 0
    rw [Optimization.matrixBilinearSaddleOp_snd]
    simp [Matrix.mulVec_zero]

private lemma erratum_matrixOp_unit_dual :
    let e₀ : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single 0 1
    Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1
        (WithLp.toLp 2 (0, e₀)) =
      WithLp.toLp 2 (e₀, e₀) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single 0 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1
        (WithLp.toLp 2 (0, e₀))).fst = e₀
    rw [Optimization.matrixBilinearSaddleOp_fst]
    simp [Matrix.one_mulVec]
  · change (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1
        (WithLp.toLp 2 (0, e₀))).snd = e₀
    rw [Optimization.matrixBilinearSaddleOp_snd]
    simp [Matrix.mulVec_zero]

/-! ### Erratum 2: Bilinear Saddle-Point Cocoercivity (`arxiv.tex:541`) -/

/-- Counterexample to the Section 6 cocoercivity formula (`arxiv.tex:541`): for the finite-sum
bilinear saddle-point problem with $n = 10$, $d = 100$, $\lambda = 1$, $A_i = I_{100}$, and
$a_i = b_i = 0$, the saddle-point operator $F$ is $1$-strongly monotone and $\|A\|_2 = 1$, yet
$F$ fails to satisfy the claimed $(\|A\|_2^2 / \lambda)$-cocoercivity inequality (and hence
`IsCocoercive (1 / (‖A‖ ^ 2 / 1)) F` fails; the sharp constant is $\lambda + \|A\|_2^2 / \lambda =
2$). -/
theorem erratum2_bilinear_cocoercivity_counterexample :
    let A : Fin 10 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ 1
    let a : Fin 10 → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let b : Fin 10 → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let F := finiteSumOp (fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) 1)
    let A_avg := ((10 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 10, A i
    IsStronglyMonotoneOperator (1 : ℝ) F ∧
      ‖A_avg.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      ¬ (∀ z₁ z₂,
          ‖F z₁ - F z₂‖ ^ 2 ≤
            (‖A_avg.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / (1 : ℝ)) *
              ⟪F z₁ - F z₂, z₁ - z₂⟫_ℝ) ∧
      ¬ IsCocoercive (1 / (‖A_avg.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / (1 : ℝ))) F := by
  dsimp only
  rw [erratum_A_avg_eq_one, erratum_F_eq]
  have hstrong :
      IsStronglyMonotoneOperator (1 : ℝ)
        (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1) :=
    Optimization.isStronglyMonotoneOperator_matrixBilinearSaddleOp _ _ _ _
  have hnormA : ‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 :=
    erratum_one_clm_norm
  let e₀ : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single 0 1
  let z₁ : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100)) :=
    WithLp.toLp 2 (0, e₀)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdiff :
      Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 z₁ -
        Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0 =
        WithLp.toLp 2 (e₀, e₀) := by
    rw [erratum_matrixOp_unit_dual, erratum_matrixOp_zero, sub_zero]
  have hnorm_sq :
      ‖Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 z₁ -
          Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0‖ ^ 2 =
        2 := by
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, he₀]
    norm_num
  have hinner :
      ⟪Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 z₁ -
          Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 0,
        z₁ - 0⟫_ℝ = 1 := by
    rw [hdiff, sub_zero, WithLp.prod_inner_apply]
    simp only [z₁, inner_zero_right, zero_add,
      real_inner_self_eq_norm_sq, he₀, one_pow]
  have hnot_ineq :
      ¬ (∀ u v,
          ‖Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 u -
              Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 v‖ ^ 2 ≤
            (‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖ ^ 2 /
                (1 : ℝ)) *
              ⟪Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 u -
                  Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 v,
                u - v⟫_ℝ) := by
    intro h
    have h1 := h z₁ 0
    rw [hnorm_sq, hnormA, hinner] at h1
    norm_num at h1
  have hnot_coco :
      ¬ IsCocoercive
          (1 / (‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖ ^ 2 /
            (1 : ℝ)))
          (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1) := by
    rw [isCocoercive_iff]
    intro h
    have h1 := h z₁ 0
    rw [hnorm_sq, hnormA, hinner] at h1
    norm_num at h1
  exact ⟨hstrong, hnormA, hnot_ineq, hnot_coco⟩

/-! ### Erratum 3: Bilinear Saddle-Point Lipschitz Constant (`arxiv.tex:539`) -/

/-- Counterexample to the Section 6 Lipschitz smoothness claim (`arxiv.tex:539`): for the same
finite-sum bilinear saddle-point problem with $n = 10$, $d = 100$, $\lambda = 1$, $A_i = I_{100}$,
and $a_i = b_i = 0$, both the saddle-point operator $F$ and the full objective gradient
$\nabla g$ (`gGrad`) fail to be $\|A\|_2$-Lipschitz (at $z_1 = (0, e_0)$ and $z_2 = 0$,
$\|F(z_1) - F(z_2)\| = \|\nabla g(z_1) - \nabla g(z_2)\| = \sqrt{2} > 1 = \|A\|_2 \|z_1 - z_2\|$).
-/
theorem erratum3_bilinear_lipschitz_counterexample :
    let A : Fin 10 → Matrix (Fin 100) (Fin 100) ℝ := fun _ ↦ 1
    let a : Fin 10 → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let b : Fin 10 → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let F := finiteSumOp (fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) 1)
    let A_avg := ((10 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 10, A i
    let gGrad : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100)) →
        WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100)) := fun z ↦
      WithLp.toLp 2
        (WithLp.toLp 2 (A_avg *ᵥ z.snd.ofLp) + z.fst,
         WithLp.toLp 2 (A_avgᵀ *ᵥ z.fst.ofLp) - z.snd)
    (∀ x y, HasGradientAt (fun x' ↦ Optimization.matrixBilinearSaddleObj A_avg 0 0 1 x' y)
        (gGrad (WithLp.toLp 2 (x, y))).fst x) ∧
      (∀ x y, HasGradientAt (fun y' ↦ Optimization.matrixBilinearSaddleObj A_avg 0 0 1 x y')
        (gGrad (WithLp.toLp 2 (x, y))).snd y) ∧
      ¬ LipschitzWith (Real.toNNReal ‖A_avg.toEuclideanLin.toContinuousLinearMap‖) F ∧
      ¬ LipschitzWith (Real.toNNReal ‖A_avg.toEuclideanLin.toContinuousLinearMap‖) gGrad := by
  dsimp only
  rw [erratum_A_avg_eq_one, erratum_F_eq]
  have hgrad_x :
      ∀ x y : EuclideanSpace ℝ (Fin 100),
        HasGradientAt
          (fun x' ↦ Optimization.matrixBilinearSaddleObj
            (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 x' y)
          (WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ) *ᵥ y.ofLp) + x) x := by
    intro x y
    have h := Optimization.hasGradientAt_bilinearSaddleObj_fst
      (1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap 0 0 1 x y
    rw [erratum_one_clm_eq_id, ContinuousLinearMap.id_apply, add_zero, one_smul] at h
    simp_rw [Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj, erratum_one_clm_eq_id]
    simpa [Matrix.one_mulVec] using h
  have hgrad_y :
      ∀ x y : EuclideanSpace ℝ (Fin 100),
        HasGradientAt
          (fun y' ↦ Optimization.matrixBilinearSaddleObj
            (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1 x y')
          (WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ)ᵀ *ᵥ x.ofLp) - y) y := by
    intro x y
    have h := Optimization.hasGradientAt_bilinearSaddleObj_snd
      (1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap 0 0 1 x y
    rw [erratum_one_clm_eq_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      add_zero, one_smul] at h
    simp_rw [Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj, erratum_one_clm_eq_id]
    simpa [Matrix.transpose_one, Matrix.one_mulVec] using h
  let e₀ : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single 0 1
  let z₁ : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100)) :=
    WithLp.toLp 2 (0, e₀)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hz₁_dist : dist z₁ 0 = 1 := by
    rw [dist_zero_right]
    have hsq : ‖z₁‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        he₀]
      norm_num
    nlinarith [norm_nonneg z₁]
  have hnormA : ‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 :=
    erratum_one_clm_norm
  have hnot_F :
      ¬ LipschitzWith
          (Real.toNNReal ‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖)
          (Optimization.matrixBilinearSaddleOp (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 1) := by
    intro hlip
    have hdist := hlip.dist_le_mul z₁ 0
    rw [hnormA, Real.toNNReal_one, NNReal.coe_one, one_mul, hz₁_dist, dist_eq_norm,
      erratum_matrixOp_unit_dual, erratum_matrixOp_zero, sub_zero] at hdist
    have hsq : ‖WithLp.toLp 2 (e₀, e₀)‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, he₀] at hsq
    norm_num at hsq
  have hnot_gGrad :
      ¬ LipschitzWith
          (Real.toNNReal ‖(1 : Matrix (Fin 100) (Fin 100) ℝ).toEuclideanLin.toContinuousLinearMap‖)
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100)) ↦
            WithLp.toLp 2
              (WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ) *ᵥ z.snd.ofLp) + z.fst,
               WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ)ᵀ *ᵥ z.fst.ofLp) - z.snd)) := by
    intro hlip
    have hdist := hlip.dist_le_mul z₁ 0
    rw [hnormA, Real.toNNReal_one, NNReal.coe_one, one_mul, hz₁_dist, dist_eq_norm] at hdist
    have hdiff :
        WithLp.toLp 2
            (WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ) *ᵥ z₁.snd.ofLp) + z₁.fst,
             WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ)ᵀ *ᵥ z₁.fst.ofLp) - z₁.snd) -
          WithLp.toLp 2
            (WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ) *ᵥ (0 :
                WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100))).snd.ofLp) +
                (0 : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100))).fst,
             WithLp.toLp 2 ((1 : Matrix (Fin 100) (Fin 100) ℝ)ᵀ *ᵥ (0 :
                WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100))).fst.ofLp) -
                (0 : WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100))).snd) =
          WithLp.toLp 2 (e₀, -e₀) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [z₁, Matrix.one_mulVec, Matrix.mulVec_zero]
      · simp [z₁, Matrix.mulVec_zero]
    rw [hdiff] at hdist
    have hsq : ‖WithLp.toLp 2 (e₀, -e₀)‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, he₀] at hsq
    norm_num at hsq
  exact ⟨hgrad_x, hgrad_y, hnot_F, hnot_gGrad⟩

/-! ### Repaired Section 6 Finite-Sum Bilinear Saddle-Point Theorems (`arxiv.tex:535-542`) -/

section Section6Repaired

/-- Section 6 finite-sum bilinear saddle-point objective
$g(x, y) = \frac{1}{n} \sum_{i=1}^n [x^\top A_i y + a_i^\top x + b_i^\top y +
\frac{\lambda}{2} \|x\|^2 - \frac{\lambda}{2} \|y\|^2]$. -/
@[expose]
noncomputable def bilinearFiniteSumObj {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Optimization.matrixBilinearSaddleObj (A i) (a i) (b i) lam x y

/-- Definitional unfolding of `Papers.arxiv_2412_14935.bilinearFiniteSumObj`. -/
theorem bilinearFiniteSumObj_def {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bilinearFiniteSumObj A a b lam x y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Optimization.matrixBilinearSaddleObj (A i) (a i) (b i) lam x y :=
  rfl

/-- Full gradient $\nabla g(x, y) = (\nabla_x g(x, y), \nabla_y g(x, y))$ of
`Papers.arxiv_2412_14935.bilinearFiniteSumObj` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
@[expose]
noncomputable def bilinearFiniteSumGrad {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2
    ((n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 (A i *ᵥ z.snd.ofLp) + a i + lam • z.fst),
     (n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 ((A i)ᵀ *ᵥ z.fst.ofLp) + b i - lam • z.snd))

/-- Definitional unfolding of `Papers.arxiv_2412_14935.bilinearFiniteSumGrad`. -/
theorem bilinearFiniteSumGrad_def {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    bilinearFiniteSumGrad A a b lam z =
      WithLp.toLp 2
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 (A i *ᵥ z.snd.ofLp) + a i + lam • z.fst),
         (n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 ((A i)ᵀ *ᵥ z.fst.ofLp) + b i - lam • z.snd)) :=
  rfl

private lemma sum_mulVec_eq {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    (∑ i : Fin n, M i) *ᵥ v = ∑ i : Fin n, (M i *ᵥ v) := by
  classical
  have hs : ∀ s : Finset (Fin n), (∑ i ∈ s, M i) *ᵥ v = ∑ i ∈ s, (M i *ᵥ v) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [Matrix.zero_mulVec]
    | @insert i s hi ih => simp [Finset.sum_insert hi, Matrix.add_mulVec, ih]
  exact hs Finset.univ

private lemma lp_sum_ofLp {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i).ofLp = ∑ i ∈ s, (f i).ofLp :=
  WithLp.ofLp_sum 2 (Fin d → ℝ) s f

private lemma lp_prod_sum_fst {E₁ E₂ ι : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (s : Finset ι) (f : ι → WithLp 2 (E₁ × E₂)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  change (∑ i ∈ s, f i).ofLp.fst = ∑ i ∈ s, (f i).ofLp.fst
  rw [WithLp.ofLp_sum 2 (E₁ × E₂) s f, Prod.fst_sum]

private lemma lp_prod_sum_snd {E₁ E₂ ι : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (s : Finset ι) (f : ι → WithLp 2 (E₁ × E₂)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  change (∑ i ∈ s, f i).ofLp.snd = ∑ i ∈ s, (f i).ofLp.snd
  rw [WithLp.ofLp_sum 2 (E₁ × E₂) s f, Prod.snd_sum]

private lemma avg_matrix_mulVec_lp {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (M i *ᵥ v.ofLp) =
      WithLp.toLp 2 (((n : ℝ)⁻¹ • ∑ i : Fin n, M i) *ᵥ v.ofLp) := by
  refine WithLp.ofLp_injective 2 ?_
  rw [WithLp.ofLp_smul, lp_sum_ofLp, WithLp.ofLp_toLp, ← sum_mulVec_eq, Matrix.smul_mulVec]

private lemma inv_mul_sum_const_real {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (n : ℝ)⁻¹ * ∑ _ : Fin n, c = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_ne]

private lemma inv_smul_sum_const_vec {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) (v : E) :
    (n : ℝ)⁻¹ • ∑ _ : Fin n, v = v := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

/-- For `0 < n`, `Papers.arxiv_2412_14935.bilinearFiniteSumObj` reduces to
`Optimization.matrixBilinearSaddleObj` evaluated at the averaged parameters
`(n⁻¹ • ∑ i, A i, n⁻¹ • ∑ i, a i, n⁻¹ • ∑ i, b i)`. -/
theorem bilinearFiniteSumObj_eq_avg {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bilinearFiniteSumObj A a b lam x y =
      Optimization.matrixBilinearSaddleObj
        ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, a i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) lam x y := by
  rw [bilinearFiniteSumObj_def, Optimization.matrixBilinearSaddleObj_def]
  simp only [Optimization.matrixBilinearSaddleObj_def]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, mul_add]
  have hA : (n : ℝ)⁻¹ * ∑ i : Fin n, x.ofLp ⬝ᵥ (A i *ᵥ y.ofLp) =
      x.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • ∑ i : Fin n, A i) *ᵥ y.ofLp) := by
    rw [Matrix.smul_mulVec, sum_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  have ha : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪a i, x⟫_ℝ = ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, a i, x⟫_ℝ := by
    rw [real_inner_smul_left, sum_inner]
  have hb : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪b i, y⟫_ℝ = ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, b i, y⟫_ℝ := by
    rw [real_inner_smul_left, sum_inner]
  have hx := inv_mul_sum_const_real hn ((lam / 2) * ‖x‖ ^ 2)
  have hy : (n : ℝ)⁻¹ * ∑ _ : Fin n, -((lam / 2) * ‖y‖ ^ 2) = -((lam / 2) * ‖y‖ ^ 2) := by
    rw [Finset.sum_neg_distrib, mul_neg, inv_mul_sum_const_real hn]
  rw [hA, ha, hb, hx, hy]

/-- For `0 < n`, the distributed finite-sum saddle-point operator equals
`Optimization.matrixBilinearSaddleOp` at the averaged parameters. -/
theorem finiteSumOp_matrixBilinearSaddleOp_eq_avg {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    finiteSumOp (fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam) =
      Optimization.matrixBilinearSaddleOp
        ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, a i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) lam := by
  funext z
  rw [finiteSumOp_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ((n : ℝ)⁻¹ • ∑ i : Fin n,
        Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam z).fst =
      (Optimization.matrixBilinearSaddleOp
        ((n : ℝ)⁻¹ • ∑ i : Fin n, A i) ((n : ℝ)⁻¹ • ∑ i : Fin n, a i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) lam z).fst
    rw [WithLp.smul_fst, lp_prod_sum_fst, Optimization.matrixBilinearSaddleOp_fst]
    simp only [Optimization.matrixBilinearSaddleOp_fst, Finset.sum_add_distrib, smul_add,
      avg_matrix_mulVec_lp, inv_smul_sum_const_vec hn]
  · change ((n : ℝ)⁻¹ • ∑ i : Fin n,
        Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam z).snd =
      (Optimization.matrixBilinearSaddleOp
        ((n : ℝ)⁻¹ • ∑ i : Fin n, A i) ((n : ℝ)⁻¹ • ∑ i : Fin n, a i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) lam z).snd
    rw [WithLp.smul_snd, lp_prod_sum_snd, Optimization.matrixBilinearSaddleOp_snd]
    simp only [Optimization.matrixBilinearSaddleOp_snd, sub_eq_add_neg, Finset.sum_add_distrib,
      smul_add, Finset.sum_neg_distrib, smul_neg, ← Matrix.transpose_sum, ← Matrix.transpose_smul,
      avg_matrix_mulVec_lp, inv_smul_sum_const_vec hn]

/-- For `0 < n`, `Papers.arxiv_2412_14935.bilinearFiniteSumGrad` equals the averaged bilinear
gradient `(A_avg y + a_avg + λ x, A_avgᵀ x + b_avg - λ y)`. -/
theorem bilinearFiniteSumGrad_eq_avg {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    bilinearFiniteSumGrad A a b lam z =
      WithLp.toLp 2
        (WithLp.toLp 2 (((n : ℝ)⁻¹ • ∑ i : Fin n, A i) *ᵥ z.snd.ofLp) +
            ((n : ℝ)⁻¹ • ∑ i : Fin n, a i) + lam • z.fst,
         WithLp.toLp 2 (((n : ℝ)⁻¹ • ∑ i : Fin n, A i)ᵀ *ᵥ z.fst.ofLp) +
            ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) - lam • z.snd) := by
  rw [bilinearFiniteSumGrad_def]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 (A i *ᵥ z.snd.ofLp) + a i + lam • z.fst) = _
    simp only [Finset.sum_add_distrib, smul_add, avg_matrix_mulVec_lp, inv_smul_sum_const_vec hn]
  · change (n : ℝ)⁻¹ • ∑ i : Fin n, (WithLp.toLp 2 ((A i)ᵀ *ᵥ z.fst.ofLp) + b i - lam • z.snd) = _
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, smul_add, Finset.sum_neg_distrib, smul_neg,
      ← Matrix.transpose_sum, ← Matrix.transpose_smul, avg_matrix_mulVec_lp,
      inv_smul_sum_const_vec hn]

/-- Primal partial gradient of `Papers.arxiv_2412_14935.bilinearFiniteSumObj` when `0 < n`. -/
theorem hasGradientAt_bilinearFiniteSumObj_fst {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x' ↦ bilinearFiniteSumObj A a b lam x' y)
      (bilinearFiniteSumGrad A a b lam (WithLp.toLp 2 (x, y))).fst x := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  have hobj : (fun x' ↦ bilinearFiniteSumObj A a b lam x' y) =
      fun x' ↦ Optimization.bilinearSaddleObj
        A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x' y := by
    ext x'
    rw [bilinearFiniteSumObj_eq_avg hn, Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj]
  rw [hobj, bilinearFiniteSumGrad_eq_avg hn]
  exact Optimization.hasGradientAt_bilinearSaddleObj_fst
    A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x y

private lemma toEuclideanLin_adjoint_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M.toEuclideanLin.toContinuousLinearMap).adjoint x = WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp), v⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Dual partial gradient of `Papers.arxiv_2412_14935.bilinearFiniteSumObj` when `0 < n`. -/
theorem hasGradientAt_bilinearFiniteSumObj_snd {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y' ↦ bilinearFiniteSumObj A a b lam x y')
      (bilinearFiniteSumGrad A a b lam (WithLp.toLp 2 (x, y))).snd y := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  have hobj : (fun y' ↦ bilinearFiniteSumObj A a b lam x y') =
      fun y' ↦ Optimization.bilinearSaddleObj
        A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x y' := by
    ext y'
    rw [bilinearFiniteSumObj_eq_avg hn, Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj]
  rw [hobj, bilinearFiniteSumGrad_eq_avg hn, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    ← toEuclideanLin_adjoint_apply]
  exact Optimization.hasGradientAt_bilinearSaddleObj_snd
    A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x y

/-- Joint full gradient $\nabla g(z) = (\nabla_x g(x, y), \nabla_y g(x, y))$ of
`Papers.arxiv_2412_14935.bilinearFiniteSumObj` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
theorem hasGradientAt_bilinearFiniteSumObj {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    HasGradientAt (fun z' ↦ bilinearFiniteSumObj A a b lam z'.fst z'.snd)
      (bilinearFiniteSumGrad A a b lam z) z := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  let A_clm := A_avg.toEuclideanLin.toContinuousLinearMap
  let E := EuclideanSpace ℝ (Fin d)
  let Z := WithLp 2 (E × E)
  let fstL : Z →L[ℝ] E :=
    ⟨⟨⟨fun w ↦ w.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E E)⟩
  let sndL : Z →L[ℝ] E :=
    ⟨⟨⟨fun w ↦ w.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E E)⟩
  have hfstL : ∀ w : Z, fstL w = w.fst := fun _ ↦ rfl
  have hsndL : ∀ w : Z, sndL w = w.snd := fun _ ↦ rfl
  have h1 : HasFDerivAt (fun w : Z ↦ ⟪fstL w, A_clm (sndL w)⟫_ℝ)
      ((innerSL ℝ (A_clm z.snd)).comp fstL + (innerSL ℝ (A_clm.adjoint z.fst)).comp sndL) z := by
    refine (fstL.hasFDerivAt.inner ℝ (A_clm.hasFDerivAt.comp z sndL.hasFDerivAt)).congr_fderiv ?_
    ext v
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      add_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, hfstL, hsndL]
    rw [real_inner_comm v.fst (A_clm z.snd), add_comm]
    rfl
  have h2 : HasFDerivAt (fun w : Z ↦ ⟪a_avg, fstL w⟫_ℝ) ((innerSL ℝ a_avg).comp fstL) z :=
    (innerSL ℝ a_avg).hasFDerivAt.comp z fstL.hasFDerivAt
  have h3 : HasFDerivAt (fun w : Z ↦ ⟪b_avg, sndL w⟫_ℝ) ((innerSL ℝ b_avg).comp sndL) z :=
    (innerSL ℝ b_avg).hasFDerivAt.comp z sndL.hasFDerivAt
  have h4 : HasFDerivAt (fun w : Z ↦ (lam / 2) * ‖fstL w‖ ^ 2)
      ((innerSL ℝ (lam • z.fst)).comp fstL) z := by
    refine (((hasStrictFDerivAt_norm_sq z.fst).hasFDerivAt.comp z fstL.hasFDerivAt).const_smul
      (lam / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, hfstL]
    ring
  have h5 : HasFDerivAt (fun w : Z ↦ (lam / 2) * ‖sndL w‖ ^ 2)
      ((innerSL ℝ (lam • z.snd)).comp sndL) z := by
    refine (((hasStrictFDerivAt_norm_sq z.snd).hasFDerivAt.comp z sndL.hasFDerivAt).const_smul
      (lam / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, hsndL]
    ring
  have htot := (((h1.add h2).add h3).add h4).sub h5
  have hobj_eq : (fun z' : Z ↦ bilinearFiniteSumObj A a b lam z'.fst z'.snd) =
      (((((fun w : Z ↦ ⟪fstL w, A_clm (sndL w)⟫_ℝ) + fun w ↦ ⟪a_avg, fstL w⟫_ℝ) +
        fun w ↦ ⟪b_avg, sndL w⟫_ℝ) + fun w ↦ (lam / 2) * ‖fstL w‖ ^ 2) -
        fun w ↦ (lam / 2) * ‖sndL w‖ ^ 2) := by
    ext w
    rw [bilinearFiniteSumObj_eq_avg hn, Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj,
      Optimization.bilinearSaddleObj_def]
    rfl
  rw [hobj_eq, PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hfstL, hsndL, bilinearFiniteSumGrad_eq_avg hn]
  rw [WithLp.prod_inner_apply]
  change ⟪A_clm z.snd, v.fst⟫_ℝ + ⟪A_clm.adjoint z.fst, v.snd⟫_ℝ + ⟪a_avg, v.fst⟫_ℝ +
      ⟪b_avg, v.snd⟫_ℝ + ⟪lam • z.fst, v.fst⟫_ℝ - ⟪lam • z.snd, v.snd⟫_ℝ =
    ⟪A_clm z.snd + a_avg + lam • z.fst, v.fst⟫_ℝ +
      ⟪WithLp.toLp 2 (A_avgᵀ *ᵥ z.fst.ofLp) + b_avg - lam • z.snd, v.snd⟫_ℝ
  rw [← toEuclideanLin_adjoint_apply]
  simp only [inner_add_left, inner_sub_left]
  ring

/-- For `0 < n`, `Papers.arxiv_2412_14935.bilinearFiniteSumObj` is $\lambda$-strongly convex in
$x$ and $\lambda$-strongly concave in $y$ (and when $0 \le \lambda$, its global saddle points
coincide with roots of `finiteSumOp`). -/
theorem strongConvexOn_bilinearFiniteSumObj_fst {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ lam (fun x ↦ bilinearFiniteSumObj A a b lam x y) := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  have hobj : (fun x ↦ bilinearFiniteSumObj A a b lam x y) =
      fun x ↦ Optimization.bilinearSaddleObj
        A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x y := by
    ext x
    rw [bilinearFiniteSumObj_eq_avg hn, Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj]
  rw [hobj]
  exact Optimization.strongConvexOn_bilinearSaddleObj_fst _ a_avg b_avg lam y

/-- For `0 < n`, `-bilinearFiniteSumObj A a b lam x` is $\lambda$-strongly convex in $y$
(i.e. $g(x, y)$ is $\lambda$-strongly concave in $y$). -/
theorem strongConvexOn_neg_bilinearFiniteSumObj_snd {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ lam (fun y ↦ -bilinearFiniteSumObj A a b lam x y) := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  have hobj : (fun y ↦ -bilinearFiniteSumObj A a b lam x y) =
      fun y ↦ -Optimization.bilinearSaddleObj
        A_avg.toEuclideanLin.toContinuousLinearMap a_avg b_avg lam x y := by
    ext y
    rw [bilinearFiniteSumObj_eq_avg hn, Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj]
  rw [hobj]
  exact Optimization.strongConvexOn_neg_bilinearSaddleObj_snd _ a_avg b_avg lam x

/-- Saddle-point characterization of `Papers.arxiv_2412_14935.bilinearFiniteSumObj` when `0 < n`
and `0 ≤ lam`. -/
theorem isSaddlePointOn_univ_iff_bilinearFiniteSum_eq_zero {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) (xStar yStar : EuclideanSpace ℝ (Fin d)) :
    IsSaddlePointOn Set.univ Set.univ (bilinearFiniteSumObj A a b lam) xStar yStar ↔
      finiteSumOp (fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam)
          (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let a_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  let b_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  have hobj : bilinearFiniteSumObj A a b lam =
      Optimization.matrixBilinearSaddleObj A_avg a_avg b_avg lam := by
    ext x y
    exact bilinearFiniteSumObj_eq_avg hn A a b lam x y
  rw [hobj, finiteSumOp_matrixBilinearSaddleOp_eq_avg hn]
  exact Optimization.isSaddlePointOn_univ_iff_matrixBilinearSaddleOp_eq_zero
    A_avg a_avg b_avg hlam xStar yStar

/-- Exact squared-norm identity for differences of
`Papers.arxiv_2412_14935.bilinearFiniteSumGrad`: when `0 < n`, the symmetric/skew cross terms cancel
identically, matching `‖F(z₁) - F(z₂)‖²`. -/
theorem norm_bilinearFiniteSumGrad_sub_sq_eq {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    let A_clm := ((n : ℝ)⁻¹ • ∑ i : Fin n, A i).toEuclideanLin.toContinuousLinearMap
    ‖bilinearFiniteSumGrad A a b lam z₁ - bilinearFiniteSumGrad A a b lam z₂‖ ^ 2 =
      lam ^ 2 * ‖z₁ - z₂‖ ^ 2 + ‖A_clm (z₁.snd - z₂.snd)‖ ^ 2 +
        ‖A_clm.adjoint (z₁.fst - z₂.fst)‖ ^ 2 := by
  intro A_clm
  let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  have hsub :
      bilinearFiniteSumGrad A a b lam z₁ - bilinearFiniteSumGrad A a b lam z₂ =
        WithLp.toLp 2
          (A_clm (z₁.snd - z₂.snd) + lam • (z₁.fst - z₂.fst),
           A_clm.adjoint (z₁.fst - z₂.fst) - lam • (z₁.snd - z₂.snd)) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (bilinearFiniteSumGrad A a b lam z₁).fst -
          (bilinearFiniteSumGrad A a b lam z₂).fst =
        A_clm (z₁.snd - z₂.snd) + lam • (z₁.fst - z₂.fst)
      rw [bilinearFiniteSumGrad_eq_avg hn, bilinearFiniteSumGrad_eq_avg hn, WithLp.toLp_fst,
        WithLp.toLp_fst, map_sub, smul_sub]
      change (WithLp.toLp 2 (A_avg *ᵥ z₁.snd.ofLp) + ((n : ℝ)⁻¹ • ∑ i, a i) + lam • z₁.fst) -
          (WithLp.toLp 2 (A_avg *ᵥ z₂.snd.ofLp) + ((n : ℝ)⁻¹ • ∑ i, a i) + lam • z₂.fst) =
        WithLp.toLp 2 (A_avg *ᵥ z₁.snd.ofLp) - WithLp.toLp 2 (A_avg *ᵥ z₂.snd.ofLp) +
          (lam • z₁.fst - lam • z₂.fst)
      abel
    · change (bilinearFiniteSumGrad A a b lam z₁).snd -
          (bilinearFiniteSumGrad A a b lam z₂).snd =
        A_clm.adjoint (z₁.fst - z₂.fst) - lam • (z₁.snd - z₂.snd)
      rw [bilinearFiniteSumGrad_eq_avg hn, bilinearFiniteSumGrad_eq_avg hn, WithLp.toLp_snd,
        WithLp.toLp_snd, map_sub, smul_sub, toEuclideanLin_adjoint_apply,
        toEuclideanLin_adjoint_apply]
      change (WithLp.toLp 2 (A_avgᵀ *ᵥ z₁.fst.ofLp) + ((n : ℝ)⁻¹ • ∑ i, b i) - lam • z₁.snd) -
          (WithLp.toLp 2 (A_avgᵀ *ᵥ z₂.fst.ofLp) + ((n : ℝ)⁻¹ • ∑ i, b i) - lam • z₂.snd) =
        (WithLp.toLp 2 (A_avgᵀ *ᵥ z₁.fst.ofLp) - WithLp.toLp 2 (A_avgᵀ *ᵥ z₂.fst.ofLp)) -
          (lam • z₁.snd - lam • z₂.snd)
      abel
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.sub_fst, WithLp.sub_snd]
  rw [norm_add_sq_real (A_clm (z₁.snd - z₂.snd)) (lam • (z₁.fst - z₂.fst)),
    norm_sub_sq_real (A_clm.adjoint (z₁.fst - z₂.fst)) (lam • (z₁.snd - z₂.snd))]
  have hcross : ⟪A_clm.adjoint (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ =
      ⟪A_clm (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ := by
    rw [A_clm.adjoint_inner_left, real_inner_comm]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hcross]
  ring

/-- **Repaired Section 6 Lipschitz constant (full gradient)**: for `0 < n`, `bilinearFiniteSumGrad`
is globally `√(λ² + ‖A‖²)`-Lipschitz (not `‖A‖`). -/
theorem lipschitzWith_bilinearFiniteSumGrad {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    LipschitzWith (Real.toNNReal √(lam ^ 2 + ‖A_avg.toEuclideanLin.toContinuousLinearMap‖ ^ 2))
      (bilinearFiniteSumGrad A a b lam) := by
  intro A_avg
  let A_clm := A_avg.toEuclideanLin.toContinuousLinearMap
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_bilinearFiniteSumGrad_sub_sq_eq hn]
  have h1 : ‖A_clm (z₁.snd - z₂.snd)‖ ^ 2 ≤ ‖A_clm‖ ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
    calc ‖A_clm (z₁.snd - z₂.snd)‖ ^ 2
        ≤ (‖A_clm‖ * ‖z₁.snd - z₂.snd‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A_clm.le_opNorm _) 2
      _ = ‖A_clm‖ ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := mul_pow _ _ _
  have h2 : ‖A_clm.adjoint (z₁.fst - z₂.fst)‖ ^ 2 ≤ ‖A_clm‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 := by
    have hnorm : ‖A_clm.adjoint‖ = ‖A_clm‖ := ContinuousLinearMap.adjoint.norm_map A_clm
    calc ‖A_clm.adjoint (z₁.fst - z₂.fst)‖ ^ 2
        ≤ (‖A_clm.adjoint‖ * ‖z₁.fst - z₂.fst‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A_clm.adjoint.le_opNorm _) 2
      _ = ‖A_clm‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 := by rw [hnorm, mul_pow]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  linarith

/-- **Repaired Section 6 Lipschitz constant (variational inequality operator)**: for `0 < n`,
`finiteSumOp` of `matrixBilinearSaddleOp` is globally `√(λ² + ‖A‖²)`-Lipschitz. -/
theorem lipschitzWith_finiteSumOp_matrixBilinearSaddleOp {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    LipschitzWith (Real.toNNReal √(lam ^ 2 + ‖A_avg.toEuclideanLin.toContinuousLinearMap‖ ^ 2))
      (finiteSumOp fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam) := by
  intro A_avg
  rw [finiteSumOp_matrixBilinearSaddleOp_eq_avg hn,
    Optimization.matrixBilinearSaddleOp_eq_bilinearSaddleOp]
  exact Optimization.lipschitzWith_bilinearSaddleOp _ _ _ lam

/-- **Repaired Section 6 global strong monotonicity and cocoercivity**: for `0 < n` and `0 < lam`,
the distributed finite-sum saddle-point operator `F` is `lam`-strongly monotone and
`(lam + ‖A_avg‖² / lam)`-cocoercive (`IsCocoercive (1 / (lam + ‖A_avg‖² / lam)) F`). -/
theorem isCocoercive_finiteSumOp_matrixBilinearSaddleOp {n d : ℕ} (hn : 0 < n)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    let F := finiteSumOp fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam
    IsStronglyMonotoneOperator lam F ∧
      IsCocoercive (1 / (lam + ‖A_avg.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / lam)) F := by
  intro A_avg F
  dsimp only [F, A_avg]
  rw [finiteSumOp_matrixBilinearSaddleOp_eq_avg hn]
  exact ⟨Optimization.isStronglyMonotoneOperator_matrixBilinearSaddleOp _ _ _ lam,
    Optimization.isCocoercive_matrixBilinearSaddleOp _ _ _ hlam⟩

/-- **Local client cocoercivity** for the Section 6 finite-sum bilinear saddle-point problem:
for `0 < lam` and any `ℓ` dominating every local modulus `lam + ‖A_i‖² / lam`, each client
operator `F_i` satisfies Assumption 1 (`‖F_i u - F_i v‖² ≤ ℓ * ⟪F_i u - F_i v, u - v⟫`). -/
theorem local_cocoercive_matrixBilinearSaddleOp {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    {lam ℓ : ℝ} (hlam : 0 < lam)
    (hℓ : ∀ i : Fin n, lam + ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ^ 2 / lam ≤ ℓ) :
    ∀ i : Fin n, ∀ u v : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam u -
          Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam v‖ ^ 2 ≤
        ℓ * ⟪Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam u -
            Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam v, u - v⟫_ℝ := by
  intro i u v
  have hℓi_pos : 0 < lam + ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ^ 2 / lam := by
    positivity
  have hcoc := (isCocoercive_inv_iff hℓi_pos).mp
    (Optimization.isCocoercive_matrixBilinearSaddleOp (A i) (a i) (b i) hlam) u v
  have hmono : 0 ≤ ⟪Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam u -
      Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam v, u - v⟫_ℝ := by
    have hsm := (isStronglyMonotoneOperator_iff.mp
      (Optimization.isStronglyMonotoneOperator_matrixBilinearSaddleOp (A i) (a i) (b i) lam)) u v
    exact (mul_nonneg hlam.le (sq_nonneg _)).trans hsm
  exact hcoc.trans (mul_le_mul_of_nonneg_right (hℓ i) hmono)

private lemma exists_unit_norm_attainment {d : ℕ} (hd : 0 < d)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ‖T v‖ = ‖T‖ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    let j₀ : Fin d := ⟨0, hd⟩
    refine ⟨EuclideanSpace.single j₀ 1, ?_⟩
    simp
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    hcomp.exists_isMaxOn hne (T.continuous.norm.continuousOn)
  have hv₀_norm : ‖v₀‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d), ‖T x‖ ≤ ‖T v₀‖ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hmax : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T v₀‖ := hv₀_max hunit
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hmax
      have hmul := mul_le_mul_of_nonneg_right hmax (norm_nonneg x)
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)] at hmul
  have hop_le : ‖T‖ ≤ ‖T v₀‖ := ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) hbound
  have hle_op : ‖T v₀‖ ≤ ‖T‖ := by
    simpa only [hv₀_norm, mul_one] using T.le_opNorm v₀
  exact ⟨v₀, hv₀_norm, le_antisymm hle_op hop_le⟩

/-- **Universal sharpness of the repaired Section 6 moduli**: for **every** `0 < n`, `0 < d`,
arbitrary client matrices `A : Fin n → Matrix (Fin d) (Fin d) ℝ`, vectors `a, b`, and `0 < lam`:
1. Both `F` and `∇g` fail to be `L`-Lipschitz for every `L < √(lam² + ‖A_avg‖²)` (in particular
   for `L = ‖A_avg‖`).
2. `F` fails `‖F z₁ - F z₂‖² ≤ ℓ * ⟪F z₁ - F z₂, z₁ - z₂⟫` for every
   `ℓ < lam + ‖A_avg‖² / lam` (including `ℓ = ‖A_avg‖² / lam`), fails `IsCocoercive β F` for
   every `β > 1 / (lam + ‖A_avg‖² / lam)`, and fails `IsCocoercive (1 / ℓ) F` for every
   `0 < ℓ < lam + ‖A_avg‖² / lam`. -/
theorem section6_sharpness_for_arbitrary_matrices {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    let A_avg := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    let normA := ‖A_avg.toEuclideanLin.toContinuousLinearMap‖
    let F := finiteSumOp fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) lam
    let gGrad := bilinearFiniteSumGrad A a b lam
    (∀ L : ℝ, L < √(lam ^ 2 + normA ^ 2) →
      ¬ LipschitzWith (Real.toNNReal L) F ∧ ¬ LipschitzWith (Real.toNNReal L) gGrad) ∧
    (∀ ℓ : ℝ, ℓ < lam + normA ^ 2 / lam →
      ¬ (∀ z₁ z₂, ‖F z₁ - F z₂‖ ^ 2 ≤ ℓ * ⟪F z₁ - F z₂, z₁ - z₂⟫_ℝ)) ∧
    (∀ β : ℝ, 1 / (lam + normA ^ 2 / lam) < β → ¬ IsCocoercive β F) ∧
    (∀ ℓ : ℝ, 0 < ℓ → ℓ < lam + normA ^ 2 / lam → ¬ IsCocoercive (1 / ℓ) F) := by
  intro A_avg normA F gGrad
  let A_clm := A_avg.toEuclideanLin.toContinuousLinearMap
  obtain ⟨v₀, hv₀_norm, hv₀_att⟩ := exists_unit_norm_attainment hd A_clm
  let z₁ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (0, v₀)
  have hz₁_dist : dist z₁ 0 = 1 := by
    rw [dist_zero_right]
    have hsq : ‖z₁‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, hv₀_norm]
      norm_num
    nlinarith [norm_nonneg z₁]
  have hz₁_sq : ‖z₁ - 0‖ ^ 2 = 1 := by
    rw [sub_zero, ← dist_zero_right, hz₁_dist, one_pow]
  have hF_eq : F = Optimization.bilinearSaddleOp A_clm
      ((n : ℝ)⁻¹ • ∑ i : Fin n, a i) ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) lam := by
    dsimp only [F]
    rw [finiteSumOp_matrixBilinearSaddleOp_eq_avg hn,
      Optimization.matrixBilinearSaddleOp_eq_bilinearSaddleOp]
  have hF_norm_sq : ‖F z₁ - F 0‖ ^ 2 = lam ^ 2 + normA ^ 2 := by
    rw [hF_eq, Optimization.norm_bilinearSaddleOp_sub_sq_eq, hz₁_sq]
    simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst, WithLp.zero_snd,
      sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_one, add_zero]
    rw [hv₀_att]
  have hGrad_norm_sq : ‖gGrad z₁ - gGrad 0‖ ^ 2 = lam ^ 2 + normA ^ 2 := by
    dsimp only [gGrad]
    rw [norm_bilinearFiniteSumGrad_sub_sq_eq hn, hz₁_sq]
    simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst, WithLp.zero_snd,
      sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_one, add_zero]
    exact congrArg (fun t ↦ lam ^ 2 + t ^ 2) hv₀_att
  have hinner : ⟪F z₁ - F 0, z₁ - 0⟫_ℝ = lam := by
    rw [hF_eq, Optimization.inner_bilinearSaddleOp_sub, hz₁_sq, mul_one]
  have hβ_sharp : ∀ β : ℝ, 1 / (lam + normA ^ 2 / lam) < β → ¬ IsCocoercive β F := by
    intro β hβ hcoc
    have h0 := (isCocoercive_iff.mp hcoc) z₁ 0
    rw [hF_norm_sq, hinner] at h0
    have hM_pos : 0 < lam + normA ^ 2 / lam := by positivity
    have hmul := mul_lt_mul_of_pos_right hβ (show 0 < lam ^ 2 + normA ^ 2 by positivity)
    have hident : 1 / (lam + normA ^ 2 / lam) * (lam ^ 2 + normA ^ 2) = lam := by
      field_simp [hlam.ne', hM_pos.ne']
    linarith
  refine ⟨fun L hL ↦ ?_, fun ℓ hℓ h ↦ ?_, hβ_sharp, fun ℓ hℓ_pos hℓ ↦ ?_⟩
  · have hnot_norm : ¬ (√(lam ^ 2 + normA ^ 2) ≤ (Real.toNNReal L : ℝ)) := by
      intro hle
      by_cases hL_nonneg : 0 ≤ L
      · rw [Real.coe_toNNReal L hL_nonneg] at hle
        linarith
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hL_nonneg), NNReal.coe_zero] at hle
        have hsq_pos : 0 < √(lam ^ 2 + normA ^ 2) := Real.sqrt_pos.mpr (by positivity)
        linarith
    refine ⟨fun hlip ↦ hnot_norm ?_, fun hlip ↦ hnot_norm ?_⟩
    · have hd_le := hlip.dist_le_mul z₁ 0
      rw [hz₁_dist, mul_one, dist_eq_norm] at hd_le
      have hsq : lam ^ 2 + normA ^ 2 ≤ ((Real.toNNReal L : ℝ)) ^ 2 := by
        rw [← hF_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hd_le 2
      exact (Real.sqrt_le_iff).mpr ⟨NNReal.coe_nonneg _, hsq⟩
    · have hd_le := hlip.dist_le_mul z₁ 0
      rw [hz₁_dist, mul_one, dist_eq_norm] at hd_le
      have hsq : lam ^ 2 + normA ^ 2 ≤ ((Real.toNNReal L : ℝ)) ^ 2 := by
        rw [← hGrad_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hd_le 2
      exact (Real.sqrt_le_iff).mpr ⟨NNReal.coe_nonneg _, hsq⟩
  · have h0 := h z₁ 0
    rw [hF_norm_sq, hinner] at h0
    have hmul := (mul_lt_mul_iff_left₀ hlam).mpr hℓ
    have hlam_eq : (lam + normA ^ 2 / lam) * lam = lam ^ 2 + normA ^ 2 := by
      field_simp [hlam.ne']
    linarith
  · exact hβ_sharp (1 / ℓ) (one_div_lt_one_div_of_lt hℓ_pos hℓ)

end Section6Repaired

/-! ### Concrete Intended-Domain MARINA Convergence Witnesses -/

section IntendedDomainWitnesses

/-- **Concrete Section 6 heterogeneous distributed bilinear saddle-point MARINA witness**:
with $n = 10$ heterogeneous clients on $\mathbb{R}^{100} \times \mathbb{R}^{100}$ ($\lambda = 1$,
local operators $F_i$ with varying couplings $A_i$ and nonzero shifts $a_i$, $A_{\mathrm{avg}} = I$,
$\ell = 5$, $\mu = 1$), the Rademacher compressor under `fairCoinMeasure` ($\alpha = 1$), and
$z_{\mathrm{init}} = 0$ ($F(z_{\mathrm{init}}) \neq 0$), all hypotheses of `lemma_1_const`,
`lemma_2_const`, `theorem_1`, `theorem_1_iter`, `corollary_1_accuracy`, `corollary_1_comm_bound`,
and `corollary_1_isBigO` hold simultaneously. -/
theorem section6_marina_bilinear_witness :
    let H := WithLp 2 (EuclideanSpace ℝ (Fin 100) × EuclideanSpace ℝ (Fin 100))
    let A : Fin 10 → Matrix (Fin 100) (Fin 100) ℝ :=
      fun i ↦ (if i.val < 5 then (2 : ℝ) else 0) • (1 : Matrix (Fin 100) (Fin 100) ℝ)
    let a : Fin 10 → EuclideanSpace ℝ (Fin 100) :=
      fun i ↦ EuclideanSpace.single 0 ((i.val : ℝ) + 1)
    let b : Fin 10 → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let F : Fin 10 → H → H :=
      fun i ↦ Optimization.matrixBilinearSaddleOp (A i) (a i) (b i) 1
    let C := Optimization.rademacherCompressor (H := H)
    let μC := Optimization.fairCoinMeasure
    let γ : ℝ := 1 / (8 * (5 : ℝ) * (1 + (1 : ℝ) / ((10 : ℕ) : ℝ)))
    let K : ℕ := innerStepsChoice 5 1 1 10
    let zInit : H := 0
    finiteSumOp F zInit ≠ 0 ∧
      (∀ i : Fin 10, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ (5 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ) ∧
      IsStronglyMonotoneOperator 1 (finiteSumOp F) ∧
      Optimization.IsUnbiasedCompressor C μC 1 ∧
      StronglyMeasurable (Function.uncurry C) ∧
      (∀ S : ℕ,
        ∫ ω : (ℕ × ℕ × Fin 10) → Bool,
            ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) S)‖ ^ 2
          ∂(marinaMeasure μC 10) ≤
          (2⁻¹ : ℝ) ^ S * ‖finiteSumOp F zInit‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε →
        ∫ ω : (ℕ × ℕ × Fin 10) → Bool,
            ‖finiteSumOp F
              (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i))
                (outerEpochsForAccuracy F zInit ε))‖ ^ 2
          ∂(marinaMeasure μC 10) ≤ ε ^ 2) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε ↦ workerCommCost (outerEpochsForAccuracy F zInit ε) K 1)
        (fun ε ↦ (1 + 1 * (5 / 1) * (1 + 1 / ((10 : ℕ) : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
  intro H A a b F C μC γ K zInit
  have hF_coc : ∀ i : Fin 10, ∀ u v : H,
      ‖F i u - F i v‖ ^ 2 ≤ (5 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ := by
    refine local_cocoercive_matrixBilinearSaddleOp A a b one_pos fun i ↦ ?_
    have hnorm_le : ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
      change ‖WithLp.toLp 2 (A i *ᵥ y.ofLp)‖ ≤ 2 * ‖y‖
      by_cases hi : i.val < 5
      · have hmul : A i *ᵥ y.ofLp = (2 : ℝ) • y.ofLp := by
          ext j
          simp [A, hi, Matrix.smul_mulVec, Matrix.one_mulVec]
        have heq : WithLp.toLp 2 (A i *ᵥ y.ofLp) = (2 : ℝ) • y :=
          WithLp.ofLp_injective 2 hmul
        rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      · have hmul : A i *ᵥ y.ofLp = 0 := by
          ext j
          simp [A, hi]
        have heq : WithLp.toLp 2 (A i *ᵥ y.ofLp) = 0 := WithLp.ofLp_injective 2 hmul
        rw [heq, norm_zero]
        positivity
    have hsq_le : ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith
  have hstrong : IsStronglyMonotoneOperator 1 (finiteSumOp F) :=
    (isCocoercive_finiteSumOp_matrixBilinearSaddleOp (by decide : 0 < 10) A a b one_pos).left
  have hC : Optimization.IsUnbiasedCompressor C μC 1 :=
    Optimization.isUnbiasedCompressor_rademacherCompressor
  have hC_meas : StronglyMeasurable (Function.uncurry C) :=
    Optimization.stronglyMeasurable_uncurry_rademacherCompressor
  have hf0 : finiteSumOp F zInit ≠ 0 := by
    intro h0
    have hfst : (finiteSumOp F zInit).fst 0 = 0 := by rw [h0]; rfl
    have hsum_fst : (finiteSumOp F zInit).fst = ((10 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 10, a i := by
      rw [finiteSumOp_apply, WithLp.smul_fst, lp_prod_sum_fst]
      refine congrArg (fun v ↦ ((10 : ℕ) : ℝ)⁻¹ • v) (Finset.sum_congr rfl fun i _ ↦ ?_)
      change (F i 0).fst = a i
      simp [F, Optimization.matrixBilinearSaddleOp_fst, Matrix.mulVec_zero]
    rw [hsum_fst] at hfst
    have hcoord : ((10 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 10, ((i.val : ℝ) + 1) = 0 := by
      simpa [a] using hfst
    have hpos : (0 : ℝ) < ((10 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 10, ((i.val : ℝ) + 1) := by
      refine mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ by positivity) ⟨0, Finset.mem_univ _⟩)
    linarith
  have hiter : ∀ S : ℕ,
      ∫ ω : (ℕ × ℕ × Fin 10) → Bool,
          ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) S)‖ ^ 2
        ∂(marinaMeasure μC 10) ≤
        (2⁻¹ : ℝ) ^ S * ‖finiteSumOp F zInit‖ ^ 2 := fun S ↦
    theorem_1_iter one_pos hF_coc hstrong hC hC_meas rfl (le_innerStepsChoice 5 1 1 10) zInit S
  have hcor := corollary_1_isBigO one_pos hF_coc hstrong hC hC_meas
    (⟨one_pos, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc 0 1) hf0
  exact ⟨hf0, hF_coc, hstrong, hC, hC_meas, hiter, hcor.left, hcor.right⟩

/-- **Concrete `Rand-K` + `remark_1` heterogeneous finite-sum minimization witness**:
with $n = 10$ heterogeneous strongly convex quadratic objectives on $\mathbb{R}^{110}$,
$f_i(z) = \frac{i+1}{2}\|z\|^2 + \langle e_0, z \rangle$ (`F i z = (i+1) • z + e_0`),
cocoercivity $\ell = 10$, strong monotonicity $\mu = 11 / 2$, and $\mathrm{Rand}\text{-}10$
coordinate sparsification ($k = 10, d = 110 = (10 + 1)\cdot 10$, giving $\alpha = 10 = n$ and
$\delta = 1/11 \le 1/10$), all hypotheses of `remark_1`, `remark_1_randK_instantiation`,
`theorem_1_iter`, and `corollary_1_accuracy` are jointly satisfied. -/
theorem remark_1_randK_minimization_witness :
    let H := EuclideanSpace ℝ (Fin 110)
    let f : Fin 10 → H → ℝ :=
      fun i z ↦ (((i.val : ℝ) + 1) / 2) * ‖z‖ ^ 2 + ⟪EuclideanSpace.single 0 1, z⟫_ℝ
    let F : Fin 10 → H → H :=
      fun i z ↦ ((i.val : ℝ) + 1) • z + EuclideanSpace.single 0 1
    let hk : 10 ≤ Fintype.card (Fin 110) := by norm_num
    let C := Optimization.randKApply (Fin 110) 10
    let μC := Optimization.randKMeasure (Fin 110) hk
    let δ := Optimization.randKRatio (Fin 110) 10
    let γ : ℝ := 1 / (8 * (10 : ℝ) * (1 + (10 : ℝ) / ((10 : ℕ) : ℝ)))
    let K : ℕ := innerStepsChoice 10 10 (11 / 2) 10
    let zInit : H := 0
    (∀ i z, HasGradientAt (f i) (F i z) z) ∧
      finiteSumOp F zInit ≠ 0 ∧
      (∀ i : Fin 10, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ (10 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ) ∧
      IsStronglyMonotoneOperator (11 / 2) (finiteSumOp F) ∧
      Optimization.IsUnbiasedCompressor C μC 10 ∧
      StronglyMeasurable (Function.uncurry C) ∧
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      δ ≤ 1 / (10 : ℝ) ∧
      (∀ ε : ℝ, 0 < ε →
        ∫ ω : (ℕ × ℕ × Fin 10) → Finset (Fin 110),
            ‖finiteSumOp F
              (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i))
                (outerEpochsForAccuracy F zInit ε))‖ ^ 2
          ∂(marinaMeasure μC 10) ≤ ε ^ 2) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε ↦ workerCommCost (outerEpochsForAccuracy F zInit ε) K δ)
        (fun ε ↦ (1 + (10 : ℝ) / ((11 / 2 : ℝ) * ((10 : ℕ) : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
  intro H f F hk C μC δ γ K zInit
  have hgrad : ∀ i z, HasGradientAt (f i) (F i z) z := by
    intro i z
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
    have h1 : HasFDerivAt (fun w : H ↦ (((i.val : ℝ) + 1) / 2) * ‖w‖ ^ 2)
        (innerSL ℝ (((i.val : ℝ) + 1) • z)) z := by
      refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul
        (((i.val : ℝ) + 1) / 2)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      ring
    have h2 : HasFDerivAt (fun w : H ↦ ⟪(EuclideanSpace.single 0 1 : H), w⟫_ℝ)
        (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) z :=
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ) : H)).hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext v
    simp [F]
  have hf0 : finiteSumOp F zInit ≠ 0 := by
    intro h0
    have hsum0 : finiteSumOp F zInit = EuclideanSpace.single 0 1 := by
      dsimp only [zInit]
      rw [finiteSumOp_apply]
      have hval : ∀ i : Fin 10, F i 0 = EuclideanSpace.single 0 1 := fun i ↦ by
        simp [F]
      simp_rw [hval]
      exact inv_smul_sum_const_vec (by decide : 0 < 10) _
    rw [hsum0] at h0
    have hc : (EuclideanSpace.single (0 : Fin 110) (1 : ℝ)) 0 = (0 : H) 0 :=
      congrArg (fun v : H ↦ v 0) h0
    simp at hc
  have hF_coc : ∀ i : Fin 10, ∀ u v : H,
      ‖F i u - F i v‖ ^ 2 ≤ (10 : ℝ) * ⟪F i u - F i v, u - v⟫_ℝ := by
    intro i u v
    have hdiff : F i u - F i v = ((i.val : ℝ) + 1) • (u - v) := by
      dsimp only [F]
      rw [add_sub_add_right_eq_sub, smul_sub]
    have hc_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hc_le : (i.val : ℝ) + 1 ≤ 10 := by
      have hi : (i.val : ℝ) ≤ 9 := by exact_mod_cast Nat.le_pred_of_lt i.isLt
      linarith
    have hsq : ((i.val : ℝ) + 1) ^ 2 ≤ 10 * ((i.val : ℝ) + 1) := by nlinarith
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc_pos.le, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖u - v‖)
  have hstrong : IsStronglyMonotoneOperator (11 / 2) (finiteSumOp F) := by
    rw [isStronglyMonotoneOperator_iff]
    intro u v
    have hdiff : finiteSumOp F u - finiteSumOp F v = (11 / 2 : ℝ) • (u - v) := by
      rw [finiteSumOp_sub]
      have hterm : ∀ i : Fin 10, F i u - F i v = ((i.val : ℝ) + 1) • (u - v) := fun i ↦ by
        dsimp only [F]
        rw [add_sub_add_right_eq_sub, smul_sub]
      simp_rw [hterm, ← Finset.sum_smul, smul_smul]
      congr 1
      have hsum : (∑ i : Fin 10, ((i.val : ℝ) + 1)) = 55 := by
        norm_num [Fin.sum_univ_succ]
      rw [hsum]
      norm_num
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
  obtain ⟨hC, hC_meas, hδ, hδ_le⟩ :=
    remark_1_randK_instantiation (n := 10) (k := 10) (d := 110) (by decide) (by decide) (by decide)
  have hcor_acc : ∀ ε : ℝ, 0 < ε →
      ∫ ω : (ℕ × ℕ × Fin 10) → Finset (Fin 110),
          ‖finiteSumOp F
            (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i))
              (outerEpochsForAccuracy F zInit ε))‖ ^ 2
        ∂(marinaMeasure μC 10) ≤ ε ^ 2 := fun ε hε ↦
    corollary_1_accuracy (by norm_num) hF_coc hstrong hC hC_meas zInit hε
  obtain ⟨-, -, hrem_bigO⟩ := remark_1 (by norm_num) hF_coc hstrong hC hC_meas hδ rfl hδ_le hf0
  exact ⟨hgrad, hf0, hF_coc, hstrong, hC, hC_meas, hδ, hδ_le, hcor_acc, hrem_bigO⟩

end IntendedDomainWitnesses

end Papers.arxiv_2412_14935
