module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_00447.Framework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Second-Order Cone Reformulations for Power-Network Converter Models

This module formalizes, under standard Lean axioms, the second-order cone programming (SOCP)
reformulations of convex-relaxed energy-converter models in discrete-time power-network optimal
control problems:

1. **Euclidean Lorentz cones and general convex quadratic constraints**: direct characterization of
   Euclidean Lorentz cone (`ProperCone.secondOrderCone`) and rotated Lorentz cone
   (`ProperCone.rotatedSecondOrderCone`) membership in $\mathbb{R} \times \mathbb{R}^n$, the general
   quadratic constraint function `quadConstraintFun` ($\tfrac{1}{2} \xi^\top Q \xi + c^\top \xi +
   \beta$), its polyhedral specialization for $Q = 0$, convexity under both Gram factorizations
   $Q = R^\top R$ and positive semidefiniteness `Q.PosSemidef`, and exact equivalences with the
   affine second-order cone liftings `quadSOCLift`, `quadRotatedSOCLift`, and `quadSOCAffineLift`.
2. **Canonical quadratic converter models**: `quadLossConverter` ($\tfrac{1}{2\varepsilon} u^2 + u -
   y$) and `quadPolyConverter` ($\alpha_2 u^2 + \alpha_1 u + \alpha_0 - y$), global convexity,
   Fréchet differentiability, strict output monotonicity ($\partial h / \partial y = -1 < 0$), the
   two-branch input monotonicity and non-vanishing implicit derivative criteria on $[u_{\min},
   u_{\max}]$ when $u_{\min} > -\varepsilon$ or $u_{\max} < -\varepsilon$ (contrasted with critical
   vanishing at $u = -\varepsilon$), and exact Lorentz cone membership equivalences.
3. **Canonical shifted hyperbolic converter model**: `hyperbolicConverter` ($(u + \varepsilon)^{-1}
   - y$), convex relaxation of $y (u + \varepsilon) = 1$ on the positive branch $u + \varepsilon >
   0$, equivalence with both standard and rotated Lorentz cones, convexity on $\{z : u +
   \varepsilon > 0\}$, Fréchet differentiability, negative output and implicit derivatives, and the
   complementary negative branch $u + \varepsilon < 0$.
4. **End-to-end `PowerNetworkOCP` SOCP representability**: `PowerNetworkOCP.SOCConverterRep` and
   `PowerNetworkOCP.IsSOCRepresentableConverter`, instantiation across positive-semidefinite
   quadratic, polynomial/loss quadratic, and positive-branch hyperbolic converters, reduction of
   `PowerNetworkOCP.relaxedFeasibleSet` to polyhedral plus Lorentz cone constraints, and a concrete
   multi-converter eco-driving benchmark instance.

## Main declarations

- `Papers.arxiv_2405_00447.mem_euclideanSecondOrderCone_iff`,
  `Papers.arxiv_2405_00447.mem_euclideanRotatedSecondOrderCone_iff`,
  `Papers.arxiv_2405_00447.consEuclidean`, `Papers.arxiv_2405_00447.pairEuclidean`.
- `Papers.arxiv_2405_00447.quadConstraintFun`,
  `Papers.arxiv_2405_00447.quadConstraintFun_zero_nonpos_iff`,
  `Papers.arxiv_2405_00447.psdSqrt`,
  `Papers.arxiv_2405_00447.posSemidef_iff_exists_transpose_mul_self`,
  `Papers.arxiv_2405_00447.convexOn_quadConstraintFun_transpose_mul_self`,
  `Papers.arxiv_2405_00447.convexOn_quadConstraintFun_of_posSemidef`.
- `Papers.arxiv_2405_00447.quadSOCLift`, `Papers.arxiv_2405_00447.quadRotatedSOCLift`,
  `Papers.arxiv_2405_00447.quadSOCAffineLift`,
  `Papers.arxiv_2405_00447.quadConstraintFun_transpose_mul_self_nonpos_iff_mem_soc`,
  `Papers.arxiv_2405_00447.quadConstraintFun_transpose_mul_self_nonpos_iff_mem_rotatedSoc`,
  `Papers.arxiv_2405_00447.quadConstraintFun_posSemidef_nonpos_iff_mem_soc`.
- `Papers.arxiv_2405_00447.quadLossConverter`, `Papers.arxiv_2405_00447.quadPolyConverter`,
  `Papers.arxiv_2405_00447.convexOn_quadLossConverter`,
  `Papers.arxiv_2405_00447.convexOn_quadPolyConverter`,
  `Papers.arxiv_2405_00447.deriv_quadLossInput_pos_of_gt_neg`,
  `Papers.arxiv_2405_00447.deriv_quadLossInput_neg_of_lt_neg`,
  `Papers.arxiv_2405_00447.quadLossConverter_implicitDeriv_ne_zero`,
  `Papers.arxiv_2405_00447.quadLossConverter_nonpos_iff_mem_soc`,
  `Papers.arxiv_2405_00447.quadPolyConverter_nonpos_iff_mem_soc`.
- `Papers.arxiv_2405_00447.hyperbolicConverter`,
  `Papers.arxiv_2405_00447.hyperbolicConverter_nonpos_iff_one_le_mul`,
  `Papers.arxiv_2405_00447.hyperbolicConverter_nonpos_iff_mem_soc`,
  `Papers.arxiv_2405_00447.hyperbolicConverter_nonpos_iff_mem_rotatedSoc`,
  `Papers.arxiv_2405_00447.convexOn_hyperbolicConverter`,
  `Papers.arxiv_2405_00447.hyperbolicConverter_implicitDeriv_neg`,
  `Papers.arxiv_2405_00447.hyperbolic_negBranch_one_le_mul_iff_mem_soc`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.SOCConverterRep`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.IsSOCRepresentableConverter`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.mem_relaxedFeasibleSet_iff_soc`,
  `Papers.arxiv_2405_00447.ecoDrivingSOCOCP`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`):
- `\label{sec:socp}` and `\label{eq:quadraticconstraint}` (Lorentz cone $\mathcal{Q}_N$, general
  quadratic constraint $\tfrac{1}{2} \xi^\top Q \xi + a^\top \xi + \beta = 0$, and $Q = 0$
  polyhedral specialization): `mem_euclideanSecondOrderCone_iff`,
  `mem_euclideanRotatedSecondOrderCone_iff`, `quadConstraintFun`,
  `quadConstraintFun_zero_nonpos_iff`, `convexOn_quadConstraintFun_transpose_mul_self`,
  `convexOn_quadConstraintFun_of_posSemidef`, `quadSOCLift`, `quadRotatedSOCLift`,
  `quadSOCAffineLift`, `quadConstraintFun_transpose_mul_self_nonpos_iff_mem_soc`,
  `quadConstraintFun_posSemidef_nonpos_iff_mem_soc`.
- `\label{sec:socp}` and `\label{exmp:EM}` (canonical quadratic converter models, convexity, strict
  output decrease, and two-branch input monotonicity $\underline{u}_m > -\varepsilon$ or
  $\overline{u}_m < -\varepsilon$): `quadLossConverter`, `quadPolyConverter`,
  `convexOn_quadLossConverter`, `convexOn_quadPolyConverter`, `deriv_quadLossConverter_output`,
  `deriv_quadLossInput_pos_of_gt_neg`, `deriv_quadLossInput_neg_of_lt_neg`,
  `quadLossConverter_implicitDeriv_ne_zero`, `quadLossConverter_implicitDeriv_at_critical`,
  `quadLossConverter_nonpos_iff_mem_soc`, `quadPolyConverter_nonpos_iff_mem_soc`.
- `\label{sec:socp}` and `\label{exmp:ED}` (shifted hyperbolic converter $y_{m,k}(u_{m,k} +
  \varepsilon) = 1$, positive and negative branches, convexity, and SOCP equivalences):
  `hyperbolicConverter`, `hyperbolicConverter_nonpos_iff_one_le_mul`,
  `hyperbolicConverter_nonpos_iff_mem_soc`, `hyperbolicConverter_nonpos_iff_mem_rotatedSoc`,
  `convexOn_hyperbolicConverter`, `hyperbolicConverter_implicitDeriv_neg`,
  `hyperbolic_negBranch_one_le_mul_iff_mem_soc`.
- `\label{sec:socp}` and `\label{sec:numex}` (SOCP formulation of `PowerNetworkOCP` and eco-driving
  hybrid network): `PowerNetworkOCP.SOCConverterRep`,
  `PowerNetworkOCP.IsSOCRepresentableConverter`, `PowerNetworkOCP.mem_relaxedFeasibleSet_iff_soc`,
  `ecoDrivingSOCOCP`, `ecoDrivingSOCRep`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2405_00447

/-! ### 1. Euclidean Lorentz Cone and General Convex Quadratic SOCP Reformulation -/

private lemma euclideanSpace_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = dotProduct x x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (x i)

/-- Coordinate characterization of the Euclidean Lorentz cone
$\mathcal{Q}_{n+1} = \{(x_0, \bar x) \in \mathbb{R} \times \mathbb{R}^n : x_0 \ge \|\bar x\|_2\}$:
membership in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))` is equivalent to
`0 ≤ x₀` and `dotProduct xBar xBar ≤ x₀ ^ 2`. -/
theorem mem_euclideanSecondOrderCone_iff {n : ℕ} {x₀ : ℝ} {xBar : Fin n → ℝ} :
    WithLp.toLp 2 (x₀, (WithLp.toLp 2 xBar : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) ↔
      0 ≤ x₀ ∧ dotProduct xBar xBar ≤ x₀ ^ 2 := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨fun h ↦ ⟨(norm_nonneg _).trans h, ?_⟩, fun ⟨hx₀, hsq⟩ ↦ ?_⟩
  · rw [← euclideanSpace_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · exact (sq_le_sq₀ (norm_nonneg _) hx₀).mp (by rwa [euclideanSpace_norm_sq])

/-- Coordinate characterization of the Euclidean rotated Lorentz cone in
`WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin r))`: membership in
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin r))` is equivalent to `0 ≤ u`, `0 ≤ v`,
and `dotProduct xBar xBar ≤ 2 * u * v`. -/
theorem mem_euclideanRotatedSecondOrderCone_iff {r : ℕ} {u v : ℝ} {xBar : Fin r → ℝ} :
    WithLp.toLp 2 (WithLp.toLp 2 (u, v), (WithLp.toLp 2 xBar : EuclideanSpace ℝ (Fin r))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin r)) ↔
      0 ≤ u ∧ 0 ≤ v ∧ dotProduct xBar xBar ≤ 2 * u * v := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, euclideanSpace_norm_sq]

/-- Linear isometric equivalence identifying `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))` with
`EuclideanSpace ℝ (Fin (r + 1))` by prepending the scalar coordinate via `Fin.cons`. -/
noncomputable def consEuclidean {r : ℕ} :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) where
  toFun z := WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd))
  invFun w := WithLp.toLp 2 (w 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp w)))
  left_inv z := (WithLp.equiv 2 _).injective (by ext <;> simp)
  right_inv w := by ext i; exact (Fin.cons_self_tail (WithLp.ofLp w)).symm ▸ rfl
  map_add' z₁ z₂ := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c z := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' z := by
    change ‖(WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd)) :
      EuclideanSpace ℝ (Fin (r + 1)))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      euclideanSpace_norm_sq]
    have htail : (∑ x : Fin r, z.snd x * z.snd x) = ‖z.snd‖ ^ 2 :=
      (euclideanSpace_norm_sq (WithLp.ofLp z.snd)).symm
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq]
    rw [abs_mul_abs_self, htail]; ring

/-- Definitional formula for `consEuclidean`. -/
theorem consEuclidean_def {r : ℕ} (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))) :
    consEuclidean z = WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd)) := rfl
/-- Coordinate evaluation of `consEuclidean`. -/
@[simp, grind =] theorem consEuclidean_apply {r : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))) (i : Fin (r + 1)) :
    consEuclidean z i = (Fin.cons z.fst (WithLp.ofLp z.snd) : Fin (r + 1) → ℝ) i := rfl

/-- Linear isometric equivalence identifying `WithLp 2 (ℝ × ℝ)` with `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pairEuclidean : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.fst, z.snd]
  invFun w := WithLp.toLp 2 (w 0, w 1)
  left_inv z := (WithLp.equiv 2 _).injective (by ext <;> simp)
  right_inv w := by ext i; fin_cases i <;> rfl
  map_add' z₁ z₂ := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖(WithLp.toLp 2 ![z.fst, z.snd] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      euclideanSpace_norm_sq]
    simp [dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq]
/-- Definitional formula for `pairEuclidean`. -/
theorem pairEuclidean_def (z : WithLp 2 (ℝ × ℝ)) :
    pairEuclidean z = WithLp.toLp 2 ![z.fst, z.snd] := rfl
/-- Coordinate evaluation of `pairEuclidean`. -/
@[simp, grind =] theorem pairEuclidean_apply (z : WithLp 2 (ℝ × ℝ)) (i : Fin 2) :
    pairEuclidean z i = ![z.fst, z.snd] i := rfl

/-- `consEuclidean` preserves Lorentz second-order cone membership on the spatial block. -/
theorem mem_secondOrderCone_consEuclidean_iff {r : ℕ} {t : ℝ}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))} :
    WithLp.toLp 2 (t, consEuclidean z) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (r + 1))) ↔
      WithLp.toLp 2 (t, z) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))) := by
  simp only [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd,
    LinearIsometryEquiv.norm_map]

/-- `pairEuclidean` preserves Lorentz second-order cone membership on planar spatial blocks. -/
theorem mem_secondOrderCone_pairEuclidean_iff {t : ℝ} {z : WithLp 2 (ℝ × ℝ)} :
    WithLp.toLp 2 (t, pairEuclidean z) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      WithLp.toLp 2 (t, z) ∈ ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  simp only [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd,
    LinearIsometryEquiv.norm_map]

/-- General quadratic constraint function $\tfrac{1}{2} \xi^\top Q \xi + c^\top \xi + \beta$ on
`Fin d → ℝ`. -/
noncomputable def quadConstraintFun {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (β : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  (1 / 2) * dotProduct ξ (Q *ᵥ ξ) + dotProduct c ξ + β
/-- Definitional formula for `quadConstraintFun`. -/
theorem quadConstraintFun_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) :
    quadConstraintFun Q c β ξ = (1 / 2) * dotProduct ξ (Q *ᵥ ξ) + dotProduct c ξ + β := rfl
/-- Evaluation formula for `quadConstraintFun`. -/
@[simp, grind =] theorem quadConstraintFun_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun Q c β ξ = (1 / 2) * dotProduct ξ (Q *ᵥ ξ) + dotProduct c ξ + β := rfl
/-- For `Q = 0`, `quadConstraintFun` reduces to the affine function `c ⬝ᵥ ξ + β`. -/
theorem quadConstraintFun_zero {d : ℕ} (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (0 : Matrix (Fin d) (Fin d) ℝ) c β ξ = dotProduct c ξ + β := by
  simp [quadConstraintFun_apply]
/-- Polyhedral specialization for `Q = 0`: `quadConstraintFun 0 c β ξ ≤ 0` is equivalent to the
halfspace inequality `c ⬝ᵥ ξ + β ≤ 0`. -/
theorem quadConstraintFun_zero_nonpos_iff {d : ℕ} (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (0 : Matrix (Fin d) (Fin d) ℝ) c β ξ ≤ 0 ↔ dotProduct c ξ + β ≤ 0 := by
  rw [quadConstraintFun_zero]
/-- Polyhedral specialization for `Q = 0`: `quadConstraintFun 0 c β ξ = 0` is equivalent to the
hyperplane equality `c ⬝ᵥ ξ + β = 0`. -/
theorem quadConstraintFun_zero_eq_zero_iff {d : ℕ} (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (0 : Matrix (Fin d) (Fin d) ℝ) c β ξ = 0 ↔ dotProduct c ξ + β = 0 := by
  rw [quadConstraintFun_zero]

private lemma dotProduct_transpose_mul_self_mulVec {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (ξ : Fin d → ℝ) :
    dotProduct ξ ((Rᵀ * R) *ᵥ ξ) = dotProduct (R *ᵥ ξ) (R *ᵥ ξ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Squared Euclidean norm representation of `quadConstraintFun (Rᵀ * R) c β ξ`. -/
theorem quadConstraintFun_transpose_mul_self {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (Rᵀ * R) c β ξ =
      (1 / 2) * ‖(WithLp.toLp 2 (R *ᵥ ξ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 +
        dotProduct c ξ + β := by
  rw [quadConstraintFun_apply, dotProduct_transpose_mul_self_mulVec, euclideanSpace_norm_sq]

/-- Unique symmetric positive-semidefinite matrix square root of a real square matrix `Q`. -/
noncomputable def psdSqrt {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  open scoped MatrixOrder in CFC.sqrt Q
/-- Definitional formula for `psdSqrt`. -/
theorem psdSqrt_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    psdSqrt Q = (open scoped MatrixOrder in CFC.sqrt Q) := rfl
/-- The matrix square root of the zero matrix is zero. -/
@[simp, grind =] theorem psdSqrt_zero {d : ℕ} : psdSqrt (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  open scoped MatrixOrder in simp [psdSqrt_def]
/-- For every real matrix `Q`, `psdSqrt Q` is positive semidefinite. -/
theorem posSemidef_psdSqrt {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : (psdSqrt Q).PosSemidef := by
  open scoped MatrixOrder in exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
/-- Over `ℝ`, `psdSqrt Q` is symmetric (`(psdSqrt Q)ᵀ = psdSqrt Q`). -/
theorem isSymm_psdSqrt {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : (psdSqrt Q).IsSymm :=
  (posSemidef_psdSqrt Q).isHermitian
/-- Gram square-root factorization `(psdSqrt Q)ᵀ * psdSqrt Q = Q` for positive-semidefinite `Q`. -/
theorem psdSqrt_transpose_mul_self {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    (psdSqrt Q)ᵀ * psdSqrt Q = Q := by
  open scoped MatrixOrder in
  rw [isSymm_psdSqrt Q]; exact CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ)
/-- A real `d × d` matrix `Q` is positive semidefinite if and only if it admits a Gram
factorization `Q = Rᵀ * R` for some `R : Matrix (Fin d) (Fin d) ℝ`. -/
theorem posSemidef_iff_exists_transpose_mul_self {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Q.PosSemidef ↔ ∃ R : Matrix (Fin d) (Fin d) ℝ, Q = Rᵀ * R := by
  refine ⟨fun hQ ↦ ⟨psdSqrt Q, (psdSqrt_transpose_mul_self hQ).symm⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  subst hR; simpa using Matrix.posSemidef_conjTranspose_mul_self R

/-- Global convexity of `quadConstraintFun (Rᵀ * R) c β` on `Set.univ` for any factor matrix
`R : Matrix (Fin r) (Fin d) ℝ`. -/
theorem convexOn_quadConstraintFun_transpose_mul_self {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) :
    ConvexOn ℝ Set.univ (quadConstraintFun (Rᵀ * R) c β) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [quadConstraintFun_apply]
  repeat rw [dotProduct_transpose_mul_self_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsum : dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₂) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₁) ≤
      dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ((R *ᵥ ξ₁) i - (R *ᵥ ξ₂) i)]
  have hquad : a * (a * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₂)) +
      b * (a * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂)) ≤
      a * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) := by
    have hdiff : a * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) -
        (a * (a * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₂)) +
          b * (a * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₁) + b * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂))) =
        a * (1 - a - b) * dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) +
          b * (1 - a - b) * dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) +
          a * b * (dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) -
            (dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₂) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₁))) := by ring
    have hzero : 1 - a - b = 0 := by linarith
    rw [hzero] at hdiff
    have hnn : 0 ≤ a * b * (dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₁) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₂) -
        (dotProduct (R *ᵥ ξ₁) (R *ᵥ ξ₂) + dotProduct (R *ᵥ ξ₂) (R *ᵥ ξ₁))) :=
      mul_nonneg (mul_nonneg ha hb) (by linarith)
    linarith
  have hβ : β = a * β + b * β := by rw [← add_mul, hab, one_mul]
  linarith

/-- Global convexity of `quadConstraintFun Q c β` on `Set.univ` whenever `Q.PosSemidef`. -/
theorem convexOn_quadConstraintFun_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (c : Fin d → ℝ) (β : ℝ) :
    ConvexOn ℝ Set.univ (quadConstraintFun Q c β) := by
  rw [← psdSqrt_transpose_mul_self hQ]
  exact convexOn_quadConstraintFun_transpose_mul_self (psdSqrt Q) c β

/-- Affine second-order cone lifting sending `ξ : Fin d → ℝ` to
`(1/2 - (c ⬝ᵥ ξ + β), (1/2 + (c ⬝ᵥ ξ + β), R *ᵥ ξ))` inside
`WithLp 2 (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))`. -/
noncomputable def quadSOCLift {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) : WithLp 2 (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))) :=
  WithLp.toLp 2 (1 / 2 - (dotProduct c ξ + β),
    WithLp.toLp 2 (1 / 2 + (dotProduct c ξ + β), WithLp.toLp 2 (R *ᵥ ξ)))
/-- Definitional formula for `quadSOCLift`. -/
theorem quadSOCLift_def {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) :
    quadSOCLift R c β ξ = WithLp.toLp 2 (1 / 2 - (dotProduct c ξ + β),
      WithLp.toLp 2 (1 / 2 + (dotProduct c ξ + β), WithLp.toLp 2 (R *ᵥ ξ))) := rfl
/-- Scalar coordinate of `quadSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadSOCLift_fst {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ)
    (β : ℝ) (ξ : Fin d → ℝ) :
    (quadSOCLift R c β ξ).fst = 1 / 2 - (dotProduct c ξ + β) := rfl
/-- First spatial coordinate of `quadSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadSOCLift_snd_fst {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    (quadSOCLift R c β ξ).snd.fst = 1 / 2 + (dotProduct c ξ + β) := rfl
/-- Euclidean vector component of `quadSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadSOCLift_snd_snd {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    (quadSOCLift R c β ξ).snd.snd = WithLp.toLp 2 (R *ᵥ ξ) := rfl

/-- Affine rotated second-order cone lifting sending `ξ : Fin d → ℝ` to
`((1, -(c ⬝ᵥ ξ + β)), R *ᵥ ξ)` inside
`WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin r))`. -/
noncomputable def quadRotatedSOCLift {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ)
    (β : ℝ) (ξ : Fin d → ℝ) : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin r)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (1, -(dotProduct c ξ + β)), WithLp.toLp 2 (R *ᵥ ξ))
/-- Definitional formula for `quadRotatedSOCLift`. -/
theorem quadRotatedSOCLift_def {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) :
    quadRotatedSOCLift R c β ξ =
      WithLp.toLp 2 (WithLp.toLp 2 (1, -(dotProduct c ξ + β)), WithLp.toLp 2 (R *ᵥ ξ)) := rfl
/-- First scalar coordinate of `quadRotatedSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadRotatedSOCLift_fst_fst {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    (quadRotatedSOCLift R c β ξ).fst.fst = 1 := rfl
/-- Second scalar coordinate of `quadRotatedSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadRotatedSOCLift_fst_snd {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    (quadRotatedSOCLift R c β ξ).fst.snd = -(dotProduct c ξ + β) := rfl
/-- Euclidean vector component of `quadRotatedSOCLift R c β ξ`. -/
@[simp, grind =] theorem quadRotatedSOCLift_snd {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    (quadRotatedSOCLift R c β ξ).snd = WithLp.toLp 2 (R *ᵥ ξ) := rfl

/-- Exact unconditional equivalence between the convex quadratic inequality
`quadConstraintFun (Rᵀ * R) c β ξ ≤ 0` and Lorentz cone membership of `quadSOCLift R c β ξ` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))`. -/
theorem quadConstraintFun_transpose_mul_self_nonpos_iff_mem_soc {d r : ℕ}
    (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (Rᵀ * R) c β ξ ≤ 0 ↔
      quadSOCLift R c β ξ ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))) := by
  rw [quadConstraintFun_transpose_mul_self, ProperCone.mem_secondOrderCone_iff]
  have hnorm_sq : ‖(quadSOCLift R c β ξ).snd‖ ^ 2 =
      (1 / 2 + (dotProduct c ξ + β)) ^ 2 +
        ‖(WithLp.toLp 2 (R *ᵥ ξ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, quadSOCLift_snd_fst, quadSOCLift_snd_snd, Real.norm_eq_abs,
      sq_abs]
  have hdiff : (quadSOCLift R c β ξ).fst ^ 2 - ‖(quadSOCLift R c β ξ).snd‖ ^ 2 =
      -2 * ((1 / 2) * ‖(WithLp.toLp 2 (R *ᵥ ξ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 +
        dotProduct c ξ + β) := by rw [quadSOCLift_fst, hnorm_sq]; ring
  refine ⟨fun hle ↦ ?_, fun hcone ↦ ?_⟩
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (R *ᵥ ξ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
      positivity
    have hfst : 0 ≤ (quadSOCLift R c β ξ).fst := by rw [quadSOCLift_fst]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) hfst).mp (by linarith)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
    linarith

/-- Exact unconditional equivalence between `quadConstraintFun (Rᵀ * R) c β ξ ≤ 0` and rotated
Lorentz cone membership of `quadRotatedSOCLift R c β ξ` in
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin r))`. -/
theorem quadConstraintFun_transpose_mul_self_nonpos_iff_mem_rotatedSoc {d r : ℕ}
    (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (Rᵀ * R) c β ξ ≤ 0 ↔
      quadRotatedSOCLift R c β ξ ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin r)) := by
  rw [quadConstraintFun_transpose_mul_self, ProperCone.mem_rotatedSecondOrderCone_iff,
    quadRotatedSOCLift_fst_fst, quadRotatedSOCLift_fst_snd, quadRotatedSOCLift_snd]
  refine ⟨fun hle ↦ ⟨zero_le_one, ?_, by linarith⟩, fun ⟨_, _, hsq⟩ ↦ by linarith⟩
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (R *ᵥ ξ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
    positivity
  linarith

/-- Positive-semidefinite quadratic SOCP equivalence: when `Q.PosSemidef`,
`quadConstraintFun Q c β ξ ≤ 0` is equivalent to membership of `quadSOCLift (psdSqrt Q) c β ξ` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))`. -/
theorem quadConstraintFun_posSemidef_nonpos_iff_mem_soc {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun Q c β ξ ≤ 0 ↔
      quadSOCLift (psdSqrt Q) c β ξ ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := by
  conv_lhs => rw [← psdSqrt_transpose_mul_self hQ]
  exact quadConstraintFun_transpose_mul_self_nonpos_iff_mem_soc (psdSqrt Q) c β ξ

/-- Positive-semidefinite quadratic rotated-SOCP equivalence: when `Q.PosSemidef`,
`quadConstraintFun Q c β ξ ≤ 0` is equivalent to membership of
`quadRotatedSOCLift (psdSqrt Q) c β ξ` in
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem quadConstraintFun_posSemidef_nonpos_iff_mem_rotatedSoc {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) :
    quadConstraintFun Q c β ξ ≤ 0 ↔
      quadRotatedSOCLift (psdSqrt Q) c β ξ ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  conv_lhs => rw [← psdSqrt_transpose_mul_self hQ]
  exact quadConstraintFun_transpose_mul_self_nonpos_iff_mem_rotatedSoc (psdSqrt Q) c β ξ

/-- Canonical `AffineMap` packaging `quadSOCLift R c β` into the Euclidean Lorentz ambient space
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (r + 1)))`. -/
noncomputable def quadSOCAffineLift {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ)
    (β : ℝ) : (Fin d → ℝ) →ᵃ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (r + 1))) :=
  let L : (Fin d → ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (r + 1))) :=
    { toFun := fun ξ ↦ (-(dotProduct c ξ),
        consEuclidean (WithLp.toLp 2 (dotProduct c ξ, WithLp.toLp 2 (R *ᵥ ξ))))
      map_add' := fun ξ₁ ξ₂ ↦ Prod.ext (by simp [dotProduct_add]; ring) <| by
        simp only [Prod.snd_add, ← map_add]; congr 1
        refine (WithLp.equiv 2 _).injective (Prod.ext (by simp [dotProduct_add]) ?_)
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun a ξ ↦ Prod.ext (by simp [dotProduct_smul]) <| by
        simp only [RingHom.id_apply, Prod.smul_snd, ← map_smul]; congr 1
        refine (WithLp.equiv 2 _).injective (Prod.ext (by simp [dotProduct_smul]) ?_)
        ext i; simp [Matrix.mulVec_smul] }
  ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (r + 1)))).symm.toLinearMap.comp
    L).toAffineMap +
    AffineMap.const ℝ (Fin d → ℝ)
      (WithLp.toLp 2 (1 / 2 - β, consEuclidean (WithLp.toLp 2 (1 / 2 + β, 0))))

/-- Definitional formula for `quadSOCAffineLift`. -/
theorem quadSOCAffineLift_def {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ)
    (ξ : Fin d → ℝ) :
    quadSOCAffineLift R c β ξ =
      WithLp.toLp 2 ((quadSOCLift R c β ξ).fst, consEuclidean (quadSOCLift R c β ξ).snd) := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext (by simp [quadSOCAffineLift]; ring) ?_
  change (consEuclidean (WithLp.toLp 2 (dotProduct c ξ, WithLp.toLp 2 (R *ᵥ ξ)))) +
      consEuclidean (WithLp.toLp 2 (1 / 2 + β, 0)) =
    consEuclidean (WithLp.toLp 2 (1 / 2 + (dotProduct c ξ + β), WithLp.toLp 2 (R *ᵥ ξ)))
  rw [← map_add]; congr 1
  refine (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) ?_)
  ext i; simp

/-- Evaluation formula for `quadSOCAffineLift`. -/
@[simp, grind =] theorem quadSOCAffineLift_apply {d r : ℕ} (R : Matrix (Fin r) (Fin d) ℝ)
    (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadSOCAffineLift R c β ξ =
      WithLp.toLp 2 ((quadSOCLift R c β ξ).fst, consEuclidean (quadSOCLift R c β ξ).snd) :=
  quadSOCAffineLift_def R c β ξ

/-- Exact equivalence between `quadConstraintFun (Rᵀ * R) c β ξ ≤ 0` and Euclidean Lorentz cone
membership of the affine map `quadSOCAffineLift R c β ξ`. -/
theorem quadConstraintFun_transpose_mul_self_nonpos_iff_mem_affineSoc {d r : ℕ}
    (R : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) (β : ℝ) (ξ : Fin d → ℝ) :
    quadConstraintFun (Rᵀ * R) c β ξ ≤ 0 ↔
      quadSOCAffineLift R c β ξ ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (r + 1))) := by
  rw [quadSOCAffineLift_apply, mem_secondOrderCone_consEuclidean_iff]
  exact quadConstraintFun_transpose_mul_self_nonpos_iff_mem_soc R c β ξ

/-- Linear equivalence stacking a subsystem state `xm : Fin nxm → ℝ`, input `um : Fin num → ℝ`,
and scalar output `ym : ℝ` into a single vector `ξ : Fin (nxm + num + 1) → ℝ`. -/
def stackSubsysVec {nxm num : ℕ} :
    ((Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (nxm + num + 1) → ℝ) where
  toFun z := Fin.snoc (Fin.addCases z.1 z.2.1) z.2.2
  map_add' z₁ z₂ := by
    ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
    simp only [Fin.snoc_castSucc, Pi.add_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' c z := by
    ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
    simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  invFun ξ := (fun i ↦ ξ (Fin.castSucc (Fin.castAdd num i)),
    fun j ↦ ξ (Fin.castSucc (Fin.natAdd nxm j)), ξ (Fin.last (nxm + num)))
  left_inv z := Prod.ext
    (by ext i; simp only [Fin.snoc_castSucc, Fin.addCases_left])
    (Prod.ext (by ext j; simp only [Fin.snoc_castSucc, Fin.addCases_right]) (by simp))
  right_inv ξ := by
    ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
    simp only [Fin.snoc_castSucc]; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- Definitional formula for `stackSubsysVec`. -/
theorem stackSubsysVec_def {nxm num : ℕ} (z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) :
    stackSubsysVec z = Fin.snoc (Fin.addCases z.1 z.2.1) z.2.2 := rfl

/-- Last coordinate of `stackSubsysVec z` equals the scalar converter output `z.2.2`. -/
@[simp, grind =] theorem stackSubsysVec_last {nxm num : ℕ}
    (z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) :
    stackSubsysVec z (Fin.last (nxm + num)) = z.2.2 := by simp [stackSubsysVec_def]

/-! ### 2. Canonical Quadratic Loss and Polynomial Converter Models -/

/-- Canonical quadratic loss converter model
$h(u, y) = \tfrac{1}{2\varepsilon} u^2 + u - y$. -/
noncomputable def quadLossConverter (ε : ℝ) (u y : ℝ) : ℝ :=
  (1 / (2 * ε)) * u ^ 2 + u - y
/-- Definitional formula for `quadLossConverter`. -/
theorem quadLossConverter_def (ε : ℝ) (u y : ℝ) :
    quadLossConverter ε u y = (1 / (2 * ε)) * u ^ 2 + u - y := rfl
/-- Evaluation formula for `quadLossConverter`. -/
@[simp, grind =] theorem quadLossConverter_apply (ε : ℝ) (u y : ℝ) :
    quadLossConverter ε u y = (1 / (2 * ε)) * u ^ 2 + u - y := rfl

/-- General quadratic polynomial converter model
$h(u, y) = \alpha_2 u^2 + \alpha_1 u + \alpha_0 - y$. -/
def quadPolyConverter (α₂ α₁ α₀ : ℝ) (u y : ℝ) : ℝ :=
  α₂ * u ^ 2 + α₁ * u + α₀ - y
/-- Definitional formula for `quadPolyConverter`. -/
theorem quadPolyConverter_def (α₂ α₁ α₀ : ℝ) (u y : ℝ) :
    quadPolyConverter α₂ α₁ α₀ u y = α₂ * u ^ 2 + α₁ * u + α₀ - y := rfl
/-- Evaluation formula for `quadPolyConverter`. -/
@[simp, grind =] theorem quadPolyConverter_apply (α₂ α₁ α₀ : ℝ) (u y : ℝ) :
    quadPolyConverter α₂ α₁ α₀ u y = α₂ * u ^ 2 + α₁ * u + α₀ - y := rfl

/-- `quadLossConverter ε` is the specialization of `quadPolyConverter` at
`α₂ = 1 / (2 * ε)`, `α₁ = 1`, and `α₀ = 0`. -/
theorem quadLossConverter_eq_quadPolyConverter (ε u y : ℝ) :
    quadLossConverter ε u y = quadPolyConverter (1 / (2 * ε)) 1 0 u y := by
  simp [quadLossConverter_apply, quadPolyConverter_apply]

/-- Matrix representation of `quadPolyConverter` via `quadConstraintFun` on `![u, y]`. -/
theorem quadPolyConverter_eq_quadConstraintFun (α₂ α₁ α₀ u y : ℝ) :
    quadPolyConverter α₂ α₁ α₀ u y =
      quadConstraintFun !![2 * α₂, 0; 0, 0] ![α₁, -1] α₀ ![u, y] := by
  simp [quadPolyConverter_apply, quadConstraintFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma convexOn_quadPolyConverter_coord {nxm num : ℕ} (i : Fin num) {α₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ ↦ quadPolyConverter α₂ α₁ α₀ (z.2.1 i) z.2.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [quadPolyConverter_apply, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : 0 ≤ α₂ * a * b * (z₁.2.1 i - z₂.2.1 i) ^ 2 := by positivity
  have hsq : a * z₁.2.1 i ^ 2 + b * z₂.2.1 i ^ 2 - (a * z₁.2.1 i + b * z₂.2.1 i) ^ 2 =
      a * (1 - a - b) * z₁.2.1 i ^ 2 + b * (1 - a - b) * z₂.2.1 i ^ 2 +
        a * b * (z₁.2.1 i - z₂.2.1 i) ^ 2 := by ring
  have hzero : 1 - a - b = 0 := by linarith
  rw [hzero] at hsq
  have hmul : α₂ * (a * z₁.2.1 i + b * z₂.2.1 i) ^ 2 ≤
      α₂ * (a * z₁.2.1 i ^ 2 + b * z₂.2.1 i ^ 2) := by nlinarith
  have hα₀ : α₀ = a * α₀ + b * α₀ := by rw [← add_mul, hab, one_mul]
  linarith

/-- Global convexity of `quadPolyConverter α₂ α₁ α₀` on state-input-output tuples
`(Fin n → ℝ) × (Fin 1 → ℝ) × ℝ` whenever `0 ≤ α₂`. -/
theorem convexOn_quadPolyConverter {n : ℕ} {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ ↦ quadPolyConverter α₂ α₁ α₀ (z.2.1 0) z.2.2) :=
  convexOn_quadPolyConverter_coord 0 hα₂ α₁ α₀

/-- Global convexity of `quadLossConverter ε` on state-input-output tuples
`(Fin n → ℝ) × (Fin 1 → ℝ) × ℝ` whenever `0 < ε`. -/
theorem convexOn_quadLossConverter {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ ↦ quadLossConverter ε (z.2.1 0) z.2.2) := by
  simpa only [quadLossConverter_eq_quadPolyConverter] using
    convexOn_quadPolyConverter (n := n) (α₂ := 1 / (2 * ε)) (by positivity) 1 0

/-- Fréchet differentiability of `quadPolyConverter α₂ α₁ α₀` at every state-input-output tuple
`z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ`. -/
theorem differentiableAt_quadPolyConverter {n : ℕ} (α₂ α₁ α₀ : ℝ)
    (z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) :
    DifferentiableAt ℝ
      (fun w : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ ↦ quadPolyConverter α₂ α₁ α₀ (w.2.1 0) w.2.2) z := by
  let lu : ((Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin 1 → ℝ) × ℝ)))
  let ly : ((Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin 1 → ℝ) × ℝ))
  change DifferentiableAt ℝ (fun w ↦ α₂ * (lu w) ^ 2 + α₁ * lu w + α₀ - ly w) z
  exact (((lu.differentiableAt.pow 2).const_mul α₂).add
    (lu.differentiableAt.const_mul α₁) |>.add_const α₀).sub ly.differentiableAt

/-- Fréchet differentiability of `quadLossConverter ε` at every state-input-output tuple
`z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ`. -/
theorem differentiableAt_quadLossConverter {n : ℕ} (ε : ℝ)
    (z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) :
    DifferentiableAt ℝ
      (fun w : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ ↦ quadLossConverter ε (w.2.1 0) w.2.2) z := by
  simpa only [quadLossConverter_eq_quadPolyConverter] using
    differentiableAt_quadPolyConverter (1 / (2 * ε)) 1 0 z

/-- Output derivative `∂h/∂y = -1` for `quadPolyConverter`. -/
theorem deriv_quadPolyConverter_output (α₂ α₁ α₀ u y : ℝ) :
    deriv (fun t ↦ quadPolyConverter α₂ α₁ α₀ u t) y = -1 := by
  have hd : HasDerivAt (fun t ↦ quadPolyConverter α₂ α₁ α₀ u t) (0 - 1) y :=
    (hasDerivAt_const y (α₂ * u ^ 2 + α₁ * u + α₀)).sub (hasDerivAt_id y)
  rw [hd.deriv]; ring

/-- Strict negative output derivative `∂h/∂y < 0` for `quadPolyConverter`. -/
theorem deriv_quadPolyConverter_output_neg (α₂ α₁ α₀ u y : ℝ) :
    deriv (fun t ↦ quadPolyConverter α₂ α₁ α₀ u t) y < 0 := by
  rw [deriv_quadPolyConverter_output]; norm_num

/-- Output derivative `∂h/∂y = -1` for `quadLossConverter`. -/
theorem deriv_quadLossConverter_output (ε u y : ℝ) :
    deriv (fun t ↦ quadLossConverter ε u t) y = -1 := by
  rw [show (fun t ↦ quadLossConverter ε u t) = fun t ↦ quadPolyConverter (1 / (2 * ε)) 1 0 u t from
    funext fun t ↦ quadLossConverter_eq_quadPolyConverter ε u t]
  exact deriv_quadPolyConverter_output _ _ _ u y

/-- Strict negative output derivative `∂h/∂y < 0` for `quadLossConverter`. -/
theorem deriv_quadLossConverter_output_neg (ε u y : ℝ) :
    deriv (fun t ↦ quadLossConverter ε u t) y < 0 := by
  rw [deriv_quadLossConverter_output]; norm_num

/-- Exact derivative `u / ε + 1` of the quadratic loss input map `t ↦ (1 / (2 * ε)) * t ^ 2 + t`
for `ε ≠ 0`. -/
theorem deriv_quadLossInput {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    deriv (fun t : ℝ ↦ (1 / (2 * ε)) * t ^ 2 + t) u = u / ε + 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / (2 * ε)) * t ^ 2 + t)
      ((1 / (2 * ε)) * (2 * u ^ (2 - 1) * 1) + 1) u :=
    (((hasDerivAt_id u).pow 2).const_mul (1 / (2 * ε))).add (hasDerivAt_id u)
  rw [hd.deriv]; field_simp [hε]; ring

/-- Input partial derivative `∂h/∂u = u / ε + 1` of `quadLossConverter ε` for `ε ≠ 0`. -/
theorem deriv_quadLossConverter_input {ε : ℝ} (hε : ε ≠ 0) (u y : ℝ) :
    deriv (fun t : ℝ ↦ quadLossConverter ε t y) u = u / ε + 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ quadLossConverter ε t y)
      ((1 / (2 * ε)) * (2 * u ^ (2 - 1) * 1) + 1 - 0) u :=
    ((((hasDerivAt_id u).pow 2).const_mul (1 / (2 * ε))).add (hasDerivAt_id u)).sub
      (hasDerivAt_const u y)
  rw [hd.deriv]; field_simp [hε]; ring

/-- Positive-branch input monotonicity: when `0 < ε`, `-ε < uLower`, and `uLower ≤ u`,
`0 < deriv (fun t ↦ (1 / (2 * ε)) * t ^ 2 + t) u`. -/
theorem deriv_quadLossInput_pos_of_gt_neg {ε uLower u : ℝ} (hε : 0 < ε) (hlow : -ε < uLower)
    (hu : uLower ≤ u) :
    0 < deriv (fun t : ℝ ↦ (1 / (2 * ε)) * t ^ 2 + t) u := by
  rw [deriv_quadLossInput hε.ne']
  have hdiv : -1 < u / ε := (lt_div_iff₀ hε).mpr (by linarith)
  linarith

/-- Negative-branch input monotonicity: when `0 < ε`, `u ≤ uUpper`, and `uUpper < -ε`,
`deriv (fun t : ℝ ↦ (1 / (2 * ε)) * t ^ 2 + t) u < 0`. -/
theorem deriv_quadLossInput_neg_of_lt_neg {ε uUpper u : ℝ} (hε : 0 < ε) (hu : u ≤ uUpper)
    (hupp : uUpper < -ε) :
    deriv (fun t : ℝ ↦ (1 / (2 * ε)) * t ^ 2 + t) u < 0 := by
  rw [deriv_quadLossInput hε.ne']
  have hdiv : u / ε < -1 := (div_lt_iff₀ hε).mpr (by linarith)
  linarith

/-- Implicit derivative `-(∂h/∂y)⁻¹ * (∂h/∂u) = u / ε + 1` of `quadLossConverter ε` for `ε ≠ 0`. -/
theorem quadLossConverter_implicitDeriv {ε : ℝ} (hε : ε ≠ 0) (u y : ℝ) :
    -(deriv (fun t ↦ quadLossConverter ε u t) y)⁻¹ *
        deriv (fun t ↦ quadLossConverter ε t y) u = u / ε + 1 := by
  rw [deriv_quadLossConverter_output, deriv_quadLossConverter_input hε]; ring

/-- Under either monotonicity bound (`-ε < uLower` or `uUpper < -ε`) with `0 < ε`, the implicit
derivative `-(∂h/∂y)⁻¹ * (∂h/∂u)` of `quadLossConverter ε` is strictly nonzero across the entire
box `[uLower, uUpper]`. -/
theorem quadLossConverter_implicitDeriv_ne_zero {ε uLower uUpper u y : ℝ} (hε : 0 < ε)
    (hbound : -ε < uLower ∨ uUpper < -ε) (hu : u ∈ Set.Icc uLower uUpper) :
    -(deriv (fun t ↦ quadLossConverter ε u t) y)⁻¹ *
        deriv (fun t ↦ quadLossConverter ε t y) u ≠ 0 := by
  rw [quadLossConverter_implicitDeriv hε.ne', ← deriv_quadLossInput hε.ne']
  exact hbound.elim (fun h ↦ (deriv_quadLossInput_pos_of_gt_neg hε h hu.1).ne')
    (fun h ↦ (deriv_quadLossInput_neg_of_lt_neg hε hu.2 h).ne)

/-- Sharpness of the vertex exclusion: at `u = -ε` (with `ε ≠ 0`), the implicit derivative of
`quadLossConverter ε` vanishes. -/
theorem quadLossConverter_implicitDeriv_at_critical {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    -(deriv (fun t ↦ quadLossConverter ε (-ε) t) y)⁻¹ *
        deriv (fun t ↦ quadLossConverter ε t y) (-ε) = 0 := by
  rw [quadLossConverter_implicitDeriv hε, neg_div, div_self hε, neg_add_cancel]

/-- Exact Lorentz cone equivalence for `quadPolyConverter α₂ α₁ α₀ u y ≤ 0` when `0 ≤ α₂`. -/
theorem quadPolyConverter_nonpos_iff_mem_soc {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ u y : ℝ) :
    quadPolyConverter α₂ α₁ α₀ u y ≤ 0 ↔
      WithLp.toLp 2 (1 / 2 - (α₁ * u + α₀ - y),
        WithLp.toLp 2 (1 / 2 + (α₁ * u + α₀ - y), √(2 * α₂) * u)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [quadPolyConverter_apply, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖WithLp.toLp 2 (1 / 2 + (α₁ * u + α₀ - y), √(2 * α₂) * u)‖ ^ 2 =
      (1 / 2 + (α₁ * u + α₀ - y)) ^ 2 + 2 * α₂ * u ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨fun hle ↦ ?_, fun hcone ↦ ?_⟩
  · have hnn : 0 ≤ α₂ * u ^ 2 := mul_nonneg hα₂ (sq_nonneg u)
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [hnorm]; linarith)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
    rw [hnorm] at hsq; linarith

/-- Exact Lorentz cone equivalence for `quadLossConverter ε u y ≤ 0` when `0 < ε`. -/
theorem quadLossConverter_nonpos_iff_mem_soc {ε : ℝ} (hε : 0 < ε) (u y : ℝ) :
    quadLossConverter ε u y ≤ 0 ↔
      WithLp.toLp 2 (1 / 2 - (u - y), WithLp.toLp 2 (1 / 2 + (u - y), u / √ε)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [quadLossConverter_apply, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖WithLp.toLp 2 (1 / 2 + (u - y), u / √ε)‖ ^ 2 =
      (1 / 2 + (u - y)) ^ 2 + 2 * ((1 / (2 * ε)) * u ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne']
  refine ⟨fun hle ↦ ?_, fun hcone ↦ ?_⟩
  · have hnn : 0 ≤ (1 / (2 * ε)) * u ^ 2 := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [hnorm]; linarith)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
    rw [hnorm] at hsq; linarith

/-! ### 3. Canonical Shifted Hyperbolic Converter Model -/

/-- Canonical shifted hyperbolic converter model $h(u, y) = (u + \varepsilon)^{-1} - y$,
representing the convex relaxation $(u + \varepsilon)^{-1} - y \le 0$ of $y (u + \varepsilon) = 1$
on the positive branch $u + \varepsilon > 0$. -/
noncomputable def hyperbolicConverter (ε : ℝ) (u y : ℝ) : ℝ :=
  (u + ε)⁻¹ - y

/-- Definitional formula for `hyperbolicConverter`. -/
theorem hyperbolicConverter_def (ε : ℝ) (u y : ℝ) :
    hyperbolicConverter ε u y = (u + ε)⁻¹ - y := rfl

/-- Evaluation formula for `hyperbolicConverter`. -/
@[simp, grind =] theorem hyperbolicConverter_apply (ε : ℝ) (u y : ℝ) :
    hyperbolicConverter ε u y = (u + ε)⁻¹ - y := rfl

/-- On the positive branch `0 < u + ε`, the relaxed hyperbolic converter inequality
`hyperbolicConverter ε u y ≤ 0` is equivalent to `1 ≤ y * (u + ε) ∧ 0 < y`. -/
theorem hyperbolicConverter_nonpos_iff_one_le_mul {ε u y : ℝ} (hu : 0 < u + ε) :
    hyperbolicConverter ε u y ≤ 0 ↔ 1 ≤ y * (u + ε) ∧ 0 < y := by
  rw [hyperbolicConverter_apply, sub_nonpos]
  refine ⟨fun hle ↦ ?_, fun ⟨hmul, _⟩ ↦ ?_⟩
  · have hy : 0 < y := (inv_pos.mpr hu).trans_le hle
    have h1 : (u + ε)⁻¹ * (u + ε) ≤ y * (u + ε) := mul_le_mul_of_nonneg_right hle hu.le
    rw [inv_mul_cancel₀ hu.ne'] at h1; exact ⟨h1, hy⟩
  · exact (inv_le_iff_one_le_mul₀' hu).mpr (by linarith)

/-- On the positive branch `0 < u + ε`, `hyperbolicConverter ε u y = 0` is equivalent to the
hyperbolic converter equation `y * (u + ε) = 1`. -/
theorem hyperbolicConverter_eq_zero_iff_mul_eq_one {ε u y : ℝ} (hu : 0 < u + ε) :
    hyperbolicConverter ε u y = 0 ↔ y * (u + ε) = 1 := by
  rw [hyperbolicConverter_apply, sub_eq_zero, eq_comm]
  exact ⟨fun hy ↦ by rw [hy, inv_mul_cancel₀ hu.ne'], fun hmul ↦ eq_inv_of_mul_eq_one_left hmul⟩

/-- Exact equivalence on the positive branch `0 < u + ε` between `hyperbolicConverter ε u y ≤ 0`
and Lorentz second-order cone membership of `(y + (u + ε), (y - (u + ε), 2))` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem hyperbolicConverter_nonpos_iff_mem_soc {ε u y : ℝ} (hu : 0 < u + ε) :
    hyperbolicConverter ε u y ≤ 0 ↔
      WithLp.toLp 2 (y + (u + ε), WithLp.toLp 2 (y - (u + ε), (2 : ℝ))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [hyperbolicConverter_nonpos_iff_one_le_mul hu, ProperCone.mem_secondOrderCone_iff,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖WithLp.toLp 2 (y - (u + ε), (2 : ℝ))‖ ^ 2 = (y - (u + ε)) ^ 2 + 4 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; norm_num
  refine ⟨fun ⟨hmul, hy⟩ ↦ (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [hnorm]; nlinarith),
    fun hcone ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
  rw [hnorm] at hsq
  have hmul : 1 ≤ y * (u + ε) := by nlinarith
  have hy : 0 < y := by
    by_contra! hy_le
    linarith [mul_nonpos_of_nonpos_of_nonneg hy_le hu.le]
  exact ⟨hmul, hy⟩

/-- Exact equivalence on the positive branch `0 < u + ε` between `hyperbolicConverter ε u y ≤ 0`
and rotated second-order cone membership of `((y, u + ε), ![√2])` in
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 1))`. -/
theorem hyperbolicConverter_nonpos_iff_mem_rotatedSoc {ε u y : ℝ} (hu : 0 < u + ε) :
    hyperbolicConverter ε u y ≤ 0 ↔
      WithLp.toLp 2 (WithLp.toLp 2 (y, u + ε),
          (WithLp.toLp 2 ![√2] : EuclideanSpace ℝ (Fin 1))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 1)) := by
  rw [hyperbolicConverter_nonpos_iff_one_le_mul hu, mem_euclideanRotatedSecondOrderCone_iff]
  have hdot : dotProduct ![√2] ![√2] = (2 : ℝ) := by simp [dotProduct]
  rw [hdot]
  refine ⟨fun ⟨hmul, hy⟩ ↦ ⟨hy.le, hu.le, by linarith⟩, fun ⟨_, _, hle⟩ ↦ ?_⟩
  have hmul : 1 ≤ y * (u + ε) := by linarith
  have hy : 0 < y := by
    by_contra! hy_le
    linarith [mul_nonpos_of_nonpos_of_nonneg hy_le hu.le]
  exact ⟨hmul, hy⟩

/-- Isometric rotated-equivalence form on `0 < u + ε`: `hyperbolicConverter ε u y ≤ 0` holds if
and only if `((y + (u + ε)) / √2, ((y - (u + ε)) / √2, ![√2]))` belongs to
`ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))`. -/
theorem hyperbolicConverter_nonpos_iff_mem_isometricSoc {ε u y : ℝ} (hu : 0 < u + ε) :
    hyperbolicConverter ε u y ≤ 0 ↔
      WithLp.toLp 2 ((y + (u + ε)) / √2,
          WithLp.toLp 2 ((y - (u + ε)) / √2,
            (WithLp.toLp 2 ![√2] : EuclideanSpace ℝ (Fin 1)))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) := by
  rw [hyperbolicConverter_nonpos_iff_mem_rotatedSoc hu,
    ← ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    ProperCone.rotatedSecondOrderEquiv_apply]
  rfl

private lemma inv_convex_combo_le {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * s + b * t)⁻¹ ≤ a * s⁻¹ + b * t⁻¹ := by
  have hcomb : 0 < a * s + b * t := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb ht.le)
  have hprod : 0 < (a * s + b * t) * s * t := mul_pos (mul_pos hcomb hs) ht
  refine le_of_mul_le_mul_right ?_ hprod
  have h1 : (a * s + b * t)⁻¹ * ((a * s + b * t) * s * t) = s * t := by field_simp [hcomb.ne']
  have h2 : (a * s⁻¹ + b * t⁻¹) * ((a * s + b * t) * s * t) =
      (a * t + b * s) * (a * s + b * t) := by field_simp [hs.ne', ht.ne']
  rw [h1, h2]
  have hst : s * t = (a + b) ^ 2 * s * t := by rw [hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - t))]

private lemma convexOn_hyperbolicConverter_coord {nxm num : ℕ} (i : Fin num) (ε : ℝ) :
    ConvexOn ℝ {z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ | -ε < z.2.1 i}
      (fun z ↦ hyperbolicConverter ε (z.2.1 i) z.2.2) := by
  refine ⟨fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
    have hlow : -ε = a * (-ε) + b * (-ε) := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hz₂
    · linarith [mul_lt_mul_of_pos_left hz₁ ha', mul_le_mul_of_nonneg_left hz₂.le hb]
  · simp only [Set.mem_ofPred_eq] at hz₁ hz₂
    simp only [hyperbolicConverter_apply, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hshift : a * z₁.2.1 i + b * z₂.2.1 i + ε =
        a * (z₁.2.1 i + ε) + b * (z₂.2.1 i + ε) := by
      calc a * z₁.2.1 i + b * z₂.2.1 i + ε
          = a * z₁.2.1 i + b * z₂.2.1 i + (a + b) * ε := by rw [hab, one_mul]
        _ = a * (z₁.2.1 i + ε) + b * (z₂.2.1 i + ε) := by ring
    rw [hshift]
    linarith [inv_convex_combo_le (by linarith : 0 < z₁.2.1 i + ε)
      (by linarith : 0 < z₂.2.1 i + ε) ha hb hab]

/-- Convexity of `hyperbolicConverter ε` on the open positive-input halfspace
`{z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ | -ε < z.2.1 0}`. -/
theorem convexOn_hyperbolicConverter {n : ℕ} (ε : ℝ) :
    ConvexOn ℝ {z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ | -ε < z.2.1 0}
      (fun z ↦ hyperbolicConverter ε (z.2.1 0) z.2.2) :=
  convexOn_hyperbolicConverter_coord 0 ε

/-- Fréchet differentiability of `hyperbolicConverter ε` at every tuple `z = (x, u, y)` with
`u 0 + ε ≠ 0` (covering both `-ε < u 0` and `u 0 < -ε`). -/
theorem differentiableAt_hyperbolicConverter {n : ℕ} (ε : ℝ)
    {z : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ} (hz : z.2.1 0 + ε ≠ 0) :
    DifferentiableAt ℝ
      (fun w : (Fin n → ℝ) × (Fin 1 → ℝ) × ℝ ↦ hyperbolicConverter ε (w.2.1 0) w.2.2) z := by
  let lu : ((Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin 1 → ℝ) × ℝ)))
  let ly : ((Fin n → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin 1 → ℝ) × ℝ))
  change DifferentiableAt ℝ (fun w ↦ (lu w + ε)⁻¹ - ly w) z
  exact ((lu.differentiableAt.add_const ε).inv hz).sub ly.differentiableAt

/-- Output derivative `∂h/∂y = -1` for `hyperbolicConverter`. -/
theorem deriv_hyperbolicConverter_output (ε u y : ℝ) :
    deriv (fun t ↦ hyperbolicConverter ε u t) y = -1 := by
  have hd : HasDerivAt (fun t ↦ hyperbolicConverter ε u t) (0 - 1) y :=
    (hasDerivAt_const y (u + ε)⁻¹).sub (hasDerivAt_id y)
  rw [hd.deriv]; ring

/-- Strict negative output derivative `∂h/∂y < 0` for `hyperbolicConverter`. -/
theorem deriv_hyperbolicConverter_output_neg (ε u y : ℝ) :
    deriv (fun t ↦ hyperbolicConverter ε u t) y < 0 := by
  rw [deriv_hyperbolicConverter_output]; norm_num

/-- Derivative `-((u + ε) ^ 2)⁻¹` of the explicit hyperbolic curve `t ↦ (t + ε)⁻¹` of
`y * (u + ε) = 1` at any `u` with `u + ε ≠ 0` (both positive and negative branches). -/
theorem deriv_shiftedInv {ε u : ℝ} (hu : u + ε ≠ 0) :
    deriv (fun t : ℝ ↦ (t + ε)⁻¹) u = -((u + ε) ^ 2)⁻¹ := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t + ε)⁻¹) (-1 / (u + ε) ^ 2) u :=
    ((hasDerivAt_id' u).add_const ε).inv hu
  rw [hd.deriv]; ring

/-- Strict negative slope `dy/du = -((u + ε) ^ 2)⁻¹ < 0` of `y = (u + ε)⁻¹` on both the positive
branch `0 < u + ε` and the negative branch `u + ε < 0`. -/
theorem deriv_shiftedInv_neg {ε u : ℝ} (hu : u + ε ≠ 0) :
    deriv (fun t : ℝ ↦ (t + ε)⁻¹) u < 0 := by
  rw [deriv_shiftedInv hu]
  linarith [inv_pos.mpr (sq_pos_of_ne_zero hu)]

/-- Input partial derivative `∂h/∂u = -((u + ε) ^ 2)⁻¹` of `hyperbolicConverter ε` whenever
`u + ε ≠ 0`. -/
theorem deriv_hyperbolicConverter_input {ε u : ℝ} (hu : u + ε ≠ 0) (y : ℝ) :
    deriv (fun t : ℝ ↦ hyperbolicConverter ε t y) u = -((u + ε) ^ 2)⁻¹ := by
  have hd : HasDerivAt (fun t ↦ hyperbolicConverter ε t y) (-1 / (u + ε) ^ 2 - 0) u :=
    (((hasDerivAt_id' u).add_const ε).inv hu).sub (hasDerivAt_const u y)
  rw [hd.deriv]; ring

/-- Implicit derivative `-(∂h/∂y)⁻¹ * (∂h/∂u) = -((u + ε) ^ 2)⁻¹` of `hyperbolicConverter ε`
whenever `u + ε ≠ 0`. -/
theorem hyperbolicConverter_implicitDeriv {ε u : ℝ} (hu : u + ε ≠ 0) (y : ℝ) :
    -(deriv (fun t ↦ hyperbolicConverter ε u t) y)⁻¹ *
        deriv (fun t ↦ hyperbolicConverter ε t y) u = -((u + ε) ^ 2)⁻¹ := by
  rw [deriv_hyperbolicConverter_output, deriv_hyperbolicConverter_input hu]; ring

/-- Strict negativity `-(∂h/∂y)⁻¹ * (∂h/∂u) < 0` of the implicit derivative of
`hyperbolicConverter ε` whenever `u + ε ≠ 0`. -/
theorem hyperbolicConverter_implicitDeriv_neg {ε u : ℝ} (hu : u + ε ≠ 0) (y : ℝ) :
    -(deriv (fun t ↦ hyperbolicConverter ε u t) y)⁻¹ *
        deriv (fun t ↦ hyperbolicConverter ε t y) u < 0 := by
  rw [hyperbolicConverter_implicitDeriv hu]
  linarith [inv_pos.mpr (sq_pos_of_ne_zero hu)]

/-- Negative-branch hyperbolic characterization (`u + ε < 0`, e.g. `u ≤ uUpper < -ε`):
`1 ≤ y * (u + ε)` is equivalent to Lorentz second-order cone membership of
`(-(y + (u + ε)), (y - (u + ε), 2))` in `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem hyperbolic_negBranch_one_le_mul_iff_mem_soc {ε u y : ℝ} (hu : u + ε < 0) :
    1 ≤ y * (u + ε) ↔
      WithLp.toLp 2 (-(y + (u + ε)), WithLp.toLp 2 (y - (u + ε), (2 : ℝ))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖WithLp.toLp 2 (y - (u + ε), (2 : ℝ))‖ ^ 2 = (y - (u + ε)) ^ 2 + 4 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; norm_num
  refine ⟨fun hmul ↦ ?_, fun hcone ↦ ?_⟩
  · have hy : y < 0 := by
      by_contra! hy_ge
      linarith [mul_nonpos_of_nonneg_of_nonpos hy_ge hu.le]
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [hnorm]; nlinarith)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
    rw [hnorm] at hsq; nlinarith

/-- On the negative branch `u + ε < 0`, `1 ≤ y * (u + ε)` is equivalent to `y ≤ (u + ε)⁻¹` with
`y < 0`. -/
theorem hyperbolic_negBranch_one_le_mul_iff_le_inv {ε u y : ℝ} (hu : u + ε < 0) :
    1 ≤ y * (u + ε) ↔ y ≤ (u + ε)⁻¹ ∧ y < 0 := by
  have hneg : 0 < -(u + ε) := neg_pos.mpr hu
  refine ⟨fun hmul ↦ ?_, fun ⟨hle, _⟩ ↦ ?_⟩
  · have h2 : (-(u + ε))⁻¹ ≤ -y := (inv_le_iff_one_le_mul₀' hneg).mpr (by linarith)
    rw [inv_neg] at h2
    have hinv_neg : (u + ε)⁻¹ < 0 := inv_lt_zero.mpr hu
    exact ⟨by linarith, by linarith⟩
  · have h1 : -(u + ε)⁻¹ * (-(u + ε)) ≤ (-y) * (-(u + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) hneg.le
    linarith [inv_mul_cancel₀ hu.ne]

/-! ### 4. End-to-End `PowerNetworkOCP` SOCP Representability and Benchmark Instance -/

namespace PowerNetworkOCP
section SOCRepresentability
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Explicit second-order cone representation of subsystem converter `m` in a `PowerNetworkOCP`:
an affine lifting of `(xk, uk, ym)` into `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin dim))` whose
preimage of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin dim))` characterizes
`P.evalConverter w k m ≤ 0` along all box-feasible trajectories `w`. -/
structure SOCConverterRep (P : PowerNetworkOCP M J K nx nu) (m : Fin M) where
  /-- Spatial dimension of the Euclidean Lorentz cone `ProperCone.secondOrderCone`. -/
  dim : ℕ
  /-- Stage-level affine map from `(xk, uk, ym)` into the Lorentz cone ambient space. -/
  lift : ((StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ) →ᵃ[ℝ]
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin dim))
  /-- Exact equivalence between `P.evalConverter w k m ≤ 0` and Lorentz cone membership on
  box-feasible trajectories. -/
  mem_cone_iff : ∀ ⦃w : Trajectory M J K nx nu⦄, P.IsBoxFeasible w → ∀ (k : Fin K),
    P.evalConverter w k m ≤ 0 ↔
      lift (w.x k.castSucc, w.u k, w.y k m) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin dim))

/-- Predicate asserting that subsystem converter `m` of `P` admits an affine Euclidean Lorentz
second-order cone representation on box-feasible trajectories. -/
def IsSOCRepresentableConverter (P : PowerNetworkOCP M J K nx nu) (m : Fin M) : Prop :=
  Nonempty (P.SOCConverterRep m)

/-- Definitional formula for `PowerNetworkOCP.IsSOCRepresentableConverter`. -/
theorem isSOCRepresentableConverter_def (P : PowerNetworkOCP M J K nx nu) (m : Fin M) :
    P.IsSOCRepresentableConverter m = Nonempty (P.SOCConverterRep m) := rfl

/-- Unfolding equivalence for `PowerNetworkOCP.IsSOCRepresentableConverter`. -/
@[simp, grind =] theorem isSOCRepresentableConverter_iff_nonempty
    (P : PowerNetworkOCP M J K nx nu) (m : Fin M) :
    P.IsSOCRepresentableConverter m ↔ Nonempty (P.SOCConverterRep m) := Iff.rfl

/-- Explicit existential characterization of `PowerNetworkOCP.IsSOCRepresentableConverter`. -/
theorem isSOCRepresentableConverter_iff (P : PowerNetworkOCP M J K nx nu) (m : Fin M) :
    P.IsSOCRepresentableConverter m ↔
      ∃ (r : ℕ) (lift : ((StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ) →ᵃ[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r))),
        ∀ ⦃w : Trajectory M J K nx nu⦄, P.IsBoxFeasible w → ∀ (k : Fin K),
          P.evalConverter w k m ≤ 0 ↔
            lift (w.x k.castSucc, w.u k, w.y k m) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin r)) :=
  ⟨fun ⟨rep⟩ ↦ ⟨rep.dim, rep.lift, rep.mem_cone_iff⟩, fun ⟨r, lift, h⟩ ↦ ⟨⟨r, lift, h⟩⟩⟩

/-- Builds a `SOCConverterRep` from an affine lifting defined directly on the `m`-th subsystem
slice `(Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ`. -/
noncomputable def SOCConverterRep.ofSubsysLift (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    {r : ℕ} (subLift : ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) →ᵃ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))
    (hcone : ∀ (k : Fin K) (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ),
      (xm, um) ∈ P.subsysBox k m →
        (P.h m xm um ym ≤ 0 ↔
          subLift (xm, um, ym) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin r)))) :
    P.SOCConverterRep m where
  dim := r
  lift := subLift.comp
    ({ toFun := fun z : (StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ ↦
         (subsysState z.1 m, subsysInput z.2.1 m, z.2.2)
       map_add' := fun _ _ ↦ by simp
       map_smul' := fun _ _ ↦ by simp } :
      ((StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ) →ₗ[ℝ]
        ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ)).toAffineMap
  mem_cone_iff w hw k := by
    rw [P.evalConverter_apply]
    exact hcone k _ _ _ (P.mem_subsysBox_of_isBoxFeasible hw k m)

/-- Dimension projection for `SOCConverterRep.ofSubsysLift`. -/
@[simp, grind =] theorem SOCConverterRep.ofSubsysLift_dim (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) {r : ℕ}
    (subLift : ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) →ᵃ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))
    (hcone : ∀ (k : Fin K) (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ),
      (xm, um) ∈ P.subsysBox k m →
        (P.h m xm um ym ≤ 0 ↔
          subLift (xm, um, ym) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin r)))) :
    (SOCConverterRep.ofSubsysLift P m subLift hcone).dim = r := rfl

/-- SOCP representation for any subsystem converter of the factorized quadratic form
`quadConstraintFun (Rᵀ * R) c β (stackSubsysVec (xm, um, ym))`. -/
noncomputable def SOCConverterRep.ofQuadFactor (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    {r : ℕ} (R : Matrix (Fin r) (Fin (nx m + nu m + 1)) ℝ) (c : Fin (nx m + nu m + 1) → ℝ)
    (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym =
      quadConstraintFun (Rᵀ * R) c β (stackSubsysVec (xm, um, ym))) :
    P.SOCConverterRep m :=
  SOCConverterRep.ofSubsysLift P m
    ((quadSOCAffineLift R c β).comp stackSubsysVec.toLinearMap.toAffineMap)
    fun _ xm um ym _ ↦ by
      rw [hh xm um ym]
      exact quadConstraintFun_transpose_mul_self_nonpos_iff_mem_affineSoc R c β
        (stackSubsysVec (xm, um, ym))
/-- Dimension projection for `SOCConverterRep.ofQuadFactor`. -/
@[simp, grind =] theorem SOCConverterRep.ofQuadFactor_dim (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) {r : ℕ} (R : Matrix (Fin r) (Fin (nx m + nu m + 1)) ℝ)
    (c : Fin (nx m + nu m + 1) → ℝ) (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym =
      quadConstraintFun (Rᵀ * R) c β (stackSubsysVec (xm, um, ym))) :
    (SOCConverterRep.ofQuadFactor P m R c β hh).dim = r + 1 := rfl
/-- Every factorized quadratic subsystem converter satisfies `IsSOCRepresentableConverter`. -/
theorem IsSOCRepresentableConverter.of_quadFactor (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    {r : ℕ} (R : Matrix (Fin r) (Fin (nx m + nu m + 1)) ℝ) (c : Fin (nx m + nu m + 1) → ℝ)
    (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym =
      quadConstraintFun (Rᵀ * R) c β (stackSubsysVec (xm, um, ym))) :
    P.IsSOCRepresentableConverter m :=
  ⟨SOCConverterRep.ofQuadFactor P m R c β hh⟩

/-- SOCP representation for any positive-semidefinite quadratic subsystem converter
`quadConstraintFun Q c β (stackSubsysVec (xm, um, ym))` (`Q.PosSemidef`). -/
noncomputable def SOCConverterRep.ofQuadPosSemidef (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    {Q : Matrix (Fin (nx m + nu m + 1)) (Fin (nx m + nu m + 1)) ℝ} (hQ : Q.PosSemidef)
    (c : Fin (nx m + nu m + 1) → ℝ) (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadConstraintFun Q c β (stackSubsysVec (xm, um, ym))) :
    P.SOCConverterRep m :=
  SOCConverterRep.ofQuadFactor P m (psdSqrt Q) c β fun xm um ym ↦ by
    rw [psdSqrt_transpose_mul_self hQ, hh xm um ym]
/-- Dimension projection for `SOCConverterRep.ofQuadPosSemidef`. -/
@[simp, grind =] theorem SOCConverterRep.ofQuadPosSemidef_dim (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) {Q : Matrix (Fin (nx m + nu m + 1)) (Fin (nx m + nu m + 1)) ℝ}
    (hQ : Q.PosSemidef) (c : Fin (nx m + nu m + 1) → ℝ) (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadConstraintFun Q c β (stackSubsysVec (xm, um, ym))) :
    (SOCConverterRep.ofQuadPosSemidef P m hQ c β hh).dim = nx m + nu m + 2 := rfl
/-- Every positive-semidefinite quadratic subsystem converter satisfies
`IsSOCRepresentableConverter`. -/
theorem IsSOCRepresentableConverter.of_quadPosSemidef (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) {Q : Matrix (Fin (nx m + nu m + 1)) (Fin (nx m + nu m + 1)) ℝ}
    (hQ : Q.PosSemidef) (c : Fin (nx m + nu m + 1) → ℝ) (β : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadConstraintFun Q c β (stackSubsysVec (xm, um, ym))) :
    P.IsSOCRepresentableConverter m :=
  ⟨SOCConverterRep.ofQuadPosSemidef P m hQ c β hh⟩

/-- Planar Euclidean Lorentz affine lifting on subsystem coordinate `i : Fin num`. -/
noncomputable def scalarPairSOCAffine {nxm num : ℕ} (i : Fin num)
    (a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ : ℝ) :
    ((Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) →ᵃ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  let L : ((Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun z ↦ (aᵤ * z.2.1 i + aᵧ * z.2.2,
        pairEuclidean (WithLp.toLp 2 (bᵤ * z.2.1 i + bᵧ * z.2.2, dᵤ * z.2.1 i)))
      map_add' := fun _ _ ↦ Prod.ext (by simp; ring) <| by
        simp only [Prod.snd_add, ← map_add]; congr 1
        exact (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) <| by
        simp only [RingHom.id_apply, Prod.smul_snd, ← map_smul]; congr 1
        exact (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) (by simp; ring)) }
  ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).symm.toLinearMap.comp L).toAffineMap +
    AffineMap.const ℝ ((Fin nxm → ℝ) × (Fin num → ℝ) × ℝ)
      (WithLp.toLp 2 (a₀, pairEuclidean (WithLp.toLp 2 (b₀, d₀))))
/-- Evaluation formula for `scalarPairSOCAffine`. -/
@[simp, grind =] theorem scalarPairSOCAffine_apply {nxm num : ℕ} (i : Fin num)
    (a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ : ℝ) (z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) :
    scalarPairSOCAffine i a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ z =
      WithLp.toLp 2 (a₀ + (aᵤ * z.2.1 i + aᵧ * z.2.2),
        pairEuclidean (WithLp.toLp 2 (b₀ + (bᵤ * z.2.1 i + bᵧ * z.2.2), d₀ + dᵤ * z.2.1 i))) := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext (by simp [scalarPairSOCAffine]; ring) ?_
  change pairEuclidean (WithLp.toLp 2 (bᵤ * z.2.1 i + bᵧ * z.2.2, dᵤ * z.2.1 i)) +
      pairEuclidean (WithLp.toLp 2 (b₀, d₀)) = _
  rw [← map_add]; congr 1
  exact (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) (by simp; ring))
/-- Definitional function formula for `scalarPairSOCAffine`. -/
theorem scalarPairSOCAffine_def {nxm num : ℕ} (i : Fin num)
    (a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ : ℝ) (z : (Fin nxm → ℝ) × (Fin num → ℝ) × ℝ) :
    scalarPairSOCAffine i a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ z =
      WithLp.toLp 2 (a₀ + (aᵤ * z.2.1 i + aᵧ * z.2.2),
        pairEuclidean (WithLp.toLp 2 (b₀ + (bᵤ * z.2.1 i + bᵧ * z.2.2), d₀ + dᵤ * z.2.1 i))) :=
  scalarPairSOCAffine_apply i a₀ aᵤ aᵧ b₀ bᵤ bᵧ d₀ dᵤ z

/-- SOCP representation in $\mathcal{Q}_3$ (`dim = 2`) for a `quadPolyConverter α₂ α₁ α₀`
subsystem (`0 ≤ α₂`). -/
noncomputable def SOCConverterRep.ofQuadPolyConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadPolyConverter α₂ α₁ α₀ (um i) ym) :
    P.SOCConverterRep m :=
  SOCConverterRep.ofSubsysLift P m
    (scalarPairSOCAffine i (1 / 2 - α₀) (-α₁) 1 (1 / 2 + α₀) α₁ (-1) 0 √(2 * α₂))
    fun _ xm um ym _ ↦ by
      rw [hh xm um ym, quadPolyConverter_nonpos_iff_mem_soc hα₂, scalarPairSOCAffine_apply,
        mem_secondOrderCone_pairEuclidean_iff]
      refine iff_of_eq (congrArg (· ∈ _) ((WithLp.equiv 2 _).injective ?_))
      refine Prod.ext (by simp; ring) ?_
      exact (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) (by simp))
/-- Dimension projection for `SOCConverterRep.ofQuadPolyConverter`. -/
@[simp, grind =] theorem SOCConverterRep.ofQuadPolyConverter_dim (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadPolyConverter α₂ α₁ α₀ (um i) ym) :
    (SOCConverterRep.ofQuadPolyConverter P m i hα₂ α₁ α₀ hh).dim = 2 := rfl
/-- Every `quadPolyConverter` subsystem with `0 ≤ α₂` satisfies `IsSOCRepresentableConverter`. -/
theorem IsSOCRepresentableConverter.of_quadPolyConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadPolyConverter α₂ α₁ α₀ (um i) ym) :
    P.IsSOCRepresentableConverter m :=
  ⟨SOCConverterRep.ofQuadPolyConverter P m i hα₂ α₁ α₀ hh⟩

/-- SOCP representation in $\mathcal{Q}_3$ (`dim = 2`) for a `quadLossConverter ε` subsystem
(`0 < ε`). -/
noncomputable def SOCConverterRep.ofQuadLossConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ xm um ym, P.h m xm um ym = quadLossConverter ε (um i) ym) :
    P.SOCConverterRep m :=
  SOCConverterRep.ofSubsysLift P m
    (scalarPairSOCAffine i (1 / 2) (-1) 1 (1 / 2) 1 (-1) 0 (√ε)⁻¹)
    fun _ xm um ym _ ↦ by
      rw [hh xm um ym, quadLossConverter_nonpos_iff_mem_soc hε, scalarPairSOCAffine_apply,
        mem_secondOrderCone_pairEuclidean_iff]
      refine iff_of_eq (congrArg (· ∈ _) ((WithLp.equiv 2 _).injective ?_))
      refine Prod.ext (by simp; ring) ?_
      exact (WithLp.equiv 2 _).injective
        (Prod.ext (by simp; ring) (by simp [div_eq_inv_mul]))
/-- Dimension projection for `SOCConverterRep.ofQuadLossConverter`. -/
@[simp, grind =] theorem SOCConverterRep.ofQuadLossConverter_dim (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ xm um ym, P.h m xm um ym = quadLossConverter ε (um i) ym) :
    (SOCConverterRep.ofQuadLossConverter P m i hε hh).dim = 2 := rfl
/-- Every `quadLossConverter` subsystem with `0 < ε` satisfies `IsSOCRepresentableConverter`. -/
theorem IsSOCRepresentableConverter.of_quadLossConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ xm um ym, P.h m xm um ym = quadLossConverter ε (um i) ym) :
    P.IsSOCRepresentableConverter m :=
  ⟨SOCConverterRep.ofQuadLossConverter P m i hε hh⟩

/-- SOCP representation in $\mathcal{Q}_3$ (`dim = 2`) for a positive-branch
`hyperbolicConverter ε` subsystem (`∀ k, -ε < P.uLower k ⟨m, i⟩`). -/
noncomputable def SOCConverterRep.ofHyperbolicConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) (ε : ℝ) (hlow : ∀ k : Fin K, -ε < P.uLower k ⟨m, i⟩)
    (hh : ∀ xm um ym, P.h m xm um ym = hyperbolicConverter ε (um i) ym) :
    P.SOCConverterRep m :=
  SOCConverterRep.ofSubsysLift P m
    (scalarPairSOCAffine i ε 1 1 (-ε) (-1) 1 2 0)
    fun k xm um ym hbox ↦ by
      have hu_ge : P.uLower k ⟨m, i⟩ ≤ um i := ((P.mem_subsysBox_iff k m).mp hbox).2 i |>.1
      have hu_pos : 0 < um i + ε := by linarith [hlow k]
      rw [hh xm um ym, hyperbolicConverter_nonpos_iff_mem_soc hu_pos, scalarPairSOCAffine_apply,
        mem_secondOrderCone_pairEuclidean_iff]
      refine iff_of_eq (congrArg (· ∈ _) ((WithLp.equiv 2 _).injective ?_))
      refine Prod.ext (by simp; ring) ?_
      exact (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) (by simp))
/-- Dimension projection for `SOCConverterRep.ofHyperbolicConverter`. -/
@[simp, grind =] theorem SOCConverterRep.ofHyperbolicConverter_dim
    (P : PowerNetworkOCP M J K nx nu) (m : Fin M) (i : Fin (nu m)) (ε : ℝ)
    (hlow : ∀ k : Fin K, -ε < P.uLower k ⟨m, i⟩)
    (hh : ∀ xm um ym, P.h m xm um ym = hyperbolicConverter ε (um i) ym) :
    (SOCConverterRep.ofHyperbolicConverter P m i ε hlow hh).dim = 2 := rfl
/-- Every positive-branch `hyperbolicConverter` subsystem (`∀ k, -ε < P.uLower k ⟨m, i⟩`)
satisfies `IsSOCRepresentableConverter`. -/
theorem IsSOCRepresentableConverter.of_hyperbolicConverter (P : PowerNetworkOCP M J K nx nu)
    (m : Fin M) (i : Fin (nu m)) (ε : ℝ) (hlow : ∀ k : Fin K, -ε < P.uLower k ⟨m, i⟩)
    (hh : ∀ xm um ym, P.h m xm um ym = hyperbolicConverter ε (um i) ym) :
    P.IsSOCRepresentableConverter m :=
  ⟨SOCConverterRep.ofHyperbolicConverter P m i ε hlow hh⟩

/-- Cylinder convexity `ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m)` for a `quadPolyConverter`
subsystem (`0 ≤ α₂`). -/
theorem convexOn_subsysCyl_of_quadPolyConverter (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) (i : Fin (nu m)) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (α₁ α₀ : ℝ)
    (hh : ∀ xm um ym, P.h m xm um ym = quadPolyConverter α₂ α₁ α₀ (um i) ym) :
    ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m) := by
  have heq : P.hTuple m = fun z ↦ quadPolyConverter α₂ α₁ α₀ (z.2.1 i) z.2.2 := by
    ext ⟨xm, um, ym⟩; rw [P.hTuple_apply, hh]
  rw [heq]
  exact (convexOn_quadPolyConverter_coord i hα₂ α₁ α₀).subset (Set.subset_univ _)
    (P.convex_subsysCyl k m)

/-- Cylinder convexity `ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m)` for a `quadLossConverter`
subsystem (`0 < ε`). -/
theorem convexOn_subsysCyl_of_quadLossConverter (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) (i : Fin (nu m)) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ xm um ym, P.h m xm um ym = quadLossConverter ε (um i) ym) :
    ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m) :=
  convexOn_subsysCyl_of_quadPolyConverter P k m i (by positivity : 0 ≤ 1 / (2 * ε)) 1 0
    fun xm um ym ↦ (hh xm um ym).trans (quadLossConverter_eq_quadPolyConverter ε (um i) ym)

/-- Cylinder convexity `ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m)` for a positive-branch
`hyperbolicConverter` subsystem (`-ε < P.uLower k ⟨m, i⟩`). -/
theorem convexOn_subsysCyl_of_hyperbolicConverter (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) (i : Fin (nu m)) (ε : ℝ) (hlow : -ε < P.uLower k ⟨m, i⟩)
    (hh : ∀ xm um ym, P.h m xm um ym = hyperbolicConverter ε (um i) ym) :
    ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m) := by
  have heq : P.hTuple m = fun z ↦ hyperbolicConverter ε (z.2.1 i) z.2.2 := by
    ext ⟨xm, um, ym⟩; rw [P.hTuple_apply, hh]
  rw [heq]
  refine (convexOn_hyperbolicConverter_coord i ε).subset (fun z hz ↦ ?_) (P.convex_subsysCyl k m)
  exact hlow.trans_le ((((P.mem_subsysBox_iff k m).mp ((P.mem_subsysCyl_iff k m).mp hz)).2 i).1)

/-- End-to-end SOCP characterization of `P.IsRelaxedFeasible`: when every converter `m` carries a
`SOCConverterRep`, relaxed feasibility is equivalent to the polyhedral domain constraints
`P.IsOmegaFeasible`, the linear network balance `P.IsNetworkFeasible`, and stagewise Euclidean
Lorentz cone memberships. -/
theorem isRelaxedFeasible_iff_soc (P : PowerNetworkOCP M J K nx nu)
    (rep : ∀ m : Fin M, P.SOCConverterRep m) (w : Trajectory M J K nx nu) :
    P.IsRelaxedFeasible w ↔
      P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧
        ∀ (k : Fin K) (m : Fin M),
          (rep m).lift (w.x k.castSucc, w.u k, w.y k m) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (rep m).dim)) := by
  rw [P.isRelaxedFeasible_iff]
  refine ⟨fun ⟨hΩ, hnet, hconv⟩ ↦ ⟨hΩ, hnet, fun k m ↦ ?_⟩,
    fun ⟨hΩ, hnet, hsoc⟩ ↦ ⟨hΩ, hnet, fun k m ↦ ?_⟩⟩
  · exact ((rep m).mem_cone_iff (((P.isOmegaFeasible_iff w).mp hΩ).2.1) k).mp (hconv k m)
  · exact ((rep m).mem_cone_iff (((P.isOmegaFeasible_iff w).mp hΩ).2.1) k).mpr (hsoc k m)

/-- End-to-end SOCP characterization of `P.relaxedFeasibleSet` via polyhedral constraints and
`ProperCone.secondOrderCone` memberships. -/
theorem mem_relaxedFeasibleSet_iff_soc (P : PowerNetworkOCP M J K nx nu)
    (rep : ∀ m : Fin M, P.SOCConverterRep m) (w : Trajectory M J K nx nu) :
    w ∈ P.relaxedFeasibleSet ↔
      P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧
        ∀ (k : Fin K) (m : Fin M),
          (rep m).lift (w.x k.castSucc, w.u k, w.y k m) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (rep m).dim)) := by
  rw [P.mem_relaxedFeasibleSet_iff, P.isRelaxedFeasible_iff_soc rep]

/-- Existential end-to-end SOCP reformulation of `P.relaxedFeasibleSet` whenever all subsystem
converters satisfy `P.IsSOCRepresentableConverter`. -/
theorem exists_soc_characterization_of_isSOCRepresentable (P : PowerNetworkOCP M J K nx nu)
    (hrep : ∀ m : Fin M, P.IsSOCRepresentableConverter m) :
    ∃ (r : Fin M → ℕ)
      (lift : ∀ m : Fin M, ((StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ) →ᵃ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (r m)))),
      ∀ w : Trajectory M J K nx nu,
        w ∈ P.relaxedFeasibleSet ↔
          P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧
            ∀ (k : Fin K) (m : Fin M),
              lift m (w.x k.castSucc, w.u k, w.y k m) ∈
                ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (r m))) := by
  classical
  let rep : ∀ m : Fin M, P.SOCConverterRep m := fun m ↦ (hrep m).some
  exact ⟨fun m ↦ (rep m).dim, fun m ↦ (rep m).lift, P.mem_relaxedFeasibleSet_iff_soc rep⟩

private def trajStageSliceLinearMap (k : Fin K) (m : Fin M) :
    Trajectory M J K nx nu →ₗ[ℝ] ((StateIdx nx → ℝ) × (InputIdx nu → ℝ) × ℝ) where
  toFun w := (w.x k.castSucc, w.u k, w.y k m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When all subsystem converters satisfy `P.IsSOCRepresentableConverter`, the relaxed feasible
set `P.relaxedFeasibleSet` is automatically convex by convexity of Lorentz cones and polyhedral
slices. -/
theorem convex_relaxedFeasibleSet_of_isSOCRepresentable (P : PowerNetworkOCP M J K nx nu)
    (hrep : ∀ m : Fin M, P.IsSOCRepresentableConverter m) :
    Convex ℝ P.relaxedFeasibleSet := by
  classical
  let rep : ∀ m : Fin M, P.SOCConverterRep m := fun m ↦ (hrep m).some
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [P.mem_relaxedFeasibleSet_iff_soc rep] at hw₁ hw₂ ⊢
  refine ⟨P.convex_omegaFeasibleSet hw₁.1 hw₂.1 ha hb hab, ?_, fun k m ↦ ?_⟩
  · rw [P.isNetworkFeasible_iff] at hw₁ hw₂ ⊢
    intro k; ext j
    have h₁j := congr_fun (hw₁.2.1 k) j
    have h₂j := congr_fun (hw₂.2.1 k) j
    simp only [Trajectory.add_x, Trajectory.smul_x, Trajectory.add_u, Trajectory.smul_u,
      Trajectory.add_y, Trajectory.smul_y, Trajectory.add_s, Trajectory.smul_s, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul] at h₁j h₂j ⊢
    calc a * (P.E *ᵥ w₁.x k.castSucc) j + b * (P.E *ᵥ w₂.x k.castSucc) j +
          (a * (P.F *ᵥ w₁.u k) j + b * (P.F *ᵥ w₂.u k) j) +
          (a * (P.G *ᵥ w₁.y k) j + b * (P.G *ᵥ w₂.y k) j) + (a * w₁.s k j + b * w₂.s k j)
        = a * ((P.E *ᵥ w₁.x k.castSucc) j + (P.F *ᵥ w₁.u k) j + (P.G *ᵥ w₁.y k) j + w₁.s k j) +
            b * ((P.E *ᵥ w₂.x k.castSucc) j + (P.F *ᵥ w₂.u k) j + (P.G *ᵥ w₂.y k) j +
              w₂.s k j) := by ring
      _ = P.v k j := by rw [h₁j, h₂j, ← add_mul, hab, one_mul]
  · let φ : Trajectory M J K nx nu →ᵃ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (rep m).dim)) :=
      ((rep m).lift).comp (trajStageSliceLinearMap k m).toAffineMap
    exact ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (rep m).dim))).convex.affine_preimage
      φ) (hw₁.2.2 k m) (hw₂.2.2 k m) ha hb hab

end SOCRepresentability
end PowerNetworkOCP

/-! ### 5. Hybrid Quadratic–Hyperbolic Eco-Driving Benchmark Instance -/

/-- Three-converter, two-node eco-driving benchmark `PowerNetworkOCP` over an arbitrary horizon
`K`, combining a linear converter (`quadPolyConverter 0 1 0`), a quadratic kinetic-loss converter
(`quadLossConverter 1`), and a positive-branch hyperbolic lethargy converter
(`hyperbolicConverter 0`). -/
noncomputable def ecoDrivingSOCOCP (K : ℕ) :
    PowerNetworkOCP 3 2 K (fun _ ↦ 1) (fun _ ↦ 1) where
  a := fun _ ↦ 0
  b := ![1, 1, 1]
  h := fun m _ um ym ↦ match m with
    | 0 => quadPolyConverter 0 1 0 (um 0) ym
    | 1 => quadLossConverter 1 (um 0) ym
    | 2 => hyperbolicConverter 0 (um 0) ym
  A := 1
  B := 0
  xInit := 0
  f := fun _ ↦ 0
  E := 0
  F := 0
  G := !![1, 1, 0; 0, 0, 1]
  v := fun _ ↦ ![5 / 2, 1]
  isDissipative := ![true, false]
  xLower := fun _ _ ↦ -1
  xUpper := fun _ _ ↦ 1
  uLower := fun _ _ ↦ 1 / 2
  uUpper := fun _ _ ↦ 2
/-- Definitional unfolding of the converter family of `ecoDrivingSOCOCP`. -/
theorem ecoDrivingSOCOCP_h_def (K : ℕ) (m : Fin 3) (xm um : Fin 1 → ℝ) (ym : ℝ) :
    (ecoDrivingSOCOCP K).h m xm um ym = match m with
      | 0 => quadPolyConverter 0 1 0 (um 0) ym
      | 1 => quadLossConverter 1 (um 0) ym
      | 2 => hyperbolicConverter 0 (um 0) ym := rfl
/-- Explicit `SOCConverterRep` bundle across all three converters of `ecoDrivingSOCOCP K`. -/
noncomputable def ecoDrivingSOCRep (K : ℕ) (m : Fin 3) :
    (ecoDrivingSOCOCP K).SOCConverterRep m :=
  match m with
  | 0 => PowerNetworkOCP.SOCConverterRep.ofQuadPolyConverter (ecoDrivingSOCOCP K) 0 0
      le_rfl 1 0 (fun _ _ _ ↦ rfl)
  | 1 => PowerNetworkOCP.SOCConverterRep.ofQuadLossConverter (ecoDrivingSOCOCP K) 1 0
      zero_lt_one (fun _ _ _ ↦ rfl)
  | 2 => PowerNetworkOCP.SOCConverterRep.ofHyperbolicConverter (ecoDrivingSOCOCP K) 2 0 0
      (fun _ ↦ by change (-0 : ℝ) < 1 / 2; norm_num) (fun _ _ _ ↦ rfl)
/-- Dimension projection for `ecoDrivingSOCRep`: all three planar SOC liftings have `dim = 2`. -/
@[simp, grind =] theorem ecoDrivingSOCRep_dim (K : ℕ) (m : Fin 3) :
    (ecoDrivingSOCRep K m).dim = 2 := by fin_cases m <;> rfl
/-- Every converter in `ecoDrivingSOCOCP K` satisfies `IsSOCRepresentableConverter`. -/
theorem ecoDrivingSOCOCP_isSOCRepresentable (K : ℕ) (m : Fin 3) :
    (ecoDrivingSOCOCP K).IsSOCRepresentableConverter m :=
  ⟨ecoDrivingSOCRep K m⟩

/-- `ecoDrivingSOCOCP K` satisfies the framework convexity requirement `ReqConvex`. -/
theorem ecoDrivingSOCOCP_reqConvex (K : ℕ) : (ecoDrivingSOCOCP K).ReqConvex := by
  rw [PowerNetworkOCP.reqConvex_iff]
  intro k m
  fin_cases m
  · exact PowerNetworkOCP.convexOn_subsysCyl_of_quadPolyConverter (ecoDrivingSOCOCP K) k 0 0
      le_rfl 1 0 (fun _ _ _ ↦ rfl)
  · exact PowerNetworkOCP.convexOn_subsysCyl_of_quadLossConverter (ecoDrivingSOCOCP K) k 1 0
      zero_lt_one (fun _ _ _ ↦ rfl)
  · exact PowerNetworkOCP.convexOn_subsysCyl_of_hyperbolicConverter (ecoDrivingSOCOCP K) k 2 0 0
      (by change (-0 : ℝ) < 1 / 2; norm_num) (fun _ _ _ ↦ rfl)

/-- `ecoDrivingSOCOCP K` satisfies strict output monotonicity `ReqStrictDecOutput`. -/
theorem ecoDrivingSOCOCP_reqStrictDecOutput (K : ℕ) : (ecoDrivingSOCOCP K).ReqStrictDecOutput := by
  rw [PowerNetworkOCP.reqStrictDecOutput_iff]
  intro k m xm um ym hbox
  fin_cases m
  · refine ⟨?_, deriv_quadPolyConverter_output_neg 0 1 0 (um 0) ym⟩
    exact differentiableAt_quadPolyConverter 0 1 0 (xm, um, ym)
  · refine ⟨?_, deriv_quadLossConverter_output_neg 1 (um 0) ym⟩
    exact differentiableAt_quadLossConverter 1 (xm, um, ym)
  · refine ⟨?_, deriv_hyperbolicConverter_output_neg 0 (um 0) ym⟩
    have hu : (1 / 2 : ℝ) ≤ um 0 :=
      (((ecoDrivingSOCOCP K).mem_subsysBox_iff k 2).mp hbox).2 0 |>.1
    exact differentiableAt_hyperbolicConverter 0 (by linarith)

/-- Concrete nonconvex-feasible (hence relaxed- and SOC-feasible) trajectory for
`ecoDrivingSOCOCP K`. -/
noncomputable def ecoDrivingSampleTraj (K : ℕ) : Trajectory 3 2 K (fun _ ↦ 1) (fun _ ↦ 1) where
  x := fun _ _ ↦ 0
  u := fun _ _ ↦ 1
  y := fun _ ↦ ![1, 3 / 2, 1]
  s := fun _ ↦ 0
/-- Definitional equality for `ecoDrivingSampleTraj`. -/
theorem ecoDrivingSampleTraj_def (K : ℕ) :
    ecoDrivingSampleTraj K = ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ ![1, 3 / 2, 1], fun _ ↦ 0⟩ := rfl
/-- Definitional formula for the outputs of `ecoDrivingSampleTraj`. -/
@[simp, grind =] theorem ecoDrivingSampleTraj_y (K : ℕ) (k : Fin K) (m : Fin 3) :
    (ecoDrivingSampleTraj K).y k m = ![1, 3 / 2, 1] m := rfl

/-- Non-vacuity witness: `ecoDrivingSampleTraj K` belongs to
`(ecoDrivingSOCOCP K).nonconvexFeasibleSet` (and therefore satisfies all polyhedral, network, and
Euclidean Lorentz cone constraints). -/
theorem ecoDrivingSampleTraj_mem_nonconvexFeasibleSet (K : ℕ) :
    ecoDrivingSampleTraj K ∈ (ecoDrivingSOCOCP K).nonconvexFeasibleSet := by
  rw [(ecoDrivingSOCOCP K).mem_nonconvexFeasibleSet_iff,
    (ecoDrivingSOCOCP K).isNonconvexFeasible_iff, (ecoDrivingSOCOCP K).isOmegaFeasible_iff,
    (ecoDrivingSOCOCP K).isDynamicsFeasible_iff, (ecoDrivingSOCOCP K).isBoxFeasible_iff,
    (ecoDrivingSOCOCP K).isSlackFeasible_iff, (ecoDrivingSOCOCP K).isNetworkFeasible_iff]
  refine ⟨⟨⟨rfl, fun k ↦ ?_⟩, ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩⟩,
    fun k ↦ ?_, fun k m ↦ ?_⟩
  · ext i; change (0 : ℝ) = _; simp [ecoDrivingSOCOCP, ecoDrivingSampleTraj]
  · change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; constructor <;> norm_num
  · change (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2; constructor <;> norm_num
  · ext j
    fin_cases j
    · simp [ecoDrivingSOCOCP, ecoDrivingSampleTraj]; norm_num
    · simp [ecoDrivingSOCOCP, ecoDrivingSampleTraj]
  · rw [(ecoDrivingSOCOCP K).evalConverter_apply]
    fin_cases m
    · change quadPolyConverter 0 1 0 1 1 = 0; simp
    · change quadLossConverter 1 1 (3 / 2) = 0; simp; norm_num
    · change hyperbolicConverter 0 1 1 = 0; simp

end Papers.arxiv_2405_00447
