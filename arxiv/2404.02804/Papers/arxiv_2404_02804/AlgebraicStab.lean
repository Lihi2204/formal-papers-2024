module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02804.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coercivity of Convection-Diffusion-Reaction Forms and SMUAS Stabilization Properties

This module establishes the analytical properties of Section 2 (`sec:algebraic_stab`) of
`arXiv:2404.02804`:

1. **Coercivity of the convection-diffusion-reaction bilinear form (`cdrBilinearForm_coercive`)**:
   via Gauss–Green integration by parts on `(σ_m, Q)`-conforming simplicial meshes with boundary
   partition `(Γ_D, Γ_N)`, under `c(x) - (1 / 2) div b(x) ≥ σ > 0` in `Ω` and `⟪b(x), n⟫ ≥ 0` on
   `Γ_N`, every `w ∈ W^{1,2}(Ω)` vanishing on `Γ_D` satisfies `‖w‖_a^2 ≤ a(w, w)`.
2. **SMUAS flux limiter bounds (`smuasLimiter_mem_Icc`)**: for any stiffness matrix `A`,
   artificial diffusion matrix `D`, and nodal vector `u`, the four-step SMUAS limiters satisfy
   `0 ≤ α_{ij} ≤ 1` for all `i, j`, with `α_{ij} = 1` when `u_i = u_j` or `i` is a Dirichlet
   node.
3. **Algebraic stabilization properties (`asStabCoeff_symm`, `asStabCoeff_nonpos_of_ne`,
   `sum_asStabCoeff_right`, `sum_asStabCoeff_left`, `asStabForm_eq_sum_diff`,
   `asStabForm_self_nonneg`, `energyNormSq_le_asNormSq`)**: symmetry, zero row/column sums,
   edge-difference decomposition, and positive semi-definiteness `0 ≤ b_h(u; v, v)`.

## Main declarations

* `Papers.«arxiv-2404.02804».vecDiv`: divergence `tr(Df(x))` of a vector field on `Euc[d]`.
* `Papers.«arxiv-2404.02804».convection_gauss_green_eq`,
  `Papers.«arxiv-2404.02804».energyNormSq_le_cdrBilinearForm`: coercivity bound `‖w‖_a^2 ≤ a(w, w)`.
* `Papers.«arxiv-2404.02804».smuasRPlus_mem_Icc`, `Papers.«arxiv-2404.02804».smuasRMinus_mem_Icc`,
  `Papers.«arxiv-2404.02804».smuasLimiter_mem_Icc`: unit-interval bounds `α_{ij} ∈ [0, 1]`.
* `Papers.«arxiv-2404.02804».asStabForm_eq_sum_diff`,
  `Papers.«arxiv-2404.02804».asStabForm_self_nonneg`,
  `Papers.«arxiv-2404.02804».energyNormSq_le_asNormSq`: stabilization properties and energy bound.

## Source correspondence

* `algebraic_stab.tex`
  (`\label{eq:cdr_cond}`, `\label{eq:as_stab}`, Steps 1–4):
  all declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open FiniteElement MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. SMUAS Limiter Unit-Interval Bounds -/

section SMUASBounds

variable {d N : ℕ}

/-- Non-negativity of `posPart t = max t 0`. -/
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := by
  rw [posPart_apply]
  exact le_max_right t 0

/-- Non-positivity of `negPart t = min t 0`. -/
theorem negPart_nonpos (t : ℝ) : negPart t ≤ 0 := by
  rw [negPart_apply]
  exact min_le_right t 0

/-- Non-negativity of `smuasSymmCoeff A i j = max{|a_{ij}|, a_{ji}}`. -/
theorem smuasSymmCoeff_nonneg (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ smuasSymmCoeff A i j := by
  rw [smuasSymmCoeff_def]
  exact (abs_nonneg (A i j)).trans (le_max_left _ _)

/-- Non-negativity of SMUAS Step 1 positive denominator `P_i^+`. -/
theorem smuasPPlus_nonneg (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    0 ≤ smuasPPlus A D uVal gradCell x i := by
  rw [smuasPPlus_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) ?_
  exact add_nonneg (posPart_nonneg _) (posPart_nonneg _)

/-- Non-positivity of SMUAS Step 1 negative denominator `P_i^-`. -/
theorem smuasPMinus_nonpos (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasPMinus A D uVal gradCell x i ≤ 0 := by
  rw [smuasPMinus_def]
  refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ?_
  exact add_nonpos (negPart_nonpos _) (negPart_nonpos _)

/-- Non-negativity of SMUAS Step 2 positive numerator `Q_i^+`. -/
theorem smuasQPlus_nonneg (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    0 ≤ smuasQPlus A uVal gradCell x i := by
  rw [smuasQPlus_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (smuasSymmCoeff_nonneg A i j) ?_
  exact add_nonneg (posPart_nonneg _) (posPart_nonneg _)

/-- Non-positivity of SMUAS Step 2 negative numerator `Q_i^-`. -/
theorem smuasQMinus_nonpos (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasQMinus A uVal gradCell x i ≤ 0 := by
  rw [smuasQMinus_def]
  refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (smuasSymmCoeff_nonneg A i j) ?_
  exact add_nonpos (negPart_nonpos _) (negPart_nonpos _)

/-- SMUAS Step 3 positive nodal limiter `R_i^+` lies in `[0, 1]`. -/
theorem smuasRPlus_mem_Icc (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    0 ≤ smuasRPlus A D isDirichlet uVal gradCell x i ∧
      smuasRPlus A D isDirichlet uVal gradCell x i ≤ 1 := by
  rw [smuasRPlus_def]
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · have hP : 0 ≤ smuasPPlus A D uVal gradCell x i := smuasPPlus_nonneg A D uVal gradCell x i
    have hQ : 0 ≤ smuasQPlus A uVal gradCell x i := smuasQPlus_nonneg A uVal gradCell x i
    exact ⟨le_min zero_le_one (div_nonneg hQ hP), min_le_left 1 _⟩

/-- SMUAS Step 3 negative nodal limiter `R_i^-` lies in `[0, 1]`. -/
theorem smuasRMinus_mem_Icc (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    0 ≤ smuasRMinus A D isDirichlet uVal gradCell x i ∧
      smuasRMinus A D isDirichlet uVal gradCell x i ≤ 1 := by
  rw [smuasRMinus_def]
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · have hP : smuasPMinus A D uVal gradCell x i ≤ 0 := smuasPMinus_nonpos A D uVal gradCell x i
    have hQ : smuasQMinus A uVal gradCell x i ≤ 0 := smuasQMinus_nonpos A uVal gradCell x i
    exact ⟨le_min zero_le_one (div_nonneg_of_nonpos hQ hP), min_le_left 1 _⟩

/-- SMUAS Step 4 flux limiter `α_{ij}` lies in `[0, 1]` for every pair `(i, j)`. -/
theorem smuasLimiter_mem_Icc (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d])
    (i j : Fin N) :
    0 ≤ smuasLimiter A D isDirichlet uVal gradCell x i j ∧
      smuasLimiter A D isDirichlet uVal gradCell x i j ≤ 1 := by
  rw [smuasLimiter_def]
  split_ifs with hlt heq
  · exact smuasRPlus_mem_Icc A D isDirichlet uVal gradCell x i
  · exact ⟨zero_le_one, le_rfl⟩
  · exact smuasRMinus_mem_Icc A D isDirichlet uVal gradCell x i

/-- SMUAS Step 4 assigns `α_{ij} = 1` when `u_i = u_j`. -/
theorem smuasLimiter_eq_one_of_eq (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d])
    {i j : Fin N} (heq : uVal i = uVal j) :
    smuasLimiter A D isDirichlet uVal gradCell x i j = 1 := by
  rw [smuasLimiter_def]
  split_ifs <;> first | rfl | linarith

end SMUASBounds

/-! ### 2. Algebraic Stabilization Form Structural Properties -/

section StabFormProperties

variable {d N : ℕ}

/-- Symmetry of `asStabCoeff`: `b_{ij}(u) = b_{ji}(u)`. -/
theorem asStabCoeff_symm (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) (i j : Fin N) :
    asStabCoeff A limiter u i j = asStabCoeff A limiter u j i := by
  simp only [asStabCoeff_def]
  exact algebraicStabCoeff_symm A (limiter u) i j

/-- Off-diagonal entries `b_{ij}(u)` (`i ≠ j`) are non-positive. -/
theorem asStabCoeff_nonpos_of_ne (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) {i j : Fin N} (hij : i ≠ j) :
    asStabCoeff A limiter u i j ≤ 0 := by
  simp only [asStabCoeff_def]
  exact algebraicStabCoeff_nonpos_of_ne A (limiter u) hij

/-- Zero row sum property `∑ j, b_{ij}(u) = 0`. -/
theorem sum_asStabCoeff_right (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) (i : Fin N) :
    ∑ j : Fin N, asStabCoeff A limiter u i j = 0 := by
  simp only [asStabCoeff_def]
  exact sum_algebraicStabCoeff_right A (limiter u) i

/-- Zero column sum property `∑ i, b_{ij}(u) = 0`. -/
theorem sum_asStabCoeff_left (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) (j : Fin N) :
    ∑ i : Fin N, asStabCoeff A limiter u i j = 0 := by
  simp only [asStabCoeff_def]
  exact sum_algebraicStabCoeff_left A (limiter u) j

/-- Nodal difference identity for `asStabForm`:
`b_h(u; v, w) = ∑_i ∑_{j ≠ i} b_{ij}(u) (v(x_j) - v(x_i)) w(x_i)`. -/
theorem asStabForm_eq_sum_diff (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v w : Euc[d] → ℝ) :
    asStabForm A limiter x u v w =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        asStabCoeff A limiter u i j * (v (x j) - v (x i)) * w (x i) := by
  simp only [asStabForm_def, asStabCoeff_def]
  simpa only [algebraicStabForm_apply, nodalEvalLM_apply] using
    algebraicStabForm_eq_sum_diff A (limiter u) (nodalEvalLM x) v w

/-- Symmetric edge-difference identity for `asStabForm`:
`b_h(u; v, w) = (1/2) ∑_i ∑_{j ≠ i} (-b_{ij}(u)) (v(x_j) - v(x_i)) (w(x_j) - w(x_i))`. -/
theorem asStabForm_eq_half_sum_diff (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v w : Euc[d] → ℝ) :
    asStabForm A limiter x u v w =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (-asStabCoeff A limiter u i j) * (v (x j) - v (x i)) * (w (x j) - w (x i)) := by
  simp only [asStabForm_def, asStabCoeff_def]
  simpa only [algebraicStabForm_apply, nodalEvalLM_apply] using
    algebraicStabForm_eq_half_sum_diff A (limiter u) (nodalEvalLM x) v w

/-- Symmetry of `asStabForm` in its second and third arguments: `b_h(u; v, w) = b_h(u; w, v)`. -/
theorem asStabForm_symm (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v w : Euc[d] → ℝ) :
    asStabForm A limiter x u v w = asStabForm A limiter x u w v := by
  simp only [asStabForm_def, asStabCoeff_def]
  simpa only [algebraicStabForm_apply, nodalEvalLM_apply] using
    algebraicStabForm_symm A (limiter u) (nodalEvalLM x) v w

/-- Positive semi-definiteness of `asStabForm`: `0 ≤ b_h(u; v, v)`. -/
theorem asStabForm_self_nonneg (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v : Euc[d] → ℝ) :
    0 ≤ asStabForm A limiter x u v v := by
  simp only [asStabForm_def, asStabCoeff_def]
  simpa only [algebraicStabForm_apply, nodalEvalLM_apply] using
    algebraicStabForm_self_nonneg A (limiter u) (nodalEvalLM x) v

/-- The energy norm squared is bounded by the algebraically stabilized norm squared:
`‖w‖_a^2 ≤ ‖w‖_{AS}^2`. -/
theorem energyNormSq_le_asNormSq (ε σ : ℝ) {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (wCont : Euc[d] → ℝ) :
    energyNormSq ε σ w ≤ asNormSq ε σ (asStabForm A limiter x) w wCont := by
  rw [asNormSq_def]
  linarith [asStabForm_self_nonneg A limiter x wCont wCont]

end StabFormProperties

/-! ### 3. Gauss–Green Integration by Parts and Coercivity of the CDR Form -/

section CDRCoercivity

variable {d : ℕ} [NeZero d]

/-- Divergence `tr(Df(x))` of a vector field `f : Euc[d] → Euc[d]`. -/
def vecDiv (f : Euc[d] → Euc[d]) (x : Euc[d]) : ℝ :=
  LinearMap.trace ℝ Euc[d] (fderiv ℝ f x : Euc[d] →ₗ[ℝ] Euc[d])

omit [NeZero d] in
/-- Definitional unfolding of `vecDiv`. -/
theorem vecDiv_def (f : Euc[d] → Euc[d]) (x : Euc[d]) :
    vecDiv f x = LinearMap.trace ℝ Euc[d] (fderiv ℝ f x : Euc[d] →ₗ[ℝ] Euc[d]) := by
  simp only [vecDiv]

omit [NeZero d] in
private lemma trace_eq_sum_coords (g : Euc[d] →ₗ[ℝ] Euc[d]) :
    LinearMap.trace ℝ Euc[d] g = ∑ c : Fin d, (g (EuclideanSpace.single c 1)).ofLp c := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis g,
    Matrix.trace]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

omit [NeZero d] in
private lemma continuous_trace_fderiv {f : Euc[d] → Euc[d]} (hf : ContDiff ℝ 1 f) :
    Continuous (fun x ↦ LinearMap.trace ℝ Euc[d] (fderiv ℝ f x : Euc[d] →ₗ[ℝ] Euc[d])) := by
  simp_rw [trace_eq_sum_coords]
  have hcoord : ∀ c : Fin d,
      Continuous (fun x ↦ (fderiv ℝ f x (EuclideanSpace.single c 1)).ofLp c) := fun c ↦
    (EuclideanSpace.proj c).continuous.comp
      ((ContinuousLinearMap.apply ℝ Euc[d] (EuclideanSpace.single c 1)).continuous.comp
        (hf.continuous_fderiv one_ne_zero))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hcoord a).add ih

omit [NeZero d] in
private lemma trace_fderiv_half_sq_smul {b : Euc[d] → Euc[d]} {wFun : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hw : ContDiff ℝ 1 wFun) (x : Euc[d]) :
    LinearMap.trace ℝ Euc[d]
        (fderiv ℝ (fun y ↦ ((1 / 2 : ℝ) * (wFun y) ^ 2) • b y) x : Euc[d] →ₗ[ℝ] Euc[d]) =
      ⟪b x, gradient wFun x⟫ * wFun x + (1 / 2 : ℝ) * vecDiv b x * (wFun x) ^ 2 := by
  have hb_diff : DifferentiableAt ℝ b x := (hb.differentiable one_ne_zero) x
  have hw_diff : DifferentiableAt ℝ wFun x := (hw.differentiable one_ne_zero) x
  have hsq : HasFDerivAt (fun y ↦ (wFun y) ^ 2) ((2 * wFun x) • fderiv ℝ wFun x) x := by
    convert hw_diff.hasFDerivAt.fun_mul hw_diff.hasFDerivAt using 1
    · funext y; exact pow_two _
    · ext z; simp [two_mul]; ring
  have hscal : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (wFun y) ^ 2)
      ((wFun x) • fderiv ℝ wFun x) x := by
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext z; simp; ring
  have hsmul : HasFDerivAt (fun y ↦ ((1 / 2 : ℝ) * (wFun y) ^ 2) • b y)
      (((1 / 2 : ℝ) * (wFun x) ^ 2) • fderiv ℝ b x +
        ((wFun x) • fderiv ℝ wFun x).smulRight (b x)) x :=
    hscal.smul hb_diff.hasFDerivAt
  rw [hsmul.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul]
  have hrank1 : LinearMap.trace ℝ Euc[d]
      (((wFun x) • fderiv ℝ wFun x).smulRight (b x) : Euc[d] →ₗ[ℝ] Euc[d]) =
      ⟪b x, gradient wFun x⟫ * wFun x := by
    rw [trace_eq_sum_coords]
    have hsum_b : ∑ c : Fin d, (b x).ofLp c • EuclideanSpace.single c (1 : ℝ) = b x := by
      simpa [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (b x)
    calc ∑ c : Fin d,
          ((((wFun x) • fderiv ℝ wFun x).smulRight (b x) : Euc[d] →ₗ[ℝ] Euc[d])
            (EuclideanSpace.single c 1)).ofLp c
        = ∑ c : Fin d, wFun x * ⟪gradient wFun x, (b x).ofLp c • EuclideanSpace.single c 1⟫ := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
            smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
            ← inner_gradient_left, real_inner_smul_right]
          ring
      _ = wFun x * ⟪gradient wFun x, ∑ c : Fin d, (b x).ofLp c • EuclideanSpace.single c 1⟫ := by
          rw [← Finset.mul_sum, inner_sum]
      _ = ⟪b x, gradient wFun x⟫ * wFun x := by
          rw [hsum_b, real_inner_comm]
          ring
  rw [hrank1, vecDiv]
  ring

/-- Global Gauss–Green identity for the convective term on a conforming simplicial mesh with
boundary partition `(Γ_D, Γ_N)`:
`∫_Ω ⟪b, ∇w⟫ w + (1/2) ∫_Ω (div b) w^2 = (1/2) ∑_{Γ_D ∪ Γ_N} ∫_F ⟪b, n⟫ w^2`. -/
theorem convection_gauss_green_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {b : Euc[d] → Euc[d]} {wFun : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hw : ContDiff ℝ 1 wFun) :
    (∫ x in Ω, ⟪b x, gradient wFun x⟫ * wFun x) +
      (1 / 2 : ℝ) * (∫ x in Ω, vecDiv b x * (wFun x) ^ 2) =
      (1 / 2 : ℝ) * (∑ p ∈ Γ_D, ∫ x in simplexFace p.1 p.2,
        ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1]) +
      (1 / 2 : ℝ) * (∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2,
        ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1]) := by
  let Φ : Euc[d] → Euc[d] := fun x ↦ ((1 / 2 : ℝ) * (wFun x) ^ 2) • b x
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    (contDiff_const.mul (hw.pow 2)).smul hb
  have hint_tr : IntegrableOn (fun x ↦ LinearMap.trace ℝ Euc[d]
      (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d])) Ω volume :=
    ((continuous_trace_fderiv hΦ_c1).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint1 : IntegrableOn (fun x ↦ ⟪b x, gradient wFun x⟫ * wFun x) Ω volume := by
    have hcont : Continuous (fun x ↦ ⟪b x, gradient wFun x⟫ * wFun x) := by
      have hg : Continuous (gradient wFun) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          (hw.continuous_fderiv one_ne_zero)
      exact (hb.continuous.inner hg).mul hw.continuous
    exact (hcont.continuousOn.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ vecDiv b x * (wFun x) ^ 2) Ω volume := by
    have hcont : Continuous (fun x ↦ vecDiv b x * (wFun x) ^ 2) :=
      (continuous_trace_fderiv hb).mul (hw.continuous.pow 2)
    exact (hcont.continuousOn.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
  have hsum_eq :
      (∫ x in Ω, ⟪b x, gradient wFun x⟫ * wFun x) +
        (1 / 2 : ℝ) * (∫ x in Ω, vecDiv b x * (wFun x) ^ 2) =
      ∫ x in Ω, LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) := by
    rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Φ]
    rw [← mul_assoc]
    exact (trace_fderiv_half_sq_smul hb hw x).symm
  rw [hsum_eq, hmesh.setIntegral_eq_sum_closedInterior hint_tr]
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior, LinearMap.trace ℝ Euc[d]
        (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) =
      (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
        ⟪b x, simplexOutwardNormal T i⟫ * (wFun x) ^ 2 ∂μHE[d - 1] := by
    intro T _
    rw [setIntegral_simplex_closedInterior_trace_fderiv T hΦ_c1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T i) fun x _ ↦ ?_
    dsimp only [Φ]
    rw [real_inner_smul_left]
    ring
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum,
    sum_mesh_facets_eq_boundary_add_interior Ω mesh (fun p ↦ ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1])]
  have hF_cont : ContinuousOn Φ (closure Ω) := hΦ_c1.continuous.continuousOn
  have hint_zero : ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] = 0 := by
    have h0 := hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont
    have h2 : ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
        ⟪Φ x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] =
        (1 / 2 : ℝ) * ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
          ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
      dsimp only [Φ]
      rw [real_inner_smul_left]
      ring
    linarith
  rw [hint_zero, add_zero, hpart.sum_boundary_eq_dirichlet_add_neumann, mul_add]

/-- **Coercivity of the convection-diffusion-reaction bilinear form** (`eq:cdr_cond`):
under `c(x) - (1 / 2) div b(x) ≥ σ > 0` in `Ω`, `⟪b(x), n⟫ ≥ 0` on `Γ_N`, and `w|_{Γ_D} = 0`,
we have `‖w‖_a^2 ≤ a(w, w)`. -/
theorem energyNormSq_le_cdrBilinearForm {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ : ℝ} {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hc : Continuous c)
    (hcond : ∀ x ∈ Ω, σ ≤ c x - (1 / 2 : ℝ) * vecDiv b x)
    (houtflow : ∀ p ∈ Γ_N, ∀ x ∈ simplexFace p.1 p.2,
      0 ≤ ⟪b x, simplexOutwardNormal p.1 p.2⟫)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} {wFun : Euc[d] → ℝ}
    (hw_c1 : ContDiff ℝ 1 wFun)
    (hw_val : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] wFun)
    (hw_grad : (TauCeti.W1p.gradient w : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient wFun)
    (hw_dir : ∀ p ∈ Γ_D, ∀ x ∈ simplexFace p.1 p.2, wFun x = 0) :
    energyNormSq ε σ w ≤ cdrBilinearForm ε b c w w := by
  have hgg := convection_gauss_green_eq hmesh hpart hb hw_c1
  have hD0 : ∑ p ∈ Γ_D, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) (g := 0) fun x hx ↦ by
        simp [hw_dir p hp x hx]]
      simp
  have hN0 : 0 ≤ ∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun p hp ↦ setIntegral_nonneg (measurableSet_simplexFace p.1 p.2)
      fun x hx ↦ mul_nonneg (houtflow p hp x hx) (sq_nonneg _)
  have hconv_ge : -(1 / 2 : ℝ) * (∫ x in Ω, vecDiv b x * (wFun x) ^ 2) ≤
      ∫ x in Ω, ⟪b x, gradient wFun x⟫ * wFun x := by
    linarith
  have hae_conv : (fun x ↦ ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x)
      =ᵐ[volume.restrict Ω] fun x ↦ ⟪b x, gradient wFun x⟫ * wFun x := by
    filter_upwards [hw_val, hw_grad] with x hxv hxg
    rw [hxv, hxg]
  have hae_reac : (fun x ↦ c x * TauCeti.W1p.value w x * TauCeti.W1p.value w x)
      =ᵐ[volume.restrict Ω] fun x ↦ c x * (wFun x) ^ 2 := by
    filter_upwards [hw_val] with x hxv
    rw [hxv]; ring
  have hgrad_norm : ‖TauCeti.W1p.gradient w‖ ^ 2 =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  have hval_norm : ‖TauCeti.W1p.value w‖ ^ 2 = ∫ x in Ω, (wFun x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw_val] with x hxv
    rw [hxv, RCLike.inner_apply, conj_trivial]; ring
  have hint_lhs : IntegrableOn (fun x ↦ σ * (wFun x) ^ 2) Ω volume :=
    ((continuous_const.mul (hw_c1.continuous.pow 2)).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_div : IntegrableOn (fun x ↦ vecDiv b x * (wFun x) ^ 2) Ω volume :=
    (((continuous_trace_fderiv hb).mul (hw_c1.continuous.pow 2)).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_c : IntegrableOn (fun x ↦ c x * (wFun x) ^ 2) Ω volume :=
    ((hc.mul (hw_c1.continuous.pow 2)).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_rhs : IntegrableOn
      (fun x ↦ c x * (wFun x) ^ 2 - (1 / 2 : ℝ) * (vecDiv b x * (wFun x) ^ 2)) Ω volume :=
    hint_c.sub (hint_div.const_mul _)
  have hmono : σ * ∫ x in Ω, (wFun x) ^ 2 ≤
      (∫ x in Ω, c x * (wFun x) ^ 2) - (1 / 2 : ℝ) * ∫ x in Ω, vecDiv b x * (wFun x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint_c (hint_div.const_mul _)]
    refine setIntegral_mono_on hint_lhs hint_rhs hmesh.isOpen.measurableSet fun x hx ↦ ?_
    have hpt : (c x - (1 / 2 : ℝ) * vecDiv b x) * (wFun x) ^ 2 =
        c x * (wFun x) ^ 2 - (1 / 2 : ℝ) * (vecDiv b x * (wFun x) ^ 2) := by ring
    rw [← hpt]
    exact mul_le_mul_of_nonneg_right (hcond x hx) (sq_nonneg _)
  rw [energyNormSq_def, cdrBilinearForm_def, hgrad_norm, hval_norm]
  change ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫) +
      σ * (∫ x in Ω, (wFun x) ^ 2) ≤
    ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫) +
      (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x) +
      ∫ x in Ω, c x * TauCeti.W1p.value w x * TauCeti.W1p.value w x
  rw [integral_congr_ae hae_conv, integral_congr_ae hae_reac]
  linarith

/-- Piecewise-`C^1` Gauss–Green identity for the convective term on a conforming simplicial mesh:
extends `convection_gauss_green_eq` to continuous `wFun ∈ C^0(\overline{Ω})` represented on each
simplex `T ∈ mesh` by a `C^1` function `wCell hT` (covering `u - u_h` and `v_h ∈ V_{h,1}`). -/
theorem convection_gauss_green_piecewise_c1_eq
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {b : Euc[d] → Euc[d]} (hb : ContDiff ℝ 1 b)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} {wFun : Euc[d] → ℝ}
    (hw_cont : ContinuousOn wFun (closure Ω))
    (hw_val : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] wFun)
    (wCell : ∀ {T : MeshSimplex[d]}, T ∈ mesh → Euc[d] → ℝ)
    (hwCell_c1 : ∀ {T} (hT : T ∈ mesh), ContDiff ℝ 1 (wCell hT))
    (hwCell_eq : ∀ {T} (hT : T ∈ mesh), EqOn wFun (wCell hT) T.closedInterior)
    (hwCell_grad : ∀ {T} (hT : T ∈ mesh),
      (TauCeti.W1p.gradient w : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
        gradient (wCell hT)) :
    (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x) +
      (1 / 2 : ℝ) * (∫ x in Ω, vecDiv b x * (wFun x) ^ 2) =
      (1 / 2 : ℝ) * (∑ p ∈ Γ_D, ∫ x in simplexFace p.1 p.2,
        ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1]) +
      (1 / 2 : ℝ) * (∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2,
        ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1]) := by
  have hb_top :=
    TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume hmesh.isBounded
      hb.continuous.continuousOn
  have hgw := Lp.memLp (TauCeti.W1p.gradient w)
  have hvw := Lp.memLp (TauCeti.W1p.value w)
  have hbg : MemLp (fun x ↦ ⟪b x, TauCeti.W1p.gradient w x⟫) 2 (volume.restrict Ω) :=
    (hb_top.norm.mul hgw.norm).mono'
      (hb_top.aestronglyMeasurable.inner hgw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        have hle : ‖⟪b x, TauCeti.W1p.gradient w x⟫‖ ≤
            ‖b x‖ * ‖TauCeti.W1p.gradient w x‖ := norm_inner_le_norm _ _
        simpa [Real.norm_eq_abs, abs_mul] using hle)
  have hint1 : IntegrableOn
      (fun x ↦ ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x) Ω volume :=
    hbg.integrable_mul hvw
  have hint2 : IntegrableOn (fun x ↦ vecDiv b x * (wFun x) ^ 2) Ω volume :=
    (((continuous_trace_fderiv hb).continuousOn.mul (hw_cont.pow 2)).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  rw [hmesh.setIntegral_eq_sum_closedInterior hint1,
    hmesh.setIntegral_eq_sum_closedInterior hint2, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcell : ∀ T : {S // S ∈ mesh},
      (∫ x in T.1.closedInterior, ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x) +
        (1 / 2 : ℝ) * (∫ x in T.1.closedInterior, vecDiv b x * (wFun x) ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪b x, simplexOutwardNormal T.1 i⟫ * (wFun x) ^ 2 ∂μHE[d - 1] := by
    intro T
    let ΦT : Euc[d] → Euc[d] := fun x ↦ ((1 / 2 : ℝ) * (wCell T.2 x) ^ 2) • b x
    have hΦT_c1 : ContDiff ℝ 1 ΦT :=
      (contDiff_const.mul ((hwCell_c1 T.2).pow 2)).smul hb
    have hval_T : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict T.1.closedInterior]
        wCell T.2 := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      have hsub := Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset T.2)
      filter_upwards [ae_mono hsub hw_val,
        (ae_restrict_iff' isOpen_interior.measurableSet).mpr
          (Filter.Eventually.of_forall fun x hx ↦
            hwCell_eq T.2 (interior_subset hx))] with x h1 h2
      exact h1.trans h2
    have hae1 :
        (fun x ↦ ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x)
          =ᵐ[volume.restrict T.1.closedInterior]
        fun x ↦ ⟪b x, gradient (wCell T.2) x⟫ * wCell T.2 x := by
      filter_upwards [hwCell_grad T.2, hval_T] with x h1 h2; rw [h1, h2]
    have hae2 :
        (fun x ↦ vecDiv b x * (wFun x) ^ 2) =ᵐ[volume.restrict T.1.closedInterior]
        fun x ↦ vecDiv b x * (wCell T.2 x) ^ 2 := by
      refine (ae_restrict_iff' (isClosed_closedInterior T.1).measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [hwCell_eq T.2 hx]
    have hi1 : IntegrableOn (fun x ↦ ⟪b x, gradient (wCell T.2) x⟫ * wCell T.2 x)
        T.1.closedInterior volume := by
      have hg : Continuous (gradient (wCell T.2)) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          ((hwCell_c1 T.2).continuous_fderiv one_ne_zero)
      exact (((hb.continuous.inner hg).mul (hwCell_c1 T.2).continuous).continuousOn.mono
        (hmesh.closedInterior_subset_closure T.2)).integrableOn_compact
        (isCompact_closedInterior T.1)
    have hi2 : IntegrableOn (fun x ↦ vecDiv b x * (wCell T.2 x) ^ 2)
        T.1.closedInterior volume :=
      ((((continuous_trace_fderiv hb).mul ((hwCell_c1 T.2).continuous.pow 2)).continuousOn.mono
        (hmesh.closedInterior_subset_closure T.2))).integrableOn_compact
        (isCompact_closedInterior T.1)
    rw [integral_congr_ae hae1, integral_congr_ae hae2, ← integral_const_mul,
      ← integral_add hi1 (hi2.const_mul _)]
    have htr_eq :
        (∫ x in T.1.closedInterior,
          (⟪b x, gradient (wCell T.2) x⟫ * wCell T.2 x +
            (1 / 2 : ℝ) * (vecDiv b x * (wCell T.2 x) ^ 2))) =
        ∫ x in T.1.closedInterior, LinearMap.trace ℝ Euc[d]
          (fderiv ℝ ΦT x : Euc[d] →ₗ[ℝ] Euc[d]) := by
      refine setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_
      dsimp only [ΦT]
      rw [← mul_assoc]
      exact (trace_fderiv_half_sq_smul hb (hwCell_c1 T.2) x).symm
    rw [htr_eq, setIntegral_simplex_closedInterior_trace_fderiv T.1 hΦT_c1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T.1 i) fun x hx ↦ ?_
    dsimp only [ΦT]
    rw [real_inner_smul_left, hwCell_eq T.2 hx.1]
    ring
  rw [← Finset.sum_attach mesh, Finset.sum_congr rfl fun T _ ↦ hcell T,
    Finset.sum_attach mesh fun T ↦ (1 / 2 : ℝ) * ∑ i : Fin (d + 1),
      ∫ x in simplexFace T i, ⟪b x, simplexOutwardNormal T i⟫ * (wFun x) ^ 2 ∂μHE[d - 1],
    ← Finset.mul_sum,
    sum_mesh_facets_eq_boundary_add_interior Ω mesh (fun p ↦ ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1])]
  let Φ : Euc[d] → Euc[d] := fun x ↦ ((1 / 2 : ℝ) * (wFun x) ^ 2) • b x
  have hF_cont : ContinuousOn Φ (closure Ω) :=
    (continuousOn_const.mul (hw_cont.pow 2)).smul hb.continuous.continuousOn
  have hint_zero : ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] = 0 := by
    have h0 := hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont
    have h2 : ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
        ⟪Φ x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] =
        (1 / 2 : ℝ) * ∑ p ∈ interiorMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2,
          ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
      dsimp only [Φ]
      rw [real_inner_smul_left]
      ring
    linarith
  rw [hint_zero, add_zero, hpart.sum_boundary_eq_dirichlet_add_neumann, mul_add]

/-- **Piecewise-`C^1` coercivity of the convection-diffusion-reaction bilinear form**
(`eq:cdr_cond`): under `c(x) - (1 / 2) div b(x) ≥ σ > 0` in `Ω`, `⟪b(x), n⟫ ≥ 0` on `Γ_N`, and
`w|_{Γ_D} = 0` for any piecewise-`C^1` function `wFun ∈ C^0(\overline{Ω})` (including `u - u_h`
and `v_h ∈ V_{h,1}`), we have `‖w‖_a^2 ≤ a(w, w)`. -/
theorem energyNormSq_le_cdrBilinearForm_piecewise_c1
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ : ℝ} {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hc : Continuous c)
    (hcond : ∀ x ∈ Ω, σ ≤ c x - (1 / 2 : ℝ) * vecDiv b x)
    (houtflow : ∀ p ∈ Γ_N, ∀ x ∈ simplexFace p.1 p.2,
      0 ≤ ⟪b x, simplexOutwardNormal p.1 p.2⟫)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} {wFun : Euc[d] → ℝ}
    (hw_cont : ContinuousOn wFun (closure Ω))
    (hw_val : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] wFun)
    (hw_dir : ∀ p ∈ Γ_D, ∀ x ∈ simplexFace p.1 p.2, wFun x = 0)
    (wCell : ∀ {T : MeshSimplex[d]}, T ∈ mesh → Euc[d] → ℝ)
    (hwCell_c1 : ∀ {T} (hT : T ∈ mesh), ContDiff ℝ 1 (wCell hT))
    (hwCell_eq : ∀ {T} (hT : T ∈ mesh), EqOn wFun (wCell hT) T.closedInterior)
    (hwCell_grad : ∀ {T} (hT : T ∈ mesh),
      (TauCeti.W1p.gradient w : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
        gradient (wCell hT)) :
    energyNormSq ε σ w ≤ cdrBilinearForm ε b c w w := by
  have hgg := convection_gauss_green_piecewise_c1_eq hmesh hpart hb hw_cont hw_val
    wCell hwCell_c1 hwCell_eq hwCell_grad
  have hD0 : ∑ p ∈ Γ_D, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) (g := 0) fun x hx ↦ by
        simp [hw_dir p hp x hx]]
      simp
  have hN0 : 0 ≤ ∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2,
      ⟪b x, simplexOutwardNormal p.1 p.2⟫ * (wFun x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun p hp ↦ setIntegral_nonneg (measurableSet_simplexFace p.1 p.2)
      fun x hx ↦ mul_nonneg (houtflow p hp x hx) (sq_nonneg _)
  have hconv_ge : -(1 / 2 : ℝ) * (∫ x in Ω, vecDiv b x * (wFun x) ^ 2) ≤
      ∫ x in Ω, ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x := by
    linarith
  have hae_reac : (fun x ↦ c x * TauCeti.W1p.value w x * TauCeti.W1p.value w x)
      =ᵐ[volume.restrict Ω] fun x ↦ c x * (wFun x) ^ 2 := by
    filter_upwards [hw_val] with x hxv
    rw [hxv]; ring
  have hgrad_norm : ‖TauCeti.W1p.gradient w‖ ^ 2 =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  have hval_norm : ‖TauCeti.W1p.value w‖ ^ 2 = ∫ x in Ω, (wFun x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw_val] with x hxv
    rw [hxv, RCLike.inner_apply, conj_trivial]; ring
  have hint_lhs : IntegrableOn (fun x ↦ σ * (wFun x) ^ 2) Ω volume :=
    ((continuousOn_const.mul (hw_cont.pow 2)).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_div : IntegrableOn (fun x ↦ vecDiv b x * (wFun x) ^ 2) Ω volume :=
    (((continuous_trace_fderiv hb).continuousOn.mul (hw_cont.pow 2)).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_c : IntegrableOn (fun x ↦ c x * (wFun x) ^ 2) Ω volume :=
    ((hc.continuousOn.mul (hw_cont.pow 2)).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_rhs : IntegrableOn
      (fun x ↦ c x * (wFun x) ^ 2 - (1 / 2 : ℝ) * (vecDiv b x * (wFun x) ^ 2)) Ω volume :=
    hint_c.sub (hint_div.const_mul _)
  have hmono : σ * ∫ x in Ω, (wFun x) ^ 2 ≤
      (∫ x in Ω, c x * (wFun x) ^ 2) - (1 / 2 : ℝ) * ∫ x in Ω, vecDiv b x * (wFun x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint_c (hint_div.const_mul _)]
    refine setIntegral_mono_on hint_lhs hint_rhs hmesh.isOpen.measurableSet fun x hx ↦ ?_
    have hpt : (c x - (1 / 2 : ℝ) * vecDiv b x) * (wFun x) ^ 2 =
        c x * (wFun x) ^ 2 - (1 / 2 : ℝ) * (vecDiv b x * (wFun x) ^ 2) := by ring
    rw [← hpt]
    exact mul_le_mul_of_nonneg_right (hcond x hx) (sq_nonneg _)
  rw [energyNormSq_def, cdrBilinearForm_def, hgrad_norm, hval_norm]
  change ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫) +
      σ * (∫ x in Ω, (wFun x) ^ 2) ≤
    ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫) +
      (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient w x⟫ * TauCeti.W1p.value w x) +
      ∫ x in Ω, c x * TauCeti.W1p.value w x * TauCeti.W1p.value w x
  rw [integral_congr_ae hae_reac]
  linarith

end CDRCoercivity

end Papers.arxiv_2404_02804

end
