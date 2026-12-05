/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Complex.WienerDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2401_17520.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Polynomial.Basic
import Papers.arxiv_2401_17520.UpperBound

/-!
# Operator Theory Applications and the Gluskin–Meyer–Pajor Functional

Endows the finite-Blaschke model space $K_B \subset H^2(\mathbb{T})$ with the Wiener-dual
$\ell^\infty_A$ norm $\|f\|_{\ell^\infty_A} = \sup_{k \ge 0} \|\widehat{f}(k)\|$, analyzes the
compressed backward shift $S = S^*|_{K_B}$ on $(K_B, \|\cdot\|_{\ell^\infty_A})$, establishes the
sharp determinant formula and an explicit counterexample to the unconjugated determinant formula,
and proves polynomial lower bounds of order $n^{1/N}$ for both
$\|\det S\| \cdot \|S^{-1}\|_{\ell^\infty_A \to \ell^\infty_A}$ and the Gluskin–Meyer–Pajor
functional $\Phi(\mu_1, \dots, \mu_1, \dots, \mu_m, \dots, \mu_m)$.

## Main declarations

* `Papers.arxiv_2401_17520.ModelSpaceLinftyA`, `Papers.arxiv_2401_17520.toLinftyA`,
  `Papers.arxiv_2401_17520.ofLinftyA`: the Banach space $(K_B, \|\cdot\|_{\ell^\infty_A})$ and
  its linear equivalence with `TauCeti.modelSpace`.
* `Papers.arxiv_2401_17520.modelBackwardShiftLinftyA`,
  `Papers.arxiv_2401_17520.norm_modelBackwardShiftLinftyA_le_one`,
  `Papers.arxiv_2401_17520.norm_modelBackwardShiftLinftyA_eq_one`,
  `Papers.arxiv_2401_17520.modelBackwardShiftLinftyAEquiv`,
  `Papers.arxiv_2401_17520.det_modelBackwardShiftLinftyA`,
  `Papers.arxiv_2401_17520.norm_det_modelBackwardShiftLinftyA`: the compressed backward shift on
  $(K_B, \|\cdot\|_{\ell^\infty_A})$, its operator norm, invertibility, and determinant.
* `Papers.arxiv_2401_17520.not_det_modelBackwardShift_eq_prod_at_I_div_two`: explicit disproof of
  the unconjugated determinant identity at $\mu = (\mathrm{i}/2)$, $n = 1$.
* `Papers.arxiv_2401_17520.modelSpaceTestVector`,
  `Papers.arxiv_2401_17520.diskFunction_inv_modelSpaceTestVector_zero`,
  `Papers.arxiv_2401_17520.norm_det_mul_opNorm_inv_lower_bound`: construction of the test vector
  $e_{nm}$, evaluation of $(S^{-1} e_{nm})(0)$, and the lower bound
  $\|\det S\| \cdot \|S^{-1}\|_{\ell^\infty_A \to \ell^\infty_A} \gtrsim n^{1/N}$.
* `Papers.arxiv_2401_17520.gmpPhi`,
  `Papers.arxiv_2401_17520.gmpPhi_repeatTuple_eq_sInf_mul_blaschke`,
  `Papers.arxiv_2401_17520.remark9_gmpPhi_ge_inv_sub`,
  `Papers.arxiv_2401_17520.gmpPhi_repeatTuple_lower_bound`,
  `Papers.arxiv_2401_17520.theorem_three_operator_theory`: the Gluskin–Meyer–Pajor functional
  $\Phi$, its Blaschke-ideal reformulation, its duality lower bound via
  $\|\widehat{B^n}\|_{\ell^\infty}^{-1}$, and the combined operator-theoretic theorem.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (lines 408–410, 507, 517–538; eq. (3.2), Theorem 3):
  `ModelSpaceLinftyA`, `modelBackwardShiftLinftyA`, `norm_modelBackwardShiftLinftyA_le_one`,
  `norm_modelBackwardShiftLinftyA_eq_one`, `det_modelBackwardShiftLinftyA`,
  `norm_det_modelBackwardShiftLinftyA`, `gmpPhi`, `theorem_three_operator_theory`.
- Section 6 (lines 1373–1472; eqs. (6.1), (6.3), (6.4)):
  `modelSpaceTestVector`, `diskFunction_inv_modelSpaceTestVector_zero`,
  `norm_det_mul_opNorm_inv_lower_bound`.
- Section 6 (lines 1491–1561; Remark 9, eq. (6.5)):
  `gmpPhi_repeatTuple_eq_sInf_mul_blaschke`, `remark9_gmpPhi_ge_inv_sub`,
  `gmpPhi_repeatTuple_lower_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Polynomial Real

namespace Papers.arxiv_2401_17520

/-! ### Section 1: The Banach Space $(K_B, \|\cdot\|_{\ell^\infty_A})$ and Backward Shift $S$ -/

/-- The finite-Blaschke model space $K_B$ endowed with the Wiener-dual $\ell^\infty_A$ norm
$\|f\|_{\ell^\infty_A} = \sup_{k \in \mathbb{N}} \|\widehat{f}(k)\|$. -/
@[ext]
structure ModelSpaceLinftyA {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) where
  /-- The underlying element of the Hardy model space `TauCeti.modelSpace σ hσ`. -/
  val : TauCeti.modelSpace σ hσ

namespace ModelSpaceLinftyA

variable {q : ℕ} {σ : Fin q → ℂ} {hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1}

/-- Additive commutative group structure on `ModelSpaceLinftyA σ hσ`, transported from
`TauCeti.modelSpace σ hσ`. -/
instance instAddCommGroup : AddCommGroup (ModelSpaceLinftyA σ hσ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := ModelSpaceLinftyA.ext (add_assoc x.val y.val z.val)
  zero_add x := ModelSpaceLinftyA.ext (zero_add x.val)
  add_zero x := ModelSpaceLinftyA.ext (add_zero x.val)
  nsmul_zero x := ModelSpaceLinftyA.ext (zero_nsmul x.val)
  nsmul_succ n x := ModelSpaceLinftyA.ext (succ_nsmul x.val n)
  zsmul_zero' x := ModelSpaceLinftyA.ext (zero_zsmul x.val)
  zsmul_succ' n x := ModelSpaceLinftyA.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ModelSpaceLinftyA.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ModelSpaceLinftyA.ext (neg_add_cancel x.val)
  add_comm x y := ModelSpaceLinftyA.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ModelSpaceLinftyA.ext (sub_eq_add_neg x.val y.val)

/-- Complex vector space structure on `ModelSpaceLinftyA σ hσ`. -/
instance instModule : Module ℂ (ModelSpaceLinftyA σ hσ) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ModelSpaceLinftyA.ext (one_smul ℂ x.val)
  mul_smul c d x := ModelSpaceLinftyA.ext (mul_smul c d x.val)
  smul_zero c := ModelSpaceLinftyA.ext (smul_zero c)
  smul_add c x y := ModelSpaceLinftyA.ext (smul_add c x.val y.val)
  add_smul c d x := ModelSpaceLinftyA.ext (add_smul c d x.val)
  zero_smul x := ModelSpaceLinftyA.ext (zero_smul ℂ x.val)

@[simp] theorem zero_val : (0 : ModelSpaceLinftyA σ hσ).val = 0 := (rfl)
@[simp] theorem add_val (x y : ModelSpaceLinftyA σ hσ) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem neg_val (x : ModelSpaceLinftyA σ hσ) : (-x).val = -x.val := (rfl)
@[simp] theorem sub_val (x y : ModelSpaceLinftyA σ hσ) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem smul_val (c : ℂ) (x : ModelSpaceLinftyA σ hσ) : (c • x).val = c • x.val := (rfl)

/-- The $\ell^\infty_A$ norm $\|x\| = \sup_{k \in \mathbb{N}} \|\widehat{x}(k)\|$ on
`ModelSpaceLinftyA σ hσ`. -/
instance instNorm : Norm (ModelSpaceLinftyA σ hσ) where
  norm x := ⨆ k : ℕ, ‖TauCeti.hardyBasis.repr (x.val : TauCeti.HardySpace) k‖

/-- Definitional unfolding of the $\ell^\infty_A$ norm on `ModelSpaceLinftyA σ hσ`. -/
theorem norm_def (x : ModelSpaceLinftyA σ hσ) :
    ‖x‖ = ⨆ k : ℕ, ‖TauCeti.hardyBasis.repr (x.val : TauCeti.HardySpace) k‖ := (rfl)

private lemma bddAbove_norm_hardyBasis_repr (f : TauCeti.HardySpace) :
    BddAbove (Set.range fun k : ℕ ↦ ‖TauCeti.hardyBasis.repr f k‖) :=
  ⟨‖f‖, by
    rintro _ ⟨k, rfl⟩; dsimp only; rw [TauCeti.hardyBasis_repr]; exact f.norm_fourierCoeff_le k⟩

/-- Each Fourier coefficient modulus of `x : ModelSpaceLinftyA σ hσ` is bounded by `‖x‖`. -/
theorem norm_hardyBasis_repr_le (x : ModelSpaceLinftyA σ hσ) (k : ℕ) :
    ‖TauCeti.hardyBasis.repr (x.val : TauCeti.HardySpace) k‖ ≤ ‖x‖ :=
  le_ciSup (bddAbove_norm_hardyBasis_repr (x.val : TauCeti.HardySpace)) k

/-- Core normed space axioms for the $\ell^\infty_A$ norm on `ModelSpaceLinftyA σ hσ`. -/
theorem normed_space_core (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    NormedSpace.Core ℂ (ModelSpaceLinftyA σ hσ) where
  norm_nonneg _ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  norm_smul c x := by
    simp only [norm_def, smul_val, SetLike.val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, norm_mul, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  norm_triangle x y := by
    rw [norm_def]
    refine ciSup_le fun k ↦ ?_
    rw [add_val, Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_hardyBasis_repr_le x k) (norm_hardyBasis_repr_le y k))
  norm_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; simp [norm_def]⟩
    apply ModelSpaceLinftyA.ext; apply Subtype.ext; apply TauCeti.hardyBasis.repr.injective
    ext k
    simpa using norm_le_zero_iff.mp ((norm_hardyBasis_repr_le x k).trans hx.le)

/-- Normed additive commutative group structure on `ModelSpaceLinftyA σ hσ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ModelSpaceLinftyA σ hσ) :=
  NormedAddCommGroup.ofCore (normed_space_core σ hσ)

/-- Complex normed space structure on `ModelSpaceLinftyA σ hσ`. -/
instance instNormedSpace : NormedSpace ℂ (ModelSpaceLinftyA σ hσ) :=
  NormedSpace.ofCore (normed_space_core σ hσ)

end ModelSpaceLinftyA

/-- Canonical $\mathbb{C}$-linear equivalence from `TauCeti.modelSpace σ hσ` to
`ModelSpaceLinftyA σ hσ`. -/
def toLinftyA {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.modelSpace σ hσ ≃ₗ[ℂ] ModelSpaceLinftyA σ hσ where
  toFun := ModelSpaceLinftyA.mk
  invFun := ModelSpaceLinftyA.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse $\mathbb{C}$-linear equivalence from `ModelSpaceLinftyA σ hσ` back to
`TauCeti.modelSpace σ hσ`. -/
def ofLinftyA {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ModelSpaceLinftyA σ hσ ≃ₗ[ℂ] TauCeti.modelSpace σ hσ :=
  (toLinftyA σ hσ).symm

@[simp]
theorem val_toLinftyA {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (x : TauCeti.modelSpace σ hσ) : (toLinftyA σ hσ x).val = x := (rfl)

@[simp]
theorem ofLinftyA_apply {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (x : ModelSpaceLinftyA σ hσ) : ofLinftyA σ hσ x = x.val := (rfl)

@[simp]
theorem toLinftyA_symm_apply {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (x : ModelSpaceLinftyA σ hσ) : (toLinftyA σ hσ).symm x = x.val := (rfl)

/-- Composing `ofLinftyA` followed by `toLinftyA` is the identity on `ModelSpaceLinftyA`. -/
theorem toLinftyA_ofLinftyA {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (x : ModelSpaceLinftyA σ hσ) : toLinftyA σ hσ (ofLinftyA σ hσ x) = x := (rfl)

/-- Composing `toLinftyA` followed by `ofLinftyA` is the identity on `TauCeti.modelSpace`. -/
theorem ofLinftyA_toLinftyA {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (x : TauCeti.modelSpace σ hσ) : ofLinftyA σ hσ (toLinftyA σ hσ x) = x := (rfl)

/-- The compressed backward shift $S : f \mapsto (f - f(0))/z$ acting as a bounded linear operator
on $(K_B, \|\cdot\|_{\ell^\infty_A})$. -/
def modelBackwardShiftLinftyA {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ModelSpaceLinftyA σ hσ →L[ℂ] ModelSpaceLinftyA σ hσ :=
  LinearMap.mkContinuous
    ((toLinftyA σ hσ).toLinearMap.comp
      ((TauCeti.modelBackwardShift σ hσ).toLinearMap.comp (ofLinftyA σ hσ).toLinearMap))
    1 fun x ↦ by
      rw [one_mul, ModelSpaceLinftyA.norm_def]
      refine ciSup_le fun k ↦ ?_
      change ‖TauCeti.hardyBasis.repr
        (TauCeti.modelBackwardShift σ hσ x.val : TauCeti.HardySpace) k‖ ≤ ‖x‖
      rw [TauCeti.coe_modelBackwardShift, TauCeti.hardyBasis_repr_hardyBackwardShift]
      exact ModelSpaceLinftyA.norm_hardyBasis_repr_le x (k + 1)

/-- Applying `modelBackwardShiftLinftyA` acts on the underlying `TauCeti.modelSpace` element by
`TauCeti.modelBackwardShift`. -/
@[simp]
theorem val_modelBackwardShiftLinftyA {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (x : ModelSpaceLinftyA σ hσ) :
    (modelBackwardShiftLinftyA σ hσ x).val = TauCeti.modelBackwardShift σ hσ x.val := (rfl)

/-- The compressed backward shift is a contraction on $(K_B, \|\cdot\|_{\ell^\infty_A})$:
$\|S\|_{\ell^\infty_A \to \ell^\infty_A} \le 1$. -/
theorem norm_modelBackwardShiftLinftyA_le_one {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ‖modelBackwardShiftLinftyA σ hσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- If $\dim_{\mathbb{C}} K_B > 1$, then the compressed backward shift has exact operator norm
$\|S\|_{\ell^\infty_A \to \ell^\infty_A} = 1$. -/
theorem norm_modelBackwardShiftLinftyA_eq_one {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (hdim : 1 < Module.finrank ℂ (TauCeti.modelSpace σ hσ)) :
    ‖modelBackwardShiftLinftyA σ hσ‖ = 1 := by
  refine le_antisymm (norm_modelBackwardShiftLinftyA_le_one σ hσ) ?_
  let φ : TauCeti.modelSpace σ hσ →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ TauCeti.hardyBasis.repr (x : TauCeti.HardySpace) 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_self] at hle; omega
  obtain ⟨x, hx0, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let y : ModelSpaceLinftyA σ hσ := toLinftyA σ hσ x
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ hx_ne (congrArg ModelSpaceLinftyA.val h)
  have hnorm_le : ‖y‖ ≤ ‖modelBackwardShiftLinftyA σ hσ y‖ := by
    rw [ModelSpaceLinftyA.norm_def]
    refine ciSup_le fun k ↦ ?_
    cases k with
    | zero => rw [val_toLinftyA, show TauCeti.hardyBasis.repr (x : TauCeti.HardySpace) 0 = 0
        from hx0, norm_zero]; exact norm_nonneg _
    | succ j =>
      have hrepr : TauCeti.hardyBasis.repr
          ((modelBackwardShiftLinftyA σ hσ y).val : TauCeti.HardySpace) j =
          TauCeti.hardyBasis.repr (y.val : TauCeti.HardySpace) (j + 1) := by
        rw [val_modelBackwardShiftLinftyA, TauCeti.coe_modelBackwardShift,
          TauCeti.hardyBasis_repr_hardyBackwardShift]
      exact hrepr ▸ ModelSpaceLinftyA.norm_hardyBasis_repr_le (modelBackwardShiftLinftyA σ hσ y) j
  exact le_of_mul_le_mul_right
    ((by rw [one_mul]; exact hnorm_le.trans (ContinuousLinearMap.le_opNorm _ y))) hy_pos

/-- For distinct nonzero poles $\mu_1, \dots, \mu_m \in B(0, 1)$ repeated $n$ times, the compressed
backward shift is a continuous linear automorphism of $(K_{B^n}, \|\cdot\|_{\ell^\infty_A})$. -/
def modelBackwardShiftLinftyAEquiv {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) (n : ℕ) :
    ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n) ≃L[ℂ]
      ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n) :=
  let _ : FiniteDimensional ℂ
      (TauCeti.modelSpace (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)) :=
    Module.Finite.of_basis (TauCeti.modelSpaceRepeatTupleBasis hμ_ball hμ_inj n)
  let _ : FiniteDimensional ℂ
      (ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)) :=
    (toLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)).finiteDimensional
  ((ofLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)).trans
    ((TauCeti.modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n).toLinearEquiv.trans
      (toLinftyA (TauCeti.repeatTuple μ n)
        (TauCeti.repeatTuple_mem_ball hμ_ball n)))).toContinuousLinearEquiv

/-- Evaluating `modelBackwardShiftLinftyAEquiv` applies `modelBackwardShiftLinftyA`. -/
@[simp]
theorem modelBackwardShiftLinftyAEquiv_apply {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0)
    (x : ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)) :
    modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n x =
      modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
        (TauCeti.repeatTuple_mem_ball hμ_ball n) x := by
  apply ModelSpaceLinftyA.ext
  change (TauCeti.modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n) x.val = _
  rw [val_modelBackwardShiftLinftyA, TauCeti.modelBackwardShiftEquiv_apply]

/-- Applying the inverse of `modelBackwardShiftLinftyAEquiv` acts on the underlying
`TauCeti.modelSpace` element by the inverse of `TauCeti.modelBackwardShiftEquiv`. -/
@[simp]
theorem val_modelBackwardShiftLinftyAEquiv_symm {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0)
    (x : ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)) :
    ((modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm x).val =
      (TauCeti.modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n).symm x.val := by
  apply (TauCeti.modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, TauCeti.modelBackwardShiftEquiv_apply,
    ← val_modelBackwardShiftLinftyA, ← modelBackwardShiftLinftyAEquiv_apply hμ_ball hμ_inj hμ_ne,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Determinant of the compressed backward shift on $(K_{B^n}, \|\cdot\|_{\ell^\infty_A})$:
$\det S = \prod_{i=1}^m \overline{\mu_i}^n$. -/
theorem det_modelBackwardShiftLinftyA {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    LinearMap.det
        (modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
          (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap =
      ∏ i : Fin m, (starRingEnd ℂ (μ i)) ^ n := by
  let e := toLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n)
  have hconj :
      (modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
        (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap =
      e.toLinearMap ∘ₗ
        (TauCeti.modelBackwardShift (TauCeti.repeatTuple μ n)
          (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap ∘ₗ
        e.symm.toLinearMap := by
    apply LinearMap.ext; intro x; apply ModelSpaceLinftyA.ext; rfl
  rw [hconj, LinearMap.det_conj]
  exact TauCeti.det_modelBackwardShift_repeatTuple hμ_ball hμ_inj

/-- Modulus of the determinant of the compressed backward shift on
$(K_{B^n}, \|\cdot\|_{\ell^\infty_A})$: $\|\det S\| = \prod_{i=1}^m \|\mu_i\|^n$. -/
theorem norm_det_modelBackwardShiftLinftyA {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    ‖LinearMap.det
        (modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
          (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap‖ =
      ∏ i : Fin m, ‖μ i‖ ^ n := by
  rw [det_modelBackwardShiftLinftyA hμ_ball hμ_inj, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow, Complex.norm_conj]

/-- Explicit counterexample to the unconjugated determinant formula
$\det S = \prod_{j=1}^m \lambda_j^n$: for $m = 1$, $n = 1$, and $\mu = (\mathrm{i}/2)$, all
hypotheses hold, yet $\det S = -\mathrm{i}/2 \ne \mathrm{i}/2$, while
$\|\det S\| = 1/2 = \|\prod_{j=1}^1 \mu_j^1\|$. -/
theorem not_det_modelBackwardShift_eq_prod_at_I_div_two :
    ∃ (μ : Fin 1 → ℂ) (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1),
      μ = ![Complex.I / 2] ∧
      Function.Injective μ ∧
      (∀ i, μ i ≠ 0) ∧
      LinearMap.det
          (TauCeti.modelBackwardShift (TauCeti.repeatTuple μ 1)
            (TauCeti.repeatTuple_mem_ball hμ_ball 1)).toLinearMap ≠
        ∏ i : Fin 1, (μ i) ^ 1 ∧
      ‖LinearMap.det
          (TauCeti.modelBackwardShift (TauCeti.repeatTuple μ 1)
            (TauCeti.repeatTuple_mem_ball hμ_ball 1)).toLinearMap‖ =
        ‖∏ i : Fin 1, (μ i) ^ 1‖ := by
  let μ : Fin 1 → ℂ := ![Complex.I / 2]
  have hμ_ball : ∀ i : Fin 1, μ i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    fin_cases i; simp [μ, Metric.mem_ball, dist_zero_right]; norm_num
  have hμ_inj : Function.Injective μ := fun i j _ ↦ Subsingleton.elim i j
  have hμ_ne : ∀ i : Fin 1, μ i ≠ 0 := fun i ↦ by
    fin_cases i; exact div_ne_zero Complex.I_ne_zero two_ne_zero
  refine ⟨μ, hμ_ball, rfl, hμ_inj, hμ_ne, ?_, ?_⟩
  · rw [TauCeti.det_modelBackwardShift_repeatTuple hμ_ball hμ_inj]
    simp only [Fin.prod_univ_one, pow_one, μ, Matrix.cons_val_zero, map_div₀, Complex.conj_I,
      map_ofNat]
    intro h; have him := congrArg Complex.im h; norm_num at him
  · rw [TauCeti.norm_det_modelBackwardShift_repeatTuple hμ_ball hμ_inj]
    simp only [Fin.prod_univ_one, pow_one]

/-! ### Section 2: Analytic Wiener Representation and Polynomial Helpers -/

private def denomPoly {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i : Fin m, (1 - Polynomial.C (starRingEnd ℂ (μ i)) * Polynomial.X) ^ n

private lemma eval_denomPoly {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) (z : ℂ) :
    (denomPoly μ n).eval z = ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := by
  dsimp only [denomPoly]
  simp [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma exists_radius_one_lt_denom {m : ℕ} {μ : Fin m → ℂ}
    (hμ : ∀ j, μ j ∈ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) R, 1 - starRingEnd ℂ (μ j) * z ≠ 0 := by
  by_cases hm : m = 0
  · subst hm; exact ⟨2, by norm_num, fun j ↦ Fin.elim0 j⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image (fun j : Fin m ↦ ‖μ j‖) Finset.univ_nonempty
    set M := ‖μ j₀‖
    have hM1 : M < 1 := mem_ball_zero_iff.mp (hμ j₀)
    refine ⟨1 + (1 - M) / 2, by linarith, fun j z hz heq ↦ ?_⟩
    have h1 : ‖starRingEnd ℂ (μ j) * z‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    have h2 : ‖starRingEnd ℂ (μ j) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖μ j‖ * ‖z‖ ≤ M * (1 + (1 - M) / 2) :=
            mul_le_mul (hj₀ j (Finset.mem_univ j)) (mem_closedBall_zero_iff.mp hz)
              (norm_nonneg z) (norm_nonneg _)
        _ < 1 := by nlinarith [norm_nonneg (μ j₀)]
    linarith

private lemma exists_wiener_of_differentiableOn_closedBall {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) R)) :
    ∃ a : ℕ → ℂ, Summable (fun k ↦ ‖a k‖) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, Complex.wienerSeries a z = F z) ∧
      (∀ k : ℕ, a k = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) := by
  let RN : NNReal := ⟨R, by linarith⟩
  have hps : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 RN) 0 RN :=
    hF.hasFPowerSeriesOnBall (show (0 : NNReal) < RN by exact_mod_cast (by linarith : (0 : ℝ) < R))
  let a : ℕ → ℂ := fun j ↦ cauchyPowerSeries F 0 RN j (fun _ ↦ 1)
  have ha_sum : Summable (fun j ↦ ‖a j‖) := by
    have h1 : ((1 : NNReal) : ENNReal) < (cauchyPowerSeries F 0 RN).radius :=
      (ENNReal.coe_lt_coe.mpr hR).trans_le hps.r_le
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by simp [a])
      ((cauchyPowerSeries F 0 RN).summable_norm_mul_pow h1)
  have hF_sum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun j ↦ a j * z ^ j) (F z) := by
    intro z hz
    have hmem : z ∈ Metric.eball (0 : ℂ) RN := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast (mem_closedBall_zero_iff.mp hz).trans_lt hR)
    simpa [a, zero_add, smul_eq_mul, mul_comm] using hps.hasSum (by simpa using hmem)
  refine ⟨a, ha_sum, fun z hz ↦ by rw [Complex.wienerSeries_def]; exact (hF_sum z hz).tsum_eq,
    fun k ↦ ?_⟩
  have hfc := TauCeti.fourierCoeff_ofContinuous_eq_intervalIntegral F (k : ℤ)
  have hfc_eq : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      F (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      fourierCoeff (T := 1) (fun t : UnitAddCircle ↦ F (AddCircle.toCircle t : ℂ)) (k : ℤ) := by
    rw [hfc]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by congr 2; push_cast; ring
  rw [hfc_eq, fourierCoeff]
  let μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  have htoC_pow : ∀ (j : ℕ) (t : UnitAddCircle),
      (AddCircle.toCircle t : ℂ) ^ j = fourier (T := 1) (j : ℤ) t := fun j t ↦ by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, zpow_natCast]
  have htsum : ∀ t : UnitAddCircle,
      fourier (T := 1) (-(k : ℤ)) t • F (AddCircle.toCircle t : ℂ) =
        ∑' j : ℕ, a j • (fourier (T := 1) (-(k : ℤ)) t • fourier (T := 1) (j : ℤ) t) := fun t ↦ by
    have h := (hF_sum (AddCircle.toCircle t : ℂ)
      (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).mul_left (fourier (T := 1) (-(k : ℤ)) t)
    rw [smul_eq_mul, ← h.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [htoC_pow j t, smul_eq_mul, smul_eq_mul]; ring
  have hnorm_term : ∀ (j : ℕ) (t : UnitAddCircle),
      ‖a j • (fourier (T := 1) (-(k : ℤ)) t • fourier (T := 1) (j : ℤ) t)‖ = ‖a j‖ := fun j t ↦ by
    simp only [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hint_swap : ∫ t : UnitAddCircle,
      fourier (T := 1) (-(k : ℤ)) t • F (AddCircle.toCircle t : ℂ) ∂μT =
      ∑' j : ℕ, ∫ t : UnitAddCircle,
        a j • (fourier (T := 1) (-(k : ℤ)) t • fourier (T := 1) (j : ℤ) t) ∂μT := by
    simp_rw [htsum]
    refine (integral_tsum_of_summable_integral_norm (fun j ↦ ?_) ?_).symm
    · exact (Continuous.integrable_of_hasCompactSupport
        (by fun_prop : Continuous fun t : UnitAddCircle ↦
          a j • (fourier (T := 1) (-(k : ℤ)) t • fourier (T := 1) (j : ℤ) t))
        (HasCompactSupport.of_compactSpace _))
    · simpa [hnorm_term, μT] using ha_sum
  rw [hint_swap]
  have hterm : ∀ j : ℕ, ∫ t : UnitAddCircle,
      a j • (fourier (T := 1) (-(k : ℤ)) t • fourier (T := 1) (j : ℤ) t) ∂μT =
      if j = k then a k else 0 := fun j ↦ by
    rw [integral_smul]
    change a j • fourierCoeff (T := 1) (fourier (T := 1) (j : ℤ)) (k : ℤ) = _
    rw [fourierCoeff_fourier, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (k : ℤ) ≠ (j : ℤ) := by omega
      simp [hjk, hne]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun j hj ↦ by simp [hj]), ite_eq_left rfl]

/-! ### Section 3: Test Vector $e_{nm}$, $g = S^{-1} e_{nm}$, and Lower Bound -/

private def testPoly {m : ℕ} (hm : 0 < m) (μ : Fin m → ℂ) (n : ℕ) : ℂ[X] := by
  classical
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  exact Polynomial.C (Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) : ℂ) *
    (Polynomial.X - Polynomial.C (μ lastIdx)) ^ (n - 1) *
    ∏ j ∈ Finset.univ.erase lastIdx, (Polynomial.X - Polynomial.C (μ j)) ^ n

private lemma degree_testPoly_lt {m : ℕ} (hm : 0 < m) (μ : Fin m → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (testPoly hm μ n).degree < (m * n : WithBot ℕ) := by
  classical
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hpow_deg : ∀ (w : ℂ) (k : ℕ),
      ((Polynomial.X - Polynomial.C w) ^ k).degree ≤ (k : WithBot ℕ) := fun w k ↦ by
    have hsub : (Polynomial.X - Polynomial.C w).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans
        (max_le (by rw [Polynomial.degree_X]) (Polynomial.degree_C_le.trans (by simp)))
    exact (Polynomial.degree_pow_le _ _).trans (by
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)).trans_eq (mul_one _))
  have hprod_deg :
      (∏ j ∈ Finset.univ.erase lastIdx, (Polynomial.X - Polynomial.C (μ j)) ^ n).degree ≤
        (((m - 1) * n : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_prod_le _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hpow_deg (μ j) n).trans_eq (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; norm_cast))
  have htot : (testPoly hm μ n).degree ≤ (((n - 1) + (m - 1) * n : ℕ) : WithBot ℕ) := by
    dsimp only [testPoly]
    refine (Polynomial.degree_mul_le _ _).trans
      ((add_le_add (Polynomial.degree_mul_le _ _) le_rfl).trans
        ((add_le_add (add_le_add Polynomial.degree_C_le (hpow_deg _ _)) hprod_deg).trans_eq ?_))
    norm_cast; simp
  have hlt : (n - 1) + (m - 1) * n < m * n := by
    have : (m - 1) * n + n = m * n := by
      cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
    omega
  exact lt_of_le_of_lt htot (WithBot.coe_lt_coe.mpr hlt)

private lemma testFunc_eq_blaschke_div {m : ℕ} (hm : 0 < m) (μ : Fin m → ℂ) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz_ne : z ≠ μ ⟨m - 1, by omega⟩) :
    (testPoly hm μ n).eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n =
      (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) *
        ((Complex.finiteBlaschkeProd μ z) ^ n / (z - μ ⟨m - 1, by omega⟩)) := by
  classical
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hB : (Complex.finiteBlaschkeProd μ z) ^ n =
      (∏ i : Fin m, (z - μ i) ^ n) / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := by
    rw [Complex.finiteBlaschkeProd_apply, ← Finset.prod_pow]
    simp_rw [Complex.blaschkeFactor_def, div_pow, Finset.prod_div_distrib]
  have hnum : ∏ i : Fin m, (z - μ i) ^ n =
      (z - μ lastIdx) * ((z - μ lastIdx) ^ (n - 1) *
        ∏ j ∈ Finset.univ.erase lastIdx, (z - μ j) ^ n) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ (z - μ i) ^ n)
      (Finset.mem_univ lastIdx), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have hP : (testPoly hm μ n).eval z =
      (Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) : ℂ) *
        ((z - μ lastIdx) ^ (n - 1) * ∏ j ∈ Finset.univ.erase lastIdx, (z - μ j) ^ n) := by
    dsimp only [testPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_prod]
    ring
  rw [hP, hB, hnum, div_div, mul_comm (∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n),
    mul_div_mul_left _ _ (sub_ne_zero.mpr hz_ne), mul_div_assoc]

private lemma exists_modelSpaceTestVector {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n),
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (e.val : TauCeti.HardySpace).diskFunction z =
          (testPoly hm μ n).eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n) ∧
      (∀ k : ℕ, TauCeti.hardyBasis.repr (e.val : TauCeti.HardySpace) k =
        (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((Complex.finiteBlaschkeProd μ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n /
                (Complex.exp (Complex.I * (θ : ℂ)) - μ ⟨m - 1, by omega⟩)) *
                Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))) := by
  obtain ⟨R, hR1, hden⟩ := exists_radius_one_lt_denom hμ_ball
  let F : ℂ → ℂ := fun z ↦ (testPoly hm μ n).eval z / (denomPoly μ n).eval z
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) R) :=
    (testPoly hm μ n).differentiable.differentiableOn.div
      (denomPoly μ n).differentiable.differentiableOn fun z hz ↦ by
        rw [eval_denomPoly]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero n (hden i z hz)
  obtain ⟨a, ha_sum, ha_eq, ha_int⟩ := exists_wiener_of_differentiableOn_closedBall hR1 hF_diff
  let f : TauCeti.HardySpace := Complex.wienerToHardySpace a ha_sum
  have hf_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f.diskFunction z = (testPoly hm μ n).eval z /
        ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := fun z hz ↦ by
    rw [Complex.diskFunction_wienerToHardySpace, ha_eq z (ball_subset_closedBall hz)]
    dsimp only [F]
    rw [eval_denomPoly]
  have hf_mem : f ∈ TauCeti.modelSpace (TauCeti.repeatTuple μ n)
      (TauCeti.repeatTuple_mem_ball hμ_ball n) :=
    (TauCeti.mem_modelSpace_repeatTuple_iff_exists_poly hμ_ball hμ_inj f).mpr
      ⟨testPoly hm μ n, degree_testPoly_lt hm μ hn, hf_disk⟩
  refine ⟨toLinftyA _ _ ⟨f, hf_mem⟩, hf_disk, fun k ↦ ?_⟩
  rw [val_toLinftyA]
  change TauCeti.hardyBasis.repr f k = _
  rw [Complex.hardyBasis_repr_wienerToHardySpace, ha_int k]
  have hint_eq :
      (fun θ : ℝ ↦ F (Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
      fun θ : ℝ ↦ (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) *
        (((Complex.finiteBlaschkeProd μ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n /
          (Complex.exp (Complex.I * (θ : ℂ)) - μ ⟨m - 1, by omega⟩)) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) := by
    ext θ
    have hne : Complex.exp (Complex.I * (θ : ℂ)) ≠ μ ⟨m - 1, by omega⟩ := fun h ↦ by
      have h1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = ‖μ ⟨m - 1, by omega⟩‖ := by rw [h]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I] at h1
      linarith [mem_ball_zero_iff.mp (hμ_ball ⟨m - 1, by omega⟩)]
    dsimp only [F]; rw [eval_denomPoly, testFunc_eq_blaschke_div hm μ hn hne, mul_assoc]
  rw [hint_eq, intervalIntegral.integral_const_mul]; ring

/-- The Malmquist–Walsh test vector
$e_{nm}(z) = (1 - |\mu_m|^2)^{1/2} B_\mu(z)^n / (z - \mu_m)$ in
$(K_{B^n}, \|\cdot\|_{\ell^\infty_A})$ for $m > 0$ and $n \ge 1$. -/
def modelSpaceTestVector {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    {n : ℕ} (hn : 1 ≤ n) :
    ModelSpaceLinftyA (TauCeti.repeatTuple μ n) (TauCeti.repeatTuple_mem_ball hμ_ball n) :=
  (exists_modelSpaceTestVector hm hμ_ball hμ_inj hn).choose

/-- Rational disk-function formula for `modelSpaceTestVector` away from $\mu_{m-1}$ on the open
unit disc. -/
theorem diskFunction_modelSpaceTestVector {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz_ne : z ≠ μ ⟨m - 1, by omega⟩) :
    ((modelSpaceTestVector hm hμ_ball hμ_inj hn).val : TauCeti.HardySpace).diskFunction z =
      (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) *
        ((Complex.finiteBlaschkeProd μ z) ^ n / (z - μ ⟨m - 1, by omega⟩)) := by
  dsimp only [modelSpaceTestVector]
  rw [(exists_modelSpaceTestVector hm hμ_ball hμ_inj hn).choose_spec.1 z hz,
    testFunc_eq_blaschke_div hm μ hn hz_ne]

/-- Uniform $O(n^{-1/N})$ upper bound for the $\ell^\infty_A$ norm of `modelSpaceTestVector`. -/
theorem exists_norm_modelSpaceTestVector_le {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖modelSpaceTestVector hm hμ_ball hμ_inj hn‖ ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) := by
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨Cw, hCw_pos, hCw_bd⟩ :=
    weighted_blaschkeFourier_upper_bound hμ_ball ⟨lastIdx, hμ_ne lastIdx⟩ (hμ_ball lastIdx)
  have hcm_pos : 0 < Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) :=
    Real.sqrt_pos.mpr
      (by nlinarith [norm_nonneg (μ lastIdx), mem_ball_zero_iff.mp (hμ_ball lastIdx)])
  refine ⟨Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) * Cw, mul_pos hcm_pos hCw_pos, fun n hn ↦ ?_⟩
  rw [ModelSpaceLinftyA.norm_def]
  refine ciSup_le fun k ↦ ?_
  have hrepr := (exists_modelSpaceTestVector hm hμ_ball hμ_inj hn).choose_spec.2 k
  change ‖TauCeti.hardyBasis.repr
    (((exists_modelSpaceTestVector hm hμ_ball hμ_inj hn).choose).val : TauCeti.HardySpace) k‖ ≤ _
  rw [hrepr, norm_mul, Complex.norm_of_nonneg hcm_pos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCw_bd n hn k) hcm_pos.le

private lemma poly_eq_of_eqOn_ball {P Q : ℂ[X]}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.eval z = Q.eval z) : P = Q := by
  apply sub_eq_zero.mp; by_contra hne
  have hinf : (Metric.ball (0 : ℂ) 1).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ))
      (fun a b hab ↦ by
        have hre := congrArg Complex.re hab
        simp only [Complex.ofReal_re, one_div, inv_inj] at hre
        exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ)))
      fun k ↦ by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
        have h12 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
  exact hinf ((Finset.finite_toSet _).subset fun z hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
      Polynomial.eval_sub, sub_eq_zero]; exact heq z hz)

private lemma coeff_denomPoly_mul {m n : ℕ} {μ : Fin m → ℂ} (hμ_ne : ∀ i, μ i ≠ 0) :
    (denomPoly μ n).coeff (m * n) = ∏ i : Fin m, (-(starRingEnd ℂ (μ i))) ^ n := by
  have hlin : ∀ i : Fin m,
      (1 - Polynomial.C (starRingEnd ℂ (μ i)) * Polynomial.X).natDegree = 1 ∧
      (1 - Polynomial.C (starRingEnd ℂ (μ i)) * Polynomial.X).leadingCoeff =
        -(starRingEnd ℂ (μ i)) := fun i ↦ by
    have ha : -(starRingEnd ℂ (μ i)) ≠ 0 :=
      neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (hμ_ne i))
    have heq : (1 - Polynomial.C (starRingEnd ℂ (μ i)) * Polynomial.X : ℂ[X]) =
        Polynomial.C (-(starRingEnd ℂ (μ i))) * Polynomial.X + Polynomial.C 1 := by
      simp only [map_neg, map_one]; ring
    have hdeg1 : (Polynomial.C (-(starRingEnd ℂ (μ i))) * Polynomial.X : ℂ[X]).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ ha
    have hdeg_sum : (Polynomial.C (-(starRingEnd ℂ (μ i))) * Polynomial.X +
        Polynomial.C 1 : ℂ[X]).natDegree = 1 :=
      (Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [hdeg1, Polynomial.natDegree_C (1 : ℂ)]; norm_num)).trans hdeg1
    refine ⟨heq ▸ hdeg_sum, ?_⟩
    rw [heq, Polynomial.leadingCoeff, hdeg_sum, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]; simp
  have hpow_ne : ∀ i : Fin m,
      (1 - Polynomial.C (starRingEnd ℂ (μ i)) * Polynomial.X) ^ n ≠ 0 := fun i ↦
    pow_ne_zero n fun h0 ↦ Nat.zero_ne_one (by simpa [h0] using (hlin i).1)
  have hdeg : (denomPoly μ n).natDegree = m * n := by
    dsimp only [denomPoly]
    rw [Polynomial.natDegree_prod Finset.univ _ (fun i _ ↦ hpow_ne i)]
    simp_rw [Polynomial.natDegree_pow, (hlin _).1, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [← hdeg, ← Polynomial.leadingCoeff]; dsimp only [denomPoly]; rw [Polynomial.leadingCoeff_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.leadingCoeff_pow, (hlin i).2]

private lemma X_mul_testPoly_coeff {m : ℕ} (hm : 0 < m) (μ : Fin m → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X * testPoly hm μ n).coeff (m * n) =
      (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) := by
  classical
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let M : ℂ[X] := Polynomial.X * (Polynomial.X - Polynomial.C (μ lastIdx)) ^ (n - 1) *
    ∏ j ∈ Finset.univ.erase lastIdx, (Polynomial.X - Polynomial.C (μ j)) ^ n
  have h1 : ((Polynomial.X - Polynomial.C (μ lastIdx)) ^ (n - 1)).Monic :=
    (Polynomial.monic_X_sub_C _).pow _
  have h2 : (∏ j ∈ Finset.univ.erase lastIdx, (Polynomial.X - Polynomial.C (μ j)) ^ n).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hM_monic : M.Monic := (Polynomial.monic_X.mul h1).mul h2
  have hM_deg : M.natDegree = m * n := by
    have hprod_deg :
        (∏ j ∈ Finset.univ.erase lastIdx, (Polynomial.X - Polynomial.C (μ j)) ^ n).natDegree =
          (m - 1) * n := by
      rw [Polynomial.natDegree_prod _ _ fun j _ ↦ ((Polynomial.monic_X_sub_C _).pow n).ne_zero]
      simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    dsimp only [M]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X.mul h1).ne_zero h2.ne_zero,
      Polynomial.natDegree_mul Polynomial.monic_X.ne_zero h1.ne_zero, Polynomial.natDegree_X,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hprod_deg]
    have hmn : (m - 1) * n + n = m * n := by
      cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
    omega
  rw [show Polynomial.X * testPoly hm μ n =
      Polynomial.C (Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) : ℂ) * M by dsimp only [testPoly, M]; ring,
    Polynomial.coeff_C_mul, ← hM_deg, hM_monic.coeff_natDegree, mul_one]

/-- Exact evaluation of $(S^{-1} e_{nm})(0)$:
$(S^{-1} e_{nm})(0) = -(1 - |\mu_{m-1}|^2)^{1/2} \prod_{j=1}^m (-\overline{\mu_j})^{-n}$. -/
theorem diskFunction_inv_modelSpaceTestVector_zero {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (((modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm
        (modelSpaceTestVector hm hμ_ball hμ_inj hn)).val : TauCeti.HardySpace).diskFunction 0 =
      -(Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) *
        ∏ j : Fin m, (-(starRingEnd ℂ (μ j)))⁻¹ ^ n := by
  let e := modelSpaceTestVector hm hμ_ball hμ_inj hn
  let g := (modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm e
  have hSg : TauCeti.hardyBackwardShift (g.val : TauCeti.HardySpace) =
      (e.val : TauCeti.HardySpace) := by
    have h1 := congrArg (fun x ↦ (x.val : TauCeti.HardySpace))
      ((modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).apply_symm_apply e)
    simpa only [modelBackwardShiftLinftyAEquiv_apply, val_modelBackwardShiftLinftyA,
      TauCeti.coe_modelBackwardShift] using h1
  obtain ⟨Q, hQ_deg, hQ_eq⟩ :=
    (TauCeti.mem_modelSpace_repeatTuple_iff_exists_poly hμ_ball hμ_inj
      (g.val : TauCeti.HardySpace)).mp g.val.2
  let g0 : ℂ := (g.val : TauCeti.HardySpace).diskFunction 0
  have hQ_eq_poly : Q = Polynomial.C g0 * denomPoly μ n + Polynomial.X * testPoly hm μ n := by
    refine poly_eq_of_eqOn_ball fun z hz ↦ ?_
    have hD_ne : (denomPoly μ n).eval z ≠ 0 := by
      rw [eval_denomPoly]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero n (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hμ_ball i))
    have hshift := TauCeti.diskFunction_hardyBackwardShift (g.val : TauCeti.HardySpace)
      (mem_ball_zero_iff.mp hz)
    rw [hSg] at hshift
    have he_disk : (e.val : TauCeti.HardySpace).diskFunction z =
        (testPoly hm μ n).eval z / (denomPoly μ n).eval z := by
      rw [eval_denomPoly]
      exact (exists_modelSpaceTestVector hm hμ_ball hμ_inj hn).choose_spec.1 z hz
    have hval : Q.eval z / (denomPoly μ n).eval z =
        g0 + z * ((testPoly hm μ n).eval z / (denomPoly μ n).eval z) := by
      rw [← he_disk, eval_denomPoly, ← hQ_eq z hz]; dsimp only [g0]; linear_combination -hshift
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    field_simp [hD_ne] at hval; linear_combination hval
  have hrel : g0 * (∏ i : Fin m, (-(starRingEnd ℂ (μ i))) ^ n) +
      (Real.sqrt (1 - ‖μ ⟨m - 1, by omega⟩‖ ^ 2) : ℂ) = 0 := by
    have hQ_coeff : Q.coeff (m * n) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hQ_deg
    have hc := congrArg (fun R : ℂ[X] ↦ R.coeff (m * n)) hQ_eq_poly
    rw [hQ_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_denomPoly_mul hμ_ne, X_mul_testPoly_coeff hm μ hn] at hc
    exact hc.symm
  have hprod_ne : (∏ i : Fin m, (-(starRingEnd ℂ (μ i))) ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero n (neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (hμ_ne i)))
  have hinv_prod : (∏ i : Fin m, (-(starRingEnd ℂ (μ i))) ^ n)⁻¹ =
      ∏ j : Fin m, (-(starRingEnd ℂ (μ j)))⁻¹ ^ n := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (inv_pow _ n).symm
  change g0 = _
  rw [← hinv_prod]
  exact (eq_mul_inv_iff_mul_eq₀ hprod_ne).mpr (by linear_combination hrel)

/-- **Lower bound for $\|\det S\| \cdot \|S^{-1}\|_{\ell^\infty_A \to \ell^\infty_A}$**:
for distinct nonzero poles $\mu_1, \dots, \mu_m \in B(0, 1)$ ($m > 0$) repeated $n$ times,
there exists $c > 0$ such that for every $n \ge 1$,
$c n^{1/N} \le \|\det S\| \cdot \|S^{-1}\|_{\ell^\infty_A \to \ell^\infty_A}$,
where $N = \mathrm{blaschkeMaxOrder}\,\mu$. -/
theorem norm_det_mul_opNorm_inv_lower_bound {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) ≤
        ‖LinearMap.det (modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
          (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap‖ *
        ‖(modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm.toContinuousLinearMap‖ := by
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hcm_pos : 0 < Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) :=
    Real.sqrt_pos.mpr
      (by nlinarith [norm_nonneg (μ lastIdx), mem_ball_zero_iff.mp (hμ_ball lastIdx)])
  obtain ⟨Ce, hCe_pos, hCe_bd⟩ := exists_norm_modelSpaceTestVector_le hm hμ_ball hμ_inj hμ_ne
  refine ⟨Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) / Ce, div_pos hcm_pos hCe_pos, fun n hn ↦ ?_⟩
  let e := modelSpaceTestVector hm hμ_ball hμ_inj hn
  let Sinv := (modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm.toContinuousLinearMap
  let g := (modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm e
  have hg0_norm : ‖(g.val : TauCeti.HardySpace).diskFunction 0‖ =
      Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) * (∏ j : Fin m, ‖μ j‖ ^ n)⁻¹ := by
    rw [diskFunction_inv_modelSpaceTestVector_zero hm hμ_ball hμ_inj hμ_ne hn, norm_mul, norm_neg,
      Complex.norm_of_nonneg hcm_pos.le, norm_prod, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_pow, norm_inv, norm_neg, Complex.norm_conj, inv_pow]
  have hg0_le_norm : ‖(g.val : TauCeti.HardySpace).diskFunction 0‖ ≤ ‖g‖ := by
    have h0 : TauCeti.hardyBasis.repr (g.val : TauCeti.HardySpace) 0 =
        (g.val : TauCeti.HardySpace).diskFunction 0 := by
      rw [TauCeti.hardyBasis_repr, Nat.cast_zero, TauCeti.HardySpace.diskFunction_apply_zero]
    exact h0 ▸ ModelSpaceLinftyA.norm_hardyBasis_repr_le g 0
  have hprod_pos : 0 < ∏ j : Fin m, ‖μ j‖ ^ n :=
    Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr (hμ_ne j)) n
  have hkey : Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) ≤
      (∏ j : Fin m, ‖μ j‖ ^ n) * ‖Sinv‖ * (Ce * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ))) :=
    calc Real.sqrt (1 - ‖μ lastIdx‖ ^ 2)
        = (∏ j : Fin m, ‖μ j‖ ^ n) * ‖(g.val : TauCeti.HardySpace).diskFunction 0‖ := by
          rw [hg0_norm]; field_simp [hprod_pos.ne']
      _ ≤ (∏ j : Fin m, ‖μ j‖ ^ n) * (‖Sinv‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left
            (hg0_le_norm.trans (ContinuousLinearMap.le_opNorm Sinv e)) hprod_pos.le
      _ ≤ (∏ j : Fin m, ‖μ j‖ ^ n) * ‖Sinv‖ *
            (Ce * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ))) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hCe_bd n hn) (mul_nonneg hprod_pos.le (norm_nonneg _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_mul : (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) *
      (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) = 1 := by
    rw [← Real.rpow_add hn_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  rw [norm_det_modelBackwardShiftLinftyA hμ_ball hμ_inj]
  calc Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) / Ce * (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ))
      = Real.sqrt (1 - ‖μ lastIdx‖ ^ 2) *
          (Ce⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ))) := by
        rw [div_eq_mul_inv, mul_assoc]
    _ ≤ ((∏ j : Fin m, ‖μ j‖ ^ n) * ‖Sinv‖ *
          (Ce * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ)))) *
          (Ce⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ))) :=
        mul_le_mul_of_nonneg_right hkey
          (mul_pos (inv_pos.mpr hCe_pos) (Real.rpow_pos_of_pos hn_pos _)).le
    _ = (∏ j : Fin m, ‖μ j‖ ^ n) * ‖Sinv‖ * ((Ce * Ce⁻¹) *
          ((n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) *
            (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ)))) := by ring
    _ = (∏ j : Fin m, ‖μ j‖ ^ n) * ‖Sinv‖ := by
        rw [mul_inv_cancel₀ hCe_pos.ne', hrpow_mul, mul_one, mul_one]

/-! ### Section 4: Gluskin–Meyer–Pajor Functional $\Phi$, Duality Lower Bound, and Main Theorem -/

/-- The Gluskin–Meyer–Pajor analytic optimization functional
$\Phi(\sigma) = \inf \{\sum_{k=1}^\infty \|a_k\| : a \in \ell^1(\mathbb{N}),\;
a_0 = \prod_j \sigma_j,\; f_a \text{ vanishes with multiplicity on } \sigma\}$. -/
def gmpPhi {q : ℕ} (σ : Fin q → ℂ) : ℝ :=
  sInf {t : ℝ | ∃ (a : ℕ → ℂ), Summable (fun k ↦ ‖a k‖) ∧
    a 0 = ∏ j : Fin q, σ j ∧
    Complex.VanishesOnFinite σ (Complex.wienerSeries a) ∧
    t = ∑' k : ℕ, ‖a (k + 1)‖}

/-- Definitional unfolding of `gmpPhi`. -/
theorem gmpPhi_def {q : ℕ} (σ : Fin q → ℂ) :
    gmpPhi σ =
      sInf {t : ℝ | ∃ (a : ℕ → ℂ), Summable (fun k ↦ ‖a k‖) ∧
        a 0 = ∏ j : Fin q, σ j ∧
        Complex.VanishesOnFinite σ (Complex.wienerSeries a) ∧
        t = ∑' k : ℕ, ‖a (k + 1)‖} := (rfl)

/-- The admissible set in `gmpPhi σ` is nonempty whenever all entries of `σ` lie in the open unit
disc (witnessed by $(-1)^q B_\sigma$). -/
theorem gmpPhi_set_nonempty {q : ℕ} {σ : Fin q → ℂ} (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    {t : ℝ | ∃ (a : ℕ → ℂ), Summable (fun k ↦ ‖a k‖) ∧
      a 0 = ∏ j : Fin q, σ j ∧
      Complex.VanishesOnFinite σ (Complex.wienerSeries a) ∧
      t = ∑' k : ℕ, ‖a (k + 1)‖}.Nonempty := by
  obtain ⟨R, hR1, hden⟩ := exists_radius_one_lt_denom hσ
  let F : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ q * Complex.finiteBlaschkeProd σ z
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) R) := by
    let P : ℂ[X] := Polynomial.C ((-1 : ℂ) ^ q) * ∏ j : Fin q, (Polynomial.X - Polynomial.C (σ j))
    have hEq : F = fun z ↦ P.eval z / (denomPoly σ 1).eval z := by
      ext z; dsimp only [F, P]
      rw [eval_denomPoly, Complex.finiteBlaschkeProd_apply]
      simp [Complex.blaschkeFactor_def, Finset.prod_div_distrib, Polynomial.eval_prod,
        mul_div_assoc]
    rw [hEq]
    exact P.differentiable.differentiableOn.div (denomPoly σ 1).differentiable.differentiableOn
      fun z hz ↦ by
        rw [eval_denomPoly]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using hden j z hz
  obtain ⟨a, ha_sum, ha_eq, _⟩ := exists_wiener_of_differentiableOn_closedBall hR1 hF_diff
  refine ⟨∑' k : ℕ, ‖a (k + 1)‖, a, ha_sum, ?_, ?_, rfl⟩
  · have h0 := ha_eq 0 (mem_closedBall_self zero_le_one)
    rw [Complex.wienerSeries_apply_zero] at h0
    rw [h0]; dsimp only [F]; rw [Complex.finiteBlaschkeProd_apply]
    simp_rw [Complex.blaschkeFactor_def, zero_sub, mul_zero, sub_zero, div_one, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    simp
  · rw [Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (Complex.analyticOnNhd_wienerSeries ha_sum).differentiableOn]
    intro u hu
    have hB_van := (Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (Complex.differentiableOn_finiteBlaschkeProd_ball hσ)).mp
      (Complex.vanishesOnFinite_finiteBlaschkeProd hσ) u hu
    have hev : Complex.wienerSeries a =ᶠ[𝓝 u] F :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hu,
        fun z hz ↦ ha_eq z (ball_subset_closedBall hz)⟩
    rw [analyticOrderAt_congr hev]
    change _ ≤ analyticOrderAt ((fun _ : ℂ ↦ (-1 : ℂ) ^ q) * Complex.finiteBlaschkeProd σ) u
    rw [analyticOrderAt_mul analyticAt_const
      (Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ u (ball_subset_closedBall hu))]
    exact le_trans hB_van le_add_self

/-- The Gluskin–Meyer–Pajor functional `gmpPhi σ` is always nonnegative. -/
theorem gmpPhi_nonneg {q : ℕ} (σ : Fin q → ℂ) : 0 ≤ gmpPhi σ := by
  rw [gmpPhi_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ tsum_nonneg fun _ ↦ norm_nonneg _

private lemma prod_repeatTuple {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) :
    ∏ idx : Fin (m * n), TauCeti.repeatTuple μ n idx = ∏ j : Fin m, (μ j) ^ n := by
  calc ∏ idx : Fin (m * n), TauCeti.repeatTuple μ n idx
      = ∏ p : Fin m × Fin n, μ p.1 :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ ↦ by rw [TauCeti.repeatTuple_def]
    _ = ∏ i : Fin m, ∏ _ : Fin n, μ i := Fintype.prod_prod_type _
    _ = ∏ i : Fin m, (μ i) ^ n := by simp [Finset.prod_const]

/-- Blaschke-ideal reformulation of the Gluskin–Meyer–Pajor functional for a repeated tuple
`TauCeti.repeatTuple μ n`: $\Phi(\mu, \dots, \mu) = \inf \{ \|h\|_W - \|h(0)\| : h \in B_\mu^n W,\;
h(0) = \prod_j \mu_j^n \}$. -/
theorem gmpPhi_repeatTuple_eq_sInf_mul_blaschke {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    gmpPhi (TauCeti.repeatTuple μ n) =
      sInf {t : ℝ | ∃ (a g : ℕ → ℂ), Summable (fun k ↦ ‖a k‖) ∧ Summable (fun k ↦ ‖g k‖) ∧
        a 0 = ∏ j : Fin m, (μ j) ^ n ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          Complex.wienerSeries a z =
            (Complex.finiteBlaschkeProd μ z) ^ n * Complex.wienerSeries g z) ∧
        t = Complex.wienerNorm a - ‖a 0‖} := by
  rw [gmpPhi_def]; congr 1; ext t; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha_sum, ha0, hvan, rfl⟩
    obtain ⟨g, hg_sum, hg_eq⟩ :=
      Complex.exists_wiener_div_finiteBlaschkeProd (TauCeti.repeatTuple_mem_ball hμ_ball n)
        ha_sum hvan
    exact ⟨a, g, ha_sum, hg_sum, ha0.trans (prod_repeatTuple μ n),
      fun z hz ↦ by rw [hg_eq z hz, TauCeti.finiteBlaschkeProd_repeatTuple],
      by rw [Complex.wienerNorm_def, ha_sum.tsum_eq_zero_add, add_sub_cancel_left]⟩
  · rintro ⟨a, g, ha_sum, hg_sum, ha0, hg_eq, rfl⟩
    refine ⟨a, ha_sum, ha0.trans (prod_repeatTuple μ n).symm, ?_,
      by rw [Complex.wienerNorm_def, ha_sum.tsum_eq_zero_add, add_sub_cancel_left]⟩
    rw [Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (Complex.analyticOnNhd_wienerSeries ha_sum).differentiableOn]
    intro u hu
    have hB_van := (Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (Complex.differentiableOn_finiteBlaschkeProd_ball
        (TauCeti.repeatTuple_mem_ball hμ_ball n))).mp
      (Complex.vanishesOnFinite_finiteBlaschkeProd (TauCeti.repeatTuple_mem_ball hμ_ball n)) u hu
    have hev : Complex.wienerSeries a =ᶠ[𝓝 u]
        Complex.finiteBlaschkeProd (TauCeti.repeatTuple μ n) * Complex.wienerSeries g :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hu,
        fun z hz ↦ by rw [Pi.mul_apply, TauCeti.finiteBlaschkeProd_repeatTuple, hg_eq z hz]⟩
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul
      (Complex.analyticOnNhd_finiteBlaschkeProd_closedBall
        (TauCeti.repeatTuple_mem_ball hμ_ball n) u (ball_subset_closedBall hu))
      (Complex.analyticOnNhd_wienerSeries hg_sum u hu)]
    exact le_trans hB_van le_self_add

private lemma hardyBasis_repr_toeplitz_blaschke_zero {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (n k : ℕ) :
    TauCeti.hardyBasis.repr
      (TauCeti.toeplitz
        (TauCeti.blaschkeBoundaryMultiplier (TauCeti.repeatTuple μ n)
          (TauCeti.repeatTuple_mem_ball hμ_ball n))
        (TauCeti.hardyBasis 0)) k =
      blaschkeFourierCoeff μ n k := by
  rw [TauCeti.hardyBasis_repr_toeplitz_apply, TauCeti.coe_hardyBasis,
    TauCeti.fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero,
    TauCeti.fourierCoeff_blaschkeBoundaryMultiplier_eq_intervalIntegral, blaschkeFourierCoeff_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [TauCeti.finiteBlaschkeProd_repeatTuple]; congr 2; push_cast; ring

/-- Duality lower bound for the Gluskin–Meyer–Pajor functional via
$\|\widehat{B_\mu^n}\|_{\ell^\infty}$: if all $\mu_j \in B(0, 1) \setminus \{0\}$, then
$\|\widehat{B_\mu^n}\|_{\ell^\infty}^{-1} - \prod_{j=1}^m \|\mu_j\|^n \le \Phi(\mu, \dots, \mu)$
for every $n \in \mathbb{N}$. -/
theorem remark9_gmpPhi_ge_inv_sub {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_ne : ∀ i, μ i ≠ 0) (n : ℕ) :
    1 / blaschkeFourierLinfty μ n - ∏ j : Fin m, ‖μ j‖ ^ n ≤
      gmpPhi (TauCeti.repeatTuple μ n) := by
  rw [gmpPhi_def]
  refine le_csInf (gmpPhi_set_nonempty (TauCeti.repeatTuple_mem_ball hμ_ball n)) ?_
  rintro t ⟨a, ha_sum, ha0, hvan, rfl⟩
  obtain ⟨g, hg_sum, hg_eq⟩ :=
    Complex.exists_wiener_div_finiteBlaschkeProd (TauCeti.repeatTuple_mem_ball hμ_ball n)
      ha_sum hvan
  let φ := TauCeti.blaschkeBoundaryMultiplier (TauCeti.repeatTuple μ n)
    (TauCeti.repeatTuple_mem_ball hμ_ball n)
  let B_H : TauCeti.HardySpace := TauCeti.toeplitz φ (TauCeti.hardyBasis 0)
  have hfa_eq : Complex.wienerToHardySpace a ha_sum =
      TauCeti.toeplitz φ (Complex.wienerToHardySpace g hg_sum) := by
    apply sub_eq_zero.mp; apply (TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ _,
      TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier _ _ _ hz1,
      Complex.diskFunction_wienerToHardySpace, Complex.diskFunction_wienerToHardySpace, hg_eq z hz]
    ring
  let T_iso : TauCeti.HardySpace →ₗᵢ[ℂ] TauCeti.HardySpace :=
    { toLinearMap := (TauCeti.toeplitz φ).toLinearMap
      norm_map' := TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier
        (TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _) }
  have hinner : ⟪B_H, Complex.wienerToHardySpace a ha_sum⟫_ℂ = g 0 := by
    rw [hfa_eq]
    change ⟪T_iso (TauCeti.hardyBasis 0), T_iso (Complex.wienerToHardySpace g hg_sum)⟫_ℂ = g 0
    rw [T_iso.inner_map_map, ← HilbertBasis.repr_apply_apply,
      Complex.hardyBasis_repr_wienerToHardySpace]
  have hg0_norm : ‖g 0‖ = 1 := by
    have h0 := hg_eq 0 (mem_ball_self zero_lt_one)
    rw [Complex.wienerSeries_apply_zero, Complex.wienerSeries_apply_zero, ha0,
      TauCeti.finiteBlaschkeProd_repeatTuple, prod_repeatTuple] at h0
    have hB0 : (Complex.finiteBlaschkeProd μ 0) ^ n = ∏ j : Fin m, (-(μ j)) ^ n := by
      rw [Complex.finiteBlaschkeProd_apply, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [Complex.blaschkeFactor_def]
    have hnorm_eq := congrArg norm h0
    rw [hB0, norm_mul, norm_prod, norm_prod] at hnorm_eq
    have hprod_pos : 0 < ∏ j : Fin m, ‖μ j‖ ^ n :=
      Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr (hμ_ne j)) n
    simp_rw [norm_pow, norm_neg] at hnorm_eq
    exact (mul_left_cancel₀ hprod_pos.ne' (by rw [mul_one]; exact hnorm_eq)).symm
  have hparseval := Complex.norm_inner_wienerToHardySpace_le B_H ha_sum
  have hsup : (⨆ k : ℕ, ‖TauCeti.hardyBasis.repr B_H k‖) = blaschkeFourierLinfty μ n := by
    rw [blaschkeFourierLinfty_def]
    exact iSup_congr fun k ↦ by rw [hardyBasis_repr_toeplitz_blaschke_zero hμ_ball n k]
  rw [hinner, hg0_norm, hsup] at hparseval
  have hwiener_ge : 1 / blaschkeFourierLinfty μ n ≤ Complex.wienerNorm a :=
    (div_le_iff₀ (blaschkeFourierLinfty_pos hμ_ball n)).mpr hparseval
  have hsplit : Complex.wienerNorm a = (∏ j : Fin m, ‖μ j‖ ^ n) + ∑' k : ℕ, ‖a (k + 1)‖ := by
    rw [Complex.wienerNorm_def, ha_sum.tsum_eq_zero_add, ha0, prod_repeatTuple, norm_prod]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ norm_pow _ _
  linarith

/-- Elementary lower bound for `gmpPhi (TauCeti.repeatTuple μ n)` when $m > 0$, $n \ge 1$, and
all $\mu_j \in B(0, 1)$: $\prod_{j=1}^m \|\mu_j\|^n \le \Phi(\mu, \dots, \mu)$. -/
theorem prod_norm_le_gmpPhi_repeatTuple {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ∏ j : Fin m, ‖μ j‖ ^ n ≤ gmpPhi (TauCeti.repeatTuple μ n) := by
  rw [gmpPhi_def]
  refine le_csInf (gmpPhi_set_nonempty (TauCeti.repeatTuple_mem_ball hμ_ball n)) ?_
  rintro t ⟨a, ha_sum, ha0, hvan, rfl⟩
  let idx₀ : Fin (m * n) := ⟨0, Nat.mul_pos hm hn⟩
  let w : ℂ := TauCeti.repeatTuple μ n idx₀
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := TauCeti.repeatTuple_mem_ball hμ_ball n idx₀
  have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw_ball).le
  have hfw : Complex.wienerSeries a w = 0 := by
    have hcard : 0 < (by classical exact
        (Finset.univ.filter fun idx : Fin (m * n) ↦ TauCeti.repeatTuple μ n idx = w).card) := by
      classical exact Finset.card_pos.mpr ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    simpa using hvan w hw_ball 0 hcard
  have hsum_w := Complex.summable_norm_wienerSeries_term ha_sum hw1
  have hsplit := hsum_w.of_norm.tsum_eq_zero_add
  rw [← Complex.wienerSeries_def, hfw, pow_zero, mul_one] at hsplit
  have ha0_eq : a 0 = -(∑' k : ℕ, a (k + 1) * w ^ (k + 1)) := by linear_combination -hsplit
  have htail_norm : Summable fun k : ℕ ↦ ‖a (k + 1) * w ^ (k + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum_w
  calc ∏ j : Fin m, ‖μ j‖ ^ n
      = ‖a 0‖ := by
        rw [ha0, prod_repeatTuple, norm_prod]
        exact Finset.prod_congr rfl fun j _ ↦ (norm_pow _ _).symm
    _ = ‖∑' k : ℕ, a (k + 1) * w ^ (k + 1)‖ := by rw [ha0_eq, norm_neg]
    _ ≤ ∑' k : ℕ, ‖a (k + 1) * w ^ (k + 1)‖ := norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' k : ℕ, ‖a (k + 1)‖ := htail_norm.tsum_le_tsum (fun k ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw1))
      ((summable_nat_add_iff 1).mpr ha_sum)

/-- Strict positivity of `gmpPhi (TauCeti.repeatTuple μ n)` for $m > 0$, $n \ge 1$, and nonzero
$\mu_j \in B(0, 1)$. -/
theorem gmpPhi_repeatTuple_pos {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_ne : ∀ i, μ i ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < gmpPhi (TauCeti.repeatTuple μ n) :=
  (Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr (hμ_ne j)) n).trans_le
    (prod_norm_le_gmpPhi_repeatTuple hm hμ_ball hn)

/-- **Lower bound for the Gluskin–Meyer–Pajor functional $\Phi$**: for any nonempty tuple of
nonzero points $\mu_1, \dots, \mu_m \in B(0, 1)$, there exists $c > 0$ such that for all $n \ge 1$,
$c n^{1/N} \le \Phi(\mu_1, \dots, \mu_1, \dots, \mu_m, \dots, \mu_m)$, where
$N = \mathrm{blaschkeMaxOrder}\,\mu$. -/
theorem gmpPhi_repeatTuple_lower_bound {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_ne : ∀ i, μ i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ ((1 : ℝ) / (blaschkeMaxOrder μ : ℝ)) ≤
        gmpPhi (TauCeti.repeatTuple μ n) := by
  have hne : ∃ j, μ j ≠ 0 := ⟨⟨0, hm⟩, hμ_ne ⟨0, hm⟩⟩
  obtain ⟨C, hC_pos, hC_bd⟩ := blaschkeFourierLinfty_upper_bound hμ_ball hne
  let N : ℕ := blaschkeMaxOrder μ
  have hN3 : 3 ≤ N := three_le_blaschkeMaxOrder hμ_ball hne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (1 : ℝ) ((2 * C) ^ N))
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN₀)
  let c_large : ℝ := (2 * C)⁻¹
  let c_small : ℝ := (∏ j : Fin m, ‖μ j‖ ^ N₀) / ((N₀ : ℝ) ^ ((1 : ℝ) / (N : ℝ)))
  have hc_small_pos : 0 < c_small := div_pos
    (Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr (hμ_ne j)) N₀)
    (Real.rpow_pos_of_pos hN₀_pos _)
  refine ⟨min c_large c_small, lt_min (inv_pos.mpr (by positivity)) hc_small_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hn_ge : N₀ ≤ n
  · have h2C_le : 2 * C ≤ (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
      calc 2 * C = ((2 * C) ^ N) ^ ((1 : ℝ) / (N : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hN_pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_le_rpow (by positivity)
            (((le_max_right (1 : ℝ) _).trans hN₀).trans (Nat.cast_le.mpr hn_ge)) (by positivity)
    have hinv_ge : C⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ 1 / blaschkeFourierLinfty μ n := by
      have hrpow_inv :
          (C * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)))⁻¹ = C⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [mul_inv, neg_div, Real.rpow_neg hn_pos.le, inv_inv]
      rw [one_div (blaschkeFourierLinfty μ n), ← hrpow_inv]
      exact inv_anti₀ (blaschkeFourierLinfty_pos hμ_ball n) (hC_bd n hn)
    have hprod_le_one : ∏ j : Fin m, ‖μ j‖ ^ n ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (norm_nonneg _) n)
        (fun j _ ↦ pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hμ_ball j)).le)
    have h1_le : 1 ≤ c_large * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
      calc (1 : ℝ) = c_large * (2 * C) := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ c_large * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h2C_le (by positivity)
    have h2 : C⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) =
        2 * (c_large * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ))) := by
      dsimp only [c_large]; field_simp [hC_pos.ne']
    calc min c_large c_small * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ))
        ≤ c_large * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ 1 / blaschkeFourierLinfty μ n - ∏ j : Fin m, ‖μ j‖ ^ n := by linarith
      _ ≤ gmpPhi (TauCeti.repeatTuple μ n) := remark9_gmpPhi_ge_inv_sub hμ_ball hμ_ne n
  · have hn_le : n ≤ N₀ := le_of_not_ge hn_ge
    calc min c_large c_small * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ))
        ≤ c_small * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ c_small * (N₀ : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr hn_le) (by positivity)) hc_small_pos.le
      _ = ∏ j : Fin m, ‖μ j‖ ^ N₀ :=
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN₀_pos _).ne'
      _ ≤ ∏ j : Fin m, ‖μ j‖ ^ n := Finset.prod_le_prod₀
          (fun j _ ↦ pow_nonneg (norm_nonneg _) N₀) fun j _ ↦
            pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp (hμ_ball j)).le hn_le
      _ ≤ gmpPhi (TauCeti.repeatTuple μ n) := prod_norm_le_gmpPhi_repeatTuple hm hμ_ball hn

/-- **Operator-theoretic counterexamples to Schäffer's conjecture and growth of $\Phi$**:
for distinct nonzero poles $\mu_1, \dots, \mu_m \in B(0, 1)$ ($m > 0$) repeated $n$ times,
there exists an integer $N \ge 3$ (namely $N = \mathrm{blaschkeMaxOrder}\,\mu$) such that
both $\|\det S\| \cdot \|S^{-1}\|_{\ell^\infty_A \to \ell^\infty_A} \gtrsim n^{1/N}$ and
$\Phi(\mu_1, \dots, \mu_1, \dots, \mu_m, \dots, \mu_m) \gtrsim n^{1/N}$ hold for all $n \ge 1$. -/
theorem theorem_three_operator_theory {m : ℕ} (hm : 0 < m) {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) :
    ∃ N : ℕ, 3 ≤ N ∧ N = blaschkeMaxOrder μ ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤
          ‖LinearMap.det (modelBackwardShiftLinftyA (TauCeti.repeatTuple μ n)
            (TauCeti.repeatTuple_mem_ball hμ_ball n)).toLinearMap‖ *
          ‖(modelBackwardShiftLinftyAEquiv hμ_ball hμ_inj hμ_ne n).symm.toContinuousLinearMap‖) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
        c₂ * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ gmpPhi (TauCeti.repeatTuple μ n)) :=
  ⟨blaschkeMaxOrder μ,
    three_le_blaschkeMaxOrder hμ_ball ⟨⟨0, hm⟩, hμ_ne ⟨0, hm⟩⟩,
    rfl,
    norm_det_mul_opNorm_inv_lower_bound hm hμ_ball hμ_inj hμ_ne,
    gmpPhi_repeatTuple_lower_bound hm hμ_ball hμ_ne⟩

end Papers.arxiv_2401_17520
