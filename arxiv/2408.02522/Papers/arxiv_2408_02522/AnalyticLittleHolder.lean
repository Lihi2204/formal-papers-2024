/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.Little
public import PaperLib.Analysis.Holder.Extension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Topology.MetricSpace.Holder

/-!
# Analytic Little Hölder Algebras and Bounded Point Derivations

Formalization of Section 2 of Stephen Deterding,
*An Approximate Taylor Theorem for Analytic Lipschitz Functions* (`arXiv:2408.02522`):

1. **Analytic little Hölder Banach algebra `AnalyticLittleHolder`**:
   for `U : Set ℂ` and `α : ℝ≥0`, `AnalyticLittleHolder U α` consists of elements
   `f ∈ TauCeti.HolderSpace.littleHolder α U ℂ` whose zero-extension to `ℂ` is complex
   differentiable on `U`, equipped with the `‖f‖'_{Lip_α(U)} + sup_U |f|` norm (`norm_def`,
   `norm_eq_seminorm_add_iSup`), unital commutative normed `ℂ`-algebra structure, scalar tower
   `IsScalarTower ℝ ℂ`, and completeness when `U` is open (`completeSpace_of_isOpen`).
2. **Canonical extension to `closure U` and global extension**:
   for `0 < α`, `AnalyticLittleHolder.evalClosure` extends `f` isometrically to
   `closure U` via `HolderSpace.denseExtend`, preserving algebraic operations, the Hölder
   modulus, the uniform bound, and little-Hölder regularity, and when `U.Nonempty` and `0 < α < 1`,
   `exists_littleHolder_global_extension` extends `f` to `TauCeti.HolderSpace.littleHolder α ℂ ℂ`.
3. **Bounded point derivations**:
   `iteratedDeriv_eq_of_eqOn_open` proves boundary derivatives at `x ∈ frontier U` depend
   only on `f|_U`; `AdmitsBoundedPointDerivationAt` defines `t`-th order bounded point
   derivations; and `AdmitsBoundedPointDerivationAt.of_le` proves downward closure (`j ≤ t`)
   on bounded open sets for `0 < α < 1`.
4. **Concrete witness**:
   on the punctured open unit disc `Metric.ball (0 : ℂ) 1 \ {0}`, `0` lies on the frontier,
   every order `t : ℕ` admits a bounded point derivation at `0` with constant `t ! * 2 ^ t`
   (`admitsBoundedPointDerivationAt_puncturedBall`), and `z ↦ (z - 2)⁻¹` furnishes a
   non-polynomial inhabitant of `AnalyticLittleHolder (Metric.ball (0 : ℂ) 1 \ {0}) (1 / 2)`.

## Main declarations

* `AnalyticLittleHolder`, `AnalyticLittleHolder.norm_def`,
  `AnalyticLittleHolder.norm_eq_seminorm_add_iSup`,
  `AnalyticLittleHolder.completeSpace_of_isOpen`: the normed `ℂ`-algebra of analytic
  little `α`-Hölder functions on `U` and its Banach completeness on open sets.
* `AnalyticLittleHolder.evalClosure`, `AnalyticLittleHolder.evalClosure_of_mem_U`,
  `AnalyticLittleHolder.holderWith_evalClosure_closure`,
  `AnalyticLittleHolder.norm_evalClosure_sub_le`, `AnalyticLittleHolder.norm_evalClosure_le`,
  `AnalyticLittleHolder.evalClosure_mem_littleHolder`,
  `AnalyticLittleHolder.exists_littleHolder_global_extension`: canonical closure extension
  and global `littleHolder α ℂ ℂ` extension.
* `iteratedDeriv_eq_of_eqOn_open`, `AdmitsBoundedPointDerivationAt`,
  `AdmitsBoundedPointDerivationAt.of_le`: boundary derivative invariance, bounded point
  derivations, and downward order closure.
* `admitsBoundedPointDerivationAt_puncturedBall`, `puncturedBallInvSubTwo`: concrete
  punctured-disc witness.

## Source correspondence

* `main.tex` (`Section 2`, lines 144–189):
  `AnalyticLittleHolder`, `AnalyticLittleHolder.norm_eq_seminorm_add_iSup`,
  `AnalyticLittleHolder.evalClosure`, `AdmitsBoundedPointDerivationAt`,
  `AdmitsBoundedPointDerivationAt.of_le`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal Nat Real BoundedContinuousFunction

namespace Papers.arxiv_2408_02522

/-! ### 1. Carrier and Banach algebra structure on `AnalyticLittleHolder` -/

/-- Analytic little `α`-Hölder functions on `U ⊆ ℂ`: bounded `α`-Hölder functions in
`TauCeti.HolderSpace.littleHolder α U ℂ` whose zero-extension to `ℂ` is complex differentiable on
`U`. -/
structure AnalyticLittleHolder (U : Set ℂ) (α : ℝ≥0) where
  /-- The underlying bounded `α`-Hölder function on `U`. -/
  toHolder : TauCeti.HolderSpace α U ℂ
  /-- Membership in the little `α`-Hölder subspace on `U`. -/
  mem_littleHolder' : toHolder ∈ TauCeti.HolderSpace.littleHolder α U ℂ
  /-- Complex differentiability on `U` of the zero-extension of `toHolder`. -/
  differentiableOn' :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ @dite ℂ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ toHolder ⟨z, hz⟩)
        (fun _ ↦ 0)) U

namespace AnalyticLittleHolder

variable {U : Set ℂ} {α : ℝ≥0}

instance : CoeFun (AnalyticLittleHolder U α) fun _ ↦ U → ℂ where
  coe f := f.toHolder

/-- The underlying `HolderSpace` map agrees pointwise with the coercion to `U → ℂ`. -/
@[simp]
theorem coe_toHolder (f : AnalyticLittleHolder U α) : (f.toHolder : U → ℂ) = f := rfl

/-- The underlying map `toHolder` is injective. -/
theorem toHolder_injective :
    Function.Injective (toHolder : AnalyticLittleHolder U α → TauCeti.HolderSpace α U ℂ)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two analytic little Hölder functions are equal when they agree pointwise on `U`. -/
@[ext]
theorem ext {f g : AnalyticLittleHolder U α} (h : ∀ z : U, f z = g z) : f = g :=
  toHolder_injective (TauCeti.HolderSpace.ext h)

/-- Every element of `AnalyticLittleHolder U α` lies in `TauCeti.HolderSpace.littleHolder α U ℂ`. -/
theorem mem_littleHolder (f : AnalyticLittleHolder U α) :
    f.toHolder ∈ TauCeti.HolderSpace.littleHolder α U ℂ :=
  f.mem_littleHolder'

/-- The zero-extension of `f : AnalyticLittleHolder U α` to `ℂ` is complex differentiable on `U`. -/
theorem differentiableOn (f : AnalyticLittleHolder U α) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ @dite ℂ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ f ⟨z, hz⟩)
        (fun _ ↦ 0)) U :=
  f.differentiableOn'

private lemma mem_littleHolderSubalgebra_coe (f : AnalyticLittleHolder U α) :
    f.toHolder ∈ TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ :=
  TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
    (TauCeti.HolderSpace.mem_littleHolder_iff.1 f.mem_littleHolder)

instance : Zero (AnalyticLittleHolder U α) :=
  ⟨⟨0, (TauCeti.HolderSpace.littleHolder α U ℂ).zero_mem, by
    refine (differentiableOn_const 0).congr fun z hz ↦ ?_
    simp [dite_eq_left hz]⟩⟩

instance : One (AnalyticLittleHolder U α) :=
  ⟨⟨1, TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        (TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ).one_mem),
    by
      refine (differentiableOn_const 1).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : Add (AnalyticLittleHolder U α) :=
  ⟨fun f g ↦ ⟨f.toHolder + g.toHolder,
    (TauCeti.HolderSpace.littleHolder α U ℂ).add_mem f.mem_littleHolder g.mem_littleHolder, by
      refine (f.differentiableOn'.add g.differentiableOn').congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : Neg (AnalyticLittleHolder U α) :=
  ⟨fun f ↦ ⟨-f.toHolder, (TauCeti.HolderSpace.littleHolder α U ℂ).neg_mem f.mem_littleHolder, by
      refine f.differentiableOn'.neg.congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : Sub (AnalyticLittleHolder U α) :=
  ⟨fun f g ↦ ⟨f.toHolder - g.toHolder,
    (TauCeti.HolderSpace.littleHolder α U ℂ).sub_mem f.mem_littleHolder g.mem_littleHolder, by
      refine (f.differentiableOn'.sub g.differentiableOn').congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : Mul (AnalyticLittleHolder U α) :=
  ⟨fun f g ↦ ⟨f.toHolder * g.toHolder,
    TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        ((TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ).mul_mem
          (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
            (TauCeti.HolderSpace.mem_littleHolder_iff.1 f.mem_littleHolder))
          (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
            (TauCeti.HolderSpace.mem_littleHolder_iff.1 g.mem_littleHolder)))), by
      refine (f.differentiableOn'.mul g.differentiableOn').congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : SMul ℕ (AnalyticLittleHolder U α) :=
  ⟨fun n f ↦ ⟨n • f.toHolder,
    (TauCeti.HolderSpace.littleHolder α U ℂ).nsmul_mem f.mem_littleHolder n, by
      refine (f.differentiableOn'.const_smul (n : ℂ)).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : SMul ℤ (AnalyticLittleHolder U α) :=
  ⟨fun n f ↦ ⟨n • f.toHolder, by
      rw [← Int.cast_smul_eq_zsmul ℝ n f.toHolder]
      exact (TauCeti.HolderSpace.littleHolder α U ℂ).smul_mem (n : ℝ) f.mem_littleHolder, by
      refine (f.differentiableOn'.const_smul (n : ℂ)).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : NatCast (AnalyticLittleHolder U α) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace α U ℂ),
    TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        (natCast_mem (TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ) n)), by
      refine (differentiableOn_const (n : ℂ)).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : IntCast (AnalyticLittleHolder U α) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace α U ℂ),
    TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        (intCast_mem (TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ) n)), by
      refine (differentiableOn_const (n : ℂ)).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

instance : Pow (AnalyticLittleHolder U α) ℕ :=
  ⟨fun f n ↦ ⟨f.toHolder ^ n,
    TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        ((TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ).pow_mem
          (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
            (TauCeti.HolderSpace.mem_littleHolder_iff.1 f.mem_littleHolder)) n)), by
      refine (f.differentiableOn'.pow n).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

theorem toHolder_zero : (0 : AnalyticLittleHolder U α).toHolder = 0 := rfl
theorem toHolder_one : (1 : AnalyticLittleHolder U α).toHolder = 1 := rfl
theorem toHolder_add (f g : AnalyticLittleHolder U α) :
    (f + g).toHolder = f.toHolder + g.toHolder := rfl
theorem toHolder_neg (f : AnalyticLittleHolder U α) : (-f).toHolder = -f.toHolder := rfl
theorem toHolder_sub (f g : AnalyticLittleHolder U α) :
    (f - g).toHolder = f.toHolder - g.toHolder := rfl
theorem toHolder_mul (f g : AnalyticLittleHolder U α) :
    (f * g).toHolder = f.toHolder * g.toHolder := rfl
theorem toHolder_nsmul (n : ℕ) (f : AnalyticLittleHolder U α) :
    (n • f).toHolder = n • f.toHolder := rfl
theorem toHolder_zsmul (n : ℤ) (f : AnalyticLittleHolder U α) :
    (n • f).toHolder = n • f.toHolder := rfl
theorem toHolder_natCast (n : ℕ) :
    (n : AnalyticLittleHolder U α).toHolder = n := rfl
theorem toHolder_intCast (n : ℤ) :
    (n : AnalyticLittleHolder U α).toHolder = n := rfl
theorem toHolder_pow (f : AnalyticLittleHolder U α) (n : ℕ) :
    (f ^ n).toHolder = f.toHolder ^ n := rfl

@[simp] theorem zero_apply (z : U) : (0 : AnalyticLittleHolder U α) z = 0 := by
  change (0 : AnalyticLittleHolder U α).toHolder z = 0
  simp [toHolder_zero]
@[simp] theorem one_apply (z : U) : (1 : AnalyticLittleHolder U α) z = 1 := by
  change (1 : AnalyticLittleHolder U α).toHolder z = 1
  simp [toHolder_one]
@[simp] theorem add_apply (f g : AnalyticLittleHolder U α) (z : U) :
    (f + g) z = f z + g z := by
  change (f + g).toHolder z = f.toHolder z + g.toHolder z
  simp [toHolder_add]
@[simp] theorem neg_apply (f : AnalyticLittleHolder U α) (z : U) : (-f) z = -f z := by
  change (-f).toHolder z = -f.toHolder z
  simp [toHolder_neg]
@[simp] theorem sub_apply (f g : AnalyticLittleHolder U α) (z : U) :
    (f - g) z = f z - g z := by
  change (f - g).toHolder z = f.toHolder z - g.toHolder z
  simp [toHolder_sub]
@[simp] theorem mul_apply (f g : AnalyticLittleHolder U α) (z : U) :
    (f * g) z = f z * g z := by
  change (f * g).toHolder z = f.toHolder z * g.toHolder z
  simp [toHolder_mul]

instance : CommRing (AnalyticLittleHolder U α) :=
  Function.Injective.commRing toHolder toHolder_injective
    toHolder_zero toHolder_one toHolder_add toHolder_mul toHolder_neg toHolder_sub
    (fun n f ↦ toHolder_nsmul n f) (fun n f ↦ toHolder_zsmul n f)
    (fun f n ↦ toHolder_pow f n) toHolder_natCast toHolder_intCast

noncomputable instance : NormedCommRing (AnalyticLittleHolder U α) :=
  NormedCommRing.induced (AnalyticLittleHolder U α) (TauCeti.HolderSpace α U ℂ)
    ({ toFun := toHolder
       map_one' := toHolder_one
       map_mul' := toHolder_mul
       map_zero' := toHolder_zero
       map_add' := toHolder_add } : AnalyticLittleHolder U α →+* TauCeti.HolderSpace α U ℂ)
    toHolder_injective

/-- The norm on `AnalyticLittleHolder U α` is the `HolderSpace` norm `‖f.toHolder‖`. -/
theorem norm_def (f : AnalyticLittleHolder U α) : ‖f‖ = ‖f.toHolder‖ := by
  rfl

/-- The norm on `AnalyticLittleHolder U α` decomposes as the `α`-Hölder seminorm plus the
uniform supremum norm `‖f‖'_{Lip_α(U)} + sup_U |f|`. -/
theorem norm_eq_seminorm_add_iSup (f : AnalyticLittleHolder U α) :
    ‖f‖ = (_root_.nnHolderNorm α (f : U → ℂ) : ℝ) + ⨆ z : U, ‖f z‖ := by
  rw [norm_def, TauCeti.HolderSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm,
    add_comm, TauCeti.HolderSpace.coe_toBoundedContinuousFunction, coe_toHolder]

instance : SMul ℂ (AnalyticLittleHolder U α) :=
  ⟨fun c f ↦ ⟨TauCeti.HolderSpace.const c * f.toHolder,
    TauCeti.HolderSpace.mem_littleHolder_iff.2
      (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.1
        ((TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ).mul_mem
          (by
            rw [TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
            have hcoe : (TauCeti.HolderSpace.const (α := α) (X := U) c : U → ℂ) = fun _ ↦ c :=
              funext (TauCeti.HolderSpace.const_apply c)
            rw [hcoe]
            exact TauCeti.memLittleHolder_const c)
          (TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
            (TauCeti.HolderSpace.mem_littleHolder_iff.1 f.mem_littleHolder)))), by
      refine (f.differentiableOn'.const_smul c).congr fun z hz ↦ ?_
      simp [dite_eq_left hz]⟩⟩

theorem toHolder_smul (c : ℂ) (f : AnalyticLittleHolder U α) :
    (c • f).toHolder = TauCeti.HolderSpace.const c * f.toHolder := rfl

@[simp]
theorem smul_apply (c : ℂ) (f : AnalyticLittleHolder U α) (z : U) :
    (c • f) z = c * f z := by
  change (c • f).toHolder z = c * f.toHolder z
  simp [toHolder_smul]

instance : Algebra ℂ (AnalyticLittleHolder U α) where
  algebraMap :=
    { toFun c := ⟨TauCeti.HolderSpace.const c, by
          rw [TauCeti.HolderSpace.mem_littleHolder_iff]
          have hcoe : (TauCeti.HolderSpace.const (α := α) (X := U) c : U → ℂ) = fun _ ↦ c :=
            funext (TauCeti.HolderSpace.const_apply c)
          rw [hcoe]
          exact TauCeti.memLittleHolder_const c, by
          refine (differentiableOn_const c).congr fun z hz ↦ ?_
          simp [dite_eq_left hz]⟩
      map_one' := by
        ext z
        change (TauCeti.HolderSpace.const 1 : TauCeti.HolderSpace α U ℂ) z = _
        simp
      map_mul' c d := by
        ext z
        change (TauCeti.HolderSpace.const (c * d) : TauCeti.HolderSpace α U ℂ) z = _
        simp
      map_zero' := by
        ext z
        change (TauCeti.HolderSpace.const 0 : TauCeti.HolderSpace α U ℂ) z = _
        simp
      map_add' c d := by
        ext z
        change (TauCeti.HolderSpace.const (c + d) : TauCeti.HolderSpace α U ℂ) z = _
        simp }
  commutes' c f := by ext z; simp [mul_comm]
  smul_def' c f := by ext z; simp [TauCeti.HolderSpace.const_apply]

@[simp]
theorem algebraMap_apply (c : ℂ) (z : U) :
    algebraMap ℂ (AnalyticLittleHolder U α) c z = c := by
  change TauCeti.HolderSpace.const (α := α) (X := U) c z = c
  simp

theorem toHolder_algebraMap (c : ℂ) :
    (algebraMap ℂ (AnalyticLittleHolder U α) c).toHolder = TauCeti.HolderSpace.const c := rfl

noncomputable instance : NormedAlgebra ℂ (AnalyticLittleHolder U α) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toHolder_smul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (TauCeti.HolderSpace.norm_const_le c) (norm_nonneg _))

instance : SMul ℝ (AnalyticLittleHolder U α) :=
  ⟨fun r f ↦ (r : ℂ) • f⟩

@[simp]
theorem real_smul_apply (r : ℝ) (f : AnalyticLittleHolder U α) (z : U) :
    (r • f) z = r • f z := by
  change ((r : ℂ) • f) z = r • f z
  rw [smul_apply, Complex.real_smul]

instance : IsScalarTower ℝ ℂ (AnalyticLittleHolder U α) where
  smul_assoc r c f := by
    ext z
    simp [Complex.real_smul, mul_assoc]

/-- When `U ⊆ ℂ` is open, `AnalyticLittleHolder U α` is a complete Banach algebra. -/
theorem completeSpace_of_isOpen (hU : IsOpen U) : CompleteSpace (AnalyticLittleHolder U α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hisom : Isometry (toHolder : AnalyticLittleHolder U α → TauCeti.HolderSpace α U ℂ) :=
    fun _ _ ↦ rfl
  have hu_holder : CauchySeq (fun n ↦ (u n).toHolder) :=
    hisom.uniformContinuous.comp_cauchySeq hu
  obtain ⟨F, hF_tend⟩ := cauchySeq_tendsto_of_complete hu_holder
  have hF_mem : F ∈ TauCeti.HolderSpace.littleHolder α U ℂ :=
    TauCeti.HolderSpace.isClosed_littleHolder.mem_of_tendsto hF_tend
      (Eventually.of_forall fun n ↦ (u n).mem_littleHolder)
  let zeroExt (h : TauCeti.HolderSpace α U ℂ) (z : ℂ) : ℂ :=
    @dite ℂ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ h ⟨z, hz⟩) (fun _ ↦ 0)
  have hunif : TendstoUniformlyOn (fun n ↦ zeroExt (u n).toHolder) (zeroExt F) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hF_tend ε hε] with n hn z hz
    simp only [zeroExt, dite_eq_left hz]
    rw [dist_comm, dist_eq_norm]
    have hpt : ‖(u n).toHolder ⟨z, hz⟩ - F ⟨z, hz⟩‖ ≤ ‖(u n).toHolder - F‖ :=
      ((u n).toHolder - F).norm_apply_le ⟨z, hz⟩
    exact hpt.trans_lt (by simpa [dist_eq_norm] using hn)
  have hF_diff : DifferentiableOn ℂ (zeroExt F) U :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (u n).differentiableOn') hU
  refine ⟨⟨F, hF_mem, hF_diff⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hF_tend ⊢
  intro ε hε
  filter_upwards [hF_tend ε hε] with n hn
  change dist (u n).toHolder F < ε
  exact hn

instance [Fact (IsOpen U)] : CompleteSpace (AnalyticLittleHolder U α) :=
  completeSpace_of_isOpen Fact.out

/-! ### 2. Canonical extension to `closure U` and global little-Hölder extension -/

section Extension

/-- Canonical extension of `f : AnalyticLittleHolder U α` (`0 < α`) to `closure U` (and `0` off
`closure U`), obtained via `HolderSpace.denseExtend`. -/
def evalClosure (hα0 : 0 < α) (f : AnalyticLittleHolder U α) (z : ℂ) : ℂ :=
  @dite ℂ (z ∈ closure U) (Classical.propDecidable _)
    (fun hz ↦ (HolderSpace.denseExtend hα0 U f.toHolder) ⟨z, hz⟩) (fun _ ↦ 0)

/-- On `U`, `evalClosure` agrees with `f`. -/
@[simp]
theorem evalClosure_of_mem_U (f : AnalyticLittleHolder U α) (hα0 : 0 < α)
    {z : ℂ} (hz : z ∈ U) :
    f.evalClosure hα0 z = f ⟨z, hz⟩ := by
  rw [evalClosure, dite_eq_left (subset_closure hz), HolderSpace.denseExtend_apply_mem]

/-- Off `closure U`, `evalClosure` vanishes. -/
@[simp]
theorem evalClosure_of_notMem_closure (f : AnalyticLittleHolder U α) (hα0 : 0 < α)
    {z : ℂ} (hz : z ∉ closure U) :
    f.evalClosure hα0 z = 0 := by
  rw [evalClosure, dite_eq_right hz]

/-- If `g : TauCeti.HolderSpace α (closure U) ℂ` agrees with `f` on `U`, then `f.evalClosure hα0`
agrees with `g` everywhere on `closure U`. -/
theorem evalClosure_eq_of_eqOn (f : AnalyticLittleHolder U α) (hα0 : 0 < α)
    {g : TauCeti.HolderSpace α (closure U) ℂ}
    (hg : ∀ {z : ℂ} (hz : z ∈ U), g ⟨z, subset_closure hz⟩ = f ⟨z, hz⟩)
    {z : ℂ} (hz : z ∈ closure U) :
    f.evalClosure hα0 z = g ⟨z, hz⟩ := by
  rw [evalClosure, dite_eq_left hz, HolderSpace.denseExtend_eq_of_eqOn hα0 U f.toHolder hg]

@[simp]
theorem evalClosure_zero (hα0 : 0 < α) (z : ℂ) :
    (0 : AnalyticLittleHolder U α).evalClosure hα0 z = 0 := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz, toHolder_zero, map_zero]
    simp
  · rw [evalClosure_of_notMem_closure _ hα0 hz]

@[simp]
theorem evalClosure_one (hα0 : 0 < α) {z : ℂ} (hz : z ∈ closure U) :
    (1 : AnalyticLittleHolder U α).evalClosure hα0 z = 1 := by
  rw [evalClosure, dite_eq_left hz, toHolder_one, HolderSpace.denseExtend_one]
  simp

@[simp]
theorem evalClosure_add (f g : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    (f + g).evalClosure hα0 z = f.evalClosure hα0 z + g.evalClosure hα0 z := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz,
      toHolder_add, map_add]
    simp
  · simp [evalClosure_of_notMem_closure _ hα0 hz]

@[simp]
theorem evalClosure_sub (f g : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    (f - g).evalClosure hα0 z = f.evalClosure hα0 z - g.evalClosure hα0 z := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz,
      toHolder_sub, map_sub]
    simp
  · simp [evalClosure_of_notMem_closure _ hα0 hz]

@[simp]
theorem evalClosure_mul (f g : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    (f * g).evalClosure hα0 z = f.evalClosure hα0 z * g.evalClosure hα0 z := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz,
      toHolder_mul, HolderSpace.denseExtend_mul]
    simp
  · simp [evalClosure_of_notMem_closure _ hα0 hz]

@[simp]
theorem evalClosure_smul (c : ℂ) (f : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    (c • f).evalClosure hα0 z = c * f.evalClosure hα0 z := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz, evalClosure, dite_eq_left hz, toHolder_smul,
      HolderSpace.denseExtend_const_mul]
    simp
  · simp [evalClosure_of_notMem_closure _ hα0 hz]

/-- On `closure U`, `evalClosure` is `α`-Hölder with the exact `HolderSpace` seminorm of
`f.toHolder`. -/
theorem holderWith_evalClosure_closure (f : AnalyticLittleHolder U α) (hα0 : 0 < α) :
    HolderWith (_root_.nnHolderNorm α (f.toHolder : U → ℂ)) α
      (fun z : closure U ↦ f.evalClosure hα0 z.1) := by
  have hfun :
      (fun z : closure U ↦ f.evalClosure hα0 z.1) =
        (HolderSpace.denseExtend hα0 U f.toHolder : closure U → ℂ) := by
    ext z
    rw [evalClosure, dite_eq_left z.2]
  rw [hfun, ← HolderSpace.nnHolderNorm_denseExtend hα0 U f.toHolder]
  exact (HolderSpace.denseExtend hα0 U f.toHolder).holderWith

/-- Quantitative `α`-Hölder increment bound for `evalClosure` on `closure U`. -/
theorem norm_evalClosure_sub_le (f : AnalyticLittleHolder U α) (hα0 : 0 < α)
    {z w : ℂ} (hz : z ∈ closure U) (hw : w ∈ closure U) :
    ‖f.evalClosure hα0 z - f.evalClosure hα0 w‖ ≤
      (_root_.nnHolderNorm α (f.toHolder : U → ℂ) : ℝ) * ‖z - w‖ ^ (α : ℝ) := by
  simpa only [Subtype.dist_eq, dist_eq_norm] using
    (f.holderWith_evalClosure_closure hα0).dist_le ⟨z, hz⟩ ⟨w, hw⟩

/-- Uniform supremum bound for `evalClosure`: `‖f.evalClosure hα0 z‖ ≤ ‖f.toHolder‖_∞`. -/
theorem norm_evalClosure_le (f : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    ‖f.evalClosure hα0 z‖ ≤ ‖f.toHolder.toBoundedContinuousFunction‖ := by
  by_cases hz : z ∈ closure U
  · rw [evalClosure, dite_eq_left hz,
      ← HolderSpace.norm_toBoundedContinuousFunction_denseExtend hα0 U f.toHolder]
    let g := (HolderSpace.denseExtend hα0 U f.toHolder).toBoundedContinuousFunction
    have hle := g.norm_coe_le_norm ⟨z, hz⟩
    simpa [g] using hle
  · rw [evalClosure_of_notMem_closure f hα0 hz, norm_zero]
    exact norm_nonneg _

/-- Norm bound `‖f.evalClosure hα0 z‖ ≤ ‖f‖`. -/
theorem norm_evalClosure_le_norm (f : AnalyticLittleHolder U α) (hα0 : 0 < α) (z : ℂ) :
    ‖f.evalClosure hα0 z‖ ≤ ‖f‖ :=
  (f.norm_evalClosure_le hα0 z).trans
    (f.toHolder.norm_toBoundedContinuousFunction_le.trans_eq (norm_def f).symm)

/-- The dense extension `denseExtend hα0 U f.toHolder` belongs to
`TauCeti.HolderSpace.littleHolder α (closure U) ℂ`. -/
theorem evalClosure_mem_littleHolder (f : AnalyticLittleHolder U α) (hα0 : 0 < α) :
    HolderSpace.denseExtend hα0 U f.toHolder ∈
      TauCeti.HolderSpace.littleHolder α (closure U) ℂ :=
  (HolderSpace.denseExtend_mem_littleHolder_iff hα0 U f.toHolder).2 f.mem_littleHolder

/-- For nonempty `U` and `0 < α < 1`, every `f : AnalyticLittleHolder U α` admits a global
extension `F ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ` that is complex differentiable on `U` and
agrees with `f.evalClosure hα0` everywhere on `closure U`. -/
theorem exists_littleHolder_global_extension (hU : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (f : AnalyticLittleHolder U α) :
    ∃ F : TauCeti.HolderSpace α ℂ ℂ,
      F ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      DifferentiableOn ℂ (F : ℂ → ℂ) U ∧
      ∀ z ∈ closure U, F z = f.evalClosure hα0 z := by
  have hcl : (closure U).Nonempty := ⟨hU.some, subset_closure hU.some_mem⟩
  obtain ⟨F, hF_mem, hF_eq⟩ :=
    HolderSpace.exists_littleHolder_extend_complex hcl hα0 hα1
      (f.evalClosure_mem_littleHolder hα0)
  have hcl_eq : ∀ z ∈ closure U, F z = f.evalClosure hα0 z := fun z hz ↦ by
    rw [hF_eq ⟨z, hz⟩, evalClosure, dite_eq_left hz]
  refine ⟨F, hF_mem, ?_, hcl_eq⟩
  refine f.differentiableOn'.congr fun z hz ↦ ?_
  rw [hcl_eq z (subset_closure hz), evalClosure_of_mem_U f hα0 hz, dite_eq_left hz]

end Extension

end AnalyticLittleHolder

/-! ### 3. Bounded point derivations on `AnalyticLittleHolder` -/

section BoundedPointDerivation

/-- If `U ⊆ ℂ` is open and `x ∈ frontier U`, then any two functions `F₁`, `F₂` holomorphic on open
neighborhoods `V₁`, `V₂` of `U ∪ {x}` that agree on `U` have identical derivatives of all orders
at `x`. -/
theorem iteratedDeriv_eq_of_eqOn_open {U V₁ V₂ : Set ℂ} {x : ℂ} {F₁ F₂ : ℂ → ℂ}
    (hU : IsOpen U) (hx : x ∈ frontier U) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hUV₁ : U ∪ {x} ⊆ V₁) (hUV₂ : U ∪ {x} ⊆ V₂)
    (hF₁ : DifferentiableOn ℂ F₁ V₁) (hF₂ : DifferentiableOn ℂ F₂ V₂)
    (heq : Set.EqOn F₁ F₂ U) (n : ℕ) :
    iteratedDeriv n F₁ x = iteratedDeriv n F₂ x := by
  have hxV : x ∈ V₁ ∩ V₂ := ⟨hUV₁ (Or.inr rfl), hUV₂ (Or.inr rfl)⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV₁.inter hV₂) x hxV
  have hA₁ : AnalyticOnNhd ℂ F₁ (ball x r) :=
    (hF₁.analyticOnNhd hV₁).mono (hball.trans inter_subset_left)
  have hA₂ : AnalyticOnNhd ℂ F₂ (ball x r) :=
    (hF₂.analyticOnNhd hV₂).mono (hball.trans inter_subset_right)
  have hfreq : ∃ᶠ z in 𝓝[≠] x, F₁ z = F₂ z := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨t, ht, htx₀, hts⟩ := mem_nhdsWithin.1 hs
    obtain ⟨z, hzt, hzU⟩ := mem_closure_iff_nhds.1 hx.1 t (ht.mem_nhds htx₀)
    refine ⟨z, hts ⟨hzt, fun hzx ↦ hx.2 ?_⟩, heq hzU⟩
    rwa [hU.interior_eq, ← hzx]
  have heq_ball : Set.EqOn F₁ F₂ (ball x r) :=
    hA₁.eqOn_of_preconnected_of_frequently_eq hA₂ (convex_ball x r).isPreconnected
      (mem_ball_self hr) hfreq
  exact Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (ball_mem_nhds x hr) heq_ball)

/-- `AnalyticLittleHolder U α` admits a bounded point derivation of order `t` at `x` when there
exists a constant `C` such that `‖iteratedDeriv t F x‖ ≤ C * ‖f‖` for every
`f ∈ TauCeti.HolderSpace.littleHolder α U ℂ` extending to a holomorphic function `F` on an open
neighborhood `V` of `U ∪ {x}`. -/
def AdmitsBoundedPointDerivationAt (U : Set ℂ) (α : ℝ≥0) (x : ℂ) (t : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (f : TauCeti.HolderSpace α U ℂ) (V : Set ℂ) (F : ℂ → ℂ),
    f ∈ TauCeti.HolderSpace.littleHolder α U ℂ →
    IsOpen V → U ∪ {x} ⊆ V → DifferentiableOn ℂ F V → (∀ z : U, F z.1 = f z) →
    ‖iteratedDeriv t F x‖ ≤ C * ‖f‖

/-- Characterization of `AdmitsBoundedPointDerivationAt`. -/
theorem admitsBoundedPointDerivationAt_iff {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {t : ℕ} :
    AdmitsBoundedPointDerivationAt U α x t ↔
      ∃ C : ℝ, ∀ (f : TauCeti.HolderSpace α U ℂ) (V : Set ℂ) (F : ℂ → ℂ),
        f ∈ TauCeti.HolderSpace.littleHolder α U ℂ →
        IsOpen V → U ∪ {x} ⊆ V → DifferentiableOn ℂ F V → (∀ z : U, F z.1 = f z) →
        ‖iteratedDeriv t F x‖ ≤ C * ‖f‖ :=
  Iff.rfl

private lemma admitsBoundedPointDerivationAt_pred {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {k : ℕ}
    (_hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (_hα0 : 0 < α) (hα1 : α < 1)
    (_hx : x ∈ frontier U)
    (hk : AdmitsBoundedPointDerivationAt U α x (k + 1)) :
    AdmitsBoundedPointDerivationAt U α x k := by
  obtain ⟨C, hC⟩ := hk
  obtain ⟨R, hRpos, hUR⟩ := hUbd.subset_closedBall_lt 0 x
  let ψ₀ : U → ℂ := fun z ↦ z.1 - x
  have hψ₀_cont : Continuous ψ₀ := continuous_subtype_val.sub continuous_const
  have hψ₀_bound : ∀ z : U, ‖ψ₀ z‖ ≤ R := fun z ↦ by
    have hz : z.1 ∈ closedBall x R := hUR z.2
    rwa [mem_closedBall, dist_eq_norm] at hz
  have hψ₀_lip : LipschitzWith 1 ψ₀ := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    simp [ψ₀]
  have hψ₀_hol : HolderWith (1 + 2 * ⟨R, hRpos.le⟩) α ψ₀ := by
    have h := (hψ₀_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := ⟨R, hRpos.le⟩) (fun z _ ↦ hψ₀_bound z) hα1.le
    simpa using holderOnWith_univ.1 h
  let ψ : TauCeti.HolderSpace α U ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup ψ₀ hψ₀_cont R hψ₀_bound)
      (by
        have hcoe :
            ((BoundedContinuousFunction.ofNormedAddCommGroup ψ₀ hψ₀_cont R hψ₀_bound :
              U →ᵇ ℂ) : U → ℂ) = ψ₀ := by
          ext z
          simp
        rw [hcoe]
        exact hψ₀_hol.memHolder)
  have hψ_mem : ψ ∈ TauCeti.HolderSpace.littleHolder α U ℂ := by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff]
    have hcoe : (ψ : U → ℂ) = ψ₀ := funext fun z ↦ by simp [ψ, ψ₀]
    rw [hcoe]
    exact hψ₀_lip.memLittleHolder hα1
  have hψ_sub : ψ ∈ TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ :=
    TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
      (TauCeti.HolderSpace.mem_littleHolder_iff.1 hψ_mem)
  refine ⟨max C 0 * ‖ψ‖ / ((k : ℝ) + 1), fun f V F hf hV hUV hFV hFf ↦ ?_⟩
  let G : ℂ → ℂ := fun z ↦ (z - x) * F z
  have hGV : DifferentiableOn ℂ G V :=
    (differentiable_id.sub (differentiable_const x)).differentiableOn.mul hFV
  have hf_sub : f ∈ TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ :=
    TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff.2
      (TauCeti.HolderSpace.mem_littleHolder_iff.1 hf)
  have hg_mem : ψ * f ∈ TauCeti.HolderSpace.littleHolder α U ℂ := by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff,
      ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
    exact (TauCeti.HolderSpace.littleHolderSubalgebra α U ℂ).mul_mem hψ_sub hf_sub
  have hGg : ∀ z : U, G z.1 = (ψ * f) z := fun z ↦ by
    simp [G, ψ, ψ₀, hFf z]
  have hbound := hC (ψ * f) V G hg_mem hV hUV hGV hGg
  have hFA : AnalyticAt ℂ F x :=
    (hFV.analyticOnNhd hV) x (hUV (Or.inr rfl))
  have hiter_lin : ∀ i : ℕ,
      iteratedDeriv i (fun z : ℂ ↦ z - x) x = if i = 1 then 1 else 0 := by
    intro i
    rcases i with _ | _ | i
    · simp
    · simp [iteratedDeriv_succ']
    · have hd : deriv (fun z : ℂ ↦ z - x) = fun _ ↦ (1 : ℂ) := by
        ext z
        simp
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
      simp
  have hG_deriv : iteratedDeriv (k + 1) G x = ((k : ℂ) + 1) * iteratedDeriv k F x := by
    have hmul := iteratedDeriv_fun_mul (n := k + 1) (x := x)
      ((contDiffAt_id.sub contDiffAt_const) : ContDiffAt ℂ (k + 1) (fun z : ℂ ↦ z - x) x)
      hFA.contDiffAt
    dsimp only [id_eq] at hmul
    change iteratedDeriv (k + 1) G x = _ at hmul
    rw [hmul, Finset.sum_eq_single 1]
    · simp [hiter_lin]
    · intro i _ hi
      simp [hiter_lin i, hi]
    · simp
  have hnorm_G : ((k : ℝ) + 1) * ‖iteratedDeriv k F x‖ = ‖iteratedDeriv (k + 1) G x‖ := by
    rw [hG_deriv, norm_mul]
    congr 1
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hC_le : C * ‖ψ * f‖ ≤ max C 0 * (‖ψ‖ * ‖f‖) := by
    calc
      C * ‖ψ * f‖ ≤ max C 0 * ‖ψ * f‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * (‖ψ‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le ψ f) (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
  calc
    ‖iteratedDeriv k F x‖ * ((k : ℝ) + 1) = ((k : ℝ) + 1) * ‖iteratedDeriv k F x‖ := mul_comm _ _
    _ = ‖iteratedDeriv (k + 1) G x‖ := hnorm_G
    _ ≤ C * ‖ψ * f‖ := hbound
    _ ≤ max C 0 * (‖ψ‖ * ‖f‖) := hC_le
    _ = max C 0 * ‖ψ‖ * ‖f‖ := by ring

/-- **Downward closure of bounded point derivations.** If `U ⊆ ℂ` is bounded and open,
`0 < α < 1`, `x ∈ frontier U`, and `AnalyticLittleHolder U α` admits a bounded point derivation
of order `t` at `x`, then it admits a bounded point derivation of every lower order `j ≤ t` at
`x`. -/
theorem AdmitsBoundedPointDerivationAt.of_le {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j t : ℕ}
    (hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hjt : j ≤ t) :
    AdmitsBoundedPointDerivationAt U α x t → AdmitsBoundedPointDerivationAt U α x j := by
  induction t with
  | zero =>
    intro h0
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjt
    subst hj
    exact h0
  | succ k ih =>
    intro hk1
    rcases Nat.eq_or_lt_of_le hjt with rfl | hlt
    · exact hk1
    · exact ih (Nat.lt_succ_iff.1 hlt)
        (admitsBoundedPointDerivationAt_pred hUop hUbd hα0 hα1 hx hk1)

end BoundedPointDerivation

/-! ### 4. Concrete witness on the punctured open unit disc `ball 0 1 \ {0}` -/

section Witness

/-- On the punctured open unit disc `U = Metric.ball (0 : ℂ) 1 \ {0}`, `U` is nonempty, bounded,
and open, `0 ∈ frontier U`, and for every `0 < α < 1` and every `t : ℕ`, `U` admits a bounded
point derivation of order `t` at `0` with constant `t ! * 2 ^ t`. -/
theorem admitsBoundedPointDerivationAt_puncturedBall {α : ℝ≥0} (_hα0 : 0 < α) (_hα1 : α < 1)
    (t : ℕ) :
    let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
    U.Nonempty ∧ Bornology.IsBounded U ∧ IsOpen U ∧ (0 : ℂ) ∈ frontier U ∧
      AdmitsBoundedPointDerivationAt U α 0 t := by
  intro U
  have hne : U.Nonempty := ⟨(1 / 2 : ℂ), by
    simp [U, Metric.mem_ball]
    norm_num⟩
  have hbd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
  have hop : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hfr : (0 : ℂ) ∈ frontier U := by
    refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, fun h0 ↦ ?_⟩
    · let r : ℝ := min ε 1 / 2
      have hr_pos : 0 < r := half_pos (lt_min hε one_pos)
      have hr_lt_ε : r < ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
      have hr_lt_one : r < 1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
      refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt_one
      · exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
      · simpa [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt_ε
    · exact (interior_subset h0).2 rfl
  refine ⟨hne, hbd, hop, hfr, (t ! : ℝ) * (2 : ℝ) ^ t, fun f V F _hf hV hUV hFV hFf ↦ ?_⟩
  have hcb : closedBall (0 : ℂ) (1 / 2) ⊆ V := fun z hz ↦ by
    by_cases hz0 : z = 0
    · exact hUV (Or.inr hz0)
    · refine hUV (Or.inl ⟨?_, hz0⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
  have hc : ContinuousOn F (closedBall (0 : ℂ) (1 / 2)) := hFV.continuousOn.mono hcb
  have hd : ∀ z ∈ ball (0 : ℂ) (1 / 2) \ {0}, DifferentiableAt ℂ F z := fun z hz ↦ by
    have hzV : z ∈ V := hcb (ball_subset_closedBall hz.1)
    exact hFV.differentiableAt (hV.mem_nhds hzV)
  have hR : (0 : ℝ) < 1 / 2 := by positivity
  have hci := (0 : ℂ).circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    hR t (Set.countable_singleton 0) hc hd
  have hconst_ne : (2 * π * Complex.I / (t ! : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]
  have hiter : iteratedDeriv t F 0 =
      (t ! : ℂ) • (2 * π * Complex.I)⁻¹ •
        ∮ z in C(0, 1 / 2), (1 / (z - 0) ^ (t + 1)) • F z := by
    rw [hci, smul_smul, smul_smul]
    have hmul :
        (t ! : ℂ) * (2 * π * Complex.I)⁻¹ * (2 * π * Complex.I / (t ! : ℂ)) = 1 := by
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]
    rw [hmul, one_smul]
  have hbound : ∀ z ∈ sphere (0 : ℂ) (1 / 2),
      ‖(1 / (z - 0) ^ (t + 1)) • F z‖ ≤ (2 : ℝ) ^ (t + 1) * ‖f‖ := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hz
      norm_num at hz
    have hzU : z ∈ U := ⟨by rw [Metric.mem_ball, dist_zero_right, hz]; norm_num, hz0⟩
    have hFz : ‖F z‖ ≤ ‖f‖ := by
      rw [hFf ⟨z, hzU⟩]
      exact f.norm_apply_le ⟨z, hzU⟩
    rw [norm_smul, one_div, norm_inv, norm_pow, sub_zero, hz]
    have hpow : ((1 / 2 : ℝ) ^ (t + 1))⁻¹ = (2 : ℝ) ^ (t + 1) := by
      rw [one_div, inv_pow, inv_inv]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hFz (by positivity)
  have hcirc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
  calc
    ‖iteratedDeriv t F 0‖ =
        ‖(t ! : ℂ) • (2 * π * Complex.I)⁻¹ •
          ∮ z in C(0, 1 / 2), (1 / (z - 0) ^ (t + 1)) • F z‖ := by rw [hiter]
    _ = (t ! : ℝ) *
        ‖(2 * π * Complex.I)⁻¹ • ∮ z in C(0, 1 / 2), (1 / (z - 0) ^ (t + 1)) • F z‖ := by
      rw [norm_smul, Complex.norm_natCast]
    _ ≤ (t ! : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (t + 1) * ‖f‖)) := by
      gcongr
    _ = (t ! : ℝ) * (2 : ℝ) ^ t * ‖f‖ := by
      rw [pow_succ]
      ring

private lemma norm_sub_two_ge_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    1 ≤ ‖z - 2‖ := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have h2 : (2 : ℝ) ≤ ‖z‖ + ‖z - 2‖ := by
    calc
      (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
      _ = ‖z - (z - 2)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - 2‖ := norm_sub_le z (z - 2)
  linarith

/-- Concrete non-polynomial inhabitant `z ↦ (z - 2)⁻¹` of
`AnalyticLittleHolder (Metric.ball (0 : ℂ) 1 \ {0}) (1 / 2)`. -/
def puncturedBallInvSubTwo :
    AnalyticLittleHolder (Metric.ball (0 : ℂ) 1 \ {0}) (1 / 2) :=
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  let g₀ : U → ℂ := fun z ↦ (z.1 - 2)⁻¹
  have hg₀_bound : ∀ z : U, ‖g₀ z‖ ≤ 1 := fun z ↦ by
    have hge : 1 ≤ ‖z.1 - 2‖ := norm_sub_two_ge_one z.2
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hge
  have hg₀_lip : LipschitzWith 1 g₀ := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    dsimp only [g₀]
    have hz_ge : 1 ≤ ‖z.1 - 2‖ := norm_sub_two_ge_one z.2
    have hw_ge : 1 ≤ ‖w.1 - 2‖ := norm_sub_two_ge_one w.2
    have hzd : z.1 - 2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz_ge)
    have hwd : w.1 - 2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw_ge)
    have hid : (z.1 - 2)⁻¹ - (w.1 - 2)⁻¹ = (w.1 - z.1) / ((z.1 - 2) * (w.1 - 2)) := by
      field_simp
      ring
    rw [hid, norm_div, norm_mul, norm_sub_rev]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz_ge hw_ge)
  have hg₀_hol : HolderWith 3 (1 / 2 : ℝ≥0) g₀ := by
    have h := (hg₀_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := 1) (α := 1 / 2) (fun z _ ↦ hg₀_bound z) (by norm_num)
    norm_num at h
    exact holderOnWith_univ.1 h
  have hg₀_cont : Continuous g₀ := by
    refine Continuous.inv₀ (continuous_subtype_val.sub continuous_const) fun z ↦ ?_
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_sub_two_ge_one z.2))
  let h : TauCeti.HolderSpace (1 / 2) U ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup g₀ hg₀_cont 1 hg₀_bound)
      (by
        have hcoe :
            ((BoundedContinuousFunction.ofNormedAddCommGroup g₀ hg₀_cont 1 hg₀_bound :
              U →ᵇ ℂ) : U → ℂ) = g₀ := by
          ext z
          simp
        rw [hcoe]
        exact hg₀_hol.memHolder)
  have hh_mem : h ∈ TauCeti.HolderSpace.littleHolder (1 / 2) U ℂ := by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff]
    have hcoe : (h : U → ℂ) = g₀ := funext fun z ↦ by simp [h]
    rw [hcoe]
    exact hg₀_lip.memLittleHolder (by norm_num)
  have hh_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ @dite ℂ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ h ⟨z, hz⟩)
        (fun _ ↦ 0)) U := by
    have hinv : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) U :=
      (differentiableOn_id.sub (differentiableOn_const 2)).inv fun z hz ↦
        norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_sub_two_ge_one hz))
    refine hinv.congr fun z hz ↦ ?_
    simp [h, g₀, dite_eq_left hz]
  ⟨h, hh_mem, hh_diff⟩

@[simp]
theorem puncturedBallInvSubTwo_apply (z : ↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ))) :
    puncturedBallInvSubTwo z = (z.1 - 2)⁻¹ := by
  change puncturedBallInvSubTwo.toHolder z = _
  simp [puncturedBallInvSubTwo]

/-- `puncturedBallInvSubTwo` is nonzero (e.g., at `1 / 2`), witnessing nontriviality of
`AnalyticLittleHolder (Metric.ball (0 : ℂ) 1 \ {0}) (1 / 2)`. -/
theorem puncturedBallInvSubTwo_ne_zero : puncturedBallInvSubTwo ≠ 0 := by
  intro h0
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    simp [Metric.mem_ball]
    norm_num
  have hval := congrArg (fun f : AnalyticLittleHolder (Metric.ball (0 : ℂ) 1 \ {0}) (1 / 2) ↦
    f ⟨1 / 2, hz⟩) h0
  rw [puncturedBallInvSubTwo_apply, AnalyticLittleHolder.zero_apply] at hval
  norm_num at hval

end Witness

end Papers.arxiv_2408_02522
