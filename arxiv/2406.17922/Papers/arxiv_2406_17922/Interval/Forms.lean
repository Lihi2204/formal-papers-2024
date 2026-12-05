/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ExteriorCalculus.CartanCalculus
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Smooth Forms, Polynomial Vector Fields, and Cartan Calculus on the Interval

Formalization of the smooth differential-form and vector-field infrastructure of Section 3
(`Interval`, Eqs. (21)–(24)) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`).

We represent smooth differential `0`- and `1`-forms on the interval `[0, 1]` using real
differential forms `ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ` (`IntervalForm0`, `IntervalForm1`, `IntervalForms`),
equip `IntervalForms` with the exterior differential `intervalD` via `extDeriv`, equip smooth vector
fields `IntervalVectorField` with the Lie bracket `VectorField.lieBracket ℝ`, verify the Witt
commutation law `[v_k, v_l] = (l - k) v_{k+l-1}` (Eq. (22)), embed `sl₂(ℝ)` as a canonical
Lie subalgebra (`sl2Subalgebra`), and construct the Cartan Lie derivative representation
`lieDerivRep`.

## Main declarations

* `Papers.arxiv_2406_17922.Interval.IntervalForm0`,
  `Papers.arxiv_2406_17922.Interval.IntervalForm1`,
  `Papers.arxiv_2406_17922.Interval.IntervalForms`: spaces of smooth `0`- and `1`-forms.
* `Papers.arxiv_2406_17922.Interval.ofScalar0`, `Papers.arxiv_2406_17922.Interval.toScalar0`,
  `Papers.arxiv_2406_17922.Interval.ofScalar1`, `Papers.arxiv_2406_17922.Interval.toScalar1`:
  canonical scalar equivalences.
* `Papers.arxiv_2406_17922.Interval.d0`, `Papers.arxiv_2406_17922.Interval.intervalD`:
  exterior derivative and `intervalD_comp_intervalD` (`d² = 0`).
* `Papers.arxiv_2406_17922.Interval.IntervalVectorField`,
  `Papers.arxiv_2406_17922.Interval.basisVF`,
  `Papers.arxiv_2406_17922.Interval.wittStructConst`,
  `Papers.arxiv_2406_17922.Interval.lie_basisVF`,
  `Papers.arxiv_2406_17922.Interval.isSl2Triple_basisVF`,
  `Papers.arxiv_2406_17922.Interval.sl2Subalgebra`.
* `Papers.arxiv_2406_17922.Interval.lieDeriv0`, `Papers.arxiv_2406_17922.Interval.lieDeriv1`,
  `Papers.arxiv_2406_17922.Interval.lieDeriv`,
  `Papers.arxiv_2406_17922.Interval.intervalD_comp_lieDeriv`,
  `Papers.arxiv_2406_17922.Interval.lieDerivRep`.

## Source correspondence

Corresponds to Eqs. (21)–(24) in Section 3 (`Interval`) of `arXiv:2406.17922`:
* Eq. (21): `IntervalVectorField`, `basisVF`.
* Eq. (22): `lie_basisVF`, `lie_basisVF_zero_zero`, `isSl2Triple_basisVF`, `sl2Subalgebra`.
* Eq. (23): `wittStructConst`, `lie_basisVF_eq_wittStructConst`.
* Eq. (24): `lieDeriv0`, `lieDeriv1`, `lieDeriv`, `intervalD_comp_lieDeriv`, `lieDerivRep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_17922.Interval

/-! ### 1. Smooth differential forms and exterior derivative on the interval -/

/-- Smooth real-valued `0`-forms on `ℝ` (`ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ` of class `C^⊤`). -/
def IntervalForm0 : Type :=
  {g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ // ContDiff ℝ ⊤ g}

/-- Smooth real-valued `1`-forms on `ℝ` (`ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ` of class `C^⊤`). -/
def IntervalForm1 : Type :=
  {f : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ // ContDiff ℝ ⊤ f}

/-- Total graded space `Ω^0([0, 1]) × Ω^1([0, 1])` of smooth differential forms on the
interval. -/
abbrev IntervalForms : Type :=
  IntervalForm0 × IntervalForm1

@[ext]
theorem IntervalForm0.ext {g₁ g₂ : IntervalForm0} (h : ∀ t v, g₁.1 t v = g₂.1 t v) :
    g₁ = g₂ :=
  Subtype.ext (funext fun t ↦ ContinuousAlternatingMap.ext (h t))

@[ext]
theorem IntervalForm1.ext {f₁ f₂ : IntervalForm1} (h : ∀ t v, f₁.1 t v = f₂.1 t v) :
    f₁ = f₂ :=
  Subtype.ext (funext fun t ↦ ContinuousAlternatingMap.ext (h t))

instance : AddCommGroup IntervalForm0 where
  zero := ⟨0, contDiff_const⟩
  add g₁ g₂ := ⟨g₁.1 + g₂.1, g₁.2.add g₂.2⟩
  neg g := ⟨-g.1, g.2.neg⟩
  sub g₁ g₂ := ⟨g₁.1 - g₂.1, g₁.2.sub g₂.2⟩
  nsmul n g := ⟨n • g.1, by
    rw [show (n • g.1) = fun y ↦ (n : ℝ) • g.1 y from
      funext fun y ↦ (Nat.cast_smul_eq_nsmul ℝ n (g.1 y)).symm]
    exact g.2.const_smul (n : ℝ)⟩
  zsmul n g := ⟨n • g.1, by
    rw [show (n • g.1) = fun y ↦ (n : ℝ) • g.1 y from
      funext fun y ↦ (Int.cast_smul_eq_zsmul ℝ n (g.1 y)).symm]
    exact g.2.const_smul (n : ℝ)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

instance : Module ℝ IntervalForm0 where
  smul c g := ⟨c • g.1, g.2.const_smul c⟩
  one_smul _ := Subtype.ext (one_smul ℝ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul ℝ _)

@[simp] theorem IntervalForm0.val_zero : (0 : IntervalForm0).1 = 0 := rfl
@[simp] theorem IntervalForm0.val_add (g₁ g₂ : IntervalForm0) : (g₁ + g₂).1 = g₁.1 + g₂.1 := rfl
@[simp] theorem IntervalForm0.val_neg (g : IntervalForm0) : (-g).1 = -g.1 := rfl
@[simp] theorem IntervalForm0.val_sub (g₁ g₂ : IntervalForm0) : (g₁ - g₂).1 = g₁.1 - g₂.1 := rfl
@[simp] theorem IntervalForm0.val_smul (c : ℝ) (g : IntervalForm0) : (c • g).1 = c • g.1 := rfl

instance : AddCommGroup IntervalForm1 where
  zero := ⟨0, contDiff_const⟩
  add f₁ f₂ := ⟨f₁.1 + f₂.1, f₁.2.add f₂.2⟩
  neg f := ⟨-f.1, f.2.neg⟩
  sub f₁ f₂ := ⟨f₁.1 - f₂.1, f₁.2.sub f₂.2⟩
  nsmul n f := ⟨n • f.1, by
    rw [show (n • f.1) = fun y ↦ (n : ℝ) • f.1 y from
      funext fun y ↦ (Nat.cast_smul_eq_nsmul ℝ n (f.1 y)).symm]
    exact f.2.const_smul (n : ℝ)⟩
  zsmul n f := ⟨n • f.1, by
    rw [show (n • f.1) = fun y ↦ (n : ℝ) • f.1 y from
      funext fun y ↦ (Int.cast_smul_eq_zsmul ℝ n (f.1 y)).symm]
    exact f.2.const_smul (n : ℝ)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

instance : Module ℝ IntervalForm1 where
  smul c f := ⟨c • f.1, f.2.const_smul c⟩
  one_smul _ := Subtype.ext (one_smul ℝ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul ℝ _)

@[simp] theorem IntervalForm1.val_zero : (0 : IntervalForm1).1 = 0 := rfl
@[simp] theorem IntervalForm1.val_add (f₁ f₂ : IntervalForm1) : (f₁ + f₂).1 = f₁.1 + f₂.1 := rfl
@[simp] theorem IntervalForm1.val_neg (f : IntervalForm1) : (-f).1 = -f.1 := rfl
@[simp] theorem IntervalForm1.val_sub (f₁ f₂ : IntervalForm1) : (f₁ - f₂).1 = f₁.1 - f₂.1 := rfl
@[simp] theorem IntervalForm1.val_smul (c : ℝ) (f : IntervalForm1) : (c • f).1 = c • f.1 := rfl

/-- The canonical coordinate `1`-covector `dt` on `ℝ`. -/
def dt : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem dt_apply (v : Fin 1 → ℝ) : dt v = v 0 := rfl

/-- Construct an `IntervalForm0` from a smooth real function `g : ℝ → ℝ`. -/
def ofScalar0 (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) : IntervalForm0 :=
  ⟨fun t ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (g t),
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).contDiff.comp hg⟩

/-- Extract the underlying scalar function `t ↦ g(t) ![]` from a `0`-form. -/
def toScalar0 (g : IntervalForm0) : ℝ → ℝ :=
  fun t ↦ g.1 t ![]

/-- Smoothness of `toScalar0 g`. -/
theorem contDiff_toScalar0 (g : IntervalForm0) : ContDiff ℝ ⊤ (toScalar0 g) :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℝ ![]).contDiff.comp g.2

@[simp] theorem ofScalar0_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (t : ℝ) (v : Fin 0 → ℝ) :
    (ofScalar0 g hg).1 t v = g t := rfl

@[simp] theorem toScalar0_ofScalar0 (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) :
    toScalar0 (ofScalar0 g hg) = g := by ext t; simp [toScalar0, ofScalar0]

@[simp] theorem ofScalar0_toScalar0 (g : IntervalForm0) :
    ofScalar0 (toScalar0 g) (contDiff_toScalar0 g) = g := by
  ext t v
  have hv : v = ![] := Subsingleton.elim v ![]
  simp [ofScalar0, toScalar0, hv]

@[simp] theorem toScalar0_zero : toScalar0 0 = 0 := rfl
@[simp] theorem toScalar0_add (g₁ g₂ : IntervalForm0) :
    toScalar0 (g₁ + g₂) = toScalar0 g₁ + toScalar0 g₂ := rfl
@[simp] theorem toScalar0_sub (g₁ g₂ : IntervalForm0) :
    toScalar0 (g₁ - g₂) = toScalar0 g₁ - toScalar0 g₂ := rfl
@[simp] theorem toScalar0_smul (c : ℝ) (g : IntervalForm0) :
    toScalar0 (c • g) = c • toScalar0 g := rfl

/-- Construct an `IntervalForm1` representing `f(t) dt` from a smooth function `f : ℝ → ℝ`. -/
def ofScalar1 (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) : IntervalForm1 :=
  ⟨fun t ↦ f t • dt, hf.smul contDiff_const⟩

/-- Extract the scalar coefficient `t ↦ ω(t) ![1]` of a `1`-form `ω`. -/
def toScalar1 (ω : IntervalForm1) : ℝ → ℝ :=
  fun t ↦ ω.1 t ![1]

/-- Smoothness of `toScalar1 ω`. -/
theorem contDiff_toScalar1 (ω : IntervalForm1) : ContDiff ℝ ⊤ (toScalar1 ω) :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℝ ![1]).contDiff.comp ω.2

@[simp] theorem ofScalar1_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (t : ℝ) (v : Fin 1 → ℝ) :
    (ofScalar1 f hf).1 t v = f t * v 0 := by simp [ofScalar1]

@[simp] theorem toScalar1_ofScalar1 (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    toScalar1 (ofScalar1 f hf) = f := by ext t; simp [toScalar1, ofScalar1]

@[simp] theorem ofScalar1_toScalar1 (ω : IntervalForm1) :
    ofScalar1 (toScalar1 ω) (contDiff_toScalar1 ω) = ω := by
  ext t v
  have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] := by ext i; fin_cases i; rfl
  have h := (((ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)).symm
    (ω.1 t)).map_smul (v 0) (1 : ℝ))
  simp only [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, smul_eq_mul, mul_one,
    h1] at h
  rw [ofScalar1_apply, toScalar1, mul_comm, ← h, ← hv]

@[simp] theorem toScalar1_zero : toScalar1 0 = 0 := rfl
@[simp] theorem toScalar1_add (ω₁ ω₂ : IntervalForm1) :
    toScalar1 (ω₁ + ω₂) = toScalar1 ω₁ + toScalar1 ω₂ := rfl
@[simp] theorem toScalar1_sub (ω₁ ω₂ : IntervalForm1) :
    toScalar1 (ω₁ - ω₂) = toScalar1 ω₁ - toScalar1 ω₂ := rfl
@[simp] theorem toScalar1_smul (c : ℝ) (ω : IntervalForm1) :
    toScalar1 (c • ω) = c • toScalar1 ω := rfl

@[simp]
theorem toScalar0_sum {ι : Type*} (s : Finset ι) (g : ι → IntervalForm0) :
    toScalar0 (∑ i ∈ s, g i) = ∑ i ∈ s, toScalar0 (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem toScalar1_sum {ι : Type*} (s : Finset ι) (ω : ι → IntervalForm1) :
    toScalar1 (∑ i ∈ s, ω i) = ∑ i ∈ s, toScalar1 (ω i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The exterior derivative `d : Ω^0 →ₗ[ℝ] Ω^1` induced by `extDeriv`. -/
def d0 : IntervalForm0 →ₗ[ℝ] IntervalForm1 where
  toFun g := ⟨extDeriv g.1, TauCeti.contDiff_extDeriv g.2 (by simp)⟩
  map_add' g₁ g₂ := by
    ext t v
    exact congrArg (· v) (extDeriv_add (g₁.2.differentiable (by simp) t)
      (g₂.2.differentiable (by simp) t))
  map_smul' c g := by ext t v; exact congrArg (· v) (extDeriv_smul c g.1 (x := t))

@[simp] theorem d0_val (g : IntervalForm0) : (d0 g).1 = extDeriv g.1 := rfl

/-- Evaluation of `toScalar1 (d0 g)` is the scalar derivative of `toScalar0 g`. -/
@[simp]
theorem toScalar1_d0 (g : IntervalForm0) : toScalar1 (d0 g) = deriv (toScalar0 g) := by
  ext t
  have hg : g = ofScalar0 (toScalar0 g) (contDiff_toScalar0 g) := (ofScalar0_toScalar0 g).symm
  conv_lhs => rw [hg]
  change extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0)
    (toScalar0 g y)) t ![1] = _
  rw [extDeriv_constOfIsEmpty]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

/-- Exterior derivative of `ofScalar0 g` is `ofScalar1 (deriv g)`. -/
theorem d0_ofScalar0 (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) :
    d0 (ofScalar0 g hg) = ofScalar1 (deriv g) (ContDiff.deriv' (n := ⊤) hg) := by
  rw [← ofScalar1_toScalar1 (d0 (ofScalar0 g hg))]
  simp only [toScalar1_d0, toScalar0_ofScalar0]

/-- The exterior derivative of every `1`-form on `ℝ` vanishes (`d^2 = 0` on `Ω^1(ℝ)`). -/
theorem extDeriv_form1_eq_zero (ω : IntervalForm1) : extDeriv ω.1 = 0 := by
  refine funext fun t ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt (ω.2.differentiable (by simp) t)]
  have hfn (c : ℝ) : (fun y : ℝ ↦ ω.1 y (fun _ ↦ c)) = fun y ↦ c * toScalar1 ω y := by
    ext y; conv_lhs => rw [← ofScalar1_toScalar1 ω]; simp only [ofScalar1_apply, mul_comm]
  rw [hfn (v 1), hfn (v 0)]
  have hd : DifferentiableAt ℝ (toScalar1 ω) t := (contDiff_toScalar1 ω).differentiable (by simp) t
  rw [fderiv_const_mul hd, fderiv_const_mul hd]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hs (c : ℝ) : fderiv ℝ (toScalar1 ω) t c = c * fderiv ℝ (toScalar1 ω) t 1 := by
    conv_lhs => rw [show c = c • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  rw [hs (v 0), hs (v 1)]
  simp [sub_self, mul_left_comm]

/-- The total differential `d : IntervalForms →ₗ[ℝ] IntervalForms` sending `(g, ω) ↦ (0, d0 g)`. -/
def intervalD : IntervalForms →ₗ[ℝ] IntervalForms where
  toFun ω := (0, d0 ω.1)
  map_add' _ _ := by ext t v <;> simp
  map_smul' _ _ := by ext t v <;> simp

@[simp] theorem intervalD_apply (ω : IntervalForms) : intervalD ω = (0, d0 ω.1) := rfl

/-- The total differential `intervalD` squares to zero (`d ∘ d = 0`). -/
@[simp]
theorem intervalD_comp_intervalD : intervalD ∘ₗ intervalD = 0 :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

/-! ### 2. Smooth vector fields, Witt bracket, `sl₂(ℝ)`, and Cartan Lie derivative -/

/-- Smooth vector fields `ν(t) d/dt` on `ℝ` (`ContDiff ℝ ⊤`). -/
def IntervalVectorField : Type :=
  {v : ℝ → ℝ // ContDiff ℝ ⊤ v}

@[ext]
theorem IntervalVectorField.ext {V W : IntervalVectorField} (h : ∀ t, V.1 t = W.1 t) :
    V = W := Subtype.ext (funext h)

instance : AddCommGroup IntervalVectorField where
  zero := ⟨0, contDiff_const⟩
  add V W := ⟨V.1 + W.1, V.2.add W.2⟩
  neg V := ⟨-V.1, V.2.neg⟩
  sub V W := ⟨V.1 - W.1, V.2.sub W.2⟩
  nsmul n V := ⟨n • V.1, by
    rw [show (n • V.1) = fun y ↦ (n : ℝ) • V.1 y from
      funext fun y ↦ (Nat.cast_smul_eq_nsmul ℝ n (V.1 y)).symm]
    exact V.2.const_smul (n : ℝ)⟩
  zsmul n V := ⟨n • V.1, by
    rw [show (n • V.1) = fun y ↦ (n : ℝ) • V.1 y from
      funext fun y ↦ (Int.cast_smul_eq_zsmul ℝ n (V.1 y)).symm]
    exact V.2.const_smul (n : ℝ)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

instance : Module ℝ IntervalVectorField where
  smul c V := ⟨c • V.1, V.2.const_smul c⟩
  one_smul _ := Subtype.ext (one_smul ℝ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul ℝ _)

@[simp] theorem IntervalVectorField.val_zero : (0 : IntervalVectorField).1 = 0 := rfl
@[simp] theorem IntervalVectorField.val_add (V W : IntervalVectorField) :
    (V + W).1 = V.1 + W.1 := rfl
@[simp] theorem IntervalVectorField.val_neg (V : IntervalVectorField) : (-V).1 = -V.1 := rfl
@[simp] theorem IntervalVectorField.val_sub (V W : IntervalVectorField) :
    (V - W).1 = V.1 - W.1 := rfl
@[simp] theorem IntervalVectorField.val_smul (c : ℝ) (V : IntervalVectorField) :
    (c • V).1 = c • V.1 := rfl

instance : Bracket IntervalVectorField IntervalVectorField :=
  ⟨fun V W ↦ ⟨VectorField.lieBracket ℝ V.1 W.1, V.2.lieBracket_vectorField W.2 (by simp)⟩⟩

@[simp] theorem IntervalVectorField.bracket_val (V W : IntervalVectorField) :
    ⁅V, W⁆.1 = VectorField.lieBracket ℝ V.1 W.1 := rfl

/-- Explicit `1`-dimensional coordinate expression `[V, W](t) = V(t) W'(t) - W(t) V'(t)`. -/
theorem lieBracket_apply_eq (V W : IntervalVectorField) (t : ℝ) :
    ⁅V, W⁆.1 t = V.1 t * deriv W.1 t - W.1 t * deriv V.1 t := by
  simp only [IntervalVectorField.bracket_val, VectorField.lieBracket_eq, deriv]
  have hsmul (f : ℝ → ℝ) (c : ℝ) : fderiv ℝ f t c = c * fderiv ℝ f t 1 := by
    conv_lhs => rw [show c = c • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  rw [hsmul W.1 (V.1 t), hsmul V.1 (W.1 t)]

instance : LieRing IntervalVectorField where
  add_lie U V W := by
    ext t; exact VectorField.lieBracket_add_left (U.2.differentiable (by simp) t)
      (V.2.differentiable (by simp) t)
  lie_add U V W := by
    ext t; exact VectorField.lieBracket_add_right (V.2.differentiable (by simp) t)
      (W.2.differentiable (by simp) t)
  lie_self V := by ext t; simp
  leibniz_lie U V W := by
    ext t; exact VectorField.leibniz_identity_lieBracket (n := ⊤) (by simp)
      U.2.contDiffAt V.2.contDiffAt W.2.contDiffAt

instance : LieAlgebra ℝ IntervalVectorField where
  lie_smul c V W := by
    ext t; exact VectorField.lieBracket_const_smul_right (W.2.differentiable (by simp) t)

/-- Polynomial basis vector field `v_k = t^k d/dt` (`k : ℕ`) of Eq. (21). -/
def basisVF (k : ℕ) : IntervalVectorField := ⟨fun t ↦ t ^ k, contDiff_id.pow k⟩

@[simp] theorem basisVF_apply (k : ℕ) (t : ℝ) : (basisVF k).1 t = t ^ k := rfl

/-- Structure constants `f_{kl}^m = (l - k) δ_{k+l-1}^m` of `Vect([0, 1])` in Eq. (23). -/
def wittStructConst (k l m : ℕ) : ℝ :=
  ((l : ℝ) - (k : ℝ)) * if m = k + l - 1 then 1 else 0

/-- Commutation relation `[v_k, v_l] = (l - k) v_{k + l - 1}` of Eq. (22). -/
theorem lie_basisVF (k l : ℕ) :
    ⁅basisVF k, basisVF l⁆ = ((l : ℝ) - (k : ℝ)) • basisVF (k + l - 1) := by
  ext t
  rw [lieBracket_apply_eq]
  change t ^ k * deriv (fun s : ℝ ↦ s ^ l) t - t ^ l * deriv (fun s : ℝ ↦ s ^ k) t =
    ((l : ℝ) - (k : ℝ)) * t ^ (k + l - 1)
  rw [deriv_pow_field, deriv_pow_field]
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · simp
  · simp; ring
  · simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    have h1 : t ^ (k + 1) * ((l + 1 : ℝ) * t ^ l) = (l + 1 : ℝ) * t ^ (k + 1 + l) := by
      rw [mul_left_comm, ← pow_add, add_comm (k + 1) l]
    have h2 : t ^ (l + 1) * ((k + 1 : ℝ) * t ^ k) = (k + 1 : ℝ) * t ^ (k + 1 + l) := by
      rw [mul_left_comm, ← pow_add]; congr 2; omega
    rw [h1, h2, show k + 1 + (l + 1) - 1 = k + 1 + l by omega]
    ring

/-- The constant vector field `v₀` commutes with itself: `[v₀, v₀] = 0`. -/
theorem lie_basisVF_zero_zero : ⁅basisVF 0, basisVF 0⁆ = 0 := lie_self (basisVF 0)

/-- Bracket expansion in terms of the structure constants `wittStructConst` of Eq. (23). -/
theorem lie_basisVF_eq_wittStructConst (k l : ℕ) :
    ⁅basisVF k, basisVF l⁆ = wittStructConst k l (k + l - 1) • basisVF (k + l - 1) := by
  rw [lie_basisVF, wittStructConst]; simp

/-- `[v₀, v₁] = v₀`. -/
theorem lie_basisVF_zero_one : ⁅basisVF 0, basisVF 1⁆ = basisVF 0 := by simpa using lie_basisVF 0 1

/-- `[v₀, v₂] = 2 v₁`. -/
theorem lie_basisVF_zero_two : ⁅basisVF 0, basisVF 2⁆ = (2 : ℝ) • basisVF 1 := by
  simpa using lie_basisVF 0 2

/-- `[v₁, v₂] = v₂`. -/
theorem lie_basisVF_one_two : ⁅basisVF 1, basisVF 2⁆ = basisVF 2 := by
  rw [lie_basisVF]; norm_num

/-- The triple `(2 v₁, v₂, -v₀)` forms a canonical `sl₂(ℝ)`-triple in `IntervalVectorField`. -/
theorem isSl2Triple_basisVF :
    IsSl2Triple ((2 : ℝ) • basisVF 1) (basisVF 2) (-basisVF 0) where
  h_ne_zero h0 := by
    have h1 := congrArg (fun V : IntervalVectorField ↦ V.1 1) h0
    norm_num at h1
  lie_e_f := by rw [lie_neg, ← lie_skew, neg_neg, lie_basisVF_zero_two]
  lie_h_e_nsmul := by rw [smul_lie, lie_basisVF_one_two, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    rw [smul_lie, lie_neg, ← lie_skew, lie_basisVF_zero_one, neg_neg, two_smul ℝ, two_nsmul]
    abel

/-- The `3`-dimensional Lie subalgebra `sl₂(ℝ) ⊆ Vect([0, 1])` generated by `{v₀, v₁, v₂}`. -/
def sl2Subalgebra : LieSubalgebra ℝ IntervalVectorField :=
  isSl2Triple_basisVF.toLieSubalgebra ℝ

/-- Each generator `v₀, v₁, v₂` lies in `sl2Subalgebra`. -/
theorem basisVF_mem_sl2Subalgebra :
    basisVF 0 ∈ sl2Subalgebra ∧ basisVF 1 ∈ sl2Subalgebra ∧ basisVF 2 ∈ sl2Subalgebra := by
  have hmem (c₁ c₂ c₃ : ℝ) :
      c₁ • basisVF 2 + c₂ • (-basisVF 0) + c₃ • ⁅basisVF 2, -basisVF 0⁆ ∈ sl2Subalgebra :=
    (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℝ)
      (t := isSl2Triple_basisVF)).2 ⟨c₁, c₂, c₃, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using hmem 0 (-1) 0
  · have h1 := hmem 0 0 (1 / 2)
    have h2 : (1 / 2 : ℝ) • ⁅basisVF 2, -basisVF 0⁆ = basisVF 1 := by
      rw [isSl2Triple_basisVF.lie_e_f, smul_smul]; norm_num
    simp only [zero_smul, zero_add, h2] at h1
    exact h1
  · simpa using hmem 1 0 0

/-- Cartan Lie derivative `L_V : Ω^0 →ₗ[ℝ] Ω^0` via `TauCeti.lieDerivForm`. -/
def lieDeriv0 (V : IntervalVectorField) : IntervalForm0 →ₗ[ℝ] IntervalForm0 where
  toFun g :=
    ⟨TauCeti.lieDerivForm V.1 g.1,
      ExteriorCalculus.contDiff_lieDerivForm g.2 V.2 (by simp) (by simp)⟩
  map_add' g₁ g₂ := by
    ext t v; exact congrArg (· v) (TauCeti.lieDerivForm_add (V := V.1)
      (g₁.2.differentiable (by simp) t) (g₂.2.differentiable (by simp) t))
  map_smul' c g := Subtype.ext (TauCeti.lieDerivForm_smul c g.1)

/-- Cartan Lie derivative `L_V : Ω^1 →ₗ[ℝ] Ω^1` via `TauCeti.lieDerivForm`. -/
def lieDeriv1 (V : IntervalVectorField) : IntervalForm1 →ₗ[ℝ] IntervalForm1 where
  toFun ω :=
    ⟨TauCeti.lieDerivForm V.1 ω.1,
      ExteriorCalculus.contDiff_lieDerivForm ω.2 V.2 (by simp) (by simp)⟩
  map_add' ω₁ ω₂ := by
    ext t v; exact congrArg (· v) (TauCeti.lieDerivForm_add (V := V.1)
      (ω₁.2.differentiable (by simp) t) (ω₂.2.differentiable (by simp) t))
  map_smul' c ω := Subtype.ext (TauCeti.lieDerivForm_smul c ω.1)

/-- Total Cartan Lie derivative `L_V : IntervalForms →ₗ[ℝ] IntervalForms` (Eq. (24)). -/
def lieDeriv (V : IntervalVectorField) : IntervalForms →ₗ[ℝ] IntervalForms :=
  (lieDeriv0 V).prodMap (lieDeriv1 V)

@[simp] theorem lieDeriv_apply (V : IntervalVectorField) (ω : IntervalForms) :
    lieDeriv V ω = (lieDeriv0 V ω.1, lieDeriv1 V ω.2) := rfl

/-- Scalar evaluation of `L_V` on a `0`-form: `L_V (g) = ν(t) g'(t)`. -/
@[simp]
theorem toScalar0_lieDeriv0 (V : IntervalVectorField) (g : IntervalForm0) :
    toScalar0 (lieDeriv0 V g) = fun t ↦ V.1 t * deriv (toScalar0 g) t := by
  ext t
  have hg : g = ofScalar0 (toScalar0 g) (contDiff_toScalar0 g) := (ofScalar0_toScalar0 g).symm
  conv_lhs => rw [hg]
  change (TauCeti.lieDerivForm V.1 (ofScalar0 (toScalar0 g) _).1 t) ![] = _
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hcons : Fin.cons (V.1 t) (Fin.elim0 : Fin 0 → ℝ) = fun _ : Fin 1 ↦ V.1 t := by
    ext i; fin_cases i; rfl
  change (d0 (ofScalar0 (toScalar0 g) (contDiff_toScalar0 g))).1 t
      (Fin.cons (V.1 t) Fin.elim0) = _
  rw [d0_ofScalar0, hcons]
  simp [mul_comm]

/-- Scalar evaluation of `L_V` on `ofScalar0 g`. -/
theorem lieDeriv0_ofScalar0 (V : IntervalVectorField) (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) :
    lieDeriv0 V (ofScalar0 g hg) =
      ofScalar0 (fun t ↦ V.1 t * deriv g t) (V.2.mul (ContDiff.deriv' (n := ⊤) hg)) := by
  rw [← ofScalar0_toScalar0 (lieDeriv0 V (ofScalar0 g hg))]
  simp only [toScalar0_lieDeriv0, toScalar0_ofScalar0]

/-- Scalar evaluation of `L_V` on a `1`-form: `L_V (f(t) dt) = (ν(t) f(t))' dt`. -/
@[simp]
theorem toScalar1_lieDeriv1 (V : IntervalVectorField) (ω : IntervalForm1) :
    toScalar1 (lieDeriv1 V ω) = deriv (fun t ↦ V.1 t * toScalar1 ω t) := by
  ext t
  have hω : ω = ofScalar1 (toScalar1 ω) (contDiff_toScalar1 ω) := (ofScalar1_toScalar1 ω).symm
  change (TauCeti.lieDerivForm V.1 ω.1 t) ![1] = _
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (ω.2.differentiable (by simp) t)
    (V.2.differentiable (by simp) t), ContinuousAlternatingMap.add_apply,
    extDeriv_form1_eq_zero ω, Pi.zero_apply]
  have h0 : (0 : ℝ [⋀^Fin 2]→L[ℝ] ℝ).curryLeft (V.1 t) ![1] = 0 := by simp
  rw [h0, zero_add]
  have hcur : (fun y ↦ (ω.1 y).curryLeft (V.1 y)) =
      (ofScalar0 (fun y ↦ V.1 y * toScalar1 ω y) (V.2.mul (contDiff_toScalar1 ω))).1 := by
    refine funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![] := Subsingleton.elim v ![]
    rw [hv]
    change (ω.1 y) (Fin.cons (V.1 y) Fin.elim0) = V.1 y * toScalar1 ω y
    conv_lhs => rw [hω]
    simp only [ofScalar1_apply, Fin.cons_zero, mul_comm]
  rw [hcur]
  change (d0 (ofScalar0 (fun y ↦ V.1 y * toScalar1 ω y)
    (V.2.mul (contDiff_toScalar1 ω)))).1 t ![1] = _
  rw [d0_ofScalar0]
  simp

/-- Scalar evaluation of `L_V` on `ofScalar1 f`. -/
theorem lieDeriv1_ofScalar1 (V : IntervalVectorField) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    lieDeriv1 V (ofScalar1 f hf) =
      ofScalar1 (deriv (fun t ↦ V.1 t * f t)) (ContDiff.deriv' (n := ⊤) (V.2.mul hf)) := by
  rw [← ofScalar1_toScalar1 (lieDeriv1 V (ofScalar1 f hf))]
  simp only [toScalar1_lieDeriv1, toScalar1_ofScalar1]

/-- Cartan's identity `[d, L_V] = 0` on `IntervalForms`. -/
theorem intervalD_comp_lieDeriv (V : IntervalVectorField) :
    intervalD ∘ₗ lieDeriv V = lieDeriv V ∘ₗ intervalD := by
  refine LinearMap.ext fun ω ↦ Prod.ext (by simp) ?_
  ext t v
  exact congrArg (· v)
    (ExteriorCalculus.extDeriv_lieDerivForm ω.1.2.contDiffAt V.2.contDiffAt (by simp))

section
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie algebra representation `IntervalVectorField →ₗ⁅ℝ⁆ Module.End ℝ IntervalForms` via
`TauCeti.lieDerivForm`. -/
def lieDerivRep : IntervalVectorField →ₗ⁅ℝ⁆ Module.End ℝ IntervalForms where
  toFun V := lieDeriv V
  map_add' V W := by
    refine LinearMap.ext fun ω ↦ Prod.ext ?_ ?_ <;> ext t v
    · exact congrArg (· v) (TauCeti.lieDerivForm_add_left ω.1.1
        (V.2.differentiable (by simp) t) (W.2.differentiable (by simp) t))
    · exact congrArg (· v) (TauCeti.lieDerivForm_add_left ω.2.1
        (V.2.differentiable (by simp) t) (W.2.differentiable (by simp) t))
  map_smul' c V := by
    refine LinearMap.ext fun ω ↦ Prod.ext ?_ ?_ <;> ext t v
    · exact congrArg (fun f ↦ f t v) (ExteriorCalculus.lieDerivForm_smul_left c V.1 ω.1.1)
    · exact congrArg (fun f ↦ f t v) (ExteriorCalculus.lieDerivForm_smul_left c V.1 ω.2.1)
  map_lie' {V W} := by
    refine LinearMap.ext fun ω ↦ Prod.ext ?_ ?_ <;> ext t v
    · exact (congrArg (· v) (ExteriorCalculus.lieDerivForm_lieDerivForm_sub
        ω.1.2.contDiffAt V.2.contDiffAt W.2.contDiffAt (by simp))).symm
    · exact (congrArg (· v) (ExteriorCalculus.lieDerivForm_lieDerivForm_sub
        ω.2.2.contDiffAt V.2.contDiffAt W.2.contDiffAt (by simp))).symm

end

end Papers.arxiv_2406_17922.Interval

end
