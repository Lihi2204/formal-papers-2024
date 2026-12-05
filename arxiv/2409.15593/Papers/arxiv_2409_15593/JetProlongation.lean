module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v1), https://arxiv.org/abs/2409.15593v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15593.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Jet Prolongation for the Constitutive Stress-Displacement System

Jet-bundle framework for Lie-point symmetries of `σ_y - δ u_{tt} = 0` and
`u_y - (1 / δ) σ (1 + σ²)^n = 0` (`β = 1`).

## Main declarations

- `xi1`, `xi2`, `eta1`, `eta2`, `mkPointField`, `partialCoord`: base point vector fields
  `(Fin 4 → ℝ) → (Fin 4 → ℝ)` (`0 ↦ y, 1 ↦ t, 2 ↦ σ, 3 ↦ u`) and coordinate partials.
- `Jet2Coords`, `Jet2Coords.base`, `jet2Ext`, `jet1Ext`, `IsSymmJet2Coords`,
  `exists_contDiff_jet2Ext_eq`: 14-coordinate second-order jet space, jet extensions via
  `partialFst`/`partialSnd`, Schwarz symmetry, and quadratic Taylor realization.
- `totalDerivY`, `totalDerivT`, `totalDerivYJet`, `totalDerivTJet`: total derivatives `D_y`, `D_t`
  on base and 1-jet functions, plus chain rules on `C²` fields `(σ, u)`.
- `zeta1Y`, `zeta1T`, `zeta2Y`, `zeta2T`, `zeta1YY`, `zeta1TY`, `zeta1TT`, `zeta2YY`, `zeta2TY`,
  `zeta2TT`, `prolong2Action`, `jetE1`, `jetE2`, `IsSecondProlongationSymmetry`: prolongation
  coefficients, prolonged action `X^[2]`, and explicit on-locus evaluation formulas.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`), Section 2.
-/

public section

namespace Papers.arxiv_2409_15593

open scoped ContDiff

/-! ### 1. Point Vector Fields and Coordinate Partials on `Fin 4 → ℝ` -/

/-- `y`-component `ξ¹` of a point vector field `V : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
def xi1 (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) : ℝ := V q 0
/-- `t`-component `ξ²` of a point vector field `V : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
def xi2 (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) : ℝ := V q 1
/-- `σ`-component `η¹` of a point vector field `V : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
def eta1 (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) : ℝ := V q 2
/-- `u`-component `η²` of a point vector field `V : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
def eta2 (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) : ℝ := V q 3

/-- Construct a point vector field `(Fin 4 → ℝ) → (Fin 4 → ℝ)` from `(ξ¹, ξ², η¹, η²)`. -/
def mkPointField (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun q ↦ ![ξ₁ q, ξ₂ q, η₁ q, η₂ q]

theorem xi1_def (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : xi1 V = fun q ↦ V q 0 := by rfl
@[simp] theorem xi1_apply (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) :
    xi1 V q = V q 0 := by rfl
theorem xi2_def (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : xi2 V = fun q ↦ V q 1 := by rfl
@[simp] theorem xi2_apply (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) :
    xi2 V q = V q 1 := by rfl
theorem eta1_def (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : eta1 V = fun q ↦ V q 2 := by rfl
@[simp] theorem eta1_apply (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) :
    eta1 V q = V q 2 := by rfl
theorem eta2_def (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : eta2 V = fun q ↦ V q 3 := by rfl
@[simp] theorem eta2_apply (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Fin 4 → ℝ) :
    eta2 V q = V q 3 := by rfl
theorem mkPointField_def (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) :
    mkPointField ξ₁ ξ₂ η₁ η₂ = fun q ↦ ![ξ₁ q, ξ₂ q, η₁ q, η₂ q] := by rfl
@[simp] theorem mkPointField_apply (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    mkPointField ξ₁ ξ₂ η₁ η₂ q = ![ξ₁ q, ξ₂ q, η₁ q, η₂ q] := by rfl
@[simp] theorem xi1_mkPointField (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) :
    xi1 (mkPointField ξ₁ ξ₂ η₁ η₂) = ξ₁ := by rfl
@[simp] theorem xi2_mkPointField (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) :
    xi2 (mkPointField ξ₁ ξ₂ η₁ η₂) = ξ₂ := by rfl
@[simp] theorem eta1_mkPointField (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) :
    eta1 (mkPointField ξ₁ ξ₂ η₁ η₂) = η₁ := by rfl
@[simp] theorem eta2_mkPointField (ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ) :
    eta2 (mkPointField ξ₁ ξ₂ η₁ η₂) = η₂ := by rfl

theorem mkPointField_eta (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    mkPointField (xi1 V) (xi2 V) (eta1 V) (eta2 V) = V := by
  ext q i; fin_cases i <;> rfl

@[simp] theorem xi1_zero : xi1 0 = 0 := by rfl
@[simp] theorem xi2_zero : xi2 0 = 0 := by rfl
@[simp] theorem eta1_zero : eta1 0 = 0 := by rfl
@[simp] theorem eta2_zero : eta2 0 = 0 := by rfl
@[simp] theorem xi1_add (V W : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : xi1 (V + W) = xi1 V + xi1 W := by rfl
@[simp] theorem xi2_add (V W : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : xi2 (V + W) = xi2 V + xi2 W := by rfl
@[simp] theorem eta1_add (V W : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    eta1 (V + W) = eta1 V + eta1 W := by rfl
@[simp] theorem eta2_add (V W : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    eta2 (V + W) = eta2 V + eta2 W := by rfl
@[simp] theorem xi1_smul (c : ℝ) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    xi1 (c • V) = c • xi1 V := by rfl
@[simp] theorem xi2_smul (c : ℝ) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    xi2 (c • V) = c • xi2 V := by rfl
@[simp] theorem eta1_smul (c : ℝ) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    eta1 (c • V) = c • eta1 V := by rfl
@[simp] theorem eta2_smul (c : ℝ) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    eta2 (c • V) = c • eta2 V := by rfl

/-- Smoothness of `xi1 V` from smoothness of `V`. -/
theorem contDiff_xi1 {n : WithTop ℕ∞} {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (xi1 V) := contDiff_pi.mp hV 0
/-- Smoothness of `xi2 V` from smoothness of `V`. -/
theorem contDiff_xi2 {n : WithTop ℕ∞} {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (xi2 V) := contDiff_pi.mp hV 1
/-- Smoothness of `eta1 V` from smoothness of `V`. -/
theorem contDiff_eta1 {n : WithTop ℕ∞} {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (eta1 V) := contDiff_pi.mp hV 2
/-- Smoothness of `eta2 V` from smoothness of `V`. -/
theorem contDiff_eta2 {n : WithTop ℕ∞} {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (eta2 V) := contDiff_pi.mp hV 3
/-- Smoothness of `mkPointField ξ₁ ξ₂ η₁ η₂` from smoothness of its four components. -/
theorem contDiff_mkPointField {n : WithTop ℕ∞} {ξ₁ ξ₂ η₁ η₂ : (Fin 4 → ℝ) → ℝ}
    (h1 : ContDiff ℝ n ξ₁) (h2 : ContDiff ℝ n ξ₂)
    (h3 : ContDiff ℝ n η₁) (h4 : ContDiff ℝ n η₂) :
    ContDiff ℝ n (mkPointField ξ₁ ξ₂ η₁ η₂) := by
  rw [contDiff_pi]; intro i; fin_cases i <;> assumption

/-- Coordinate partial derivative `∂_{x_i} f` of `f : (Fin 4 → ℝ) → ℝ`. -/
noncomputable def partialCoord (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f q (Pi.single i 1)

theorem partialCoord_def (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    partialCoord i f q = fderiv ℝ f q (Pi.single i 1) := by rfl

/-- Directional Fréchet derivative expanded in the coordinate basis `partialCoord`. -/
theorem fderiv_apply_eq_sum_partialCoord (f : (Fin 4 → ℝ) → ℝ) (q v : Fin 4 → ℝ) :
    fderiv ℝ f q v = ∑ i : Fin 4, v i * partialCoord i f q := by
  have hv : v = ∑ i : Fin 4, v i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, partialCoord_def]

@[simp] theorem partialCoord_zero_fn (i : Fin 4) (q : Fin 4 → ℝ) :
    partialCoord i (0 : (Fin 4 → ℝ) → ℝ) q = 0 := by simp [partialCoord_def]
@[simp] theorem partialCoord_const (i : Fin 4) (c : ℝ) (q : Fin 4 → ℝ) :
    partialCoord i (fun _ ↦ c) q = 0 := by simp [partialCoord_def]

/-- Linearity of `partialCoord` over addition. -/
theorem partialCoord_add {i : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    partialCoord i (fun x ↦ f x + g x) q = partialCoord i f q + partialCoord i g q := by
  rw [partialCoord_def, fderiv_fun_add hf hg, add_apply]; rfl
/-- Linearity of `partialCoord` over subtraction. -/
theorem partialCoord_sub {i : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    partialCoord i (fun x ↦ f x - g x) q = partialCoord i f q - partialCoord i g q := by
  rw [partialCoord_def, fderiv_fun_sub hf hg, sub_apply]; rfl
/-- Scalar homogeneity of `partialCoord`. -/
theorem partialCoord_const_mul {i : Fin 4} (c : ℝ) {f : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f q) :
    partialCoord i (fun x ↦ c * f x) q = c * partialCoord i f q := by
  rw [partialCoord_def, fderiv_const_mul hf c, smul_apply, smul_eq_mul]; rfl
/-- Product rule for `partialCoord`. -/
theorem partialCoord_mul {i : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    partialCoord i (fun x ↦ f x * g x) q =
      f q * partialCoord i g q + g q * partialCoord i f q := by
  rw [partialCoord_def, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; rfl

@[simp] theorem partialCoord_proj (i j : Fin 4) (q : Fin 4 → ℝ) :
    partialCoord i (fun x : Fin 4 → ℝ ↦ x j) q = if j = i then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q
    (Pi.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

/-- Local `C^m` smoothness of `partialCoord i f` from `C^n` smoothness (`m + 1 ≤ n`). -/
theorem contDiffAt_partialCoord {m n : ℕ∞ω} (i : Fin 4) {f : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ n f q) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialCoord i f) q :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const
/-- Global `C^m` smoothness of `partialCoord i f` from `C^n` smoothness (`m + 1 ≤ n`). -/
theorem contDiff_partialCoord {m n : ℕ∞ω} (i : Fin 4) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialCoord i f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

/-- Symmetry of mixed coordinate partial derivatives for locally `C²` functions. -/
theorem partialCoord_comm {i j : Fin 4} {f : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f q) :
    partialCoord i (partialCoord j f) q = partialCoord j (partialCoord i f) q := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp : ∀ k : Fin 4, HasFDerivAt (partialCoord k f)
      ((fderiv ℝ (fderiv ℝ f) q).flip (Pi.single k 1)) q := fun k ↦ by
    change HasFDerivAt (fun x ↦ fderiv ℝ f x (Pi.single k 1)) _ q
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k 1) q)
  rw [partialCoord_def, (hp j).fderiv, partialCoord_def, (hp i).fderiv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Reduction of `partialCoord i f q` to the one-variable derivative along coordinate `i`. -/
theorem partialCoord_eq_deriv_update {i : Fin 4} {f : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f q) :
    partialCoord i f q = deriv (fun s : ℝ ↦ f (Function.update q i s)) (q i) := by
  have hline : HasDerivAt (fun s : ℝ ↦ q + (s - q i) • (Pi.single i (1 : ℝ) : Fin 4 → ℝ))
      (Pi.single i (1 : ℝ)) (q i) := by
    simpa using (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
      (Pi.single i (1 : ℝ))).const_add q
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (q i) hline (by simp)
  have hfun : (fun s : ℝ ↦ f (Function.update q i s)) =
      fun s : ℝ ↦ f (q + (s - q i) • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) := by
    ext s; congr 1; ext k; by_cases hk : k = i <;> simp [Function.update, hk]
  rw [hfun]; exact hcomp.deriv.symm

@[local simp] private lemma update_vec4_0 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 0 s = ![s, t, σ, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_1 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 1 s = ![y, s, σ, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_2 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 2 s = ![y, t, s, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_3 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 3 s = ![y, t, σ, s] := by ext k; fin_cases k <;> simp

/-! ### 2. Second-Order Jet Space `Jet2Coords` and `jet2Ext` -/

/-- Fourteen-coordinate second-order jet space `(y, t, σ, u, σ_y, σ_t, u_y, u_t,
σ_{yy}, σ_{yt}, σ_{tt}, u_{yy}, u_{yt}, u_{tt})`. -/
@[ext]
structure Jet2Coords where
  /-- Spatial independent variable `y`. -/
  y : ℝ
  /-- Temporal independent variable `t`. -/
  t : ℝ
  /-- Dependent shear stress coordinate `σ`. -/
  σ : ℝ
  /-- Dependent displacement coordinate `u`. -/
  u : ℝ
  /-- First-order jet coordinate `σ_y`. -/
  σy : ℝ
  /-- First-order jet coordinate `σ_t`. -/
  σt : ℝ
  /-- First-order jet coordinate `u_y`. -/
  uy : ℝ
  /-- First-order jet coordinate `u_t`. -/
  ut : ℝ
  /-- Second-order jet coordinate `σ_{yy}`. -/
  σyy : ℝ
  /-- Mixed second-order jet coordinate `σ_{yt}`. -/
  σyt : ℝ
  /-- Second-order jet coordinate `σ_{tt}`. -/
  σtt : ℝ
  /-- Second-order jet coordinate `u_{yy}`. -/
  uyy : ℝ
  /-- Mixed second-order jet coordinate `u_{yt}`. -/
  uyt : ℝ
  /-- Second-order jet coordinate `u_{tt}`. -/
  utt : ℝ

namespace Jet2Coords

/-- Base coordinates `(y, t, σ, u)` as a vector in `Fin 4 → ℝ`. -/
def base (q : Jet2Coords) : Fin 4 → ℝ := ![q.y, q.t, q.σ, q.u]
theorem base_def (q : Jet2Coords) : q.base = ![q.y, q.t, q.σ, q.u] := by rfl
@[simp] theorem base_zero (q : Jet2Coords) : q.base 0 = q.y := by rfl
@[simp] theorem base_one (q : Jet2Coords) : q.base 1 = q.t := by rfl
@[simp] theorem base_two (q : Jet2Coords) : q.base 2 = q.σ := by rfl
@[simp] theorem base_three (q : Jet2Coords) : q.base 3 = q.u := by rfl

/-- Embed `Jet2Coords` into `Fin 14 → ℝ`. -/
def toVec (q : Jet2Coords) : Fin 14 → ℝ :=
  ![q.y, q.t, q.σ, q.u, q.σy, q.σt, q.uy, q.ut, q.σyy, q.σyt, q.σtt, q.uyy, q.uyt, q.utt]

/-- Construct `Jet2Coords` from `Fin 14 → ℝ`. -/
def ofVec (v : Fin 14 → ℝ) : Jet2Coords where
  y := v 0; t := v 1; σ := v 2; u := v 3; σy := v 4; σt := v 5; uy := v 6; ut := v 7
  σyy := v 8; σyt := v 9; σtt := v 10; uyy := v 11; uyt := v 12; utt := v 13

@[simp] theorem ofVec_toVec (q : Jet2Coords) : ofVec q.toVec = q := by ext <;> rfl
@[simp] theorem toVec_ofVec (v : Fin 14 → ℝ) : (ofVec v).toVec = v := by
  ext i; fin_cases i <;> rfl
@[simp] theorem base_ofVec (v : Fin 14 → ℝ) : (ofVec v).base = ![v 0, v 1, v 2, v 3] := by rfl

/-- Truncation to 1-jet coordinates (setting second-order coordinates to `0`). -/
def trunc1 (q : Jet2Coords) : Jet2Coords :=
  { q with σyy := 0, σyt := 0, σtt := 0, uyy := 0, uyt := 0, utt := 0 }
@[simp] theorem trunc1_base (q : Jet2Coords) : q.trunc1.base = q.base := by rfl

end Jet2Coords

/-- Second-order jet extension of planar fields `(σ, u)` at `p = (y, t)`. -/
noncomputable def jet2Ext (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Jet2Coords where
  y := p.1; t := p.2; σ := σ p; u := u p
  σy := partialFst σ p; σt := partialSnd σ p; uy := partialFst u p; ut := partialSnd u p
  σyy := partialFst (partialFst σ) p; σyt := partialSnd (partialFst σ) p
  σtt := partialSnd (partialSnd σ) p
  uyy := partialFst (partialFst u) p; uyt := partialSnd (partialFst u) p
  utt := partialSnd (partialSnd u) p

/-- First-order jet extension of `(σ, u)` at `p = (y, t)` inside `Jet2Coords`. -/
noncomputable def jet1Ext (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Jet2Coords := (jet2Ext σ u p).trunc1

@[simp] theorem jet2Ext_y (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (jet2Ext σ u p).y = p.1 := by rfl
@[simp] theorem jet2Ext_t (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (jet2Ext σ u p).t = p.2 := by rfl
@[simp] theorem jet2Ext_σ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (jet2Ext σ u p).σ = σ p := by rfl
@[simp] theorem jet2Ext_u (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (jet2Ext σ u p).u = u p := by rfl
@[simp] theorem jet2Ext_σy (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).σy = partialFst σ p := by rfl
@[simp] theorem jet2Ext_σt (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).σt = partialSnd σ p := by rfl
@[simp] theorem jet2Ext_uy (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).uy = partialFst u p := by rfl
@[simp] theorem jet2Ext_ut (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).ut = partialSnd u p := by rfl
@[simp] theorem jet2Ext_σyy (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).σyy = partialFst (partialFst σ) p := by rfl
@[simp] theorem jet2Ext_σyt (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).σyt = partialSnd (partialFst σ) p := by rfl
@[simp] theorem jet2Ext_σtt (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).σtt = partialSnd (partialSnd σ) p := by rfl
@[simp] theorem jet2Ext_uyy (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).uyy = partialFst (partialFst u) p := by rfl
@[simp] theorem jet2Ext_uyt (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).uyt = partialSnd (partialFst u) p := by rfl
@[simp] theorem jet2Ext_utt (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet2Ext σ u p).utt = partialSnd (partialSnd u) p := by rfl
theorem jet1Ext_def (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet1Ext σ u p = (jet2Ext σ u p).trunc1 := by rfl
@[simp] theorem jet1Ext_base (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (jet1Ext σ u p).base = ![p.1, p.2, σ p, u p] := by rfl

/-- Mixed second-partial symmetry condition ensuring `jet2Ext` represents symmetric 2-jets. -/
def IsSymmJet2Coords (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialFst (partialSnd σ) p = partialSnd (partialFst σ) p ∧
    partialFst (partialSnd u) p = partialSnd (partialFst u) p

@[simp] theorem isSymmJet2Coords_iff {σ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    IsSymmJet2Coords σ u p ↔
      partialFst (partialSnd σ) p = partialSnd (partialFst σ) p ∧
        partialFst (partialSnd u) p = partialSnd (partialFst u) p := by rfl

theorem isSymmJet2Coords_of_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) : IsSymmJet2Coords σ u p :=
  ⟨partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu hp⟩

private noncomputable def quadTaylor2 (y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  c + c₁ * (p.1 - y₀) + c₂ * (p.2 - t₀) +
    c₁₁ / 2 * (p.1 - y₀) ^ 2 + c₁₂ * (p.1 - y₀) * (p.2 - t₀) + c₂₂ / 2 * (p.2 - t₀) ^ 2

private lemma contDiff_quadTaylor2 (y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    ContDiff ℝ ∞ (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 - y₀) := contDiff_fst.sub contDiff_const
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - t₀) := contDiff_snd.sub contDiff_const
  refine ((((contDiff_const.add (contDiff_const.mul hx)).add
    (contDiff_const.mul ht)).add (contDiff_const.mul (hx.pow 2))).add
    ((contDiff_const.mul hx).mul ht)).add (contDiff_const.mul (ht.pow 2))

private lemma partials_quadTaylor2 (y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂ (y₀, t₀) = c ∧
      partialFst (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂) (y₀, t₀) = c₁ ∧
      partialSnd (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂) (y₀, t₀) = c₂ ∧
      partialFst (partialFst (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂)) (y₀, t₀) = c₁₁ ∧
      partialSnd (partialFst (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂)) (y₀, t₀) = c₁₂ ∧
      partialSnd (partialSnd (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂)) (y₀, t₀) = c₂₂ := by
  have h1 : partialFst (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂) =
      fun p : ℝ × ℝ ↦ c₁ + c₁₁ * (p.1 - y₀) + c₁₂ * (p.2 - t₀) := by
    ext p; rw [partialFst_def]
    have hx : HasDerivAt (fun x : ℝ ↦ x - y₀) 1 p.1 := (hasDerivAt_id p.1).sub_const y₀
    have hb := ((((hx.const_mul c₁).const_add c).add_const (c₂ * (p.2 - t₀))).add
      ((hx.pow 2).const_mul (c₁₁ / 2))).add ((hx.const_mul c₁₂).mul_const (p.2 - t₀))
      |>.add_const (c₂₂ / 2 * (p.2 - t₀) ^ 2)
    exact ((hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [quadTaylor2, Pi.add_apply, Pi.pow_apply])).congr_deriv (by ring)).deriv
  have h2 : partialSnd (quadTaylor2 y₀ t₀ c c₁ c₂ c₁₁ c₁₂ c₂₂) =
      fun p : ℝ × ℝ ↦ c₂ + c₁₂ * (p.1 - y₀) + c₂₂ * (p.2 - t₀) := by
    ext p; rw [partialSnd_def]
    have ht : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 p.2 := (hasDerivAt_id p.2).sub_const t₀
    have hb := ((((ht.const_mul c₂).const_add (c + c₁ * (p.1 - y₀))).add_const
      (c₁₁ / 2 * (p.1 - y₀) ^ 2)).add (ht.const_mul (c₁₂ * (p.1 - y₀)))).add
      ((ht.pow 2).const_mul (c₂₂ / 2))
    exact ((hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [quadTaylor2, Pi.add_apply, Pi.pow_apply])).congr_deriv (by ring)).deriv
  refine ⟨by simp [quadTaylor2], by rw [h1]; simp, by rw [h2]; simp, ?_, ?_, ?_⟩
  · rw [h1, partialFst_def]
    exact (((((hasDerivAt_id y₀).sub_const y₀).const_mul c₁₁).const_add c₁).add_const
      (c₁₂ * (t₀ - t₀))).congr_deriv (by ring) |>.deriv
  · rw [h1, partialSnd_def]
    exact ((((hasDerivAt_id t₀).sub_const t₀).const_mul c₁₂).const_add
      (c₁ + c₁₁ * (y₀ - y₀))).congr_deriv (by ring) |>.deriv
  · rw [h2, partialSnd_def]
    exact ((((hasDerivAt_id t₀).sub_const t₀).const_mul c₂₂).const_add
      (c₂ + c₁₂ * (y₀ - y₀))).congr_deriv (by ring) |>.deriv

/-- Every point `q : Jet2Coords` is realized as `jet2Ext σ u (q.y, q.t)` for `C^∞` quadratic
Taylor polynomials `σ, u`. -/
theorem exists_contDiff_jet2Ext_eq (q : Jet2Coords) :
    ∃ σ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ u ∧ jet2Ext σ u (q.y, q.t) = q := by
  let σ := quadTaylor2 q.y q.t q.σ q.σy q.σt q.σyy q.σyt q.σtt
  let u := quadTaylor2 q.y q.t q.u q.uy q.ut q.uyy q.uyt q.utt
  have hσ := partials_quadTaylor2 q.y q.t q.σ q.σy q.σt q.σyy q.σyt q.σtt
  have hu := partials_quadTaylor2 q.y q.t q.u q.uy q.ut q.uyy q.uyt q.utt
  refine ⟨σ, u, contDiff_quadTaylor2 _ _ _ _ _ _ _ _,
    contDiff_quadTaylor2 _ _ _ _ _ _ _ _, ?_⟩
  refine Jet2Coords.ext rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [σ, u, hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2,
      hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2]

/-! ### 3. Total Derivative Operators `D_y`, `D_t` and Chain Rules -/

/-- Total `y`-derivative `D_y f = f_y + σ_y f_σ + u_y f_u` on base functions `(Fin 4 → ℝ) → ℝ`. -/
noncomputable def totalDerivY (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) : ℝ :=
  fderiv ℝ f q.base ![1, 0, q.σy, q.uy]
/-- Total `t`-derivative `D_t f = f_t + σ_t f_σ + u_t f_u` on base functions `(Fin 4 → ℝ) → ℝ`. -/
noncomputable def totalDerivT (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) : ℝ :=
  fderiv ℝ f q.base ![0, 1, q.σt, q.ut]

theorem totalDerivY_def (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) :
    totalDerivY f q = fderiv ℝ f q.base ![1, 0, q.σy, q.uy] := by rfl
theorem totalDerivT_def (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) :
    totalDerivT f q = fderiv ℝ f q.base ![0, 1, q.σt, q.ut] := by rfl

/-- Coordinate expansion of `totalDerivY f q`. -/
theorem totalDerivY_eq_coord (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) :
    totalDerivY f q =
      partialCoord 0 f q.base + q.σy * partialCoord 2 f q.base +
        q.uy * partialCoord 3 f q.base := by
  rw [totalDerivY_def, fderiv_apply_eq_sum_partialCoord, Fin.sum_univ_four]; simp
/-- Coordinate expansion of `totalDerivT f q`. -/
theorem totalDerivT_eq_coord (f : (Fin 4 → ℝ) → ℝ) (q : Jet2Coords) :
    totalDerivT f q =
      partialCoord 1 f q.base + q.σt * partialCoord 2 f q.base +
        q.ut * partialCoord 3 f q.base := by
  rw [totalDerivT_def, fderiv_apply_eq_sum_partialCoord, Fin.sum_univ_four]; simp

@[simp] theorem totalDerivY_zero (q : Jet2Coords) :
    totalDerivY (0 : (Fin 4 → ℝ) → ℝ) q = 0 := by simp [totalDerivY_def]
@[simp] theorem totalDerivT_zero (q : Jet2Coords) :
    totalDerivT (0 : (Fin 4 → ℝ) → ℝ) q = 0 := by simp [totalDerivT_def]

/-- Additivity of `totalDerivY`. -/
theorem totalDerivY_add {f g : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) (hg : DifferentiableAt ℝ g q.base) :
    totalDerivY (f + g) q = totalDerivY f q + totalDerivY g q := by
  rw [totalDerivY_def, totalDerivY_def, totalDerivY_def, fderiv_add hf hg, add_apply]
/-- Additivity of `totalDerivT`. -/
theorem totalDerivT_add {f g : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) (hg : DifferentiableAt ℝ g q.base) :
    totalDerivT (f + g) q = totalDerivT f q + totalDerivT g q := by
  rw [totalDerivT_def, totalDerivT_def, totalDerivT_def, fderiv_add hf hg, add_apply]
/-- Scalar homogeneity of `totalDerivY`. -/
theorem totalDerivY_smul (c : ℝ) {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) : totalDerivY (c • f) q = c * totalDerivY f q := by
  rw [totalDerivY_def, totalDerivY_def, fderiv_const_smul hf c, smul_apply, smul_eq_mul]
/-- Scalar homogeneity of `totalDerivT`. -/
theorem totalDerivT_smul (c : ℝ) {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) : totalDerivT (c • f) q = c * totalDerivT f q := by
  rw [totalDerivT_def, totalDerivT_def, fderiv_const_smul hf c, smul_apply, smul_eq_mul]

/-- Chain rule along `(σ, u)` for `D_y`: `∂_y (f ∘ (y, t, σ, u)) = D_y(f)(j²(σ, u))`. -/
theorem partialFst_comp_base {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ Ω) (hu : ContDiffOn ℝ 1 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {f : (Fin 4 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f ![p.1, p.2, σ p, u p]) :
    partialFst (fun r ↦ f ![r.1, r.2, σ r, u r]) p = totalDerivY f (jet2Ext σ u p) := by
  have hvec : HasDerivAt (fun x ↦ ![x, p.2, σ (x, p.2), u (x, p.2)])
      ![1, 0, partialFst σ p, partialFst u p] p.1 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_id p.1
    · exact hasDerivAt_const p.1 p.2
    · exact (hσ.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · exact (hu.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  rw [partialFst_def, totalDerivY_def]
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hvec).deriv

/-- Chain rule along `(σ, u)` for `D_t`: `∂_t (f ∘ (y, t, σ, u)) = D_t(f)(j²(σ, u))`. -/
theorem partialSnd_comp_base {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ Ω) (hu : ContDiffOn ℝ 1 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {f : (Fin 4 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f ![p.1, p.2, σ p, u p]) :
    partialSnd (fun r ↦ f ![r.1, r.2, σ r, u r]) p = totalDerivT f (jet2Ext σ u p) := by
  have hvec : HasDerivAt (fun t ↦ ![p.1, t, σ (p.1, t), u (p.1, t)])
      ![0, 1, partialSnd σ p, partialSnd u p] p.2 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const p.2 p.1
    · exact hasDerivAt_id p.2
    · exact (hσ.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact (hu.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  rw [partialSnd_def, totalDerivT_def]
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hvec).deriv

/-- Total `y`-derivative `D_y F` on 1-jet functions `F : Jet2Coords → ℝ`. -/
noncomputable def totalDerivYJet (F : Jet2Coords → ℝ) (q : Jet2Coords) : ℝ :=
  fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
    ![1, 0, q.σy, q.uy, q.σyy, q.σyt, q.uyy, q.uyt, 0, 0, 0, 0, 0, 0]
/-- Total `t`-derivative `D_t F` on 1-jet functions `F : Jet2Coords → ℝ`. -/
noncomputable def totalDerivTJet (F : Jet2Coords → ℝ) (q : Jet2Coords) : ℝ :=
  fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
    ![0, 1, q.σt, q.ut, q.σyt, q.σtt, q.uyt, q.utt, 0, 0, 0, 0, 0, 0]

theorem totalDerivYJet_def (F : Jet2Coords → ℝ) (q : Jet2Coords) :
    totalDerivYJet F q = fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
      ![1, 0, q.σy, q.uy, q.σyy, q.σyt, q.uyy, q.uyt, 0, 0, 0, 0, 0, 0] := by rfl
theorem totalDerivTJet_def (F : Jet2Coords → ℝ) (q : Jet2Coords) :
    totalDerivTJet F q = fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
      ![0, 1, q.σt, q.ut, q.σyt, q.σtt, q.uyt, q.utt, 0, 0, 0, 0, 0, 0] := by rfl

@[simp] theorem totalDerivYJet_zero (q : Jet2Coords) :
    totalDerivYJet (0 : Jet2Coords → ℝ) q = 0 := by simp [totalDerivYJet_def]
@[simp] theorem totalDerivTJet_zero (q : Jet2Coords) :
    totalDerivTJet (0 : Jet2Coords → ℝ) q = 0 := by simp [totalDerivTJet_def]

private lemma totalDerivTJet_add' {F G : Jet2Coords → ℝ} {q : Jet2Coords}
    (hF : DifferentiableAt ℝ (fun v ↦ F (Jet2Coords.ofVec v)) q.toVec)
    (hG : DifferentiableAt ℝ (fun v ↦ G (Jet2Coords.ofVec v)) q.toVec) :
    totalDerivTJet (fun r ↦ F r + G r) q = totalDerivTJet F q + totalDerivTJet G q := by
  rw [totalDerivTJet_def, totalDerivTJet_def, totalDerivTJet_def]
  change fderiv ℝ (fun v ↦ F (Jet2Coords.ofVec v) + G (Jet2Coords.ofVec v)) q.toVec _ = _
  rw [fderiv_fun_add hF hG, add_apply]; rfl
private lemma totalDerivTJet_sub' {F G : Jet2Coords → ℝ} {q : Jet2Coords}
    (hF : DifferentiableAt ℝ (fun v ↦ F (Jet2Coords.ofVec v)) q.toVec)
    (hG : DifferentiableAt ℝ (fun v ↦ G (Jet2Coords.ofVec v)) q.toVec) :
    totalDerivTJet (fun r ↦ F r - G r) q = totalDerivTJet F q - totalDerivTJet G q := by
  rw [totalDerivTJet_def, totalDerivTJet_def, totalDerivTJet_def]
  change fderiv ℝ (fun v ↦ F (Jet2Coords.ofVec v) - G (Jet2Coords.ofVec v)) q.toVec _ = _
  rw [fderiv_fun_sub hF hG, sub_apply]; rfl
private lemma totalDerivTJet_mul' {F G : Jet2Coords → ℝ} {q : Jet2Coords}
    (hF : DifferentiableAt ℝ (fun v ↦ F (Jet2Coords.ofVec v)) q.toVec)
    (hG : DifferentiableAt ℝ (fun v ↦ G (Jet2Coords.ofVec v)) q.toVec) :
    totalDerivTJet (fun r ↦ F r * G r) q =
      F q * totalDerivTJet G q + G q * totalDerivTJet F q := by
  rw [totalDerivTJet_def, totalDerivTJet_def, totalDerivTJet_def]
  change fderiv ℝ (fun v ↦ F (Jet2Coords.ofVec v) * G (Jet2Coords.ofVec v)) q.toVec _ = _
  rw [fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; simp; rfl
/-- Scalar homogeneity of `totalDerivTJet`. -/
theorem totalDerivTJet_smul (c : ℝ) {F : Jet2Coords → ℝ} {q : Jet2Coords}
    (hF : DifferentiableAt ℝ (F ∘ Jet2Coords.ofVec) q.toVec) :
    totalDerivTJet (fun r ↦ c * F r) q = c * totalDerivTJet F q := by
  rw [totalDerivTJet_def, totalDerivTJet_def]
  change fderiv ℝ (fun v ↦ c * (F ∘ Jet2Coords.ofVec) v) q.toVec _ = _
  rw [fderiv_const_mul hF c, smul_apply, smul_eq_mul]

private noncomputable def baseProj14 : (Fin 14 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 4 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) ⟨i.1, by omega⟩
private lemma baseProj14_apply (v : Fin 14 → ℝ) : baseProj14 v = (Jet2Coords.ofVec v).base := by
  ext i; fin_cases i <;> rfl
private noncomputable def trunc1Proj14 : (Fin 14 → ℝ) →L[ℝ] (Fin 14 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 14 ↦
    if _h : i.1 < 8 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) i else 0
private lemma trunc1Proj14_apply (v : Fin 14 → ℝ) :
    trunc1Proj14 v = (Jet2Coords.ofVec v).trunc1.toVec := by ext i; fin_cases i <;> rfl

private lemma fderiv_ofVec_trunc1 {F : Jet2Coords → ℝ}
    (h1 : ∀ r : Jet2Coords, F r.trunc1 = F r) (q : Jet2Coords)
    (hF : DifferentiableAt ℝ (F ∘ Jet2Coords.ofVec) q.trunc1.toVec) :
    fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec =
      (fderiv ℝ (F ∘ Jet2Coords.ofVec) q.trunc1.toVec).comp trunc1Proj14 := by
  have htrunc : (F ∘ Jet2Coords.ofVec) ∘ trunc1Proj14 = F ∘ Jet2Coords.ofVec := by
    ext v; simp only [Function.comp_apply, trunc1Proj14_apply, Jet2Coords.ofVec_toVec, h1]
  have hpt : trunc1Proj14 q.toVec = q.trunc1.toVec := by
    rw [trunc1Proj14_apply, Jet2Coords.ofVec_toVec]
  have hcomp := (hpt ▸ hF).hasFDerivAt.comp q.toVec trunc1Proj14.hasFDerivAt
  rw [htrunc, hpt] at hcomp; exact hcomp.fderiv

/-- Chain rule along `jet1Ext` for `D_y` on 1-jet functions `F : Jet2Coords → ℝ`. -/
theorem partialFst_comp_jet1 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {F : Jet2Coords → ℝ}
    (h1 : ∀ r : Jet2Coords, F r.trunc1 = F r)
    (hF : DifferentiableAt ℝ (F ∘ Jet2Coords.ofVec) (jet1Ext σ u p).toVec) :
    partialFst (fun r ↦ F (jet1Ext σ u r)) p = totalDerivYJet F (jet2Ext σ u p) := by
  have hsymm := isSymmJet2Coords_of_contDiffOn hΩ hσ hu hp
  have hvec : HasDerivAt (fun x ↦ (jet1Ext σ u (x, p.2)).toVec)
      ![1, 0, (jet2Ext σ u p).σy, (jet2Ext σ u p).uy, (jet2Ext σ u p).σyy,
        (jet2Ext σ u p).σyt, (jet2Ext σ u p).uyy, (jet2Ext σ u p).uyt, 0, 0, 0, 0, 0, 0]
      p.1 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_id p.1
    · exact hasDerivAt_const p.1 p.2
    · exact ((hσ.of_le (by norm_num)).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · exact ((hu.of_le (by norm_num)).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · exact ((hσ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · change HasDerivAt (fun x ↦ partialSnd σ (x, p.2)) (partialSnd (partialFst σ) p) p.1
      rw [← hsymm.1, partialFst_def]
      exact ((hσ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · exact ((hu.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    · change HasDerivAt (fun x ↦ partialSnd u (x, p.2)) (partialSnd (partialFst u) p) p.1
      rw [← hsymm.2, partialFst_def]
      exact ((hu.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    all_goals exact hasDerivAt_const p.1 0
  have hdir : trunc1Proj14 ![1, 0, (jet2Ext σ u p).σy, (jet2Ext σ u p).uy,
      (jet2Ext σ u p).σyy, (jet2Ext σ u p).σyt, (jet2Ext σ u p).uyy,
      (jet2Ext σ u p).uyt, 0, 0, 0, 0, 0, 0] =
      ![1, 0, (jet2Ext σ u p).σy, (jet2Ext σ u p).uy, (jet2Ext σ u p).σyy,
        (jet2Ext σ u p).σyt, (jet2Ext σ u p).uyy, (jet2Ext σ u p).uyt, 0, 0, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  rw [partialFst_def]
  change deriv ((F ∘ Jet2Coords.ofVec) ∘ fun x ↦ (jet1Ext σ u (x, p.2)).toVec) p.1 = _
  rw [(hF.hasFDerivAt.comp_hasDerivAt p.1 hvec).deriv, totalDerivYJet_def,
    fderiv_ofVec_trunc1 h1 (jet2Ext σ u p) hF, ContinuousLinearMap.comp_apply, hdir]; rfl

/-- Chain rule along `jet1Ext` for `D_t` on 1-jet functions `F : Jet2Coords → ℝ`. -/
theorem partialSnd_comp_jet1 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {F : Jet2Coords → ℝ}
    (h1 : ∀ r : Jet2Coords, F r.trunc1 = F r)
    (hF : DifferentiableAt ℝ (F ∘ Jet2Coords.ofVec) (jet1Ext σ u p).toVec) :
    partialSnd (fun r ↦ F (jet1Ext σ u r)) p = totalDerivTJet F (jet2Ext σ u p) := by
  have hvec : HasDerivAt (fun t ↦ (jet1Ext σ u (p.1, t)).toVec)
      ![0, 1, (jet2Ext σ u p).σt, (jet2Ext σ u p).ut, (jet2Ext σ u p).σyt,
        (jet2Ext σ u p).σtt, (jet2Ext σ u p).uyt, (jet2Ext σ u p).utt, 0, 0, 0, 0, 0, 0]
      p.2 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const p.2 p.1
    · exact hasDerivAt_id p.2
    · exact ((hσ.of_le (by norm_num)).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact ((hu.of_le (by norm_num)).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact ((hσ.partialFst hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact ((hσ.partialSnd hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact ((hu.partialFst hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    · exact ((hu.partialSnd hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    all_goals exact hasDerivAt_const p.2 0
  have hdir : trunc1Proj14 ![0, 1, (jet2Ext σ u p).σt, (jet2Ext σ u p).ut,
      (jet2Ext σ u p).σyt, (jet2Ext σ u p).σtt, (jet2Ext σ u p).uyt,
      (jet2Ext σ u p).utt, 0, 0, 0, 0, 0, 0] =
      ![0, 1, (jet2Ext σ u p).σt, (jet2Ext σ u p).ut, (jet2Ext σ u p).σyt,
        (jet2Ext σ u p).σtt, (jet2Ext σ u p).uyt, (jet2Ext σ u p).utt, 0, 0, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  rw [partialSnd_def]
  change deriv ((F ∘ Jet2Coords.ofVec) ∘ fun t ↦ (jet1Ext σ u (p.1, t)).toVec) p.2 = _
  rw [(hF.hasFDerivAt.comp_hasDerivAt p.2 hvec).deriv, totalDerivTJet_def,
    fderiv_ofVec_trunc1 h1 (jet2Ext σ u p) hF, ContinuousLinearMap.comp_apply, hdir]; rfl

/-! ### 4. Prolongation Coefficients, Prolonged Action, and PDE Invariance -/

/-- First-order prolongation coefficient `ζ^1_y = D_y(η^1) - σ_y D_y(ξ^1) - σ_t D_y(ξ^2)`. -/
noncomputable def zeta1Y (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivY (eta1 X) q - q.σy * totalDerivY (xi1 X) q - q.σt * totalDerivY (xi2 X) q
/-- First-order prolongation coefficient `ζ^1_t = D_t(η^1) - σ_y D_t(ξ^1) - σ_t D_t(ξ^2)`. -/
noncomputable def zeta1T (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivT (eta1 X) q - q.σy * totalDerivT (xi1 X) q - q.σt * totalDerivT (xi2 X) q
/-- First-order prolongation coefficient `ζ^2_y = D_y(η^2) - u_y D_y(ξ^1) - u_t D_y(ξ^2)`. -/
noncomputable def zeta2Y (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivY (eta2 X) q - q.uy * totalDerivY (xi1 X) q - q.ut * totalDerivY (xi2 X) q
/-- First-order prolongation coefficient `ζ^2_t = D_t(η^2) - u_y D_t(ξ^1) - u_t D_t(ξ^2)`. -/
noncomputable def zeta2T (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivT (eta2 X) q - q.uy * totalDerivT (xi1 X) q - q.ut * totalDerivT (xi2 X) q
/-- Second-order prolongation coefficient `ζ^1_{yy}`. -/
noncomputable def zeta1YY (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivYJet (zeta1Y X) q - q.σyy * totalDerivY (xi1 X) q - q.σyt * totalDerivY (xi2 X) q
/-- Second-order prolongation coefficient `ζ^1_{ty}`. -/
noncomputable def zeta1TY (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivYJet (zeta1T X) q - q.σyt * totalDerivY (xi1 X) q - q.σtt * totalDerivY (xi2 X) q
/-- Second-order prolongation coefficient `ζ^1_{tt}`. -/
noncomputable def zeta1TT (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivTJet (zeta1T X) q - q.σyt * totalDerivT (xi1 X) q - q.σtt * totalDerivT (xi2 X) q
/-- Second-order prolongation coefficient `ζ^2_{yy}`. -/
noncomputable def zeta2YY (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivYJet (zeta2Y X) q - q.uyy * totalDerivY (xi1 X) q - q.uyt * totalDerivY (xi2 X) q
/-- Second-order prolongation coefficient `ζ^2_{ty}`. -/
noncomputable def zeta2TY (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivYJet (zeta2T X) q - q.uyt * totalDerivY (xi1 X) q - q.utt * totalDerivY (xi2 X) q
/-- Second-order prolongation coefficient `ζ^2_{tt}`. -/
noncomputable def zeta2TT (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : ℝ :=
  totalDerivTJet (zeta2T X) q - q.uyt * totalDerivT (xi1 X) q - q.utt * totalDerivT (xi2 X) q

theorem zeta1Y_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : zeta1Y X q =
    totalDerivY (eta1 X) q - q.σy * totalDerivY (xi1 X) q - q.σt * totalDerivY (xi2 X) q := by rfl
theorem zeta2Y_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : zeta2Y X q =
    totalDerivY (eta2 X) q - q.uy * totalDerivY (xi1 X) q - q.ut * totalDerivY (xi2 X) q := by rfl
theorem zeta2T_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : zeta2T X q =
    totalDerivT (eta2 X) q - q.uy * totalDerivT (xi1 X) q - q.ut * totalDerivT (xi2 X) q := by rfl
theorem zeta2TT_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) : zeta2TT X q =
    totalDerivTJet (zeta2T X) q - q.uyt * totalDerivT (xi1 X) q -
      q.utt * totalDerivT (xi2 X) q := by rfl

/-- Second prolongation action `X^{[2]}(F)` on a jet function `F : Jet2Coords → ℝ`. -/
noncomputable def prolong2Action (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (F : Jet2Coords → ℝ)
    (q : Jet2Coords) : ℝ :=
  fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
    ![xi1 X q.base, xi2 X q.base, eta1 X q.base, eta2 X q.base,
      zeta1Y X q, zeta1T X q, zeta2Y X q, zeta2T X q,
      zeta1YY X q, zeta1TY X q, zeta1TT X q, zeta2YY X q, zeta2TY X q, zeta2TT X q]

theorem prolong2Action_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (F : Jet2Coords → ℝ)
    (q : Jet2Coords) :
    prolong2Action X F q = fderiv ℝ (F ∘ Jet2Coords.ofVec) q.toVec
      ![xi1 X q.base, xi2 X q.base, eta1 X q.base, eta2 X q.base,
        zeta1Y X q, zeta1T X q, zeta2Y X q, zeta2T X q,
        zeta1YY X q, zeta1TY X q, zeta1TT X q, zeta2YY X q, zeta2TY X q, zeta2TT X q] := by
  rfl

/-- First PDE jet residual `E^1 = σ_y - δ u_{tt}`. -/
def jetE1 (δ : ℝ) (q : Jet2Coords) : ℝ := q.σy - δ * q.utt
/-- Second PDE jet residual `E^2 = u_y - (1 / δ) σ (1 + σ²)^n` (`β = 1`). -/
noncomputable def jetE2 (δ n : ℝ) (q : Jet2Coords) : ℝ :=
  q.uy - (1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n

theorem jetE1_def (δ : ℝ) : jetE1 δ = fun q ↦ q.σy - δ * q.utt := by rfl
@[simp] theorem jetE1_apply (δ : ℝ) (q : Jet2Coords) : jetE1 δ q = q.σy - δ * q.utt := by rfl
theorem jetE2_def (δ n : ℝ) :
    jetE2 δ n = fun q ↦ q.uy - (1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n := by rfl
@[simp] theorem jetE2_apply (δ n : ℝ) (q : Jet2Coords) :
    jetE2 δ n q = q.uy - (1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n := by rfl
theorem jetE1_jet2Ext (δ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jetE1 δ (jet2Ext σ u p) = residualE1 δ σ u p := by simp [residualE1_apply]
theorem jetE2_jet2Ext (δ n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jetE2 δ n (jet2Ext σ u p) = residualE2 δ 1 n σ u p := by simp [residualE2_apply]

/-- Second-prolongation infinitesimal symmetry condition on the PDE locus `E¹ = 0, E² = 0`. -/
def IsSecondProlongationSymmetry (δ n : ℝ) (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ q : Jet2Coords, jetE1 δ q = 0 → jetE2 δ n q = 0 →
    prolong2Action X (jetE1 δ) q = 0 ∧ prolong2Action X (jetE2 δ n) q = 0

@[simp] theorem isSecondProlongationSymmetry_iff {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} :
    IsSecondProlongationSymmetry δ n X ↔
      ∀ q : Jet2Coords, jetE1 δ q = 0 → jetE2 δ n q = 0 →
        prolong2Action X (jetE1 δ) q = 0 ∧ prolong2Action X (jetE2 δ n) q = 0 := by rfl

/-- Explicit formula for `X^[2](E^1)` at any jet point `q`. -/
theorem prolong2Action_jetE1 (δ : ℝ) (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) :
    prolong2Action X (jetE1 δ) q = zeta1Y X q - δ * zeta2TT X q := by
  let L : (Fin 14 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 4 -
      δ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 13
  have hcomp : jetE1 δ ∘ Jet2Coords.ofVec = L := by
    ext v; simp [L, jetE1_apply, Jet2Coords.ofVec, smul_eq_mul]
  rw [prolong2Action_def, hcomp, L.fderiv]; simp [L, smul_eq_mul]

/-- Explicit formula for `X^[2](E^2)` at any jet point `q`. -/
theorem prolong2Action_jetE2 (δ n : ℝ) (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (q : Jet2Coords) :
    prolong2Action X (jetE2 δ n) q =
      zeta2Y X q - (1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) *
        (1 + q.σ ^ 2) ^ (n - 1) * eta1 X q.base := by
  have hpos : 0 < 1 + q.σ ^ 2 := by positivity
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * q.σ) q.σ :=
    ((hasDerivAt_pow 2 q.σ).const_add 1).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ n)
      (n * (1 + q.σ ^ 2) ^ (n - 1) * (2 * q.σ)) q.σ :=
    (hbase.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
  have hσ_deriv : HasDerivAt (fun s : ℝ ↦ (1 / δ) * s * (1 + s ^ 2) ^ n)
      ((1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) * (1 + q.σ ^ 2) ^ (n - 1)) q.σ := by
    have hm := ((hasDerivAt_id q.σ).const_mul (1 / δ)).mul hpow
    convert hm using 1
    · ext s; simp [mul_assoc]
    · have h1 : (1 + q.σ ^ 2) ^ n = (1 + q.σ ^ 2) ^ (n - 1) * (1 + q.σ ^ 2) := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      rw [h1]; simp only [id_eq]; ring
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 2
  let p6 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 6
  let c := (1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) * (1 + q.σ ^ 2) ^ (n - 1)
  have hproj2 : HasFDerivAt (fun v : Fin 14 → ℝ ↦ (1 / δ) * v 2 * (1 + v 2 ^ 2) ^ n)
      ((ContinuousLinearMap.toSpanSingleton ℝ c).comp p2) q.toVec := by
    change HasFDerivAt ((fun s : ℝ ↦ (1 / δ) * s * (1 + s ^ 2) ^ n) ∘ p2) _ q.toVec
    exact (show HasDerivAt (fun s : ℝ ↦ (1 / δ) * s * (1 + s ^ 2) ^ n) c (p2 q.toVec) from
      hσ_deriv).hasFDerivAt.comp q.toVec p2.hasFDerivAt
  have hfull : HasFDerivAt (jetE2 δ n ∘ Jet2Coords.ofVec)
      (p6 - (ContinuousLinearMap.toSpanSingleton ℝ c).comp p2) q.toVec := by
    convert p6.hasFDerivAt.sub hproj2 using 1
    ext v; simp [p6, jetE2_apply, Jet2Coords.ofVec, mul_assoc]
  rw [prolong2Action_def, hfull.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, p2, p6, c, ContinuousLinearMap.proj_apply,
    Matrix.cons_val, eta1_apply, smul_eq_mul]
  ring

/-! #### Explicit Expansion of `ζ^2_{tt}`, `X^[2](E^1)`, and `X^[2](E^2)` -/

private lemma differentiated_base_comp {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) :
    HasFDerivAt (fun v : Fin 14 → ℝ ↦ f (Jet2Coords.ofVec v).base)
      ((fderiv ℝ f q.base).comp baseProj14) q.toVec := by
  have h1 : (fun v : Fin 14 → ℝ ↦ f (Jet2Coords.ofVec v).base) = f ∘ baseProj14 := by
    ext v; simp [baseProj14_apply]
  have hbase : baseProj14 q.toVec = q.base := by rw [baseProj14_apply, Jet2Coords.ofVec_toVec]
  have hf' : DifferentiableAt ℝ f (baseProj14 q.toVec) := hbase.symm ▸ hf
  rw [h1, ← hbase]
  exact hf'.hasFDerivAt.comp q.toVec baseProj14.hasFDerivAt

private lemma totalDerivTJet_comp_base {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : DifferentiableAt ℝ f q.base) :
    totalDerivTJet (fun r ↦ f r.base) q = totalDerivT f q := by
  rw [totalDerivTJet_def]
  change fderiv ℝ (fun v ↦ f (Jet2Coords.ofVec v).base) q.toVec _ = _
  rw [(differentiated_base_comp hf).fderiv, ContinuousLinearMap.comp_apply, totalDerivT_def]
  congr 1; ext i; fin_cases i <;> rfl

private lemma differentiableAt_proj14 (k : Fin 14) (q : Jet2Coords) :
    DifferentiableAt ℝ (fun v : Fin 14 → ℝ ↦ v k) q.toVec :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) k).differentiableAt

private lemma differentiableAt_totalDerivT {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : ContDiffAt ℝ 2 f q.base) :
    DifferentiableAt ℝ (fun v ↦ totalDerivT f (Jet2Coords.ofVec v)) q.toVec := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (partialCoord i f) q.base := fun i ↦
    (contDiffAt_partialCoord i hf (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun v : Fin 14 → ℝ ↦ totalDerivT f (Jet2Coords.ofVec v)) = fun v ↦
      partialCoord 1 f (Jet2Coords.ofVec v).base +
        v 5 * partialCoord 2 f (Jet2Coords.ofVec v).base +
        v 7 * partialCoord 3 f (Jet2Coords.ofVec v).base := by
    ext v; simp [totalDerivT_eq_coord, Jet2Coords.ofVec]
  rw [heq]
  exact ((differentiated_base_comp (hd 1)).differentiableAt.add
    ((differentiableAt_proj14 5 q).mul (differentiated_base_comp (hd 2)).differentiableAt)).add
    ((differentiableAt_proj14 7 q).mul (differentiated_base_comp (hd 3)).differentiableAt)

private lemma totalDerivTJet_totalDerivT {f : (Fin 4 → ℝ) → ℝ} {q : Jet2Coords}
    (hf : ContDiffAt ℝ 2 f q.base) :
    totalDerivTJet (totalDerivT f) q =
      totalDerivT (partialCoord 1 f) q + q.σt * totalDerivT (partialCoord 2 f) q +
        q.ut * totalDerivT (partialCoord 3 f) q + q.σtt * partialCoord 2 f q.base +
        q.utt * partialCoord 3 f q.base := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (partialCoord i f) q.base := fun i ↦
    (contDiffAt_partialCoord i hf (by norm_num)).differentiableAt one_ne_zero
  have heq : totalDerivT f = fun r ↦
      (partialCoord 1 f r.base + r.σt * partialCoord 2 f r.base) +
        r.ut * partialCoord 3 f r.base := by ext r; exact totalDerivT_eq_coord f r
  have h5 := differentiableAt_proj14 5 q
  have h7 := differentiableAt_proj14 7 q
  have hb1 := (differentiated_base_comp (hd 1)).differentiableAt
  have hb2 := (differentiated_base_comp (hd 2)).differentiableAt
  have hb3 := (differentiated_base_comp (hd 3)).differentiableAt
  have hσt : totalDerivTJet (fun r ↦ r.σt) q = q.σtt := by
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 5) _ _ = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hut : totalDerivTJet (fun r ↦ r.ut) q = q.utt := by
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 7) _ _ = _
    rw [ContinuousLinearMap.fderiv]; rfl
  rw [heq, totalDerivTJet_add' (hb1.add (h5.mul hb2)) (h7.mul hb3),
    totalDerivTJet_add' hb1 (h5.mul hb2), totalDerivTJet_mul' h5 hb2,
    totalDerivTJet_mul' h7 hb3, totalDerivTJet_comp_base (hd 1),
    totalDerivTJet_comp_base (hd 2), totalDerivTJet_comp_base (hd 3), hσt, hut]
  ring

/-- Explicit second-order expansion of `ζ^2_{tt}` for a `C²` vector field `X`. -/
theorem zeta2TT_eq_explicit {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {q : Jet2Coords}
    (hX : ContDiffAt ℝ 2 X q.base) :
    zeta2TT X q =
      (totalDerivT (partialCoord 1 (eta2 X)) q + q.σt * totalDerivT (partialCoord 2 (eta2 X)) q +
        q.ut * totalDerivT (partialCoord 3 (eta2 X)) q + q.σtt * partialCoord 2 (eta2 X) q.base +
        q.utt * partialCoord 3 (eta2 X) q.base) -
      q.uy * (totalDerivT (partialCoord 1 (xi1 X)) q +
        q.σt * totalDerivT (partialCoord 2 (xi1 X)) q +
        q.ut * totalDerivT (partialCoord 3 (xi1 X)) q + q.σtt * partialCoord 2 (xi1 X) q.base +
        q.utt * partialCoord 3 (xi1 X) q.base) -
      q.ut * (totalDerivT (partialCoord 1 (xi2 X)) q +
        q.σt * totalDerivT (partialCoord 2 (xi2 X)) q +
        q.ut * totalDerivT (partialCoord 3 (xi2 X)) q + q.σtt * partialCoord 2 (xi2 X) q.base +
        q.utt * partialCoord 3 (xi2 X) q.base) -
      2 * q.uyt * totalDerivT (xi1 X) q - 2 * q.utt * totalDerivT (xi2 X) q := by
  have hx1 : ContDiffAt ℝ 2 (xi1 X) q.base := (contDiffAt_pi.mp hX) 0
  have hx2 : ContDiffAt ℝ 2 (xi2 X) q.base := (contDiffAt_pi.mp hX) 1
  have he2 : ContDiffAt ℝ 2 (eta2 X) q.base := (contDiffAt_pi.mp hX) 3
  have h6 := differentiableAt_proj14 6 q
  have h7 := differentiableAt_proj14 7 q
  have huy : totalDerivTJet (fun r ↦ r.uy) q = q.uyt := by
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 6) _ _ = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hut : totalDerivTJet (fun r ↦ r.ut) q = q.utt := by
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 ↦ ℝ) 7) _ _ = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hfn : zeta2T X = fun r ↦
      (totalDerivT (eta2 X) r - r.uy * totalDerivT (xi1 X) r) -
        r.ut * totalDerivT (xi2 X) r := rfl
  rw [zeta2TT_def, hfn,
    totalDerivTJet_sub' ((differentiableAt_totalDerivT he2).sub
      (h6.mul (differentiableAt_totalDerivT hx1))) (h7.mul (differentiableAt_totalDerivT hx2)),
    totalDerivTJet_sub' (differentiableAt_totalDerivT he2)
      (h6.mul (differentiableAt_totalDerivT hx1)),
    totalDerivTJet_mul' h6 (differentiableAt_totalDerivT hx1),
    totalDerivTJet_mul' h7 (differentiableAt_totalDerivT hx2), huy, hut,
    totalDerivTJet_totalDerivT he2, totalDerivTJet_totalDerivT hx1,
    totalDerivTJet_totalDerivT hx2]
  ring

/-- On-locus evaluation formula for `X^[2](E^1)` when `E^1 = 0` and `E^2 = 0`. -/
theorem prolong2Action_jetE1_on_locus {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {q : Jet2Coords} (hX : ContDiffAt ℝ 2 X q.base)
    (hE1 : jetE1 δ q = 0) (hE2 : jetE2 δ n q = 0) :
    prolong2Action X (jetE1 δ) q =
      (partialCoord 0 (eta1 X) q.base + δ * q.utt * partialCoord 2 (eta1 X) q.base +
        ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (eta1 X) q.base -
        δ * q.utt * (partialCoord 0 (xi1 X) q.base + δ * q.utt * partialCoord 2 (xi1 X) q.base +
          ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (xi1 X) q.base) -
        q.σt * (partialCoord 0 (xi2 X) q.base + δ * q.utt * partialCoord 2 (xi2 X) q.base +
          ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (xi2 X) q.base)) -
      δ * ((totalDerivT (partialCoord 1 (eta2 X)) q +
        q.σt * totalDerivT (partialCoord 2 (eta2 X)) q +
        q.ut * totalDerivT (partialCoord 3 (eta2 X)) q +
        q.σtt * partialCoord 2 (eta2 X) q.base + q.utt * partialCoord 3 (eta2 X) q.base) -
        ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) *
          (totalDerivT (partialCoord 1 (xi1 X)) q +
            q.σt * totalDerivT (partialCoord 2 (xi1 X)) q +
            q.ut * totalDerivT (partialCoord 3 (xi1 X)) q +
            q.σtt * partialCoord 2 (xi1 X) q.base + q.utt * partialCoord 3 (xi1 X) q.base) -
        q.ut * (totalDerivT (partialCoord 1 (xi2 X)) q +
          q.σt * totalDerivT (partialCoord 2 (xi2 X)) q +
          q.ut * totalDerivT (partialCoord 3 (xi2 X)) q +
          q.σtt * partialCoord 2 (xi2 X) q.base + q.utt * partialCoord 3 (xi2 X) q.base) -
        2 * q.uyt * totalDerivT (xi1 X) q - 2 * q.utt * totalDerivT (xi2 X) q) := by
  have hσy : q.σy = δ * q.utt := sub_eq_zero.mp hE1
  have huy : q.uy = (1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n := sub_eq_zero.mp hE2
  rw [prolong2Action_jetE1, zeta1Y_def, totalDerivY_eq_coord, totalDerivY_eq_coord,
    totalDerivY_eq_coord, zeta2TT_eq_explicit hX, hσy, huy]

/-- On-locus evaluation formula for `X^[2](E^2)` when `E^1 = 0` and `E^2 = 0`. -/
theorem prolong2Action_jetE2_on_locus {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {q : Jet2Coords} (hE1 : jetE1 δ q = 0) (hE2 : jetE2 δ n q = 0) :
    prolong2Action X (jetE2 δ n) q =
      (partialCoord 0 (eta2 X) q.base + δ * q.utt * partialCoord 2 (eta2 X) q.base +
        ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (eta2 X) q.base -
        ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) *
          (partialCoord 0 (xi1 X) q.base + δ * q.utt * partialCoord 2 (xi1 X) q.base +
            ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (xi1 X) q.base) -
        q.ut * (partialCoord 0 (xi2 X) q.base + δ * q.utt * partialCoord 2 (xi2 X) q.base +
          ((1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n) * partialCoord 3 (xi2 X) q.base)) -
      (1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) * (1 + q.σ ^ 2) ^ (n - 1) * eta1 X q.base := by
  have hσy : q.σy = δ * q.utt := sub_eq_zero.mp hE1
  have huy : q.uy = (1 / δ) * q.σ * (1 + q.σ ^ 2) ^ n := sub_eq_zero.mp hE2
  rw [prolong2Action_jetE2, zeta2Y_def, totalDerivY_eq_coord, totalDerivY_eq_coord,
    totalDerivY_eq_coord, hσy, huy]

private lemma differentiableAt_zeta2T_of_contDiff {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hX : ContDiff ℝ 2 X) (q : Jet2Coords) :
    DifferentiableAt ℝ (zeta2T X ∘ Jet2Coords.ofVec) q.toVec := by
  have h1 := differentiableAt_totalDerivT ((contDiff_eta2 hX).contDiffAt (x := q.base))
  have h2 := differentiableAt_totalDerivT ((contDiff_xi1 hX).contDiffAt (x := q.base))
  have h3 := differentiableAt_totalDerivT ((contDiff_xi2 hX).contDiffAt (x := q.base))
  have heq : zeta2T X ∘ Jet2Coords.ofVec = fun v ↦
      totalDerivT (eta2 X) (Jet2Coords.ofVec v) - v 6 * totalDerivT (xi1 X) (Jet2Coords.ofVec v) -
        v 7 * totalDerivT (xi2 X) (Jet2Coords.ofVec v) := by
    ext v; simp [Function.comp_apply, zeta2T_def, Jet2Coords.ofVec]
  rw [heq]; exact (h1.sub ((differentiableAt_proj14 6 q).mul h2)).sub
    ((differentiableAt_proj14 7 q).mul h3)

/-- The zero vector field is a second-prolongation symmetry. -/
theorem isSecondProlongationSymmetry_zero (δ n : ℝ) : IsSecondProlongationSymmetry δ n 0 := by
  intro q _ _
  have h2t : zeta2T 0 = 0 := by ext r; simp [zeta2T_def]
  refine ⟨?_, ?_⟩
  · rw [prolong2Action_jetE1, zeta1Y_def, zeta2TT_def, h2t]; simp
  · rw [prolong2Action_jetE2, zeta2Y_def]; simp

/-- Scalar multiple of a `C²` symmetry is a symmetry. -/
theorem IsSecondProlongationSymmetry.smul {δ n c : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hX : ContDiff ℝ 2 X) (hsym : IsSecondProlongationSymmetry δ n X) :
    IsSecondProlongationSymmetry δ n (c • X) := by
  intro q hE1 hE2
  have hd : ∀ (f : (Fin 4 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (r : Jet2Coords),
      DifferentiableAt ℝ f r.base := fun f hf r ↦ hf.differentiable (by norm_num) r.base
  have h_z1Y : zeta1Y (c • X) q = c * zeta1Y X q := by
    rw [zeta1Y_def, zeta1Y_def, eta1_smul, xi1_smul, xi2_smul,
      totalDerivY_smul c (hd _ (contDiff_eta1 hX) q),
      totalDerivY_smul c (hd _ (contDiff_xi1 hX) q),
      totalDerivY_smul c (hd _ (contDiff_xi2 hX) q)]; ring
  have h_z2Y : zeta2Y (c • X) q = c * zeta2Y X q := by
    rw [zeta2Y_def, zeta2Y_def, eta2_smul, xi1_smul, xi2_smul,
      totalDerivY_smul c (hd _ (contDiff_eta2 hX) q),
      totalDerivY_smul c (hd _ (contDiff_xi1 hX) q),
      totalDerivY_smul c (hd _ (contDiff_xi2 hX) q)]; ring
  have h_z2T : zeta2T (c • X) = fun r ↦ c * zeta2T X r := by
    ext r; rw [zeta2T_def, zeta2T_def, eta2_smul, xi1_smul, xi2_smul,
      totalDerivT_smul c (hd _ (contDiff_eta2 hX) r),
      totalDerivT_smul c (hd _ (contDiff_xi1 hX) r),
      totalDerivT_smul c (hd _ (contDiff_xi2 hX) r)]; ring
  have h_z2TT : zeta2TT (c • X) q = c * zeta2TT X q := by
    rw [zeta2TT_def, zeta2TT_def, h_z2T, xi1_smul, xi2_smul,
      totalDerivTJet_smul c (differentiableAt_zeta2T_of_contDiff hX q),
      totalDerivT_smul c (hd _ (contDiff_xi1 hX) q),
      totalDerivT_smul c (hd _ (contDiff_xi2 hX) q)]; ring
  rcases hsym q hE1 hE2 with ⟨hs1, hs2⟩
  rw [prolong2Action_jetE1] at hs1; rw [prolong2Action_jetE2] at hs2
  rw [prolong2Action_jetE1, prolong2Action_jetE2]
  exact ⟨by rw [h_z1Y, h_z2TT]; linear_combination c * hs1,
    by rw [h_z2Y, eta1_smul, Pi.smul_apply, smul_eq_mul]; linear_combination c * hs2⟩

/-- Sum of two `C²` symmetries is a symmetry. -/
theorem IsSecondProlongationSymmetry.add {δ n : ℝ} {X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)
    (hsX : IsSecondProlongationSymmetry δ n X)
    (hsY : IsSecondProlongationSymmetry δ n Y) :
    IsSecondProlongationSymmetry δ n (X + Y) := by
  intro q hE1 hE2
  have hd : ∀ {Z : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (_ : ContDiff ℝ 2 Z) (f : (Fin 4 → ℝ) → ℝ)
      (_ : ContDiff ℝ 2 f) (r : Jet2Coords), DifferentiableAt ℝ f r.base :=
    fun _ _ hf r ↦ hf.differentiable (by norm_num) r.base
  have h_z1Y : zeta1Y (X + Y) q = zeta1Y X q + zeta1Y Y q := by
    rw [zeta1Y_def, zeta1Y_def, zeta1Y_def, eta1_add, xi1_add, xi2_add,
      totalDerivY_add (hd hX _ (contDiff_eta1 hX) q) (hd hY _ (contDiff_eta1 hY) q),
      totalDerivY_add (hd hX _ (contDiff_xi1 hX) q) (hd hY _ (contDiff_xi1 hY) q),
      totalDerivY_add (hd hX _ (contDiff_xi2 hX) q) (hd hY _ (contDiff_xi2 hY) q)]; ring
  have h_z2Y : zeta2Y (X + Y) q = zeta2Y X q + zeta2Y Y q := by
    rw [zeta2Y_def, zeta2Y_def, zeta2Y_def, eta2_add, xi1_add, xi2_add,
      totalDerivY_add (hd hX _ (contDiff_eta2 hX) q) (hd hY _ (contDiff_eta2 hY) q),
      totalDerivY_add (hd hX _ (contDiff_xi1 hX) q) (hd hY _ (contDiff_xi1 hY) q),
      totalDerivY_add (hd hX _ (contDiff_xi2 hX) q) (hd hY _ (contDiff_xi2 hY) q)]; ring
  have h_z2T : zeta2T (X + Y) = fun r ↦ zeta2T X r + zeta2T Y r := by
    ext r; rw [zeta2T_def, zeta2T_def, zeta2T_def, eta2_add, xi1_add, xi2_add,
      totalDerivT_add (hd hX _ (contDiff_eta2 hX) r) (hd hY _ (contDiff_eta2 hY) r),
      totalDerivT_add (hd hX _ (contDiff_xi1 hX) r) (hd hY _ (contDiff_xi1 hY) r),
      totalDerivT_add (hd hX _ (contDiff_xi2 hX) r) (hd hY _ (contDiff_xi2 hY) r)]; ring
  have h_z2TT : zeta2TT (X + Y) q = zeta2TT X q + zeta2TT Y q := by
    rw [zeta2TT_def, zeta2TT_def, zeta2TT_def, h_z2T, xi1_add, xi2_add,
      totalDerivTJet_add' (differentiableAt_zeta2T_of_contDiff hX q)
        (differentiableAt_zeta2T_of_contDiff hY q),
      totalDerivT_add (hd hX _ (contDiff_xi1 hX) q) (hd hY _ (contDiff_xi1 hY) q),
      totalDerivT_add (hd hX _ (contDiff_xi2 hX) q) (hd hY _ (contDiff_xi2 hY) q)]; ring
  rcases hsX q hE1 hE2 with ⟨hx1, hx2⟩
  rcases hsY q hE1 hE2 with ⟨hy1, hy2⟩
  rw [prolong2Action_jetE1] at hx1 hy1; rw [prolong2Action_jetE2] at hx2 hy2
  rw [prolong2Action_jetE1, prolong2Action_jetE2]
  exact ⟨by rw [h_z1Y, h_z2TT]; linear_combination hx1 + hy1,
    by rw [h_z2Y, eta1_add, Pi.add_apply]; linear_combination hx2 + hy2⟩

end Papers.arxiv_2409_15593
