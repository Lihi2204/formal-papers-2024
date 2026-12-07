/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Garetto, Bolys Sabitbek,
   "$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with
   multiplicities", arXiv:2405.04927 (v1), https://arxiv.org/abs/2405.04927. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.CompanionSchur
public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UpperTriangularHyperbolic

/-!
# Core Definitions for Higher-Order Hyperbolic Pseudodifferential Cauchy Problems

Defines the symbol-level and operator-level objects of Garetto and Sabitbek (`arXiv:2405.04927v1`):
- scalar symbol coercion (`Symbol.inclusion` to order `0`), zero-order symbol multiplication,
  recursive complete homogeneous and elementary symmetric symbol polynomials (`completeHomogSym`,
  `elemSymmSym`) with exact time-derivative formulas;
- the reduced first-order Sylvester companion matrix `companionMatrixSym`, lower-order matrix
  `lowerOrderMatrixSym`, Schur transformation `schurMatrixSym` (`T`), inverse `schurInvSym`
  (`T⁻¹`), upper-triangular principal symbol `upperTriPrincipalSym` (`P = T⁻¹ A T`), transformed
  lower-order blocks `dMatrixSym` (`D = T⁻¹ B T`) and `eMatrixSym` (`E = T⁻¹ D_t T`), and
  `transformedLowerSym` (`L = D - E`);
- the paper's higher-order hyperbolic admissibility (`IsHigherOrderHyperbolicOp`), Levi conditions
  (`MeetsHyperbolicLevi`), higher-order Sobolev and smooth (`H^∞` / `C^∞`) Cauchy solution
  predicates (`IsHigherOrderSobolevSol`, `IsHigherOrderSmoothSol`), and first-order companion
  system solution predicate (`IsCompanionSystemSol`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

/-! ### Order-0 scalar symbol algebra and symmetric symbol polynomials -/

section SymbolAlgebra

variable {n : ℕ}

/-- Scalar-valued symbol multiplication on `Symbol n ℂ ℂ 0`: `a ∘ b` viewed back in `S^0` via
`Symbol.inclusion (by norm_num : 0 + 0 ≤ 0)`. -/
@[expose] def mulSym0 (a b : Symbol n ℂ ℂ 0) : Symbol n ℂ ℂ 0 :=
  Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (a.comp b)

theorem coefficient_mulSym0 (a b : Symbol n ℂ ℂ 0) (x ξ : CoordinateSpace n) :
    (mulSym0 a b).coefficient (x, ξ) = (a.coefficient (x, ξ)).comp (b.coefficient (x, ξ)) := by
  simp [mulSym0, Symbol.coefficient_inclusion, Symbol.coefficient_comp]

@[simp]
theorem coefficient_mulSym0_one (a b : Symbol n ℂ ℂ 0) (x ξ : CoordinateSpace n) :
    ((mulSym0 a b).coefficient (x, ξ)) 1 =
      ((a.coefficient (x, ξ)) 1) * ((b.coefficient (x, ξ)) 1) := by
  simp only [coefficient_mulSym0, ContinuousLinearMap.comp_apply]
  have h := (a.coefficient (x, ξ)).map_smul ((b.coefficient (x, ξ)) 1) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  exact h

@[simp]
theorem mulSym0_zero (a : Symbol n ℂ ℂ 0) : mulSym0 a 0 = 0 := by
  ext1; funext p; simp [mulSym0]

@[simp]
theorem zero_mulSym0 (b : Symbol n ℂ ℂ 0) : mulSym0 0 b = 0 := by
  ext1; funext p; simp [mulSym0]

/-- Identity symbol `1 ∈ S^0(ℝⁿ; 𝓛(ℂ, ℂ))`. -/
@[expose] def oneSym0 (n : ℕ) : Symbol n ℂ ℂ 0 :=
  Symbol.const (ContinuousLinearMap.id ℂ ℂ)

@[simp]
theorem coefficient_oneSym0 (x ξ : CoordinateSpace n) :
    (oneSym0 n).coefficient (x, ξ) = ContinuousLinearMap.id ℂ ℂ := by
  simp [oneSym0, Symbol.coefficient_const]

theorem isSpatialConst_oneSym0 : IsSpatialConst (oneSym0 n) :=
  isSpatialConst_const _

@[simp]
theorem isUniform_oneSym0 : (oneSym0 n).IsUniform :=
  Symbol.isUniform_const _

theorem isSpatialConst_mulSym0 {a b : Symbol n ℂ ℂ 0} (ha : IsSpatialConst a)
    (hb : IsSpatialConst b) : IsSpatialConst (mulSym0 a b) :=
  (ha.comp hb).inclusion _

theorem isUniform_mulSym0 {a b : Symbol n ℂ ℂ 0} (ha : a.IsUniform) (hb : b.IsUniform) :
    (mulSym0 a b).IsUniform :=
  (ha.comp hb).inclusion _

theorem continuousOnUniform_mulSym0 {S : Set ℝ} {a b : ℝ → Symbol n ℂ ℂ 0}
    (ha : ContinuousOnUniform S a) (hb : ContinuousOnUniform S b) :
    ContinuousOnUniform S (fun t ↦ mulSym0 (a t) (b t)) :=
  (ha.comp hb).inclusion _

theorem hasTimeDerivWithinUniform_mulSym0 {S : Set ℝ} {a da b db : ℝ → Symbol n ℂ ℂ 0}
    (ha : HasTimeDerivWithinUniform S a da) (hb : HasTimeDerivWithinUniform S b db) :
    HasTimeDerivWithinUniform S (fun t ↦ mulSym0 (a t) (b t))
      (fun t ↦ mulSym0 (da t) (b t) + mulSym0 (a t) (db t)) := by
  simpa only [mulSym0, map_add] using (ha.comp hb).inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)

/-- Normalized order-`0` characteristic root symbol `μ_k(t, ξ) := λ_k(t, ξ) ⟨ξ⟩⁻¹ ∈ S^0`. -/
def normRootSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (k : ℕ) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  Symbol.inclusion (by norm_num : (1 : ℝ) + (-1) ≤ 0)
    ((lam k t).comp (japaneseBracket n ℂ (-1)))

/-- Time derivative `∂_t μ_k(t, ξ) = (∂_t λ_k(t, ξ)) ⟨ξ⟩⁻¹ ∈ S^0` of the normalized root. -/
def normRootDerivSym (dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (k : ℕ) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  Symbol.inclusion (by norm_num : (1 : ℝ) + (-1) ≤ 0)
    ((dlam k t).comp (japaneseBracket n ℂ (-1)))

@[simp]
theorem coefficient_normRootSym_one (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (k : ℕ) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    ((normRootSym lam k t).coefficient (x, ξ)) 1 =
      (((lam k t).coefficient (x, ξ)) 1) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) := by
  simp only [normRootSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    ContinuousLinearMap.comp_apply, coefficient_japaneseBracket]
  have h := ((lam k t).coefficient (x, ξ)).map_smul
    ((((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one] using h

@[simp]
theorem coefficient_normRootDerivSym_one (dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (k : ℕ) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    ((normRootDerivSym dlam k t).coefficient (x, ξ)) 1 =
      (((dlam k t).coefficient (x, ξ)) 1) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) := by
  simp only [normRootDerivSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    ContinuousLinearMap.comp_apply, coefficient_japaneseBracket]
  have h := ((dlam k t).coefficient (x, ξ)).map_smul
    ((((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one] using h

theorem isSpatialConst_normRootSym {lam : ℕ → ℝ → Symbol n ℂ ℂ 1} {k : ℕ} {t : ℝ}
    (h : IsSpatialConst (lam k t)) : IsSpatialConst (normRootSym lam k t) :=
  (h.comp (isSpatialConst_japaneseBracket (-1))).inclusion _

theorem isSpatialConst_normRootDerivSym {dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} {k : ℕ} {t : ℝ}
    (h : IsSpatialConst (dlam k t)) : IsSpatialConst (normRootDerivSym dlam k t) :=
  (h.comp (isSpatialConst_japaneseBracket (-1))).inclusion _

theorem continuousOnUniform_normRootSym {S : Set ℝ} {lam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {k : ℕ} (h : ContinuousOnUniform S (lam k)) :
    ContinuousOnUniform S (normRootSym lam k) :=
  (h.comp (continuousOnUniform_const S (isUniform_japaneseBracket (-1)))).inclusion _

theorem hasTimeDerivWithinUniform_normRootSym {S : Set ℝ} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {k : ℕ} (h : HasTimeDerivWithinUniform S (lam k) (dlam k)) :
    HasTimeDerivWithinUniform S (normRootSym lam k) (normRootDerivSym dlam k) := by
  have hc := (h.comp (hasTimeDerivWithinUniform_const S (isUniform_japaneseBracket (-1)))).inclusion
    (by norm_num : (1 : ℝ) + (-1) ≤ 0)
  have hzero : ∀ t : ℝ, (lam k t).comp (0 : Symbol n ℂ ℂ (-1)) = 0 := fun t ↦ by ext1; ext p; simp
  have hfun2 : (fun t ↦ Symbol.inclusion (by norm_num : (1 : ℝ) + (-1) ≤ 0)
      ((dlam k t).comp (japaneseBracket n ℂ (-1)) + (lam k t).comp 0)) =
      normRootDerivSym dlam k := funext fun t ↦ by rw [hzero t, add_zero]; rfl
  exact hfun2 ▸ hc

/-- Recursive order-`0` symbol realization of `h_d(μ_0(t), ..., μ_{k - 1}(t))`: corresponds to the
Schur entry `ω_{j, k}(t, ξ)` when `k ↦ k + 1` and `d = j - k`. -/
def completeHomogSym (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) : ℕ → ℕ → ℝ → Symbol n ℂ ℂ 0
  | _, 0, _ => oneSym0 n
  | 0, _ + 1, _ => 0
  | k + 1, d + 1, t =>
      completeHomogSym mu k (d + 1) t + mulSym0 (mu k t) (completeHomogSym mu (k + 1) d t)

@[simp]
theorem completeHomogSym_zero_deg (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    completeHomogSym mu k 0 t = oneSym0 n := by cases k <;> rw [completeHomogSym]

@[simp]
theorem completeHomogSym_zero_vars_succ (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (d : ℕ) (t : ℝ) :
    completeHomogSym mu 0 (d + 1) t = 0 := by rw [completeHomogSym]

@[simp]
theorem completeHomogSym_succ_succ (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ) :
    completeHomogSym mu (k + 1) (d + 1) t =
      completeHomogSym mu k (d + 1) t + mulSym0 (mu k t) (completeHomogSym mu (k + 1) d t) := by
  rw [completeHomogSym]

/-- Exact time derivative `∂_t h_d(μ_0(t), ..., μ_{k - 1}(t))` obtained by differentiating the
recursion of `completeHomogSym`. -/
def completeHomogDerivSym (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) : ℕ → ℕ → ℝ → Symbol n ℂ ℂ 0
  | _, 0, _ => 0
  | 0, _ + 1, _ => 0
  | k + 1, d + 1, t =>
      completeHomogDerivSym mu dmu k (d + 1) t +
        (mulSym0 (dmu k t) (completeHomogSym mu (k + 1) d t) +
          mulSym0 (mu k t) (completeHomogDerivSym mu dmu (k + 1) d t))

@[simp]
theorem completeHomogDerivSym_zero_deg (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    completeHomogDerivSym mu dmu k 0 t = 0 := by cases k <;> rw [completeHomogDerivSym]

@[simp]
theorem completeHomogDerivSym_zero_vars_succ (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (d : ℕ) (t : ℝ) :
    completeHomogDerivSym mu dmu 0 (d + 1) t = 0 := by rw [completeHomogDerivSym]

@[simp]
theorem completeHomogDerivSym_succ_succ (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ) :
    completeHomogDerivSym mu dmu (k + 1) (d + 1) t =
      completeHomogDerivSym mu dmu k (d + 1) t +
        (mulSym0 (dmu k t) (completeHomogSym mu (k + 1) d t) +
          mulSym0 (mu k t) (completeHomogDerivSym mu dmu (k + 1) d t)) := by
  rw [completeHomogDerivSym]

theorem coefficient_completeHomogSym_one (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    ((completeHomogSym mu k d t).coefficient (x, ξ)) 1 =
      completeHomog k d (fun r ↦ ((mu r t).coefficient (x, ξ)) 1) := by
  induction k generalizing d with
  | zero => cases d <;> simp
  | succ k ihk =>
    induction d with
    | zero => simp
    | succ d ihd =>
      simp only [completeHomogSym_succ_succ, Symbol.coefficient_add, Pi.add_apply, add_apply,
        coefficient_mulSym0_one, completeHomog_succ_succ, ihk (d + 1), ihd]

theorem isSpatialConst_completeHomogSym {mu : ℕ → ℝ → Symbol n ℂ ℂ 0} {t : ℝ}
    (hmu : ∀ r, IsSpatialConst (mu r t)) (k d : ℕ) :
    IsSpatialConst (completeHomogSym mu k d t) := by
  induction k generalizing d with
  | zero =>
    cases d <;> rw [completeHomogSym]
    exacts [isSpatialConst_oneSym0, isSpatialConst_zero 0]
  | succ k ihk =>
    induction d with
    | zero => rw [completeHomogSym]; exact isSpatialConst_oneSym0
    | succ d ihd =>
      rw [completeHomogSym]; exact (ihk (d + 1)).add (isSpatialConst_mulSym0 (hmu k) ihd)

theorem isSpatialConst_completeHomogDerivSym {mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0} {t : ℝ}
    (hmu : ∀ r, IsSpatialConst (mu r t)) (hdmu : ∀ r, IsSpatialConst (dmu r t)) (k d : ℕ) :
    IsSpatialConst (completeHomogDerivSym mu dmu k d t) := by
  induction k generalizing d with
  | zero =>
    cases d <;> rw [completeHomogDerivSym] <;> exact isSpatialConst_zero 0
  | succ k ihk =>
    induction d with
    | zero => rw [completeHomogDerivSym]; exact isSpatialConst_zero 0
    | succ d ihd =>
      rw [completeHomogDerivSym]
      exact (ihk (d + 1)).add
        ((isSpatialConst_mulSym0 (hdmu k) (isSpatialConst_completeHomogSym hmu (k + 1) d)).add
          (isSpatialConst_mulSym0 (hmu k) ihd))

theorem continuousOnUniform_completeHomogSym {S : Set ℝ} {mu : ℕ → ℝ → Symbol n ℂ ℂ 0}
    (hmu : ∀ r, ContinuousOnUniform S (mu r)) (k d : ℕ) :
    ContinuousOnUniform S (completeHomogSym mu k d) := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero =>
      simpa only [show completeHomogSym mu 0 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [completeHomogSym]] using continuousOnUniform_const S isUniform_oneSym0
    | succ d =>
      simpa only [show completeHomogSym mu 0 (d + 1) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [completeHomogSym]] using continuousOnUniform_zero S
  | succ k ihk =>
    induction d with
    | zero =>
      simpa only [show completeHomogSym mu (k + 1) 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [completeHomogSym]] using continuousOnUniform_const S isUniform_oneSym0
    | succ d ihd =>
      have h : completeHomogSym mu (k + 1) (d + 1) = fun t ↦
          completeHomogSym mu k (d + 1) t + mulSym0 (mu k t) (completeHomogSym mu (k + 1) d t) :=
        funext fun _ ↦ by rw [completeHomogSym]
      rw [h]; exact (ihk (d + 1)).add (continuousOnUniform_mulSym0 (hmu k) ihd)

theorem hasTimeDerivWithinUniform_completeHomogSym {S : Set ℝ}
    {mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0}
    (hmu : ∀ r, HasTimeDerivWithinUniform S (mu r) (dmu r)) (k d : ℕ) :
    HasTimeDerivWithinUniform S (completeHomogSym mu k d) (completeHomogDerivSym mu dmu k d) := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero =>
      simpa only [show completeHomogSym mu 0 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [completeHomogSym],
        show completeHomogDerivSym mu dmu 0 0 = fun _ ↦ 0 from
        funext fun _ ↦ by rw [completeHomogDerivSym]] using
        hasTimeDerivWithinUniform_const S isUniform_oneSym0
    | succ d =>
      simpa only [show completeHomogSym mu 0 (d + 1) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [completeHomogSym],
        show completeHomogDerivSym mu dmu 0 (d + 1) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [completeHomogDerivSym]] using
        hasTimeDerivWithinUniform_const S Symbol.isUniform_zero
  | succ k ihk =>
    induction d with
    | zero =>
      simpa only [show completeHomogSym mu (k + 1) 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [completeHomogSym],
        show completeHomogDerivSym mu dmu (k + 1) 0 = fun _ ↦ 0 from
        funext fun _ ↦ by rw [completeHomogDerivSym]] using
        hasTimeDerivWithinUniform_const S isUniform_oneSym0
    | succ d ihd =>
      have h1 : completeHomogSym mu (k + 1) (d + 1) = fun t ↦
          completeHomogSym mu k (d + 1) t + mulSym0 (mu k t) (completeHomogSym mu (k + 1) d t) :=
        funext fun _ ↦ by rw [completeHomogSym]
      have h2 : completeHomogDerivSym mu dmu (k + 1) (d + 1) = fun t ↦
          completeHomogDerivSym mu dmu k (d + 1) t +
            (mulSym0 (dmu k t) (completeHomogSym mu (k + 1) d t) +
              mulSym0 (mu k t) (completeHomogDerivSym mu dmu (k + 1) d t)) :=
        funext fun _ ↦ by rw [completeHomogDerivSym]
      rw [h1, h2]; exact (ihk (d + 1)).add (hasTimeDerivWithinUniform_mulSym0 (hmu k) ihd)

/-- Recursive order-`0` symbol realization of the elementary symmetric polynomial
`e_d(μ_0(t), ..., μ_{k - 1}(t))`. -/
def elemSymmSym (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) : ℕ → ℕ → ℝ → Symbol n ℂ ℂ 0
  | _, 0, _ => oneSym0 n
  | 0, _ + 1, _ => 0
  | k + 1, d + 1, t =>
      elemSymmSym mu k (d + 1) t + mulSym0 (mu k t) (elemSymmSym mu k d t)

@[simp]
theorem elemSymmSym_zero_deg (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    elemSymmSym mu k 0 t = oneSym0 n := by cases k <;> rw [elemSymmSym]

@[simp]
theorem elemSymmSym_zero_vars_succ (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (d : ℕ) (t : ℝ) :
    elemSymmSym mu 0 (d + 1) t = 0 := by rw [elemSymmSym]

@[simp]
theorem elemSymmSym_succ_succ (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ) :
    elemSymmSym mu (k + 1) (d + 1) t =
      elemSymmSym mu k (d + 1) t + mulSym0 (mu k t) (elemSymmSym mu k d t) := by rw [elemSymmSym]

theorem coefficient_elemSymmSym_one (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    ((elemSymmSym mu k d t).coefficient (x, ξ)) 1 =
      elemSymm k d (fun r ↦ ((mu r t).coefficient (x, ξ)) 1) := by
  induction k generalizing d with
  | zero => cases d <;> simp
  | succ k ihk =>
    cases d with
    | zero => simp
    | succ d =>
      simp only [elemSymmSym_succ_succ, Symbol.coefficient_add, Pi.add_apply, add_apply,
        coefficient_mulSym0_one, elemSymm_succ_succ, ihk (d + 1), ihk d]

theorem isSpatialConst_elemSymmSym {mu : ℕ → ℝ → Symbol n ℂ ℂ 0} {t : ℝ}
    (hmu : ∀ r, IsSpatialConst (mu r t)) (k d : ℕ) :
    IsSpatialConst (elemSymmSym mu k d t) := by
  induction k generalizing d with
  | zero =>
    cases d <;> rw [elemSymmSym]
    exacts [isSpatialConst_oneSym0, isSpatialConst_zero 0]
  | succ k ihk =>
    cases d with
    | zero => rw [elemSymmSym]; exact isSpatialConst_oneSym0
    | succ d => rw [elemSymmSym]; exact (ihk (d + 1)).add (isSpatialConst_mulSym0 (hmu k) (ihk d))

theorem continuousOnUniform_elemSymmSym {S : Set ℝ} {mu : ℕ → ℝ → Symbol n ℂ ℂ 0}
    (hmu : ∀ r, ContinuousOnUniform S (mu r)) (k d : ℕ) :
    ContinuousOnUniform S (elemSymmSym mu k d) := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero =>
      simpa only [show elemSymmSym mu 0 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [elemSymmSym]] using continuousOnUniform_const S isUniform_oneSym0
    | succ d =>
      simpa only [show elemSymmSym mu 0 (d + 1) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [elemSymmSym]] using continuousOnUniform_zero S
  | succ k ihk =>
    cases d with
    | zero =>
      simpa only [show elemSymmSym mu (k + 1) 0 = fun _ ↦ oneSym0 n from
        funext fun _ ↦ by rw [elemSymmSym]] using continuousOnUniform_const S isUniform_oneSym0
    | succ d =>
      have h : elemSymmSym mu (k + 1) (d + 1) = fun t ↦
          elemSymmSym mu k (d + 1) t + mulSym0 (mu k t) (elemSymmSym mu k d t) :=
        funext fun _ ↦ by rw [elemSymmSym]
      rw [h]; exact (ihk (d + 1)).add (continuousOnUniform_mulSym0 (hmu k) (ihk d))

end SymbolAlgebra

/-! ### Paper matrix symbols `A`, `B`, `T`, `T⁻¹`, `P`, `D`, `E`, and `L` -/

section PaperMatrices

variable {n m : ℕ}

/-- Reduced full bottom-row symbol `b_j(t, x, ξ) := A_{m - j}(t, x, ξ) ⟨ξ⟩^{j + 1 - m} ∈ S^1`
(in 0-based indexing `j : Fin m`, where the paper's 1-based `j_paper = j.1 + 1` gives
`A_{m - j} ⟨ξ⟩^{j - (m - 1)}`). -/
def bFullSym (A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)) (j : Fin m) (t : ℝ) :
    Symbol n ℂ ℂ 1 :=
  Symbol.inclusion (by
      have hj : j.1 < m := j.isLt
      have hcast : ((m - j.1 : ℕ) : ℝ) = (m : ℝ) - (j.1 : ℝ) := Nat.cast_sub hj.le
      linarith)
    ((A j t).comp (japaneseBracket n ℂ ((j.1 : ℝ) + 1 - (m : ℝ))))

theorem bFullSym_def (A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)) (j : Fin m)
    (t : ℝ) :
    bFullSym A j t =
      Symbol.inclusion (by
          have hj : j.1 < m := j.isLt
          have hcast : ((m - j.1 : ℕ) : ℝ) = (m : ℝ) - (j.1 : ℝ) := Nat.cast_sub hj.le
          linarith)
        ((A j t).comp (japaneseBracket n ℂ ((j.1 : ℝ) + 1 - (m : ℝ)))) := by
  rfl

/-- Reduced principal bottom-row symbol `b_{(j)}(t, ξ) := A_{(m - j)}(t, ξ) ⟨ξ⟩^{j + 1 - m} ∈ S^1`.
-/
def bPrincipalSym (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 1 :=
  bFullSym Aprin j t

theorem bPrincipalSym_def (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (j : Fin m) (t : ℝ) :
    bPrincipalSym Aprin j t = bFullSym Aprin j t := by
  rfl

/-- First-order companion matrix symbol `A(t, ξ) ∈ (S^1)^{m × m}` (Section 2, eq. (5) of the
paper). -/
def companionMatrixSym (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 1 :=
  if i.1 + 1 < m then
    if j.1 = i.1 + 1 then japaneseBracket n ℂ 1 else 0
  else
    bPrincipalSym Aprin j t

theorem companionMatrixSym_def (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (i j : Fin m) (t : ℝ) :
    companionMatrixSym Aprin i j t =
      if i.1 + 1 < m then
        if j.1 = i.1 + 1 then japaneseBracket n ℂ 1 else 0
      else
        bPrincipalSym Aprin j t := by
  rfl

/-- Zero-order bottom-row perturbation matrix `B(t, x, ξ) ∈ (S^0)^{m × m}` (Section 2, eq. (6) of
the paper), formed from the order-`0` symbols `Bdiff j t = b_j(t) - b_{(j)}(t) ∈ S^0`. -/
def lowerOrderMatrixSym (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (i j : Fin m) (t : ℝ) :
    Symbol n ℂ ℂ 0 :=
  if i.1 + 1 < m then 0 else Bdiff j t

theorem lowerOrderMatrixSym_def (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (i j : Fin m) (t : ℝ) :
    lowerOrderMatrixSym Bdiff i j t = if i.1 + 1 < m then 0 else Bdiff j t := by
  rfl

/-- Entry `ω_{i, j}(t, ξ)` (`0`-based `i, j : Fin m`) of the lower-unitriangular Schur matrix
`T(t, ξ) ∈ (S^0)^{m × m}` (Proposition 2.1). -/
def schurMatrixSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  if j.1 ≤ i.1 then completeHomogSym (normRootSym lam) (j.1 + 1) (i.1 - j.1) t else 0

theorem schurMatrixSym_def (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    schurMatrixSym lam i j t =
      if j.1 ≤ i.1 then completeHomogSym (normRootSym lam) (j.1 + 1) (i.1 - j.1) t else 0 := by
  rfl

/-- Time derivative `∂_t T_{i, j}(t, ξ) ∈ S^0` of the Schur matrix entries. -/
def schurMatrixDerivSym (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    Symbol n ℂ ℂ 0 :=
  if j.1 ≤ i.1 then
    completeHomogDerivSym (normRootSym lam) (normRootDerivSym dlam) (j.1 + 1) (i.1 - j.1) t
  else 0

theorem schurMatrixDerivSym_def (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    schurMatrixDerivSym lam dlam i j t =
      if j.1 ≤ i.1 then
        completeHomogDerivSym (normRootSym lam) (normRootDerivSym dlam) (j.1 + 1) (i.1 - j.1) t
      else 0 := by
  rfl

/-- Entry `(T⁻¹)_{i, j}(t, ξ)` of the lower-unitriangular inverse Schur matrix
`T⁻¹(t, ξ) ∈ (S^0)^{m × m}`. -/
def schurInvSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  if j.1 ≤ i.1 then
    ((-1 : ℂ) ^ (i.1 - j.1)) • elemSymmSym (normRootSym lam) i.1 (i.1 - j.1) t
  else 0

theorem schurInvSym_def (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    schurInvSym lam i j t =
      if j.1 ≤ i.1 then
        ((-1 : ℂ) ^ (i.1 - j.1)) • elemSymmSym (normRootSym lam) i.1 (i.1 - j.1) t
      else 0 := by
  rfl

/-- Upper-triangular principal symbol matrix `P(t, ξ) = (T⁻¹ A T)(t, ξ) ∈ (S^1)^{m × m}` with
diagonal entries `λ_i` and superdiagonal entries `⟨ξ⟩`. -/
def upperTriPrincipalSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 1 :=
  if i = j then lam i.1 t
  else if j.1 = i.1 + 1 then japaneseBracket n ℂ 1
  else 0

theorem upperTriPrincipalSym_def (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    upperTriPrincipalSym lam i j t =
      if i = j then lam i.1 t
      else if j.1 = i.1 + 1 then japaneseBracket n ℂ 1
      else 0 := by
  rfl

/-- Entry `d_{m, k}(t, x, ξ) := ∑_{j ≥ k} (b_j - b_{(j)}) ω_{j, k}` (`0`-based `k : Fin m`) of the
last row of `D = T⁻¹ B T = B T`. -/
def dLastRowSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0)
    (k : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  ∑ j : Fin m, mulSym0 (Bdiff j t) (schurMatrixSym lam j k t)

theorem dLastRowSym_def (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0)
    (k : Fin m) (t : ℝ) :
    dLastRowSym lam Bdiff k t =
      ∑ j : Fin m, mulSym0 (Bdiff j t) (schurMatrixSym lam j k t) := by
  rfl

/-- Matrix `D(t, x, ξ) = (T⁻¹ B T)(t, x, ξ) = (B T)(t, x, ξ) ∈ (S^0)^{m × m}`. -/
def dMatrixSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0)
    (i k : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  if i.1 + 1 < m then 0 else dLastRowSym lam Bdiff k t

theorem dMatrixSym_def (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0)
    (i k : Fin m) (t : ℝ) :
    dMatrixSym lam Bdiff i k t = if i.1 + 1 < m then 0 else dLastRowSym lam Bdiff k t := by
  rfl

/-- Entry `e_{i, j}(t, ξ) := (T⁻¹ D_t T)_{i, j} = (-i) ∑_k (T⁻¹)_{i, k} ∂_t ω_{k, j}` of the
strictly lower-triangular matrix `E = T⁻¹ D_t T ∈ (S^0)^{m × m}` (`D_t = -i ∂_t`). -/
def eMatrixSym (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  (-I : ℂ) • ∑ k : Fin m, mulSym0 (schurInvSym lam i k t) (schurMatrixDerivSym lam dlam k j t)

theorem eMatrixSym_def (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    eMatrixSym lam dlam i j t =
      (-I : ℂ) • ∑ k : Fin m,
        mulSym0 (schurInvSym lam i k t) (schurMatrixDerivSym lam dlam k j t) := by
  rfl

/-- Transformed zero-order matrix `L(t, x, ξ) := D(t, x, ξ) - E(t, ξ) ∈ (S^0)^{m × m}`. -/
def transformedLowerSym (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1)
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (i j : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
  dMatrixSym lam Bdiff i j t - eMatrixSym lam dlam i j t

theorem transformedLowerSym_def (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1)
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (i j : Fin m) (t : ℝ) :
    transformedLowerSym lam dlam Bdiff i j t =
      dMatrixSym lam Bdiff i j t - eMatrixSym lam dlam i j t := by rfl

theorem isSpatialConst_schurMatrixSym {lam : ℕ → ℝ → Symbol n ℂ ℂ 1} {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t)) (i j : Fin m) :
    IsSpatialConst (schurMatrixSym lam i j t) := by
  unfold schurMatrixSym; split_ifs
  exacts [isSpatialConst_completeHomogSym (fun r ↦ isSpatialConst_normRootSym (hlam r)) _ _,
    isSpatialConst_zero 0]

theorem isSpatialConst_schurInvSym {lam : ℕ → ℝ → Symbol n ℂ ℂ 1} {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t)) (i j : Fin m) :
    IsSpatialConst (schurInvSym lam i j t) := by
  unfold schurInvSym; split_ifs
  exacts [(isSpatialConst_elemSymmSym (fun r ↦ isSpatialConst_normRootSym (hlam r)) _ _).smul _,
    isSpatialConst_zero 0]

theorem isSpatialConst_schurMatrixDerivSym {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t)) (hdlam : ∀ r, IsSpatialConst (dlam r t))
    (i j : Fin m) : IsSpatialConst (schurMatrixDerivSym lam dlam i j t) := by
  unfold schurMatrixDerivSym; split_ifs
  exacts [isSpatialConst_completeHomogDerivSym (fun r ↦ isSpatialConst_normRootSym (hlam r))
    (fun r ↦ isSpatialConst_normRootDerivSym (hdlam r)) _ _, isSpatialConst_zero 0]

theorem continuousOnUniform_schurMatrixSym {S : Set ℝ} {lam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, ContinuousOnUniform S (lam r)) (i j : Fin m) :
    ContinuousOnUniform S (schurMatrixSym lam i j) := by
  unfold schurMatrixSym; split_ifs
  exacts [continuousOnUniform_completeHomogSym
    (fun r ↦ continuousOnUniform_normRootSym (hlam r)) _ _, continuousOnUniform_zero S]

theorem hasTimeDerivWithinUniform_schurMatrixSym {S : Set ℝ}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, HasTimeDerivWithinUniform S (lam r) (dlam r)) (i j : Fin m) :
    HasTimeDerivWithinUniform S (schurMatrixSym lam i j) (schurMatrixDerivSym lam dlam i j) := by
  unfold schurMatrixSym schurMatrixDerivSym; split_ifs
  exacts [hasTimeDerivWithinUniform_completeHomogSym
    (fun r ↦ hasTimeDerivWithinUniform_normRootSym (hlam r)) _ _,
    hasTimeDerivWithinUniform_const S Symbol.isUniform_zero]

theorem continuousOnUniform_schurInvSym {S : Set ℝ} {lam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, ContinuousOnUniform S (lam r)) (i j : Fin m) :
    ContinuousOnUniform S (schurInvSym lam i j) := by
  unfold schurInvSym; split_ifs
  exacts [(continuousOnUniform_elemSymmSym (fun r ↦ continuousOnUniform_normRootSym (hlam r))
    _ _).smul continuousOn_const, continuousOnUniform_zero S]

theorem continuousOnUniform_eMatrixSym {S : Set ℝ} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, HasTimeDerivWithinUniform S (lam r) (dlam r)) (i j : Fin m) :
    ContinuousOnUniform S (eMatrixSym lam dlam i j) :=
  (ContinuousOnUniform.sum Finset.univ fun k _ ↦
    continuousOnUniform_mulSym0
      (continuousOnUniform_schurInvSym (fun r ↦ (hlam r).continuousOnUniform) i k)
      (hasTimeDerivWithinUniform_schurMatrixSym hlam k j).continuousOnUniform_deriv).smul
    continuousOn_const

theorem continuousOnUniform_dMatrixSym {S : Set ℝ} {lam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hlam : ∀ r, ContinuousOnUniform S (lam r))
    (hBdiff : ∀ j, ContinuousOnUniform S (Bdiff j)) (i k : Fin m) :
    ContinuousOnUniform S (dMatrixSym lam Bdiff i k) := by
  unfold dMatrixSym dLastRowSym; split_ifs
  exacts [continuousOnUniform_zero S, ContinuousOnUniform.sum Finset.univ fun j _ ↦
    continuousOnUniform_mulSym0 (hBdiff j) (continuousOnUniform_schurMatrixSym hlam j k)]

end PaperMatrices

/-! ### Higher-order hyperbolic admissibility, Levi conditions, and solution predicates -/

section ProblemPredicates

/-- Admissibility of a higher-order weakly hyperbolic pseudodifferential operator
`D_t^m u - ∑_{j=0}^{m-1} A_{m-j}(t, x, D_x) D_t^j u` on `[0, T] × ℝⁿ` (`0 < T`, `1 ≤ n`, `2 ≤ m`)
with `x`-independent principal symbols `A_{(m-j)}(t, ξ)`, real `C¹([0, T], S¹)` characteristic
roots `λ_0, ..., λ_{m-1}`, and lower-order differences `Bdiff j = b_j - b_{(j)} ∈ C([0, T], S⁰)`. -/
@[expose] def IsHigherOrderHyperbolicOp {n m : ℕ} (T : ℝ)
    (A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) : Prop :=
  0 < T ∧ 1 ≤ n ∧ 2 ≤ m ∧
  (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (A j)) ∧
  (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (Aprin j)) ∧
  (∀ j : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (Aprin j t)) ∧
  (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (Bdiff j)) ∧
  (∀ j : Fin m, ∀ t ∈ Icc 0 T,
    bFullSym A j t - bPrincipalSym Aprin j t =
      Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t)) ∧
  (∀ k : ℕ, HasTimeDerivWithinUniform (Icc 0 T) (lam k) (dlam k)) ∧
  (∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (lam k t)) ∧
  (∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (dlam k t)) ∧
  (∀ k : Fin m, ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
    (((lam k.1 t).coefficient (x, ξ)) 1).im = 0) ∧
  ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
    Polynomial.X ^ m -
      ∑ j : Fin m, Polynomial.C (((Aprin j t).coefficient (x, ξ)) 1) * Polynomial.X ^ j.1 =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (((lam k.1 t).coefficient (x, ξ)) 1))

@[simp, grind =]
theorem isHigherOrderHyperbolicOp_iff {n m : ℕ} {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} :
    IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam ↔
      0 < T ∧ 1 ≤ n ∧ 2 ≤ m ∧
      (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (A j)) ∧
      (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (Aprin j)) ∧
      (∀ j : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (Aprin j t)) ∧
      (∀ j : Fin m, ContinuousOnUniform (Icc 0 T) (Bdiff j)) ∧
      (∀ j : Fin m, ∀ t ∈ Icc 0 T,
        bFullSym A j t - bPrincipalSym Aprin j t =
          Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t)) ∧
      (∀ k : ℕ, HasTimeDerivWithinUniform (Icc 0 T) (lam k) (dlam k)) ∧
      (∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (lam k t)) ∧
      (∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (dlam k t)) ∧
      (∀ k : Fin m, ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
        (((lam k.1 t).coefficient (x, ξ)) 1).im = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
        Polynomial.X ^ m -
          ∑ j : Fin m, Polynomial.C (((Aprin j t).coefficient (x, ξ)) 1) * Polynomial.X ^ j.1 =
          ∏ k : Fin m, (Polynomial.X - Polynomial.C (((lam k.1 t).coefficient (x, ξ)) 1)) :=
  Iff.rfl

/-- The paper's Levi conditions (Section 3.1, eq. (12), lines 799–805):
`e_{i, j} ∈ C([0, T], S^{j - i})` above the last row (`j < i`, `i + 1 < m`), and
`d_{m, k} - e_{m, k} ∈ C([0, T], S^{k - (m - 1)})` in the last row (`k + 1 < m`). -/
@[expose] def MeetsHyperbolicLevi {n m : ℕ} (T : ℝ)
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) : Prop :=
  (∀ i j : Fin m, ∀ hji : j.1 < i.1, i.1 + 1 < m →
    ∃ eLow : ℝ → Symbol n ℂ ℂ ((j.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) eLow ∧
      ∀ t ∈ Icc 0 T, eMatrixSym lam dlam i j t = Symbol.inclusion (by
        have hlt : (j.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hji; linarith) (eLow t)) ∧
  ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m →
    ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
      ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t - eMatrixSym lam dlam i k t = Symbol.inclusion (by
        have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t)

@[simp, grind =]
theorem meetsHyperbolicLevi_iff {n m : ℕ} {T : ℝ}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} :
    MeetsHyperbolicLevi T Bdiff lam dlam ↔
      (∀ i j : Fin m, ∀ hji : j.1 < i.1, i.1 + 1 < m →
        ∃ eLow : ℝ → Symbol n ℂ ℂ ((j.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) eLow ∧
          ∀ t ∈ Icc 0 T, eMatrixSym lam dlam i j t = Symbol.inclusion (by
            have hlt : (j.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hji; linarith) (eLow t)) ∧
      ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m →
        ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
          ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t - eMatrixSym lam dlam i k t =
            Symbol.inclusion (by
              have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t) :=
  Iff.rfl

/-- First-order companion system solution predicate at base Sobolev index `s ∈ ℝ` for
`D_t U = A(t, D_x) U + B(t, x, D_x) U + F`, `U(0) = U₀` on `[0, T]`. -/
@[expose] def IsCompanionSystemSol {n m : ℕ} (T s : ℝ)
    (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0)
    (U₀ : ∀ k : Fin m, H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ))
    (F U : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)) : Prop :=
  IsAnisotropicUpperTriangularSol T s (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff) U₀ F U

@[simp, grind =]
theorem isCompanionSystemSol_iff {n m : ℕ} {T s : ℝ}
    {Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {U₀ : ∀ k : Fin m, H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    {F U : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)} :
    IsCompanionSystemSol T s Aprin Bdiff U₀ F U ↔
      IsAnisotropicUpperTriangularSol T s
        (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff) U₀ F U := Iff.rfl

/-- Anisotropic Sobolev solution predicate at base index `s ∈ ℝ` for the scalar `m`-th order
hyperbolic Cauchy problem `D_t^m u - ∑_{j=0}^{m-1} A_{m-j}(t, x, D_x) D_t^j u = f(t, x)`,
`D_t^k u(0) = g_k` (`0 ≤ k < m`), represented via its `D_t`-jet `w_k = D_t^k u ∈ H^{s + m - 1}`. -/
@[expose] def IsHigherOrderSobolevSol {n m : ℕ} (T s : ℝ)
    (A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (g : Fin m → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ))
    (f u : ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)) : Prop :=
  ∃ w : Fin m → ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ),
    (∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T, w k t = u t) ∧
    (∀ k : Fin m, ContinuousOn (w k) (Icc 0 T)) ∧
    (∀ k : Fin m, w k 0 = g k) ∧
    ∃ dtw : Fin m → ℝ → H^{s + (m : ℝ) - 2}(CoordinateSpace n, ℂ),
      (∀ k : Fin m, ContinuousOn (dtw k) (Icc 0 T)) ∧
      (∀ k : Fin m, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun τ ↦ BesselPotentialSpace.inclusion
          (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1) (w k τ)) (dtw k t) (Icc 0 T) t) ∧
      (∀ k₁ k₂ : Fin m, k₂.1 = k₁.1 + 1 → ∀ t ∈ Icc 0 T,
        ((-I : ℂ) • (dtw k₁ t).toDistr) = (w k₂ t).toDistr) ∧
      ∀ k : Fin m, k.1 + 1 = m → ∀ t ∈ Icc 0 T, ∀ hA : ∀ j : Fin m, (A j t).IsUniform,
        ((-I : ℂ) • (dtw k t).toDistr) =
          (∑ j : Fin m, (sobolevMap (s + (m : ℝ) - 1) (A j t) (hA j) (w j t)).toDistr) +
          (f t).toDistr

@[simp, grind =]
theorem isHigherOrderSobolevSol_iff {n m : ℕ} {T s : ℝ}
    {A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {g : Fin m → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)}
    {f u : ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)} :
    IsHigherOrderSobolevSol T s A g f u ↔
      ∃ w : Fin m → ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ),
        (∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T, w k t = u t) ∧
        (∀ k : Fin m, ContinuousOn (w k) (Icc 0 T)) ∧
        (∀ k : Fin m, w k 0 = g k) ∧
        ∃ dtw : Fin m → ℝ → H^{s + (m : ℝ) - 2}(CoordinateSpace n, ℂ),
          (∀ k : Fin m, ContinuousOn (dtw k) (Icc 0 T)) ∧
          (∀ k : Fin m, ∀ t ∈ Icc 0 T,
            HasDerivWithinAt (fun τ ↦ BesselPotentialSpace.inclusion
              (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1) (w k τ)) (dtw k t) (Icc 0 T) t) ∧
          (∀ k₁ k₂ : Fin m, k₂.1 = k₁.1 + 1 → ∀ t ∈ Icc 0 T,
            ((-I : ℂ) • (dtw k₁ t).toDistr) = (w k₂ t).toDistr) ∧
          ∀ k : Fin m, k.1 + 1 = m → ∀ t ∈ Icc 0 T, ∀ hA : ∀ j : Fin m, (A j t).IsUniform,
            ((-I : ℂ) • (dtw k t).toDistr) =
              (∑ j : Fin m, (sobolevMap (s + (m : ℝ) - 1) (A j t) (hA j) (w j t)).toDistr) +
              (f t).toDistr := Iff.rfl

/-- Smooth (`H^∞(ℝⁿ, ℂ) ↪ C^∞(ℝⁿ, ℂ)`) solution predicate for the scalar `m`-th order Cauchy
problem on `[0, T]`: `u(t) ∈ H^∞(ℝⁿ, ℂ)` for all `t`, satisfying `IsHigherOrderSobolevSol` at all
scales `s ∈ ℝ`. -/
@[expose] def IsHigherOrderSmoothSol {n m : ℕ} (T : ℝ)
    (A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (g : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) : Prop :=
  ∃ hu : ∀ t, MemSmoothSobolev (u t), ∀ s : ℝ,
    IsHigherOrderSobolevSol T s A (fun k ↦ (hg k).toBessel (s + (m : ℝ) - 1))
      (fun t ↦ (hf t).toBessel (s + (m : ℝ) - 1)) (fun t ↦ (hu t).toBessel (s + (m : ℝ) - 1))

@[simp, grind =]
theorem isHigherOrderSmoothSol_iff {n m : ℕ} {T : ℝ}
    {A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {g : Fin m → 𝓢'(CoordinateSpace n, ℂ)} {hg : ∀ k, MemSmoothSobolev (g k)}
    {f : ℝ → 𝓢'(CoordinateSpace n, ℂ)} {hf : ∀ t, MemSmoothSobolev (f t)}
    {u : ℝ → 𝓢'(CoordinateSpace n, ℂ)} :
    IsHigherOrderSmoothSol T A g hg f hf u ↔
      ∃ hu : ∀ t, MemSmoothSobolev (u t), ∀ s : ℝ,
        IsHigherOrderSobolevSol T s A (fun k ↦ (hg k).toBessel (s + (m : ℝ) - 1))
          (fun t ↦ (hf t).toBessel (s + (m : ℝ) - 1))
          (fun t ↦ (hu t).toBessel (s + (m : ℝ) - 1)) := Iff.rfl

end ProblemPredicates

end Papers.arxiv_2405_04927
