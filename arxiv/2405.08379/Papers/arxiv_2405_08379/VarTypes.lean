module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable Types and Bound Invariance under Reflection Actions

This module formalizes extended-real domain shifts, relative variable types `t(x_{±i})`,
invariance of linear objectives, box bounds, and integrality under variable-type-preserving
signed permutations, the necessity of integral bounds on integer-constrained variables, and a
non-degenerate shifted mixed-integer nonlinear reflection-symmetry witness from Christopher Hojny,
*"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Extended-real bound shifts** (`Papers.arxiv_2405_08379`):
  - `subBot`, `subTop`, `reflUpperToBot`, `reflLowerToTop`: shift and reflection maps on
    `WithBot ℝ` and `WithTop ℝ`.
- **Variable types & invariance** (`Papers.arxiv_2405_08379`):
  - `VarType`, `MINLP.varType`, `MINLP.varType_neg_of_mem_centered`: relative variable-type
    encoding `t(x_{±i})`.
  - `MINLP.obj_reflAction_of_varType_eq`, `MINLP.bounds_reflAction_iff_of_varType_eq`,
    `MINLP.IntegralBoundsOnIntVars`, `MINLP.intVars_reflAction_iff_of_intBounds`: invariance of
    the linear objective, box bounds, and integrality on `P.intVars`.
- **Counterexample & intended-domain witness** (`Papers.arxiv_2405_08379`):
  - `counterexample_varType_eq_without_intBounds`: counterexample showing necessity of
    `MINLP.IntegralBoundsOnIntVars` for integrality preservation.
  - `exists_nontrivial_reflectionSymmetry_shifted`: non-degenerate shifted mixed-integer nonlinear
    program admitting a non-identity reflection symmetry moving a feasible point.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 4 (lines 1108–1188): `subBot`, `subTop`, `reflUpperToBot`, `reflLowerToTop`, `VarType`,
  `MINLP.varType`, `MINLP.varType_neg_of_mem_centered`, `MINLP.obj_reflAction_of_varType_eq`,
  `MINLP.bounds_reflAction_iff_of_varType_eq`, `MINLP.IntegralBoundsOnIntVars`,
  `MINLP.intVars_reflAction_iff_of_intBounds`.

## Formalization Notes

In Section 4 (lines 1172–1182), `MINLP.varType` encodes relative bounds `(ℓ_i - ξ_i, u_i - ξ_i)`
and `(ξ_i - u_i, ξ_i - ℓ_i)` (correcting a missing subscript `i` on `ξ` in line 1181); preserving
integrality on `P.intVars` under variable-type invariance additionally requires integral bounds on
integer-constrained variables (`MINLP.IntegralBoundsOnIntVars`, corresponding to presolved integer
bounds in Section 7.1, line 2850), shown necessary by
`counterexample_varType_eq_without_intBounds`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

section ExtendedRealShifts

/-- Translates a lower bound `b : WithBot ℝ` by subtracting `r`, preserving `⊥`. -/
def subBot (b : WithBot ℝ) (r : ℝ) : WithBot ℝ :=
  match b with
  | ⊥ => ⊥
  | (a : ℝ) => ((a - r : ℝ) : WithBot ℝ)

/-- Translates an upper bound `t : WithTop ℝ` by subtracting `r`, preserving `⊤`. -/
def subTop (t : WithTop ℝ) (r : ℝ) : WithTop ℝ :=
  match t with
  | ⊤ => ⊤
  | (a : ℝ) => ((a - r : ℝ) : WithTop ℝ)

/-- Reflects an upper bound `t : WithTop ℝ` around `r / 2` to a lower bound `(r - t : WithBot ℝ)`,
sending `⊤ ↦ ⊥`. -/
def reflUpperToBot (r : ℝ) (t : WithTop ℝ) : WithBot ℝ :=
  match t with
  | ⊤ => ⊥
  | (b : ℝ) => ((r - b : ℝ) : WithBot ℝ)

/-- Reflects a lower bound `b : WithBot ℝ` around `r / 2` to an upper bound `(r - b : WithTop ℝ)`,
sending `⊥ ↦ ⊤`. -/
def reflLowerToTop (r : ℝ) (b : WithBot ℝ) : WithTop ℝ :=
  match b with
  | ⊥ => ⊤
  | (a : ℝ) => ((r - a : ℝ) : WithTop ℝ)

lemma subBot_def (b : WithBot ℝ) (r : ℝ) :
    subBot b r = match b with | ⊥ => ⊥ | (a : ℝ) => ((a - r : ℝ) : WithBot ℝ) := rfl

lemma subTop_def (t : WithTop ℝ) (r : ℝ) :
    subTop t r = match t with | ⊤ => ⊤ | (a : ℝ) => ((a - r : ℝ) : WithTop ℝ) := rfl

lemma reflUpperToBot_def (r : ℝ) (t : WithTop ℝ) :
    reflUpperToBot r t = match t with | ⊤ => ⊥ | (b : ℝ) => ((r - b : ℝ) : WithBot ℝ) := rfl

lemma reflLowerToTop_def (r : ℝ) (b : WithBot ℝ) :
    reflLowerToTop r b = match b with | ⊥ => ⊤ | (a : ℝ) => ((r - a : ℝ) : WithTop ℝ) := rfl

@[simp, grind =] lemma subBot_bot (r : ℝ) : subBot ⊥ r = ⊥ := rfl

@[simp, grind =] lemma subBot_coe (a r : ℝ) :
    subBot (a : WithBot ℝ) r = ((a - r : ℝ) : WithBot ℝ) := rfl

@[simp, grind =] lemma subTop_top (r : ℝ) : subTop ⊤ r = ⊤ := rfl

@[simp, grind =] lemma subTop_coe (a r : ℝ) :
    subTop (a : WithTop ℝ) r = ((a - r : ℝ) : WithTop ℝ) := rfl

@[simp, grind =] lemma reflUpperToBot_top (r : ℝ) : reflUpperToBot r ⊤ = ⊥ := rfl

@[simp, grind =] lemma reflUpperToBot_coe (r b : ℝ) :
    reflUpperToBot r (b : WithTop ℝ) = ((r - b : ℝ) : WithBot ℝ) := rfl

@[simp, grind =] lemma reflLowerToTop_bot (r : ℝ) : reflLowerToTop r ⊥ = ⊤ := rfl

@[simp, grind =] lemma reflLowerToTop_coe (r a : ℝ) :
    reflLowerToTop r (a : WithBot ℝ) = ((r - a : ℝ) : WithTop ℝ) := rfl

@[simp, grind =] lemma subBot_zero (b : WithBot ℝ) : subBot b 0 = b := by
  cases b <;> simp

@[simp, grind =] lemma subTop_zero (t : WithTop ℝ) : subTop t 0 = t := by
  cases t <;> simp

@[simp, grind =] lemma subBot_eq_bot_iff {b : WithBot ℝ} {r : ℝ} :
    subBot b r = ⊥ ↔ b = ⊥ := by
  cases b <;> simp

@[simp, grind =] lemma subTop_eq_top_iff {t : WithTop ℝ} {r : ℝ} :
    subTop t r = ⊤ ↔ t = ⊤ := by
  cases t <;> simp

@[simp, grind =] lemma reflUpperToBot_eq_bot_iff {r : ℝ} {t : WithTop ℝ} :
    reflUpperToBot r t = ⊥ ↔ t = ⊤ := by
  cases t <;> simp

@[simp, grind =] lemma reflLowerToTop_eq_top_iff {r : ℝ} {b : WithBot ℝ} :
    reflLowerToTop r b = ⊤ ↔ b = ⊥ := by
  cases b <;> simp

lemma le_coe_iff_subBot_le_sub {b : WithBot ℝ} {x r : ℝ} :
    b ≤ (x : WithBot ℝ) ↔ subBot b r ≤ ((x - r : ℝ) : WithBot ℝ) := by
  cases b <;> simp

lemma coe_le_iff_sub_le_subTop {t : WithTop ℝ} {x r : ℝ} :
    (x : WithTop ℝ) ≤ t ↔ ((x - r : ℝ) : WithTop ℝ) ≤ subTop t r := by
  cases t <;> simp

lemma coe_le_iff_reflUpperToBot_le {t : WithTop ℝ} {x r : ℝ} :
    (x : WithTop ℝ) ≤ t ↔ reflUpperToBot r t ≤ ((r - x : ℝ) : WithBot ℝ) := by
  cases t with
  | top => simp
  | coe b =>
    simp only [reflUpperToBot_coe, WithTop.coe_le_coe, WithBot.coe_le_coe, sub_le_sub_iff_left]

lemma le_coe_iff_sub_le_reflLowerToTop {b : WithBot ℝ} {x r : ℝ} :
    b ≤ (x : WithBot ℝ) ↔ ((r - x : ℝ) : WithTop ℝ) ≤ reflLowerToTop r b := by
  cases b with
  | bot => simp
  | coe a =>
    simp only [reflLowerToTop_coe, WithBot.coe_le_coe, WithTop.coe_le_coe, sub_le_sub_iff_left]

end ExtendedRealShifts

/-- Variable type of a signed variable `x_{±i}` relative to its reflection center `ξ_i`:
relative lower and upper bounds, objective coefficient, and integrality status. -/
@[ext]
structure VarType where
  /-- Lower bound relative to the reflection center (`ℓ_i - ξ_i` or `ξ_i - u_i`). -/
  relLower : WithBot ℝ
  /-- Upper bound relative to the reflection center (`u_i - ξ_i` or `ξ_i - ℓ_i`). -/
  relUpper : WithTop ℝ
  /-- Objective coefficient (`c_i` or `-c_i`). -/
  objCoeff : ℝ
  /-- Whether the underlying variable is integer-constrained (`i ∈ ℐ`). -/
  isInt : Prop

namespace MINLP

section VariableTypes

variable {n m : ℕ} (P : MINLP n m)

/-- Type `t(x_{±i})` of a signed variable `p : Bool × Fin n` in `P`. -/
noncomputable def varType : Bool × Fin n → VarType
  | (false, i) =>
    ⟨subBot (P.lower i) (P.center i), subTop (P.upper i) (P.center i), P.c i, i ∈ P.intVars⟩
  | (true, i) =>
    ⟨reflUpperToBot (P.center i) (P.upper i), reflLowerToTop (P.center i) (P.lower i),
      -P.c i, i ∈ P.intVars⟩

@[simp, grind =] lemma varType_false (i : Fin n) :
    P.varType (false, i) =
      ⟨subBot (P.lower i) (P.center i), subTop (P.upper i) (P.center i),
        P.c i, i ∈ P.intVars⟩ := rfl

@[simp, grind =] lemma varType_true (i : Fin n) :
    P.varType (true, i) =
      ⟨reflUpperToBot (P.center i) (P.upper i), reflLowerToTop (P.center i) (P.lower i),
        -P.c i, i ∈ P.intVars⟩ := rfl

@[simp, grind =] lemma singleConstraint_varType (k : Fin m) :
    (P.singleConstraint k).varType = P.varType := rfl

/-- For every centered coordinate `i ∈ P.centeredSet`, the relative lower and upper bounds of
`x_{-i}` coincide with those of `x_i`. -/
theorem varType_neg_of_mem_centered {i : Fin n} (hi : i ∈ P.centeredSet) :
    (P.varType (true, i)).relLower = (P.varType (false, i)).relLower ∧
      (P.varType (true, i)).relUpper = (P.varType (false, i)).relUpper := by
  rcases hi with ⟨hlo, hhi⟩ | ⟨a, b, hlo, hhi⟩
  · simp [hlo, hhi]
  · have hc : P.center i = (a + b) / 2 := P.center_coe_coe hlo hhi
    simp only [varType_true, varType_false, hlo, hhi, hc, reflUpperToBot_coe, subBot_coe,
      reflLowerToTop_coe, subTop_coe]
    constructor <;> congr 1 <;> ring

private lemma varType_inv_eq_of_varType_eq {γ : SignedPerm n}
    (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (p : Bool × Fin n) :
    P.varType (toSignedEquiv γ⁻¹ p) = P.varType p := by
  have h1 := (h ((toSignedEquiv γ).symm p)).symm
  rw [Equiv.apply_symm_apply] at h1
  simpa [toSignedEquiv_inv] using h1

/-- If `γ` preserves variable types `P.varType`, then `reflAction P.center γ` preserves the
linear objective `P.obj`. -/
theorem obj_reflAction_of_varType_eq {γ : SignedPerm n}
    (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (x : Fin n → ℝ) :
    P.obj (reflAction P.center γ x) = P.obj x := by
  have hcoeff : ∀ i : Fin n,
      P.c (γ.perm i) * (if γ.sign i then (-1 : ℝ) else 1) = P.c i := fun i ↦ by
    have hp := congrArg VarType.objCoeff (h (false, i))
    cases hs : γ.sign i <;> simp [toSignedEquiv_apply, hs] at hp ⊢ <;> linarith
  have hsum_reindex :
      (∑ i : Fin n, P.c (γ.perm i) * reflAction P.center γ x (γ.perm i)) =
        ∑ k : Fin n, P.c k * reflAction P.center γ x k :=
    Equiv.sum_comp γ.perm (fun k ↦ P.c k * reflAction P.center γ x k)
  have hconst :
      (∑ i : Fin n, P.c (γ.perm i) * P.center (γ.perm i)) =
        ∑ k : Fin n, P.c k * P.center k :=
    Equiv.sum_comp γ.perm (fun k ↦ P.c k * P.center k)
  rw [obj_def, ← hsum_reindex]
  have hterm : ∀ i : Fin n,
      P.c (γ.perm i) * reflAction P.center γ x (γ.perm i) =
        P.c (γ.perm i) * P.center (γ.perm i) + P.c i * x i - P.c i * P.center i := fun i ↦ by
    rw [reflAction_apply_perm]
    have hci := hcoeff i
    calc
      P.c (γ.perm i) *
          (P.center (γ.perm i) + (if γ.sign i then (-1 : ℝ) else 1) * (x i - P.center i))
          = P.c (γ.perm i) * P.center (γ.perm i) +
              (P.c (γ.perm i) * (if γ.sign i then (-1 : ℝ) else 1)) * (x i - P.center i) := by
            ring
      _ = P.c (γ.perm i) * P.center (γ.perm i) + P.c i * (x i - P.center i) := by rw [hci]
      _ = P.c (γ.perm i) * P.center (γ.perm i) + P.c i * x i - P.c i * P.center i := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst, obj_def]
  ring

private lemma bounds_reflAction_of_varType_eq {γ : SignedPerm n}
    (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (x : Fin n → ℝ)
    (hx : ∀ i, P.lower i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ P.upper i) :
    ∀ k, P.lower k ≤ (reflAction P.center γ x k : WithBot ℝ) ∧
      (reflAction P.center γ x k : WithTop ℝ) ≤ P.upper k := by
  intro k
  let i : Fin n := γ⁻¹.perm k
  have hik : γ.perm i = k := by simp [i]
  rw [← hik, reflAction_apply_perm]
  have hp := h (false, i)
  have hxi := hx i
  cases hs : γ.sign i
  · simp only [toSignedEquiv_apply, Bool.xor_false, hs, varType_false] at hp
    have hlo : subBot (P.lower (γ.perm i)) (P.center (γ.perm i)) =
        subBot (P.lower i) (P.center i) := congrArg VarType.relLower hp
    have hhi : subTop (P.upper (γ.perm i)) (P.center (γ.perm i)) =
        subTop (P.upper i) (P.center i) := congrArg VarType.relUpper hp
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    constructor
    · rw [le_coe_iff_subBot_le_sub (r := P.center (γ.perm i)), hlo]
      have hdiff : P.center (γ.perm i) + (x i - P.center i) - P.center (γ.perm i) =
          x i - P.center i := by ring
      rw [hdiff]
      exact (le_coe_iff_subBot_le_sub (r := P.center i)).mp hxi.1
    · rw [coe_le_iff_sub_le_subTop (r := P.center (γ.perm i)), hhi]
      have hdiff : P.center (γ.perm i) + (x i - P.center i) - P.center (γ.perm i) =
          x i - P.center i := by ring
      rw [hdiff]
      exact (coe_le_iff_sub_le_subTop (r := P.center i)).mp hxi.2
  · simp only [toSignedEquiv_apply, Bool.xor_false, hs, varType_true, varType_false] at hp
    have hlo : reflUpperToBot (P.center (γ.perm i)) (P.upper (γ.perm i)) =
        subBot (P.lower i) (P.center i) := congrArg VarType.relLower hp
    have hhi : reflLowerToTop (P.center (γ.perm i)) (P.lower (γ.perm i)) =
        subTop (P.upper i) (P.center i) := congrArg VarType.relUpper hp
    simp only [↓reduceIte]
    constructor
    · rw [le_coe_iff_sub_le_reflLowerToTop (r := P.center (γ.perm i)), hhi]
      have hdiff : P.center (γ.perm i) -
          (P.center (γ.perm i) + -1 * (x i - P.center i)) = x i - P.center i := by ring
      rw [hdiff]
      exact (coe_le_iff_sub_le_subTop (r := P.center i)).mp hxi.2
    · rw [coe_le_iff_reflUpperToBot_le (r := P.center (γ.perm i)), hlo]
      have hdiff : P.center (γ.perm i) -
          (P.center (γ.perm i) + -1 * (x i - P.center i)) = x i - P.center i := by ring
      rw [hdiff]
      exact (le_coe_iff_subBot_le_sub (r := P.center i)).mp hxi.1

/-- If `γ` preserves variable types `P.varType`, then `reflAction P.center γ` preserves the box
bounds of `P` in both directions. -/
theorem bounds_reflAction_iff_of_varType_eq {γ : SignedPerm n}
    (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (x : Fin n → ℝ) :
    (∀ i, P.lower i ≤ (reflAction P.center γ x i : WithBot ℝ) ∧
        (reflAction P.center γ x i : WithTop ℝ) ≤ P.upper i) ↔
      (∀ i, P.lower i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ P.upper i) := by
  refine ⟨fun hy ↦ ?_, bounds_reflAction_of_varType_eq P h x⟩
  have hinv := P.varType_inv_eq_of_varType_eq h
  have hres := bounds_reflAction_of_varType_eq P hinv (reflAction P.center γ x) hy
  rw [reflAction_inv_left] at hres
  exact hres

/-- Property that every finite lower or upper bound on an integer variable `i ∈ P.intVars` is an
integer. -/
def IntegralBoundsOnIntVars : Prop :=
  ∀ i ∈ P.intVars,
    (∀ a : ℝ, P.lower i = (a : WithBot ℝ) → ∃ z : ℤ, a = z) ∧
      (∀ b : ℝ, P.upper i = (b : WithTop ℝ) → ∃ z : ℤ, b = z)

lemma integralBoundsOnIntVars_def :
    P.IntegralBoundsOnIntVars =
      (∀ i ∈ P.intVars,
        (∀ a : ℝ, P.lower i = (a : WithBot ℝ) → ∃ z : ℤ, a = z) ∧
          (∀ b : ℝ, P.upper i = (b : WithTop ℝ) → ∃ z : ℤ, b = z)) := rfl

@[simp, grind =] lemma integralBoundsOnIntVars_iff :
    P.IntegralBoundsOnIntVars ↔
      ∀ i ∈ P.intVars,
        (∀ a : ℝ, P.lower i = (a : WithBot ℝ) → ∃ z : ℤ, a = z) ∧
          (∀ b : ℝ, P.upper i = (b : WithTop ℝ) → ∃ z : ℤ, b = z) := Iff.rfl

private lemma intVars_reflAction_of_intBounds {γ : SignedPerm n}
    (hbounds : P.IntegralBoundsOnIntVars)
    (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (x : Fin n → ℝ)
    (hx : ∀ i ∈ P.intVars, ∃ z : ℤ, x i = z) :
    ∀ k ∈ P.intVars, ∃ z : ℤ, reflAction P.center γ x k = z := by
  intro k hk
  let i : Fin n := γ⁻¹.perm k
  have hik : γ.perm i = k := by simp [i]
  have hp := h (false, i)
  have hint_eq : (γ.perm i ∈ P.intVars) = (i ∈ P.intVars) := by
    have his := congrArg VarType.isInt hp
    cases hs : γ.sign i <;>
      simp only [toSignedEquiv_apply, Bool.xor_false, hs, varType_true,
        varType_false, eq_iff_iff] at his <;>
      exact propext his
  have hi : i ∈ P.intVars := by rwa [← hint_eq, hik]
  obtain ⟨zx, hzx⟩ := hx i hi
  rw [← hik, reflAction_apply_perm]
  cases hs : γ.sign i
  · simp only [toSignedEquiv_apply, Bool.xor_false, hs, varType_false] at hp
    have hlo : subBot (P.lower (γ.perm i)) (P.center (γ.perm i)) =
        subBot (P.lower i) (P.center i) := congrArg VarType.relLower hp
    have hhi : subTop (P.upper (γ.perm i)) (P.center (γ.perm i)) =
        subTop (P.upper i) (P.center i) := congrArg VarType.relUpper hp
    have hshift : ∃ d : ℤ, P.center (γ.perm i) - P.center i = d := by
      cases hli : P.lower i with
      | bot =>
        have hlk : P.lower (γ.perm i) = ⊥ := subBot_eq_bot_iff.mp (by rw [hlo, hli]; rfl)
        rw [P.center_eq_zero_of_lower_eq_bot hli, P.center_eq_zero_of_lower_eq_bot hlk]
        exact ⟨0, by norm_num⟩
      | coe a₁ =>
        have hne_bot : subBot (P.lower (γ.perm i)) (P.center (γ.perm i)) ≠ ⊥ := by
          rw [hlo, hli, subBot_coe]
          exact WithBot.coe_ne_bot
        cases hlk : P.lower (γ.perm i) with
        | bot => exact absurd (by simp [hlk]) hne_bot
        | coe a₂ =>
          cases hui : P.upper i with
          | top =>
            have huk : P.upper (γ.perm i) = ⊤ := subTop_eq_top_iff.mp (by rw [hhi, hui]; rfl)
            rw [P.center_eq_zero_of_upper_eq_top hui, P.center_eq_zero_of_upper_eq_top huk]
            exact ⟨0, by norm_num⟩
          | coe b₁ =>
            have hne_top : subTop (P.upper (γ.perm i)) (P.center (γ.perm i)) ≠ ⊤ := by
              rw [hhi, hui, subTop_coe]
              exact WithTop.coe_ne_top
            cases huk : P.upper (γ.perm i) with
            | top => exact absurd (by simp [huk]) hne_top
            | coe b₂ =>
              rw [hlk, hli, subBot_coe, subBot_coe, WithBot.coe_inj] at hlo
              obtain ⟨za₁, hza₁⟩ := (hbounds i hi).1 a₁ hli
              obtain ⟨za₂, hza₂⟩ := (hbounds (γ.perm i) (hik ▸ hk)).1 a₂ hlk
              refine ⟨za₂ - za₁, ?_⟩
              push_cast
              linarith
    obtain ⟨d, hd⟩ := hshift
    refine ⟨zx + d, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    push_cast
    linarith
  · simp only [toSignedEquiv_apply, Bool.xor_false, hs, varType_true, varType_false] at hp
    have hlo : reflUpperToBot (P.center (γ.perm i)) (P.upper (γ.perm i)) =
        subBot (P.lower i) (P.center i) := congrArg VarType.relLower hp
    have hhi : reflLowerToTop (P.center (γ.perm i)) (P.lower (γ.perm i)) =
        subTop (P.upper i) (P.center i) := congrArg VarType.relUpper hp
    have hsum : ∃ s : ℤ, P.center (γ.perm i) + P.center i = s := by
      cases hli : P.lower i with
      | bot =>
        have huk : P.upper (γ.perm i) = ⊤ :=
          reflUpperToBot_eq_bot_iff.mp (by rw [hlo, hli]; rfl)
        rw [P.center_eq_zero_of_lower_eq_bot hli, P.center_eq_zero_of_upper_eq_top huk]
        exact ⟨0, by norm_num⟩
      | coe a₁ =>
        have hne_bot : reflUpperToBot (P.center (γ.perm i)) (P.upper (γ.perm i)) ≠ ⊥ := by
          rw [hlo, hli, subBot_coe]
          exact WithBot.coe_ne_bot
        cases huk : P.upper (γ.perm i) with
        | top => exact absurd (by simp [huk]) hne_bot
        | coe b₂ =>
          cases hui : P.upper i with
          | top =>
            have hlk : P.lower (γ.perm i) = ⊥ :=
              reflLowerToTop_eq_top_iff.mp (by rw [hhi, hui]; rfl)
            rw [P.center_eq_zero_of_upper_eq_top hui, P.center_eq_zero_of_lower_eq_bot hlk]
            exact ⟨0, by norm_num⟩
          | coe b₁ =>
            have hne_top : reflLowerToTop (P.center (γ.perm i)) (P.lower (γ.perm i)) ≠ ⊤ := by
              rw [hhi, hui, subTop_coe]
              exact WithTop.coe_ne_top
            cases hlk : P.lower (γ.perm i) with
            | bot => exact absurd (by simp [hlk]) hne_top
            | coe a₂ =>
              rw [huk, hli, reflUpperToBot_coe, subBot_coe, WithBot.coe_inj] at hlo
              obtain ⟨za₁, hza₁⟩ := (hbounds i hi).1 a₁ hli
              obtain ⟨zb₂, hzb₂⟩ := (hbounds (γ.perm i) (hik ▸ hk)).2 b₂ huk
              refine ⟨za₁ + zb₂, ?_⟩
              push_cast
              linarith
    obtain ⟨s, hs_eq⟩ := hsum
    refine ⟨s - zx, ?_⟩
    simp only [↓reduceIte]
    push_cast
    linarith

/-- Under `P.IntegralBoundsOnIntVars`, if `γ` preserves `P.varType`, then `reflAction P.center γ`
preserves integrality on `P.intVars` in both directions. -/
theorem intVars_reflAction_iff_of_intBounds (hbounds : P.IntegralBoundsOnIntVars)
    {γ : SignedPerm n} (h : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p) (x : Fin n → ℝ) :
    (∀ i ∈ P.intVars, ∃ z : ℤ, reflAction P.center γ x i = z) ↔
      (∀ i ∈ P.intVars, ∃ z : ℤ, x i = z) := by
  refine ⟨fun hy ↦ ?_, intVars_reflAction_of_intBounds P hbounds h x⟩
  have hinv := P.varType_inv_eq_of_varType_eq h
  have hres := intVars_reflAction_of_intBounds P hbounds hinv (reflAction P.center γ x) hy
  rw [reflAction_inv_left] at hres
  exact hres

end VariableTypes

end MINLP

section Witnesses

/-- Counterexample showing that `MINLP.IntegralBoundsOnIntVars` is necessary for `varType`
invariance to preserve integrality and reflection symmetry: for `x_0 ∈ [0, 1/2] ∩ ℤ`
(`c = 0`, `ξ_0 = 1/4`), `varType` is invariant under negation `γ`, yet `x_0 = 0` is feasible
while `reflAction P.center γ x` takes value `1/2 ∉ ℤ`. -/
theorem counterexample_varType_eq_without_intBounds :
    ∃ (P : MINLP 1 1) (γ : SignedPerm 1) (x : Fin 1 → ℝ),
      (∀ p, P.varType (toSignedEquiv γ p) = P.varType p) ∧
        P.IsFeasible x ∧ ¬ P.IsFeasible (reflAction P.center γ x) ∧
        ¬ P.IsReflectionSymmetry γ := by
  let P : MINLP 1 1 :=
    { c := fun _ ↦ 0
      g := fun _ _ ↦ 0
      lower := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
      upper := fun _ ↦ ((1 / 2 : ℝ) : WithTop ℝ)
      intVars := Set.univ }
  let γ : SignedPerm 1 := ⟨1, fun _ ↦ true⟩
  let x : Fin 1 → ℝ := fun _ ↦ 0
  have hc : P.center 0 = 1 / 4 := by
    have hcenter := P.center_coe_coe (i := 0) (a := 0) (b := 1 / 2) rfl rfl
    linarith
  have hvt : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p := by
    intro p
    rcases p with ⟨b, i⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    have hgp : γ.perm 0 = 0 := rfl
    have hgs : γ.sign 0 = true := rfl
    have hlo0 : P.lower 0 = ((0 : ℝ) : WithBot ℝ) := rfl
    have hhi0 : P.upper 0 = ((1 / 2 : ℝ) : WithTop ℝ) := rfl
    have hc0 : P.c 0 = 0 := rfl
    have hvt_neg : P.varType (true, 0) = P.varType (false, 0) := by
      simp only [MINLP.varType_true, MINLP.varType_false, hlo0, hhi0, hc0, hc]
      ext
      · rw [reflUpperToBot_coe, subBot_coe, WithBot.coe_inj]; norm_num
      · rw [reflLowerToTop_coe, subTop_coe, WithTop.coe_inj]; norm_num
      · norm_num
      · rfl
    cases b
    · simp only [toSignedEquiv_apply, hgp, hgs, Bool.xor_false, hvt_neg]
    · simp only [toSignedEquiv_apply, hgp, hgs, Bool.xor_true, Bool.not_true, hvt_neg]
  have hx : P.IsFeasible x := by
    refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_, fun i _ ↦ ⟨0, by simp [x]⟩⟩
    fin_cases i
    constructor
    · exact WithBot.coe_le_coe.mpr (by simp [x])
    · exact WithTop.coe_le_coe.mpr (by simp [x])
  have hrx_val : reflAction P.center γ x 0 = 1 / 2 := by
    have hp0 : γ.perm 0 = 0 := by simp [γ]
    have h0 := reflAction_apply_perm P.center γ x 0
    rw [hp0] at h0
    have hs0 : γ.sign 0 = true := rfl
    rw [hs0, hc] at h0
    simp only [↓reduceIte, x] at h0
    linarith
  have hnot_feas : ¬ P.IsFeasible (reflAction P.center γ x) := by
    intro hfeas
    obtain ⟨z, hz⟩ := hfeas.2.2 0 (Set.mem_univ 0)
    rw [hrx_val] at hz
    have hgt : ((0 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
    have hlt : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hz0 : (0 : ℤ) < z := Int.cast_lt.mp hgt
    have hz1 : z < 1 := Int.cast_lt.mp hlt
    omega
  have hnot_sym : ¬ P.IsReflectionSymmetry γ := by
    intro hsym
    exact hnot_feas ((hsym.1 x).mpr hx)
  exact ⟨P, γ, x, hvt, hx, hnot_feas, hnot_sym⟩

/-- Non-degenerate intended-domain witness of a shifted mixed-integer nonlinear reflection
symmetry: three variables (`x_0 ∈ [1, 3] ∩ ℤ`, `x_1 ∈ [-2, 0] ∩ ℤ`, `x_2 ∈ [-4, 4]`), nonzero
centers `(2, -1, 0)`, nonzero linear objective `x_0 - x_1 + 2 * x_2`, and nonlinear constraint
`(x_0 - 2)(x_1 + 1) + x_2 - 1 ≤ 0`, admitting the non-identity reflection symmetry swapping and
reflecting `x_0` and `x_1` while fixing `x_2`. -/
theorem exists_nontrivial_reflectionSymmetry_shifted :
    ∃ (P : MINLP 3 1) (γ : SignedPerm 3) (x : Fin 3 → ℝ),
      γ ≠ 1 ∧ P.center ≠ 0 ∧ P.IsReflectionSymmetry γ ∧ P.IsFeasible x ∧
        reflAction P.center γ x ≠ x := by
  let cVec : Fin 3 → ℝ := ![1, -1, 2]
  let loVec : Fin 3 → WithBot ℝ :=
    ![((1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ)]
  let hiVec : Fin 3 → WithTop ℝ :=
    ![((3 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ((4 : ℝ) : WithTop ℝ)]
  let P : MINLP 3 1 :=
    { c := cVec
      g := fun _ v ↦ (v 0 - 2) * (v 1 + 1) + v 2 - 1
      lower := loVec
      upper := hiVec
      intVars := {0, 1} }
  let γ : SignedPerm 3 := ⟨Equiv.swap 0 1, fun i ↦ i != 2⟩
  let x : Fin 3 → ℝ := ![3, 0, -1 / 2]
  have hcenter0 : P.center 0 = 2 := by
    have h0 := P.center_coe_coe (i := 0) (a := 1) (b := 3)
      (by simp [P, loVec]) (by simp [P, hiVec])
    linarith
  have hcenter1 : P.center 1 = -1 := by
    have h1 := P.center_coe_coe (i := 1) (a := -2) (b := 0)
      (by simp [P, loVec]) (by simp [P, hiVec])
    linarith
  have hcenter2 : P.center 2 = 0 := by
    have h2 := P.center_coe_coe (i := 2) (a := -4) (b := 4)
      (by simp [P, loVec]) (by simp [P, hiVec])
    linarith
  have hγ_ne : γ ≠ 1 := by
    intro h
    have h0 := congrArg (fun a : SignedPerm 3 ↦ a.perm 0) h
    simp [γ] at h0
  have hcenter_ne : P.center ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [hcenter0] at h0
  have hp0 : γ.perm 1 = 0 := by simp [γ]
  have hp1 : γ.perm 0 = 1 := by simp [γ]
  have hp2 : γ.perm 2 = 2 := by
    change (Equiv.swap (0 : Fin 3) 1) 2 = 2
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs0 : γ.sign 0 = true := by decide
  have hs1 : γ.sign 1 = true := by decide
  have hs2 : γ.sign 2 = false := by decide
  have hvt01 : P.varType (true, 1) = P.varType (false, 0) := by
    have hlo0 : P.lower 0 = ((1 : ℝ) : WithBot ℝ) := by simp [P, loVec]
    have hlo1 : P.lower 1 = ((-2 : ℝ) : WithBot ℝ) := by simp [P, loVec]
    have hhi0 : P.upper 0 = ((3 : ℝ) : WithTop ℝ) := by simp [P, hiVec]
    have hhi1 : P.upper 1 = ((0 : ℝ) : WithTop ℝ) := by simp [P, hiVec]
    have hc0 : P.c 0 = 1 := by simp [P, cVec]
    have hc1 : P.c 1 = -1 := by simp [P, cVec]
    simp only [MINLP.varType_true, MINLP.varType_false, hlo0, hlo1, hhi0, hhi1, hc0, hc1,
      hcenter0, hcenter1]
    ext
    · rw [reflUpperToBot_coe, subBot_coe, WithBot.coe_inj]; norm_num
    · rw [reflLowerToTop_coe, subTop_coe, WithTop.coe_inj]; norm_num
    · norm_num
    · simp [P]
  have hvt10 : P.varType (true, 0) = P.varType (false, 1) := by
    have hlo0 : P.lower 0 = ((1 : ℝ) : WithBot ℝ) := by simp [P, loVec]
    have hlo1 : P.lower 1 = ((-2 : ℝ) : WithBot ℝ) := by simp [P, loVec]
    have hhi0 : P.upper 0 = ((3 : ℝ) : WithTop ℝ) := by simp [P, hiVec]
    have hhi1 : P.upper 1 = ((0 : ℝ) : WithTop ℝ) := by simp [P, hiVec]
    have hc0 : P.c 0 = 1 := by simp [P, cVec]
    have hc1 : P.c 1 = -1 := by simp [P, cVec]
    simp only [MINLP.varType_true, MINLP.varType_false, hlo0, hlo1, hhi0, hhi1, hc0, hc1,
      hcenter0, hcenter1]
    ext
    · rw [reflUpperToBot_coe, subBot_coe, WithBot.coe_inj]; norm_num
    · rw [reflLowerToTop_coe, subTop_coe, WithTop.coe_inj]; norm_num
    · norm_num
    · simp [P]
  have hvt : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p := by
    rintro ⟨b, i⟩
    fin_cases i <;> cases b
    · change P.varType (toSignedEquiv γ (false, 0)) = P.varType (false, 0)
      rw [toSignedEquiv_apply, hp1, hs0, Bool.xor_false, hvt01]
    · change P.varType (toSignedEquiv γ (true, 0)) = P.varType (true, 0)
      rw [toSignedEquiv_apply, hp1, hs0, Bool.xor_true, Bool.not_true, hvt10.symm]
    · change P.varType (toSignedEquiv γ (false, 1)) = P.varType (false, 1)
      rw [toSignedEquiv_apply, hp0, hs1, Bool.xor_false, hvt10]
    · change P.varType (toSignedEquiv γ (true, 1)) = P.varType (true, 1)
      rw [toSignedEquiv_apply, hp0, hs1, Bool.xor_true, Bool.not_true, hvt01.symm]
    · change P.varType (toSignedEquiv γ (false, 2)) = P.varType (false, 2)
      rw [toSignedEquiv_apply, hp2, hs2, Bool.xor_false]
    · change P.varType (toSignedEquiv γ (true, 2)) = P.varType (true, 2)
      rw [toSignedEquiv_apply, hp2, hs2, Bool.xor_true, Bool.not_false]
  have hbounds : P.IntegralBoundsOnIntVars := by
    intro i hi
    rcases hi with rfl | rfl
    · constructor <;> intro a ha <;> simp [P, loVec, hiVec] at ha
      · exact ⟨1, by push_cast; linarith⟩
      · exact ⟨3, by push_cast; linarith⟩
    · constructor <;> intro a ha <;> simp [P, loVec, hiVec] at ha
      · exact ⟨-2, by push_cast; linarith⟩
      · exact ⟨0, by push_cast; linarith⟩
  have hrx_coord : ∀ v : Fin 3 → ℝ,
      reflAction P.center γ v 0 = 1 - v 1 ∧
        reflAction P.center γ v 1 = 1 - v 0 ∧
        reflAction P.center γ v 2 = v 2 := by
    intro v
    have h0 := reflAction_apply_perm P.center γ v 1
    have h1 := reflAction_apply_perm P.center γ v 0
    have h2 := reflAction_apply_perm P.center γ v 2
    rw [hp0, hs1, hcenter0, hcenter1] at h0
    rw [hp1, hs0, hcenter1, hcenter0] at h1
    rw [hp2, hs2, hcenter2] at h2
    simp only [↓reduceIte, Bool.false_eq_true] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hg_inv : ∀ v : Fin 3 → ℝ,
      P.g 0 (reflAction P.center γ v) = P.g 0 v := by
    intro v
    obtain ⟨h0, h1, h2⟩ := hrx_coord v
    simp only [P]
    rw [h0, h1, h2]
    ring
  have hsym : P.IsReflectionSymmetry γ := by
    refine ⟨fun v ↦ ?_, P.obj_reflAction_of_varType_eq hvt⟩
    simp only [MINLP.isFeasible_iff]
    have hbd := P.bounds_reflAction_iff_of_varType_eq hvt v
    have hint := P.intVars_reflAction_iff_of_intBounds hbounds hvt v
    refine and_congr ?_ (and_congr hbd hint)
    refine ⟨fun hv k ↦ ?_, fun hv k ↦ ?_⟩
    · fin_cases k; rw [← hg_inv v]; exact hv 0
    · fin_cases k; rw [hg_inv v]; exact hv 0
  have hx_feas : P.IsFeasible x := by
    refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases k; simp [P, x]; norm_num
    · fin_cases i
      · exact ⟨WithBot.coe_le_coe.mpr (by simp [x]), WithTop.coe_le_coe.mpr (by simp [x])⟩
      · exact ⟨WithBot.coe_le_coe.mpr (by simp [x]), WithTop.coe_le_coe.mpr (by simp [x])⟩
      · exact ⟨WithBot.coe_le_coe.mpr (by simp [x]; norm_num),
          WithTop.coe_le_coe.mpr (by simp [x]; norm_num)⟩
    · rcases hi with rfl | rfl
      · exact ⟨3, by simp [x]⟩
      · exact ⟨0, by simp [x]⟩
  have hx_move : reflAction P.center γ x ≠ x := by
    intro h
    have h0 := congrFun h 0
    obtain ⟨h0', _, _⟩ := hrx_coord x
    rw [h0'] at h0
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  exact ⟨P, γ, x, hγ_ne, hcenter_ne, hsym, hx_feas, hx_move⟩

end Witnesses

end Papers.arxiv_2405_08379
