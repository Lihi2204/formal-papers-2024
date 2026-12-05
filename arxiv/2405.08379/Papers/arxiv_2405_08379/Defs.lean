module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Group.SignedBijection.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Reflection Symmetries in Mixed-Integer Nonlinear Programming

This module formalizes the core optimization problem carrier, signed-permutation bijections,
domain-centered reflection actions, and symmetry groups from Christopher Hojny,
*"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Signed permutations & bijection on `[\pm n]`** (`Papers.arxiv_2405_08379`):
  - `SignedIdx`, `SignedIdx.neg`, `SignedIdx.signReal`: signed variable indices `[\pm n]`
    re-exported from `PaperLib.Algebra.Group.SignedBijection.Basic`.
  - `toSignedEquiv`, `toSignedEquiv_one`, `toSignedEquiv_mul`, `toSignedEquiv_inv`,
    `toSignedEquiv_neg`, `SignedBijection`, `equivSignedBijection`, `signedPermOfPerm`:
    isomorphism between `SignedPerm n` and sign-commuting permutations of `Bool × Fin n`, and
    canonical embedding of `Equiv.Perm (Fin n)`.
- **MINLP formulation & reflection centers** (`Papers.arxiv_2405_08379`):
  - `MINLP`, `MINLP.obj`, `MINLP.IsFeasible`, `MINLP.epigraphMINLP`,
    `MINLP.epigraphMINLP_obj`, `MINLP.epigraphMINLP_isFeasible_iff`,
    `MINLP.IsGeneralSymmetry`, `MINLP.singleConstraint`, `MINLP.centeredSet`,
    `MINLP.center`: mixed-integer nonlinear program, nonlinear-objective epigraph reformulation,
    single-constraint restriction $P_k$, centered variable set $\mathcal{C}$, and reflection
    centers $\xi_i$.
- **Reflection action & group action law** (`Papers.arxiv_2405_08379`):
  - `permAction`, `reflAction`, `signedPermAction`, `auxAction_abs`, `auxAction_sign`,
    `reflAction_one`, `reflAction_mul`, `reflAction_inv_left`, `reflAction_inv_right`,
    `reflMulAction`, `subgroupReflMulAction`, `reflAction_zero_ofPerm`: coordinate permutations,
    domain-centered reflections, and the left group action of `SignedPerm n` and its subgroups.
- **Symmetry groups** (`Papers.arxiv_2405_08379`):
  - `MINLP.IsPermSymmetry`, `MINLP.permSymmetryGroup`, `MINLP.IsReflectionSymmetry`,
    `MINLP.reflectionSymmetryGroup`: permutation and reflection symmetry predicates and subgroups.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 1 (`\label{eq:MINLP}`, lines 159–176): `MINLP`, `MINLP.obj`, `MINLP.IsFeasible`,
  `MINLP.epigraphMINLP`, `MINLP.epigraphMINLP_obj`, `MINLP.epigraphMINLP_isFeasible_iff`.
- Section 2 (`\label{symdef1}`, lines 325–451): `MINLP.IsGeneralSymmetry`,
  `permAction`, `MINLP.IsPermSymmetry`, `MINLP.permSymmetryGroup`, `toSignedEquiv`,
  `equivSignedBijection`, `signedPermOfPerm`, `signedPermAction`, `MINLP.centeredSet`,
  `MINLP.center`.
- Section 2, Definition 2.2 (`\label{def:admissable}`, lines 453–465): `reflAction`.
- Section 2, Definition 2.3 (`\label{def:reflsym}`, lines 475–480):
  `MINLP.IsReflectionSymmetry`, `MINLP.reflectionSymmetryGroup`.
- Section 2, Lemma 2.4 and Equations (1)–(2) (`\label{eq:auxAction}`,
  lines 495–589): `auxAction_abs`, `auxAction_sign`, `reflAction_one`, `reflAction_mul`,
  `reflMulAction`, `subgroupReflMulAction`.
- Section 4 (lines 1108–1160): `SignedIdx`, `MINLP.singleConstraint`.

## Formalization Notes

None in Section 1–2 definitions and Lemma 2.4.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

section SignedIndicesAndBijection

variable {n : ℕ}

/-- Signed variable indices `[\pm n]`, modeled as `Bool × Fin n` where `false` encodes `+i` and
`true` encodes `-i`. -/
abbrev SignedIdx (n : ℕ) := SignedPerm.SignedIdx n

/-- Sign-negation involution on `SignedIdx n`, exchanging `+i` and `-i`. -/
def SignedIdx.neg (p : SignedIdx n) : SignedIdx n := SignedPerm.SignedIdx.neg p

/-- Real sign factor `±1` associated with a signed index (`1` for `false`, `-1` for `true`). -/
def SignedIdx.signReal (p : SignedIdx n) : ℝ := SignedPerm.SignedIdx.sign p

lemma signedIdx_neg_def (p : SignedIdx n) : SignedIdx.neg p = (!p.1, p.2) := rfl

lemma signedIdx_signReal_def (p : SignedIdx n) :
    SignedIdx.signReal p = if p.1 then -1 else 1 := rfl

@[simp, grind =] lemma signedIdx_neg_fst (p : SignedIdx n) :
    (SignedIdx.neg p).1 = !p.1 := rfl

@[simp, grind =] lemma signedIdx_neg_snd (p : SignedIdx n) :
    (SignedIdx.neg p).2 = p.2 := rfl

@[simp, grind =] lemma signedIdx_neg_neg (p : SignedIdx n) :
    SignedIdx.neg (SignedIdx.neg p) = p :=
  SignedPerm.signedIdx_neg_neg p

@[simp, grind =] lemma signedIdx_signReal_false (i : Fin n) :
    SignedIdx.signReal (false, i) = 1 := rfl

@[simp, grind =] lemma signedIdx_signReal_true (i : Fin n) :
    SignedIdx.signReal (true, i) = -1 := rfl

@[simp, grind =] lemma signedIdx_signReal_neg (p : SignedIdx n) :
    SignedIdx.signReal (SignedIdx.neg p) = -SignedIdx.signReal p :=
  SignedPerm.signedIdx_sign_neg p

/-- Action of a signed permutation `γ : SignedPerm n` as a bijection on `Bool × Fin n`, where
`false` denotes `+i` and `true` denotes `-i`. -/
def toSignedEquiv (γ : SignedPerm n) : Equiv.Perm (Bool × Fin n) :=
  SignedPerm.toSignedEquiv γ

lemma toSignedEquiv_def (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ p = (xor (γ.sign p.2) p.1, γ.perm p.2) := rfl

@[simp, grind =] lemma toSignedEquiv_apply (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ p = (xor (γ.sign p.2) p.1, γ.perm p.2) := rfl

@[simp, grind =] lemma toSignedEquiv_symm_apply (γ : SignedPerm n) (p : Bool × Fin n) :
    (toSignedEquiv γ).symm p = (xor (γ.sign (γ.perm⁻¹ p.2)) p.1, γ.perm⁻¹ p.2) := rfl

/-- The identity signed permutation induces the identity permutation on `Bool × Fin n`. -/
@[simp, grind =] theorem toSignedEquiv_one :
    toSignedEquiv (1 : SignedPerm n) = 1 :=
  SignedPerm.toSignedEquiv_one n

/-- `toSignedEquiv` preserves group multiplication. -/
@[simp, grind =] theorem toSignedEquiv_mul (γ₁ γ₂ : SignedPerm n) :
    toSignedEquiv (γ₁ * γ₂) = toSignedEquiv γ₁ * toSignedEquiv γ₂ :=
  SignedPerm.toSignedEquiv_mul γ₁ γ₂

/-- `toSignedEquiv` preserves group inversion. -/
@[simp, grind =] theorem toSignedEquiv_inv (γ : SignedPerm n) :
    toSignedEquiv γ⁻¹ = (toSignedEquiv γ)⁻¹ :=
  SignedPerm.toSignedEquiv_inv γ

/-- `toSignedEquiv γ` commutes with sign negation `(!p.1, p.2)` on `Bool × Fin n`. -/
theorem toSignedEquiv_neg (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ (!p.1, p.2) = (!(toSignedEquiv γ p).1, (toSignedEquiv γ p).2) :=
  SignedPerm.toSignedEquiv_neg γ p

/-- Sign-commuting permutation of `Bool × Fin n` (`[\pm n]`), modeling a signed permutation as a
bijection commuting with flipping the sign bit. -/
abbrev SignedBijection (n : ℕ) := _root_.SignedBijection n

/-- Group isomorphism between `SignedPerm n` and the group of sign-commuting bijections on
`Bool × Fin n`. -/
def equivSignedBijection : SignedPerm n ≃* SignedBijection n :=
  SignedPerm.equivSignedBijection

@[simp, grind =] lemma equivSignedBijection_apply_toPerm (γ : SignedPerm n) :
    (equivSignedBijection γ).toPerm = toSignedEquiv γ := rfl

@[simp, grind =] lemma equivSignedBijection_symm_perm (e : SignedBijection n) (i : Fin n) :
    (equivSignedBijection.symm e).perm i = (e.toPerm (false, i)).2 := rfl

@[simp, grind =] lemma equivSignedBijection_symm_sign (e : SignedBijection n) (i : Fin n) :
    (equivSignedBijection.symm e).sign i = (e.toPerm (false, i)).1 := rfl

/-- Canonical embedding of ordinary permutations `Equiv.Perm (Fin n)` into `SignedPerm n` with
all signs set to `false` (positive). -/
def signedPermOfPerm : Equiv.Perm (Fin n) →* SignedPerm n :=
  SignedPerm.ofPerm

lemma signedPermOfPerm_def (π : Equiv.Perm (Fin n)) :
    (signedPermOfPerm π : SignedPerm n) = ⟨π, fun _ ↦ false⟩ := rfl

@[simp, grind =] lemma signedPermOfPerm_perm (π : Equiv.Perm (Fin n)) :
    (signedPermOfPerm π).perm = π := rfl

@[simp, grind =] lemma signedPermOfPerm_sign (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (signedPermOfPerm π).sign i = false := rfl

/-- `signedPermOfPerm` is injective. -/
theorem signedPermOfPerm_injective :
    Function.Injective (signedPermOfPerm : Equiv.Perm (Fin n) →* SignedPerm n) :=
  SignedPerm.ofPerm_injective n

/-- Applying `SignedPerm.permHom n` after `signedPermOfPerm` recovers the original permutation. -/
theorem permHom_signedPermOfPerm (π : Equiv.Perm (Fin n)) :
    SignedPerm.permHom n (signedPermOfPerm π) = π := rfl

end SignedIndicesAndBijection

section MINLPDefinitions

/-- A mixed-integer nonlinear program (MINLP) with `n` decision variables and `m` inequality
constraints: minimize `∑ i, c i * x i` subject to `g k x ≤ 0`, box bounds
`lower i ≤ x i ≤ upper i` in `ℝ ∪ {-∞, +∞}`, and integrality `x i ∈ ℤ` for `i ∈ intVars`. -/
@[ext]
structure MINLP (n m : ℕ) where
  /-- Linear objective coefficient vector `c ∈ ℝ^n`. -/
  c : Fin n → ℝ
  /-- Inequality constraint functions `g_k : ℝ^n → ℝ` (`g_k(x) ≤ 0`). -/
  g : Fin m → (Fin n → ℝ) → ℝ
  /-- Lower variable bounds `ℓ_i ∈ ℝ ∪ {-∞}`. -/
  lower : Fin n → WithBot ℝ
  /-- Upper variable bounds `u_i ∈ ℝ ∪ {+∞}`. -/
  upper : Fin n → WithTop ℝ
  /-- Index set `ℐ ⊆ Fin n` of integer-constrained variables. -/
  intVars : Set (Fin n)

namespace MINLP

section Core

variable {n m : ℕ} (P : MINLP n m)

/-- Linear objective value `⟨c, x⟩ = ∑ i, P.c i * x i` of `x : Fin n → ℝ`. -/
def obj (x : Fin n → ℝ) : ℝ := ∑ i, P.c i * x i

lemma obj_def (x : Fin n → ℝ) : P.obj x = ∑ i, P.c i * x i := rfl

/-- Feasibility of `x : Fin n → ℝ` for `P`: satisfies all constraints `P.g k x ≤ 0`, variable
bounds `P.lower i ≤ x i ≤ P.upper i`, and integrality `x i ∈ ℤ` on `P.intVars`. -/
def IsFeasible (x : Fin n → ℝ) : Prop :=
  (∀ k, P.g k x ≤ 0) ∧
    (∀ i, P.lower i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ P.upper i) ∧
    (∀ i ∈ P.intVars, ∃ z : ℤ, x i = z)

lemma isFeasible_def (x : Fin n → ℝ) :
    P.IsFeasible x =
      ((∀ k, P.g k x ≤ 0) ∧
        (∀ i, P.lower i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ P.upper i) ∧
        (∀ i ∈ P.intVars, ∃ z : ℤ, x i = z)) := rfl

@[simp, grind =] lemma isFeasible_iff (x : Fin n → ℝ) :
    P.IsFeasible x ↔
      (∀ k, P.g k x ≤ 0) ∧
        (∀ i, P.lower i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ P.upper i) ∧
        (∀ i ∈ P.intVars, ∃ z : ℤ, x i = z) := Iff.rfl

/-- General symmetry predicate for a map `σ : (Fin n → ℝ) → (Fin n → ℝ)`: preserves feasibility
in both directions and preserves the objective `P.obj`. -/
def IsGeneralSymmetry (σ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ x, P.IsFeasible (σ x) ↔ P.IsFeasible x) ∧ (∀ x, P.obj (σ x) = P.obj x)

lemma isGeneralSymmetry_def (σ : (Fin n → ℝ) → (Fin n → ℝ)) :
    P.IsGeneralSymmetry σ =
      ((∀ x, P.IsFeasible (σ x) ↔ P.IsFeasible x) ∧ (∀ x, P.obj (σ x) = P.obj x)) := rfl

@[simp, grind =] lemma isGeneralSymmetry_iff (σ : (Fin n → ℝ) → (Fin n → ℝ)) :
    P.IsGeneralSymmetry σ ↔
      (∀ x, P.IsFeasible (σ x) ↔ P.IsFeasible x) ∧ (∀ x, P.obj (σ x) = P.obj x) := Iff.rfl

/-- The identity map on `Fin n → ℝ` is a general symmetry of `P`. -/
theorem isGeneralSymmetry_id : P.IsGeneralSymmetry id :=
  ⟨fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩

/-- Composition of two general symmetries of `P` is a general symmetry of `P`. -/
theorem isGeneralSymmetry_comp {σ₁ σ₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    (h₁ : P.IsGeneralSymmetry σ₁) (h₂ : P.IsGeneralSymmetry σ₂) :
    P.IsGeneralSymmetry (σ₁ ∘ σ₂) :=
  ⟨fun x ↦ (h₁.1 (σ₂ x)).trans (h₂.1 x), fun x ↦ (h₁.2 (σ₂ x)).trans (h₂.2 x)⟩

/-- Any left-right inverse of a general symmetry of `P` is a general symmetry of `P`. -/
theorem isGeneralSymmetry_of_inv {σ τ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hσ : P.IsGeneralSymmetry σ) (hinv : ∀ x, σ (τ x) = x) :
    P.IsGeneralSymmetry τ :=
  ⟨fun x ↦ by rw [← hσ.1 (τ x), hinv x], fun x ↦ by rw [← hσ.2 (τ x), hinv x]⟩

/-- Single-constraint relaxation `P_k` of `P` retaining only the `k`-th constraint `P.g k`,
with identical objective, bounds, and integer index set. -/
def singleConstraint (k : Fin m) : MINLP n 1 where
  c := P.c
  g := fun _ ↦ P.g k
  lower := P.lower
  upper := P.upper
  intVars := P.intVars

@[simp, grind =] lemma singleConstraint_c (k : Fin m) : (P.singleConstraint k).c = P.c := rfl

@[simp, grind =] lemma singleConstraint_g (k : Fin m) (j : Fin 1) :
    (P.singleConstraint k).g j = P.g k := rfl

@[simp, grind =] lemma singleConstraint_lower (k : Fin m) :
    (P.singleConstraint k).lower = P.lower := rfl

@[simp, grind =] lemma singleConstraint_upper (k : Fin m) :
    (P.singleConstraint k).upper = P.upper := rfl

@[simp, grind =] lemma singleConstraint_intVars (k : Fin m) :
    (P.singleConstraint k).intVars = P.intVars := rfl

@[simp, grind =] lemma singleConstraint_obj (k : Fin m) (x : Fin n → ℝ) :
    (P.singleConstraint k).obj x = P.obj x := rfl

/-- For `0 < m`, feasibility for `P` is equivalent to feasibility for every single-constraint
relaxation `P.singleConstraint k`. -/
theorem isFeasible_iff_forall_singleConstraint (hm : 0 < m) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ ∀ k, (P.singleConstraint k).IsFeasible x := by
  refine ⟨fun ⟨hg, hb, hi⟩ k ↦ ⟨fun _ ↦ hg k, hb, hi⟩, fun h ↦ ?_⟩
  let k₀ : Fin m := ⟨0, hm⟩
  have hk₀ := h k₀
  exact ⟨fun k ↦ (h k).1 0, hk₀.2.1, hk₀.2.2⟩

/-- Epigraph reformulation replacing a general nonlinear objective `f : (Fin n → ℝ) → ℝ` on `P`'s
constraints, bounds, and integrality set by a continuous unbounded auxiliary variable `Fin.last n`
and the additional epigraph constraint `f (x ∘ Fin.castSucc) - x (Fin.last n) ≤ 0`. -/
def epigraphMINLP (f : (Fin n → ℝ) → ℝ) : MINLP (n + 1) (m + 1) where
  c := Fin.lastCases 1 (fun _ ↦ 0)
  g := Fin.lastCases (fun z ↦ f (fun i ↦ z i.castSucc) - z (Fin.last n))
    (fun k z ↦ P.g k (fun i ↦ z i.castSucc))
  lower := Fin.lastCases ⊥ P.lower
  upper := Fin.lastCases ⊤ P.upper
  intVars := Fin.castSucc '' P.intVars

/-- The linear objective of `P.epigraphMINLP f` evaluates to the auxiliary coordinate
`z (Fin.last n)`. -/
@[simp, grind =] theorem epigraphMINLP_obj (f : (Fin n → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) :
    (P.epigraphMINLP f).obj z = z (Fin.last n) := by
  rw [obj_def, Fin.sum_univ_castSucc]
  simp [epigraphMINLP]

/-- A lifted point `z : Fin (n + 1) → ℝ` is feasible for `P.epigraphMINLP f` iff its first `n`
coordinates satisfy `P`'s constraints, box bounds, and integrality conditions and
`f (fun i ↦ z i.castSucc) ≤ z (Fin.last n)`. -/
theorem epigraphMINLP_isFeasible_iff (f : (Fin n → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) :
    (P.epigraphMINLP f).IsFeasible z ↔
      (∀ k, P.g k (fun i ↦ z i.castSucc) ≤ 0) ∧
        (∀ i, P.lower i ≤ (z i.castSucc : WithBot ℝ) ∧
          (z i.castSucc : WithTop ℝ) ≤ P.upper i) ∧
        (∀ i ∈ P.intVars, ∃ w : ℤ, z i.castSucc = w) ∧
        f (fun i ↦ z i.castSucc) ≤ z (Fin.last n) := by
  simp only [isFeasible_iff, epigraphMINLP, Fin.forall_fin_succ', Fin.lastCases_last,
    Fin.lastCases_castSucc, bot_le, le_top, and_true, sub_nonpos, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  tauto

/-- Set of coordinate indices whose domain `[ℓ_i, u_i]` has a well-defined reflection
center: either both bounds are infinite (`⊥` and `⊤`) or both are finite reals. -/
def centeredSet : Set (Fin n) :=
  {i | (P.lower i = ⊥ ∧ P.upper i = ⊤) ∨
    (∃ a b : ℝ, P.lower i = (a : WithBot ℝ) ∧ P.upper i = (b : WithTop ℝ))}

lemma centeredSet_def :
    P.centeredSet =
      {i | (P.lower i = ⊥ ∧ P.upper i = ⊤) ∨
        (∃ a b : ℝ, P.lower i = (a : WithBot ℝ) ∧ P.upper i = (b : WithTop ℝ))} := rfl

@[simp, grind =] lemma mem_centeredSet_iff (i : Fin n) :
    i ∈ P.centeredSet ↔
      (P.lower i = ⊥ ∧ P.upper i = ⊤) ∨
        (∃ a b : ℝ, P.lower i = (a : WithBot ℝ) ∧ P.upper i = (b : WithTop ℝ)) := Iff.rfl

/-- An index `i` lies in `P.centeredSet` iff `P.lower i = ⊥ ↔ P.upper i = ⊤`. -/
theorem mem_centeredSet_iff_bot_iff_top (i : Fin n) :
    i ∈ P.centeredSet ↔ (P.lower i = ⊥ ↔ P.upper i = ⊤) := by
  cases hlo : P.lower i <;> cases hhi : P.upper i <;> simp [hlo, hhi]

/-- Reflection center `ξ_i` of variable `i`: `(a + b) / 2` when `P.lower i = (a : WithBot ℝ)`
and `P.upper i = (b : WithTop ℝ)`, and `0` otherwise (including unbounded and half-bounded
domains). -/
noncomputable def center (i : Fin n) : ℝ :=
  match P.lower i, P.upper i with
  | (a : ℝ), (b : ℝ) => (a + b) / 2
  | _, _ => 0

lemma center_def (i : Fin n) :
    P.center i = match P.lower i, P.upper i with
      | (a : ℝ), (b : ℝ) => (a + b) / 2
      | _, _ => 0 := rfl

/-- When both bounds `P.lower i` and `P.upper i` are finite reals `a` and `b`, `P.center i`
equals `(a + b) / 2`. -/
theorem center_coe_coe {i : Fin n} {a b : ℝ}
    (hlo : P.lower i = (a : WithBot ℝ)) (hhi : P.upper i = (b : WithTop ℝ)) :
    P.center i = (a + b) / 2 := by
  simp [center, hlo, hhi]

@[simp, grind =] lemma center_eq_zero_of_lower_eq_bot {i : Fin n}
    (hlo : P.lower i = ⊥) : P.center i = 0 := by
  simp [center, hlo]

@[simp, grind =] lemma center_eq_zero_of_upper_eq_top {i : Fin n}
    (hhi : P.upper i = ⊤) : P.center i = 0 := by
  cases hlo : P.lower i <;> simp [center, hlo, hhi]

/-- If `i ∉ P.centeredSet`, then `P.center i = 0`. -/
theorem center_eq_zero_of_not_mem_centeredSet {i : Fin n} (hi : i ∉ P.centeredSet) :
    P.center i = 0 := by
  cases hlo : P.lower i with
  | bot => exact P.center_eq_zero_of_lower_eq_bot hlo
  | coe a =>
    cases hhi : P.upper i with
    | top => exact P.center_eq_zero_of_upper_eq_top hhi
    | coe b => exact absurd (Or.inr ⟨a, b, hlo, hhi⟩) hi

@[simp, grind =] lemma singleConstraint_centeredSet (k : Fin m) :
    (P.singleConstraint k).centeredSet = P.centeredSet := rfl

@[simp, grind =] lemma singleConstraint_center (k : Fin m) :
    (P.singleConstraint k).center = P.center := rfl

end Core

end MINLP

end MINLPDefinitions

section ReflectionAction

variable {n : ℕ}

/-- Coordinate permutation action of `π : Equiv.Perm (Fin n)` on `x : Fin n → ℝ`, given by
`(permAction π x) i = x (π⁻¹ i)`. -/
def permAction (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x (π⁻¹ i)

lemma permAction_def (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permAction π x = fun i ↦ x (π⁻¹ i) := rfl

@[simp, grind =] lemma permAction_apply (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permAction π x i = x (π⁻¹ i) := rfl

@[simp, grind =] lemma permAction_one (x : Fin n → ℝ) :
    permAction (1 : Equiv.Perm (Fin n)) x = x := rfl

/-- `permAction` defines a left action of `Equiv.Perm (Fin n)` on `Fin n → ℝ`. -/
theorem permAction_mul (π₁ π₂ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permAction (π₂ * π₁) x = permAction π₂ (permAction π₁ x) := by
  ext i
  simp [mul_inv_rev]

/-- Left inversion identity for `permAction`. -/
@[simp, grind =] theorem permAction_inv_left (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permAction π⁻¹ (permAction π x) = x := by
  ext i
  simp

/-- Right inversion identity for `permAction`. -/
@[simp, grind =] theorem permAction_inv_right (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permAction π (permAction π⁻¹ x) = x := by
  ext i
  simp

/-- Domain-centered reflection action of `γ : SignedPerm n` around center vector `ξ : Fin n → ℝ`:
`reflAction ξ γ x i = ξ i + sgn(γ⁻¹(i)) * (x |γ⁻¹(i)| - ξ |γ⁻¹(i)|)`. -/
def reflAction (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ξ i + (if γ⁻¹.sign i then (-1 : ℝ) else 1) * (x (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))

lemma reflAction_def (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ) :
    reflAction ξ γ x =
      fun i ↦ ξ i + (if γ⁻¹.sign i then (-1 : ℝ) else 1) * (x (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) :=
  rfl

@[simp, grind =] lemma reflAction_apply (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ)
    (i : Fin n) :
    reflAction ξ γ x i =
      ξ i + (if γ⁻¹.sign i then (-1 : ℝ) else 1) * (x (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) := rfl

/-- Evaluation of `reflAction ξ γ x` at the image index `γ.perm i`. -/
theorem reflAction_apply_perm (ξ : Fin n → ℝ) (γ : SignedPerm n)
    (x : Fin n → ℝ) (i : Fin n) :
    reflAction ξ γ x (γ.perm i) =
      ξ (γ.perm i) + (if γ.sign i then (-1 : ℝ) else 1) * (x i - ξ i) := by
  simp

/-- Origin-centered signed permutation action on `Fin n → ℝ`, equal to `reflAction 0 γ`. -/
def signedPermAction (γ : SignedPerm n) (x : Fin n → ℝ) : Fin n → ℝ :=
  reflAction 0 γ x

lemma signedPermAction_def (γ : SignedPerm n) (x : Fin n → ℝ) :
    signedPermAction γ x = reflAction 0 γ x := rfl

@[simp, grind =] lemma signedPermAction_apply (γ : SignedPerm n) (x : Fin n → ℝ) (i : Fin n) :
    signedPermAction γ x i = (if γ⁻¹.sign i then (-1 : ℝ) else 1) * x (γ⁻¹.perm i) := by
  simp [signedPermAction]

/-- Index composition law for inverse signed permutations:
`γ₁⁻¹.perm (γ₂⁻¹.perm i) = (γ₂ * γ₁)⁻¹.perm i`. -/
theorem auxAction_abs (γ₁ γ₂ : SignedPerm n) (i : Fin n) :
    γ₁⁻¹.perm (γ₂⁻¹.perm i) = (γ₂ * γ₁)⁻¹.perm i := by
  simp [mul_inv_rev]

/-- Sign composition law for inverse signed permutations:
`sgn(γ₂⁻¹(i)) * sgn(γ₁⁻¹(|γ₂⁻¹(i)|)) = sgn((γ₂ * γ₁)⁻¹(i))`. -/
theorem auxAction_sign (γ₁ γ₂ : SignedPerm n) (i : Fin n) :
    (if γ₂⁻¹.sign i then (-1 : ℝ) else 1) *
        (if γ₁⁻¹.sign (γ₂⁻¹.perm i) then (-1 : ℝ) else 1) =
      (if (γ₂ * γ₁)⁻¹.sign i then (-1 : ℝ) else 1) := by
  simp only [mul_inv_rev, SignedPerm.mul_sign, SignedPerm.inv_perm]
  cases γ₂⁻¹.sign i <;> cases γ₁⁻¹.sign (γ₂.perm⁻¹ i) <;> simp

/-- The identity signed permutation acts trivially under `reflAction ξ`. -/
@[simp, grind =] theorem reflAction_one (ξ : Fin n → ℝ) (x : Fin n → ℝ) :
    reflAction ξ 1 x = x := by
  ext i
  simp

/-- Multiplicative composition law for `reflAction ξ`:
`reflAction ξ (γ₂ * γ₁) x = reflAction ξ γ₂ (reflAction ξ γ₁ x)`. -/
theorem reflAction_mul (ξ : Fin n → ℝ) (γ₁ γ₂ : SignedPerm n) (x : Fin n → ℝ) :
    reflAction ξ (γ₂ * γ₁) x = reflAction ξ γ₂ (reflAction ξ γ₁ x) := by
  ext i
  simp only [reflAction_apply]
  have h1 : ξ (γ₂⁻¹.perm i) +
      (if γ₁⁻¹.sign (γ₂⁻¹.perm i) then (-1 : ℝ) else 1) *
        (x (γ₁⁻¹.perm (γ₂⁻¹.perm i)) - ξ (γ₁⁻¹.perm (γ₂⁻¹.perm i))) -
      ξ (γ₂⁻¹.perm i) =
      (if γ₁⁻¹.sign (γ₂⁻¹.perm i) then (-1 : ℝ) else 1) *
        (x (γ₁⁻¹.perm (γ₂⁻¹.perm i)) - ξ (γ₁⁻¹.perm (γ₂⁻¹.perm i))) := by ring
  rw [h1, ← mul_assoc, auxAction_sign γ₁ γ₂ i, auxAction_abs γ₁ γ₂ i]

/-- Left inversion identity for `reflAction ξ`. -/
@[simp, grind =] theorem reflAction_inv_left (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ) :
    reflAction ξ γ⁻¹ (reflAction ξ γ x) = x := by
  rw [← reflAction_mul, inv_mul_cancel, reflAction_one]

/-- Right inversion identity for `reflAction ξ`. -/
@[simp, grind =] theorem reflAction_inv_right (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ) :
    reflAction ξ γ (reflAction ξ γ⁻¹ x) = x := by
  rw [← reflAction_mul, mul_inv_cancel, reflAction_one]

/-- `SignedPerm n` acts on `Fin n → ℝ` via `reflAction ξ`. -/
@[instance_reducible]
def reflMulAction (ξ : Fin n → ℝ) : MulAction (SignedPerm n) (Fin n → ℝ) where
  smul γ x := reflAction ξ γ x
  one_smul x := reflAction_one ξ x
  mul_smul γ₂ γ₁ x := reflAction_mul ξ γ₁ γ₂ x

/-- Any subgroup `Γ ≤ SignedPerm n` acts on `Fin n → ℝ` via `reflAction ξ`. -/
@[instance_reducible]
def subgroupReflMulAction (ξ : Fin n → ℝ) (Γ : Subgroup (SignedPerm n)) :
    MulAction Γ (Fin n → ℝ) where
  smul γ x := reflAction ξ γ.1 x
  one_smul x := reflAction_one ξ x
  mul_smul γ₂ γ₁ x := reflAction_mul ξ γ₁.1 γ₂.1 x

lemma reflMulAction_smul (ξ : Fin n → ℝ) (γ : SignedPerm n) (x : Fin n → ℝ) :
    (reflMulAction ξ).toSMul.smul γ x = reflAction ξ γ x := rfl

lemma subgroupReflMulAction_smul (ξ : Fin n → ℝ) (Γ : Subgroup (SignedPerm n))
    (γ : Γ) (x : Fin n → ℝ) :
    (subgroupReflMulAction ξ Γ).toSMul.smul γ x = reflAction ξ γ.1 x := rfl

/-- The origin-centered reflection action of an unsigned permutation `signedPermOfPerm π`
coincides with `permAction π`. -/
@[simp, grind =] theorem reflAction_zero_ofPerm (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    reflAction 0 (signedPermOfPerm π) x = permAction π x := by
  ext i
  simp [reflAction, permAction]

@[simp, grind =] lemma signedPermAction_one (x : Fin n → ℝ) : signedPermAction 1 x = x :=
  reflAction_one 0 x

/-- Multiplicative composition law for `signedPermAction`. -/
theorem signedPermAction_mul (γ₁ γ₂ : SignedPerm n) (x : Fin n → ℝ) :
    signedPermAction (γ₂ * γ₁) x = signedPermAction γ₂ (signedPermAction γ₁ x) :=
  reflAction_mul 0 γ₁ γ₂ x

/-- `signedPermAction` restricted to `signedPermOfPerm π` agrees with `permAction π`. -/
@[simp, grind =] theorem signedPermAction_ofPerm (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    signedPermAction (signedPermOfPerm π) x = permAction π x :=
  reflAction_zero_ofPerm π x

end ReflectionAction

section SymmetryGroups

namespace MINLP

variable {n m : ℕ} (P : MINLP n m)

/-- A permutation `π : Equiv.Perm (Fin n)` is a permutation symmetry of `P` if `permAction π`
preserves feasibility and objective value. -/
def IsPermSymmetry (π : Equiv.Perm (Fin n)) : Prop :=
  P.IsGeneralSymmetry (permAction π)

lemma isPermSymmetry_def (π : Equiv.Perm (Fin n)) :
    P.IsPermSymmetry π = P.IsGeneralSymmetry (permAction π) := rfl

@[simp, grind =] lemma isPermSymmetry_iff (π : Equiv.Perm (Fin n)) :
    P.IsPermSymmetry π ↔ P.IsGeneralSymmetry (permAction π) := Iff.rfl

/-- Subgroup of `Equiv.Perm (Fin n)` consisting of all permutation symmetries of `P`. -/
def permSymmetryGroup : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | P.IsPermSymmetry π}
  one_mem' := by
    change P.IsPermSymmetry 1
    simp [isPermSymmetry_iff]
  mul_mem' {π₂ π₁} h₂ h₁ := by
    change P.IsPermSymmetry (π₂ * π₁)
    have hcomp := P.isGeneralSymmetry_comp h₂ h₁
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [permAction_mul]; exact hcomp.1 x
    · rw [permAction_mul]; exact hcomp.2 x
  inv_mem' {π} h := by
    change P.IsPermSymmetry π⁻¹
    exact P.isGeneralSymmetry_of_inv h (permAction_inv_right π)

@[simp, grind =] lemma mem_permSymmetryGroup_iff (π : Equiv.Perm (Fin n)) :
    π ∈ P.permSymmetryGroup ↔ P.IsPermSymmetry π := Iff.rfl

/-- A signed permutation `γ : SignedPerm n` is a reflection symmetry of `P` if
`reflAction P.center γ` preserves feasibility and objective value. -/
def IsReflectionSymmetry (γ : SignedPerm n) : Prop :=
  P.IsGeneralSymmetry (reflAction P.center γ)

lemma isReflectionSymmetry_def (γ : SignedPerm n) :
    P.IsReflectionSymmetry γ = P.IsGeneralSymmetry (reflAction P.center γ) := rfl

@[simp, grind =] lemma isReflectionSymmetry_iff (γ : SignedPerm n) :
    P.IsReflectionSymmetry γ ↔ P.IsGeneralSymmetry (reflAction P.center γ) := Iff.rfl

/-- Subgroup of `SignedPerm n` consisting of all reflection symmetries of `P`. -/
def reflectionSymmetryGroup : Subgroup (SignedPerm n) where
  carrier := {γ | P.IsReflectionSymmetry γ}
  one_mem' := by
    change P.IsReflectionSymmetry 1
    simp [isReflectionSymmetry_iff]
  mul_mem' {γ₂ γ₁} h₂ h₁ := by
    change P.IsReflectionSymmetry (γ₂ * γ₁)
    have hcomp := P.isGeneralSymmetry_comp h₂ h₁
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [reflAction_mul]; exact hcomp.1 x
    · rw [reflAction_mul]; exact hcomp.2 x
  inv_mem' {γ} h := by
    change P.IsReflectionSymmetry γ⁻¹
    exact P.isGeneralSymmetry_of_inv h (reflAction_inv_right P.center γ)

@[simp, grind =] lemma mem_reflectionSymmetryGroup_iff (γ : SignedPerm n) :
    γ ∈ P.reflectionSymmetryGroup ↔ P.IsReflectionSymmetry γ := Iff.rfl

end MINLP

end SymmetryGroups

end Papers.arxiv_2405_08379
