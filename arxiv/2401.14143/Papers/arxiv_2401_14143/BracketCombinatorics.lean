module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Symmetric.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Iterated Rack Brackets and Simplicial-Flip Face Combinatorics

This module formalizes the iterated left-associated rack bracket `[x_1 ⋯ x_n]`, suffix rack
brackets `[x_j ⋯ x_n]`, omission faces, rack-action faces, head involutions, and symmetric flip
operations on tuples `(Fin n → X)`, together with all bracket-splitting, simplicial, flip
commutation, and consecutive-duplicate identities used to construct the chain complexes and
degenerate subcomplexes of symmetric racks and symmetric quandles in Section 6 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`).

## Main declarations

* `SymRack.omitFace`, `SymRack.actFace`, `SymRack.symmHead`, `SymRack.flipFace`: omission faces,
  rack-action faces, head involution `symmHead`, and symmetric flip operation `flipFace`, with
  pointwise `@[simp]` evaluation lemmas and low-degree tuple evaluations.
* `SymRack.bracket`, `SymRack.bracketFrom`, `SymRack.bracketFrom_act_bracket_omitFace`,
  `SymRack.bracketFrom_act_bracketFrom_omitFace`: iterated rack bracket `[x_1 ⋯ x_n]`, suffix
  brackets `[x_j ⋯ x_n]`, and the fundamental bracket-splitting identities.
* `SymRack.omitFace_omitFace_le`, `SymRack.actFace_actFace_le`, `SymRack.omitFace_actFace_le`,
  `SymRack.actFace_omitFace_le`, `SymRack.omitFace_flipFace_le`, `SymRack.omitFace_flipFace_gt`,
  `SymRack.actFace_flipFace_le`, `SymRack.actFace_flipFace_gt`: simplicial and flip commutation
  identities.
* `SymRack.bracket_omitFace_castSucc_eq_succ`, `SymRack.bracketFrom_castSucc_eq_succ`,
  `SymRack.actFace_zero_eq_omitFace_one`, `SymRack.actFace_castSucc_eq_actFace_succ`:
  consecutive-duplicate identities for symmetric quandles.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6 (`lines 796--835`, equation `\label{consequence rack identity}`): `SymRack.bracket`,
    `SymRack.bracketFrom`, `SymRack.omitFace`, `SymRack.actFace`, `SymRack.symmHead`,
    `SymRack.flipFace`, and `SymRack.bracketFrom_act_bracket_omitFace`.
  - Section 6, Lemmas `\label{partI}`--`\label{partII}` and Proposition `\label{submoduleII}`
    (`lines 819--1058`): simplicial-flip commutation and consecutive-duplicate face identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u

namespace SymRack

/-! ### Omission Faces -/

section Faces
variable {X : Type u}

/-- The `j`-th omission face `omitFace j x`, deleting entry `j` from `x : Fin (n + 2) → X`. -/
def omitFace {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 2) → X) : Fin (n + 1) → X := x ∘ j.succAbove

theorem omitFace_def {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 2) → X) :
    omitFace j x = x ∘ j.succAbove := rfl

@[simp] theorem omitFace_apply {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 2) → X) (k : Fin (n + 1)) :
    omitFace j x k = x (j.succAbove k) := rfl

@[simp] theorem omitFace_zero_pair (x y : X) : omitFace (0 : Fin 2) ![x, y] = ![y] := by
  funext k; fin_cases k; rfl

@[simp] theorem omitFace_one_pair (x y : X) : omitFace (1 : Fin 2) ![x, y] = ![x] := by
  funext k; fin_cases k; rfl

@[simp] theorem omitFace_zero_triple (x y z : X) : omitFace (0 : Fin 3) ![x, y, z] = ![y, z] := by
  funext k; fin_cases k <;> rfl

@[simp] theorem omitFace_one_triple (x y z : X) :
    omitFace (1 : Fin 3) ![x, y, z] = ![x, z] := by
  funext k; fin_cases k <;> rfl

@[simp] theorem omitFace_two_triple (x y z : X) :
    omitFace (2 : Fin 3) ![x, y, z] = ![x, y] := by
  funext k; fin_cases k <;> rfl

private theorem init_omitFace_castSucc {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 3) → X) :
    Fin.init (omitFace j.castSucc x) = omitFace j (Fin.init x) := by
  funext k; simp only [Fin.init, omitFace, Function.comp_apply, Fin.succAbove]
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 (Fin.castSucc_lt_castSucc_iff.mp h1))
  · exact False.elim (h1 (Fin.castSucc_lt_castSucc_iff.mpr h3))
  · rfl

private theorem omitFace_castSucc_last {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 3) → X) :
    omitFace j.castSucc x (Fin.last (n + 1)) = x (Fin.last (n + 2)) := by
  simp only [omitFace, Function.comp_apply, Fin.succAbove]
  have h : ¬ (Fin.last (n + 1)).castSucc < j.castSucc :=
    not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
  simp [h]

private theorem omitFace_last {n : ℕ} (x : Fin (n + 2) → X) :
    omitFace (Fin.last (n + 1)) x = Fin.init x := by
  funext k; simp only [omitFace, Function.comp_apply, Fin.succAbove, Fin.init]
  have h : k.castSucc < Fin.last (n + 1) := Fin.castSucc_lt_last k
  simp [h]

/-- Simplicial identity for two omissions `omitFace`: deleting `j` after `k.succ` equals deleting
`k` after `j.castSucc` when `j ≤ k`. -/
theorem omitFace_omitFace_le {n : ℕ} {j k : Fin (n + 2)} (h : j ≤ k) (x : Fin (n + 3) → X) :
    omitFace j (omitFace k.succ x) = omitFace k (omitFace j.castSucc x) := by
  funext m; simp only [omitFace, Function.comp_apply, Fin.succAbove]
  congr 1; ext; simp only [Fin.lt_def] at *; split_ifs <;> simp_all <;> omega

/-- If `x i.castSucc = x i.succ`, then omitting `i.castSucc` and omitting `i.succ` yield the same
tuple. -/
theorem omitFace_castSucc_eq_omitFace_succ {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 2) → X}
    (h : x i.castSucc = x i.succ) : omitFace i.castSucc x = omitFace i.succ x := by
  funext k; simp only [omitFace_apply, Fin.succAbove]
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 (lt_trans h1 Fin.castSucc_lt_succ))
  · have hk : k = i := by ext; rw [Fin.lt_def] at h1 h3; simp at h1 h3; omega
    subst hk; exact h.symm
  · rfl
end Faces

/-! ### Iterated Rack Brackets, Action Faces, Head Involution, and Flip Operations -/

section Bracket
variable {X : Type u} [SymmetricRack X]

/-- Iterated left-associated rack bracket `[x_1 ⋯ x_n]` on `Fin (n + 1) → X`:
`bracket ![x₀] = x₀` and `bracket (x₀, …, x_{n+1}) = x_{n+1} ◃ bracket (x₀, …, x_n)`. -/
def bracket : {n : ℕ} → (Fin (n + 1) → X) → X
  | 0, x => x 0
  | _ + 1, x => x (Fin.last _) ◃ bracket (Fin.init x)

@[simp] theorem bracket_zero (x : Fin 1 → X) : bracket x = x 0 := rfl
@[simp] theorem bracket_succ {n : ℕ} (x : Fin (n + 2) → X) :
    bracket x = x (Fin.last (n + 1)) ◃ bracket (Fin.init x) := rfl

/-- Suffix rack bracket `[x_j ⋯ x_n]` on `Fin (n + 1) → X`, defined recursively on `n` via
`Fin.lastCases` so `bracketFrom x 0 = bracket x` and `bracketFrom x (Fin.last n) = x (Fin.last n)`.
-/
def bracketFrom : {n : ℕ} → (Fin (n + 1) → X) → Fin (n + 1) → X
  | 0, x, _ => x 0
  | _ + 1, x, j =>
      Fin.lastCases (x (Fin.last _)) (fun i ↦ x (Fin.last _) ◃ bracketFrom (Fin.init x) i) j

@[simp] theorem bracketFrom_zero_len (x : Fin 1 → X) (j : Fin 1) : bracketFrom x j = x 0 := rfl
@[simp] theorem bracketFrom_last : {n : ℕ} → (x : Fin (n + 1) → X) →
    bracketFrom x (Fin.last n) = x (Fin.last n)
  | 0, _ => rfl
  | _ + 1, x => by simp [bracketFrom]
@[simp] theorem bracketFrom_castSucc {n : ℕ} (x : Fin (n + 2) → X) (j : Fin (n + 1)) :
    bracketFrom x j.castSucc = x (Fin.last (n + 1)) ◃ bracketFrom (Fin.init x) j := by
  simp [bracketFrom]

@[simp] theorem bracketFrom_zero : {n : ℕ} → (x : Fin (n + 1) → X) → bracketFrom x 0 = bracket x
  | 0, _ => rfl
  | n + 1, x => by
      change bracketFrom x (0 : Fin (n + 1)).castSucc = _
      rw [bracketFrom_castSucc, bracket_succ, bracketFrom_zero (Fin.init x)]

/-- Distributivity of left rack action over `bracket`. -/
theorem act_bracket : {n : ℕ} → (y : X) → (x : Fin (n + 1) → X) →
    y ◃ bracket x = bracket (fun k ↦ y ◃ x k)
  | 0, _, _ => rfl
  | _ + 1, y, x => by rw [bracket_succ, Shelf.self_distrib, act_bracket y (Fin.init x)]; rfl

/-- Distributivity of left rack action over `bracketFrom`. -/
theorem act_bracketFrom : {n : ℕ} → (y : X) → (x : Fin (n + 1) → X) → (j : Fin (n + 1)) →
    y ◃ bracketFrom x j = bracketFrom (fun k ↦ y ◃ x k) j
  | 0, _, _, _ => rfl
  | _ + 1, y, x, j => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · rw [bracketFrom_castSucc, bracketFrom_castSucc, Shelf.self_distrib,
          act_bracketFrom y (Fin.init x) i]; rfl

/-- The `j`-th action face `actFace j x` (`j : Fin (n + 1)`), deleting entry `j.succ` and acting
by `x j.succ` on all entries strictly preceding `j.succ`. -/
def actFace {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2) → X) : Fin (n + 1) → X :=
  fun k ↦ if k.castSucc < j.succ then x j.succ ◃ x k.castSucc else x k.succ

theorem actFace_def {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2) → X) :
    actFace j x = fun k ↦ if k.castSucc < j.succ then x j.succ ◃ x k.castSucc else x k.succ := rfl

@[simp] theorem actFace_apply {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2) → X) (k : Fin (n + 1)) :
    actFace j x k = if k.castSucc < j.succ then x j.succ ◃ x k.castSucc else x k.succ := rfl

@[simp] theorem actFace_zero_pair (x y : X) : actFace (0 : Fin 1) ![x, y] = ![y ◃ x] := by
  funext k; fin_cases k; simp [actFace]

@[simp] theorem actFace_zero_triple (x y z : X) :
    actFace (0 : Fin 2) ![x, y, z] = ![y ◃ x, z] := by
  funext k; fin_cases k <;> simp [actFace]

@[simp] theorem actFace_one_triple (x y z : X) :
    actFace (1 : Fin 2) ![x, y, z] = ![z ◃ x, z ◃ y] := by
  funext k; fin_cases k <;> simp [actFace]

/-- Applying the good involution `SymmetricRack.symm` to the first entry of `x : Fin (n + 1) → X`.
-/
def symmHead {n : ℕ} (x : Fin (n + 1) → X) : Fin (n + 1) → X :=
  Fin.cases (SymmetricRack.symm (x 0)) (fun i ↦ x i.succ)

@[simp] theorem symmHead_zero {n : ℕ} (x : Fin (n + 1) → X) :
    symmHead x 0 = SymmetricRack.symm (x 0) := rfl
@[simp] theorem symmHead_succ {n : ℕ} (x : Fin (n + 2) → X) (i : Fin (n + 1)) :
    symmHead x i.succ = x i.succ := rfl
@[simp] theorem symmHead_involutive {n : ℕ} (x : Fin (n + 1) → X) :
    symmHead (symmHead x) = x := by funext k; refine Fin.cases ?_ (fun i ↦ rfl) k; simp

@[simp] theorem symmHead_singleton (x : X) : symmHead ![x] = ![SymmetricRack.symm x] := by
  funext k; fin_cases k; rfl

@[simp] theorem symmHead_pair (x y : X) : symmHead ![x, y] = ![SymmetricRack.symm x, y] := by
  funext k; fin_cases k <;> rfl

@[simp] theorem omitFace_zero_symmHead {n : ℕ} (x : Fin (n + 2) → X) :
    omitFace 0 (symmHead x) = omitFace 0 x := by
  funext k; simp [omitFace]

/-- The `i`-th symmetric flip operation `flipFace i x` (`i : Fin (n + 1)`), corresponding to the
tuple `(x₁ * x_{i+2}, …, x_{i+1} * x_{i+2}, ρ(x_{i+2}), x_{i+3}, …, x_{n+2})` in `V_{n+2}`. -/
def flipFace {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) : Fin (n + 2) → X :=
  fun k ↦ if k < i.succ then x i.succ ◃ x k
    else if k = i.succ then SymmetricRack.symm (x i.succ) else x k

theorem flipFace_def {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    flipFace i x = fun k ↦ if k < i.succ then x i.succ ◃ x k
      else if k = i.succ then SymmetricRack.symm (x i.succ) else x k := rfl

@[simp] theorem flipFace_apply_lt {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X)
    {k : Fin (n + 2)} (hk : k < i.succ) : flipFace i x k = x i.succ ◃ x k := by
  simp [flipFace, hk]

@[simp] theorem flipFace_apply_self {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    flipFace i x i.succ = SymmetricRack.symm (x i.succ) := by simp [flipFace]

@[simp] theorem flipFace_apply_gt {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X)
    {k : Fin (n + 2)} (hk : i.succ < k) : flipFace i x k = x k := by
  simp [flipFace, not_lt.mpr hk.le, hk.ne']

@[simp] theorem flipFace_zero_pair (x y : X) :
    flipFace (0 : Fin 1) ![x, y] = ![y ◃ x, SymmetricRack.symm y] := by
  funext k; fin_cases k <;> simp [flipFace]

/-- `flipFace i` is an involution on `Fin (n + 2) → X`. -/
@[simp] theorem flipFace_involutive {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    flipFace i (flipFace i x) = x := by
  funext k; rcases lt_trichotomy k i.succ with hlt | rfl | hgt
  · simp [hlt]
  · simp
  · simp [hgt]

/-- Fundamental rack-bracket split identity:
`[x_j ⋯ x_n] ◃ [x_1 ⋯ \widehat{x_j} ⋯ x_n] = [x_1 ⋯ x_n]` for every `0`-indexed `j.succ`. -/
theorem bracketFrom_act_bracket_omitFace :
    {n : ℕ} → (j : Fin (n + 1)) → (x : Fin (n + 2) → X) →
      bracketFrom x j.succ ◃ bracket (omitFace j.succ x) = bracket x
  | 0, j, x => by fin_cases j; rfl
  | n + 1, j, x => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.succ_last (n + 1)
        rw [hlast, bracketFrom_last, omitFace_last, ← bracket_succ]
      · have hcs : i.castSucc.succ = i.succ.castSucc := rfl
        rw [hcs, bracketFrom_castSucc, bracket_succ (omitFace i.succ.castSucc x),
          omitFace_castSucc_last, init_omitFace_castSucc, ← Shelf.self_distrib,
          bracketFrom_act_bracket_omitFace i (Fin.init x), ← bracket_succ]

private theorem init_actFace_castSucc {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 3) → X) :
    Fin.init (actFace j.castSucc x) = actFace j (Fin.init x) := by
  funext k; simp only [Fin.init, actFace]
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
  all_goals rfl

private theorem actFace_castSucc_last {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 3) → X) :
    actFace j.castSucc x (Fin.last (n + 1)) = x (Fin.last (n + 2)) := by
  simp [actFace, show ¬ (Fin.last (n + 1)).castSucc < j.castSucc.succ by
    rw [Fin.lt_def]; simp; omega]

private theorem actFace_last {n : ℕ} (x : Fin (n + 2) → X) :
    actFace (Fin.last n) x = fun k ↦ x (Fin.last (n + 1)) ◃ Fin.init x k := by
  funext k; simp only [actFace, Fin.init, Fin.succ_last, Fin.castSucc_lt_last, ↓reduceIte]

@[simp] theorem bracket_actFace :
    {n : ℕ} → (j : Fin (n + 1)) → (x : Fin (n + 2) → X) → bracket (actFace j x) = bracket x
  | 0, j, x => by
      fin_cases j
      change (if (0 : Fin 1).castSucc < (0 : Fin 1).succ then x 1 ◃ x 0 else x 1) = x 1 ◃ x 0
      simp
  | n + 1, j, x => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [actFace_last, ← act_bracket, ← bracket_succ]
      · rw [bracket_succ, actFace_castSucc_last, init_actFace_castSucc,
          bracket_actFace i (Fin.init x), ← bracket_succ]

private theorem init_symmHead {n : ℕ} (x : Fin (n + 2) → X) :
    Fin.init (symmHead x) = symmHead (Fin.init x) := by
  funext k; refine Fin.cases rfl (fun i ↦ ?_) k
  change symmHead x i.castSucc.succ = x i.castSucc.succ; exact symmHead_succ x i.castSucc

@[simp] theorem bracket_symmHead :
    {n : ℕ} → (x : Fin (n + 1) → X) → bracket (symmHead x) = SymmetricRack.symm (bracket x)
  | 0, _ => rfl
  | n + 1, x => by
      rw [bracket_succ, init_symmHead, bracket_symmHead (Fin.init x), bracket_succ,
        SymmetricRack.symm_act, ← Fin.succ_last, symmHead_succ]

@[simp] theorem bracketFrom_symmHead_succ :
    {n : ℕ} → (x : Fin (n + 2) → X) → (j : Fin (n + 1)) →
      bracketFrom (symmHead x) j.succ = bracketFrom x j.succ
  | 0, x, j => by fin_cases j; rfl
  | n + 1, x, j => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.succ_last, bracketFrom_last, bracketFrom_last, ← Fin.succ_last, symmHead_succ]
      · change bracketFrom (symmHead x) i.succ.castSucc = bracketFrom x i.succ.castSucc
        rw [bracketFrom_castSucc, bracketFrom_castSucc, init_symmHead,
          bracketFrom_symmHead_succ (Fin.init x) i, ← Fin.succ_last, symmHead_succ]

private theorem init_flipFace_castSucc {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 3) → X) :
    Fin.init (flipFace i.castSucc x) = flipFace i (Fin.init x) := by
  funext k; simp only [flipFace, Fin.init]
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  all_goals rfl

private theorem init_flipFace_last {n : ℕ} (x : Fin (n + 2) → X) :
    Fin.init (flipFace (Fin.last n) x) = fun k ↦ x (Fin.last (n + 1)) ◃ Fin.init x k := by
  funext k
  have hk : k.castSucc < (Fin.last n).succ := by rw [Fin.succ_last]; exact Fin.castSucc_lt_last k
  simpa only [Fin.init, Fin.succ_last] using flipFace_apply_lt (Fin.last n) x hk

/-- The rack bracket of `flipFace i x` equals the bracket of `omitFace i.succ x`. -/
theorem bracket_flipFace :
    {n : ℕ} → (i : Fin (n + 1)) → (x : Fin (n + 2) → X) →
      bracket (flipFace i x) = bracket (omitFace i.succ x)
  | 0, i, x => by
      fin_cases i; change flipFace 0 x (0 : Fin 1).succ ◃ flipFace 0 x 0 = x 0
      rw [flipFace_apply_self, flipFace_apply_lt 0 x (by decide)]; simp
  | n + 1, i, x => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [bracket_succ, init_flipFace_last, ← act_bracket]
        have hself : flipFace (Fin.last (n + 1)) x (Fin.last (n + 2)) =
            SymmetricRack.symm (x (Fin.last (n + 2))) := by
          rw [← Fin.succ_last]; exact flipFace_apply_self (Fin.last (n + 1)) x
        rw [hself, SymmetricRack.symm_act_eq_invAct, Rack.invAct_act_eq,
          Fin.succ_last, omitFace_last]
      · rw [bracket_succ, init_flipFace_castSucc, bracket_flipFace j (Fin.init x)]
        have hgt : j.castSucc.succ < Fin.last (n + 2) := by rw [Fin.lt_def]; simp; omega
        rw [flipFace_apply_gt j.castSucc x hgt]
        change x (Fin.last (n + 2)) ◃ bracket (omitFace j.succ (Fin.init x)) =
          bracket (omitFace j.succ.castSucc x)
        rw [bracket_succ (omitFace j.succ.castSucc x), omitFace_castSucc_last,
          init_omitFace_castSucc]

@[simp] theorem bracketFrom_flipFace_self :
    {n : ℕ} → (i : Fin (n + 1)) → (x : Fin (n + 2) → X) →
      bracketFrom (flipFace i x) i.succ = SymmetricRack.symm (bracketFrom x i.succ)
  | 0, i, x => by
      fin_cases i; change flipFace 0 x (0 : Fin 1).succ = SymmetricRack.symm (x (0 : Fin 1).succ)
      exact flipFace_apply_self 0 x
  | n + 1, i, x => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last, bracketFrom_last, bracketFrom_last, ← Fin.succ_last]
        exact flipFace_apply_self (Fin.last (n + 1)) x
      · change bracketFrom (flipFace j.castSucc x) j.succ.castSucc =
          SymmetricRack.symm (bracketFrom x j.succ.castSucc)
        rw [bracketFrom_castSucc, bracketFrom_castSucc, init_flipFace_castSucc,
          bracketFrom_flipFace_self j (Fin.init x), SymmetricRack.symm_act]
        have hgt : j.castSucc.succ < Fin.last (n + 2) := by rw [Fin.lt_def]; simp; omega
        rw [flipFace_apply_gt j.castSucc x hgt]

/-- Suffix brackets strictly after `i.succ` are unchanged by `flipFace i`. -/
theorem bracketFrom_flipFace_gt :
    {n : ℕ} → (i : Fin (n + 1)) → (x : Fin (n + 2) → X) → {j : Fin (n + 2)} →
      i.succ < j → bracketFrom (flipFace i x) j = bracketFrom x j
  | 0, i, _, j, h => by fin_cases i; fin_cases j <;> simp at h
  | n + 1, i, x, j, h => by
      refine Fin.lastCases (motive := fun i ↦ i.succ < j →
          bracketFrom (flipFace i x) j = bracketFrom x j) ?_ (fun i' hi' ↦ ?_) i h
      · intro hlt; rw [Fin.succ_last] at hlt; exact absurd hlt (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases (motive := fun j ↦ i'.castSucc.succ < j →
            bracketFrom (flipFace i'.castSucc x) j = bracketFrom x j) ?_ (fun j' hj' ↦ ?_) j hi'
        · intro hgt; rw [bracketFrom_last, bracketFrom_last]
          exact flipFace_apply_gt i'.castSucc x hgt
        · rw [bracketFrom_castSucc, bracketFrom_castSucc, init_flipFace_castSucc]
          have hgt : i'.castSucc.succ < Fin.last (n + 2) := by rw [Fin.lt_def]; simp; omega
          rw [flipFace_apply_gt i'.castSucc x hgt]
          have hij : i'.succ < j' := by rw [Fin.lt_def] at hj' ⊢; simpa using hj'
          rw [bracketFrom_flipFace_gt i' (Fin.init x) hij]

private theorem bracketFrom_eq_succ_of_forall_ge :
    {n : ℕ} → {y : Fin (n + 1) → X} → {x : Fin (n + 2) → X} → (k : Fin (n + 1)) →
      (∀ m : Fin (n + 1), k ≤ m → y m = x m.succ) → bracketFrom y k = bracketFrom x k.succ
  | 0, y, x, k, h => by fin_cases k; exact h 0 le_rfl
  | n + 1, y, x, k, h => by
      refine Fin.lastCases (motive := fun k ↦
          (∀ m : Fin (n + 2), k ≤ m → y m = x m.succ) → bracketFrom y k = bracketFrom x k.succ)
        ?_ (fun j hj ↦ ?_) k h
      · intro hlast; rw [Fin.succ_last, bracketFrom_last, bracketFrom_last]
        exact hlast (Fin.last (n + 1)) le_rfl
      · change bracketFrom y j.castSucc = bracketFrom x j.succ.castSucc
        rw [bracketFrom_castSucc, bracketFrom_castSucc, hj (Fin.last (n + 1)) (Fin.le_last _)]
        congr 1
        exact bracketFrom_eq_succ_of_forall_ge j fun m hm ↦
          hj m.castSucc (Fin.castSucc_le_castSucc_iff.mpr hm)

/-- Omitting an entry at or before `j` shifts suffix brackets by one index:
`bracketFrom (omitFace i x) j = bracketFrom x j.succ` whenever `i ≤ j.castSucc`. -/
theorem bracketFrom_omitFace_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) (x : Fin (n + 2) → X) :
    bracketFrom (omitFace i x) j = bracketFrom x j.succ := by
  refine bracketFrom_eq_succ_of_forall_ge j fun m hm ↦ ?_
  simp only [omitFace_apply, Fin.succAbove]
  have hnot : ¬ m.castSucc < i := not_lt.mpr (le_trans h (Fin.castSucc_le_castSucc_iff.mpr hm))
  simp [hnot]

/-- The rack bracket of `omitFace 0 x` equals the suffix bracket `bracketFrom x 1`. -/
theorem bracket_omitFace_zero {n : ℕ} (x : Fin (n + 2) → X) :
    bracket (omitFace 0 x) = bracketFrom x (0 : Fin (n + 1)).succ := by
  rw [← bracketFrom_zero, bracketFrom_omitFace_le (Fin.zero_le _)]

/-- Suffix brackets strictly after `j` in `actFace j x` match shifted suffix brackets of `x`. -/
theorem bracketFrom_actFace_lt {n : ℕ} {j k : Fin (n + 1)} (h : j < k) (x : Fin (n + 2) → X) :
    bracketFrom (actFace j x) k = bracketFrom x k.succ := by
  refine bracketFrom_eq_succ_of_forall_ge k fun m hm ↦ ?_
  simp only [actFace_apply]
  have hnot : ¬ m.castSucc < j.succ := by
    rw [Fin.lt_def] at h ⊢; simp only [Fin.val_castSucc, Fin.val_succ]
    have hm' : k.val ≤ m.val := hm; omega
  simp [hnot]

/-- Suffix-bracket splitting identity: for `j ≤ k`,
`bracketFrom x k.succ ◃ bracketFrom (omitFace k.succ x) j = bracketFrom x j.castSucc`. -/
theorem bracketFrom_act_bracketFrom_omitFace :
    {n : ℕ} → {j k : Fin (n + 1)} → j ≤ k → (x : Fin (n + 2) → X) →
      bracketFrom x k.succ ◃ bracketFrom (omitFace k.succ x) j = bracketFrom x j.castSucc
  | 0, j, k, _, x => by fin_cases j; fin_cases k; rfl
  | n + 1, j, k, hjk, x => by
      refine Fin.lastCases (motive := fun k ↦ j ≤ k →
          bracketFrom x k.succ ◃ bracketFrom (omitFace k.succ x) j =
            bracketFrom x j.castSucc) ?_ (fun k' hk' ↦ ?_) k hjk
      · intro _; rw [Fin.succ_last, bracketFrom_last, omitFace_last, bracketFrom_castSucc]
      · have hjlt : j < Fin.last (n + 1) := lt_of_le_of_lt hk' (Fin.castSucc_lt_last k')
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjlt)
        have hle : j' ≤ k' := Fin.castSucc_le_castSucc_iff.mp hk'
        have hcs : k'.castSucc.succ = k'.succ.castSucc := rfl
        rw [hcs, bracketFrom_castSucc, bracketFrom_castSucc (omitFace k'.succ.castSucc x),
          omitFace_castSucc_last, init_omitFace_castSucc, ← Shelf.self_distrib,
          bracketFrom_act_bracketFrom_omitFace hle (Fin.init x), ← bracketFrom_castSucc]

/-- Suffix brackets at or before `j` are preserved by `actFace j`:
`bracketFrom (actFace j x) k = bracketFrom x k.castSucc` whenever `k ≤ j`. -/
theorem bracketFrom_actFace_ge :
    {n : ℕ} → {j k : Fin (n + 1)} → k ≤ j → (x : Fin (n + 2) → X) →
      bracketFrom (actFace j x) k = bracketFrom x k.castSucc
  | 0, j, k, _, x => by
      fin_cases j; fin_cases k
      change (if (0 : Fin 1).castSucc < (0 : Fin 1).succ then x 1 ◃ x 0 else x 1) = x 1 ◃ x 0
      simp
  | n + 1, j, k, hkj, x => by
      refine Fin.lastCases (motive := fun j ↦ k ≤ j →
          bracketFrom (actFace j x) k = bracketFrom x k.castSucc) ?_ (fun j' hj' ↦ ?_) j hkj
      · intro _; rw [actFace_last, ← act_bracketFrom, ← bracketFrom_castSucc]
      · have hklt : k < Fin.last (n + 1) := lt_of_le_of_lt hj' (Fin.castSucc_lt_last j')
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hklt)
        have hle : k' ≤ j' := Fin.castSucc_le_castSucc_iff.mp hj'
        rw [bracketFrom_castSucc, actFace_castSucc_last, init_actFace_castSucc,
          bracketFrom_actFace_ge hle (Fin.init x), ← bracketFrom_castSucc]

/-- Suffix brackets of `flipFace i x` starting at or before `i` match those of `omitFace i.succ x`:
`bracketFrom (flipFace i x) j.castSucc = bracketFrom (omitFace i.succ x) j` for `j ≤ i`. -/
theorem bracketFrom_flipFace_le :
    {n : ℕ} → {j i : Fin (n + 1)} → j ≤ i → (x : Fin (n + 2) → X) →
      bracketFrom (flipFace i x) j.castSucc = bracketFrom (omitFace i.succ x) j
  | 0, j, i, _, x => by
      obtain rfl : j = 0 := Fin.eq_zero j; obtain rfl : i = 0 := Fin.eq_zero i
      simpa only [Fin.castSucc_zero, bracketFrom_zero] using bracket_flipFace 0 x
  | n + 1, j, i, hji, x => by
      refine Fin.lastCases (motive := fun i ↦ j ≤ i →
          bracketFrom (flipFace i x) j.castSucc = bracketFrom (omitFace i.succ x) j)
        ?_ (fun i' hi' ↦ ?_) i hji
      · intro _
        rw [bracketFrom_castSucc, init_flipFace_last, ← act_bracketFrom]
        have hself : flipFace (Fin.last (n + 1)) x (Fin.last (n + 2)) =
            SymmetricRack.symm (x (Fin.last (n + 2))) := by
          rw [← Fin.succ_last]; exact flipFace_apply_self (Fin.last (n + 1)) x
        rw [hself, SymmetricRack.symm_act_eq_invAct, Rack.invAct_act_eq,
          Fin.succ_last, omitFace_last]
      · have hjlt : j < Fin.last (n + 1) := lt_of_le_of_lt hi' (Fin.castSucc_lt_last i')
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjlt)
        have hle : j' ≤ i' := Fin.castSucc_le_castSucc_iff.mp hi'
        rw [bracketFrom_castSucc, init_flipFace_castSucc,
          bracketFrom_flipFace_le hle (Fin.init x)]
        have hgt : i'.castSucc.succ < Fin.last (n + 2) := by rw [Fin.lt_def]; simp; omega
        rw [flipFace_apply_gt i'.castSucc x hgt]
        change x (Fin.last (n + 2)) ◃ bracketFrom (omitFace i'.succ (Fin.init x)) j' =
          bracketFrom (omitFace i'.succ.castSucc x) j'.castSucc
        rw [bracketFrom_castSucc (omitFace i'.succ.castSucc x), omitFace_castSucc_last,
          init_omitFace_castSucc]

/-! ### Simplicial and Flip Commutation Identities -/

theorem symmHead_actFace {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2) → X) :
    symmHead (actFace j x) = actFace j (symmHead x) := by
  funext k; refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [symmHead_zero, actFace_apply]
    have h0 : (0 : Fin (n + 1)).castSucc < j.succ := by rw [Fin.lt_def]; simp
    simp only [h0, ↓reduceIte, symmHead_succ, SymmetricRack.symm_act]; rfl
  · change actFace j x i.succ = actFace j (symmHead x) i.succ
    simp only [actFace_apply, symmHead_succ]
    split_ifs with hlt
    · change x j.succ ◃ x i.castSucc.succ = x j.succ ◃ symmHead x i.castSucc.succ
      rw [symmHead_succ]
    · rfl

theorem symmHead_omitFace_succ {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2) → X) :
    symmHead (omitFace j.succ x) = omitFace j.succ (symmHead x) := by
  funext k; refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp [omitFace, Fin.succAbove]
  · change omitFace j.succ x i.succ = omitFace j.succ (symmHead x) i.succ
    simp only [omitFace_apply, Fin.succAbove]
    split_ifs with hlt
    · change x i.castSucc.succ = symmHead x i.castSucc.succ; rw [symmHead_succ]
    · exact (symmHead_succ x i.succ).symm

@[simp] theorem omitFace_flipFace_self {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    omitFace i.succ (flipFace i x) = actFace i x := by
  funext k; simp only [omitFace_apply, actFace_apply, Fin.succAbove]
  split_ifs with hlt
  · exact flipFace_apply_lt i x hlt
  · have hgt : i.succ < k.succ := by rw [Fin.lt_def] at hlt ⊢; simp at hlt ⊢; omega
    exact flipFace_apply_gt i x hgt

@[simp] theorem actFace_flipFace_self {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    actFace i (flipFace i x) = omitFace i.succ x := by
  funext k; simp only [actFace_apply, omitFace_apply, Fin.succAbove, flipFace_apply_self]
  split_ifs with hlt
  · rw [flipFace_apply_lt i x hlt, SymmetricRack.symm_act_eq_invAct, Rack.invAct_act_eq]
  · have hgt : i.succ < k.succ := by rw [Fin.lt_def] at hlt ⊢; simp at hlt ⊢; omega
    exact flipFace_apply_gt i x hgt

theorem omitFace_flipFace_le {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : j.val ≤ i.val) (x : Fin (n + 3) → X) :
    omitFace j.castSucc (flipFace i.succ x) = flipFace i (omitFace j.castSucc x) := by
  funext k; simp only [omitFace_apply, flipFace, Fin.succAbove]
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  all_goals rfl

theorem omitFace_flipFace_le_succ {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : j ≤ i.succ) (x : Fin (n + 3) → X) :
    omitFace j.castSucc (flipFace i.succ x) = flipFace i (omitFace j.castSucc x) := by
  funext k; simp only [omitFace_apply, flipFace, Fin.succAbove]
  have hle : j.val ≤ i.val + 1 := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  all_goals rfl

theorem omitFace_flipFace_gt {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (x : Fin (n + 3) → X) :
    omitFace j.succ.succ (flipFace i.castSucc x) = flipFace i (omitFace j.succ.succ x) := by
  funext k; simp only [omitFace_apply, flipFace, Fin.succAbove]
  have hle : i.val ≤ j.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  all_goals rfl

theorem omitFace_zero_flipFace_zero {n : ℕ} (x : Fin (n + 2) → X) :
    omitFace 0 (flipFace 0 x) = symmHead (omitFace 0 x) := by
  funext k; refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [omitFace_apply, symmHead_zero, Fin.succAbove_zero]; exact flipFace_apply_self 0 x
  · simp only [omitFace_apply, Fin.succAbove_zero]
    have hgt : (0 : Fin (n + 1)).succ < i.succ.succ := by rw [Fin.lt_def]; simp
    exact flipFace_apply_gt 0 x hgt

theorem actFace_flipFace_le {n : ℕ} {j i : Fin (n + 1)} (h : j ≤ i) (x : Fin (n + 3) → X) :
    actFace j.castSucc (flipFace i.succ x) = flipFace i (actFace j.castSucc x) := by
  funext k; simp only [actFace_apply, flipFace]
  have hle : j.val ≤ i.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  · exact (Shelf.self_distrib (x := x i.succ.succ)
      (y := x j.castSucc.succ) (z := x k.castSucc)).symm
  all_goals rfl

theorem actFace_flipFace_gt {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (x : Fin (n + 3) → X) :
    actFace j.succ (flipFace i.castSucc x) = flipFace i (actFace j.succ x) := by
  funext k; simp only [actFace_apply, flipFace]
  have hle : i.val ≤ j.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at *; omega)
  · exact Shelf.self_distrib (x := x j.succ.succ) (y := x i.castSucc.succ) (z := x k.castSucc)
  · exact (SymmetricRack.symm_act _ _).symm
  all_goals rfl

theorem actFace_actFace_le {n : ℕ} {j k : Fin (n + 1)} (h : j ≤ k) (x : Fin (n + 3) → X) :
    actFace j (actFace k.succ x) = actFace k (actFace j.castSucc x) := by
  funext m; simp only [actFace_apply]
  have hle : j.val ≤ k.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
  · exact (Shelf.self_distrib (x := x k.succ.succ) (y := x j.succ.castSucc)
      (z := x m.castSucc.castSucc)).symm
  · rfl
  · rfl

theorem omitFace_actFace_le {n : ℕ} {j k : Fin (n + 1)} (h : j ≤ k) (x : Fin (n + 3) → X) :
    omitFace j.succ (actFace k.succ x) = actFace k (omitFace j.succ.castSucc x) := by
  funext m; simp only [omitFace_apply, actFace_apply, Fin.succAbove]
  have hle : j.val ≤ k.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
  all_goals rfl

theorem actFace_omitFace_le {n : ℕ} {j k : Fin (n + 1)} (h : j ≤ k) (x : Fin (n + 3) → X) :
    actFace j (omitFace k.succ.succ x) = omitFace k.succ (actFace j.castSucc x) := by
  funext m; simp only [actFace_apply, omitFace_apply, Fin.succAbove]
  have hle : j.val ≤ k.val := h
  split_ifs <;> try (exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
  all_goals rfl

theorem omitFace_zero_actFace_zero {n : ℕ} (x : Fin (n + 3) → X) :
    omitFace 0 (actFace 0 x) = omitFace 0 (omitFace 0 x) := by
  funext k; simp only [omitFace_apply, actFace_apply, Fin.succAbove_zero]; simp

theorem omitFace_zero_actFace_succ {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 3) → X) :
    omitFace 0 (actFace j.succ x) = actFace j (omitFace 0 x) := by
  funext k; simp only [omitFace_apply, actFace_apply, Fin.succAbove_zero]
  have hiff : (k.succ.castSucc < j.succ.succ) ↔ (k.castSucc < j.succ) := by
    rw [Fin.lt_def, Fin.lt_def]; simp
  split_ifs <;> simp_all
end Bracket

/-! ### Consecutive-Duplicate Identities for Symmetric Quandles -/

section QuandleBracket
variable {X : Type u} [SymmetricQuandle X]

/-- In a symmetric quandle, if `x i.castSucc = x i.succ`, then
`bracket (omitFace i.castSucc x) = bracket (omitFace i.succ x)`. -/
theorem bracket_omitFace_castSucc_eq_succ {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 2) → X}
    (h : x i.castSucc = x i.succ) :
    bracket (omitFace i.castSucc x) = bracket (omitFace i.succ x) := by
  rw [omitFace_castSucc_eq_omitFace_succ i h]

/-- In a symmetric quandle, if `x i.castSucc = x i.succ`, then
`bracketFrom x i.castSucc = bracketFrom x i.succ`. -/
theorem bracketFrom_castSucc_eq_succ :
    {n : ℕ} → (i : Fin (n + 1)) → {x : Fin (n + 2) → X} →
      x i.castSucc = x i.succ → bracketFrom x i.castSucc = bracketFrom x i.succ
  | 0, i, x, h => by
      fin_cases i; have h01 : x 0 = x 1 := h
      change x 1 ◃ x 0 = x 1; rw [h01]; exact Quandle.fix
  | n + 1, i, x, h => by
      refine Fin.lastCases (motive := fun i ↦ x i.castSucc = x i.succ →
          bracketFrom x i.castSucc = bracketFrom x i.succ) ?_ (fun j hj ↦ ?_) i h
      · intro hlast
        rw [Fin.succ_last, bracketFrom_last, bracketFrom_castSucc, bracketFrom_last]
        change x (Fin.last (n + 2)) ◃ x (Fin.last (n + 1)).castSucc = x (Fin.last (n + 2))
        rw [hlast]; exact Quandle.fix
      · change bracketFrom x j.castSucc.castSucc = bracketFrom x j.succ.castSucc
        rw [bracketFrom_castSucc x j.castSucc, bracketFrom_castSucc x j.succ]
        have hj' : Fin.init x j.castSucc = Fin.init x j.succ := hj
        rw [bracketFrom_castSucc_eq_succ j hj']

/-- In a symmetric quandle, if `x 0 = x 1`, then `actFace 0 x = omitFace 1 x`. -/
theorem actFace_zero_eq_omitFace_one {n : ℕ} {x : Fin (n + 2) → X} (h : x 0 = x 1) :
    actFace 0 x = omitFace 1 x := by
  funext k; refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [actFace_apply, omitFace_apply, Fin.succAbove]
    have h01 : (0 : Fin (n + 1)).castSucc < (0 : Fin (n + 1)).succ := by rw [Fin.lt_def]; simp
    have h01' : (0 : Fin (n + 1)).castSucc < (1 : Fin (n + 2)) := h01
    simp only [h01, h01', ↓reduceIte]; change x 1 ◃ x 0 = x 0; rw [h, Quandle.fix]
  · simp only [actFace_apply, omitFace_apply, Fin.succAbove]
    have hnot : ¬ i.succ.castSucc < (0 : Fin (n + 1)).succ := by rw [Fin.lt_def]; simp
    have hnot' : ¬ i.succ.castSucc < (1 : Fin (n + 2)) := hnot
    simp only [hnot, hnot', ↓reduceIte]

/-- In a symmetric quandle, if `x i.succ.castSucc = x i.succ.succ`, then
`actFace i.castSucc x = actFace i.succ x`. -/
theorem actFace_castSucc_eq_actFace_succ {n : ℕ} (i : Fin (n + 1))
    {x : Fin (n + 3) → X} (h : x i.succ.castSucc = x i.succ.succ) :
    actFace i.castSucc x = actFace i.succ x := by
  funext k; simp only [actFace_apply]
  rcases lt_trichotomy k i.succ with hlt | rfl | hgt
  · have h1 : k.castSucc < i.castSucc.succ := by
      rw [Fin.lt_def] at hlt ⊢; simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
    have h2 : k.castSucc < i.succ.succ := by
      rw [Fin.lt_def] at hlt ⊢; simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
    simp only [h1, h2, ↓reduceIte]; change x i.succ.castSucc ◃ x k.castSucc = _; rw [h]
  · have h1 : ¬ i.succ.castSucc < i.castSucc.succ := by rw [Fin.lt_def]; simp
    have h2 : i.succ.castSucc < i.succ.succ := Fin.castSucc_lt_succ
    simp only [h1, h2, ↓reduceIte, ← h, Quandle.fix]
  · have h1 : ¬ k.castSucc < i.castSucc.succ := by
      rw [Fin.lt_def] at hgt ⊢; simp only [Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
    have h2 : ¬ k.castSucc < i.succ.succ := by
      rw [Fin.lt_def] at hgt ⊢; simp only [Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
    simp [h1, h2]
end QuandleBracket

end SymRack

end Papers.arxiv_2401_14143
