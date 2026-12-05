module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.MixedIntegerRoundingExt
public import Papers.arxiv_2410_15110.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient Tightening, Cutting Planes, Weakening, Complementation, and Dominance

This module formalizes Sections 2.3 and 2.4 of `arXiv:2410.15110v2`, together with the constraint
dominance relation of Section 5 (`chapters/dominance.tex`, Definition 4):

- Constraint dominance `Dominates ℓG uG C₂ C₁` over global bound boxes `boundBox ℓG uG`,
  preorder laws, and preservation of local infeasibility.
- Coefficient tightening (`coefTight`, `coefTightBin`, Definition 1 / `eq:ct`), proving continuous
  dominance over `C` on `boundBox ℓG uG` and mixed-integer validity when `0 ≤ b - act^min(C)` and
  global lower bounds on `J` are integral.
- Chvátal–Gomory cuts (`cgCut`, Definition 2 / `eq:cg`) and Mixed-Integer Rounding cuts (`mirCut`,
  `mirCutSplit`, Definition 3 / `eq:mir`), with validity theorems over mixed-integer domains.
- Variable weakening (`weaken`, `weakenSet`) and complementation (`complement`, `complementSet`,
  `complementVec`), proving validity of weakening, propagation invariance when weakening relaxable
  variables, and lossless involutive equivalence of complementation.

## Main declarations

- `Papers.«arxiv-2410.15110».Dominates`, `Papers.«arxiv-2410.15110».Dominates.isInfeasible`.
- `Papers.«arxiv-2410.15110».coefTight`, `Papers.«arxiv-2410.15110».coefTight_satisfies`,
  `Papers.«arxiv-2410.15110».dominates_coefTight`, `Papers.«arxiv-2410.15110».coefTightBin`.
- `Papers.«arxiv-2410.15110».cgCut`, `Papers.«arxiv-2410.15110».cgCut_satisfies`,
  `Papers.«arxiv-2410.15110».mirCut`, `Papers.«arxiv-2410.15110».mirCutSplit`,
  `Papers.«arxiv-2410.15110».mirCut_satisfies`, `Papers.«arxiv-2410.15110».mirCutSplit_satisfies`.
- `Papers.«arxiv-2410.15110».weaken`, `Papers.«arxiv-2410.15110».weakenSet`,
  `Papers.«arxiv-2410.15110».propBound_weaken_of_isRelaxable`,
  `Papers.«arxiv-2410.15110».complement`, `Papers.«arxiv-2410.15110».complementSet`,
  `Papers.«arxiv-2410.15110».complementSet_satisfies_iff`.

## Source correspondence

Compiled source in `arXiv:2410.15110v2`:

- `chapters/dominance.tex` lines 10–16 (Definition 4): `Dominates`, `dominates_refl`,
  `dominates_trans`, `Dominates.isInfeasible`.
- `chapters/preliminaries.tex` `\label{def:CoefTight}`, `\label{eq:ct}` (lines 212–225):
  `coefTight`, `coefTightBin`, `dominates_coefTight`, `coefTight_satisfies`.
- `chapters/preliminaries.tex` `\label{def:cg}`, `\label{eq:cg}` (lines 228–242): `cgCut`,
  `cgCut_satisfies`.
- `chapters/preliminaries.tex` `\label{def:MIRcut}`, `\label{eq:mir}` (lines 244–258): `mirCut`,
  `mirCutSplit`, `mirCut_satisfies`, `mirCutSplit_satisfies`.
- `chapters/preliminaries.tex` lines 269–293: `weaken`, `weakenSet`, `weaken_satisfies`,
  `weakenSet_satisfies`, `propBound_weaken_of_isRelaxable`, `complement`, `complementSet`,
  `complementVec`, `complementSet_satisfies_iff`.

## Formalization notes

In `chapters/preliminaries.tex` Definition 1 (`\label{def:CoefTight}`, eq. `eq:ct`), mixed-integer
validity requires `0 ≤ b - act^min(C)` (when `b < act^min(C)`, `min(a_j, b̃) = b̃ < 0` flips signs;
for instance `x₁ + x₂ ≥ -1` on `{0, 1}²` yields `-x₁ - x₂ ≥ -1`, violated at `(1, 1)`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize hx : f a = x at hfa ⊢
    generalize hy : (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe ra =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe rt => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma sum_ereal_ne_top {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize hx : f a = x at hfa ⊢
    generalize hy : (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => rw [EReal.bot_add]; exact bot_ne_top
    | coe ra =>
      induction y using EReal.rec with
      | bot => rw [EReal.add_bot]; exact bot_ne_top
      | coe rt => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
      | top => exact False.elim (hft rfl)
    | top => exact False.elim (hfa rfl)

/-! ### Constraint dominance (Section 5, Definition 4) -/

/-- Definition 4 (`dominance.tex:10-16`): constraint `C₂` *dominates* constraint `C₁` over global
bounds `(ℓG, uG)` if every `x ∈ boundBox ℓG uG` satisfying `C₂` also satisfies `C₁`. -/
def Dominates {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C₂ C₁ : LinearConstraint n) : Prop :=
  ∀ x ∈ boundBox ℓG uG, C₂.Satisfies x → C₁.Satisfies x

@[simp]
lemma dominates_iff {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {C₂ C₁ : LinearConstraint n} :
    Dominates ℓG uG C₂ C₁ ↔ ∀ x ∈ boundBox ℓG uG, C₂.Satisfies x → C₁.Satisfies x := by
  rfl

/-- Reflexivity of `Dominates`. -/
theorem dominates_refl {n : Type*} [Fintype n] (ℓG uG : n → EReal) (C : LinearConstraint n) :
    Dominates ℓG uG C C :=
  fun _ _ h ↦ h

/-- Transitivity of `Dominates`. -/
theorem dominates_trans {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {C₃ C₂ C₁ : LinearConstraint n}
    (h₃₂ : Dominates ℓG uG C₃ C₂) (h₂₁ : Dominates ℓG uG C₂ C₁) :
    Dominates ℓG uG C₃ C₁ :=
  fun x hx h₃ ↦ h₂₁ x hx (h₃₂ x hx h₃)

/-- If `C₂` dominates `C₁` on `(ℓG, uG)` and `C₁` is infeasible in a local state `ρ` refining
`(ℓG, uG)`, then `C₂` is also infeasible in `ρ`. -/
theorem Dominates.isInfeasible {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {C₂ C₁ : LinearConstraint n} (hdom : Dominates ℓG uG C₂ C₁) {ρ : NodeState n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u) (hℓ : ∀ j, ℓG j ≤ ρ.ℓ j) (hu : ∀ j, ρ.u j ≤ uG j)
    (hinf : IsInfeasible C₁ ρ) :
    IsInfeasible C₂ ρ := by
  rw [isInfeasible_iff_forall_not_satisfies hbox] at hinf ⊢
  intro x hx hsat₂
  have hxG : x ∈ boundBox ℓG uG :=
    boundBox_anti hℓ hu (mem_boundBox_iff.mpr (NodeState.mem_localBox_iff.mp hx))
  exact hinf x hx (hdom x hxG hsat₂)

/-! ### Definition 1: Coefficient Tightening (`def:CoefTight`, `eq:ct`) -/

/-- Maximum slack `b̃ = C.rhs - (minAct C (NodeState.ofBounds ℓG uG)).toReal` used in coefficient
tightening (`preliminaries.tex:223`). -/
noncomputable def coefTightSlack {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) : ℝ :=
  C.rhs - (minAct C (NodeState.ofBounds ℓG uG)).toReal

lemma coefTightSlack_def {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) :
    coefTightSlack ℓG uG C = C.rhs - (minAct C (NodeState.ofBounds ℓG uG)).toReal := by rfl

/-- Definition 1 (`def:CoefTight`, `eq:ct`): coefficient tightening of `C` on integer-variable
subset `J : Finset n` with positive coefficients under global bounds `(ℓG, uG)`. -/
noncomputable def coefTight {n : Type*} [Fintype n] (J : Finset n) (ℓG uG : n → EReal)
    (C : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦
    @ite ℝ (j ∈ J) (Classical.propDecidable (j ∈ J))
      (min (C.a j) (coefTightSlack ℓG uG C)) (C.a j)
  rhs := C.rhs -
    ∑ j ∈ J, max 0 (C.a j - coefTightSlack ℓG uG C) * (ℓG j).toReal

@[simp]
lemma coefTight_a_of_mem {n : Type*} [Fintype n] {J : Finset n} (ℓG uG : n → EReal)
    (C : LinearConstraint n) {j : n} (hj : j ∈ J) :
    (coefTight J ℓG uG C).a j = min (C.a j) (coefTightSlack ℓG uG C) := by
  simp [coefTight, hj]

@[simp]
lemma coefTight_a_of_notMem {n : Type*} [Fintype n] {J : Finset n} (ℓG uG : n → EReal)
    (C : LinearConstraint n) {j : n} (hj : j ∉ J) :
    (coefTight J ℓG uG C).a j = C.a j := by
  simp [coefTight, hj]

@[simp]
lemma coefTight_rhs {n : Type*} [Fintype n] (J : Finset n) (ℓG uG : n → EReal)
    (C : LinearConstraint n) :
    (coefTight J ℓG uG C).rhs =
      C.rhs - ∑ j ∈ J, max 0 (C.a j - coefTightSlack ℓG uG C) * (ℓG j).toReal := by
  rfl

/-- Pure-binary specialization of `coefTight` on `[0, 1]^n` for nonnegative constraints
(`minAct = 0`, `ℓG = 0`, so `a'_j = min (a_j) b` and `rhs' = b`). -/
def coefTightBin {n : Type*} (C : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦ min (C.a j) C.rhs
  rhs := C.rhs

@[simp] lemma coefTightBin_a {n : Type*} (C : LinearConstraint n) (j : n) :
    (coefTightBin C).a j = min (C.a j) C.rhs := by rfl

@[simp] lemma coefTightBin_rhs {n : Type*} (C : LinearConstraint n) :
    (coefTightBin C).rhs = C.rhs := by rfl

/-- When `ℓG = 0`, `uG = 1`, and `0 ≤ C.a j` for all `j`, `coefTight Finset.univ 0 1 C` coincides
with `coefTightBin C`. -/
theorem coefTight_univ_zero_one_eq_coefTightBin {n : Type*} [Fintype n] {C : LinearConstraint n}
    (ha : ∀ j, 0 ≤ C.a j) :
    coefTight Finset.univ (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C = coefTightBin C := by
  have hmin : minAct C (NodeState.ofBounds (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))) = 0 := by
    rw [minAct_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_lt_of_le (ha j) with h0 | hpos
    · simp [← h0]
    · rw [NodeState.ofBounds_ℓ, NodeState.ofBounds_u, termMinAct_of_pos hpos (by norm_num)]
      simp
  have hslack : coefTightSlack (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C = C.rhs := by
    simp [coefTightSlack, hmin]
  ext j
  · simp [coefTight, hslack]
  · simp [coefTight]

private lemma min_add_max_sub (a b : ℝ) : min a b + max 0 (a - b) = a := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · push Not at h
    rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring

/-- Coefficient tightening always dominates `C` on the continuous global box `boundBox ℓG uG`
whenever `ℓG j` is finite on `J`. -/
theorem dominates_coefTight {n : Type*} [Fintype n] (J : Finset n) {ℓG uG : n → EReal}
    (C : LinearConstraint n) (hℓ_nt : ∀ j ∈ J, ℓG j ≠ ⊤) (hℓ_nb : ∀ j ∈ J, ℓG j ≠ ⊥) :
    Dominates ℓG uG (coefTight J ℓG uG C) C := by
  classical
  intro x hx hsat
  rw [LinearConstraint.satisfies_iff] at hsat ⊢
  let bT := coefTightSlack ℓG uG C
  have hterm : ∀ j ∈ J,
      min (C.a j) bT * x j + max 0 (C.a j - bT) * (ℓG j).toReal ≤ C.a j * x j := by
    intro j hj
    have hxj := (mem_boundBox_iff.mp hx) j
    have hlG : ℓG j = ((ℓG j).toReal : EReal) := (EReal.coe_toReal (hℓ_nt j hj) (hℓ_nb j hj)).symm
    have hge : (ℓG j).toReal ≤ x j := EReal.coe_le_coe_iff.mp (hlG ▸ hxj.1)
    have hnonneg : 0 ≤ max 0 (C.a j - bT) * (x j - (ℓG j).toReal) :=
      mul_nonneg (le_max_left 0 _) (sub_nonneg.mpr hge)
    have hid := min_add_max_sub (C.a j) bT
    calc
      min (C.a j) bT * x j + max 0 (C.a j - bT) * (ℓG j).toReal
        = (min (C.a j) bT + max 0 (C.a j - bT)) * x j -
            max 0 (C.a j - bT) * (x j - (ℓG j).toReal) := by ring
      _ = C.a j * x j - max 0 (C.a j - bT) * (x j - (ℓG j).toReal) := by rw [hid]
      _ ≤ C.a j * x j := by linarith
  have hdot_ct : (coefTight J ℓG uG C).a ⬝ᵥ x =
      (∑ j ∈ J, min (C.a j) bT * x j) + ∑ j ∈ Finset.univ \ J, C.a j * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [bT, hj]
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_sdiff.mp hj |>.2]
  have hdot_c : C.a ⬝ᵥ x = (∑ j ∈ J, C.a j * x j) + ∑ j ∈ Finset.univ \ J, C.a j * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum_le
  rw [coefTight_rhs, hdot_ct] at hsat
  linarith

/-- Mixed-integer validity of Definition 1 (`def:CoefTight`, `eq:ct`): if `minAct C` on `(ℓG, uG)`
is not `⊥`, `0 < C.a j` and `ℓG j` is an integer for every `j ∈ J`, and
`0 ≤ coefTightSlack ℓG uG C`, then every `x ∈ boundBox ℓG uG` integer-valued on `J` and satisfying
`C` also satisfies `coefTight J ℓG uG C` (note `x ∈ boundBox ℓG uG` automatically ensures
`minAct C (NodeState.ofBounds ℓG uG) < ⊤`). -/
theorem coefTight_satisfies {n : Type*} [Fintype n] {J : Finset n} {ℓG uG : n → EReal}
    {C : LinearConstraint n} (hbox : IsExtendedBox ℓG uG)
    (hmin_nb : minAct C (NodeState.ofBounds ℓG uG) ≠ ⊥)
    (haJ : ∀ j ∈ J, 0 < C.a j)
    (hℓInt : ∀ j ∈ J, ∃ z : ℤ, ((z : ℝ) : EReal) = ℓG j)
    (hbT : 0 ≤ coefTightSlack ℓG uG C)
    {x : n → ℝ} (hx : x ∈ boundBox ℓG uG)
    (hxInt : ∀ j ∈ J, ∃ z : ℤ, (z : ℝ) = x j) (hsat : C.Satisfies x) :
    (coefTight J ℓG uG C).Satisfies x := by
  classical
  let bT := coefTightSlack ℓG uG C
  let ρG := NodeState.ofBounds ℓG uG
  have hdot_ct : (coefTight J ℓG uG C).a ⬝ᵥ x +
      ∑ j ∈ J, max 0 (C.a j - bT) * (ℓG j).toReal =
      (∑ j ∈ J, (min (C.a j) bT * (x j - (ℓG j).toReal) + C.a j * (ℓG j).toReal)) +
        ∑ j ∈ Finset.univ \ J, C.a j * x j := by
    have h1 : (coefTight J ℓG uG C).a ⬝ᵥ x =
        (∑ j ∈ J, min (C.a j) bT * x j) + ∑ j ∈ Finset.univ \ J, C.a j * x j := by
      rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [bT, hj]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_sdiff.mp hj |>.2]
    rw [h1, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hid := min_add_max_sub (C.a j) bT
    calc
      min (C.a j) bT * x j + max 0 (C.a j - bT) * (ℓG j).toReal
        = min (C.a j) bT * (x j - (ℓG j).toReal) +
            (min (C.a j) bT + max 0 (C.a j - bT)) * (ℓG j).toReal := by ring
      _ = min (C.a j) bT * (x j - (ℓG j).toReal) + C.a j * (ℓG j).toReal := by rw [hid]
  have hJ_ge : ∀ j ∈ J, (ℓG j).toReal ≤ x j := by
    intro j hj
    rcases hℓInt j hj with ⟨z, hz⟩
    have hxj := (mem_boundBox_iff.mp hx) j
    rw [← hz] at hxj ⊢
    rw [EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.mp hxj.1
  have hK_min : ∀ k ∈ Finset.univ \ J, termMinAct (C.a k) (ℓG k) (uG k) ≠ ⊤ ∧
      termMinAct (C.a k) (ℓG k) (uG k) ≠ ⊥ ∧
      (termMinAct (C.a k) (ℓG k) (uG k)).toReal ≤ C.a k * x k := by
    intro k _
    have hxk : x k ∈ extendedScalarInterval (ℓG k) (uG k) :=
      mem_extendedScalarInterval_iff.mpr ((mem_boundBox_iff.mp hx) k)
    have hle_k : termMinAct (C.a k) (ℓG k) (uG k) ≤ ((C.a k * x k : ℝ) : EReal) :=
      termMinAct_le_coe_mul (C.a k) hxk
    have hnt_k : termMinAct (C.a k) (ℓG k) (uG k) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_k
    have hnb_k : termMinAct (C.a k) (ℓG k) (uG k) ≠ ⊥ := by
      intro hbot_k
      apply hmin_nb
      rw [minAct_def]
      have hall_nt : ∀ i ∈ (Finset.univ : Finset n), termMinAct (C.a i) (ℓG i) (uG i) ≠ ⊤ :=
        fun i _ ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _)
          (termMinAct_le_coe_mul (C.a i)
            (mem_extendedScalarInterval_iff.mpr ((mem_boundBox_iff.mp hx) i)))
      have hrest_nt : ∑ i ∈ Finset.univ.erase k, termMinAct (C.a i) (ℓG i) (uG i) ≠ ⊤ :=
        sum_ereal_ne_top _ fun i _ ↦ hall_nt i (Finset.mem_univ i)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [NodeState.ofBounds_ℓ, NodeState.ofBounds_u, hbot_k, EReal.bot_add]
    exact ⟨hnt_k, hnb_k, by
      have hcoe := (EReal.coe_toReal hnt_k hnb_k).symm
      exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle_k)⟩
  have hmin_split : (minAct C ρG).toReal =
      (∑ j ∈ J, C.a j * (ℓG j).toReal) +
        ∑ k ∈ Finset.univ \ J, (termMinAct (C.a k) (ℓG k) (uG k)).toReal := by
    have hsumE : minAct C ρG =
        (((∑ j ∈ J, C.a j * (ℓG j).toReal) +
          ∑ k ∈ Finset.univ \ J, (termMinAct (C.a k) (ℓG k) (uG k)).toReal : ℝ) : EReal) := by
      rw [minAct_def, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm, EReal.coe_add]
      congr 1
      · rw [ereal_coe_finset_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases isExtendedBox_iff.mp hbox j with ⟨hlu, _, _⟩
        rcases hℓInt j hj with ⟨z, hz⟩
        rw [NodeState.ofBounds_ℓ, NodeState.ofBounds_u, termMinAct_of_pos (haJ j hj) hlu, ← hz,
          EReal.toReal_coe, EReal.coe_mul]
      · rw [ereal_coe_finset_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [NodeState.ofBounds_ℓ, NodeState.ofBounds_u]
        exact (EReal.coe_toReal (hK_min k hk).1 (hK_min k hk).2.1).symm
    rw [hsumE, EReal.toReal_coe]
  rw [LinearConstraint.satisfies_iff, coefTight_rhs]
  suffices hgoal : C.rhs ≤ (coefTight J ℓG uG C).a ⬝ᵥ x +
      ∑ j ∈ J, max 0 (C.a j - bT) * (ℓG j).toReal by linarith
  rw [hdot_ct, Finset.sum_add_distrib]
  by_cases hex : ∃ j ∈ J, bT < C.a j ∧ (ℓG j).toReal < x j
  · rcases hex with ⟨j₀, hj₀, hbt_lt, hstrict⟩
    rcases hℓInt j₀ hj₀ with ⟨zℓ, hzℓ⟩
    rcases hxInt j₀ hj₀ with ⟨zx, hzx⟩
    have hzℓR : (ℓG j₀).toReal = (zℓ : ℝ) := by rw [← hzℓ, EReal.toReal_coe]
    have hgap1 : 1 ≤ x j₀ - (ℓG j₀).toReal := by
      rw [hzℓR, ← hzx] at hstrict ⊢
      have hltZ : zℓ < zx := Int.cast_lt.mp hstrict
      have hleZ : zℓ + 1 ≤ zx := Int.add_one_le_iff.mpr hltZ
      have hleR : (zℓ : ℝ) + 1 ≤ (zx : ℝ) := by exact_mod_cast hleZ
      linarith
    have hj₀_term : bT ≤ min (C.a j₀) bT * (x j₀ - (ℓG j₀).toReal) := by
      rw [min_eq_right (le_of_lt hbt_lt)]
      nlinarith [hbT]
    have hall_nn : ∀ j ∈ J, 0 ≤ min (C.a j) bT * (x j - (ℓG j).toReal) := fun j hj ↦
      mul_nonneg (le_min (le_of_lt (haJ j hj)) hbT) (sub_nonneg.mpr (hJ_ge j hj))
    have hJ_sum : bT ≤ ∑ j ∈ J, min (C.a j) bT * (x j - (ℓG j).toReal) :=
      le_trans hj₀_term (Finset.single_le_sum hall_nn hj₀)
    have hK_sum : ∑ k ∈ Finset.univ \ J, (termMinAct (C.a k) (ℓG k) (uG k)).toReal ≤
        ∑ k ∈ Finset.univ \ J, C.a k * x k :=
      Finset.sum_le_sum fun k hk ↦ (hK_min k hk).2.2
    have hb_eq : C.rhs = bT + (minAct C ρG).toReal := by simp [bT, ρG, coefTightSlack]
    linarith [hmin_split]
  · push Not at hex
    have heq_sum : ∑ j ∈ J, min (C.a j) bT * (x j - (ℓG j).toReal) =
        ∑ j ∈ J, C.a j * (x j - (ℓG j).toReal) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hle : C.a j ≤ bT
      · rw [min_eq_left hle]
      · push Not at hle
        have hxeq : x j = (ℓG j).toReal := le_antisymm (hex j hj hle) (hJ_ge j hj)
        simp [hxeq]
    rw [heq_sum]
    have hrearr : (∑ j ∈ J, C.a j * (x j - (ℓG j).toReal) + ∑ j ∈ J, C.a j * (ℓG j).toReal) +
        ∑ j ∈ Finset.univ \ J, C.a j * x j = C.a ⬝ᵥ x := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ j ∈ J, (C.a j * (x j - (ℓG j).toReal) + C.a j * (ℓG j).toReal) =
          ∑ j ∈ J, C.a j * x j := Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, add_comm, Finset.sum_sdiff (Finset.subset_univ J), ← dotProduct]
    linarith [LinearConstraint.satisfies_iff.mp hsat, hrearr]

/-- Validity of `coefTightBin` on pure binary solutions `{0, 1}^n` when `0 ≤ C.rhs` and
`0 ≤ C.a j`. -/
theorem coefTightBin_satisfies_of_isBinaryVec {n : Type*} [Fintype n] {C : LinearConstraint n}
    (ha : ∀ j, 0 ≤ C.a j) (hb : 0 ≤ C.rhs) {x : n → ℝ} (hx : IsBinaryVec x)
    (hsat : C.Satisfies x) :
    (coefTightBin C).Satisfies x := by
  rw [LinearConstraint.satisfies_iff, coefTightBin_rhs, dotProduct]
  by_cases hex : ∃ j, C.rhs ≤ C.a j ∧ x j = 1
  · rcases hex with ⟨j₀, hj₀, hxj₀⟩
    have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ (coefTightBin C).a j * x j := by
      intro j _
      have h01 := (isUnitIntervalVec_iff.mp hx.isUnitIntervalVec) j
      exact mul_nonneg (le_min (ha j) hb) h01.1
    have hj₀_val : C.rhs ≤ (coefTightBin C).a j₀ * x j₀ := by
      simp [coefTightBin, min_eq_right hj₀, hxj₀]
    exact le_trans hj₀_val (Finset.single_le_sum hnn (Finset.mem_univ j₀))
  · push Not at hex
    have heq : ∑ j, (coefTightBin C).a j * x j = C.a ⬝ᵥ x := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hx j with hx0 | hx1
      · simp [hx0]
      · have hlt : C.a j < C.rhs := by
          by_contra hge
          exact hex j (not_lt.mp hge) hx1
        simp [coefTightBin, min_eq_left (le_of_lt hlt)]
    rw [heq]
    exact LinearConstraint.satisfies_iff.mp hsat

/-! ### Definition 2: Chvátal–Gomory Cut (`def:cg`, `eq:cg`) -/

/-- Definition 2 (`def:cg`, `eq:cg`): Chvátal–Gomory cut `∑ j ∈ J, ⌈a_j⌉ x_j ≥ ⌈b⌉` of `C`. -/
noncomputable def cgCut {n : Type*} (J : Finset n) (C : LinearConstraint n) :
    LinearConstraint n where
  a := fun j ↦ @ite ℝ (j ∈ J) (Classical.propDecidable (j ∈ J)) (⌈C.a j⌉ : ℝ) 0
  rhs := (⌈C.rhs⌉ : ℝ)

@[simp] lemma cgCut_a_of_mem {n : Type*} {J : Finset n} (C : LinearConstraint n) {j : n}
    (hj : j ∈ J) : (cgCut J C).a j = (⌈C.a j⌉ : ℝ) := by simp [cgCut, hj]

@[simp] lemma cgCut_a_of_notMem {n : Type*} {J : Finset n} (C : LinearConstraint n) {j : n}
    (hj : j ∉ J) : (cgCut J C).a j = 0 := by simp [cgCut, hj]

@[simp] lemma cgCut_rhs {n : Type*} (J : Finset n) (C : LinearConstraint n) :
    (cgCut J C).rhs = (⌈C.rhs⌉ : ℝ) := by rfl

/-- Validity of the Chvátal–Gomory cut (`preliminaries.tex:237-241`) on nonnegative integer points
for constraints supported on `J`. -/
theorem cgCut_satisfies {n : Type*} [Fintype n] {J : Finset n} {C : LinearConstraint n}
    (hsupp : ∀ j ∉ J, C.a j = 0) {x : n → ℝ} (hx0 : ∀ j ∈ J, 0 ≤ x j)
    (hxInt : ∀ j ∈ J, ∃ z : ℤ, (z : ℝ) = x j) (hsat : C.Satisfies x) :
    (cgCut J C).Satisfies x := by
  classical
  rw [LinearConstraint.satisfies_iff, cgCut_rhs]
  have hdot_cg : (cgCut J C).a ⬝ᵥ x = ∑ j ∈ J, (⌈C.a j⌉ : ℝ) * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    have h0 : ∑ j ∈ Finset.univ \ J, (cgCut J C).a j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hdot_c : C.a ⬝ᵥ x = ∑ j ∈ J, C.a j * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    have h0 : ∑ j ∈ Finset.univ \ J, C.a j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hsupp j (Finset.mem_sdiff.mp hj).2]
    rw [h0, add_zero]
  have hrelax : C.rhs ≤ ∑ j ∈ J, (⌈C.a j⌉ : ℝ) * x j := by
    have hle : ∑ j ∈ J, C.a j * x j ≤ ∑ j ∈ J, (⌈C.a j⌉ : ℝ) * x j :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (Int.le_ceil (C.a j)) (hx0 j hj)
    linarith [LinearConstraint.satisfies_iff.mp hsat, hdot_c]
  let Z : ℤ := ∑ j ∈ J.attach, ⌈C.a j.1⌉ * (hxInt j.1 j.2).choose
  have hZ : (Z : ℝ) = ∑ j ∈ J, (⌈C.a j⌉ : ℝ) * x j := by
    rw [Int.cast_sum, ← Finset.sum_attach J (fun j ↦ (⌈C.a j⌉ : ℝ) * x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj := (hxInt j.1 j.2).choose_spec
    simp [Int.cast_mul, hxj]
  rw [hdot_cg, ← hZ]
  rw [← hZ] at hrelax
  exact_mod_cast Int.ceil_le.mpr hrelax

/-! ### Definition 3: Mixed-Integer Rounding Cut (`def:MIRcut`, `eq:mir`) -/

/-- Definition 3 (`def:MIRcut`, `eq:mir`): Mixed-Integer Rounding (MIR) cut of `C` with integer
variable set `I : Set n`. -/
noncomputable def mirCut {n : Type*} (I : Set n) (C : LinearConstraint n) : LinearConstraint n where
  a := mirMixedCoeff I C.rhs C.a
  rhs := (⌈C.rhs⌉ : ℝ)

@[simp] lemma mirCut_a {n : Type*} (I : Set n) (C : LinearConstraint n) (j : n) :
    (mirCut I C).a j = mirMixedCoeff I C.rhs C.a j := by rfl

@[simp] lemma mirCut_rhs {n : Type*} (I : Set n) (C : LinearConstraint n) :
    (mirCut I C).rhs = (⌈C.rhs⌉ : ℝ) := by rfl

/-- Disjoint `(J, K)` presentation of the MIR cut matching `eq:mir`
(`preliminaries.tex:250-251`). -/
noncomputable def mirCutSplit {n : Type*} (J K : Finset n) (C : LinearConstraint n) :
    LinearConstraint n where
  a := fun j ↦
    @ite ℝ (j ∈ J) (Classical.propDecidable (j ∈ J)) (mirCoeff C.rhs (C.a j))
      (@ite ℝ (j ∈ K ∧ 0 < C.a j) (Classical.propDecidable _) (C.a j / Int.fract C.rhs) 0)
  rhs := (⌈C.rhs⌉ : ℝ)

@[simp] lemma mirCutSplit_rhs {n : Type*} (J K : Finset n) (C : LinearConstraint n) :
    (mirCutSplit J K C).rhs = (⌈C.rhs⌉ : ℝ) := by rfl

/-- Validity of `mirCut` over nonnegative mixed-integer points whenever `0 < Int.fract C.rhs`
(Marchand–Wolsey 2001). -/
theorem mirCut_satisfies {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    (hb : 0 < Int.fract C.rhs) {x : n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hxI : x ∈ mixedIntPoints I)
    (hsat : C.Satisfies x) :
    (mirCut I C).Satisfies x := by
  rw [LinearConstraint.satisfies_iff, mirCut_rhs, dotProduct]
  have hax : C.rhs ≤ ∑ j, C.a j * x j := by
    rw [← dotProduct]
    exact LinearConstraint.satisfies_iff.mp hsat
  exact ceil_le_sum_mirMixedCoeff_mul hb hx0 hxI hax

/-- Validity of `mirCutSplit J K C` (`eq:mir`) when `Disjoint J K`, `C` is supported on `J ∪ K`,
and `0 < Int.fract C.rhs`. -/
theorem mirCutSplit_satisfies {n : Type*} [Fintype n] {J K : Finset n} (hJK : Disjoint J K)
    {C : LinearConstraint n} (hsupp : ∀ j, j ∉ J → j ∉ K → C.a j = 0)
    (hb : 0 < Int.fract C.rhs) {x : n → ℝ} (hxJ0 : ∀ j ∈ J, 0 ≤ x j) (hxK0 : ∀ j ∈ K, 0 ≤ x j)
    (hxJInt : ∀ j ∈ J, ∃ z : ℤ, (z : ℝ) = x j) (hsat : C.Satisfies x) :
    (mirCutSplit J K C).Satisfies x := by
  classical
  have hax : C.rhs ≤ ∑ j ∈ J ∪ K, C.a j * x j := by
    have hdot : C.a ⬝ᵥ x = ∑ j ∈ J ∪ K, C.a j * x j := by
      rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ (J ∪ K)), add_comm]
      have h0 : ∑ j ∈ Finset.univ \ (J ∪ K), C.a j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot := (Finset.mem_sdiff.mp hj).2
        rw [Finset.mem_union, not_or] at hnot
        simp [hsupp j hnot.1 hnot.2]
      rw [h0, add_zero]
    linarith [LinearConstraint.satisfies_iff.mp hsat]
  have hmir := ceil_le_mir_split_sum hJK hb hxJ0 hxK0 hxJInt hax
  rw [LinearConstraint.satisfies_iff]
  have hdot_eq : (mirCutSplit J K C).a ⬝ᵥ x =
      (∑ j ∈ K.filter (fun j ↦ 0 < C.a j), (C.a j / Int.fract C.rhs) * x j) +
        ∑ j ∈ J, mirCoeff C.rhs (C.a j) * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ (J ∪ K)), add_comm]
    have h0 : ∑ j ∈ Finset.univ \ (J ∪ K), (mirCutSplit J K C).a j * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot := (Finset.mem_sdiff.mp hj).2
      rw [Finset.mem_union, not_or] at hnot
      simp [mirCutSplit, hnot.1, hnot.2]
    rw [h0, add_zero, Finset.sum_union hJK, add_comm]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not K (fun j ↦ 0 < C.a j)]
      have hK0 : ∑ j ∈ K.filter (fun j ↦ ¬ 0 < C.a j), (mirCutSplit J K C).a j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases Finset.mem_filter.mp hj with ⟨hjK, hnpos⟩
        have hjJ : j ∉ J := Finset.disjoint_right.mp hJK hjK
        simp [mirCutSplit, hjJ, hjK, hnpos]
      rw [hK0, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_filter.mp hj with ⟨hjK, hpos⟩
      have hjJ : j ∉ J := Finset.disjoint_right.mp hJK hjK
      simp [mirCutSplit, hjJ, hjK, hpos]
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [mirCutSplit, hj]
  rw [mirCutSplit_rhs, hdot_eq]
  exact hmir

/-! ### Section 2.4: Weakening and Complementation (`preliminaries.tex:269-293`) -/

/-- Single-variable weakening (`preliminaries.tex:277`): eliminates `s` from `C` using global
bounds `(ℓG s, uG s)`. -/
noncomputable def weaken {n : Type*} (ℓG uG : n → EReal) (C : LinearConstraint n) (s : n) :
    LinearConstraint n where
  a := fun j ↦ @ite ℝ (j = s) (Classical.propDecidable (j = s)) 0 (C.a j)
  rhs := C.rhs - (termMaxAct (C.a s) (ℓG s) (uG s)).toReal

/-- Simultaneous weakening of all variables in `S : Finset n`. -/
noncomputable def weakenSet {n : Type*} (S : Finset n) (ℓG uG : n → EReal)
    (C : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦ @ite ℝ (j ∈ S) (Classical.propDecidable (j ∈ S)) 0 (C.a j)
  rhs := C.rhs - ∑ s ∈ S, (termMaxAct (C.a s) (ℓG s) (uG s)).toReal

@[simp] lemma weaken_a_self {n : Type*} (ℓG uG : n → EReal) (C : LinearConstraint n) (s : n) :
    (weaken ℓG uG C s).a s = 0 := by simp [weaken]

@[simp] lemma weaken_a_of_ne {n : Type*} (ℓG uG : n → EReal) (C : LinearConstraint n) {j s : n}
    (h : j ≠ s) : (weaken ℓG uG C s).a j = C.a j := by simp [weaken, h]

@[simp] lemma weaken_rhs {n : Type*} (ℓG uG : n → EReal) (C : LinearConstraint n) (s : n) :
    (weaken ℓG uG C s).rhs = C.rhs - (termMaxAct (C.a s) (ℓG s) (uG s)).toReal := by rfl

@[simp] lemma weakenSet_a_of_mem {n : Type*} {S : Finset n} (ℓG uG : n → EReal)
    (C : LinearConstraint n) {j : n} (hj : j ∈ S) : (weakenSet S ℓG uG C).a j = 0 := by
  simp [weakenSet, hj]

@[simp] lemma weakenSet_a_of_notMem {n : Type*} {S : Finset n} (ℓG uG : n → EReal)
    (C : LinearConstraint n) {j : n} (hj : j ∉ S) : (weakenSet S ℓG uG C).a j = C.a j := by
  simp [weakenSet, hj]

@[simp] lemma weakenSet_rhs {n : Type*} (S : Finset n) (ℓG uG : n → EReal)
    (C : LinearConstraint n) :
    (weakenSet S ℓG uG C).rhs = C.rhs - ∑ s ∈ S, (termMaxAct (C.a s) (ℓG s) (uG s)).toReal := by
  rfl

/-- Validity of `weakenSet` on `boundBox ℓG uG` (`preliminaries.tex:272-278`): `C` dominates
`weakenSet S ℓG uG C` whenever `termMaxAct (C.a s) (ℓG s) (uG s) < ⊤` on `S`. -/
theorem dominates_weakenSet {n : Type*} [Fintype n] (S : Finset n) {ℓG uG : n → EReal}
    (hbox : IsExtendedBox ℓG uG) (C : LinearConstraint n)
    (hfin : ∀ s ∈ S, termMaxAct (C.a s) (ℓG s) (uG s) < ⊤) :
    Dominates ℓG uG C (weakenSet S ℓG uG C) := by
  classical
  intro x hx hsat
  rw [LinearConstraint.satisfies_iff] at hsat ⊢
  have hS_le : ∑ s ∈ S, C.a s * x s ≤ ∑ s ∈ S, (termMaxAct (C.a s) (ℓG s) (uG s)).toReal := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rcases isExtendedBox_iff.mp hbox s with ⟨hlu, hl, hu⟩
    have hnb := termMaxAct_ne_bot (C.a s) hlu hl hu
    have hle := coe_mul_le_termMaxAct (C.a s)
      (mem_extendedScalarInterval_iff.mpr ((mem_boundBox_iff.mp hx) s))
    have hcoe := (EReal.coe_toReal (ne_of_lt (hfin s hs)) hnb).symm
    exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle)
  have hdot_w : (weakenSet S ℓG uG C).a ⬝ᵥ x = ∑ j ∈ Finset.univ \ S, C.a j * x j := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have h0 : ∑ s ∈ S, (weakenSet S ℓG uG C).a s * x s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [hs]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  have hdot_c : C.a ⬝ᵥ x = ∑ j ∈ Finset.univ \ S, C.a j * x j + ∑ s ∈ S, C.a s * x s := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ S)]
  rw [weakenSet_rhs, hdot_w]
  linarith

/-- Single-variable weakening validity on `boundBox ℓG uG`. -/
theorem weaken_satisfies {n : Type*} [Fintype n] {ℓG uG : n → EReal} (hbox : IsExtendedBox ℓG uG)
    {C : LinearConstraint n} {s : n} (hfin : termMaxAct (C.a s) (ℓG s) (uG s) < ⊤)
    {x : n → ℝ} (hx : x ∈ boundBox ℓG uG) (hsat : C.Satisfies x) :
    (weaken ℓG uG C s).Satisfies x := by
  have heq : weaken ℓG uG C s = weakenSet {s} ℓG uG C := by
    ext j
    · by_cases hjs : j = s <;> simp [weaken, weakenSet, hjs]
    · simp [weaken, weakenSet]
  rw [heq]
  exact dominates_weakenSet {s} hbox C (by simpa using hfin) x hx hsat

/-- Propagation invariance under weakening a relaxable variable (`preliminaries.tex:283-284`): if
`s ≠ r`, `IsRelaxable C ℓG uG ρ s`, and `resMaxAct C ρ r < ⊤`, then weakening `s` leaves
`propBound · ρ r` unchanged. -/
theorem propBound_weaken_of_isRelaxable {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {C : LinearConstraint n} {ρ : NodeState n} {s r : n} (hsr : s ≠ r)
    (hbox : IsExtendedBox ρ.ℓ ρ.u) (hℓ : ℓG s ≤ ρ.ℓ s) (hu : ρ.u s ≤ uG s)
    (hrel : IsRelaxable C ℓG uG ρ s) (hres : resMaxAct C ρ r < ⊤) :
    propBound (weaken ℓG uG C s) ρ r = propBound C ρ r := by
  classical
  rcases isExtendedBox_iff.mp hbox s with ⟨hlus, hls, hus⟩
  have hteq : termMaxAct (C.a s) (ρ.ℓ s) (ρ.u s) = termMaxAct (C.a s) (ℓG s) (uG s) :=
    (isRelaxable_iff_termMaxAct_eq hℓ hlus hu hls hus).mp hrel
  have hnb : ∀ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases isExtendedBox_iff.mp hbox j with ⟨hluj, hlj, huj⟩
    exact termMaxAct_ne_bot (C.a j) hluj hlj huj
  have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
  let Rest : EReal := ∑ j ∈ (Finset.univ.erase r).erase s, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)
  have hres_split : resMaxAct C ρ r = termMaxAct (C.a s) (ρ.ℓ s) (ρ.u s) + Rest := by
    rw [resMaxAct_def]
    convert (Finset.add_sum_erase (Finset.univ.erase r)
      (fun j ↦ termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)) hs_mem).symm
  have hres_w : resMaxAct (weaken ℓG uG C s) ρ r = Rest := by
    rw [resMaxAct_def]
    have hdec : @Finset.erase n (Classical.decEq n) Finset.univ r = Finset.univ.erase r := by
      ext j; simp
    rw [hdec, ← Finset.add_sum_erase (Finset.univ.erase r) _ hs_mem]
    simp only [weaken_a_self, termMaxAct_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [weaken_a_of_ne ℓG uG C (Finset.ne_of_mem_erase hj)]
  have hRest_nb : Rest ≠ ⊥ :=
    sum_ereal_ne_bot _ fun j hj ↦ hnb j (Finset.mem_of_mem_erase hj)
  have hts_nb : termMaxAct (C.a s) (ρ.ℓ s) (ρ.u s) ≠ ⊥ := hnb s hs_mem
  have hts_nt : termMaxAct (C.a s) (ρ.ℓ s) (ρ.u s) ≠ ⊤ := by
    intro ht
    apply ne_of_lt hres
    rw [hres_split, ht, EReal.top_add_of_ne_bot hRest_nb]
  have hRest_nt : Rest ≠ ⊤ := by
    intro ht
    apply ne_of_lt hres
    rw [hres_split, ht, EReal.add_top_of_ne_bot hts_nb]
  lift (termMaxAct (C.a s) (ρ.ℓ s) (ρ.u s)) to ℝ using ⟨hts_nt, hts_nb⟩ with ts hts
  lift Rest to ℝ using ⟨hRest_nt, hRest_nb⟩ with restR hrestR
  have hres_coe : resMaxAct C ρ r = ((ts + restR : ℝ) : EReal) := by
    rw [hres_split, ← EReal.coe_add]
  rw [propBound_def, propBound_def, weaken_rhs, weaken_a_of_ne ℓG uG C (Ne.symm hsr),
    hres_w, ← hteq, hres_coe]
  simp only [EReal.toReal_coe]
  ring

/-- Variable-complemented point `x̄_j = uG_j - x_j` for `j ∈ P` (`x̄_j = x_j` for `j ∉ P`). -/
noncomputable def complementVec {n : Type*} (P : Finset n) (uG : n → ℝ) (x : n → ℝ)
    (j : n) : ℝ :=
  @ite ℝ (j ∈ P) (Classical.propDecidable (j ∈ P)) (uG j - x j) (x j)

/-- Simultaneous complementation (`preliminaries.tex:292`) of variables `P : Finset n` relative to
finite upper bounds `uG : n → ℝ`. -/
noncomputable def complementSet {n : Type*} (P : Finset n) (uG : n → ℝ)
    (C : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦ @ite ℝ (j ∈ P) (Classical.propDecidable (j ∈ P)) (-C.a j) (C.a j)
  rhs := C.rhs - ∑ j ∈ P, C.a j * uG j

/-- Single-variable complementation `complement(C, s)` (`preliminaries.tex:292`). -/
noncomputable def complement {n : Type*} (uG : n → ℝ) (C : LinearConstraint n)
    (s : n) : LinearConstraint n :=
  complementSet {s} uG C

lemma complement_def {n : Type*} (uG : n → ℝ) (C : LinearConstraint n) (s : n) :
    complement uG C s = complementSet {s} uG C := by rfl

@[simp] lemma complementVec_of_mem {n : Type*} {P : Finset n} (uG x : n → ℝ) {j : n}
    (hj : j ∈ P) : complementVec P uG x j = uG j - x j := by simp [complementVec, hj]

@[simp] lemma complementVec_of_notMem {n : Type*} {P : Finset n} (uG x : n → ℝ) {j : n}
    (hj : j ∉ P) : complementVec P uG x j = x j := by simp [complementVec, hj]

@[simp] lemma complementVec_involutive {n : Type*} (P : Finset n) (uG x : n → ℝ) :
    complementVec P uG (complementVec P uG x) = x := by
  ext j
  by_cases hj : j ∈ P <;> simp [hj]

@[simp] lemma complementSet_a_of_mem {n : Type*} {P : Finset n} (uG : n → ℝ)
    (C : LinearConstraint n) {j : n} (hj : j ∈ P) :
    (complementSet P uG C).a j = -C.a j := by simp [complementSet, hj]

@[simp] lemma complementSet_a_of_notMem {n : Type*} {P : Finset n} (uG : n → ℝ)
    (C : LinearConstraint n) {j : n} (hj : j ∉ P) :
    (complementSet P uG C).a j = C.a j := by simp [complementSet, hj]

@[simp] lemma complementSet_rhs {n : Type*} (P : Finset n) (uG : n → ℝ)
    (C : LinearConstraint n) :
    (complementSet P uG C).rhs = C.rhs - ∑ j ∈ P, C.a j * uG j := by rfl

/-- Involutivity of `complementSet`: complementing `P` twice returns the exact original
constraint `C`. -/
@[simp]
theorem complementSet_involutive {n : Type*} (P : Finset n) (uG : n → ℝ)
    (C : LinearConstraint n) :
    complementSet P uG (complementSet P uG C) = C := by
  ext j
  · by_cases hj : j ∈ P <;> simp [complementSet, hj]
  · simp only [complementSet]
    have hsum :
        ∑ j ∈ P, @ite ℝ (j ∈ P) (Classical.propDecidable (j ∈ P)) (-C.a j) (C.a j) * uG j =
          -∑ j ∈ P, C.a j * uG j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [hj]
    linarith

/-- Lossless algebraic equivalence of complementation (`preliminaries.tex:288-293`):
`(complementSet P uG C).Satisfies (complementVec P uG x) ↔ C.Satisfies x`. -/
theorem complementSet_satisfies_iff {n : Type*} [Fintype n] (P : Finset n) (uG : n → ℝ)
    (C : LinearConstraint n) (x : n → ℝ) :
    (complementSet P uG C).Satisfies (complementVec P uG x) ↔ C.Satisfies x := by
  classical
  rw [LinearConstraint.satisfies_iff, LinearConstraint.satisfies_iff, complementSet_rhs]
  have hdot : (complementSet P uG C).a ⬝ᵥ complementVec P uG x =
      C.a ⬝ᵥ x - ∑ j ∈ P, C.a j * uG j := by
    rw [dotProduct, dotProduct, ← Finset.sum_sdiff (Finset.subset_univ P),
      ← Finset.sum_sdiff (Finset.subset_univ P)]
    have h1 : ∑ j ∈ Finset.univ \ P, (complementSet P uG C).a j * complementVec P uG x j =
        ∑ j ∈ Finset.univ \ P, C.a j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hnot := (Finset.mem_sdiff.mp hj).2
        simp [complementSet, complementVec, hnot]
    have h2 : ∑ j ∈ P, (complementSet P uG C).a j * complementVec P uG x j =
        (∑ j ∈ P, C.a j * x j) - ∑ j ∈ P, C.a j * uG j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [complementSet, complementVec, hj]
      ring
    linarith
  rw [hdot]
  exact sub_le_sub_iff_right _

end Papers.arxiv_2410_15110
