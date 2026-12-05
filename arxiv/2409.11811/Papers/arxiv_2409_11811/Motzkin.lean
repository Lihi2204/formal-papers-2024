module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2409_11811.Polyomino

/-!
# Labelled Motzkin Paths and the Delest–Viennot Bijection

Formalization of labelled Motzkin paths $\mathrm{LabMotz}_{m, k}$ with $H$-steps labelled by
$N$ or $E$, equivalent step-count identities, geometric trapezoid area, and the Delest–Viennot
bijection $\Xi : \mathrm{ParaPoly}_{m + 1, n} \simeq \mathrm{LabMotz}_{m, n - 1}$ together with
its diagonal-band area identity $\mathrm{Area}(P) = m + n + \mathrm{Area}(\Xi(P))$.

## Main declarations

- `LabMotzkinStep`, `labMotzkinStepOfPair`, `LabMotzkinPath`, `motzkin_step_cards_iff`,
  `LabMotzkinPath.twiceArea`, `LabMotzkinPath.intArea`, `LabMotzkinPath.area`:
  $\{N, E\}$-labelled Motzkin steps, step-pair bijection, $\mathrm{LabMotz}_{m, k}$, four-way
  step-count equivalence, and path area.
- `delestViennotEquiv`, `area_delestViennotEquiv_nat`, `area_delestViennotEquiv`: Delest–Viennot
  bijection $\Xi : \mathrm{ParaPoly}_{m + 1, n} \simeq \mathrm{LabMotz}_{m, n - 1}$ and
  diagonal-band area identity $\mathrm{Area}(P) = m + n + \mathrm{Area}(\Xi(P))$.
- `exaParaMotzPolyomino`, `exaParaMotzPath`, `exaParaMotz_properties`: concrete verification on
  $\mathrm{ParaPoly}_{6, 5}$ and $\mathrm{LabMotz}_{5, 4}$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{subsec:motzkin}`, `\label{thm:bij_para_motz}`:
    `LabMotzkinStep`, `labMotzkinStepOfPair`, `LabMotzkinPath`, `motzkin_step_cards_iff`,
    `LabMotzkinPath.area`, `delestViennotEquiv`, `area_delestViennotEquiv_nat`,
    `area_delestViennotEquiv`.
  - `\label{exa:para_motz}`, `\label{fig:exa_poly_motzkin}`: `exaParaMotzPolyomino`,
    `exaParaMotzPath`, `exaParaMotz_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Labelled Motzkin steps, `LabMotzkinPath`, and path area -/

section LabMotzkin

/-- Elementary steps of a Motzkin path with horizontal steps labelled by $N$ or $E$. -/
inductive LabMotzkinStep : Type
  /-- Up step $U = (1, 1)$. -/
  | up : LabMotzkinStep
  /-- North-labelled horizontal step $H^N = (1, 0)$. -/
  | horizN : LabMotzkinStep
  /-- East-labelled horizontal step $H^E = (1, 0)$. -/
  | horizE : LabMotzkinStep
  /-- Down step $D = (1, -1)$. -/
  | down : LabMotzkinStep
  deriving DecidableEq, Repr

/-- `Fintype` instance on `LabMotzkinStep`. -/
instance instFintypeLabMotzkinStep : Fintype LabMotzkinStep where
  elems :=
    ⟨[LabMotzkinStep.up, LabMotzkinStep.horizN, LabMotzkinStep.horizE, LabMotzkinStep.down],
      by decide⟩
  complete s := by cases s <;> simp

/-- Underlying unlabelled `Combinatorics.MotzkinStep` of a `LabMotzkinStep`. -/
def LabMotzkinStep.toMotzkinStep : LabMotzkinStep → Combinatorics.MotzkinStep
  | .up => .up
  | .horizN => .level
  | .horizE => .level
  | .down => .down

@[simp, grind =] theorem LabMotzkinStep.toMotzkinStep_up :
    LabMotzkinStep.up.toMotzkinStep = .up := rfl

@[simp, grind =] theorem LabMotzkinStep.toMotzkinStep_horizN :
    LabMotzkinStep.horizN.toMotzkinStep = .level := rfl

@[simp, grind =] theorem LabMotzkinStep.toMotzkinStep_horizE :
    LabMotzkinStep.horizE.toMotzkinStep = .level := rfl

@[simp, grind =] theorem LabMotzkinStep.toMotzkinStep_down :
    LabMotzkinStep.down.toMotzkinStep = .down := rfl

/-- Bijection between pairs `(u, l) : NEStep × NEStep` and `LabMotzkinStep`. -/
def labMotzkinStepOfPair : NEStep × NEStep ≃ LabMotzkinStep where
  toFun
    | (.north, .east) => .up
    | (.north, .north) => .horizN
    | (.east, .east) => .horizE
    | (.east, .north) => .down
  invFun
    | .up => (.north, .east)
    | .horizN => (.north, .north)
    | .horizE => (.east, .east)
    | .down => (.east, .north)
  left_inv p := by
    rcases p with ⟨a, b⟩
    cases a
    · cases b <;> rfl
    · cases b <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] theorem labMotzkinStepOfPair_north_east :
    labMotzkinStepOfPair (.north, .east) = .up := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_north_north :
    labMotzkinStepOfPair (.north, .north) = .horizN := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_east_east :
    labMotzkinStepOfPair (.east, .east) = .horizE := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_east_north :
    labMotzkinStepOfPair (.east, .north) = .down := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_symm_up :
    labMotzkinStepOfPair.symm .up = (.north, .east) := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_symm_horizN :
    labMotzkinStepOfPair.symm .horizN = (.north, .north) := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_symm_horizE :
    labMotzkinStepOfPair.symm .horizE = (.east, .east) := rfl

@[simp, grind =] theorem labMotzkinStepOfPair_symm_down :
    labMotzkinStepOfPair.symm .down = (.east, .north) := rfl

/-- Predicate selecting steps in `{U, H^E}`. -/
def LabMotzkinStep.isUpOrHorizE : LabMotzkinStep → Bool
  | .up | .horizE => true
  | .horizN | .down => false

/-- Predicate selecting steps in `{D, H^N}`. -/
def LabMotzkinStep.isDownOrHorizN : LabMotzkinStep → Bool
  | .down | .horizN => true
  | .up | .horizE => false

/-- Predicate selecting steps in `{D, H^E}`. -/
def LabMotzkinStep.isDownOrHorizE : LabMotzkinStep → Bool
  | .down | .horizE => true
  | .up | .horizN => false

/-- Predicate selecting steps in `{U, H^N}`. -/
def LabMotzkinStep.isUpOrHorizN : LabMotzkinStep → Bool
  | .up | .horizN => true
  | .down | .horizE => false

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizE_up :
    LabMotzkinStep.up.isUpOrHorizE = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizE_horizE :
    LabMotzkinStep.horizE.isUpOrHorizE = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizE_horizN :
    LabMotzkinStep.horizN.isUpOrHorizE = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizE_down :
    LabMotzkinStep.down.isUpOrHorizE = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizN_down :
    LabMotzkinStep.down.isDownOrHorizN = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizN_horizN :
    LabMotzkinStep.horizN.isDownOrHorizN = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizN_up :
    LabMotzkinStep.up.isDownOrHorizN = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizN_horizE :
    LabMotzkinStep.horizE.isDownOrHorizN = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizE_down :
    LabMotzkinStep.down.isDownOrHorizE = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizE_horizE :
    LabMotzkinStep.horizE.isDownOrHorizE = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizE_up :
    LabMotzkinStep.up.isDownOrHorizE = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizE_horizN :
    LabMotzkinStep.horizN.isDownOrHorizE = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizN_up :
    LabMotzkinStep.up.isUpOrHorizN = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizN_horizN :
    LabMotzkinStep.horizN.isUpOrHorizN = true := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizN_down :
    LabMotzkinStep.down.isUpOrHorizN = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizN_horizE :
    LabMotzkinStep.horizE.isUpOrHorizN = false := rfl

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizE_eq_true (s : LabMotzkinStep) :
    s.isUpOrHorizE = true ↔ s = .up ∨ s = .horizE := by cases s <;> simp

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizN_eq_true (s : LabMotzkinStep) :
    s.isDownOrHorizN = true ↔ s = .down ∨ s = .horizN := by cases s <;> simp

@[simp, grind =] theorem LabMotzkinStep.isDownOrHorizE_eq_true (s : LabMotzkinStep) :
    s.isDownOrHorizE = true ↔ s = .down ∨ s = .horizE := by cases s <;> simp

@[simp, grind =] theorem LabMotzkinStep.isUpOrHorizN_eq_true (s : LabMotzkinStep) :
    s.isUpOrHorizN = true ↔ s = .up ∨ s = .horizN := by cases s <;> simp

/-- A labelled Motzkin path $w \in \mathrm{LabMotz}_{m, k}$ of length $m + k$ starting and ending
at height $0$, whose horizontal steps are labelled by $N$ or $E$ and containing exactly $m$ steps
in $\{U, H^E\}$. -/
structure LabMotzkinPath (m k : ℕ) : Type where
  /-- Underlying unlabelled Motzkin path of length `m + k` from height `0` to `0`. -/
  base : Combinatorics.MotzkinPath (m + k) 0 0
  /-- Labelled step sequence of length `m + k`. -/
  steps : Fin (m + k) → LabMotzkinStep
  /-- Compatibility between `steps` and `base.step`. -/
  steps_toMotzkinStep : ∀ t : Fin (m + k), (steps t).toMotzkinStep = base.step t
  /-- Total count of steps in $\{U, H^E\}$ equals `m`. -/
  card_up_or_horizE :
    (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card = m
  deriving DecidableEq

@[ext] theorem LabMotzkinPath.ext {m k : ℕ} {w₁ w₂ : LabMotzkinPath m k}
    (h : w₁.steps = w₂.steps) : w₁ = w₂ := by
  cases w₁ with
  | mk b₁ s₁ hs₁ hc₁ =>
    cases w₂ with
    | mk b₂ s₂ hs₂ hc₂ =>
      dsimp only at h
      subst h
      have hb : b₁ = b₂ := Combinatorics.MotzkinPath.step_injective (funext fun t ↦ by
        rw [← hs₁ t, hs₂ t])
      subst hb
      rfl

/-- Computable `Fintype` instance on `LabMotzkinPath m k`. -/
instance instFintypeLabMotzkinPath (m k : ℕ) : Fintype (LabMotzkinPath m k) :=
  Fintype.ofEquiv
    {p : Combinatorics.MotzkinPath (m + k) 0 0 × (Fin (m + k) → LabMotzkinStep) //
      (∀ t : Fin (m + k), (p.2 t).toMotzkinStep = p.1.step t) ∧
      (Finset.univ.filter fun t : Fin (m + k) ↦ p.2 t = .up ∨ p.2 t = .horizE).card = m}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      invFun := fun w ↦ ⟨(w.base, w.steps), w.steps_toMotzkinStep, w.card_up_or_horizE⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem motzkinPath_card_up_add_eq_card_down_add {p j l : ℕ}
    (ω : Combinatorics.MotzkinPath p j l) :
    (Finset.univ.filter fun t : Fin p ↦ ω.step t = .up).card + j =
      (Finset.univ.filter fun t : Fin p ↦ ω.step t = .down).card + l := by
  induction ω with
  | nil j => simp
  | @cons p j k l s hs tail ih =>
    have hsplit (st : Combinatorics.MotzkinStep) :
        (Finset.univ.filter fun t : Fin (p + 1) ↦
          (Combinatorics.MotzkinPath.cons s hs tail).step t = st).card =
        (if s = st then 1 else 0) +
          (Finset.univ.filter fun t : Fin p ↦ tail.step t = st).card := by
      have hinj : Function.Injective (Fin.succ : Fin p → Fin (p + 1)) := Fin.succ_injective p
      rw [← Finset.card_map ⟨Fin.succ, hinj⟩]
      have hset : (Finset.univ.filter fun t : Fin (p + 1) ↦
          (Combinatorics.MotzkinPath.cons s hs tail).step t = st) =
          if s = st then
            insert 0 ((Finset.univ.filter fun t : Fin p ↦ tail.step t = st).map ⟨Fin.succ, hinj⟩)
          else
            (Finset.univ.filter fun t : Fin p ↦ tail.step t = st).map ⟨Fin.succ, hinj⟩ := by
        split_ifs with hst
        · ext t
          refine Fin.cases ?_ ?_ t <;> simp [hst]
        · ext t
          refine Fin.cases ?_ ?_ t <;> simp [hst]
      rw [hset]
      split_ifs <;> simp [Finset.card_insert_of_notMem, add_comm]
    rw [hsplit .up, hsplit .down]
    cases s with
    | up =>
      rw [Combinatorics.MotzkinStep.nextHeight?_up] at hs
      have hk := (Option.some.inj hs).symm
      subst hk
      have h1 : (if Combinatorics.MotzkinStep.up = .up then 1 else 0) = 1 := rfl
      have h2 : (if Combinatorics.MotzkinStep.up = .down then 1 else 0) = 0 := rfl
      rw [h1, h2]
      omega
    | level =>
      rw [Combinatorics.MotzkinStep.nextHeight?_level] at hs
      have hk := (Option.some.inj hs).symm
      subst hk
      have h1 : (if Combinatorics.MotzkinStep.level = .up then 1 else 0) = 0 := rfl
      have h2 : (if Combinatorics.MotzkinStep.level = .down then 1 else 0) = 0 := rfl
      rw [h1, h2]
      omega
    | down =>
      cases j with
      | zero =>
        rw [Combinatorics.MotzkinStep.nextHeight?_down_zero] at hs
        cases hs
      | succ j' =>
        rw [Combinatorics.MotzkinStep.nextHeight?_down_succ] at hs
        have hk := (Option.some.inj hs).symm
        subst hk
        have h1 : (if Combinatorics.MotzkinStep.down = .up then 1 else 0) = 0 := rfl
        have h2 : (if Combinatorics.MotzkinStep.down = .down then 1 else 0) = 1 := rfl
        rw [h1, h2]
        omega

/-- **Four-way step-count equivalence** on any $\{N, E\}$-labelled Motzkin path of length `m + k`
starting and ending at height `0`: having `m` steps in `{U, H^E}`, having `k` steps in
`{D, H^N}`, having `m` steps in `{D, H^E}`, and having `k` steps in `{U, H^N}` are pairwise
equivalent. -/
theorem motzkin_step_cards_iff {m k : ℕ}
    (base : Combinatorics.MotzkinPath (m + k) 0 0)
    (steps : Fin (m + k) → LabMotzkinStep)
    (hcompat : ∀ t : Fin (m + k), (steps t).toMotzkinStep = base.step t) :
    ((Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card = m ↔
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizN).card = k) ∧
    ((Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card = m ↔
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizE).card = m) ∧
    ((Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card = m ↔
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizN).card = k) := by
  have hbase := motzkinPath_card_up_add_eq_card_down_add base
  simp only [add_zero] at hbase
  have hsub (st : Combinatorics.MotzkinStep) (l : LabMotzkinStep)
      (hl : ∀ s : LabMotzkinStep, s = l ↔ s.toMotzkinStep = st) :
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = l) =
        Finset.univ.filter fun t : Fin (m + k) ↦ base.step t = st := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hcompat t, hl]
  have hUD : (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up).card =
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down).card := by
    rw [hsub .up .up (fun s ↦ by cases s <;> simp),
      hsub .down .down (fun s ↦ by cases s <;> simp)]
    exact hbase
  have hsplitE (l : LabMotzkinStep) (hl : l ≠ .horizE) :
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = l ∨ steps t = .horizE).card =
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = l).card +
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .horizE).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun t h₁ h₂ ↦ by
      have ha := (Finset.mem_filter.mp h₁).2
      have hb := (Finset.mem_filter.mp h₂).2
      exact hl (ha.symm.trans hb))]
    congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hUEDE :
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card =
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizE).card := by
    rw [hsplitE .up (by decide), hsplitE .down (by decide), hUD]
  have hsum1 :
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE).card +
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizN).card =
      m + k := by
    have hdisj : Disjoint
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE)
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizN) :=
      Finset.disjoint_left.mpr fun t h₁ h₂ ↦ by
        have ha := (Finset.mem_filter.mp h₁).2
        have hb := (Finset.mem_filter.mp h₂).2
        cases hs : steps t <;> simp [hs] at ha hb
    have hun : (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizE) ∪
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizN) =
        Finset.univ := by
      ext t
      cases hs : steps t <;> simp [hs]
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hsum2 :
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizE).card +
      (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizN).card =
      m + k := by
    have hdisj : Disjoint
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizE)
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizN) :=
      Finset.disjoint_left.mpr fun t h₁ h₂ ↦ by
        have ha := (Finset.mem_filter.mp h₁).2
        have hb := (Finset.mem_filter.mp h₂).2
        cases hs : steps t <;> simp [hs] at ha hb
    have hun : (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .down ∨ steps t = .horizE) ∪
        (Finset.univ.filter fun t : Fin (m + k) ↦ steps t = .up ∨ steps t = .horizN) =
        Finset.univ := by
      ext t
      cases hs : steps t <;> simp [hs]
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Every `w : LabMotzkinPath m k` has equal numbers of `up` and `down` steps. -/
theorem LabMotzkinPath.card_up_eq_card_down {m k : ℕ} (w : LabMotzkinPath m k) :
    (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .up).card =
      (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .down).card := by
  have h := motzkinPath_card_up_add_eq_card_down_add w.base
  simp only [add_zero] at h
  have hsub (st : Combinatorics.MotzkinStep) (l : LabMotzkinStep)
      (hl : ∀ s : LabMotzkinStep, s = l ↔ s.toMotzkinStep = st) :
      (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = l) =
        Finset.univ.filter fun t : Fin (m + k) ↦ w.base.step t = st := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← w.steps_toMotzkinStep t, hl]
  rw [hsub .up .up (fun s ↦ by cases s <;> simp),
    hsub .down .down (fun s ↦ by cases s <;> simp)]
  exact h

/-- In any `w : LabMotzkinPath m k`, the number of `{D, H^N}` steps equals `k`. -/
theorem LabMotzkinPath.card_down_or_horizN {m k : ℕ} (w : LabMotzkinPath m k) :
    (Finset.univ.filter fun t : Fin (m + k) ↦
        w.steps t = .down ∨ w.steps t = .horizN).card = k :=
  (motzkin_step_cards_iff w.base w.steps w.steps_toMotzkinStep).1.mp w.card_up_or_horizE

/-- In any `w : LabMotzkinPath m k`, the number of `{D, H^E}` steps equals `m`. -/
theorem LabMotzkinPath.card_down_or_horizE {m k : ℕ} (w : LabMotzkinPath m k) :
    (Finset.univ.filter fun t : Fin (m + k) ↦
        w.steps t = .down ∨ w.steps t = .horizE).card = m :=
  (motzkin_step_cards_iff w.base w.steps w.steps_toMotzkinStep).2.1.mp w.card_up_or_horizE

/-- In any `w : LabMotzkinPath m k`, the number of `{U, H^N}` steps equals `k`. -/
theorem LabMotzkinPath.card_up_or_horizN {m k : ℕ} (w : LabMotzkinPath m k) :
    (Finset.univ.filter fun t : Fin (m + k) ↦
        w.steps t = .up ∨ w.steps t = .horizN).card = k :=
  (motzkin_step_cards_iff w.base w.steps w.steps_toMotzkinStep).2.2.mp w.card_up_or_horizE

/-- Equivalent step-count characterisations on a Motzkin path of length `m + k` from `0` to `0`. -/
theorem LabMotzkinPath.card_step_equivalences {m k : ℕ} (w : LabMotzkinPath m k) :
    (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .up ∨ w.steps t = .horizE).card = m ∧
    (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .down ∨ w.steps t = .horizN).card = k ∧
    (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .down ∨ w.steps t = .horizE).card = m ∧
    (Finset.univ.filter fun t : Fin (m + k) ↦ w.steps t = .up ∨ w.steps t = .horizN).card = k :=
  ⟨w.card_up_or_horizE, w.card_down_or_horizN, w.card_down_or_horizE, w.card_up_or_horizN⟩

/-- Twice the trapezoid area under a labelled Motzkin path `w : LabMotzkinPath m k`:
$\sum_{t=0}^{m+k-1} (y_t + y_{t+1})$. -/
def LabMotzkinPath.twiceArea {m k : ℕ} (w : LabMotzkinPath m k) : ℕ :=
  ∑ t : Fin (m + k), (w.base.height t.castSucc + w.base.height t.succ)

theorem LabMotzkinPath.twiceArea_def {m k : ℕ} (w : LabMotzkinPath m k) :
    w.twiceArea = ∑ t : Fin (m + k), (w.base.height t.castSucc + w.base.height t.succ) := rfl

/-- Integer vertex-height sum $\sum_{t=0}^{m+k-1} y_t$ under a labelled Motzkin path `w`. -/
def LabMotzkinPath.intArea {m k : ℕ} (w : LabMotzkinPath m k) : ℕ :=
  ∑ t : Fin (m + k), w.base.height t.castSucc

theorem LabMotzkinPath.intArea_def {m k : ℕ} (w : LabMotzkinPath m k) :
    w.intArea = ∑ t : Fin (m + k), w.base.height t.castSucc := rfl

/-- Geometric trapezoid area $\mathrm{Area}(w) = \sum_{t=0}^{m+k-1} \frac{y_t + y_{t+1}}{2}$
between a labelled Motzkin path `w` and the $x$-axis. -/
def LabMotzkinPath.area {m k : ℕ} (w : LabMotzkinPath m k) : ℚ :=
  (w.twiceArea : ℚ) / 2

theorem LabMotzkinPath.area_def {m k : ℕ} (w : LabMotzkinPath m k) :
    w.area = (w.twiceArea : ℚ) / 2 := rfl

/-- For any `w : LabMotzkinPath m k`, the shifted vertex-height sum equals `w.intArea`. -/
theorem LabMotzkinPath.sum_height_succ_eq_intArea {m k : ℕ} (w : LabMotzkinPath m k) :
    ∑ t : Fin (m + k), w.base.height t.succ = w.intArea := by
  have h1 := Fin.sum_univ_succ w.base.height
  have h2 := Fin.sum_univ_castSucc w.base.height
  rw [Combinatorics.MotzkinPath.height_zero, zero_add] at h1
  rw [Combinatorics.MotzkinPath.height_last, add_zero] at h2
  rw [intArea_def, ← h2, h1]

/-- Twice the geometric area equals `2 * w.intArea`. -/
@[simp, grind =] theorem LabMotzkinPath.twiceArea_eq_two_mul_intArea {m k : ℕ}
    (w : LabMotzkinPath m k) : w.twiceArea = 2 * w.intArea := by
  rw [twiceArea_def, Finset.sum_add_distrib, sum_height_succ_eq_intArea, intArea_def, two_mul]

/-- The geometric area $\mathrm{Area}(w)$ equals the integer vertex-height sum `w.intArea`. -/
@[simp, grind =] theorem LabMotzkinPath.area_eq_intArea {m k : ℕ} (w : LabMotzkinPath m k) :
    w.area = (w.intArea : ℚ) := by
  rw [area_def, twiceArea_eq_two_mul_intArea, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Build an unlabelled `Combinatorics.MotzkinPath` from its step sequence and an explicit valid
non-negative height profile. -/
def motzkinPathOfHeight :
    ∀ {L j l : ℕ} (steps : Fin L → Combinatorics.MotzkinStep) (h : Fin (L + 1) → ℕ),
      h 0 = j → h (Fin.last L) = l →
      (∀ t : Fin L, (steps t).nextHeight? (h t.castSucc) = some (h t.succ)) →
      Combinatorics.MotzkinPath L j l
  | 0, j, _l, _, _h, h0, hlast, _ => (h0.symm.trans hlast) ▸ Combinatorics.MotzkinPath.nil j
  | _L' + 1, _j, _l, steps, h, h0, hlast, hstep =>
    Combinatorics.MotzkinPath.cons (steps 0) (h0 ▸ hstep 0)
      (motzkinPathOfHeight (fun t ↦ steps t.succ) (fun t ↦ h t.succ) rfl hlast
        (fun t ↦ hstep t.succ))

theorem motzkinPathOfHeight_step {L j l : ℕ}
    (steps : Fin L → Combinatorics.MotzkinStep) (h : Fin (L + 1) → ℕ)
    (h0 : h 0 = j) (hlast : h (Fin.last L) = l)
    (hstep : ∀ t : Fin L, (steps t).nextHeight? (h t.castSucc) = some (h t.succ)) :
    (motzkinPathOfHeight steps h h0 hlast hstep).step = steps := by
  induction L generalizing j with
  | zero =>
    funext t
    exact t.elim0
  | succ L' ih =>
    funext t
    refine Fin.cases rfl (fun i ↦ ?_) t
    exact congrFun (ih (fun r ↦ steps r.succ) (fun r ↦ h r.succ) rfl hlast
      (fun r ↦ hstep r.succ)) i

/-- Construct a `LabMotzkinPath m k` from a step sequence `steps` with an explicit valid
non-negative height profile `h` starting and ending at `0`. -/
def LabMotzkinPath.ofStepsAndHeight {m k : ℕ} (steps : Fin (m + k) → LabMotzkinStep)
    (h : Fin (m + k + 1) → ℕ) (h0 : h 0 = 0) (hlast : h (Fin.last (m + k)) = 0)
    (hstep : ∀ t : Fin (m + k),
      (steps t).toMotzkinStep.nextHeight? (h t.castSucc) = some (h t.succ))
    (hcard : (Finset.univ.filter fun t : Fin (m + k) ↦
      steps t = .up ∨ steps t = .horizE).card = m) : LabMotzkinPath m k where
  base := motzkinPathOfHeight (fun t ↦ (steps t).toMotzkinStep) h h0 hlast hstep
  steps := steps
  steps_toMotzkinStep t := by rw [motzkinPathOfHeight_step]
  card_up_or_horizE := hcard

@[simp, grind =] theorem LabMotzkinPath.steps_ofStepsAndHeight {m k : ℕ}
    (steps : Fin (m + k) → LabMotzkinStep) (h : Fin (m + k + 1) → ℕ)
    (h0 : h 0 = 0) (hlast : h (Fin.last (m + k)) = 0)
    (hstep : ∀ t : Fin (m + k),
      (steps t).toMotzkinStep.nextHeight? (h t.castSucc) = some (h t.succ))
    (hcard : (Finset.univ.filter fun t : Fin (m + k) ↦
      steps t = .up ∨ steps t = .horizE).card = m) :
    (LabMotzkinPath.ofStepsAndHeight steps h h0 hlast hstep hcard).steps = steps := rfl

end LabMotzkin

/-! ### 2. Delest–Viennot bijection `Ξ : ParaPoly_{m+1, n} ≃ LabMotz_{m, n-1}` -/

section DelestViennot

private theorem parallelogramPolyomino_boundary_steps {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    P.upper.steps ⟨0, by omega⟩ = .north ∧
    P.lower.steps ⟨0, by omega⟩ = .east ∧
    P.upper.steps ⟨m + n, by omega⟩ = .east ∧
    P.lower.steps ⟨m + n, by omega⟩ = .north := by
  have hn : 0 < n := NeZero.pos n
  have h1 := P.strict_above ⟨1, by omega⟩ Nat.one_pos (by
    change 1 < (m + 1) + n
    omega)
  have hu1 := congrArg Prod.snd (P.upper.coords_succ ⟨0, by omega⟩)
  have hl1 := congrArg Prod.snd (P.lower.coords_succ ⟨0, by omega⟩)
  rw [show (⟨0, by omega⟩ : Fin (m + 1 + n)).castSucc = (0 : Fin (m + 1 + n + 1)) from rfl,
    show (⟨0, by omega⟩ : Fin (m + 1 + n)).succ = (⟨1, by omega⟩ : Fin (m + 1 + n + 1)) from rfl,
    NEPath.coords_zero] at hu1 hl1
  have h0u : P.upper.steps ⟨0, by omega⟩ = .north := by
    cases h : P.upper.steps ⟨0, by omega⟩
    · rfl
    · rw [h, NEStep.delta_east] at hu1
      cases hl : P.lower.steps ⟨0, by omega⟩
      · simp only [hl, NEStep.delta_north] at hl1
        omega
      · simp only [hl, NEStep.delta_east] at hl1
        omega
  have h0l : P.lower.steps ⟨0, by omega⟩ = .east := by
    cases h : P.lower.steps ⟨0, by omega⟩
    · rw [h, NEStep.delta_north] at hl1
      rw [h0u, NEStep.delta_north] at hu1
      omega
    · rfl
  let sLast : Fin (m + 1 + n) := ⟨m + n, by omega⟩
  have h2 := P.strict_above sLast.castSucc
    (by
      change 0 < m + n
      omega)
    (by
      change m + n < (m + 1) + n
      omega)
  have hu2 := congrArg Prod.snd (P.upper.coords_succ sLast)
  have hl2 := congrArg Prod.snd (P.lower.coords_succ sLast)
  have hs_last_eq : sLast.succ = Fin.last (m + 1 + n) := Fin.ext (by
    simp [sLast]
    omega)
  rw [hs_last_eq, NEPath.coords_last] at hu2 hl2
  have hlast_u : P.upper.steps sLast = .east := by
    cases h : P.upper.steps sLast
    · rw [h, NEStep.delta_north] at hu2
      cases hl : P.lower.steps sLast
      · simp [hl] at hl2
        omega
      · simp [hl] at hl2
        omega
    · rfl
  have hlast_l : P.lower.steps sLast = .north := by
    cases h : P.lower.steps sLast
    · rfl
    · rw [h, NEStep.delta_east] at hl2
      rw [hlast_u, NEStep.delta_east] at hu2
      omega
  exact ⟨h0u, h0l, hlast_u, hlast_l⟩

/-- Step sequence for the forward Delest–Viennot map $\Xi(P)$. -/
def delestViennotSteps {m n : ℕ} [NeZero n] (P : ParallelogramPolyomino (m + 1) n)
    (t : Fin (m + (n - 1))) : LabMotzkinStep :=
  labMotzkinStepOfPair
    (P.upper.steps ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩,
     P.lower.steps ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩)

/-- Interior diagonal height sequence `(y_u - y_\ell - 1)` for $\Xi(P)$. -/
def delestViennotHeight {m n : ℕ} [NeZero n] (P : ParallelogramPolyomino (m + 1) n)
    (t : Fin (m + (n - 1) + 1)) : ℕ :=
  (P.upper.coords ⟨t.1 + 1, by
    have := NeZero.pos n
    omega⟩).2 -
    (P.lower.coords ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩).2 - 1

theorem delestViennotHeight_zero {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) : delestViennotHeight P 0 = 0 := by
  have hn : 0 < n := NeZero.pos n
  have hbound := parallelogramPolyomino_boundary_steps P
  have hu := congrArg Prod.snd (P.upper.coords_succ ⟨0, by omega⟩)
  have hl := congrArg Prod.snd (P.lower.coords_succ ⟨0, by omega⟩)
  rw [show (⟨0, by omega⟩ : Fin (m + 1 + n)).castSucc = (0 : Fin (m + 1 + n + 1)) from rfl,
    show (⟨0, by omega⟩ : Fin (m + 1 + n)).succ = (⟨1, by omega⟩ : Fin (m + 1 + n + 1)) from rfl,
    NEPath.coords_zero] at hu hl
  rw [hbound.1, NEStep.delta_north] at hu
  rw [hbound.2.1, NEStep.delta_east] at hl
  change (P.upper.coords ⟨1, by omega⟩).2 - (P.lower.coords ⟨1, by omega⟩).2 - 1 = 0
  omega

theorem delestViennotHeight_last {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    delestViennotHeight P (Fin.last (m + (n - 1))) = 0 := by
  have hn : 0 < n := NeZero.pos n
  have hbound := parallelogramPolyomino_boundary_steps P
  let sLast : Fin (m + 1 + n) := ⟨m + n, by omega⟩
  have hu := congrArg Prod.snd (P.upper.coords_succ sLast)
  have hl := congrArg Prod.snd (P.lower.coords_succ sLast)
  have hs_eq : sLast.succ = Fin.last (m + 1 + n) := Fin.ext (by
    simp [sLast]
    omega)
  rw [hs_eq, NEPath.coords_last] at hu hl
  rw [hbound.2.2.1, NEStep.delta_east] at hu
  rw [hbound.2.2.2, NEStep.delta_north] at hl
  have hidx : (⟨(Fin.last (m + (n - 1))).1 + 1, by omega⟩ : Fin (m + 1 + n + 1)) =
      sLast.castSucc := Fin.ext (by
    simp [sLast]
    omega)
  change (P.upper.coords ⟨(Fin.last (m + (n - 1))).1 + 1, by omega⟩).2 -
      (P.lower.coords ⟨(Fin.last (m + (n - 1))).1 + 1, by omega⟩).2 - 1 = 0
  rw [hidx]
  omega

theorem delestViennotHeight_step {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) (t : Fin (m + (n - 1))) :
    (delestViennotSteps P t).toMotzkinStep.nextHeight? (delestViennotHeight P t.castSucc) =
      some (delestViennotHeight P t.succ) := by
  have hn : 0 < n := NeZero.pos n
  let s : Fin (m + 1 + n) := ⟨t.1 + 1, by omega⟩
  have hlt1 := P.strict_above s.castSucc
    (by
      change 0 < t.1 + 1
      omega)
    (by
      change t.1 + 1 < m + 1 + n
      omega)
  have hlt2 := P.strict_above s.succ
    (by
      change 0 < t.1 + 2
      omega)
    (by
      change t.1 + 2 < m + 1 + n
      omega)
  have hu := congrArg Prod.snd (P.upper.coords_succ s)
  have hl := congrArg Prod.snd (P.lower.coords_succ s)
  change (labMotzkinStepOfPair (P.upper.steps s, P.lower.steps s)).toMotzkinStep.nextHeight?
      ((P.upper.coords s.castSucc).2 - (P.lower.coords s.castSucc).2 - 1) =
    some ((P.upper.coords s.succ).2 - (P.lower.coords s.succ).2 - 1)
  cases hsu : P.upper.steps s
  · cases hsl : P.lower.steps s
    · simp only [hsu, hsl, labMotzkinStepOfPair_north_north,
        LabMotzkinStep.toMotzkinStep_horizN, NEStep.delta_north] at hu hl ⊢
      rw [Combinatorics.MotzkinStep.nextHeight?_level]
      congr 1
      omega
    · simp only [hsu, hsl, labMotzkinStepOfPair_north_east,
        LabMotzkinStep.toMotzkinStep_up, NEStep.delta_north, NEStep.delta_east] at hu hl ⊢
      rw [Combinatorics.MotzkinStep.nextHeight?_up]
      congr 1
      omega
  · cases hsl : P.lower.steps s
    · simp only [hsu, hsl, labMotzkinStepOfPair_east_north,
        LabMotzkinStep.toMotzkinStep_down, NEStep.delta_east, NEStep.delta_north] at hu hl ⊢
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
        (P.upper.coords s.castSucc).2 - (P.lower.coords s.castSucc).2 - 1 ≠ 0)
      rw [hk, Combinatorics.MotzkinStep.nextHeight?_down_succ]
      congr 1
      omega
    · simp only [hsu, hsl, labMotzkinStepOfPair_east_east,
        LabMotzkinStep.toMotzkinStep_horizE, NEStep.delta_east] at hu hl ⊢
      rw [Combinatorics.MotzkinStep.nextHeight?_level]
      congr 1
      omega

private theorem card_shift_erase {m n : ℕ} [NeZero n]
    (p : Fin (m + (n - 1)) → Bool) (q : Fin (m + 1 + n) → Bool)
    (e : Fin (m + 1 + n)) (he : q e = true)
    (he_bounds : e.1 = 0 ∨ e.1 = m + n)
    (hmatch : ∀ t : Fin (m + (n - 1)), p t = q ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩)
    (h0_not : e.1 ≠ 0 → q ⟨0, by
      have := NeZero.pos n
      omega⟩ = false)
    (hlast_not : e.1 ≠ m + n → q ⟨m + n, by
      have := NeZero.pos n
      omega⟩ = false) :
    (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ p t = true).card + 1 =
      (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ q s = true).card := by
  have hn : 0 < n := NeZero.pos n
  let emb : Fin (m + (n - 1)) ↪ Fin (m + 1 + n) :=
    ⟨fun t ↦ ⟨t.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := Fin.mk.inj h
      omega)⟩
  have hmap : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ p t = true).map emb =
      (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ q s = true).erase e := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Fin.ne_of_val_ne ?_, ?_⟩
      · change t.1 + 1 ≠ e.1
        rcases he_bounds with h | h <;> omega
      · change q ⟨t.1 + 1, by omega⟩ = true
        rw [← hmatch t]
        exact ht
    · rintro ⟨hse, hq⟩
      have hne : s.1 ≠ e.1 := fun h ↦ hse (Fin.ext h)
      have hs0 : s.1 ≠ 0 := by
        intro h0
        have he0 : e.1 ≠ 0 := by omega
        have hq0 : q ⟨0, by omega⟩ = true := by
          convert hq using 2
          exact Fin.ext h0.symm
        rw [h0_not he0] at hq0
        cases hq0
      have hslast : s.1 ≠ m + n := by
        intro hl
        have hel : e.1 ≠ m + n := by omega
        have hql : q ⟨m + n, by omega⟩ = true := by
          convert hq using 2
          exact Fin.ext hl.symm
        rw [hlast_not hel] at hql
        cases hql
      refine ⟨⟨s.1 - 1, by omega⟩, ?_, Fin.ext (by
        change s.1 - 1 + 1 = s.1
        omega)⟩
      rw [hmatch ⟨s.1 - 1, by omega⟩]
      convert hq using 2
      exact Fin.ext (by
        dsimp
        omega)
  have he_mem : e ∈ Finset.univ.filter fun s : Fin (m + 1 + n) ↦ q s = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Finset.card_erase_of_mem he_mem] at hcard
  have hpos : 0 < (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ q s = true).card :=
    Finset.card_pos.mpr ⟨_, he_mem⟩
  omega

theorem delestViennotSteps_card {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
      delestViennotSteps P t = .up ∨ delestViennotSteps P t = .horizE).card = m := by
  have hn : 0 < n := NeZero.pos n
  have hbound := parallelogramPolyomino_boundary_steps P
  have hc := card_shift_erase
    (fun t ↦ (delestViennotSteps P t).isUpOrHorizE)
    (fun s ↦ decide (P.lower.steps s = .east))
    ⟨0, by omega⟩
    (by
      rw [hbound.2.1]
      rfl)
    (Or.inl rfl)
    (fun t ↦ by
      dsimp [delestViennotSteps]
      cases P.upper.steps ⟨t.1 + 1, by omega⟩
      · cases P.lower.steps ⟨t.1 + 1, by omega⟩ <;> rfl
      · cases P.lower.steps ⟨t.1 + 1, by omega⟩ <;> rfl)
    (fun h ↦ False.elim (h rfl))
    (fun _ ↦ by simp [hbound.2.2.2])
  have h1 : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
      delestViennotSteps P t = .up ∨ delestViennotSteps P t = .horizE) =
      Finset.univ.filter fun t ↦ (delestViennotSteps P t).isUpOrHorizE = true := by
    ext t
    simp
  have h2 : (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ decide (P.lower.steps s = .east) = true) =
      Finset.univ.filter fun s ↦ P.lower.steps s = .east := by
    ext s
    simp
  rw [h1]
  rw [h2, P.lower.card_east] at hc
  omega

/-- Forward Delest–Viennot map $\Xi : \mathrm{ParaPoly}_{m + 1, n} \to \mathrm{LabMotz}_{m, n - 1}$
sending $P(\mathcal{U}, \mathcal{L})$ to $(w_t)$ via `labMotzkinStepOfPair`. -/
def delestViennotToMotz {m n : ℕ} [NeZero n] (P : ParallelogramPolyomino (m + 1) n) :
    LabMotzkinPath m (n - 1) :=
  LabMotzkinPath.ofStepsAndHeight (delestViennotSteps P) (delestViennotHeight P)
    (delestViennotHeight_zero P) (delestViennotHeight_last P)
    (delestViennotHeight_step P) (delestViennotSteps_card P)

@[simp, grind =] theorem delestViennotToMotz_steps {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) (t : Fin (m + (n - 1))) :
    (delestViennotToMotz P).steps t =
      labMotzkinStepOfPair
        (P.upper.steps ⟨t.1 + 1, by
          have := NeZero.pos n
          omega⟩,
         P.lower.steps ⟨t.1 + 1, by
          have := NeZero.pos n
          omega⟩) := rfl

/-- Height of `delestViennotToMotz P` at time `t` equals the interior diagonal distance minus `1`:
`(P.upper.coords ⟨t + 1, _⟩).2 - (P.lower.coords ⟨t + 1, _⟩).2 - 1`. -/
theorem delestViennotToMotz_height {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) (t : Fin (m + (n - 1) + 1)) :
    (delestViennotToMotz P).base.height t =
      (P.upper.coords ⟨t.1 + 1, by
        have := NeZero.pos n
        omega⟩).2 -
        (P.lower.coords ⟨t.1 + 1, by
          have := NeZero.pos n
          omega⟩).2 - 1 := by
  have hn : 0 < n := NeZero.pos n
  suffices ∀ (k : ℕ) (hk : k < m + (n - 1) + 1),
      (delestViennotToMotz P).base.height ⟨k, hk⟩ =
        (P.upper.coords ⟨k + 1, by omega⟩).2 - (P.lower.coords ⟨k + 1, by omega⟩).2 - 1 from
    this t.1 t.2
  intro k
  induction k with
  | zero =>
    intro hk
    rw [show (⟨0, hk⟩ : Fin (m + (n - 1) + 1)) = 0 from rfl,
      Combinatorics.MotzkinPath.height_zero]
    exact (delestViennotHeight_zero P).symm
  | succ k' ih =>
    intro hk
    let t₀ : Fin (m + (n - 1)) := ⟨k', by omega⟩
    let s : Fin (m + 1 + n) := ⟨k' + 1, by omega⟩
    have hprev := ih (by omega)
    have hnh := (delestViennotToMotz P).base.nextHeight?_height_castSucc t₀
    rw [← (delestViennotToMotz P).steps_toMotzkinStep t₀, delestViennotToMotz_steps] at hnh
    have hu := congrArg Prod.snd (P.upper.coords_succ s)
    have hl := congrArg Prod.snd (P.lower.coords_succ s)
    have hlt1 := P.strict_above s.castSucc
      (by
        change 0 < k' + 1
        omega)
      (by
        change k' + 1 < m + 1 + n
        omega)
    have hlt2 := P.strict_above s.succ
      (by
        change 0 < k' + 2
        omega)
      (by
        change k' + 2 < m + 1 + n
        omega)
    have hsucc_eq : t₀.succ = ⟨k' + 1, hk⟩ := rfl
    rw [hsucc_eq] at hnh
    change (labMotzkinStepOfPair (P.upper.steps s, P.lower.steps s)).toMotzkinStep.nextHeight?
        ((delestViennotToMotz P).base.height t₀.castSucc) =
      some ((delestViennotToMotz P).base.height ⟨k' + 1, hk⟩) at hnh
    change (delestViennotToMotz P).base.height t₀.castSucc =
      (P.upper.coords s.castSucc).2 - (P.lower.coords s.castSucc).2 - 1 at hprev
    rw [hprev] at hnh
    change (delestViennotToMotz P).base.height ⟨k' + 1, hk⟩ =
      (P.upper.coords s.succ).2 - (P.lower.coords s.succ).2 - 1
    cases hsu : P.upper.steps s
    · cases hsl : P.lower.steps s
      · simp only [hsu, hsl, labMotzkinStepOfPair_north_north,
          LabMotzkinStep.toMotzkinStep_horizN, NEStep.delta_north] at hnh hu hl
        rw [Combinatorics.MotzkinStep.nextHeight?_level] at hnh
        have hEq := Option.some.inj hnh
        omega
      · simp only [hsu, hsl, labMotzkinStepOfPair_north_east,
          LabMotzkinStep.toMotzkinStep_up, NEStep.delta_north, NEStep.delta_east] at hnh hu hl
        rw [Combinatorics.MotzkinStep.nextHeight?_up] at hnh
        have hEq := Option.some.inj hnh
        omega
    · cases hsl : P.lower.steps s
      · simp only [hsu, hsl, labMotzkinStepOfPair_east_north,
          LabMotzkinStep.toMotzkinStep_down, NEStep.delta_east, NEStep.delta_north] at hnh hu hl
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
          (P.upper.coords s.castSucc).2 - (P.lower.coords s.castSucc).2 - 1 ≠ 0)
        rw [hd, Combinatorics.MotzkinStep.nextHeight?_down_succ] at hnh
        have hEq := Option.some.inj hnh
        omega
      · simp only [hsu, hsl, labMotzkinStepOfPair_east_east,
          LabMotzkinStep.toMotzkinStep_horizE, NEStep.delta_east] at hnh hu hl
        rw [Combinatorics.MotzkinStep.nextHeight?_level] at hnh
        have hEq := Option.some.inj hnh
        omega

/-- Upper lattice step sequence reconstructed from `w : LabMotzkinPath m (n - 1)`. -/
def delestViennotUpperSteps {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1))
    (s : Fin (m + 1 + n)) : NEStep :=
  if h0 : s.1 = 0 then .north
  else if hlast : s.1 = m + n then .east
  else (labMotzkinStepOfPair.symm (w.steps ⟨s.1 - 1, by
    have := NeZero.pos n
    omega⟩)).1

/-- Lower lattice step sequence reconstructed from `w : LabMotzkinPath m (n - 1)`. -/
def delestViennotLowerSteps {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1))
    (s : Fin (m + 1 + n)) : NEStep :=
  if h0 : s.1 = 0 then .east
  else if hlast : s.1 = m + n then .north
  else (labMotzkinStepOfPair.symm (w.steps ⟨s.1 - 1, by
    have := NeZero.pos n
    omega⟩)).2

theorem delestViennotUpperSteps_zero {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    delestViennotUpperSteps w 0 = .north := dite_eq_left rfl

theorem delestViennotLowerSteps_zero {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    delestViennotLowerSteps w 0 = .east := dite_eq_left rfl

theorem delestViennotUpperSteps_last {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    delestViennotUpperSteps w ⟨m + n, by omega⟩ = .east := by
  have hn : 0 < n := NeZero.pos n
  unfold delestViennotUpperSteps
  rw [dite_eq_right (by
    dsimp
    omega), dite_eq_left rfl]

theorem delestViennotLowerSteps_last {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    delestViennotLowerSteps w ⟨m + n, by omega⟩ = .north := by
  have hn : 0 < n := NeZero.pos n
  unfold delestViennotLowerSteps
  rw [dite_eq_right (by
    dsimp
    omega), dite_eq_left rfl]

theorem delestViennotUpperSteps_succ {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1))
    (t : Fin (m + (n - 1))) :
    delestViennotUpperSteps w ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩ = (labMotzkinStepOfPair.symm (w.steps t)).1 := by
  have hn : 0 < n := NeZero.pos n
  unfold delestViennotUpperSteps
  rw [dite_eq_right (by
    dsimp
    omega), dite_eq_right (by
    dsimp
    omega)]
  rfl

theorem delestViennotLowerSteps_succ {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1))
    (t : Fin (m + (n - 1))) :
    delestViennotLowerSteps w ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩ = (labMotzkinStepOfPair.symm (w.steps t)).2 := by
  have hn : 0 < n := NeZero.pos n
  unfold delestViennotLowerSteps
  rw [dite_eq_right (by
    dsimp
    omega), dite_eq_right (by
    dsimp
    omega)]
  rfl

theorem delestViennotUpperSteps_card {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
      delestViennotUpperSteps w s = .east).card = m + 1 := by
  have hn : 0 < n := NeZero.pos n
  have hc := card_shift_erase
    (fun t ↦ (w.steps t).isDownOrHorizE)
    (fun s ↦ decide (delestViennotUpperSteps w s = .east))
    ⟨m + n, by omega⟩
    (by simp [delestViennotUpperSteps_last])
    (Or.inr rfl)
    (fun t ↦ by
      rw [delestViennotUpperSteps_succ]
      cases w.steps t <;> rfl)
    (fun _ ↦ by simp [delestViennotUpperSteps_zero])
    (fun h ↦ False.elim (h rfl))
  have h1 : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ (w.steps t).isDownOrHorizE = true) =
      Finset.univ.filter fun t ↦ w.steps t = .down ∨ w.steps t = .horizE := by
    ext t
    simp
  have h2 : (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
      decide (delestViennotUpperSteps w s = .east) = true) =
      Finset.univ.filter fun s ↦ delestViennotUpperSteps w s = .east := by
    ext s
    simp
  rw [h1, w.card_down_or_horizE, h2] at hc
  exact hc.symm

theorem delestViennotLowerSteps_card {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
      delestViennotLowerSteps w s = .east).card = m + 1 := by
  have hn : 0 < n := NeZero.pos n
  have hc := card_shift_erase
    (fun t ↦ (w.steps t).isUpOrHorizE)
    (fun s ↦ decide (delestViennotLowerSteps w s = .east))
    ⟨0, by omega⟩
    (by simp [delestViennotLowerSteps_zero])
    (Or.inl rfl)
    (fun t ↦ by
      rw [delestViennotLowerSteps_succ]
      cases w.steps t <;> rfl)
    (fun h ↦ False.elim (h rfl))
    (fun _ ↦ by simp [delestViennotLowerSteps_last])
  have h1 : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ (w.steps t).isUpOrHorizE = true) =
      Finset.univ.filter fun t ↦ w.steps t = .up ∨ w.steps t = .horizE := by
    ext t
    simp
  have h2 : (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
      decide (delestViennotLowerSteps w s = .east) = true) =
      Finset.univ.filter fun s ↦ delestViennotLowerSteps w s = .east := by
    ext s
    simp
  rw [h1, w.card_up_or_horizE, h2] at hc
  exact hc.symm

/-- Upper `NEPath (m + 1) n` reconstructed from `w : LabMotzkinPath m (n - 1)`. -/
def delestViennotUpper {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    NEPath (m + 1) n :=
  ⟨delestViennotUpperSteps w, delestViennotUpperSteps_card w⟩

/-- Lower `NEPath (m + 1) n` reconstructed from `w : LabMotzkinPath m (n - 1)`. -/
def delestViennotLower {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    NEPath (m + 1) n :=
  ⟨delestViennotLowerSteps w, delestViennotLowerSteps_card w⟩

theorem delestViennotUpper_coords_snd {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) (t : Fin (m + (n - 1) + 1)) :
    ((delestViennotUpper w).coords ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩).2 =
      ((delestViennotLower w).coords ⟨t.1 + 1, by
        have := NeZero.pos n
        omega⟩).2 + w.base.height t + 1 := by
  have hn : 0 < n := NeZero.pos n
  suffices ∀ (k : ℕ) (hk : k < m + (n - 1) + 1),
      ((delestViennotUpper w).coords ⟨k + 1, by omega⟩).2 =
        ((delestViennotLower w).coords ⟨k + 1, by omega⟩).2 + w.base.height ⟨k, hk⟩ + 1 from
    this t.1 t.2
  intro k
  induction k with
  | zero =>
    intro hk
    rw [show (⟨0, hk⟩ : Fin (m + (n - 1) + 1)) = 0 from rfl, Combinatorics.MotzkinPath.height_zero]
    have hu := congrArg Prod.snd ((delestViennotUpper w).coords_succ ⟨0, by omega⟩)
    have hl := congrArg Prod.snd ((delestViennotLower w).coords_succ ⟨0, by omega⟩)
    rw [show (⟨0, by omega⟩ : Fin (m + 1 + n)).castSucc = (0 : Fin (m + 1 + n + 1)) from rfl,
      show (⟨0, by omega⟩ : Fin (m + 1 + n)).succ = (⟨1, by omega⟩ : Fin (m + 1 + n + 1)) from rfl,
      NEPath.coords_zero] at hu hl
    have hu0 : (delestViennotUpper w).steps ⟨0, by omega⟩ = .north := delestViennotUpperSteps_zero w
    have hl0 : (delestViennotLower w).steps ⟨0, by omega⟩ = .east := delestViennotLowerSteps_zero w
    rw [hu0, NEStep.delta_north] at hu
    rw [hl0, NEStep.delta_east] at hl
    change ((delestViennotUpper w).coords ⟨1, by omega⟩).2 =
      ((delestViennotLower w).coords ⟨1, by omega⟩).2 + 0 + 1
    omega
  | succ k' ih =>
    intro hk
    let t₀ : Fin (m + (n - 1)) := ⟨k', by omega⟩
    let s : Fin (m + 1 + n) := ⟨k' + 1, by omega⟩
    have hprev := ih (by omega)
    have hu := congrArg Prod.snd ((delestViennotUpper w).coords_succ s)
    have hl := congrArg Prod.snd ((delestViennotLower w).coords_succ s)
    have hnh := w.base.nextHeight?_height_castSucc t₀
    rw [← w.steps_toMotzkinStep t₀] at hnh
    have hsu_eq : (delestViennotUpper w).steps s = (labMotzkinStepOfPair.symm (w.steps t₀)).1 :=
      delestViennotUpperSteps_succ w t₀
    have hsl_eq : (delestViennotLower w).steps s = (labMotzkinStepOfPair.symm (w.steps t₀)).2 :=
      delestViennotLowerSteps_succ w t₀
    rw [hsu_eq] at hu
    rw [hsl_eq] at hl
    have hsucc_eq : t₀.succ = ⟨k' + 1, hk⟩ := rfl
    rw [hsucc_eq] at hnh
    have hs_cast : s.castSucc = ⟨k' + 1, by omega⟩ := rfl
    have hs_succ : s.succ = ⟨k' + 1 + 1, by omega⟩ := rfl
    rw [hs_cast, hs_succ] at hu hl
    change (w.steps t₀).toMotzkinStep.nextHeight? (w.base.height ⟨k', by omega⟩) =
      some (w.base.height ⟨k' + 1, hk⟩) at hnh
    cases hw : w.steps t₀
    · simp only [hw, labMotzkinStepOfPair_symm_up,
        LabMotzkinStep.toMotzkinStep_up, NEStep.delta_north, NEStep.delta_east] at hnh hu hl
      rw [Combinatorics.MotzkinStep.nextHeight?_up] at hnh
      have hEq := Option.some.inj hnh
      omega
    · simp only [hw, labMotzkinStepOfPair_symm_horizN,
        LabMotzkinStep.toMotzkinStep_horizN, NEStep.delta_north] at hnh hu hl
      rw [Combinatorics.MotzkinStep.nextHeight?_level] at hnh
      have hEq := Option.some.inj hnh
      omega
    · simp only [hw, labMotzkinStepOfPair_symm_horizE,
        LabMotzkinStep.toMotzkinStep_horizE, NEStep.delta_east] at hnh hu hl
      rw [Combinatorics.MotzkinStep.nextHeight?_level] at hnh
      have hEq := Option.some.inj hnh
      omega
    · simp only [hw, labMotzkinStepOfPair_symm_down,
        LabMotzkinStep.toMotzkinStep_down, NEStep.delta_north, NEStep.delta_east] at hnh hu hl
      rw [Combinatorics.MotzkinStep.nextHeight?_down] at hnh
      by_cases hzero : w.base.height ⟨k', by omega⟩ = 0
      · rw [ite_eq_left hzero] at hnh
        cases hnh
      · rw [ite_eq_right hzero] at hnh
        have hEq := Option.some.inj hnh
        omega

/-- Inverse Delest–Viennot map
$\Xi^{-1} : \mathrm{LabMotz}_{m, n - 1} \to \mathrm{ParaPoly}_{m + 1, n}$. -/
def delestViennotOfMotz {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    ParallelogramPolyomino (m + 1) n where
  upper := delestViennotUpper w
  lower := delestViennotLower w
  strict_above s hs0 hs1 := by
    have hn : 0 < n := NeZero.pos n
    have ht := delestViennotUpper_coords_snd w ⟨s.1 - 1, by omega⟩
    have hs_eq : (⟨(⟨s.1 - 1, by omega⟩ : Fin (m + (n - 1) + 1)).1 + 1, by omega⟩ :
        Fin (m + 1 + n + 1)) = s := Fin.ext (by
      dsimp
      omega)
    rw [hs_eq] at ht
    omega

@[simp, grind =] theorem delestViennotOfMotz_upper_steps_zero {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (delestViennotOfMotz w).upper.steps 0 = .north :=
  delestViennotUpperSteps_zero w

@[simp, grind =] theorem delestViennotOfMotz_lower_steps_zero {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (delestViennotOfMotz w).lower.steps 0 = .east :=
  delestViennotLowerSteps_zero w

@[simp, grind =] theorem delestViennotOfMotz_upper_steps_last {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (delestViennotOfMotz w).upper.steps ⟨m + n, by omega⟩ = .east :=
  delestViennotUpperSteps_last w

@[simp, grind =] theorem delestViennotOfMotz_lower_steps_last {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (delestViennotOfMotz w).lower.steps ⟨m + n, by omega⟩ = .north :=
  delestViennotLowerSteps_last w

@[simp, grind =] theorem delestViennotOfMotz_upper_steps_succ {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) (t : Fin (m + (n - 1))) :
    (delestViennotOfMotz w).upper.steps ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩ = (labMotzkinStepOfPair.symm (w.steps t)).1 :=
  delestViennotUpperSteps_succ w t

@[simp, grind =] theorem delestViennotOfMotz_lower_steps_succ {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) (t : Fin (m + (n - 1))) :
    (delestViennotOfMotz w).lower.steps ⟨t.1 + 1, by
      have := NeZero.pos n
      omega⟩ = (labMotzkinStepOfPair.symm (w.steps t)).2 :=
  delestViennotLowerSteps_succ w t

/-- **Delest–Viennot Bijection**: bundled equivalence
$\Xi : \mathrm{ParaPoly}_{m + 1, n} \simeq \mathrm{LabMotz}_{m, n - 1}$ between parallelogram
polyominoes of bounding box $[0, m + 1] \times [0, n]$ and $\{N, E\}$-labelled Motzkin paths of
length $m + n - 1$ with $m$ steps in $\{U, H^E\}$. -/
def delestViennotEquiv (m n : ℕ) [NeZero n] :
    ParallelogramPolyomino (m + 1) n ≃ LabMotzkinPath m (n - 1) where
  toFun := delestViennotToMotz
  invFun := delestViennotOfMotz
  left_inv P := by
    have hn : 0 < n := NeZero.pos n
    have hbound := parallelogramPolyomino_boundary_steps P
    ext s
    · by_cases hs0 : s.1 = 0
      · rw [show s = 0 from Fin.ext hs0, delestViennotOfMotz_upper_steps_zero]
        exact hbound.1.symm
      · by_cases hslast : s.1 = m + n
        · rw [show s = ⟨m + n, by omega⟩ from Fin.ext hslast,
            delestViennotOfMotz_upper_steps_last, hbound.2.2.1]
        · let t : Fin (m + (n - 1)) := ⟨s.1 - 1, by omega⟩
          rw [show s = ⟨t.1 + 1, by omega⟩ from Fin.ext (by
              dsimp [t]
              omega),
            delestViennotOfMotz_upper_steps_succ, delestViennotToMotz_steps,
            labMotzkinStepOfPair.symm_apply_apply]
    · by_cases hs0 : s.1 = 0
      · rw [show s = 0 from Fin.ext hs0, delestViennotOfMotz_lower_steps_zero]
        exact hbound.2.1.symm
      · by_cases hslast : s.1 = m + n
        · rw [show s = ⟨m + n, by omega⟩ from Fin.ext hslast,
            delestViennotOfMotz_lower_steps_last, hbound.2.2.2]
        · let t : Fin (m + (n - 1)) := ⟨s.1 - 1, by omega⟩
          rw [show s = ⟨t.1 + 1, by omega⟩ from Fin.ext (by
              dsimp [t]
              omega),
            delestViennotOfMotz_lower_steps_succ, delestViennotToMotz_steps,
            labMotzkinStepOfPair.symm_apply_apply]
  right_inv w := by
    ext t
    rw [delestViennotToMotz_steps, delestViennotOfMotz_upper_steps_succ,
      delestViennotOfMotz_lower_steps_succ, Prod.mk.eta, labMotzkinStepOfPair.apply_symm_apply]

@[simp, grind =] theorem delestViennotEquiv_apply {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    delestViennotEquiv m n P = delestViennotToMotz P := rfl

@[simp, grind =] theorem delestViennotEquiv_symm_apply {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (delestViennotEquiv m n).symm w = delestViennotOfMotz w := rfl

private theorem sum_coords_snd_eq_sum_eastHeights_add {M N : ℕ} (Q : NEPath M N) :
    ∑ s : Fin (M + N), (Q.coords s.castSucc).2 =
      (∑ x : Fin M, Q.eastHeights x) + ∑ y : Fin N, y.1 := by
  have hsplit : ∑ s : Fin (M + N), (Q.coords s.castSucc).2 =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (M + N) ↦ Q.steps s = .east),
        (Q.coords s.castSucc).2) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin (M + N) ↦ Q.steps s = .north),
        (Q.coords s.castSucc).2) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun s h₁ h₂ ↦ by
      have he := (Finset.mem_filter.mp h₁).2
      have hn := (Finset.mem_filter.mp h₂).2
      rw [he] at hn
      cases hn)]
    rw [show (Finset.univ.filter fun s : Fin (M + N) ↦ Q.steps s = .east) ∪
        (Finset.univ.filter fun s : Fin (M + N) ↦ Q.steps s = .north) = Finset.univ from by
      ext s
      cases h : Q.steps s <;> simp [h]]
  rw [hsplit]
  congr 1
  · refine (Finset.sum_bij (fun x _ ↦ Q.eastStepIndex x)
      (fun x _ ↦ Finset.orderEmbOfFin_mem _ Q.card_east x)
      (fun _ _ _ _ h ↦ Q.eastStepIndex.injective h)
      (fun s hs ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hmem : s ∈ Finset.map Q.eastStepIndex.toEmbedding Finset.univ := by
      rw [NEPath.eastStepIndex_def]
      simpa using (Finset.mem_filter.mp hs).2
    rcases Finset.mem_map.mp hmem with ⟨x, -, rfl⟩
    exact ⟨x, Finset.mem_univ x, rfl⟩
  · refine (Finset.sum_bij (fun y _ ↦ Q.northStepIndex y)
      (fun y _ ↦ Finset.orderEmbOfFin_mem _ Q.card_north y)
      (fun _ _ _ _ h ↦ Q.northStepIndex.injective h)
      (fun s hs ↦ ?_) (fun y _ ↦ ?_)).symm
    · have hmem : s ∈ Finset.map Q.northStepIndex.toEmbedding Finset.univ := by
        rw [NEPath.northStepIndex_def]
        simpa using (Finset.mem_filter.mp hs).2
      rcases Finset.mem_map.mp hmem with ⟨y, -, rfl⟩
      exact ⟨y, Finset.mem_univ y, rfl⟩
    · have hna : Q.northAbscissas y = (Q.coords (Q.northStepIndex y).castSucc).1 := rfl
      have hsum := Q.fst_add_snd_coords (Q.northStepIndex y).castSucc
      rw [Fin.val_castSucc, Q.northStepIndex_val, hna] at hsum
      omega

/-- **Diagonal-band area identity** for the Delest–Viennot bijection: for every
$P \in \mathrm{ParaPoly}_{m + 1, n}$, $\mathrm{Area}(P) = m + n + \mathrm{Area}(\Xi(P))$ (in `ℕ`
and `ℚ`). -/
theorem area_delestViennotEquiv_nat {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    P.area = m + n + (delestViennotEquiv m n P).intArea := by
  have hn : 0 < n := NeZero.pos n
  have harea_z : (P.area : ℤ) =
      ∑ s : Fin (m + 1 + n),
        (((P.upper.coords s.castSucc).2 : ℤ) - ((P.lower.coords s.castSucc).2 : ℤ)) := by
    have h1 : (P.area : ℤ) =
        (∑ x : Fin (m + 1), (P.upper.eastHeights x : ℤ)) -
          (∑ x : Fin (m + 1), (P.lower.eastHeights x : ℤ)) := by
      rw [P.area_eq_sum_eastHeights_sub, Nat.cast_sum]
      have hsub : ∀ x : Fin (m + 1),
          ((P.upper.eastHeights x - P.lower.eastHeights x : ℕ) : ℤ) =
            (P.upper.eastHeights x : ℤ) - (P.lower.eastHeights x : ℤ) := fun x ↦
        Nat.cast_sub (P.lower_eastHeights_le_upper x)
      simp_rw [hsub, Finset.sum_sub_distrib]
    have hu := congrArg (Nat.cast (R := ℤ)) (sum_coords_snd_eq_sum_eastHeights_add P.upper)
    have hl := congrArg (Nat.cast (R := ℤ)) (sum_coords_snd_eq_sum_eastHeights_add P.lower)
    push_cast at hu hl
    rw [Finset.sum_sub_distrib]
    linarith
  let e : Fin (m + 1 + n) ≃ Fin ((m + (n - 1) + 1) + 1) := finCongr (by omega)
  have hsum_e :
      ∑ s : Fin (m + 1 + n),
        (((P.upper.coords s.castSucc).2 : ℤ) - ((P.lower.coords s.castSucc).2 : ℤ)) =
      ∑ r : Fin ((m + (n - 1) + 1) + 1),
        (((P.upper.coords (e.symm r).castSucc).2 : ℤ) -
          ((P.lower.coords (e.symm r).castSucc).2 : ℤ)) :=
    (Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)).symm
  rw [hsum_e, Fin.sum_univ_succ] at harea_z
  have hzero :
      ((P.upper.coords (e.symm 0).castSucc).2 : ℤ) -
        ((P.lower.coords (e.symm 0).castSucc).2 : ℤ) = 0 := by
    rw [show (e.symm 0).castSucc = (0 : Fin (m + 1 + n + 1)) from Fin.ext rfl,
      NEPath.coords_zero, NEPath.coords_zero]
    simp
  rw [hzero, zero_add] at harea_z
  have hterm : ∀ t : Fin (m + (n - 1) + 1),
      ((P.upper.coords (e.symm t.succ).castSucc).2 : ℤ) -
        ((P.lower.coords (e.symm t.succ).castSucc).2 : ℤ) =
      ((delestViennotToMotz P).base.height t : ℤ) + 1 := by
    intro t
    rw [show (e.symm t.succ).castSucc = ⟨t.1 + 1, by omega⟩ from Fin.ext (by simp [e]),
      delestViennotToMotz_height]
    have hlt := P.strict_above ⟨t.1 + 1, by omega⟩
      (by
        change 0 < t.1 + 1
        omega)
      (by
        change t.1 + 1 < m + 1 + n
        omega)
    omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at harea_z
  have hheight_sum : ∑ t : Fin (m + (n - 1) + 1), (delestViennotToMotz P).base.height t =
      (delestViennotToMotz P).intArea := by
    rw [Fin.sum_univ_castSucc, Combinatorics.MotzkinPath.height_last, add_zero,
      LabMotzkinPath.intArea_def]
  rw [← Nat.cast_sum, hheight_sum] at harea_z
  change (P.area : ℤ) = ((delestViennotEquiv m n P).intArea : ℤ) +
      ((m + (n - 1) + 1 : ℕ) : ℤ) at harea_z
  omega

/-- Area identity for the Delest–Viennot bijection over `ℚ`:
`(P.area : ℚ) = (m : ℚ) + (n : ℚ) + (delestViennotEquiv m n P).area`. -/
theorem area_delestViennotEquiv {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    (P.area : ℚ) = (m : ℚ) + (n : ℚ) + (delestViennotEquiv m n P).area := by
  rw [area_delestViennotEquiv_nat, LabMotzkinPath.area_eq_intArea]
  push_cast
  ring

section ExampleParaMotz

/-- Upper path `(N)NNEEENNEE(E)` of the concrete polyomino in $\mathrm{ParaPoly}_{6, 5}$. -/
def exaParaMotzUpperPath : NEPath 6 5 where
  steps := ![.north, .north, .north, .east, .east, .east, .north, .north, .east, .east, .east]
  card_east := by decide

/-- Lower path `(E)EENENENEN(N)` of the concrete polyomino in $\mathrm{ParaPoly}_{6, 5}$. -/
def exaParaMotzLowerPath : NEPath 6 5 where
  steps := ![.east, .east, .east, .north, .east, .north, .east, .north, .east, .north, .north]
  card_east := by decide

/-- Concrete parallelogram polyomino $P \in \mathrm{ParaPoly}_{6, 5}$ with area `18`. -/
def exaParaMotzPolyomino : ParallelogramPolyomino 6 5 where
  upper := exaParaMotzUpperPath
  lower := exaParaMotzLowerPath
  strict_above := by decide

/-- Concrete labelled Motzkin path $w = U U D H^E D U H^N H^E D \in \mathrm{LabMotz}_{5, 4}$. -/
def exaParaMotzPath : LabMotzkinPath 5 4 :=
  LabMotzkinPath.ofStepsAndHeight
    ![.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down]
    ![0, 1, 2, 1, 1, 0, 1, 1, 1, 0]
    rfl rfl
    (by
      intro t
      fin_cases t <;> rfl)
    (by decide)

theorem exaParaMotzPath_steps :
    exaParaMotzPath.steps =
      ![.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down] := rfl

/-- Verification of the Delest–Viennot image `delestViennotEquiv 5 5 exaParaMotzPolyomino =
exaParaMotzPath`, geometric area `exaParaMotzPath.area = 8`, and polyomino area `18 = 5 + 5 + 8`. -/
theorem exaParaMotz_properties :
    delestViennotEquiv 5 5 exaParaMotzPolyomino = exaParaMotzPath ∧
    exaParaMotzPath.twiceArea = 16 ∧
    exaParaMotzPath.intArea = 8 ∧
    exaParaMotzPath.area = 8 ∧
    exaParaMotzPolyomino.area = 18 := by
  have hxi : delestViennotEquiv 5 5 exaParaMotzPolyomino = exaParaMotzPath := by
    ext t
    rw [delestViennotEquiv_apply, delestViennotToMotz_steps]
    change labMotzkinStepOfPair
        (exaParaMotzPolyomino.upper.steps ⟨t.1 + 1, by omega⟩,
         exaParaMotzPolyomino.lower.steps ⟨t.1 + 1, by omega⟩) =
      (![.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down] :
        Fin 9 → LabMotzkinStep) t
    fin_cases t <;> rfl
  have hta : exaParaMotzPath.twiceArea = 16 := by
    rw [LabMotzkinPath.twiceArea_def]
    have hht : ∀ t : Fin 10, exaParaMotzPath.base.height t =
        (![0, 1, 2, 1, 1, 0, 1, 1, 1, 0] : Fin 10 → ℕ) t := by
      intro t
      rw [← hxi, delestViennotEquiv_apply, delestViennotToMotz_height]
      fin_cases t <;> rfl
    simp_rw [hht]
    decide
  have hia : exaParaMotzPath.intArea = 8 := by
    have h2 := exaParaMotzPath.twiceArea_eq_two_mul_intArea
    omega
  have ha : exaParaMotzPath.area = 8 := by
    rw [exaParaMotzPath.area_eq_intArea, hia]
    norm_num
  have hpa : exaParaMotzPolyomino.area = 18 := by
    have hnat := area_delestViennotEquiv_nat exaParaMotzPolyomino
    rw [hxi, hia] at hnat
    exact hnat
  exact ⟨hxi, hta, hia, ha, hpa⟩

end ExampleParaMotz

end DelestViennot

end Papers.arxiv_2409_11811
