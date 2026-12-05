module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# 3-Colored Weighted Motzkin Paths and Area–Weight Correspondence

This module formalizes 3-colored weighted Motzkin paths $\mathcal{W}_n$, their multivariate
weights, the area–depth correspondence, the merged-horizontal variant (`p = 1`), the
generating-function transfer to Jacobi continued fractions, and time-reversal reflection, following
*Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances* by Sen-Peng Eu,
Tung-Shan Fu, and Yuan-Hsun Lo (`arXiv:2406.16401v1`):

1. **Colored steps and paths**: `ColoredMotzkinStep`, height transitions `nextHeight?`, step
   heights `stepHeight`, label bounds `labelBound`, valid paths `WeightedMotzkinPath n`,
   underlying `MotzkinPath n 0 0` (`toMotzkinPath`), and fiber equivalence `equivSigmaMotzkinPath`.
2. **Weights, area bridge, and generating sum**: exponent statistics (`qWeight`, `pWeight`,
   `sWeight`, `tWeight`), area bridge (`tWeight_eq_area`), multiplicative weight (`weight`,
   `weight_eq_pow`), and `sum_weightedMotzkinPath_weight_eq_motzkinWeightSum`.
3. **Merged horizontal steps (`p = 1`) and reflection**: `CombinedMotzkinStep`,
   `CombinedWeightedMotzkinPath`, `mergedHorizEquiv`, `weightedMotzkinPathEquivCombined`,
   `ColoredMotzkinStep.reflect`, and `WeightedMotzkinPath.reflect`.

## Main declarations

* `ColoredMotzkinStep`, `ColoredMotzkinStep.toMotzkinStep`,
  `ColoredMotzkinStep.nextHeight?`, `ColoredMotzkinStep.stepHeight`,
  `ColoredMotzkinStep.labelBound`, `ColoredMotzkinStep.reflect`.
* `WeightedMotzkinPath`, `WeightedMotzkinPath.ext`,
  `WeightedMotzkinPath.toMotzkinPath`,
  `WeightedMotzkinPath.ColoredChoice`,
  `WeightedMotzkinPath.equivSigmaMotzkinPath`,
  `WeightedMotzkinPath.qWeight`, `WeightedMotzkinPath.pWeight`,
  `WeightedMotzkinPath.sWeight`, `WeightedMotzkinPath.tWeight`,
  `WeightedMotzkinPath.area`, `WeightedMotzkinPath.tWeight_eq_area`,
  `WeightedMotzkinPath.weight`, `WeightedMotzkinPath.weight_eq_pow`,
  `WeightedMotzkinPath.reflect`.
* `CombinedMotzkinStep`, `CombinedWeightedMotzkinPath`,
  `mergedHorizEquiv`, `mergeStepPair`,
  `stepEquivCombined`, `nextHeight?_stepEquivCombined`,
  `weightedMotzkinPathEquivCombined`,
  `CombinedWeightedMotzkinPath.weight_weightedMotzkinPathEquivCombined`.
* `sum_weightedMotzkinPath_weight_eq_motzkinWeightSum`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex` (Section 1):
  - Lines 126–129: Motzkin paths, step height, and area (`WeightedMotzkinPath.area`,
    `WeightedMotzkinPath.tWeight_eq_area`).
  - Lines 150–152 and Equation (1.5), lines 155–167: $\mathcal{W}_n$ and step weights
    (`ColoredMotzkinStep`, `WeightedMotzkinPath`, `WeightedMotzkinPath.weight`).
  - Equation (1.6), lines 178–181: `J`-fraction parameters $\gamma_h, \lambda_h$
    (`sum_weightedMotzkinPath_weight_eq_motzkinWeightSum`).
  - Remarks, lines 186–188: combining $H_2^{(h)}$ and $H_3^{(h)}$ when $p$ is omitted
    (`CombinedMotzkinStep`, `CombinedWeightedMotzkinPath`, `mergedHorizEquiv`,
    `weightedMotzkinPathEquivCombined`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16401

open Combinatorics

/-! ### 3-colored Motzkin steps -/

/-- Step types of a 3-colored Motzkin path: up `U`, down `D`, and three horizontal colors
`H₁`, `H₂`, `H₃`. -/
inductive ColoredMotzkinStep : Type
  | up | down | horiz1 | horiz2 | horiz3
  deriving DecidableEq, Repr

namespace ColoredMotzkinStep

/-- Finite enumeration of the five `ColoredMotzkinStep` constructors. -/
instance instFintype : Fintype ColoredMotzkinStep where
  elems := ⟨[ColoredMotzkinStep.up, .down, .horiz1, .horiz2, .horiz3], by decide⟩
  complete s := by cases s <;> simp

/-- Underlying uncolored `MotzkinStep` identifying `horiz1`, `horiz2`, `horiz3` with `.level`. -/
def toMotzkinStep : ColoredMotzkinStep → MotzkinStep
  | .up => .up | .down => .down | .horiz1 => .level | .horiz2 => .level | .horiz3 => .level
@[simp, grind =] theorem toMotzkinStep_up : toMotzkinStep .up = .up := rfl
@[simp, grind =] theorem toMotzkinStep_down : toMotzkinStep .down = .down := rfl
@[simp, grind =] theorem toMotzkinStep_horiz1 : toMotzkinStep .horiz1 = .level := rfl
@[simp, grind =] theorem toMotzkinStep_horiz2 : toMotzkinStep .horiz2 = .level := rfl
@[simp, grind =] theorem toMotzkinStep_horiz3 : toMotzkinStep .horiz3 = .level := rfl

/-- Height transition from starting height `y` along a `ColoredMotzkinStep`. At height `0`,
`down`, `horiz1`, and `horiz2` are disallowed (`none`). -/
def nextHeight? (y : ℕ) : ColoredMotzkinStep → Option ℕ
  | .up => some (y + 1)
  | .down => match y with | 0 => none | y' + 1 => some y'
  | .horiz1 => match y with | 0 => none | _ + 1 => some y
  | .horiz2 => match y with | 0 => none | _ + 1 => some y
  | .horiz3 => some y
@[simp, grind =] theorem nextHeight?_up (y : ℕ) : nextHeight? y .up = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_down_zero : nextHeight? 0 .down = none := rfl
@[simp, grind =] theorem nextHeight?_down_succ (y : ℕ) : nextHeight? (y + 1) .down = some y := rfl
@[simp, grind =] theorem nextHeight?_horiz1_zero : nextHeight? 0 .horiz1 = none := rfl
@[simp, grind =] theorem nextHeight?_horiz1_succ (y : ℕ) :
    nextHeight? (y + 1) .horiz1 = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_horiz2_zero : nextHeight? 0 .horiz2 = none := rfl
@[simp, grind =] theorem nextHeight?_horiz2_succ (y : ℕ) :
    nextHeight? (y + 1) .horiz2 = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_horiz3 (y : ℕ) : nextHeight? y .horiz3 = some y := rfl

/-- Any valid `ColoredMotzkinStep` height transition induces the corresponding `MotzkinStep`
height transition. -/
theorem nextHeight?_eq_some_toMotzkinStep {y y' : ℕ} {s : ColoredMotzkinStep}
    (h : s.nextHeight? y = some y') : s.toMotzkinStep.nextHeight? y = some y' := by
  cases s with
  | up | down | horiz3 => exact h
  | horiz1 | horiz2 => cases y with | zero => simp at h | succ => simpa using h

/-- Maximum $y$-coordinate achieved by a step starting at height `y`: `y + 1` for `up`, and `y`
for all other steps. -/
def stepHeight (y : ℕ) : ColoredMotzkinStep → ℕ | .up => y + 1 | _ => y
@[simp, grind =] theorem stepHeight_up (y : ℕ) : stepHeight y .up = y + 1 := rfl
@[simp, grind =] theorem stepHeight_down (y : ℕ) : stepHeight y .down = y := rfl
@[simp, grind =] theorem stepHeight_horiz1 (y : ℕ) : stepHeight y .horiz1 = y := rfl
@[simp, grind =] theorem stepHeight_horiz2 (y : ℕ) : stepHeight y .horiz2 = y := rfl
@[simp, grind =] theorem stepHeight_horiz3 (y : ℕ) : stepHeight y .horiz3 = y := rfl

/-- Number of rank choices for a step starting at height `y`: `y + 1` for `up`, `y` for
`down`/`horiz1`/`horiz2`, and `1` for `horiz3`. -/
def labelBound (y : ℕ) : ColoredMotzkinStep → ℕ
  | .up => y + 1 | .down => y | .horiz1 => y | .horiz2 => y | .horiz3 => 1
@[simp, grind =] theorem labelBound_up (y : ℕ) : labelBound y .up = y + 1 := rfl
@[simp, grind =] theorem labelBound_down (y : ℕ) : labelBound y .down = y := rfl
@[simp, grind =] theorem labelBound_horiz1 (y : ℕ) : labelBound y .horiz1 = y := rfl
@[simp, grind =] theorem labelBound_horiz2 (y : ℕ) : labelBound y .horiz2 = y := rfl
@[simp, grind =] theorem labelBound_horiz3 (y : ℕ) : labelBound y .horiz3 = 1 := rfl

/-- A `ColoredMotzkinStep` has a positive label bound at height `y` iff its height transition
from `y` succeeds. -/
theorem labelBound_pos_iff_isSome {y : ℕ} {s : ColoredMotzkinStep} :
    0 < s.labelBound y ↔ (s.nextHeight? y).isSome := by
  cases s <;> cases y <;> simp

/-- If `s.labelBound y > 0` and `s.toMotzkinStep.nextHeight? y = some y'`, then
`s.nextHeight? y = some y'`. -/
theorem nextHeight?_eq_some_of_toMotzkinStep_of_pos {y y' : ℕ} {s : ColoredMotzkinStep}
    (hpos : 0 < s.labelBound y) (hm : s.toMotzkinStep.nextHeight? y = some y') :
    s.nextHeight? y = some y' := by
  cases s with
  | up | down | horiz3 => exact hm
  | horiz1 | horiz2 =>
    rcases y with _ | y₀
    · simp at hpos
    · simpa using hm

end ColoredMotzkinStep

/-! ### Weighted 3-colored Motzkin paths -/

/-- A 3-colored weighted Motzkin path of length `n` starting and ending at height `0`, equipped
with rank labels `label i : Fin ((step i).labelBound (height i.castSucc))`. -/
structure WeightedMotzkinPath (n : ℕ) : Type where
  /-- Colored Motzkin step at each position `i : Fin n`. -/
  step : Fin n → ColoredMotzkinStep
  /-- Height profile at vertices `0, 1, ..., n`. -/
  height : Fin (n + 1) → ℕ
  /-- The path starts at height `0`. -/
  height_zero : height 0 = 0
  /-- The path ends at height `0`. -/
  height_last : height (Fin.last n) = 0
  /-- Consecutive heights follow `ColoredMotzkinStep.nextHeight?`. -/
  height_step : ∀ i : Fin n, (step i).nextHeight? (height i.castSucc) = some (height i.succ)
  /-- Rank label attached to step `i`. -/
  label : (i : Fin n) → Fin ((step i).labelBound (height i.castSucc))

namespace WeightedMotzkinPath

private lemma height_eq_of_step_eq_aux {α : Type*} {n : ℕ} (step₁ step₂ : Fin n → α)
    (height₁ height₂ : Fin (n + 1) → ℕ) (next? : α → ℕ → Option ℕ)
    (hz₁ : height₁ 0 = 0) (hz₂ : height₂ 0 = 0)
    (hs₁ : ∀ i : Fin n, next? (step₁ i) (height₁ i.castSucc) = some (height₁ i.succ))
    (hs₂ : ∀ i : Fin n, next? (step₂ i) (height₂ i.castSucc) = some (height₂ i.succ))
    (hstep : step₁ = step₂) : height₁ = height₂ := by
  ext t; rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact hz₁.trans hz₂.symm
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    have h1 := hs₁ ⟨k, hk'⟩; have h2 := hs₂ ⟨k, hk'⟩
    change next? (step₁ ⟨k, hk'⟩) (height₁ ⟨k, _⟩) = some (height₁ ⟨k + 1, hk⟩) at h1
    change next? (step₂ ⟨k, hk'⟩) (height₂ ⟨k, _⟩) = some (height₂ ⟨k + 1, hk⟩) at h2
    rw [congrFun hstep ⟨k, hk'⟩, ih (Nat.lt_trans hk' (Nat.lt_succ_self n))] at h1
    exact Option.some.inj (h1.symm.trans h2)

/-- Equality of step sequences implies equality of height profiles. -/
theorem height_eq_of_step_eq {n : ℕ} {μ₁ μ₂ : WeightedMotzkinPath n}
    (hstep : μ₁.step = μ₂.step) : μ₁.height = μ₂.height :=
  height_eq_of_step_eq_aux μ₁.step μ₂.step μ₁.height μ₂.height (fun s y ↦ s.nextHeight? y)
    μ₁.height_zero μ₂.height_zero μ₁.height_step μ₂.height_step hstep

/-- Two weighted Motzkin paths of the same length are equal iff their step sequences and integer
rank values agree. -/
@[ext]
theorem ext {n : ℕ} {μ₁ μ₂ : WeightedMotzkinPath n} (hstep : μ₁.step = μ₂.step)
    (hlabel : ∀ i : Fin n, (μ₁.label i).val = (μ₂.label i).val) : μ₁ = μ₂ := by
  have hheight : μ₁.height = μ₂.height := height_eq_of_step_eq hstep
  obtain ⟨s₁, ht₁, hz₁, hl₁, hs₁, l₁⟩ := μ₁
  obtain ⟨s₂, ht₂, hz₂, hl₂, hs₂, l₂⟩ := μ₂
  dsimp only at hstep hheight hlabel; subst hstep hheight; congr; funext i; exact Fin.ext (hlabel i)

/-- Decidable equality on `WeightedMotzkinPath n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (WeightedMotzkinPath n) :=
  fun μ₁ μ₂ ↦
    decidable_of_iff (μ₁.step = μ₂.step ∧ ∀ i : Fin n, (μ₁.label i).val = (μ₂.label i).val)
      ⟨fun ⟨hs, hl⟩ ↦ ext hs hl, fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- Recursive builder for `MotzkinPath` from step and height arrays. -/
def toMotzkinPathAux {n : ℕ} (step : Fin n → MotzkinStep)
    (height : Fin (n + 1) → ℕ) (hlast : height (Fin.last n) = 0)
    (hstep : ∀ i : Fin n, (step i).nextHeight? (height i.castSucc) = some (height i.succ)) :
    ∀ (m k : ℕ) (hk : k + m = n), MotzkinPath m (height ⟨k, by omega⟩) 0
  | 0, k, hk => by
    have hkeq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hk
    rw [hkeq, hlast]; exact .nil 0
  | m + 1, k, hk =>
    .cons (step ⟨k, by omega⟩) (hstep ⟨k, by omega⟩)
      (toMotzkinPathAux step height hlast hstep m (k + 1) (by omega))

private lemma step_toMotzkinPathAux {n : ℕ} (step : Fin n → MotzkinStep)
    (height : Fin (n + 1) → ℕ) (hlast : height (Fin.last n) = 0)
    (hstep : ∀ i : Fin n, (step i).nextHeight? (height i.castSucc) = some (height i.succ)) :
    ∀ (m k : ℕ) (hk : k + m = n) (j : Fin m),
      (toMotzkinPathAux step height hlast hstep m k hk).step j = step ⟨k + j.val, by omega⟩
  | 0, _, _, j => j.elim0
  | m + 1, k, hk, j => Fin.cases rfl (fun j' ↦ (MotzkinPath.step_cons_succ _ _ _ j').trans
      ((step_toMotzkinPathAux step height hlast hstep m (k + 1) (by omega) j').trans
        (congrArg step (Fin.ext (by simp; omega))))) j

private lemma height_toMotzkinPathAux {n : ℕ} (step : Fin n → MotzkinStep)
    (height : Fin (n + 1) → ℕ) (hlast : height (Fin.last n) = 0)
    (hstep : ∀ i : Fin n, (step i).nextHeight? (height i.castSucc) = some (height i.succ)) :
    ∀ (m k : ℕ) (hk : k + m = n) (j : Fin (m + 1)),
      (toMotzkinPathAux step height hlast hstep m k hk).height j = height ⟨k + j.val, by omega⟩
  | 0, k, hk, j => by
    have hj : j = 0 := Fin.ext (by omega)
    have hkeq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hk
    subst hj; simp [toMotzkinPathAux, hkeq, hlast]
  | m + 1, k, hk, j => Fin.cases rfl (fun j' ↦ (MotzkinPath.height_cons_succ _ _ _ j').trans
      ((height_toMotzkinPathAux step height hlast hstep m (k + 1) (by omega) j').trans
        (congrArg height (Fin.ext (by simp; omega))))) j

/-- Transport the starting height of a `MotzkinPath` along an equality `j₁ = j₂`. -/
def castStart {n j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinPath n j₁ l) :
    MotzkinPath n j₂ l := h ▸ ω
private lemma step_castStart {n j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinPath n j₁ l)
    (i : Fin n) : (castStart h ω).step i = ω.step i := by subst h; rfl
private lemma height_castStart {n j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinPath n j₁ l)
    (t : Fin (n + 1)) : (castStart h ω).height t = ω.height t := by subst h; rfl

/-- Underlying uncolored `MotzkinPath n 0 0` obtained by forgetting step colors and labels. -/
def toMotzkinPath {n : ℕ} (μ : WeightedMotzkinPath n) : MotzkinPath n 0 0 :=
  castStart (by simpa using μ.height_zero)
    (toMotzkinPathAux (fun i ↦ (μ.step i).toMotzkinStep) μ.height μ.height_last
      (fun i ↦ ColoredMotzkinStep.nextHeight?_eq_some_toMotzkinStep (μ.height_step i)) n 0
      (Nat.zero_add n))
@[simp, grind =] theorem step_toMotzkinPath {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.toMotzkinPath.step i = (μ.step i).toMotzkinStep := by
  rw [toMotzkinPath, step_castStart]
  exact (step_toMotzkinPathAux _ μ.height μ.height_last _ n 0 (Nat.zero_add n) i).trans (by simp)
@[simp, grind =] theorem height_toMotzkinPath {n : ℕ} (μ : WeightedMotzkinPath n)
    (t : Fin (n + 1)) : μ.toMotzkinPath.height t = μ.height t := by
  rw [toMotzkinPath, height_castStart]
  exact (height_toMotzkinPathAux _ μ.height μ.height_last _ n 0 (Nat.zero_add n) t).trans (by simp)

/-- Fiber of colored step + rank label choices lying over an uncolored `MotzkinStep` at
starting height `y`. -/
abbrev ColoredChoice (m : MotzkinStep) (y : ℕ) : Type :=
  { p : (s : ColoredMotzkinStep) × Fin (s.labelBound y) //
    ColoredMotzkinStep.toMotzkinStep p.1 = m }

namespace ColoredChoice

/-- Decidable equality on the colored step fiber `ColoredChoice m y`. -/
instance instDecidableEq (m : MotzkinStep) (y : ℕ) : DecidableEq (ColoredChoice m y) :=
  inferInstanceAs (DecidableEq { p : (s : ColoredMotzkinStep) × Fin (s.labelBound y) //
    ColoredMotzkinStep.toMotzkinStep p.1 = m })

/-- Finite enumeration of the colored step fiber `ColoredChoice m y`. -/
instance instFintype (m : MotzkinStep) (y : ℕ) : Fintype (ColoredChoice m y) :=
  inferInstanceAs (Fintype { p : (s : ColoredMotzkinStep) × Fin (s.labelBound y) //
    ColoredMotzkinStep.toMotzkinStep p.1 = m })

/-- Up-step choices at starting height `y` biject with `Fin (y + 1)`. -/
def equivUp (y : ℕ) : ColoredChoice .up y ≃ Fin (y + 1) where
  toFun
    | ⟨⟨.up, r⟩, _⟩ => r
    | ⟨⟨.down, _⟩, h⟩ | ⟨⟨.horiz1, _⟩, h⟩ | ⟨⟨.horiz2, _⟩, h⟩ | ⟨⟨.horiz3, _⟩, h⟩ =>
      False.elim (by cases h)
  invFun r := ⟨⟨.up, r⟩, rfl⟩
  left_inv c := by rcases c with ⟨⟨s, _⟩, h⟩; cases s <;> first | rfl | cases h
  right_inv _ := rfl

/-- Down-step choices at starting height `y` biject with `Fin y`. -/
def equivDown (y : ℕ) : ColoredChoice .down y ≃ Fin y where
  toFun
    | ⟨⟨.down, r⟩, _⟩ => r
    | ⟨⟨.up, _⟩, h⟩ | ⟨⟨.horiz1, _⟩, h⟩ | ⟨⟨.horiz2, _⟩, h⟩ | ⟨⟨.horiz3, _⟩, h⟩ =>
      False.elim (by cases h)
  invFun r := ⟨⟨.down, r⟩, rfl⟩
  left_inv c := by rcases c with ⟨⟨s, _⟩, h⟩; cases s <;> first | rfl | cases h
  right_inv _ := rfl

/-- Level-step choices at starting height `y` biject with `Fin y ⊕ Fin y ⊕ Fin 1`. -/
def equivLevel (y : ℕ) : ColoredChoice .level y ≃ Fin y ⊕ Fin y ⊕ Fin 1 where
  toFun
    | ⟨⟨.horiz1, r⟩, _⟩ => Sum.inl r
    | ⟨⟨.horiz2, r⟩, _⟩ => Sum.inr (Sum.inl r)
    | ⟨⟨.horiz3, r⟩, _⟩ => Sum.inr (Sum.inr r)
    | ⟨⟨.up, _⟩, h⟩ | ⟨⟨.down, _⟩, h⟩ => False.elim (by cases h)
  invFun
    | Sum.inl r => ⟨⟨.horiz1, r⟩, rfl⟩
    | Sum.inr (Sum.inl r) => ⟨⟨.horiz2, r⟩, rfl⟩
    | Sum.inr (Sum.inr r) => ⟨⟨.horiz3, r⟩, rfl⟩
  left_inv c := by rcases c with ⟨⟨s, _⟩, h⟩; cases s <;> first | rfl | cases h
  right_inv x := by rcases x with _ | _ | _ <;> rfl

end ColoredChoice

private lemma coloredChoice_heq {n : ℕ} {ω₁ ω₂ : MotzkinPath n 0 0} (hω : ω₁ = ω₂)
    (f₁ : (i : Fin n) → ColoredChoice (ω₁.step i) (ω₁.height i.castSucc))
    (f₂ : (i : Fin n) → ColoredChoice (ω₂.step i) (ω₂.height i.castSucc))
    (hval : ∀ i : Fin n, (f₁ i).1.1 = (f₂ i).1.1 ∧ (f₁ i).1.2.val = (f₂ i).1.2.val) :
    HEq f₁ f₂ := by
  subst hω; refine heq_of_eq (funext fun i ↦ ?_)
  have ⟨hs, hv⟩ := hval i
  rcases h1 : f₁ i with ⟨⟨s₁, r₁⟩, _⟩; rcases h2 : f₂ i with ⟨⟨s₂, r₂⟩, _⟩
  rw [h1, h2] at hs hv; dsimp only at hs hv; subst hs
  have hr : r₁ = r₂ := Fin.ext hv; subst hr; rfl

/-- Canonical fiber equivalence identifying `WeightedMotzkinPath n` with choices of colored
steps and labels lying over each uncolored `MotzkinPath n 0 0`. -/
def equivSigmaMotzkinPath (n : ℕ) :
    WeightedMotzkinPath n ≃
      Σ ω : MotzkinPath n 0 0, (i : Fin n) → ColoredChoice (ω.step i) (ω.height i.castSucc) where
  toFun μ :=
    ⟨μ.toMotzkinPath, fun i ↦
      ⟨⟨μ.step i, (μ.label i).cast (by rw [μ.height_toMotzkinPath i.castSucc])⟩,
        (μ.step_toMotzkinPath i).symm⟩⟩
  invFun p :=
    { step := fun i ↦ (p.2 i).1.1, height := p.1.height
      height_zero := p.1.height_zero, height_last := p.1.height_last
      height_step := fun i ↦
        ColoredMotzkinStep.nextHeight?_eq_some_of_toMotzkinStep_of_pos
          (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ (p.2 i).1.2))
          ((p.2 i).2.symm ▸ p.1.nextHeight?_height_castSucc i)
      label := fun i ↦ (p.2 i).1.2 }
  left_inv _ := ext (funext fun _ ↦ rfl) fun _ ↦ rfl
  right_inv p := by
    obtain ⟨ω, f⟩ := p
    let μ' : WeightedMotzkinPath n :=
      { step := fun i ↦ (f i).1.1, height := ω.height
        height_zero := ω.height_zero, height_last := ω.height_last
        height_step := fun i ↦ ColoredMotzkinStep.nextHeight?_eq_some_of_toMotzkinStep_of_pos
          (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ (f i).1.2))
          ((f i).2.symm ▸ ω.nextHeight?_height_castSucc i)
        label := fun i ↦ (f i).1.2 }
    have hω : μ'.toMotzkinPath = ω :=
      MotzkinPath.step_injective (funext fun i ↦ (μ'.step_toMotzkinPath i).trans (f i).2)
    exact Sigma.ext hω (coloredChoice_heq hω _ _ fun _ ↦ ⟨rfl, rfl⟩)

/-- Finite enumeration of `WeightedMotzkinPath n` via `equivSigmaMotzkinPath`. -/
instance instFintype (n : ℕ) : Fintype (WeightedMotzkinPath n) :=
  Fintype.ofEquiv _ (equivSigmaMotzkinPath n).symm

/-- The `q`-exponent contributed by step `i` of a weighted Motzkin path. -/
def stepQWeight {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) : ℕ :=
  let h := (μ.step i).stepHeight (μ.height i.castSucc); let r := (μ.label i).val
  match μ.step i with
  | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz2 => h + r | .horiz3 => 2 * h
theorem stepQWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.stepQWeight i =
      let h := (μ.step i).stepHeight (μ.height i.castSucc); let r := (μ.label i).val
      match μ.step i with
      | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz2 => h + r
      | .horiz3 => 2 * h := rfl

/-- Total `q`-exponent of a weighted Motzkin path. -/
def qWeight {n : ℕ} (μ : WeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepQWeight i
/-- Definitional expansion of `WeightedMotzkinPath.qWeight` as the sum of step `q`-exponents. -/
theorem qWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.qWeight = ∑ i : Fin n, μ.stepQWeight i := rfl

/-- The `p`-exponent contributed by step `i` (`1` for `horiz3`, `0` otherwise). -/
def stepPWeight {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) : ℕ :=
  match μ.step i with | .horiz3 => 1 | _ => 0
theorem stepPWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.stepPWeight i = match μ.step i with | .horiz3 => 1 | _ => 0 := rfl
/-- Total `p`-exponent of a weighted Motzkin path (number of `H₃` steps). -/
def pWeight {n : ℕ} (μ : WeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepPWeight i
/-- Definitional expansion of `WeightedMotzkinPath.pWeight` as the sum of step `p`-exponents. -/
theorem pWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.pWeight = ∑ i : Fin n, μ.stepPWeight i := rfl

/-- The `s`-exponent contributed by step `i` (`1` for `up` or `horiz1`, `0` otherwise). -/
def stepSWeight {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) : ℕ :=
  match μ.step i with | .up => 1 | .horiz1 => 1 | _ => 0
theorem stepSWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.stepSWeight i = match μ.step i with | .up => 1 | .horiz1 => 1 | _ => 0 := rfl
/-- Total `s`-exponent of a weighted Motzkin path (number of `U` and `H₁` steps). -/
def sWeight {n : ℕ} (μ : WeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepSWeight i
/-- Definitional expansion of `WeightedMotzkinPath.sWeight` as the sum of step `s`-exponents. -/
theorem sWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.sWeight = ∑ i : Fin n, μ.stepSWeight i := rfl

/-- The `t`-exponent contributed by step `i`. -/
def stepTWeight {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) : ℕ :=
  let h := (μ.step i).stepHeight (μ.height i.castSucc)
  match μ.step i with
  | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz2 => h | .horiz3 => h
theorem stepTWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.stepTWeight i =
      let h := (μ.step i).stepHeight (μ.height i.castSucc)
      match μ.step i with
      | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz2 => h | .horiz3 => h := rfl
/-- Total `t`-exponent of a weighted Motzkin path. -/
def tWeight {n : ℕ} (μ : WeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepTWeight i
/-- Definitional expansion of `WeightedMotzkinPath.tWeight` as the sum of step `t`-exponents. -/
theorem tWeight_def {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.tWeight = ∑ i : Fin n, μ.stepTWeight i := rfl

/-- The area under a weighted Motzkin path, equal to the sum of starting heights. -/
def area {n : ℕ} (μ : WeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.height i.castSucc
/-- Definitional expansion of `WeightedMotzkinPath.area` as the sum of starting heights. -/
theorem area_def {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.area = ∑ i : Fin n, μ.height i.castSucc := rfl

/-- **Area–depth weight bridge**: `μ.tWeight = μ.area`. -/
theorem tWeight_eq_area {n : ℕ} (μ : WeightedMotzkinPath n) : μ.tWeight = μ.area := by
  let tri : ℕ → ℕ := fun m ↦ ∑ k ∈ Finset.range (m + 1), k
  have htri_succ : ∀ m : ℕ, tri (m + 1) = tri m + (m + 1) :=
    fun m ↦ Finset.sum_range_succ (fun k ↦ k) (m + 1)
  have hstep : ∀ i : Fin n,
      μ.stepTWeight i + tri (μ.height i.castSucc) =
        μ.height i.castSucc + tri (μ.height i.succ) := by
    intro i; have hs := μ.height_step i
    cases hst : μ.step i <;> simp only [stepTWeight, hst, ColoredMotzkinStep.stepHeight]
    · simp only [hst, ColoredMotzkinStep.nextHeight?_up, Option.some.injEq] at hs
      rw [← hs, htri_succ]; omega
    · cases hy : μ.height i.castSucc with
      | zero => simp [hst, hy] at hs
      | succ y' =>
        simp only [hst, hy, ColoredMotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
        rw [← hs, htri_succ]; omega
    · cases hy : μ.height i.castSucc with
      | zero => simp [hst, hy] at hs
      | succ y' =>
        simp only [hst, hy, ColoredMotzkinStep.nextHeight?_horiz1_succ, Option.some.injEq] at hs
        rw [← hs]
    · cases hy : μ.height i.castSucc with
      | zero => simp [hst, hy] at hs
      | succ y' =>
        simp only [hst, hy, ColoredMotzkinStep.nextHeight?_horiz2_succ, Option.some.injEq] at hs
        rw [← hs]
    · simp only [hst, ColoredMotzkinStep.nextHeight?_horiz3, Option.some.injEq] at hs; rw [← hs]
  have hsum : μ.tWeight + ∑ i : Fin n, tri (μ.height i.castSucc) =
      μ.area + ∑ i : Fin n, tri (μ.height i.succ) := by
    rw [tWeight_def, area_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hstep i
  have htele : ∑ i : Fin n, tri (μ.height i.castSucc) = ∑ i : Fin n, tri (μ.height i.succ) := by
    rcases n with _ | m
    · simp
    · have h1 := Fin.sum_univ_castSucc (fun j : Fin (m + 2) ↦ tri (μ.height j))
      have h2 := Fin.sum_univ_succ (fun j : Fin (m + 2) ↦ tri (μ.height j))
      simp only [μ.height_zero, μ.height_last, tri, Finset.sum_range_one, add_zero, zero_add]
        at h1 h2
      exact h1.symm.trans h2
  omega

/-- Multivariate weight `ω(x_i)` of step `i` in a commutative semiring `R`. -/
def stepWeight {R : Type*} [CommSemiring R] (q p s t : R)
    {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) : R :=
  let h := (μ.step i).stepHeight (μ.height i.castSucc); let r := (μ.label i).val
  match μ.step i with
  | .up => s * t ^ (2 * h - 1) * q ^ r | .down => q ^ (2 * h - 1 + r)
  | .horiz1 => s * t ^ h * q ^ (h + r) | .horiz2 => t ^ h * q ^ (h + r)
  | .horiz3 => p * t ^ h * q ^ (2 * h)

/-- Step-by-step multivariate weight `∏ i, μ.stepWeight q p s t i` of a weighted Motzkin path. -/
def weight {R : Type*} [CommSemiring R] (q p s t : R) {n : ℕ}
    (μ : WeightedMotzkinPath n) : R := ∏ i : Fin n, μ.stepWeight q p s t i
/-- Definitional expansion of `WeightedMotzkinPath.weight` as a product over step weights. -/
theorem weight_def {R : Type*} [CommSemiring R] (q p s t : R) {n : ℕ}
    (μ : WeightedMotzkinPath n) : μ.weight q p s t = ∏ i : Fin n, μ.stepWeight q p s t i := rfl

/-- Step-weight factorization into `q`, `p`, `s`, `t` powers. -/
theorem stepWeight_eq_pow {R : Type*} [CommSemiring R] (q p s t : R) {n : ℕ}
    (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.stepWeight q p s t i =
      q ^ μ.stepQWeight i * p ^ μ.stepPWeight i * s ^ μ.stepSWeight i * t ^ μ.stepTWeight i := by
  cases hst : μ.step i <;>
    simp only [stepWeight, stepQWeight, stepPWeight, stepSWeight, stepTWeight, hst,
      pow_zero, pow_one, mul_one] <;> ring

/-- Path-weight factorization: `μ.weight q p s t = q ^ μ.qWeight * p ^ μ.pWeight *
s ^ μ.sWeight * t ^ μ.tWeight`. -/
theorem weight_eq_pow {R : Type*} [CommSemiring R] (q p s t : R) {n : ℕ}
    (μ : WeightedMotzkinPath n) :
    μ.weight q p s t = q ^ μ.qWeight * p ^ μ.pWeight * s ^ μ.sWeight * t ^ μ.tWeight := by
  rw [weight_def, qWeight_def, pWeight_def, sWeight_def, tWeight_def]
  simp_rw [stepWeight_eq_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end WeightedMotzkinPath

/-! ### Merged horizontal steps (`H₂` and `H₃` combined when `p = 1`) -/

/-- Step types of a 2-colored-horizontal Motzkin path merging `H₂` and `H₃` into `horiz23`. -/
inductive CombinedMotzkinStep : Type
  | up | down | horiz1 | horiz23
  deriving DecidableEq, Repr

namespace CombinedMotzkinStep

/-- Height transition from starting height `y` along a `CombinedMotzkinStep`. At height `0`,
`down` and `horiz1` are disallowed (`none`). -/
def nextHeight? (y : ℕ) : CombinedMotzkinStep → Option ℕ
  | .up => some (y + 1)
  | .down => match y with | 0 => none | y' + 1 => some y'
  | .horiz1 => match y with | 0 => none | _ + 1 => some y
  | .horiz23 => some y
@[simp, grind =] theorem nextHeight?_up (y : ℕ) : nextHeight? y .up = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_down_zero : nextHeight? 0 .down = none := rfl
@[simp, grind =] theorem nextHeight?_down_succ (y : ℕ) : nextHeight? (y + 1) .down = some y := rfl
@[simp, grind =] theorem nextHeight?_horiz1_zero : nextHeight? 0 .horiz1 = none := rfl
@[simp, grind =] theorem nextHeight?_horiz1_succ (y : ℕ) :
    nextHeight? (y + 1) .horiz1 = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_horiz23 (y : ℕ) : nextHeight? y .horiz23 = some y := rfl

/-- Maximum $y$-coordinate achieved by a `CombinedMotzkinStep` starting at height `y`: `y + 1`
for `up`, and `y` for all other steps. -/
def stepHeight (y : ℕ) : CombinedMotzkinStep → ℕ | .up => y + 1 | _ => y
@[simp, grind =] theorem stepHeight_up (y : ℕ) : stepHeight y .up = y + 1 := rfl
@[simp, grind =] theorem stepHeight_down (y : ℕ) : stepHeight y .down = y := rfl
@[simp, grind =] theorem stepHeight_horiz1 (y : ℕ) : stepHeight y .horiz1 = y := rfl
@[simp, grind =] theorem stepHeight_horiz23 (y : ℕ) : stepHeight y .horiz23 = y := rfl

/-- Number of rank choices for a `CombinedMotzkinStep` starting at height `y`. -/
def labelBound (y : ℕ) : CombinedMotzkinStep → ℕ
  | .up => y + 1 | .down => y | .horiz1 => y | .horiz23 => y + 1
@[simp, grind =] theorem labelBound_up (y : ℕ) : labelBound y .up = y + 1 := rfl
@[simp, grind =] theorem labelBound_down (y : ℕ) : labelBound y .down = y := rfl
@[simp, grind =] theorem labelBound_horiz1 (y : ℕ) : labelBound y .horiz1 = y := rfl
@[simp, grind =] theorem labelBound_horiz23 (y : ℕ) : labelBound y .horiz23 = y + 1 := rfl

/-- Forgetful projection from `ColoredMotzkinStep` merging `horiz2` and `horiz3` into
`horiz23`. -/
def ofColored : ColoredMotzkinStep → CombinedMotzkinStep
  | .up => .up | .down => .down | .horiz1 => .horiz1
  | .horiz2 => .horiz23 | .horiz3 => .horiz23
@[simp, grind =] theorem ofColored_up : ofColored .up = .up := rfl
@[simp, grind =] theorem ofColored_down : ofColored .down = .down := rfl
@[simp, grind =] theorem ofColored_horiz1 : ofColored .horiz1 = .horiz1 := rfl
@[simp, grind =] theorem ofColored_horiz2 : ofColored .horiz2 = .horiz23 := rfl
@[simp, grind =] theorem ofColored_horiz3 : ofColored .horiz3 = .horiz23 := rfl

end CombinedMotzkinStep

/-- Weighted Motzkin path of length `n` with `H₂` and `H₃` merged into `horiz23` (`p = 1`). -/
structure CombinedWeightedMotzkinPath (n : ℕ) : Type where
  /-- Step type at each position `i : Fin n`. -/
  step : Fin n → CombinedMotzkinStep
  /-- Height profile at vertices `0, 1, ..., n`. -/
  height : Fin (n + 1) → ℕ
  /-- The path starts at height `0`. -/
  height_zero : height 0 = 0
  /-- The path ends at height `0`. -/
  height_last : height (Fin.last n) = 0
  /-- Consecutive heights follow `CombinedMotzkinStep.nextHeight?`. -/
  height_step : ∀ i : Fin n, (step i).nextHeight? (height i.castSucc) = some (height i.succ)
  /-- Rank label attached to step `i`. -/
  label : (i : Fin n) → Fin ((step i).labelBound (height i.castSucc))

namespace CombinedWeightedMotzkinPath

/-- Equality of step sequences implies equality of height profiles. -/
theorem height_eq_of_step_eq {n : ℕ} {μ₁ μ₂ : CombinedWeightedMotzkinPath n}
    (hstep : μ₁.step = μ₂.step) : μ₁.height = μ₂.height :=
  WeightedMotzkinPath.height_eq_of_step_eq_aux μ₁.step μ₂.step μ₁.height μ₂.height
    (fun s y ↦ s.nextHeight? y) μ₁.height_zero μ₂.height_zero μ₁.height_step μ₂.height_step hstep

/-- Two combined weighted Motzkin paths of length `n` are equal iff their steps and label values
agree. -/
@[ext]
theorem ext {n : ℕ} {μ₁ μ₂ : CombinedWeightedMotzkinPath n} (hstep : μ₁.step = μ₂.step)
    (hlabel : ∀ i : Fin n, (μ₁.label i).val = (μ₂.label i).val) : μ₁ = μ₂ := by
  have hheight : μ₁.height = μ₂.height := height_eq_of_step_eq hstep
  obtain ⟨s₁, ht₁, hz₁, hl₁, hs₁, l₁⟩ := μ₁
  obtain ⟨s₂, ht₂, hz₂, hl₂, hs₂, l₂⟩ := μ₂
  dsimp only at hstep hheight hlabel; subst hstep hheight; congr; funext i; exact Fin.ext (hlabel i)

/-- The `q`-exponent contributed by step `i` of a combined weighted Motzkin path. -/
def stepQWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) : ℕ :=
  let h := (μ.step i).stepHeight (μ.height i.castSucc); let r := (μ.label i).val
  match μ.step i with
  | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz23 => h + r
theorem stepQWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) :
    μ.stepQWeight i =
      let h := (μ.step i).stepHeight (μ.height i.castSucc); let r := (μ.label i).val
      match μ.step i with
      | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz23 => h + r := rfl
/-- Total `q`-exponent of a combined weighted Motzkin path. -/
def qWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepQWeight i
/-- Definitional expansion of `CombinedWeightedMotzkinPath.qWeight`. -/
theorem qWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) :
    μ.qWeight = ∑ i : Fin n, μ.stepQWeight i := rfl

/-- The `s`-exponent contributed by step `i` (`1` for `up` or `horiz1`, `0` otherwise). -/
def stepSWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) : ℕ :=
  match μ.step i with | .up => 1 | .horiz1 => 1 | _ => 0
theorem stepSWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) :
    μ.stepSWeight i = match μ.step i with | .up => 1 | .horiz1 => 1 | _ => 0 := rfl
/-- Total `s`-exponent of a combined weighted Motzkin path. -/
def sWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepSWeight i
/-- Definitional expansion of `CombinedWeightedMotzkinPath.sWeight`. -/
theorem sWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) :
    μ.sWeight = ∑ i : Fin n, μ.stepSWeight i := rfl

/-- The `t`-exponent contributed by step `i`. -/
def stepTWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) : ℕ :=
  let h := (μ.step i).stepHeight (μ.height i.castSucc)
  match μ.step i with | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz23 => h
theorem stepTWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) (i : Fin n) :
    μ.stepTWeight i =
      let h := (μ.step i).stepHeight (μ.height i.castSucc)
      match μ.step i with | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz23 => h := rfl
/-- Total `t`-exponent of a combined weighted Motzkin path. -/
def tWeight {n : ℕ} (μ : CombinedWeightedMotzkinPath n) : ℕ := ∑ i : Fin n, μ.stepTWeight i
/-- Definitional expansion of `CombinedWeightedMotzkinPath.tWeight`. -/
theorem tWeight_def {n : ℕ} (μ : CombinedWeightedMotzkinPath n) :
    μ.tWeight = ∑ i : Fin n, μ.stepTWeight i := rfl

/-- Multivariate weight `(q, s, t)` of a combined weighted Motzkin path (`p = 1`). -/
def weight {R : Type*} [CommSemiring R] (q s t : R) {n : ℕ}
    (μ : CombinedWeightedMotzkinPath n) : R := q ^ μ.qWeight * s ^ μ.sWeight * t ^ μ.tWeight
/-- Definitional expansion of `CombinedWeightedMotzkinPath.weight`. -/
theorem weight_def {R : Type*} [CommSemiring R] (q s t : R) {n : ℕ}
    (μ : CombinedWeightedMotzkinPath n) :
    μ.weight q s t = q ^ μ.qWeight * s ^ μ.sWeight * t ^ μ.tWeight := rfl

end CombinedWeightedMotzkinPath

/-- At starting height `y`, the colored steps `H₂^(y)` (label `r < y`) and `H₃^(y)` (label `0`)
biject canonically with `Fin (y + 1)` via the `q`-offset `d ∈ {0, ..., y}`. -/
def mergedHorizEquiv (y : ℕ) :
    { p : (s : ColoredMotzkinStep) × Fin (s.labelBound y) //
      p.1 = .horiz2 ∨ p.1 = .horiz3 } ≃ Fin (y + 1) where
  toFun
    | ⟨⟨.horiz2, r⟩, _⟩ => ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    | ⟨⟨.horiz3, _⟩, _⟩ => ⟨y, Nat.lt_succ_self y⟩
    | ⟨⟨.up, _⟩, h⟩ | ⟨⟨.down, _⟩, h⟩ | ⟨⟨.horiz1, _⟩, h⟩ =>
      False.elim (by rcases h with h | h <;> cases h)
  invFun d :=
    if hd : d.val < y then ⟨⟨.horiz2, ⟨d.val, hd⟩⟩, Or.inl rfl⟩
    else ⟨⟨.horiz3, ⟨0, Nat.one_pos⟩⟩, Or.inr rfl⟩
  left_inv p := by
    rcases p with ⟨⟨s, r⟩, h⟩
    cases s with
    | up | down | horiz1 => rcases h with h | h <;> cases h
    | horiz2 => dsimp only; have hr : r.val < y := r.isLt; rw [dite_eq_left hr]
    | horiz3 =>
      dsimp only; rw [dite_eq_right (lt_irrefl y)]
      have hr : r = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hr; rfl
  right_inv d := by
    dsimp only; split_ifs with hd
    · rfl
    · ext; exact (Nat.le_antisymm (Nat.lt_succ_iff.mp d.isLt) (not_lt.mp hd)).symm

/-- Step-level forward map merging `(horiz2, r)` and `(horiz3, 0)` into `(horiz23, d)`. -/
def mergeStepPair (y : ℕ) :
    ((s : ColoredMotzkinStep) × Fin (s.labelBound y)) →
      ((c : CombinedMotzkinStep) × Fin (c.labelBound y))
  | ⟨.up, r⟩ => ⟨.up, r⟩ | ⟨.down, r⟩ => ⟨.down, r⟩ | ⟨.horiz1, r⟩ => ⟨.horiz1, r⟩
  | ⟨.horiz2, r⟩ => ⟨.horiz23, mergedHorizEquiv y ⟨⟨.horiz2, r⟩, Or.inl rfl⟩⟩
  | ⟨.horiz3, r⟩ => ⟨.horiz23, mergedHorizEquiv y ⟨⟨.horiz3, r⟩, Or.inr rfl⟩⟩

/-- Step-level equivalence merging `(horiz2, r)` and `(horiz3, 0)` into `(horiz23, d)`. -/
def stepEquivCombined (y : ℕ) :
    ((s : ColoredMotzkinStep) × Fin (s.labelBound y)) ≃
      ((c : CombinedMotzkinStep) × Fin (c.labelBound y)) where
  toFun := mergeStepPair y
  invFun
    | ⟨.up, r⟩ => ⟨.up, r⟩ | ⟨.down, r⟩ => ⟨.down, r⟩ | ⟨.horiz1, r⟩ => ⟨.horiz1, r⟩
    | ⟨.horiz23, d⟩ => ((mergedHorizEquiv y).symm d).1
  left_inv p := by
    rcases p with ⟨s, r⟩; cases s with
    | up | down | horiz1 => rfl
    | horiz2 =>
      exact congrArg Subtype.val ((mergedHorizEquiv y).left_inv ⟨⟨.horiz2, r⟩, Or.inl rfl⟩)
    | horiz3 =>
      exact congrArg Subtype.val ((mergedHorizEquiv y).left_inv ⟨⟨.horiz3, r⟩, Or.inr rfl⟩)
  right_inv q := by
    rcases q with ⟨c, d⟩; cases c with
    | up | down | horiz1 => rfl
    | horiz23 =>
      dsimp only; set p := (mergedHorizEquiv y).symm d
      have happ : mergedHorizEquiv y p = d := (mergedHorizEquiv y).apply_symm_apply d
      rcases p with ⟨⟨s, r⟩, hsp⟩; dsimp only at hsp happ
      rcases hsp with hs_eq | hs_eq <;>
        (subst hs_eq; exact congrArg
          (fun x ↦ (⟨.horiz23, x⟩ : (c : CombinedMotzkinStep) × Fin (c.labelBound y))) happ)

/-- Height-transition preservation along `stepEquivCombined`. -/
theorem nextHeight?_stepEquivCombined {y y' : ℕ}
    (p : (s : ColoredMotzkinStep) × Fin (s.labelBound y)) :
    (stepEquivCombined y p).1.nextHeight? y = some y' ↔ p.1.nextHeight? y = some y' := by
  rcases p with ⟨s, r⟩
  cases s with
  | up | down | horiz1 => rfl
  | horiz2 =>
    cases y with | zero => exact Fin.elim0 r | succ => simp [stepEquivCombined, mergeStepPair]
  | horiz3 => simp [stepEquivCombined, mergeStepPair]

/-- Canonical equivalence identifying `WeightedMotzkinPath n` with `CombinedWeightedMotzkinPath n`
by merging `H₂^(h)` and `H₃^(h)` into `horiz23^(h)`. -/
def weightedMotzkinPathEquivCombined (n : ℕ) :
    WeightedMotzkinPath n ≃ CombinedWeightedMotzkinPath n where
  toFun μ :=
    { step := fun i ↦ (stepEquivCombined (μ.height i.castSucc) ⟨μ.step i, μ.label i⟩).1
      height := μ.height, height_zero := μ.height_zero, height_last := μ.height_last
      height_step := fun i ↦
        (nextHeight?_stepEquivCombined ⟨μ.step i, μ.label i⟩).mpr (μ.height_step i)
      label := fun i ↦ (stepEquivCombined (μ.height i.castSucc) ⟨μ.step i, μ.label i⟩).2 }
  invFun ν :=
    { step := fun i ↦
        ((stepEquivCombined (ν.height i.castSucc)).symm ⟨ν.step i, ν.label i⟩).1
      height := ν.height, height_zero := ν.height_zero, height_last := ν.height_last
      height_step := fun i ↦ by
        have hb := nextHeight?_stepEquivCombined (y' := ν.height i.succ)
          ((stepEquivCombined (ν.height i.castSucc)).symm ⟨ν.step i, ν.label i⟩)
        rw [(stepEquivCombined (ν.height i.castSucc)).apply_symm_apply] at hb
        exact hb.mp (ν.height_step i)
      label := fun i ↦
        ((stepEquivCombined (ν.height i.castSucc)).symm ⟨ν.step i, ν.label i⟩).2 }
  left_inv μ := WeightedMotzkinPath.ext
    (funext fun i ↦ congrArg Sigma.fst
      ((stepEquivCombined (μ.height i.castSucc)).left_inv ⟨μ.step i, μ.label i⟩))
    fun i ↦ congrArg (fun p : (s : ColoredMotzkinStep) × Fin (s.labelBound _) ↦ p.2.val)
      ((stepEquivCombined (μ.height i.castSucc)).left_inv ⟨μ.step i, μ.label i⟩)
  right_inv ν := CombinedWeightedMotzkinPath.ext
    (funext fun i ↦ congrArg Sigma.fst
      ((stepEquivCombined (ν.height i.castSucc)).right_inv ⟨ν.step i, ν.label i⟩))
    fun i ↦ congrArg (fun p : (c : CombinedMotzkinStep) × Fin (c.labelBound _) ↦ p.2.val)
      ((stepEquivCombined (ν.height i.castSucc)).right_inv ⟨ν.step i, ν.label i⟩)

private lemma stepQWeight_merge (y : ℕ) (p : (s : ColoredMotzkinStep) × Fin (s.labelBound y)) :
    (let q := mergeStepPair y p; let h := q.1.stepHeight y; let r := q.2.val
     match q.1 with | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz23 => h + r) =
    (let h := p.1.stepHeight y; let r := p.2.val
     match p.1 with
     | .up => r | .down => 2 * h - 1 + r | .horiz1 => h + r | .horiz2 => h + r
     | .horiz3 => 2 * h) := by
  rcases p with ⟨s, r⟩
  cases s with
  | up | down | horiz1 | horiz2 => rfl
  | horiz3 =>
    simp only [mergeStepPair, CombinedMotzkinStep.stepHeight, ColoredMotzkinStep.stepHeight,
      mergedHorizEquiv, Equiv.coe_fn_mk]; ring

private lemma stepSWeight_merge (y : ℕ) (p : (s : ColoredMotzkinStep) × Fin (s.labelBound y)) :
    (match (mergeStepPair y p).1 with | .up => 1 | .horiz1 => 1 | _ => 0) =
    (match p.1 with | .up => 1 | .horiz1 => 1 | _ => 0) := by
  rcases p with ⟨s, _⟩; cases s <;> rfl

private lemma stepTWeight_merge (y : ℕ) (p : (s : ColoredMotzkinStep) × Fin (s.labelBound y)) :
    (let q := mergeStepPair y p; let h := q.1.stepHeight y
     match q.1 with | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz23 => h) =
    (let h := p.1.stepHeight y
     match p.1 with
     | .up => 2 * h - 1 | .down => 0 | .horiz1 => h | .horiz2 => h | .horiz3 => h) := by
  rcases p with ⟨s, _⟩; cases s <;> rfl

/-- Merging `H₂` and `H₃` via `weightedMotzkinPathEquivCombined` preserves `qWeight`. -/
@[simp, grind =] theorem qWeight_weightedMotzkinPathEquivCombined {n : ℕ}
    (μ : WeightedMotzkinPath n) : (weightedMotzkinPathEquivCombined n μ).qWeight = μ.qWeight :=
  Finset.sum_congr rfl fun i _ ↦ stepQWeight_merge (μ.height i.castSucc) ⟨μ.step i, μ.label i⟩

/-- Merging `H₂` and `H₃` via `weightedMotzkinPathEquivCombined` preserves `sWeight`. -/
@[simp, grind =] theorem sWeight_weightedMotzkinPathEquivCombined {n : ℕ}
    (μ : WeightedMotzkinPath n) : (weightedMotzkinPathEquivCombined n μ).sWeight = μ.sWeight :=
  Finset.sum_congr rfl fun i _ ↦ stepSWeight_merge (μ.height i.castSucc) ⟨μ.step i, μ.label i⟩

/-- Merging `H₂` and `H₃` via `weightedMotzkinPathEquivCombined` preserves `tWeight`. -/
@[simp, grind =] theorem tWeight_weightedMotzkinPathEquivCombined {n : ℕ}
    (μ : WeightedMotzkinPath n) : (weightedMotzkinPathEquivCombined n μ).tWeight = μ.tWeight :=
  Finset.sum_congr rfl fun i _ ↦ stepTWeight_merge (μ.height i.castSucc) ⟨μ.step i, μ.label i⟩

/-- At `p = 1`, the weight of `μ : WeightedMotzkinPath n` equals the combined path weight. -/
theorem CombinedWeightedMotzkinPath.weight_weightedMotzkinPathEquivCombined
    {R : Type*} [CommSemiring R] (q s t : R) {n : ℕ} (μ : WeightedMotzkinPath n) :
    (weightedMotzkinPathEquivCombined n μ).weight q s t = μ.weight q 1 s t := by
  rw [CombinedWeightedMotzkinPath.weight_def, WeightedMotzkinPath.weight_eq_pow,
    qWeight_weightedMotzkinPathEquivCombined, sWeight_weightedMotzkinPathEquivCombined,
    tWeight_weightedMotzkinPathEquivCombined, one_pow, mul_one]

/-! ### Generating sum over `WeightedMotzkinPath n` -/

private def choiceStepWeight {R : Type*} [CommSemiring R] (q p s t : R) (y : ℕ)
    (c : (st : ColoredMotzkinStep) × Fin (st.labelBound y)) : R :=
  let h := c.1.stepHeight y; let r := c.2.val
  match c.1 with
  | .up => s * t ^ (2 * h - 1) * q ^ r | .down => q ^ (2 * h - 1 + r)
  | .horiz1 => s * t ^ h * q ^ (h + r) | .horiz2 => t ^ h * q ^ (h + r)
  | .horiz3 => p * t ^ h * q ^ (2 * h)

private lemma sum_coloredChoice_up {R : Type*} [CommSemiring R] (q p s t : R) (y : ℕ) :
    ∑ c : WeightedMotzkinPath.ColoredChoice .up y, choiceStepWeight q p s t y c.1 =
      s * t ^ (2 * (y + 1) - 1) * QAnalogue.qInt q (y + 1) := by
  symm
  calc s * t ^ (2 * (y + 1) - 1) * QAnalogue.qInt q (y + 1)
      = ∑ r : Fin (y + 1), s * t ^ (2 * (y + 1) - 1) * q ^ r.val := by
        rw [← Finset.mul_sum, QAnalogue.qInt_def, Fin.sum_univ_eq_sum_range]
    _ = _ := Fintype.sum_equiv (WeightedMotzkinPath.ColoredChoice.equivUp y).symm _ _ (fun _ ↦ rfl)

private lemma sum_coloredChoice_down {R : Type*} [CommSemiring R] (q p s t : R) (y : ℕ) :
    ∑ c : WeightedMotzkinPath.ColoredChoice .down y, choiceStepWeight q p s t y c.1 =
      q ^ (2 * y - 1) * QAnalogue.qInt q y := by
  symm
  calc q ^ (2 * y - 1) * QAnalogue.qInt q y
      = ∑ r : Fin y, q ^ (2 * y - 1 + r.val) := by
        simp_rw [pow_add, ← Finset.mul_sum, QAnalogue.qInt_def, Fin.sum_univ_eq_sum_range]
    _ = _ := Fintype.sum_equiv (WeightedMotzkinPath.ColoredChoice.equivDown y).symm _ _
          (fun _ ↦ rfl)

private lemma sum_coloredChoice_level {R : Type*} [CommSemiring R] (q p s t : R) (y : ℕ) :
    ∑ c : WeightedMotzkinPath.ColoredChoice .level y, choiceStepWeight q p s t y c.1 =
      ((1 + s) * QAnalogue.qInt q y + p * q ^ y) * (q * t) ^ y := by
  symm
  calc ((1 + s) * QAnalogue.qInt q y + p * q ^ y) * (q * t) ^ y
      = ∑ x : Fin y ⊕ Fin y ⊕ Fin 1, match x with
          | Sum.inl r => s * t ^ y * q ^ (y + r.val)
          | Sum.inr (Sum.inl r) => t ^ y * q ^ (y + r.val)
          | Sum.inr (Sum.inr _) => p * t ^ y * q ^ (2 * y) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, one_nsmul]
        simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum, QAnalogue.qInt_def,
          Fin.sum_univ_eq_sum_range]
        rw [mul_pow, show (2 * y) = y + y from two_mul y, pow_add]; ring
    _ = _ := Fintype.sum_equiv (WeightedMotzkinPath.ColoredChoice.equivLevel y).symm _ _
          (by rintro (r | r | r) <;> rfl)

private lemma prod_up_down_weight_eq {R : Type*} [CommSemiring R] (u d b : ℕ → R) :
    ∀ {p j l : ℕ} (ω : MotzkinPath p j l),
      (∏ i ∈ Finset.Icc 1 j, u (i - 1)) * (∏ t : Fin p, match ω.step t with
        | .up => u (ω.height t.castSucc) | .level => b (ω.height t.castSucc)
        | .down => d (ω.height t.castSucc)) =
      (∏ i ∈ Finset.Icc 1 l, u (i - 1)) * ω.weight b (fun h ↦ u (h - 1) * d h)
  | 0, _, _, .nil _ => by simp
  | p + 1, j, _, .cons s hs tail => by
    rw [Fin.prod_univ_succ, MotzkinPath.weight_cons]
    have h0 : (MotzkinPath.cons s hs tail).step 0 = s := rfl
    have hh0 : (MotzkinPath.cons s hs tail).height (0 : Fin (p + 1)).castSucc = j := rfl
    have hst : ∀ t : Fin p, (MotzkinPath.cons s hs tail).step t.succ = tail.step t := fun _ ↦ rfl
    have hht : ∀ t : Fin p,
        (MotzkinPath.cons s hs tail).height t.succ.castSucc = tail.height t.castSucc :=
      fun _ ↦ rfl
    simp_rw [h0, hh0, hst, hht]
    have ih := prod_up_down_weight_eq u d b tail
    cases s with
    | up =>
      obtain rfl : j + 1 = _ := Option.some.inj hs
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp [Finset.mem_Icc]; omega
      calc _ = ((∏ i ∈ Finset.Icc 1 j, u (i - 1)) * u j) * ∏ t, _ := by ring
        _ = (∏ i ∈ Finset.Icc 1 (j + 1), u (i - 1)) * ∏ t, _ := by
          rw [hIcc, Finset.prod_insert (by simp), Nat.add_sub_cancel, mul_comm (u j)]
        _ = _ := by rw [ih, MotzkinStep.weight_up, one_mul]
    | level =>
      obtain rfl : j = _ := Option.some.inj hs
      calc _ = b j * ((∏ i ∈ Finset.Icc 1 j, u (i - 1)) * ∏ t, _) := by ring
        _ = _ := by rw [ih, MotzkinStep.weight_level]; ring
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = _ := Option.some.inj hs
        have hIcc : Finset.Icc 1 (j' + 1) = insert (j' + 1) (Finset.Icc 1 j') := by
          ext x; simp [Finset.mem_Icc]; omega
        calc _ = (u j' * d (j' + 1)) * ((∏ i ∈ Finset.Icc 1 j', u (i - 1)) * ∏ t, _) := by
              rw [hIcc, Finset.prod_insert (by simp), Nat.add_sub_cancel]; ring
          _ = _ := by
              rw [ih, MotzkinStep.weight_down]; simp only [Nat.add_sub_cancel]; ring

/-- Weighted sum over all 3-colored weighted Motzkin paths of length `n` equals
`motzkinWeightSum` with the paper's `J`-fraction parameters $\gamma_h, \lambda_h$. -/
theorem sum_weightedMotzkinPath_weight_eq_motzkinWeightSum {R : Type*} [CommSemiring R]
    (q p s t : R) (n : ℕ) :
    (∑ μ : WeightedMotzkinPath n, μ.weight q p s t) =
      motzkinWeightSum
        (fun h ↦ ((1 + s) * QAnalogue.qInt q h + p * q ^ h) * (q * t) ^ h)
        (fun h ↦ s * QAnalogue.qInt q h ^ 2 * (q * t) ^ (2 * h - 1)) n 0 0 := by
  rw [← Fintype.sum_equiv (WeightedMotzkinPath.equivSigmaMotzkinPath n).symm _
    (fun μ ↦ μ.weight q p s t) (fun _ ↦ rfl), Fintype.sum_sigma, motzkinWeightSum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  let u : ℕ → R := fun y ↦ s * t ^ (2 * (y + 1) - 1) * QAnalogue.qInt q (y + 1)
  let d : ℕ → R := fun y ↦ q ^ (2 * y - 1) * QAnalogue.qInt q y
  let b : ℕ → R := fun y ↦ ((1 + s) * QAnalogue.qInt q y + p * q ^ y) * (q * t) ^ y
  have hps := (Fintype.prod_sum
    (fun (i : Fin n) (c : WeightedMotzkinPath.ColoredChoice (ω.step i) (ω.height i.castSucc)) ↦
      choiceStepWeight q p s t (ω.height i.castSucc) c.1)).symm
  have hinner : ∀ (y : ℕ) (m : MotzkinStep),
      (∑ c : WeightedMotzkinPath.ColoredChoice m y, choiceStepWeight q p s t y c.1) =
        match m with | .up => u y | .level => b y | .down => d y := fun y m ↦ by
    cases m
    · exact sum_coloredChoice_up q p s t y
    · exact sum_coloredChoice_level q p s t y
    · exact sum_coloredChoice_down q p s t y
  rw [show (∑ f : (i : Fin n) → WeightedMotzkinPath.ColoredChoice (ω.step i) (ω.height i.castSucc),
      ((WeightedMotzkinPath.equivSigmaMotzkinPath n).symm ⟨ω, f⟩).weight q p s t) =
    ∑ f : (i : Fin n) → WeightedMotzkinPath.ColoredChoice (ω.step i) (ω.height i.castSucc),
      ∏ i : Fin n, choiceStepWeight q p s t (ω.height i.castSucc) (f i).1 from rfl, hps]
  simp_rw [fun i : Fin n ↦ hinner (ω.height i.castSucc) (ω.step i)]
  have htele := prod_up_down_weight_eq u d b ω
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, one_mul] at htele
  rw [htele]
  have hlam : (fun h : ℕ ↦ u (h - 1) * d h) =
      fun h : ℕ ↦ s * QAnalogue.qInt q h ^ 2 * (q * t) ^ (2 * h - 1) := by
    funext h; cases h with
    | zero => simp [u, d]
    | succ y =>
      simp only [u, d, Nat.add_sub_cancel, mul_pow]
      rw [show 2 * (y + 1) - 1 = 2 * y + 1 by omega]; ring
  rw [hlam]

/-! ### Path reflection -/

namespace ColoredMotzkinStep

/-- Vertical/color reflection of a `ColoredMotzkinStep`: swaps `up ↔ down` and `horiz1 ↔ horiz2`. -/
def reflect : ColoredMotzkinStep → ColoredMotzkinStep
  | .up => .down | .down => .up | .horiz1 => .horiz2 | .horiz2 => .horiz1 | .horiz3 => .horiz3
@[simp, grind =] theorem reflect_up : reflect .up = .down := rfl
@[simp, grind =] theorem reflect_down : reflect .down = .up := rfl
@[simp, grind =] theorem reflect_horiz1 : reflect .horiz1 = .horiz2 := rfl
@[simp, grind =] theorem reflect_horiz2 : reflect .horiz2 = .horiz1 := rfl
@[simp, grind =] theorem reflect_horiz3 : reflect .horiz3 = .horiz3 := rfl
@[simp, grind =] theorem reflect_reflect (s : ColoredMotzkinStep) : s.reflect.reflect = s := by
  cases s <;> rfl

/-- Reflection reverses valid height transitions: `s.nextHeight? y = some y'` implies
`s.reflect.nextHeight? y' = some y`. -/
theorem nextHeight?_reflect {y y' : ℕ} {s : ColoredMotzkinStep}
    (h : s.nextHeight? y = some y') : s.reflect.nextHeight? y' = some y := by
  cases s with
  | up | horiz3 => cases h; rfl
  | down | horiz1 | horiz2 => cases y with | zero => simp at h | succ => cases h; rfl

/-- Reflection preserves the label bound along any valid step transition
`s.nextHeight? y = some y'`. -/
theorem labelBound_reflect {y y' : ℕ} {s : ColoredMotzkinStep}
    (h : s.nextHeight? y = some y') : s.reflect.labelBound y' = s.labelBound y := by
  cases s with
  | up | horiz3 => cases h; rfl
  | down | horiz1 | horiz2 => cases y with | zero => simp at h | succ => cases h; rfl

end ColoredMotzkinStep

namespace WeightedMotzkinPath

/-- Time-reversal reflection of a `WeightedMotzkinPath n` (swapping `U ↔ D` and `H₁ ↔ H₂`). -/
def reflect {n : ℕ} (μ : WeightedMotzkinPath n) : WeightedMotzkinPath n where
  step i := (μ.step i.rev).reflect
  height t := μ.height t.rev
  height_zero := by simpa using μ.height_last
  height_last := by simpa using μ.height_zero
  height_step i := by
    have hcs : i.castSucc.rev = i.rev.succ := Fin.ext (by simp [Fin.val_rev]; omega)
    have hsc : i.succ.rev = i.rev.castSucc := Fin.ext (by simp [Fin.val_rev])
    rw [hcs, hsc]
    exact ColoredMotzkinStep.nextHeight?_reflect (μ.height_step i.rev)
  label i := (μ.label i.rev).cast (by
    have hcs : i.castSucc.rev = i.rev.succ := Fin.ext (by simp [Fin.val_rev]; omega)
    exact hcs ▸ (ColoredMotzkinStep.labelBound_reflect (μ.height_step i.rev)).symm)

@[simp, grind =] theorem step_reflect {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    μ.reflect.step i = (μ.step i.rev).reflect := rfl
@[simp, grind =] theorem height_reflect {n : ℕ} (μ : WeightedMotzkinPath n) (t : Fin (n + 1)) :
    μ.reflect.height t = μ.height t.rev := rfl
@[simp, grind =] theorem val_label_reflect {n : ℕ} (μ : WeightedMotzkinPath n) (i : Fin n) :
    (μ.reflect.label i).val = (μ.label i.rev).val := rfl
@[simp, grind =] theorem reflect_reflect {n : ℕ} (μ : WeightedMotzkinPath n) :
    μ.reflect.reflect = μ := by
  refine ext (funext fun i ↦ by simp) fun i ↦ ?_
  rw [val_label_reflect, val_label_reflect, Fin.rev_rev]

end WeightedMotzkinPath

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Height profile `(0, 1, 1, 0)` shared by the length-`3` witness paths. -/
def witnessHeight (t : Fin 4) : ℕ := if t.val = 1 ∨ t.val = 2 then 1 else 0
/-- Non-degenerate length-`3` 3-colored weighted Motzkin path `U^(1)(0), H_2^(1)(0), D^(1)(0)`. -/
def witnessPathH2 : WeightedMotzkinPath 3 where
  step i := if i.val = 0 then .up else if i.val = 1 then .horiz2 else .down
  height := witnessHeight
  height_zero := rfl
  height_last := rfl
  height_step i := by fin_cases i <;> rfl
  label i := ⟨0, by fin_cases i <;> decide⟩
/-- Non-degenerate length-`3` 3-colored weighted Motzkin path `U^(1)(0), H_3^(1), D^(1)(0)`. -/
def witnessPathH3 : WeightedMotzkinPath 3 where
  step i := if i.val = 0 then .up else if i.val = 1 then .horiz3 else .down
  height := witnessHeight
  height_zero := rfl
  height_last := rfl
  height_step i := by fin_cases i <;> rfl
  label i := ⟨0, by fin_cases i <;> decide⟩
/-- Length-`3` combined weighted Motzkin path `U^(1)(0), H_{23}^(1)(1), D^(1)(0)`. -/
def witnessCombinedPathH3 : CombinedWeightedMotzkinPath 3 where
  step i := if i.val = 0 then .up else if i.val = 1 then .horiz23 else .down
  height := witnessHeight
  height_zero := rfl
  height_last := rfl
  height_step i := by fin_cases i <;> rfl
  label i := ⟨if i.val = 1 then 1 else 0, by fin_cases i <;> decide⟩

open WeightedMotzkinPath in
private lemma witnessPathH2_exps :
    witnessPathH2.qWeight = 2 ∧ witnessPathH2.pWeight = 0 ∧
      witnessPathH2.sWeight = 1 ∧ witnessPathH2.tWeight = 2 := by
  simp [qWeight_def, pWeight_def, sWeight_def, tWeight_def, Fin.sum_univ_three, stepQWeight,
    stepPWeight, stepSWeight, stepTWeight, witnessPathH2, witnessHeight]

open WeightedMotzkinPath in
private lemma witnessPathH3_exps :
    witnessPathH3.qWeight = 3 ∧ witnessPathH3.pWeight = 1 ∧
      witnessPathH3.sWeight = 1 ∧ witnessPathH3.tWeight = 2 := by
  simp [qWeight_def, pWeight_def, sWeight_def, tWeight_def, Fin.sum_univ_three, stepQWeight,
    stepPWeight, stepSWeight, stepTWeight, witnessPathH3, witnessHeight]

/-- Exponent, area, and merged-weight verification on `witnessPathH2`. -/
theorem witnessPathH2_stats {R : Type*} [CommSemiring R] (q p s t : R) :
    witnessPathH2.qWeight = 2 ∧ witnessPathH2.pWeight = 0 ∧ witnessPathH2.sWeight = 1 ∧
      witnessPathH2.tWeight = 2 ∧ witnessPathH2.tWeight = witnessPathH2.area ∧
      witnessPathH2.weight q p s t = q ^ 2 * s * t ^ 2 ∧
      (weightedMotzkinPathEquivCombined 3 witnessPathH2).weight q s t =
        witnessPathH2.weight q 1 s t := by
  obtain ⟨hq, hp, hs, ht⟩ := witnessPathH2_exps
  exact ⟨hq, hp, hs, ht, witnessPathH2.tWeight_eq_area,
    by rw [WeightedMotzkinPath.weight_eq_pow, hq, hp, hs, ht, pow_zero, pow_one, mul_one],
    CombinedWeightedMotzkinPath.weight_weightedMotzkinPathEquivCombined q s t witnessPathH2⟩

/-- Exponent, area, and merged-weight verification on `witnessPathH3` and
`witnessCombinedPathH3`. -/
theorem witnessPathH3_stats {R : Type*} [CommSemiring R] (q p s t : R) :
    witnessPathH3.qWeight = 3 ∧ witnessPathH3.pWeight = 1 ∧ witnessPathH3.sWeight = 1 ∧
      witnessPathH3.tWeight = 2 ∧ witnessPathH3.tWeight = witnessPathH3.area ∧
      witnessPathH3.weight q p s t = q ^ 3 * p * s * t ^ 2 ∧
      weightedMotzkinPathEquivCombined 3 witnessPathH3 = witnessCombinedPathH3 ∧
      witnessCombinedPathH3.weight q s t = witnessPathH3.weight q 1 s t := by
  have heq : weightedMotzkinPathEquivCombined 3 witnessPathH3 = witnessCombinedPathH3 :=
    CombinedWeightedMotzkinPath.ext (funext fun i ↦ by fin_cases i <;> rfl)
      fun i ↦ by fin_cases i <;> rfl
  obtain ⟨hq, hp, hs, ht⟩ := witnessPathH3_exps
  exact ⟨hq, hp, hs, ht, witnessPathH3.tWeight_eq_area,
    by rw [WeightedMotzkinPath.weight_eq_pow, hq, hp, hs, ht, pow_one, pow_one], heq, by
    rw [← heq]
    exact CombinedWeightedMotzkinPath.weight_weightedMotzkinPathEquivCombined q s t _⟩
end Witnesses

end Papers.arxiv_2406_16401
