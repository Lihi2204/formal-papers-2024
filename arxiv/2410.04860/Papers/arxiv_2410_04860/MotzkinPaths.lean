module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.TableauDefs

/-!
# Bicolored Motzkin Paths and Bijection $\beta$

This module formalizes the bicolored Motzkin path carriers and bijection $\beta$ of
`arXiv:2410.04860`:
1. Bicolored lattice steps `BicoloredStep` (`U`, `D`, umber `u`, denim `d`), step counters
   (`upCount`, `downCount`, `umberCount`, `denimCount`, `horizCount`), `prefixHeight`, and path
   predicates `IsNonnegPath`, `NoUmberAtZero`, and `NoDenimBeforeFirstDown`.
2. Finite bicolored Motzkin path families `MotzPath n`, `Motz1Path n`, `Motz2Path n`, and
   `Motz12Path n`.
3. General two-row bijection `twoRowBicoloredPathEquiv` and rectangular specialization `betaEquiv`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`, lines 341–367).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open TauCeti

/-! ### Bicolored lattice steps, step counters, and path restrictions -/

/-- The four step types of a bicolored Motzkin or ballotlike lattice path: up step `U = (1, 1)`,
down step `D = (1, -1)`, umber horizontal step `u = (1, 0)`, and denim horizontal step
`d = (1, 0)`. -/
inductive BicoloredStep : Type | U | D | u | d deriving DecidableEq, Repr
instance instFintypeBicoloredStep : Fintype BicoloredStep where
  elems := {.U, .D, .u, .d}
  complete s := by cases s <;> simp
@[simp] theorem card_bicoloredStep : Fintype.card BicoloredStep = 4 := by decide
/-- Vertical height change of a single bicolored lattice step. -/
def stepDelta : BicoloredStep → ℤ | .U => 1 | .D => -1 | .u => 0 | .d => 0
@[simp] theorem stepDelta_U : stepDelta .U = 1 := by rfl
@[simp] theorem stepDelta_D : stepDelta .D = -1 := by rfl
@[simp] theorem stepDelta_u : stepDelta .u = 0 := by rfl
@[simp] theorem stepDelta_d : stepDelta .d = 0 := by rfl
/-- Number of up steps `U` in `w`. -/
def upCount (w : List BicoloredStep) : ℕ := w.count .U
/-- Number of down steps `D` in `w`. -/
def downCount (w : List BicoloredStep) : ℕ := w.count .D
/-- Number of umber horizontal steps `u` in `w`. -/
def umberCount (w : List BicoloredStep) : ℕ := w.count .u
/-- Number of denim horizontal steps `d` in `w`. -/
def denimCount (w : List BicoloredStep) : ℕ := w.count .d
/-- Total number of horizontal steps (`u` and `d`) in `w`. -/
def horizCount (w : List BicoloredStep) : ℕ := umberCount w + denimCount w
theorem upCount_def (w : List BicoloredStep) : upCount w = w.count .U := by rfl
theorem downCount_def (w : List BicoloredStep) : downCount w = w.count .D := by rfl
theorem umberCount_def (w : List BicoloredStep) : umberCount w = w.count .u := by rfl
theorem denimCount_def (w : List BicoloredStep) : denimCount w = w.count .d := by rfl
theorem horizCount_def (w : List BicoloredStep) : horizCount w = umberCount w + denimCount w := by
  rfl
@[simp] theorem upCount_nil : upCount [] = 0 := by rfl
@[simp] theorem downCount_nil : downCount [] = 0 := by rfl
@[simp] theorem umberCount_nil : umberCount [] = 0 := by rfl
@[simp] theorem denimCount_nil : denimCount [] = 0 := by rfl
@[simp] theorem horizCount_nil : horizCount [] = 0 := by rfl
@[simp] theorem upCount_cons (s : BicoloredStep) (w : List BicoloredStep) :
    upCount (s :: w) = upCount w + (if s = .U then 1 else 0) := by cases s <;> simp [upCount]
@[simp] theorem downCount_cons (s : BicoloredStep) (w : List BicoloredStep) :
    downCount (s :: w) = downCount w + (if s = .D then 1 else 0) := by cases s <;> simp [downCount]
@[simp] theorem umberCount_cons (s : BicoloredStep) (w : List BicoloredStep) :
    umberCount (s :: w) = umberCount w + (if s = .u then 1 else 0) := by
  cases s <;> simp [umberCount]
@[simp] theorem denimCount_cons (s : BicoloredStep) (w : List BicoloredStep) :
    denimCount (s :: w) = denimCount w + (if s = .d then 1 else 0) := by
  cases s <;> simp [denimCount]
@[simp] theorem horizCount_cons (s : BicoloredStep) (w : List BicoloredStep) :
    horizCount (s :: w) = horizCount w + (if s = .u ∨ s = .d then 1 else 0) := by
  cases s <;> simp [horizCount] <;> omega
@[simp] theorem upCount_append (w₁ w₂ : List BicoloredStep) :
    upCount (w₁ ++ w₂) = upCount w₁ + upCount w₂ := by exact List.count_append
@[simp] theorem downCount_append (w₁ w₂ : List BicoloredStep) :
    downCount (w₁ ++ w₂) = downCount w₁ + downCount w₂ := by exact List.count_append
@[simp] theorem umberCount_append (w₁ w₂ : List BicoloredStep) :
    umberCount (w₁ ++ w₂) = umberCount w₁ + umberCount w₂ := by exact List.count_append
@[simp] theorem denimCount_append (w₁ w₂ : List BicoloredStep) :
    denimCount (w₁ ++ w₂) = denimCount w₁ + denimCount w₂ := by exact List.count_append
@[simp] theorem horizCount_append (w₁ w₂ : List BicoloredStep) :
    horizCount (w₁ ++ w₂) = horizCount w₁ + horizCount w₂ := by
  simp only [horizCount_def, umberCount_append, denimCount_append]; omega
/-- The four step counts of any bicolored step word sum to its length. -/
theorem stepCounts_sum_eq_length (w : List BicoloredStep) :
    upCount w + downCount w + umberCount w + denimCount w = w.length := by
  induction w with
  | nil => rfl
  | cons s _ ih =>
    cases s <;> simp [upCount_cons, downCount_cons, umberCount_cons, denimCount_cons] <;> omega
/-- Up steps, down steps, and horizontal steps sum to the word length. -/
theorem upCount_add_downCount_add_horizCount (w : List BicoloredStep) :
    upCount w + downCount w + horizCount w = w.length := by
  have h := stepCounts_sum_eq_length w; rw [horizCount_def]; omega
private lemma sum_map_stepDelta (w : List BicoloredStep) :
    (w.map stepDelta).sum = (upCount w : ℤ) - (downCount w : ℤ) := by
  induction w with
  | nil => rfl
  | cons s _ ih => cases s <;> simp [ih, upCount_cons, downCount_cons] <;> omega
/-- Height of a bicolored step word `w` after its first `j` steps. -/
def prefixHeight (w : List BicoloredStep) (j : ℕ) : ℤ := ((w.take j).map stepDelta).sum
theorem prefixHeight_def (w : List BicoloredStep) (j : ℕ) :
    prefixHeight w j = ((w.take j).map stepDelta).sum := by rfl
@[simp] theorem prefixHeight_zero (w : List BicoloredStep) : prefixHeight w 0 = 0 := by rfl
@[simp] theorem prefixHeight_nil (j : ℕ) : prefixHeight [] j = 0 := by simp [prefixHeight]
@[simp] theorem prefixHeight_cons_succ (s : BicoloredStep) (w : List BicoloredStep) (j : ℕ) :
    prefixHeight (s :: w) (j + 1) = stepDelta s + prefixHeight w j := by simp [prefixHeight]
/-- `prefixHeight w j` equals `upCount (w.take j) - downCount (w.take j)`. -/
theorem prefixHeight_eq_upCount_sub_downCount (w : List BicoloredStep) (j : ℕ) :
    prefixHeight w j = (upCount (w.take j) : ℤ) - (downCount (w.take j) : ℤ) :=
  sum_map_stepDelta (w.take j)
theorem prefixHeight_of_length_le {w : List BicoloredStep} {j : ℕ} (hj : w.length ≤ j) :
    prefixHeight w j = (upCount w : ℤ) - (downCount w : ℤ) := by
  rw [prefixHeight_eq_upCount_sub_downCount, List.take_of_length_le hj]
@[simp] theorem prefixHeight_length (w : List BicoloredStep) :
    prefixHeight w w.length = (upCount w : ℤ) - (downCount w : ℤ) :=
  prefixHeight_of_length_le le_rfl
theorem prefixHeight_succ_of_lt (w : List BicoloredStep) {j : ℕ} (hj : j < w.length) :
    prefixHeight w (j + 1) = prefixHeight w j + stepDelta w[j] := by
  rw [prefixHeight_def, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← prefixHeight_def]
theorem prefixHeight_append_of_le (w₁ w₂ : List BicoloredStep) {j : ℕ} (hj : j ≤ w₁.length) :
    prefixHeight (w₁ ++ w₂) j = prefixHeight w₁ j := by
  rw [prefixHeight_def, List.take_append_of_le_length hj, ← prefixHeight_def]
theorem prefixHeight_append_add (w₁ w₂ : List BicoloredStep) (j : ℕ) :
    prefixHeight (w₁ ++ w₂) (w₁.length + j) = prefixHeight w₁ w₁.length + prefixHeight w₂ j := by
  simp only [prefixHeight, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.take_length, List.map_append, List.sum_append]
/-- A word `w` never goes strictly below the $x$-axis. -/
def IsNonnegPath (w : List BicoloredStep) : Prop := ∀ j ≤ w.length, 0 ≤ prefixHeight w j
@[simp, grind =] theorem isNonnegPath_iff {w : List BicoloredStep} :
    IsNonnegPath w ↔ ∀ j ≤ w.length, 0 ≤ prefixHeight w j := by rfl
theorem IsNonnegPath.prefixHeight_nonneg {w : List BicoloredStep} (hw : IsNonnegPath w) (j : ℕ) :
    0 ≤ prefixHeight w j := by
  rcases le_or_gt j w.length with hj | hj
  · exact isNonnegPath_iff.mp hw j hj
  · rw [prefixHeight_of_length_le hj.le, ← prefixHeight_length]
    exact isNonnegPath_iff.mp hw w.length le_rfl
/-- Umber horizontal steps `u` never occur at height $0$. -/
def NoUmberAtZero (w : List BicoloredStep) : Prop :=
  ∀ j : Fin w.length, w[j] = .u → 0 < prefixHeight w j.1
@[simp, grind =] theorem noUmberAtZero_iff {w : List BicoloredStep} :
    NoUmberAtZero w ↔ ∀ j : Fin w.length, w[j] = .u → 0 < prefixHeight w j.1 := by rfl
/-- Denim horizontal steps `d` never occur before the first down step `D`. -/
def NoDenimBeforeFirstDown (w : List BicoloredStep) : Prop :=
  ∀ j : Fin w.length, w[j] = .d → ∃ i : Fin w.length, i < j ∧ w[i] = .D
@[simp, grind =] theorem noDenimBeforeFirstDown_iff {w : List BicoloredStep} :
    NoDenimBeforeFirstDown w ↔
      ∀ j : Fin w.length, w[j] = .d → ∃ i : Fin w.length, i < j ∧ w[i] = .D := by rfl
instance instDecidableIsNonnegPath (w : List BicoloredStep) : Decidable (IsNonnegPath w) := by
  rw [isNonnegPath_iff]
  exact decidable_of_iff (∀ j : Fin (w.length + 1), 0 ≤ prefixHeight w j.1)
    ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.le_of_lt_succ j.2)⟩
instance instDecidableNoUmberAtZero (w : List BicoloredStep) : Decidable (NoUmberAtZero w) := by
  rw [noUmberAtZero_iff]; infer_instance
instance instDecidableNoDenimBeforeFirstDown (w : List BicoloredStep) :
    Decidable (NoDenimBeforeFirstDown w) := by rw [noDenimBeforeFirstDown_iff]; infer_instance
theorem isNonnegPath_nil : IsNonnegPath [] := by simp
theorem noUmberAtZero_nil : NoUmberAtZero [] := by simp
theorem noDenimBeforeFirstDown_nil : NoDenimBeforeFirstDown [] := by simp

/-! ### Finite bicolored Motzkin path types -/

/-- A bicolored Motzkin path of length $n$, starting at $(0, 0)$, ending at $(n, 0)$, and staying
weakly above the $x$-axis. -/
@[ext] structure MotzPath (n : ℕ) where
  /-- Underlying list of $n$ bicolored steps. -/ toList : List BicoloredStep
  /-- The path has length $n$. -/ length_eq : toList.length = n
  /-- Every prefix has nonnegative height. -/ nonneg : IsNonnegPath toList
  /-- The path terminates at height $0$. -/ end_zero : prefixHeight toList n = 0
/-- A bicolored Motzkin path of length $n$ with no umber horizontal steps at height $0$. -/
@[ext] structure Motz1Path (n : ℕ) where
  /-- Underlying list of $n$ bicolored steps. -/ toList : List BicoloredStep
  /-- The path has length $n$. -/ length_eq : toList.length = n
  /-- Every prefix has nonnegative height. -/ nonneg : IsNonnegPath toList
  /-- The path terminates at height $0$. -/ end_zero : prefixHeight toList n = 0
  /-- No umber steps occur at height $0$. -/ no_umber_zero : NoUmberAtZero toList
/-- A bicolored Motzkin path of length $n$ with no denim horizontal steps before the first down
step. -/
@[ext] structure Motz2Path (n : ℕ) where
  /-- Underlying list of $n$ bicolored steps. -/ toList : List BicoloredStep
  /-- The path has length $n$. -/ length_eq : toList.length = n
  /-- Every prefix has nonnegative height. -/ nonneg : IsNonnegPath toList
  /-- The path terminates at height $0$. -/ end_zero : prefixHeight toList n = 0
  /-- No denim steps occur before the first down step. -/
  no_denim_before_down : NoDenimBeforeFirstDown toList
/-- A birestricted bicolored Motzkin path of length $n$, having neither umber steps at height $0$
nor denim steps before the first down step. -/
@[ext] structure Motz12Path (n : ℕ) where
  /-- Underlying list of $n$ bicolored steps. -/ toList : List BicoloredStep
  /-- The path has length $n$. -/ length_eq : toList.length = n
  /-- Every prefix has nonnegative height. -/ nonneg : IsNonnegPath toList
  /-- The path terminates at height $0$. -/ end_zero : prefixHeight toList n = 0
  /-- No umber steps occur at height $0$. -/ no_umber_zero : NoUmberAtZero toList
  /-- No denim steps occur before the first down step. -/
  no_denim_before_down : NoDenimBeforeFirstDown toList

instance instCoeMotzPath (n : ℕ) : CoeOut (MotzPath n) (List BicoloredStep) := ⟨MotzPath.toList⟩
instance instCoeMotz1Path (n : ℕ) : CoeOut (Motz1Path n) (List BicoloredStep) := ⟨Motz1Path.toList⟩
instance instCoeMotz2Path (n : ℕ) : CoeOut (Motz2Path n) (List BicoloredStep) := ⟨Motz2Path.toList⟩
instance instCoeMotz12Path (n : ℕ) : CoeOut (Motz12Path n) (List BicoloredStep) :=
  ⟨Motz12Path.toList⟩

/-- Forget the umber restriction from `Motz1Path n` to `MotzPath n`. -/
def Motz1Path.toMotzPath {n : ℕ} (P : Motz1Path n) : MotzPath n :=
  ⟨P.toList, P.length_eq, P.nonneg, P.end_zero⟩
/-- Forget the denim restriction from `Motz2Path n` to `MotzPath n`. -/
def Motz2Path.toMotzPath {n : ℕ} (P : Motz2Path n) : MotzPath n :=
  ⟨P.toList, P.length_eq, P.nonneg, P.end_zero⟩
/-- Forget both color restrictions from `Motz12Path n` to `MotzPath n`. -/
def Motz12Path.toMotzPath {n : ℕ} (P : Motz12Path n) : MotzPath n :=
  ⟨P.toList, P.length_eq, P.nonneg, P.end_zero⟩
/-- Forget the denim restriction from `Motz12Path n` to `Motz1Path n`. -/
def Motz12Path.toMotz1Path {n : ℕ} (P : Motz12Path n) : Motz1Path n :=
  ⟨P.toList, P.length_eq, P.nonneg, P.end_zero, P.no_umber_zero⟩
/-- Forget the umber restriction from `Motz12Path n` to `Motz2Path n`. -/
def Motz12Path.toMotz2Path {n : ℕ} (P : Motz12Path n) : Motz2Path n :=
  ⟨P.toList, P.length_eq, P.nonneg, P.end_zero, P.no_denim_before_down⟩
@[simp] theorem Motz1Path.toList_toMotzPath {n : ℕ} (P : Motz1Path n) :
    P.toMotzPath.toList = P.toList := by rfl
@[simp] theorem Motz2Path.toList_toMotzPath {n : ℕ} (P : Motz2Path n) :
    P.toMotzPath.toList = P.toList := by rfl
@[simp] theorem Motz12Path.toList_toMotzPath {n : ℕ} (P : Motz12Path n) :
    P.toMotzPath.toList = P.toList := by rfl
@[simp] theorem Motz12Path.toList_toMotz1Path {n : ℕ} (P : Motz12Path n) :
    P.toMotz1Path.toList = P.toList := by rfl
@[simp] theorem Motz12Path.toList_toMotz2Path {n : ℕ} (P : Motz12Path n) :
    P.toMotz2Path.toList = P.toList := by rfl

instance instDecidableEqMotzPath (n : ℕ) : DecidableEq (MotzPath n) :=
  fun P Q ↦ decidable_of_iff (P.toList = Q.toList) MotzPath.ext_iff.symm
instance instDecidableEqMotz1Path (n : ℕ) : DecidableEq (Motz1Path n) :=
  fun P Q ↦ decidable_of_iff (P.toList = Q.toList) Motz1Path.ext_iff.symm
instance instDecidableEqMotz2Path (n : ℕ) : DecidableEq (Motz2Path n) :=
  fun P Q ↦ decidable_of_iff (P.toList = Q.toList) Motz2Path.ext_iff.symm
instance instDecidableEqMotz12Path (n : ℕ) : DecidableEq (Motz12Path n) :=
  fun P Q ↦ decidable_of_iff (P.toList = Q.toList) Motz12Path.ext_iff.symm

/-- Computable equivalence between length-$n$ bicolored step lists and `Fin n → BicoloredStep`. -/
def lengthListEquivFn (n : ℕ) :
    {w : List BicoloredStep // w.length = n} ≃ (Fin n → BicoloredStep) where
  toFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun _ _ _ ↦ by simp)
  right_inv _ := funext fun _ ↦ by simp

/-- Computable `Fintype` structure on `{w : List BicoloredStep // w.length = n ∧ P w}` for any
decidable predicate `P`. -/
@[instance_reducible]
def fintypeOfListSubtype (n : ℕ) (P : List BicoloredStep → Prop) [DecidablePred P] :
    Fintype {w : List BicoloredStep // w.length = n ∧ P w} :=
  Fintype.ofEquiv {f : Fin n → BicoloredStep // P (List.ofFn f)}
    { toFun := fun f ↦ ⟨List.ofFn f.1, List.length_ofFn, f.2⟩
      invFun := fun w ↦
        let f := lengthListEquivFn n ⟨w.1, w.2.1⟩
        have hf : List.ofFn f = w.1 :=
          List.ext_getElem (by simp [w.2.1]) fun _ _ _ ↦ by simp [f, lengthListEquivFn]
        ⟨f, hf.symm ▸ w.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [lengthListEquivFn])
      right_inv := fun w ↦ Subtype.ext
        (List.ext_getElem (by simp [w.2.1]) fun _ _ _ ↦ by simp [lengthListEquivFn]) }

instance instFintypeMotzPath (n : ℕ) : Fintype (MotzPath n) :=
  @Fintype.ofEquiv _ _ (fintypeOfListSubtype n fun w ↦ IsNonnegPath w ∧ prefixHeight w n = 0)
    ⟨fun w ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩,
     fun P ↦ ⟨P.toList, P.length_eq, P.nonneg, P.end_zero⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeMotz1Path (n : ℕ) : Fintype (Motz1Path n) :=
  @Fintype.ofEquiv _ _
    (fintypeOfListSubtype n fun w ↦ IsNonnegPath w ∧ prefixHeight w n = 0 ∧ NoUmberAtZero w)
    ⟨fun w ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩,
     fun P ↦ ⟨P.toList, P.length_eq, P.nonneg, P.end_zero, P.no_umber_zero⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeMotz2Path (n : ℕ) : Fintype (Motz2Path n) :=
  @Fintype.ofEquiv _ _
    (fintypeOfListSubtype n fun w ↦
      IsNonnegPath w ∧ prefixHeight w n = 0 ∧ NoDenimBeforeFirstDown w)
    ⟨fun w ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩,
     fun P ↦ ⟨P.toList, P.length_eq, P.nonneg, P.end_zero, P.no_denim_before_down⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeMotz12Path (n : ℕ) : Fintype (Motz12Path n) :=
  @Fintype.ofEquiv _ _
    (fintypeOfListSubtype n fun w ↦
      IsNonnegPath w ∧ prefixHeight w n = 0 ∧ NoUmberAtZero w ∧ NoDenimBeforeFirstDown w)
    ⟨fun w ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2⟩,
     fun P ↦
       ⟨P.toList, P.length_eq, P.nonneg, P.end_zero, P.no_umber_zero, P.no_denim_before_down⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every bicolored Motzkin path has as many up steps as down steps. -/
theorem MotzPath.upCount_eq_downCount {n : ℕ} (P : MotzPath n) :
    upCount P.toList = downCount P.toList := by
  have h := P.end_zero; rw [prefixHeight_of_length_le P.length_eq.le] at h; omega
theorem Motz1Path.upCount_eq_downCount {n : ℕ} (P : Motz1Path n) :
    upCount P.toList = downCount P.toList := by simpa using P.toMotzPath.upCount_eq_downCount
theorem Motz12Path.upCount_eq_downCount {n : ℕ} (P : Motz12Path n) :
    upCount P.toList = downCount P.toList := by simpa using P.toMotzPath.upCount_eq_downCount

/-! ### Bijection $\beta$ between two-row set-valued tableaux and birestricted paths -/

/-- Index equivalence identifying `Fin (a + d + k)` with
`Fin (Fintype.card ↥(twoRow a d hda).cells + k)`. -/
def twoRowIdxEquiv {a d : ℕ} (hda : d ≤ a) (k : ℕ) :
    Fin (a + d + k) ≃ Fin (Fintype.card ↥(twoRow a d hda).cells + k) :=
  finCongr (by rw [SetValuedSYT.card_cells_eq, card_twoRow])

private lemma twoRow_fst_eq_zero_or_one {a d : ℕ} {hda : d ≤ a}
    (c : ↥(twoRow a d hda).cells) :
    (c.1.1 = 0 ∧ c.1.2 < a) ∨ (c.1.1 = 1 ∧ c.1.2 < d) := by
  have hc := c.2; rwa [YoungDiagram.mem_cells, mem_twoRow_iff] at hc

/-- Step assigned to entry `i` of a set-valued tableau `S` of two-row shape `(a, d)`. -/
noncomputable def twoRowTableauStep {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (i : Fin (a + d + k)) : BicoloredStep :=
  let x := twoRowIdxEquiv hda k i
  let c := S.cellOf x
  if c.1.1 = 0 then (if x = S.minEntry c then .U else .u)
  else (if x = S.minEntry c then .D else .d)

private lemma twoRowTableauStep_eq_U_iff {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (i : Fin (a + d + k)) :
    twoRowTableauStep S i = .U ↔ (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = 0 ∧
      twoRowIdxEquiv hda k i = S.minEntry (S.cellOf (twoRowIdxEquiv hda k i)) := by
  dsimp only [twoRowTableauStep]; split_ifs with h1 h2 <;> simp only [true_iff, false_iff] <;> tauto
private lemma twoRowTableauStep_eq_u_iff {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (i : Fin (a + d + k)) :
    twoRowTableauStep S i = .u ↔ (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = 0 ∧
      twoRowIdxEquiv hda k i ≠ S.minEntry (S.cellOf (twoRowIdxEquiv hda k i)) := by
  dsimp only [twoRowTableauStep]; split_ifs with h1 h2 <;> simp only [true_iff, false_iff] <;> tauto
private lemma twoRowTableauStep_eq_D_iff {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (i : Fin (a + d + k)) :
    twoRowTableauStep S i = .D ↔ (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = 1 ∧
      twoRowIdxEquiv hda k i = S.minEntry (S.cellOf (twoRowIdxEquiv hda k i)) := by
  have h01 := (twoRow_fst_eq_zero_or_one (S.cellOf (twoRowIdxEquiv hda k i))).imp And.left And.left
  dsimp only [twoRowTableauStep]; split_ifs with h1 h2 <;> simp only [true_iff, false_iff] <;> omega
private lemma twoRowTableauStep_eq_d_iff {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (i : Fin (a + d + k)) :
    twoRowTableauStep S i = .d ↔ (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = 1 ∧
      twoRowIdxEquiv hda k i ≠ S.minEntry (S.cellOf (twoRowIdxEquiv hda k i)) := by
  have h01 := (twoRow_fst_eq_zero_or_one (S.cellOf (twoRowIdxEquiv hda k i))).imp And.left And.left
  dsimp only [twoRowTableauStep]; split_ifs with h1 h2 <;> simp only [true_iff, false_iff] <;> omega

/-- Word of length $a + d + k$ associated to `S : SetValuedSYT (twoRow a d hda) k`. -/
noncomputable def twoRowTableauToList {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) : List BicoloredStep :=
  List.ofFn (twoRowTableauStep S)

@[simp] theorem length_twoRowTableauToList {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) :
    (twoRowTableauToList S).length = a + d + k := by exact List.length_ofFn

private lemma getElem_twoRowTableauToList {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (j : ℕ) (hj : j < (twoRowTableauToList S).length) :
    (twoRowTableauToList S)[j]'hj =
      twoRowTableauStep S ⟨j, by rw [← length_twoRowTableauToList S]; exact hj⟩ := by
  simp [twoRowTableauToList]

private lemma count_take_ofFn {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (f : Fin n → α) (a : α) (j : ℕ),
      ((List.ofFn f).take j).count a =
        (Finset.univ.filter fun i : Fin n ↦ i.1 < j ∧ f i = a).card
  | 0, _, _, _ | _ + 1, _, _, 0 => by simp
  | m + 1, f, a, j + 1 => by
    rw [List.ofFn_succ, List.take_succ_cons, List.count_cons,
      count_take_ofFn (fun i : Fin m ↦ f i.succ) a j, Fin.univ_succ, Finset.cons_eq_insert,
      Finset.filter_insert, Finset.filter_map]
    simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Function.comp_def, beq_iff_eq]
    have hcongr : (Finset.univ.filter fun x : Fin m ↦
        (({ toFun := Fin.succ, inj' := Fin.succ_injective m } : Fin m ↪ Fin (m + 1)) x).1 < j + 1 ∧
          f (({ toFun := Fin.succ, inj' := Fin.succ_injective m } : Fin m ↪ Fin (m + 1)) x) = a) =
        Finset.univ.filter (fun i : Fin m ↦ i.1 < j ∧ f i.succ = a) := by ext x; simp
    split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcongr];
      rw [Finset.card_map, hcongr, add_zero]]

private lemma rowZeroCell_mem {a d : ℕ} (hda : d ≤ a) (r : Fin a) :
    (0, r.1) ∈ (twoRow a d hda).cells := by
  rw [YoungDiagram.mem_cells, mem_twoRow_iff]; exact Or.inl ⟨rfl, r.2⟩
private lemma rowOneCell_mem {a d : ℕ} (hda : d ≤ a) (r : Fin d) :
    (1, r.1) ∈ (twoRow a d hda).cells := by
  rw [YoungDiagram.mem_cells, mem_twoRow_iff]; exact Or.inr ⟨rfl, r.2⟩

private lemma count_take_twoRow_min {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (r0 len : ℕ) (s : BicoloredStep)
    (hmem_row : ∀ r : Fin len, (r0, r.1) ∈ (twoRow a d hda).cells)
    (hcol_lt : ∀ c : ↥(twoRow a d hda).cells, c.1.1 = r0 → c.1.2 < len)
    (hstep_iff : ∀ i : Fin (a + d + k), twoRowTableauStep S i = s ↔
      (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = r0 ∧
        twoRowIdxEquiv hda k i = S.minEntry (S.cellOf (twoRowIdxEquiv hda k i))) (j : ℕ) :
    ((twoRowTableauToList S).take j).count s =
      (Finset.univ.filter fun r : Fin len ↦ (S.minEntry ⟨(r0, r.1), hmem_row r⟩).1 < j).card := by
  rw [twoRowTableauToList, count_take_ofFn]
  refine Finset.card_bij
    (fun i hi ↦ ⟨(S.cellOf (twoRowIdxEquiv hda k i)).1.2,
      hcol_lt _ ((hstep_iff i).mp (Finset.mem_filter.mp hi).2.2).1⟩) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨-, hij, hstep⟩
    rcases (hstep_iff i).mp hstep with ⟨hrow, hmin⟩
    let r : Fin len := ⟨(S.cellOf (twoRowIdxEquiv hda k i)).1.2, hcol_lt _ hrow⟩
    have hcell : (⟨(r0, r.1), hmem_row r⟩ : ↥(twoRow a d hda).cells) =
        S.cellOf (twoRowIdxEquiv hda k i) := Subtype.ext (Prod.ext hrow.symm rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (S.minEntry ⟨(r0, r.1), hmem_row r⟩).1 < j; rw [hcell, ← hmin]; exact hij
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases (hstep_iff i₁).mp (Finset.mem_filter.mp hi₁).2.2 with ⟨hr₁, hm₁⟩
    rcases (hstep_iff i₂).mp (Finset.mem_filter.mp hi₂).2.2 with ⟨hr₂, hm₂⟩
    have hcell : S.cellOf (twoRowIdxEquiv hda k i₁) = S.cellOf (twoRowIdxEquiv hda k i₂) :=
      Subtype.ext (Prod.ext (hr₁.trans hr₂.symm) (congrArg Fin.val heq))
    exact (twoRowIdxEquiv hda k).injective
      (hm₁.trans (congrArg S.minEntry hcell |>.trans hm₂.symm))
  · intro r hr
    let c : ↥(twoRow a d hda).cells := ⟨(r0, r.1), hmem_row r⟩
    let i := (twoRowIdxEquiv hda k).symm (S.minEntry c)
    have hxi : twoRowIdxEquiv hda k i = S.minEntry c := Equiv.apply_symm_apply _ _
    have hc_eq : S.cellOf (twoRowIdxEquiv hda k i) = c := by
      rw [hxi]; exact S.mem_iff_cellOf_eq.mp (S.minEntry_mem c)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simpa [i, twoRowIdxEquiv] using (Finset.mem_filter.mp hr).2
    · exact (hstep_iff i).mpr ⟨by rw [hc_eq], by rw [hc_eq, hxi]⟩
    · ext; simp [hc_eq, c]

private lemma upCount_take_twoRowTableauToList {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (j : ℕ) :
    upCount ((twoRowTableauToList S).take j) =
      (Finset.univ.filter fun r : Fin a ↦
        (S.minEntry ⟨(0, r.1), rowZeroCell_mem hda r⟩).1 < j).card :=
  (upCount_def _).trans (count_take_twoRow_min S 0 a .U (rowZeroCell_mem hda)
    (fun c _ ↦ by rcases twoRow_fst_eq_zero_or_one c with ⟨_, h⟩ | ⟨_, _⟩ <;> omega)
    (twoRowTableauStep_eq_U_iff S) j)
private lemma downCount_take_twoRowTableauToList {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (j : ℕ) :
    downCount ((twoRowTableauToList S).take j) =
      (Finset.univ.filter fun r : Fin d ↦
        (S.minEntry ⟨(1, r.1), rowOneCell_mem hda r⟩).1 < j).card :=
  (downCount_def _).trans (count_take_twoRow_min S 1 d .D (rowOneCell_mem hda)
    (fun c _ ↦ by rcases twoRow_fst_eq_zero_or_one c with ⟨_, _⟩ | ⟨_, h⟩ <;> omega)
    (twoRowTableauStep_eq_D_iff S) j)

private lemma card_filter_lt_of_pred {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (m : ℕ)
    (hm : m ≤ n) (hiff : ∀ r : Fin n, P r ↔ r.1 < m) : (Finset.univ.filter P).card = m := by
  have heq : (Finset.univ.filter P).image Fin.val = Finset.range m := by
    ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, hiff]
    exact ⟨by rintro ⟨r, hrt, rfl⟩; exact hrt, fun ht ↦ ⟨⟨t, lt_of_lt_of_le ht hm⟩, ht, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma filter_minEntry_card_eq {a d k : ℕ} {hda : d ≤ a}
    (S : SetValuedSYT (twoRow a d hda) k) (r0 len : ℕ)
    (hmem_row : ∀ r : Fin len, (r0, r.1) ∈ (twoRow a d hda).cells)
    (hcol_lt : ∀ c : ↥(twoRow a d hda).cells, c.1.1 = r0 → c.1.2 < len)
    (i : Fin (a + d + k)) (hrow : (S.cellOf (twoRowIdxEquiv hda k i)).1.1 = r0) :
    (Finset.univ.filter fun r : Fin len ↦ (S.minEntry ⟨(r0, r.1), hmem_row r⟩).1 < i.1).card =
      if twoRowIdxEquiv hda k i = S.minEntry (S.cellOf (twoRowIdxEquiv hda k i)) then
        (S.cellOf (twoRowIdxEquiv hda k i)).1.2
      else (S.cellOf (twoRowIdxEquiv hda k i)).1.2 + 1 := by
  set x := twoRowIdxEquiv hda k i; set c := S.cellOf x
  have hcol : c.1.2 < len := hcol_lt c hrow
  let m := if x = S.minEntry c then c.1.2 else c.1.2 + 1
  refine card_filter_lt_of_pred
    (fun r : Fin len ↦ (S.minEntry ⟨(r0, r.1), hmem_row r⟩).1 < i.1) m
    (by dsimp only [m]; split_ifs <;> omega) fun r ↦ ?_
  let cr : ↥(twoRow a d hda).cells := ⟨(r0, r.1), hmem_row r⟩
  change (S.minEntry cr).1 < x.1 ↔ r.1 < m; rw [← Fin.lt_def]
  have hxmin : S.minEntry c ≤ x := S.minEntry_le_of_mem (S.mem_cellOf x)
  rcases lt_trichotomy r.1 c.1.2 with hlt | heq | hgt
  · have hclt : cr < c := SetValuedSYT.cell_lt_iff_ne_and_le.mpr
      ⟨fun h ↦ hlt.ne (congrArg (fun z ↦ z.1.2) h), hrow.symm.le, hlt.le⟩
    exact ⟨fun _ ↦ by dsimp only [m]; split_ifs <;> omega,
      fun _ ↦ (S.minEntry_strictMono hclt).trans_le hxmin⟩
  · rw [show cr = c from Subtype.ext (Prod.ext hrow.symm heq), heq]; dsimp only [m]
    split_ifs with hm
    · exact ⟨fun h ↦ False.elim (lt_irrefl _ (hm ▸ h)), fun h ↦ False.elim (lt_irrefl _ h)⟩
    · exact ⟨fun _ ↦ Nat.lt_succ_self _, fun _ ↦ lt_of_le_of_ne hxmin (Ne.symm hm)⟩
  · have hclt : c < cr := SetValuedSYT.cell_lt_iff_ne_and_le.mpr
      ⟨fun h ↦ hgt.ne (congrArg (fun z ↦ z.1.2) h), hrow.le, hgt.le⟩
    exact ⟨fun h ↦ False.elim (lt_asymm h
      (S.lt_of_mem_of_lt (S.mem_cellOf x) (S.minEntry_mem cr) hclt)),
      fun h ↦ by dsimp only [m] at h; split_ifs at h <;> omega⟩

private lemma twoRowTableauToList_props {a d k : ℕ} (hda : d ≤ a)
    (S : SetValuedSYT (twoRow a d hda) k) :
    IsNonnegPath (twoRowTableauToList S) ∧
      prefixHeight (twoRowTableauToList S) (a + d + k) = (a : ℤ) - (d : ℤ) ∧
      NoUmberAtZero (twoRowTableauToList S) ∧ NoDenimBeforeFirstDown (twoRowTableauToList S) ∧
      horizCount (twoRowTableauToList S) = k := by
  have hcard : Fintype.card ↥(twoRow a d hda).cells + k = a + d + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRow]
  have hup_all : upCount (twoRowTableauToList S) = a := by
    rw [← List.take_length (l := twoRowTableauToList S), length_twoRowTableauToList,
      upCount_take_twoRowTableauToList]
    refine card_filter_lt_of_pred _ a le_rfl fun r ↦ ⟨fun _ ↦ r.2, fun _ ↦ ?_⟩
    have hlt := (S.minEntry ⟨(0, r.1), rowZeroCell_mem hda r⟩).2; omega
  have hdown_all : downCount (twoRowTableauToList S) = d := by
    rw [← List.take_length (l := twoRowTableauToList S), length_twoRowTableauToList,
      downCount_take_twoRowTableauToList]
    refine card_filter_lt_of_pred _ d le_rfl fun r ↦ ⟨fun _ ↦ r.2, fun _ ↦ ?_⟩
    have hlt := (S.minEntry ⟨(1, r.1), rowOneCell_mem hda r⟩).2; omega
  refine ⟨isNonnegPath_iff.mpr fun j _ ↦ ?_,
    by rw [prefixHeight_of_length_le (length_twoRowTableauToList S).le, hup_all, hdown_all],
    noUmberAtZero_iff.mpr fun j hj ↦ ?_, noDenimBeforeFirstDown_iff.mpr fun j hj ↦ ?_,
    by have hsum := upCount_add_downCount_add_horizCount (twoRowTableauToList S)
       rw [length_twoRowTableauToList, hup_all, hdown_all] at hsum; omega⟩
  · rw [prefixHeight_eq_upCount_sub_downCount, upCount_take_twoRowTableauToList,
      downCount_take_twoRowTableauToList]
    have hle : (Finset.univ.filter fun r : Fin d ↦
          (S.minEntry ⟨(1, r.1), rowOneCell_mem hda r⟩).1 < j).card ≤
        (Finset.univ.filter fun r : Fin a ↦
          (S.minEntry ⟨(0, r.1), rowZeroCell_mem hda r⟩).1 < j).card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin d ↦ (⟨r.1, lt_of_lt_of_le r.2 hda⟩ : Fin a))
        ?_ fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hcol : (⟨(0, r.1), rowZeroCell_mem hda ⟨r.1, lt_of_lt_of_le r.2 hda⟩⟩ :
          ↥(twoRow a d hda).cells) < ⟨(1, r.1), rowOneCell_mem hda r⟩ :=
        SetValuedSYT.cell_lt_iff_ne_and_le.mpr ⟨by simp, Nat.zero_le 1, le_rfl⟩
      exact lt_trans (Fin.lt_def.mp (S.minEntry_strictMono hcol)) hr
    omega
  · let i : Fin (a + d + k) := ⟨j.1, by rw [← length_twoRowTableauToList S]; exact j.2⟩
    have hstep : twoRowTableauStep S i = .u := (getElem_twoRowTableauToList S j.1 j.2).symm.trans hj
    rcases (twoRowTableauStep_eq_u_iff S i).mp hstep with ⟨hc0, hmin_ne⟩
    set x := twoRowIdxEquiv hda k i; rw [prefixHeight_eq_upCount_sub_downCount]
    have hup : upCount ((twoRowTableauToList S).take j.1) = (S.cellOf x).1.2 + 1 := by
      rw [upCount_take_twoRowTableauToList,
        filter_minEntry_card_eq S 0 a (rowZeroCell_mem hda)
          (fun c _ ↦ by rcases twoRow_fst_eq_zero_or_one c with ⟨_, h⟩ | ⟨_, _⟩ <;> omega) i hc0,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hmin_ne h)]
    have hdown_le : downCount ((twoRowTableauToList S).take j.1) ≤ (S.cellOf x).1.2 := by
      rw [downCount_take_twoRowTableauToList]
      have hsub : ((Finset.univ.filter fun r : Fin d ↦
          (S.minEntry ⟨(1, r.1), rowOneCell_mem hda r⟩).1 < j.1).image Fin.val) ⊆
            Finset.range (S.cellOf x).1.2 := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
        have hrlt : (S.minEntry ⟨(1, r.1), rowOneCell_mem hda r⟩).1 < x.1 :=
          (Finset.mem_filter.mp hr).2
        rw [Finset.mem_range]; by_contra hge
        have hclt : S.cellOf x < ⟨(1, r.1), rowOneCell_mem hda r⟩ :=
          SetValuedSYT.cell_lt_iff_ne_and_le.mpr
            ⟨fun h ↦ by have := congrArg (fun z ↦ z.1.1) h; simp [hc0] at this,
              by omega, Nat.le_of_not_lt hge⟩
        exact lt_asymm hrlt
          (Fin.lt_def.mp (S.lt_of_mem_of_lt (S.mem_cellOf x) (S.minEntry_mem _) hclt))
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · let i : Fin (a + d + k) := ⟨j.1, by rw [← length_twoRowTableauToList S]; exact j.2⟩
    have hstep : twoRowTableauStep S i = .d := (getElem_twoRowTableauToList S j.1 j.2).symm.trans hj
    rcases (twoRowTableauStep_eq_d_iff S i).mp hstep with ⟨hc1, hmin_ne⟩
    set x := twoRowIdxEquiv hda k i
    have hx_gt : S.minEntry (S.cellOf x) < x :=
      lt_of_le_of_ne (S.minEntry_le_of_mem (S.mem_cellOf x)) hmin_ne.symm
    let i₀ := (twoRowIdxEquiv hda k).symm (S.minEntry (S.cellOf x))
    have hi₀_lt : i₀.1 < (twoRowTableauToList S).length := by
      rw [length_twoRowTableauToList]; exact i₀.2
    have hxi₀ : twoRowIdxEquiv hda k i₀ = S.minEntry (S.cellOf x) := Equiv.apply_symm_apply _ _
    have hcell₀ : S.cellOf (twoRowIdxEquiv hda k i₀) = S.cellOf x := by
      rw [hxi₀]; exact S.mem_iff_cellOf_eq.mp (S.minEntry_mem (S.cellOf x))
    refine ⟨⟨i₀.1, hi₀_lt⟩, ?_, ?_⟩
    · change i₀.1 < j.1
      rw [show i₀.1 = (S.minEntry (S.cellOf x)).1 by simp [i₀, twoRowIdxEquiv]]
      exact Fin.lt_def.mp hx_gt
    · change (twoRowTableauToList S)[i₀.1]'hi₀_lt = .D; rw [getElem_twoRowTableauToList]
      exact (twoRowTableauStep_eq_D_iff S i₀).mpr ⟨by rw [hcell₀, hc1], by rw [hcell₀, hxi₀]⟩

private def stepRow : BicoloredStep → ℕ | .U | .u => 0 | .D | .d => 1
private def stepCol (w : List BicoloredStep) (j : ℕ) : BicoloredStep → ℕ
  | .U => upCount (w.take j) | .u => upCount (w.take j) - 1
  | .D => downCount (w.take j) | .d => downCount (w.take j) - 1
private lemma stepCol_U (w : List BicoloredStep) (j : ℕ) : stepCol w j .U = upCount (w.take j) :=
  rfl
private lemma stepCol_u (w : List BicoloredStep) (j : ℕ) :
    stepCol w j .u = upCount (w.take j) - 1 := rfl
private lemma stepCol_D (w : List BicoloredStep) (j : ℕ) : stepCol w j .D = downCount (w.take j) :=
  rfl
private lemma stepCol_d (w : List BicoloredStep) (j : ℕ) :
    stepCol w j .d = downCount (w.take j) - 1 := rfl
private lemma count_take_lt_count_of_getElem {w : List BicoloredStep} {j : ℕ} (hj : j < w.length)
    {s : BicoloredStep} (hs : w[j] = s) : (w.take j).count s < w.count s := by
  conv_rhs => rw [← List.take_append_drop j w, List.drop_eq_getElem_cons hj]
  simp [hs]
private lemma exists_index_count_take_eq {w : List BicoloredStep} (s : BicoloredStep)
    (r : ℕ) (hr : r < w.count s) : ∃ j : Fin w.length, w[j] = s ∧ (w.take j.1).count s = r := by
  induction w generalizing r with
  | nil => simp at hr
  | cons head tail ih =>
    by_cases hhead : head = s
    · subst hhead; rcases r with _ | r
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, rfl⟩
      · simp only [List.count_cons_self] at hr
        obtain ⟨j, hj_eq, hj_cnt⟩ := ih r (by omega)
        exact ⟨j.succ, hj_eq, by simp [hj_cnt]⟩
    · rw [List.count_cons_of_ne hhead] at hr
      obtain ⟨j, hj_eq, hj_cnt⟩ := ih r hr
      exact ⟨j.succ, hj_eq, by simp [List.count_cons_of_ne hhead, hj_cnt]⟩
private lemma downCount_take_pos_of_d {w : List BicoloredStep} (hd : NoDenimBeforeFirstDown w)
    (j : Fin w.length) (hjd : w[j] = .d) : 1 ≤ downCount (w.take j.1) := by
  obtain ⟨i, hij, hiD⟩ := noDenimBeforeFirstDown_iff.mp hd j hjd
  have hsub : (w.take (i.1 + 1)).Sublist (w.take j.1) := by
    rw [show w.take (i.1 + 1) = (w.take j.1).take (i.1 + 1) by
      rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hij)]]
    exact List.take_sublist _ _
  have hle1 : downCount (w.take (i.1 + 1)) ≤ downCount (w.take j.1) := by
    rw [downCount_def, downCount_def]; exact hsub.count_le .D
  rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some, downCount_append] at hle1
  have hD1 : downCount [w[i.1]] = 1 := by change downCount [w[i]] = 1; rw [hiD]; rfl
  omega
private lemma upCount_take_succ_of_stepRow_zero {w : List BicoloredStep} (hu : NoUmberAtZero w)
    (j : Fin w.length) (hr0 : stepRow w[j.1] = 0) :
    upCount (w.take (j.1 + 1)) = stepCol w j.1 w[j.1] + 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.2, Option.toList_some, upCount_append]
  cases h : w[j.1] with
  | U => rfl
  | D | d => simp [h, stepRow] at hr0
  | u =>
    have hp := noUmberAtZero_iff.mp hu j h; rw [prefixHeight_eq_upCount_sub_downCount] at hp
    change upCount (w.take j.1) + 0 = upCount (w.take j.1) - 1 + 1; omega
private lemma downCount_take_succ_of_stepRow_one {w : List BicoloredStep}
    (hd : NoDenimBeforeFirstDown w) (j : Fin w.length) (hr1 : stepRow w[j.1] = 1) :
    downCount (w.take (j.1 + 1)) = stepCol w j.1 w[j.1] + 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.2, Option.toList_some, downCount_append]
  cases h : w[j.1] with
  | U | u => simp [h, stepRow] at hr1
  | D => rfl
  | d =>
    have hp := downCount_take_pos_of_d hd j h
    change downCount (w.take j.1) + 0 = downCount (w.take j.1) - 1 + 1; omega
private lemma twoRow_word_counts {a d k : ℕ} {w : List BicoloredStep}
    (hlen : w.length = a + d + k) (hend : prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ))
    (hhoriz : horizCount w = k) : w.count .U = a ∧ w.count .D = d := by
  have h1 := upCount_add_downCount_add_horizCount w
  have h2 := hend; rw [prefixHeight_of_length_le hlen.le] at h2
  rw [← upCount_def, ← downCount_def]; omega
private def pathCellOf {a d k : ℕ} (hda : d ≤ a) (w : List BicoloredStep)
    (hlen : w.length = a + d + k) (_hnonneg : IsNonnegPath w)
    (hend : prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ))
    (hu : NoUmberAtZero w) (hd : NoDenimBeforeFirstDown w) (hhoriz : horizCount w = k)
    (x : Fin (Fintype.card ↥(twoRow a d hda).cells + k)) : ↥(twoRow a d hda).cells :=
  have hcard : Fintype.card ↥(twoRow a d hda).cells + k = a + d + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRow]
  have hcnt := twoRow_word_counts hlen hend hhoriz; let j : Fin w.length := ⟨x.1, by omega⟩
  ⟨(stepRow w[j.1], stepCol w j.1 w[j.1]), by
    rw [YoungDiagram.mem_cells, mem_twoRow_iff]; cases hs : w[j.1] with
    | U => exact Or.inl ⟨rfl, by
        rw [stepCol_U, upCount_def, ← hcnt.1]; exact count_take_lt_count_of_getElem j.2 hs⟩
    | D => exact Or.inr ⟨rfl, by
        rw [stepCol_D, downCount_def, ← hcnt.2]; exact count_take_lt_count_of_getElem j.2 hs⟩
    | u =>
      have hp := noUmberAtZero_iff.mp hu j hs; rw [prefixHeight_eq_upCount_sub_downCount] at hp
      have hle : upCount (w.take j.1) ≤ a := by
        rw [upCount_def, ← hcnt.1]; exact (List.take_sublist j.1 w).count_le .U
      exact Or.inl ⟨rfl, by rw [stepCol_u]; omega⟩
    | d =>
      have hp := downCount_take_pos_of_d hd j hs
      have hle : downCount (w.take j.1) ≤ d := by
        rw [downCount_def, ← hcnt.2]; exact (List.take_sublist j.1 w).count_le .D
      exact Or.inr ⟨rfl, by rw [stepCol_d]; omega⟩⟩
private lemma pathCellOf_surjective {a d k : ℕ} (hda : d ≤ a) (w : List BicoloredStep)
    (hlen : w.length = a + d + k) (hnonneg : IsNonnegPath w)
    (hend : prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ))
    (hu : NoUmberAtZero w) (hd : NoDenimBeforeFirstDown w) (hhoriz : horizCount w = k) :
    Function.Surjective (pathCellOf hda w hlen hnonneg hend hu hd hhoriz) := by
  have hcard : Fintype.card ↥(twoRow a d hda).cells + k = a + d + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRow]
  have hcnt := twoRow_word_counts hlen hend hhoriz
  intro c; rcases twoRow_fst_eq_zero_or_one c with ⟨hc0, hca⟩ | ⟨hc1, hcd⟩
  · obtain ⟨j, hjU, hjcnt⟩ := exists_index_count_take_eq .U c.1.2 (by rw [hcnt.1]; exact hca)
    have hjU' : w[j.1] = .U := hjU
    exact ⟨⟨j.1, by omega⟩, Subtype.ext (Prod.ext (by simp [pathCellOf, hjU', stepRow, hc0])
      (by simp [pathCellOf, hjU', stepCol, upCount_def, hjcnt]))⟩
  · obtain ⟨j, hjD, hjcnt⟩ := exists_index_count_take_eq .D c.1.2 (by rw [hcnt.2]; exact hcd)
    have hjD' : w[j.1] = .D := hjD
    exact ⟨⟨j.1, by omega⟩, Subtype.ext (Prod.ext (by simp [pathCellOf, hjD', stepRow, hc1])
      (by simp [pathCellOf, hjD', stepCol, downCount_def, hjcnt]))⟩
private lemma pathCellOf_lt_reflect {a d k : ℕ} (hda : d ≤ a) (w : List BicoloredStep)
    (hlen : w.length = a + d + k) (hnonneg : IsNonnegPath w)
    (hend : prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ))
    (hu : NoUmberAtZero w) (hd : NoDenimBeforeFirstDown w) (hhoriz : horizCount w = k)
    {x y : Fin (Fintype.card ↥(twoRow a d hda).cells + k)}
    (hlt : pathCellOf hda w hlen hnonneg hend hu hd hhoriz x <
      pathCellOf hda w hlen hnonneg hend hu hd hhoriz y) : x < y := by
  by_contra hge; rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hyx
  · exact lt_irrefl _ hlt
  have hcard : Fintype.card ↥(twoRow a d hda).cells + k = a + d + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRow]
  let jx : Fin w.length := ⟨x.1, by omega⟩; let jy : Fin w.length := ⟨y.1, by omega⟩
  have hsub : (w.take (jy.1 + 1)).Sublist (w.take jx.1) := by
    rw [show w.take (jy.1 + 1) = (w.take jx.1).take (jy.1 + 1) by
      rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt (Fin.lt_def.mp hyx))]]
    exact List.take_sublist _ _
  have hup_mono : upCount (w.take (jy.1 + 1)) ≤ upCount (w.take jx.1) := by
    rw [upCount_def, upCount_def]; exact hsub.count_le .U
  have hdown_mono : downCount (w.take (jy.1 + 1)) ≤ downCount (w.take jx.1) := by
    rw [downCount_def, downCount_def]; exact hsub.count_le .D
  rcases SetValuedSYT.cell_lt_iff_ne_and_le.mp hlt with ⟨hne, hrow_le, hcol_le⟩
  have hcell_ne : (stepRow w[jx.1], stepCol w jx.1 w[jx.1]) ≠
      (stepRow w[jy.1], stepCol w jy.1 w[jy.1]) := fun h ↦ hne (Subtype.ext h)
  change stepRow w[jx.1] ≤ stepRow w[jy.1] at hrow_le
  change stepCol w jx.1 w[jx.1] ≤ stepCol w jy.1 w[jy.1] at hcol_le
  have hr_cases : (stepRow w[jx.1] = 0 ∧ stepRow w[jy.1] = 0) ∨
      (stepRow w[jx.1] = 1 ∧ stepRow w[jy.1] = 1) ∨
      (stepRow w[jx.1] = 0 ∧ stepRow w[jy.1] = 1) := by
    cases hsx : w[jx.1] <;> cases hsy : w[jy.1] <;> simp [hsx, hsy, stepRow] at hrow_le ⊢
  rcases hr_cases with ⟨hrx, hry⟩ | ⟨hrx, hry⟩ | ⟨hrx, hry⟩
  · have hy1 := upCount_take_succ_of_stepRow_zero hu jy hry
    have hcx_ge : upCount (w.take jx.1) ≤ stepCol w jx.1 w[jx.1] + 1 := by
      cases hsx : w[jx.1] <;> simp [hsx, stepRow, stepCol] at hrx ⊢; omega
    have hne_col : stepCol w jx.1 w[jx.1] ≠ stepCol w jy.1 w[jy.1] := fun hc ↦
      hcell_ne (Prod.ext (hrx.trans hry.symm) hc)
    omega
  · have hy1 := downCount_take_succ_of_stepRow_one hd jy hry
    have hcx_ge : downCount (w.take jx.1) ≤ stepCol w jx.1 w[jx.1] + 1 := by
      cases hsx : w[jx.1] <;> simp [hsx, stepRow, stepCol] at hrx ⊢; omega
    have hne_col : stepCol w jx.1 w[jx.1] ≠ stepCol w jy.1 w[jy.1] := fun hc ↦
      hcell_ne (Prod.ext (hrx.trans hry.symm) hc)
    omega
  · have hy1 := downCount_take_succ_of_stepRow_one hd jy hry
    have hnn := hnonneg.prefixHeight_nonneg jx.1; rw [prefixHeight_eq_upCount_sub_downCount] at hnn
    cases hsx : w[jx.1] with
    | U => rw [hsx, stepCol_U] at hcol_le; omega
    | D | d => simp [hsx, stepRow] at hrx
    | u =>
      have hp := noUmberAtZero_iff.mp hu jx hsx; rw [prefixHeight_eq_upCount_sub_downCount] at hp
      rw [hsx, stepCol_u] at hcol_le; omega
private noncomputable def twoRowWordToTableau {a d k : ℕ} (hda : d ≤ a)
    (P : {w : List BicoloredStep //
      w.length = a + d + k ∧ IsNonnegPath w ∧ prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ) ∧
        NoUmberAtZero w ∧ NoDenimBeforeFirstDown w ∧ horizCount w = k}) :
    SetValuedSYT (twoRow a d hda) k :=
  SetValuedLinearExtension.ofCellOf
    (pathCellOf hda P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)
    (pathCellOf_surjective hda P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)
    fun _ _ hlt ↦ pathCellOf_lt_reflect hda P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 hlt
private lemma twoRowWordToTableau_toList {a d k : ℕ} (hda : d ≤ a)
    (S : SetValuedSYT (twoRow a d hda) k) :
    twoRowWordToTableau hda ⟨twoRowTableauToList S, length_twoRowTableauToList S,
      twoRowTableauToList_props hda S⟩ = S := by
  have hf : ∀ x : Fin (Fintype.card ↥(twoRow a d hda).cells + k),
      pathCellOf hda (twoRowTableauToList S) (length_twoRowTableauToList S)
        (twoRowTableauToList_props hda S).1 (twoRowTableauToList_props hda S).2.1
        (twoRowTableauToList_props hda S).2.2.1 (twoRowTableauToList_props hda S).2.2.2.1
        (twoRowTableauToList_props hda S).2.2.2.2 x = S.cellOf x := fun x ↦ by
    let i : Fin (a + d + k) := (twoRowIdxEquiv hda k).symm x
    have hix : twoRowIdxEquiv hda k i = x := Equiv.apply_symm_apply _ _
    have hix_val : i.1 = x.1 := rfl
    have hget : (twoRowTableauToList S)[x.1]'(by rw [length_twoRowTableauToList]; exact i.2) =
        twoRowTableauStep S i :=
      (getElem_twoRowTableauToList S x.1 _).trans (congrArg (twoRowTableauStep S) (Fin.ext rfl))
    refine Subtype.ext ?_; dsimp only [pathCellOf]; rw [hget]
    rcases twoRow_fst_eq_zero_or_one (S.cellOf x) with ⟨hc0, _⟩ | ⟨hc1, _⟩
    · have hup : upCount ((twoRowTableauToList S).take i.1) =
          if x = S.minEntry (S.cellOf x) then (S.cellOf x).1.2 else (S.cellOf x).1.2 + 1 := by
        rw [upCount_take_twoRowTableauToList, filter_minEntry_card_eq S 0 a (rowZeroCell_mem hda)
          (fun c _ ↦ by rcases twoRow_fst_eq_zero_or_one c with ⟨_, h⟩ | ⟨_, _⟩ <;> omega)
          i (hix.symm ▸ hc0), hix]
      dsimp only [twoRowTableauStep]; rw [hix, ite_eq_left_iff.mpr (absurd hc0)]
      by_cases hmin : x = S.minEntry (S.cellOf x)
      · rw [ite_eq_left_iff.mpr (absurd hmin)] at hup ⊢
        exact Prod.ext hc0.symm (by simpa [stepCol, hix_val] using hup)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmin] at hup ⊢
        exact Prod.ext hc0.symm (by simp [stepCol, ← hix_val, hup])
    · have hc1_ne : (S.cellOf x).1.1 ≠ 0 := by omega
      have hdown : downCount ((twoRowTableauToList S).take i.1) =
          if x = S.minEntry (S.cellOf x) then (S.cellOf x).1.2 else (S.cellOf x).1.2 + 1 := by
        rw [downCount_take_twoRowTableauToList, filter_minEntry_card_eq S 1 d (rowOneCell_mem hda)
          (fun c _ ↦ by rcases twoRow_fst_eq_zero_or_one c with ⟨_, _⟩ | ⟨_, h⟩ <;> omega)
          i (hix.symm ▸ hc1), hix]
      dsimp only [twoRowTableauStep]; rw [hix, ite_eq_right_iff.mpr fun h ↦ absurd h hc1_ne]
      by_cases hmin : x = S.minEntry (S.cellOf x)
      · rw [ite_eq_left_iff.mpr (absurd hmin)] at hdown ⊢
        exact Prod.ext hc1.symm (by simpa [stepCol, hix_val] using hdown)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmin] at hdown ⊢
        exact Prod.ext hc1.symm (by simp [stepCol, ← hix_val, hdown])
  refine SetValuedLinearExtension.ext fun c ↦ Finset.ext fun x ↦ ?_
  rw [twoRowWordToTableau, SetValuedLinearExtension.mem_ofCellOf, hf,
    SetValuedLinearExtension.mem_iff_cellOf_eq]
private lemma twoRowWordToTableau_injective {a d k : ℕ} (hda : d ≤ a) :
    Function.Injective (twoRowWordToTableau (k := k) hda) := by
  intro P₁ P₂ hS
  have hcard : Fintype.card ↥(twoRow a d hda).cells + k = a + d + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRow]
  have hfx : ∀ x,
      pathCellOf hda P₁.1 P₁.2.1 P₁.2.2.1 P₁.2.2.2.1 P₁.2.2.2.2.1 P₁.2.2.2.2.2.1 P₁.2.2.2.2.2.2 x =
      pathCellOf hda P₂.1 P₂.2.1 P₂.2.2.1 P₂.2.2.2.1 P₂.2.2.2.2.1 P₂.2.2.2.2.2.1 P₂.2.2.2.2.2.2 x :=
    fun x ↦ by simpa only [twoRowWordToTableau, SetValuedLinearExtension.cellOf_ofCellOf] using
                congrArg (fun T ↦ T.cellOf x) hS
  have htake : ∀ n ≤ a + d + k, P₁.1.take n = P₂.1.take n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; have hprev := ih (Nat.le_of_succ_le hj)
      have hj₁ : j < P₁.1.length := by rw [P₁.2.1]; omega
      have hj₂ : j < P₂.1.length := by rw [P₂.2.1]; omega
      rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hj₁,
        List.getElem?_eq_getElem hj₂, Option.toList_some, Option.toList_some, hprev]
      congr 2
      have hcell := congrArg Subtype.val (hfx ⟨j, by omega⟩)
      have hrow : stepRow (P₁.1[j]'hj₁) = stepRow (P₂.1[j]'hj₂) := congrArg Prod.fst hcell
      have hcol : stepCol P₁.1 j (P₁.1[j]'hj₁) = stepCol P₂.1 j (P₂.1[j]'hj₂) :=
        congrArg Prod.snd hcell
      have hu12 : P₁.1[j]'hj₁ = .u ∨ P₂.1[j]'hj₂ = .u → 1 ≤ upCount (P₂.1.take j) := by
        rintro (hs | hs)
        · have hp : 0 < prefixHeight P₁.1 j := noUmberAtZero_iff.mp P₁.2.2.2.2.1 ⟨j, hj₁⟩ hs
          rw [prefixHeight_eq_upCount_sub_downCount, hprev] at hp; omega
        · have hp : 0 < prefixHeight P₂.1 j := noUmberAtZero_iff.mp P₂.2.2.2.2.1 ⟨j, hj₂⟩ hs
          rw [prefixHeight_eq_upCount_sub_downCount] at hp; omega
      have hd12 : P₁.1[j]'hj₁ = .d ∨ P₂.1[j]'hj₂ = .d → 1 ≤ downCount (P₂.1.take j) := by
        rintro (hs | hs)
        · have hp : 1 ≤ downCount (P₁.1.take j) :=
            downCount_take_pos_of_d P₁.2.2.2.2.2.1 ⟨j, hj₁⟩ hs
          rwa [hprev] at hp
        · exact downCount_take_pos_of_d P₂.2.2.2.2.2.1 ⟨j, hj₂⟩ hs
      clear hcell hfx
      cases hs₁ : P₁.1[j]'hj₁ <;> cases hs₂ : P₂.1[j]'hj₂ <;> first | rfl |
        (exfalso; rw [hs₁, hs₂] at hrow hcol; dsimp only [stepRow, stepCol] at hrow hcol
         rw [hprev] at hcol
         try have := hu12 (Or.inl hs₁)
         try have := hu12 (Or.inr hs₂)
         try have := hd12 (Or.inl hs₁)
         try have := hd12 (Or.inr hs₂)
         omega)
  exact Subtype.ext (by
    rw [← List.take_of_length_le P₁.2.1.le, htake (a + d + k) le_rfl,
      List.take_of_length_le P₂.2.1.le])
/-- General bijection between `SetValuedSYT (twoRow a d hda) k` and bicolored paths of length
$a + d + k$ staying weakly above the $x$-axis, ending at height $a - d$, having neither umber
steps at height $0$ nor denim steps before the first down step, and having $k$ horizontal steps. -/
noncomputable def twoRowBicoloredPathEquiv (a d k : ℕ) (hda : d ≤ a) :
    SetValuedSYT (twoRow a d hda) k ≃
      {w : List BicoloredStep //
        w.length = a + d + k ∧ IsNonnegPath w ∧ prefixHeight w (a + d + k) = (a : ℤ) - (d : ℤ) ∧
          NoUmberAtZero w ∧ NoDenimBeforeFirstDown w ∧ horizCount w = k} where
  toFun S := ⟨twoRowTableauToList S, length_twoRowTableauToList S, twoRowTableauToList_props hda S⟩
  invFun := twoRowWordToTableau hda
  left_inv := twoRowWordToTableau_toList hda
  right_inv P := twoRowWordToTableau_injective hda
    (twoRowWordToTableau_toList hda (twoRowWordToTableau hda P))

/-- Bijection $\beta$ between `SetValuedSYT (twoRowRect b) k` and birestricted bicolored Motzkin
paths `Motz12Path (2 * b + k)` having $k$ horizontal steps. -/
noncomputable def betaEquiv (b k : ℕ) :
    SetValuedSYT (twoRowRect b) k ≃ {P : Motz12Path (2 * b + k) // horizCount P.1 = k} :=
  have hlen_eq : b + b + k = 2 * b + k := by omega
  (twoRowBicoloredPathEquiv b b k le_rfl).trans
    { toFun := fun P ↦
        ⟨⟨P.1, by rw [← hlen_eq]; exact P.2.1, P.2.2.1, by simpa [hlen_eq] using P.2.2.2.1,
            P.2.2.2.2.1, P.2.2.2.2.2.1⟩, P.2.2.2.2.2.2⟩
      invFun := fun Q ↦
        ⟨Q.1.toList, by rw [hlen_eq]; exact Q.1.length_eq, Q.1.nonneg,
          by simpa [hlen_eq] using Q.1.end_zero, Q.1.no_umber_zero, Q.1.no_denim_before_down, Q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Underlying step list of `betaEquiv b k S`. -/
theorem toList_betaEquiv (b k : ℕ) (S : SetValuedSYT (twoRowRect b) k) :
    (betaEquiv b k S).1.toList = twoRowTableauToList S := by rfl
/-- Number of horizontal steps of `betaEquiv b k S` is $k$. -/
@[simp] theorem horizCount_betaEquiv (b k : ℕ) (S : SetValuedSYT (twoRowRect b) k) :
    horizCount (betaEquiv b k S).1.toList = k := (betaEquiv b k S).2
/-- Number of up steps of `betaEquiv b k S` is $b$. -/
@[simp] theorem upCount_betaEquiv (b k : ℕ) (S : SetValuedSYT (twoRowRect b) k) :
    upCount (betaEquiv b k S).1.toList = b := by
  have h1 := (betaEquiv b k S).1.upCount_eq_downCount
  have h2 := upCount_add_downCount_add_horizCount (betaEquiv b k S).1.toList
  rw [(betaEquiv b k S).1.length_eq, horizCount_betaEquiv] at h2; omega
/-- Number of down steps of `betaEquiv b k S` is $b$. -/
@[simp] theorem downCount_betaEquiv (b k : ℕ) (S : SetValuedSYT (twoRowRect b) k) :
    downCount (betaEquiv b k S).1.toList = b := by
  rw [← (betaEquiv b k S).1.upCount_eq_downCount, upCount_betaEquiv]

/-- Step characterization of `betaEquiv`: step `i` is `U` (resp. `u`, `D`, `d`) according to
whether the corresponding entry is minimal or non-minimal in row $0$ or row $1$. -/
theorem getElem_betaEquiv (b k : ℕ) (S : SetValuedSYT (twoRowRect b) k)
    (i : Fin (2 * b + k)) :
    let hcard : 2 * b + k = Fintype.card ↥(twoRowRect b).cells + k := by
      rw [SetValuedSYT.card_cells_eq, card_twoRowRect]
    let x := finCongr hcard i
    ((betaEquiv b k S).1.toList)[i.1]'(by rw [(betaEquiv b k S).1.length_eq]; exact i.2) =
      if (S.cellOf x).1.1 = 0 then if x = S.minEntry (S.cellOf x) then .U else .u
      else if x = S.minEntry (S.cellOf x) then .D else .d := by
  simp only [toList_betaEquiv, twoRowTableauToList, List.getElem_ofFn, twoRowTableauStep,
    twoRowIdxEquiv]; rfl

end Papers.arxiv_2410_04860
