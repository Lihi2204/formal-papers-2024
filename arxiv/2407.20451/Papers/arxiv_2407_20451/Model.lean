module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Wyse, Eric Foxall, "Opinion
   response functions are key to understanding tipping of social conventions", arXiv:2407.20451
   (v3), https://arxiv.org/abs/2407.20451v3, DOI: https://doi.org/10.1088/1742-5468/ad86b6.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opinion Dynamics Memory-Bank Model and Opinion Response Functions

Core mathematical objects for the two-opinion FIFO memory-bank agent-based and mean-field ODE
model of social convention tipping studied in Wyse and Foxall (`arXiv:2407.20451v3`).

## Main declarations

- `Opinion`: Binary opinion alphabet `{A, B}` with involution `Opinion.flip`.
- `MemoryState`: Memory bank state space `S = {A, B}^M` of length `M`.
- `updateState`, `preimageSet`: First-in-first-out memory update `σ_O` and preimage `σ⁻¹(x)`.
- `countA`, `popA`, `popU`, `popB`: Count `N(x)` of `A`-memories and group mass sums.
- `rateA`, `rateB`, `rateB_eq_one_sub_rateA`: Per-capita speaking/listening rates (`lem:ratesum`).
- `odeVectorField`, `jumpRateVectorField_eq_odeVectorField`: Mean-field ODE vector field and
  equivalence with the density-dependent Markov chain jump-rate sum.
- `stationaryProduct`, `speakProbA`, `orfPhi`, `orfPsi`, `IsOrfFixedPoint`: Product stationary
  measure `π_r`, speaking probability `s(x)`, and opinion response functions `Φ` and `Ψ_{C_M}`.

## Source correspondence

- `main.tex` Section 2.1–2.4 (`Sect:GeneralFramework`,
  `Sect:ABM_Methods`, `Sect:ODE_Methods`, `Sect:OpResp_Methods`), equations `(1)`–`(11)`,
  Lemma `lem:ratesum`, and Definition 2.1.

## Formalization Notes

Equations `(3)` and `(4)` in `main.tex` invert the `<` and `>`
inequalities in `P_A, P_B` and `p_A(y), p_B(y)`; `popA` and `popB` follow the paper's actual
majority convention `N(x) > M/2` (holding `A`) and `N(x) < M/2` (holding `B`), matching equation
`(9)`, Sections 2.3.1–2.3.4, and the identity `p_A(y) + (1/2) p_U(y) = ∑_x y_x s(x)`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_20451

/-- Binary opinion held or spoken by an individual (`A` or `B`). -/
inductive Opinion : Type
  | A
  | B
  deriving DecidableEq, Repr

instance : Fintype Opinion where
  elems := {.A, .B}
  complete := by
    rintro (_ | _) <;> simp

@[simp]
lemma card_opinion : Fintype.card Opinion = 2 := rfl

lemma sum_opinion (f : Opinion → ℝ) : ∑ o : Opinion, f o = f .A + f .B := by
  change ∑ o ∈ ({.A, .B} : Finset Opinion), f o = f .A + f .B
  rw [Finset.sum_pair (by decide)]

/-- Involutive exchange of opinions `A ↔ B`. -/
def Opinion.flip : Opinion → Opinion
  | .A => .B
  | .B => .A

@[simp]
lemma Opinion.flip_A : Opinion.A.flip = .B := by simp [Opinion.flip]

@[simp]
lemma Opinion.flip_B : Opinion.B.flip = .A := by simp [Opinion.flip]

@[simp]
lemma Opinion.flip_flip (o : Opinion) : o.flip.flip = o := by
  cases o <;> simp

@[simp]
lemma Opinion.flip_eq_A_iff (o : Opinion) : o.flip = .A ↔ o = .B := by
  cases o <;> simp

@[simp]
lemma Opinion.flip_eq_B_iff (o : Opinion) : o.flip = .B ↔ o = .A := by
  cases o <;> simp

lemma Opinion.flip_injective : Function.Injective Opinion.flip := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp_all

lemma Opinion.flip_bijective : Function.Bijective Opinion.flip :=
  ⟨Opinion.flip_injective, fun o ↦ ⟨o.flip, o.flip_flip⟩⟩

/-- Memory bank state space `S = {A, B}^M` of ordered length-`M` opinion histories. -/
abbrev MemoryState (M : ℕ) : Type := Fin M → Opinion

/-- Complement a memory bank entrywise (`A ↔ B`). -/
def flipState {M : ℕ} (x : MemoryState M) : MemoryState M :=
  fun i ↦ (x i).flip

lemma flipState_def {M : ℕ} (x : MemoryState M) :
    flipState x = fun i ↦ (x i).flip := by ext i; simp [flipState]

@[simp]
lemma flipState_apply {M : ℕ} (x : MemoryState M) (i : Fin M) :
    flipState x i = (x i).flip := by simp [flipState]

@[simp]
lemma flipState_flipState {M : ℕ} (x : MemoryState M) :
    flipState (flipState x) = x := by
  ext i
  simp

lemma flipState_injective {M : ℕ} : Function.Injective (@flipState M) := by
  intro x₁ x₂ h
  simpa using congrArg flipState h

lemma flipState_bijective {M : ℕ} : Function.Bijective (@flipState M) :=
  ⟨flipState_injective, fun x ↦ ⟨flipState x, flipState_flipState x⟩⟩

/-- FIFO memory update `σ_O(x₁, ..., x_M) = (O, x₁, ..., x_{M-1})` upon hearing opinion `O`. -/
def updateState {M : ℕ} (o : Opinion) (x : MemoryState M) : MemoryState M :=
  fun i ↦ if hi : i.1 = 0 then o else x ⟨i.1 - 1, by omega⟩

lemma updateState_def {M : ℕ} (o : Opinion) (x : MemoryState M) :
    updateState o x = fun i ↦ if i.1 = 0 then o else x ⟨i.1 - 1, by omega⟩ := by
  ext i
  simp [updateState]

@[simp]
lemma updateState_zero {M : ℕ} (hm : 0 < M) (o : Opinion) (x : MemoryState M) :
    updateState o x ⟨0, hm⟩ = o := by
  simp [updateState]

@[simp]
lemma updateState_succ {M : ℕ} (o : Opinion) (x : MemoryState M) (i : Fin (M - 1)) :
    updateState o x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ =
      x ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le M 1)⟩ := by
  simp [updateState]

/-- Preimage set `σ⁻¹(x) = {w ∈ S : σ_{x₁}(w) = x}` of states updating into `x`. -/
def preimageSet {M : ℕ} (hm : 0 < M) (x : MemoryState M) : Finset (MemoryState M) :=
  Finset.univ.filter fun w ↦ updateState (x ⟨0, hm⟩) w = x

lemma preimageSet_def {M : ℕ} (hm : 0 < M) (x : MemoryState M) :
    preimageSet hm x = Finset.univ.filter fun w ↦ updateState (x ⟨0, hm⟩) w = x := by
  simp [preimageSet]

@[simp]
lemma mem_preimageSet {M : ℕ} (hm : 0 < M) (x w : MemoryState M) :
    w ∈ preimageSet hm x ↔ updateState (x ⟨0, hm⟩) w = x := by
  simp [preimageSet]

lemma updateState_eq_iff {M : ℕ} (hm : 0 < M) (o : Opinion) (w x : MemoryState M) :
    updateState o w = x ↔
      o = x ⟨0, hm⟩ ∧
        ∀ i : Fin (M - 1),
          w ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le M 1)⟩ = x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrFun h ⟨0, hm⟩
    · intro i
      have hsucc := congrFun h ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
      simpa using hsucc
  · rintro ⟨ho, htail⟩
    ext i
    rcases i with ⟨_ | k, hk⟩
    · simp [ho]
    · have hk' : k < M - 1 := Nat.lt_sub_of_add_lt hk
      have htk := htail ⟨k, hk'⟩
      simpa [updateState] using htk

lemma mem_preimageSet_iff {M : ℕ} (hm : 0 < M) (x w : MemoryState M) :
    w ∈ preimageSet hm x ↔
      ∀ i : Fin (M - 1),
        w ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le M 1)⟩ = x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  rw [mem_preimageSet, updateState_eq_iff hm]
  simp

/-- Append an oldest memory `o` at the end of the shifted tail `(x₂, ..., x_M)`. -/
def appendTail {M : ℕ} (x : MemoryState M) (o : Opinion) : MemoryState M :=
  fun i ↦ if hi : i.1 = M - 1 then o else x ⟨i.1 + 1, by omega⟩

lemma appendTail_def {M : ℕ} (x : MemoryState M) (o : Opinion) :
    appendTail x o = fun i ↦ if hi : i.1 = M - 1 then o else x ⟨i.1 + 1, by omega⟩ := by
  ext i
  simp [appendTail]

lemma appendTail_mem_preimageSet {M : ℕ} (hm : 0 < M) (x : MemoryState M) (o : Opinion) :
    appendTail x o ∈ preimageSet hm x := by
  rw [mem_preimageSet_iff]
  intro i
  have hi : i.1 ≠ M - 1 := ne_of_lt i.2
  simp [appendTail, hi]

lemma sum_preimageSet {M : ℕ} (hm : 0 < M) (x : MemoryState M) (f : MemoryState M → ℝ) :
    ∑ w ∈ preimageSet hm x, f w = ∑ o : Opinion, f (appendTail x o) := by
  refine Finset.sum_nbij' (fun w ↦ w ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩)
    (fun o ↦ appendTail x o) ?_ ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro o _
    exact Finset.mem_coe.mpr (appendTail_mem_preimageSet hm x o)
  · intro w hw
    have hw' := (mem_preimageSet_iff hm x w).mp (Finset.mem_coe.mp hw)
    ext i
    by_cases hi : i.1 = M - 1
    · have hfin : i = ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hi
      subst hfin
      simp [appendTail]
    · have hi' : i.1 < M - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hi
      simpa [appendTail, hi] using (hw' ⟨i.1, hi'⟩).symm
  · intro o _
    simp [appendTail]
  · intro w hw
    have hw' := (mem_preimageSet_iff hm x w).mp (Finset.mem_coe.mp hw)
    congr 1
    ext i
    by_cases hi : i.1 = M - 1
    · have hfin : i = ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hi
      subst hfin
      simp [appendTail]
    · have hi' : i.1 < M - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hi
      simpa [appendTail, hi] using hw' ⟨i.1, hi'⟩

/-- Number `N(x)` of `A`-entries in a memory bank `x`. -/
def countA {M : ℕ} (x : MemoryState M) : ℕ :=
  (Finset.univ.filter fun i : Fin M ↦ x i = .A).card

lemma countA_def {M : ℕ} (x : MemoryState M) :
    countA x = (Finset.univ.filter fun i : Fin M ↦ x i = .A).card := by
  simp [countA]

lemma countA_le {M : ℕ} (x : MemoryState M) : countA x ≤ M := by
  calc
    countA x ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := Finset.card_fin M

lemma countA_flipState {M : ℕ} (x : MemoryState M) :
    countA (flipState x) = M - countA x := by
  have hpart :
      (Finset.univ.filter fun i : Fin M ↦ x i = .A).card +
        (Finset.univ.filter fun i : Fin M ↦ ¬ x i = .A).card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have hcomp :
      (Finset.univ.filter fun i : Fin M ↦ flipState x i = .A) =
        (Finset.univ.filter fun i : Fin M ↦ ¬ x i = .A) := by
    ext i
    cases hxi : x i <;> simp [flipState, hxi]
  rw [countA_def, hcomp, countA_def]
  omega

lemma countA_cons {M : ℕ} (o : Opinion) (x : MemoryState M) :
    countA (Fin.cons o x) = (if o = .A then 1 else 0) + countA x := by
  rw [countA_def, countA_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases o <;> simp

lemma card_filter_countA (M k : ℕ) :
    (Finset.univ.filter fun x : MemoryState M ↦ countA x = k).card = M.choose k := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero =>
      have huniv :
          (Finset.univ.filter fun x : MemoryState 0 ↦ countA x = 0) =
            (Finset.univ : Finset (MemoryState 0)) := by
        ext x
        simp [countA_def]
      rw [huniv]
      simp
    | succ k =>
      have hempty :
          (Finset.univ.filter fun x : MemoryState 0 ↦ countA x = k + 1) = ∅ := by
        ext x
        have h0 : countA x = 0 := by simp [countA_def]
        simp [h0]
      rw [hempty]
      simp
  | succ M ih =>
    have hcard :
        (Finset.univ.filter fun x : MemoryState (M + 1) ↦ countA x = k).card =
          (Finset.univ.filter fun p : Opinion × MemoryState M ↦
            countA (Fin.cons p.1 p.2) = k).card := by
      refine Finset.card_nbij' (fun x ↦ (x 0, Fin.tail x)) (fun p ↦ Fin.cons p.1 p.2)
        ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [Fin.cons_self_tail] using hx.2
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2⟩
      · intro x _
        exact Fin.cons_self_tail x
      · intro p _
        ext <;> simp
    rw [hcard]
    have hsplit :
        (Finset.univ.filter fun p : Opinion × MemoryState M ↦
          countA (Fin.cons p.1 p.2) = k) =
        ((Finset.univ.filter fun x : MemoryState M ↦ 1 + countA x = k).image (fun x ↦ (.A, x))) ∪
        ((Finset.univ.filter fun x : MemoryState M ↦ countA x = k).image (fun x ↦ (.B, x))) := by
      ext ⟨o, x⟩
      cases o <;> simp [countA_cons]
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      cases k with
      | zero =>
        have hempty :
            (Finset.univ.filter fun x : MemoryState M ↦ 1 + countA x = 0) = ∅ := by
          ext x
          simp
        rw [hempty, Finset.card_empty, zero_add, ih 0, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        have hpred :
            (Finset.univ.filter fun x : MemoryState M ↦ 1 + countA x = k + 1) =
              (Finset.univ.filter fun x : MemoryState M ↦ countA x = k) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hpred, ih k, ih (k + 1), Nat.choose_succ_succ]
    · rw [Finset.disjoint_left]
      simp

/-- Uncommitted mass `p_A(y) = ∑_{N(x) > M/2} y_x` holding opinion `A`. -/
def popA {M : ℕ} (y : MemoryState M → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ M < 2 * countA x, y x

lemma popA_def {M : ℕ} (y : MemoryState M → ℝ) :
    popA y = ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ M < 2 * countA x, y x := by
  simp [popA]

/-- Uncommitted mass `p_U(y) = ∑_{N(x) = M/2} y_x` of undecided individuals. -/
def popU {M : ℕ} (y : MemoryState M → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x = M, y x

lemma popU_def {M : ℕ} (y : MemoryState M → ℝ) :
    popU y = ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x = M, y x := by
  simp [popU]

/-- Uncommitted mass `p_B(y) = ∑_{N(x) < M/2} y_x` holding opinion `B`. -/
def popB {M : ℕ} (y : MemoryState M → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x < M, y x

lemma popB_def {M : ℕ} (y : MemoryState M → ℝ) :
    popB y = ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x < M, y x := by
  simp [popB]

lemma popA_add_popU_add_popB {M : ℕ} (y : MemoryState M → ℝ) :
    popA y + popU y + popB y = ∑ x : MemoryState M, y x := by
  rw [popA_def, popU_def, popB_def]
  have h1 :
      (∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ M < 2 * countA x, y x) +
        (∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x = M, y x) =
        ∑ x ∈ Finset.univ.filter fun x : MemoryState M ↦ M ≤ 2 * countA x, y x := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_filter]
      intro x _ hgt heq
      omega
  have h2 :
      (Finset.univ.filter fun x : MemoryState M ↦ 2 * countA x < M) =
        (Finset.univ.filter fun x : MemoryState M ↦ ¬ M ≤ 2 * countA x) := by
    ext x
    simp
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]

/-- Speaking/listening rate `r_A(y) = C_M + p_A(y) + (1/2) p_U(y)` of opinion `A`. -/
noncomputable def rateA {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) : ℝ :=
  cM + popA y + (1 / 2 : ℝ) * popU y

lemma rateA_def {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) :
    rateA cM y = cM + popA y + (1 / 2 : ℝ) * popU y := by
  simp [rateA]

/-- Speaking/listening rate `r_B(y) = p_B(y) + (1/2) p_U(y)` of opinion `B`. -/
noncomputable def rateB {M : ℕ} (y : MemoryState M → ℝ) : ℝ :=
  popB y + (1 / 2 : ℝ) * popU y

lemma rateB_def {M : ℕ} (y : MemoryState M → ℝ) :
    rateB y = popB y + (1 / 2 : ℝ) * popU y := by
  simp [rateB]

/-- **Lemma 2.1 (`lem:ratesum`)**: If the uncommitted population mass satisfies
`∑_{x ∈ S} y_x = 1 - C_M`, then `r_B(y) = 1 - r_A(y)`. -/
theorem rateB_eq_one_sub_rateA {M : ℕ} {cM : ℝ} {y : MemoryState M → ℝ}
    (hy : ∑ x : MemoryState M, y x = 1 - cM) :
    rateB y = 1 - rateA cM y := by
  have hsum : rateA cM y + rateB y = 1 := by
    calc
      rateA cM y + rateB y = cM + (popA y + popU y + popB y) := by
        rw [rateA_def, rateB_def]
        ring
      _ = cM + ∑ x : MemoryState M, y x := by rw [popA_add_popU_add_popB]
      _ = 1 := by linarith
  linarith

/-- Opinion-indexed speaking rate `r_O(y)` for `O ∈ {A, B}`. -/
noncomputable def rateOpinion {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) : Opinion → ℝ
  | .A => rateA cM y
  | .B => rateB y

@[simp]
lemma rateOpinion_A {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) :
    rateOpinion cM y .A = rateA cM y := by
  simp [rateOpinion]

@[simp]
lemma rateOpinion_B {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) :
    rateOpinion cM y .B = rateB y := by
  simp [rateOpinion]

/-- Right-hand side of the mean-field ODE system `(6)`:
`dy_x/dt = -y_x + r_{x₁}(y) ∑_{w ∈ σ⁻¹(x)} y_w`. -/
noncomputable def odeVectorField {M : ℕ} (hm : 0 < M) (cM : ℝ) (y : MemoryState M → ℝ)
    (x : MemoryState M) : ℝ :=
  -y x + rateOpinion cM y (x ⟨0, hm⟩) * ∑ w ∈ preimageSet hm x, y w

lemma odeVectorField_def {M : ℕ} (hm : 0 < M) (cM : ℝ) (y : MemoryState M → ℝ)
    (x : MemoryState M) :
    odeVectorField hm cM y x =
      -y x + rateOpinion cM y (x ⟨0, hm⟩) * ∑ w ∈ preimageSet hm x, y w := by
  simp [odeVectorField]

/-- Density-dependent Markov chain jump-rate vector field `F(y) = ∑_Z Z f_Z(y)`. -/
noncomputable def jumpRateVectorField {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ)
    (x : MemoryState M) : ℝ :=
  ∑ w : MemoryState M, ∑ o : Opinion,
    rateOpinion cM y o * y w *
      ((if updateState o w = x then (1 : ℝ) else 0) - if w = x then 1 else 0)

lemma jumpRateVectorField_def {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) (x : MemoryState M) :
    jumpRateVectorField cM y x =
      ∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w *
          ((if updateState o w = x then (1 : ℝ) else 0) - if w = x then 1 else 0) := by
  simp [jumpRateVectorField]

/-- Equivalence between the density-dependent jump-rate vector field `∑_Z Z f_Z(y)` and the
inflow-outflow ODE vector field `(6)` on the mass simplex `∑_w y_w = 1 - C_M`. -/
theorem jumpRateVectorField_eq_odeVectorField {M : ℕ} (hm : 0 < M) {cM : ℝ}
    {y : MemoryState M → ℝ} (hy : ∑ w : MemoryState M, y w = 1 - cM) (x : MemoryState M) :
    jumpRateVectorField cM y x = odeVectorField hm cM y x := by
  have hrsum : rateA cM y + rateB y = 1 := by
    have := rateB_eq_one_sub_rateA hy
    linarith
  rw [jumpRateVectorField_def, odeVectorField_def]
  have hsplit :
      (∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w *
          ((if updateState o w = x then (1 : ℝ) else 0) - if w = x then 1 else 0)) =
      (∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w * (if updateState o w = x then (1 : ℝ) else 0)) -
      (∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w * (if w = x then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    ring
  rw [hsplit]
  have hout :
      (∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w * (if w = x then (1 : ℝ) else 0)) = y x := by
    have hinner :
        ∀ w : MemoryState M,
          (∑ o : Opinion, rateOpinion cM y o * y w * (if w = x then (1 : ℝ) else 0)) =
            if w = x then y x else 0 := by
      intro w
      by_cases hwx : w = x
      · subst hwx
        rw [sum_opinion]
        simp only [↓reduceIte, mul_one, rateOpinion_A, rateOpinion_B]
        calc
          rateA cM y * y w + rateB y * y w = (rateA cM y + rateB y) * y w := by ring
          _ = y w := by rw [hrsum, one_mul]
      · simp [hwx]
    simp_rw [hinner]
    simp
  have hin :
      (∑ w : MemoryState M, ∑ o : Opinion,
        rateOpinion cM y o * y w * (if updateState o w = x then (1 : ℝ) else 0)) =
      rateOpinion cM y (x ⟨0, hm⟩) * ∑ w ∈ preimageSet hm x, y w := by
    rw [Finset.sum_comm (f := fun w o ↦
      rateOpinion cM y o * y w * (if updateState o w = x then (1 : ℝ) else 0)), sum_opinion]
    have hcases :
        ∀ o : Opinion,
          (∑ w : MemoryState M,
            rateOpinion cM y o * y w * (if updateState o w = x then (1 : ℝ) else 0)) =
          if o = x ⟨0, hm⟩ then
            rateOpinion cM y (x ⟨0, hm⟩) * ∑ w ∈ preimageSet hm x, y w
          else 0 := by
      intro o
      by_cases ho : o = x ⟨0, hm⟩
      · subst ho
        simp only [↓reduceIte, Finset.mul_sum, preimageSet_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : updateState (x ⟨0, hm⟩) w = x <;> simp [hw]
      · have hzero :
            ∀ w : MemoryState M,
              rateOpinion cM y o * y w * (if updateState o w = x then (1 : ℝ) else 0) = 0 := by
          intro w
          have hne : updateState o w ≠ x := by
            intro h
            have := congrFun h ⟨0, hm⟩
            rw [updateState_zero] at this
            exact ho this
          simp [hne]
        simp [ho, hzero]
    rw [hcases .A, hcases .B]
    cases hx0 : x ⟨0, hm⟩ <;> simp
  rw [hin, hout]
  ring

/-- Equilibrium condition `F(y) = 0` for the ODE system `(6)`. -/
def IsOdeEquilibrium {M : ℕ} (hm : 0 < M) (cM : ℝ) (y : MemoryState M → ℝ) : Prop :=
  ∀ x : MemoryState M, odeVectorField hm cM y x = 0

lemma isOdeEquilibrium_iff {M : ℕ} (hm : 0 < M) (cM : ℝ) (y : MemoryState M → ℝ) :
    IsOdeEquilibrium hm cM y ↔ ∀ x : MemoryState M, odeVectorField hm cM y x = 0 := Iff.rfl

/-- Stationary product distribution `π_r(x) = r^{N(x)} (1 - r)^{M - N(x)}` of the decoupled
Markov chain at listening rate `r`. -/
def stationaryProduct {M : ℕ} (r : ℝ) (x : MemoryState M) : ℝ :=
  r ^ countA x * (1 - r) ^ (M - countA x)

lemma stationaryProduct_def {M : ℕ} (r : ℝ) (x : MemoryState M) :
    stationaryProduct r x = r ^ countA x * (1 - r) ^ (M - countA x) := by
  simp [stationaryProduct]

lemma stationaryProduct_eq_prod {M : ℕ} (r : ℝ) (x : MemoryState M) :
    stationaryProduct r x = ∏ i : Fin M, if x i = .A then r else 1 - r := by
  have hprod :
      (∏ i : Fin M, if x i = .A then r else 1 - r) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ x i = .A), r) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ x i = .A), (1 - r)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (p := fun i : Fin M ↦ x i = .A)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [hi.2]
  have hnot :
      (Finset.univ.filter fun i : Fin M ↦ ¬ x i = .A).card = M - countA x := by
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin M ↦ x i = .A)
    rw [Finset.card_fin] at hpart
    rw [countA_def]
    omega
  rw [hprod, Finset.prod_const, Finset.prod_const, hnot, stationaryProduct_def, countA_def]

lemma sum_stationaryProduct_eq_one (M : ℕ) (r : ℝ) :
    ∑ x : MemoryState M, stationaryProduct r x = 1 := by
  simp_rw [stationaryProduct_eq_prod]
  have hpi :
      (∑ x : Fin M → Opinion, ∏ i : Fin M, if x i = .A then r else 1 - r) =
        ∏ _ : Fin M, ∑ o : Opinion, if o = .A then r else 1 - r :=
    (Fintype.prod_sum (fun (_ : Fin M) (o : Opinion) ↦ if o = .A then r else 1 - r)).symm
  rw [hpi]
  have hcoord : ∀ _ : Fin M, (∑ o : Opinion, if o = .A then r else 1 - r) = 1 := by
    intro _
    rw [sum_opinion]
    simp
  rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_const_one]

lemma stationaryProduct_nonneg {M : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : MemoryState M) : 0 ≤ stationaryProduct r x := by
  rw [stationaryProduct_def]
  exact mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (sub_nonneg.mpr hr1) _)

lemma stationaryProduct_flipState {M : ℕ} (r : ℝ) (x : MemoryState M) :
    stationaryProduct (1 - r) (flipState x) = stationaryProduct r x := by
  have hle : countA x ≤ M := countA_le x
  rw [stationaryProduct_def, stationaryProduct_def, countA_flipState]
  have hsub : M - (M - countA x) = countA x := Nat.sub_sub_self hle
  rw [hsub]
  ring

/-- Probability `s(x) ∈ {0, 1/2, 1}` that an individual in state `x` speaks opinion `A`. -/
noncomputable def speakProbA {M : ℕ} (x : MemoryState M) : ℝ :=
  if 2 * countA x < M then 0 else if 2 * countA x = M then 1 / 2 else 1

lemma speakProbA_def {M : ℕ} (x : MemoryState M) :
    speakProbA x = if 2 * countA x < M then 0 else if 2 * countA x = M then 1 / 2 else 1 := by
  simp [speakProbA]

lemma speakProbA_nonneg {M : ℕ} (x : MemoryState M) : 0 ≤ speakProbA x := by
  rw [speakProbA_def]
  split_ifs <;> norm_num

lemma speakProbA_le_one {M : ℕ} (x : MemoryState M) : speakProbA x ≤ 1 := by
  rw [speakProbA_def]
  split_ifs <;> norm_num

lemma speakProbA_flipState {M : ℕ} (x : MemoryState M) :
    speakProbA (flipState x) = 1 - speakProbA x := by
  have hle : countA x ≤ M := countA_le x
  rw [speakProbA_def, speakProbA_def, countA_flipState]
  split_ifs with h1 h2 h3 h4 <;> try omega
  all_goals norm_num

lemma popA_add_half_popU_eq_sum_speakProbA {M : ℕ} (y : MemoryState M → ℝ) :
    popA y + (1 / 2 : ℝ) * popU y = ∑ x : MemoryState M, y x * speakProbA x := by
  rw [popA_def, popU_def, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [speakProbA_def]
  by_cases h1 : 2 * countA x < M
  · have h2 : ¬ 2 * countA x = M := by omega
    have h3 : ¬ M < 2 * countA x := by omega
    simp [h1, h2, h3]
  · by_cases h2 : 2 * countA x = M
    · simp [h2, mul_comm]
    · have h3 : M < 2 * countA x := by omega
      simp [h1, h2, h3]

lemma rateA_eq_cM_add_sum_speakProbA {M : ℕ} (cM : ℝ) (y : MemoryState M → ℝ) :
    rateA cM y = cM + ∑ x : MemoryState M, y x * speakProbA x := by
  rw [rateA_def, add_assoc, popA_add_half_popU_eq_sum_speakProbA]

/-- Opinion response function `Φ(r) = ∑_{x ∈ S} π_r(x) s(x)` without committed minority. -/
noncomputable def orfPhi (M : ℕ) (r : ℝ) : ℝ :=
  ∑ x : MemoryState M, stationaryProduct r x * speakProbA x

lemma orfPhi_def (M : ℕ) (r : ℝ) :
    orfPhi M r = ∑ x : MemoryState M, stationaryProduct r x * speakProbA x := by
  simp [orfPhi]

/-- Opinion response function `Ψ_{C_M}(r) = C_M + (1 - C_M) Φ(r)` with committed minority `C_M`. -/
noncomputable def orfPsi (M : ℕ) (cM r : ℝ) : ℝ :=
  cM + (1 - cM) * orfPhi M r

lemma orfPsi_def (M : ℕ) (cM r : ℝ) :
    orfPsi M cM r = cM + (1 - cM) * orfPhi M r := by
  simp [orfPsi]

/-- **Definition 2.1**: `r ∈ [0, 1]` is a fixed point of `Ψ_{C_M}` if `r = Ψ_{C_M}(r)`. -/
def IsOrfFixedPoint (M : ℕ) (cM r : ℝ) : Prop :=
  r ∈ Set.Icc (0 : ℝ) 1 ∧ r = orfPsi M cM r

@[simp]
lemma isOrfFixedPoint_iff (M : ℕ) (cM r : ℝ) :
    IsOrfFixedPoint M cM r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ r = orfPsi M cM r := Iff.rfl

end Papers.arxiv_2407_20451
