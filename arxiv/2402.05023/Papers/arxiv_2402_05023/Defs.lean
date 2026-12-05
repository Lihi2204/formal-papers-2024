module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Minimally Underactuated Configuration Flat Lagrangian Systems

This module defines the multi-index jet calculus, generalized state control systems, differential
flatness parameterizations, classical mechanical Lagrangian systems, minimally underactuated
configuration flat classical Lagrangian systems, actuation index splittings, and planar aerial
manipulator parameters used across the formalization of `arXiv:2402.05023`.

## Main declarations

* **Multi-indices and jet spaces**: `Papers.arxiv_2402_05023.MultiIndex`,
  `Papers.arxiv_2402_05023.MultiIndex.const`, `Papers.arxiv_2402_05023.MultiIndex.weight`,
  `Papers.arxiv_2402_05023.MultiIndex.natBound`, `Papers.arxiv_2402_05023.JetOrderRange`,
  `Papers.arxiv_2402_05023.JetIdx`, `Papers.arxiv_2402_05023.JetSpace`,
  `Papers.arxiv_2402_05023.jetRestrict`, `Papers.arxiv_2402_05023.jetOfSeq`,
  `Papers.arxiv_2402_05023.eqSeq`, `Papers.arxiv_2402_05023.eqJet`,
  `Papers.arxiv_2402_05023.jetEval`, `Papers.arxiv_2402_05023.jetShiftEquiv`,
  `Papers.arxiv_2402_05023.jetSplitEquiv`, `Papers.arxiv_2402_05023.jetSplice`,
  `Papers.arxiv_2402_05023.jetTotalDeriv`, `Papers.arxiv_2402_05023.jetIterTotalDeriv`.
* **Generalized state dynamics and flatness**: `Papers.arxiv_2402_05023.GeneralizedDynamics`,
  `Papers.arxiv_2402_05023.GeneralizedDynamics.IsSolution`,
  `Papers.arxiv_2402_05023.sysLieDeriv`, `Papers.arxiv_2402_05023.sysIterDeriv`,
  `Papers.arxiv_2402_05023.sysOutputJet`, `Papers.arxiv_2402_05023.prolongMap`,
  `Papers.arxiv_2402_05023.GeneralizedFlatOutput`.
* **Classical and generalized Lagrangian carriers**:
  `Papers.arxiv_2402_05023.MechanicalLagrangian`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.kineticEnergy`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.lagrangian`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.coriolisVec`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.accelField`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.toGeneralizedDynamics`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.IsEquilibrium`,
  `Papers.arxiv_2402_05023.ConfigFlatClassicalLC`, `Papers.arxiv_2402_05023.ActuationSplit`,
  `Papers.arxiv_2402_05023.ActuationSplit.canonical`,
  `Papers.arxiv_2402_05023.ActuationSplit.aerialManipulator`,
  `Papers.arxiv_2402_05023.AerialManipulatorParams`,
  `Papers.arxiv_2402_05023.unitAerialManipulatorParams`.

## Source correspondence

Corresponds to `main.tex`:
* Section 2: multi-indices, weight `#A`, empty-range
  convention `a^j > b^j`, jet index ranges, restrictions, equilibria, shifts, splittings,
  splicing, and total time derivatives.
* Section 3:
  `MechanicalLagrangian`, `ConfigFlatClassicalLC`.
* Section 4:
  `GeneralizedDynamics`, `sysLieDeriv`, `sysIterDeriv`, `sysOutputJet`, `prolongMap`,
  `GeneralizedFlatOutput`.
* Section 5 and Section 5.1: `ActuationSplit`,
  `ActuationSplit.canonical`, `ActuationSplit.aerialManipulator`, `AerialManipulatorParams`,
  `unitAerialManipulatorParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Multi-Indices and Jet Spaces -/

section MultiIndexAndJets

/-- A componentwise integer-valued multi-index of length `m` tracking derivative orders. -/
abbrev MultiIndex (m : ℕ) : Type := Fin m → ℤ

/-- The constant multi-index `(c, ..., c)` of length `m`. -/
def MultiIndex.const (m : ℕ) (c : ℤ) : MultiIndex m := fun _ ↦ c

lemma MultiIndex.const_def (m : ℕ) (c : ℤ) : MultiIndex.const m c = fun _ ↦ c := rfl

@[simp, grind =] lemma MultiIndex.const_apply (m : ℕ) (c : ℤ) (j : Fin m) :
    MultiIndex.const m c j = c := rfl

@[simp] lemma MultiIndex.const_zero (m : ℕ) : MultiIndex.const m 0 = 0 := rfl

/-- Constant multi-index commutes with addition. -/
theorem MultiIndex.const_add (m : ℕ) (a b : ℤ) :
    MultiIndex.const m (a + b) = MultiIndex.const m a + MultiIndex.const m b := rfl

/-- Constant multi-index commutes with subtraction. -/
theorem MultiIndex.const_sub (m : ℕ) (a b : ℤ) :
    MultiIndex.const m (a - b) = MultiIndex.const m a - MultiIndex.const m b := rfl

/-- Pointwise order comparison for constant multi-indices. -/
theorem MultiIndex.const_le_const {m : ℕ} {a b : ℤ} (hab : a ≤ b) :
    MultiIndex.const m a ≤ MultiIndex.const m b := Pi.le_def.mpr fun _ ↦ hab

/-- Adding a nonnegative constant multi-index increases components componentwise. -/
theorem MultiIndex.le_add_const {m : ℕ} (B : MultiIndex m) {c : ℤ} (hc : 0 ≤ c) :
    B ≤ B + MultiIndex.const m c :=
  Pi.le_def.mpr fun j ↦ by simp only [Pi.add_apply, MultiIndex.const_apply]; omega

/-- Step inequality `(B + const m k) + const m 1 ≤ B + const m (k + 1)`. -/
theorem MultiIndex.add_const_add_one_le {m : ℕ} (B : MultiIndex m) (k : ℕ) :
    (B + MultiIndex.const m (k : ℤ)) + MultiIndex.const m 1 ≤
      B + MultiIndex.const m ((k + 1 : ℕ) : ℤ) :=
  Pi.le_def.mpr fun j ↦ by simp only [Pi.add_apply, MultiIndex.const_apply]; omega

/-- Natural-number comparison lifted to constant multi-indices. -/
theorem MultiIndex.const_nat_le {m a b : ℕ} (hab : a ≤ b) :
    MultiIndex.const m (a : ℤ) ≤ MultiIndex.const m (b : ℤ) :=
  MultiIndex.const_le_const (Int.ofNat_le.mpr hab)

/-- One-step inequality `(const m l) + 1 ≤ const m (l + 1)`. -/
theorem MultiIndex.const_add_one_le_succ {m l : ℕ} :
    MultiIndex.const m (l : ℤ) + MultiIndex.const m 1 ≤
      MultiIndex.const m ((l + 1 : ℕ) : ℤ) :=
  Pi.le_def.mpr fun j ↦ by simp only [Pi.add_apply, MultiIndex.const_apply]; omega

/-- The weight `#A = ∑ j, A j` of a multi-index `A`. -/
def MultiIndex.weight {m : ℕ} (A : MultiIndex m) : ℤ := ∑ j : Fin m, A j

lemma MultiIndex.weight_def {m : ℕ} (A : MultiIndex m) :
    MultiIndex.weight A = ∑ j : Fin m, A j := rfl

@[simp, grind =] lemma MultiIndex.weight_zero (m : ℕ) :
    MultiIndex.weight (0 : MultiIndex m) = 0 := by simp [MultiIndex.weight_def]

/-- Multi-index weight is additive. -/
theorem MultiIndex.weight_add {m : ℕ} (A B : MultiIndex m) :
    MultiIndex.weight (A + B) = MultiIndex.weight A + MultiIndex.weight B := by
  simp [MultiIndex.weight_def, Finset.sum_add_distrib]

/-- Multi-index weight respects subtraction. -/
theorem MultiIndex.weight_sub {m : ℕ} (A B : MultiIndex m) :
    MultiIndex.weight (A - B) = MultiIndex.weight A - MultiIndex.weight B := by
  simp [MultiIndex.weight_def, Finset.sum_sub_distrib]

/-- The weight of the constant multi-index `const m c` is `m * c`. -/
theorem MultiIndex.weight_const (m : ℕ) (c : ℤ) :
    MultiIndex.weight (MultiIndex.const m c) = (m : ℤ) * c := by
  simp [MultiIndex.weight_def, MultiIndex.const_def]

/-- A uniform nonnegative natural-number upper bound on all components of a multi-index `A`. -/
def MultiIndex.natBound {m : ℕ} (A : MultiIndex m) : ℕ := ∑ j : Fin m, (A j).toNat

lemma MultiIndex.natBound_def {m : ℕ} (A : MultiIndex m) :
    MultiIndex.natBound A = ∑ j : Fin m, (A j).toNat := rfl

/-- Every component of `A` is bounded above by `MultiIndex.natBound A`. -/
theorem MultiIndex.le_const_natBound {m : ℕ} (A : MultiIndex m) :
    A ≤ MultiIndex.const m (MultiIndex.natBound A : ℤ) := fun j ↦
  (Int.self_le_toNat (A j)).trans <| Int.ofNat_le.mpr <|
    Finset.single_le_sum (f := fun k ↦ (A k).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- The discrete interval of natural-number derivative orders `[a, b]` inside `ℤ`. -/
@[ext] structure JetOrderRange (a b : ℤ) : Type where
  /-- Natural-number derivative order. -/
  val : ℕ
  /-- Interval membership bounds `a ≤ val ≤ b`. -/
  prop : a ≤ (val : ℤ) ∧ (val : ℤ) ≤ b

instance instDecidableEqJetOrderRange (a b : ℤ) : DecidableEq (JetOrderRange a b) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) JetOrderRange.ext_iff.symm

/-- Finite type instance for `JetOrderRange a b` via equivalence with
`Fin (b - max 0 a + 1).toNat`. -/
instance instFintypeJetOrderRange (a b : ℤ) : Fintype (JetOrderRange a b) :=
  Fintype.ofEquiv (Fin (b - max 0 a + 1).toNat)
    { toFun := fun k ↦ ⟨(max 0 a).toNat + k.1, by omega, by omega⟩
      invFun := fun x ↦ ⟨x.1 - (max 0 a).toNat, by have := x.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ JetOrderRange.ext (by have := x.2; dsimp; omega) }

/-- If `b < a`, the derivative order range `JetOrderRange a b` is empty. -/
theorem isEmpty_jetOrderRange_of_lt {a b : ℤ} (h : b < a) : IsEmpty (JetOrderRange a b) :=
  ⟨fun ⟨_, ha, hb⟩ ↦ by omega⟩

/-- If `b < a`, the cardinality of `JetOrderRange a b` is zero. -/
theorem card_jetOrderRange_eq_zero_of_lt {a b : ℤ} (h : b < a) :
    Fintype.card (JetOrderRange a b) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_jetOrderRange_of_lt h)

/-- When `0 ≤ a ≤ b`, the cardinality of `JetOrderRange a b` is `(b - a + 1).toNat`. -/
theorem card_jetOrderRange {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Fintype.card (JetOrderRange a b) = (b - a + 1).toNat := by
  let e : JetOrderRange a b ≃ Fin (b - a + 1).toNat :=
    { toFun := fun ⟨α, _, _⟩ ↦ ⟨α - a.toNat, by omega⟩
      invFun := fun ⟨k, _⟩ ↦ ⟨a.toNat + k, by omega, by omega⟩
      left_inv := fun ⟨α, _, _⟩ ↦ by ext; simp; omega
      right_inv := fun ⟨k, _⟩ ↦ by ext; simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- For `0 ≤ k`, the range `[0, k - 1]` has cardinality `k.toNat` (vanishing when `k = 0`). -/
@[simp] lemma card_jetOrderRange_zero_sub_one {k : ℤ} (hk : 0 ≤ k) :
    Fintype.card (JetOrderRange 0 (k - 1)) = k.toNat := by
  rcases eq_or_lt_of_le hk with rfl | hpos
  · simp [card_jetOrderRange_eq_zero_of_lt (a := (0 : ℤ)) (b := -1) (by omega)]
  · rw [card_jetOrderRange (by omega) (by omega)]; congr 1; omega

/-- The finite index set of multi-index jet coordinates `y^j_{[α]}` with `A j ≤ α ≤ B j`. -/
abbrev JetIdx {m : ℕ} (A B : MultiIndex m) : Type := Σ j : Fin m, JetOrderRange (A j) (B j)

/-- The finite-dimensional real vector space of jet coordinates indexed by `JetIdx A B`. -/
abbrev JetSpace {m : ℕ} (A B : MultiIndex m) : Type := JetIdx A B → ℝ

/-- For `0 ≤ κ`, the total coordinate count of `JetIdx 0 (κ - 1)` equals `MultiIndex.weight κ`. -/
theorem card_jetIdx_zero_sub_one {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) :
    (Fintype.card (JetIdx 0 (κ - MultiIndex.const m 1)) : ℤ) = MultiIndex.weight κ := by
  rw [Fintype.card_sigma, Nat.cast_sum, MultiIndex.weight_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (Fintype.card (JetOrderRange 0 (κ j - 1)) : ℤ) = κ j
  rw [card_jetOrderRange_zero_sub_one (hκ j), Int.toNat_of_nonneg (hκ j)]

/-- `Fintype.card (JetIdx 0 (κ - 1)) = n` if and only if `MultiIndex.weight κ = n`. -/
theorem card_jetIdx_zero_sub_one_eq_iff {m n : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) :
    Fintype.card (JetIdx 0 (κ - MultiIndex.const m 1)) = n ↔ MultiIndex.weight κ = (n : ℤ) := by
  rw [← Int.ofNat_inj, card_jetIdx_zero_sub_one hκ]

/-- The uniform jet index set `JetIdx 0 (MultiIndex.const m K)` has cardinality `m * (K + 1)`. -/
theorem card_jetIdx_const {m : ℕ} (K : ℕ) :
    Fintype.card (JetIdx 0 (MultiIndex.const m (K : ℤ))) = m * (K + 1) := by
  rw [Fintype.card_sigma]
  have hterm : Fintype.card (JetOrderRange 0 (K : ℤ)) = K + 1 := by
    rw [card_jetOrderRange le_rfl (Int.natCast_nonneg K)]; omega
  change (∑ _ : Fin m, Fintype.card (JetOrderRange 0 (K : ℤ))) = m * (K + 1)
  simp [hterm]

/-- Linear projection restricting a jet vector from `[A', B']` to a subrange `[A, B]`. -/
def jetRestrict {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A) (hB : B ≤ B')
    (Y : JetSpace A' B') : JetSpace A B :=
  fun ⟨j, ⟨α, hαA, hαB⟩⟩ ↦ Y ⟨j, ⟨α, (hA j).trans hαA, hαB.trans (hB j)⟩⟩

lemma jetRestrict_def {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A) (hB : B ≤ B')
    (Y : JetSpace A' B') :
    jetRestrict hA hB Y =
      fun ⟨j, ⟨α, hαA, hαB⟩⟩ ↦ Y ⟨j, ⟨α, (hA j).trans hαA, hαB.trans (hB j)⟩⟩ := rfl

@[simp, grind =] lemma jetRestrict_apply {m : ℕ} {A' A B B' : MultiIndex m}
    (hA : A' ≤ A) (hB : B ≤ B') (Y : JetSpace A' B') (j : Fin m) (α : ℕ)
    (hαA : A j ≤ (α : ℤ)) (hαB : (α : ℤ) ≤ B j) :
    jetRestrict hA hB Y ⟨j, ⟨α, hαA, hαB⟩⟩ =
      Y ⟨j, ⟨α, (hA j).trans hαA, hαB.trans (hB j)⟩⟩ := rfl

@[simp] lemma jetRestrict_refl {m : ℕ} {A B : MultiIndex m} (Y : JetSpace A B) :
    jetRestrict le_rfl le_rfl Y = Y := rfl

/-- Restricting twice agrees with the single composite restriction. -/
theorem jetRestrict_comp {m : ℕ} {A'' A' A B B' B'' : MultiIndex m}
    (hA₁ : A' ≤ A) (hB₁ : B ≤ B') (hA₂ : A'' ≤ A') (hB₂ : B' ≤ B'') (Y : JetSpace A'' B'') :
    jetRestrict hA₁ hB₁ (jetRestrict hA₂ hB₂ Y) =
      jetRestrict (hA₂.trans hA₁) (hB₁.trans hB₂) Y := rfl

/-- Jet restriction is `C^∞` as a bounded linear coordinate projection. -/
theorem contDiff_jetRestrict {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A) (hB : B ≤ B') :
    ContDiff ℝ ∞ (jetRestrict hA hB) :=
  contDiff_pi.mpr fun ⟨j, ⟨α, hαA, hαB⟩⟩ ↦
    contDiff_apply ℝ (fun _ : JetIdx A' B' ↦ ℝ) ⟨j, ⟨α, (hA j).trans hαA, hαB.trans (hB j)⟩⟩

/-- Truncate an infinite derivative sequence `seq : ℕ → Fin m → ℝ` to a finite jet space. -/
def jetOfSeq {m : ℕ} (A B : MultiIndex m) (seq : ℕ → Fin m → ℝ) : JetSpace A B :=
  fun ⟨j, ⟨α, _⟩⟩ ↦ seq α j

lemma jetOfSeq_def {m : ℕ} (A B : MultiIndex m) (seq : ℕ → Fin m → ℝ) :
    jetOfSeq A B seq = fun ⟨j, ⟨α, _⟩⟩ ↦ seq α j := rfl

@[simp, grind =] lemma jetOfSeq_apply {m : ℕ} (A B : MultiIndex m) (seq : ℕ → Fin m → ℝ)
    (j : Fin m) (α : ℕ) (hαA : A j ≤ (α : ℤ)) (hαB : (α : ℤ) ≤ B j) :
    jetOfSeq A B seq ⟨j, ⟨α, hαA, hαB⟩⟩ = seq α j := rfl

@[simp] lemma jetRestrict_jetOfSeq {m : ℕ} {A' A B B' : MultiIndex m}
    (hA : A' ≤ A) (hB : B ≤ B') (seq : ℕ → Fin m → ℝ) :
    jetRestrict hA hB (jetOfSeq A' B' seq) = jetOfSeq A B seq := rfl

/-- The equilibrium sequence `(ys, 0, 0, ...)` associated to a constant value `ys : Fin m → ℝ`. -/
def eqSeq {m : ℕ} (ys : Fin m → ℝ) : ℕ → Fin m → ℝ := fun α j ↦ if α = 0 then ys j else 0

lemma eqSeq_def {m : ℕ} (ys : Fin m → ℝ) :
    eqSeq ys = fun α j ↦ if α = 0 then ys j else 0 := rfl

@[simp, grind =] lemma eqSeq_apply {m : ℕ} (ys : Fin m → ℝ) (α : ℕ) (j : Fin m) :
    eqSeq ys α j = if α = 0 then ys j else 0 := rfl

/-- The equilibrium jet `jetOfSeq A B (eqSeq ys)` corresponding to a constant point `ys`. -/
def eqJet {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ) : JetSpace A B :=
  jetOfSeq A B (eqSeq ys)

lemma eqJet_def {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ) :
    eqJet A B ys = jetOfSeq A B (eqSeq ys) := rfl

@[simp, grind =] lemma eqJet_apply {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ)
    (j : Fin m) (α : ℕ) (hαA : A j ≤ (α : ℤ)) (hαB : (α : ℤ) ≤ B j) :
    eqJet A B ys ⟨j, ⟨α, hαA, hαB⟩⟩ = if α = 0 then ys j else 0 := rfl

@[simp] lemma jetRestrict_eqJet {m : ℕ} {A' A B B' : MultiIndex m}
    (hA : A' ≤ A) (hB : B ≤ B') (ys : Fin m → ℝ) :
    jetRestrict hA hB (eqJet A' B' ys) = eqJet A B ys := rfl

/-- Evaluation of the multi-index jet `y_{[A, B]}` of a time trajectory `y` at time `t`. -/
noncomputable def jetEval {m : ℕ} (A B : MultiIndex m) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    JetSpace A B :=
  fun ⟨j, ⟨α, _⟩⟩ ↦ iteratedDeriv α (fun s ↦ y s j) t

lemma jetEval_def {m : ℕ} (A B : MultiIndex m) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetEval A B y t = fun ⟨j, ⟨α, _⟩⟩ ↦ iteratedDeriv α (fun s ↦ y s j) t := rfl

@[simp, grind =] lemma jetEval_apply {m : ℕ} (A B : MultiIndex m) (y : ℝ → Fin m → ℝ) (t : ℝ)
    (j : Fin m) (α : ℕ) (hαA : A j ≤ (α : ℤ)) (hαB : (α : ℤ) ≤ B j) :
    jetEval A B y t ⟨j, ⟨α, hαA, hαB⟩⟩ = iteratedDeriv α (fun s ↦ y s j) t := rfl

@[simp] lemma jetRestrict_jetEval {m : ℕ} {A' A B B' : MultiIndex m}
    (hA : A' ≤ A) (hB : B ≤ B') (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetRestrict hA hB (jetEval A' B' y t) = jetEval A B y t := rfl

@[simp] lemma jetEval_const_eq_eqJet {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ) (t : ℝ) :
    jetEval A B (fun _ ↦ ys) t = eqJet A B ys := by
  ext ⟨j, ⟨α, _⟩⟩; dsimp [jetEval, eqJet, jetOfSeq, eqSeq]; simp [iteratedDeriv_const]

/-- Order-shifting equivalence between `JetIdx κ B` and `JetIdx 0 (B - κ)` for `0 ≤ κ`. -/
def jetShiftEquiv {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (B : MultiIndex m) :
    JetIdx κ B ≃ JetIdx 0 (B - κ) where
  toFun := fun ⟨j, ⟨α, ha, hb⟩⟩ ↦
    ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
      by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩
  invFun := fun ⟨j, ⟨β, _, hb⟩⟩ ↦
    ⟨j, ⟨β + (κ j).toNat,
      by have hκj : 0 ≤ κ j := hκ j; omega,
      by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply] at hb; omega⟩⟩
  left_inv := fun ⟨j, ⟨α, ha, _⟩⟩ ↦ by
    have hκj : 0 ≤ κ j := hκ j
    refine Sigma.ext rfl (heq_of_eq (JetOrderRange.ext ?_)); dsimp; omega
  right_inv := fun ⟨j, ⟨β, _, _⟩⟩ ↦ by
    have hκj : 0 ≤ κ j := hκ j
    refine Sigma.ext rfl (heq_of_eq (JetOrderRange.ext ?_)); dsimp; omega

@[simp] lemma jetShiftEquiv_apply {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (B : MultiIndex m)
    (j : Fin m) (α : ℕ) (ha : κ j ≤ (α : ℤ)) (hb : (α : ℤ) ≤ B j) :
    jetShiftEquiv hκ B ⟨j, ⟨α, ha, hb⟩⟩ =
      ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
        by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩ := rfl

@[simp] lemma jetShiftEquiv_symm_apply {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (B : MultiIndex m)
    (j : Fin m) (β : ℕ) (h0 : (0 : ℤ) ≤ (β : ℤ)) (hb : (β : ℤ) ≤ (B - κ) j) :
    (jetShiftEquiv hκ B).symm ⟨j, ⟨β, h0, hb⟩⟩ =
      ⟨j, ⟨β + (κ j).toNat,
        by have hκj : 0 ≤ κ j := hκ j; omega,
        by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply] at hb; omega⟩⟩ := rfl

/-- Splitting equivalence `JetIdx 0 B ≃ JetIdx 0 (κ - 1) ⊕ JetIdx κ B` when `0 ≤ κ ≤ B + 1`. -/
def jetSplitEquiv {m : ℕ} {κ B : MultiIndex m} (hκ : 0 ≤ κ)
    (hκB : κ ≤ B + MultiIndex.const m 1) :
    JetIdx 0 B ≃ JetIdx 0 (κ - MultiIndex.const m 1) ⊕ JetIdx κ B where
  toFun := fun ⟨j, ⟨α, h0, hB⟩⟩ ↦
    if hlt : (α : ℤ) < κ j then
      Sum.inl ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    else
      Sum.inr ⟨j, ⟨α, by omega, hB⟩⟩
  invFun := fun
    | Sum.inl ⟨j, ⟨α, h0, hκ1⟩⟩ =>
      ⟨j, ⟨α, h0, by
        have := hκB j
        simp only [Pi.sub_apply, Pi.add_apply, MultiIndex.const_apply] at hκ1 this; omega⟩⟩
    | Sum.inr ⟨j, ⟨α, hκj, hB⟩⟩ =>
      ⟨j, ⟨α, by have h0 := hκ j; change (0 : ℤ) ≤ κ j at h0; change (0 : ℤ) ≤ (α : ℤ); omega, hB⟩⟩
  left_inv := fun ⟨j, ⟨α, h0, hB⟩⟩ ↦ by dsimp only; split_ifs <;> rfl
  right_inv := fun
    | Sum.inl ⟨j, ⟨α, h0, hκ1⟩⟩ => by
      have h1 : (α : ℤ) < κ j := by
        simp only [Pi.sub_apply, MultiIndex.const_apply] at hκ1; omega
      simp [h1]
    | Sum.inr ⟨j, ⟨α, hκj, hB⟩⟩ => by
      have h1 : ¬ (α : ℤ) < κ j := not_lt.mpr hκj
      simp [h1]

@[simp] lemma jetSplitEquiv_apply {m : ℕ} {κ B : MultiIndex m} (hκ : 0 ≤ κ)
    (hκB : κ ≤ B + MultiIndex.const m 1)
    (j : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ (α : ℤ)) (hB : (α : ℤ) ≤ B j) :
    jetSplitEquiv hκ hκB ⟨j, ⟨α, h0, hB⟩⟩ =
      if hlt : (α : ℤ) < κ j then
        Sum.inl ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
      else
        Sum.inr ⟨j, ⟨α, by omega, hB⟩⟩ := rfl

@[simp] lemma jetSplitEquiv_symm_apply_inl {m : ℕ} {κ B : MultiIndex m} (hκ : 0 ≤ κ)
    (hκB : κ ≤ B + MultiIndex.const m 1)
    (j : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ (α : ℤ))
    (hκ1 : (α : ℤ) ≤ (κ - MultiIndex.const m 1) j) :
    (jetSplitEquiv hκ hκB).symm (Sum.inl ⟨j, ⟨α, h0, hκ1⟩⟩) =
      ⟨j, ⟨α, h0, by
        have := hκB j
        simp only [Pi.sub_apply, Pi.add_apply, MultiIndex.const_apply] at hκ1 this; omega⟩⟩ := rfl

@[simp] lemma jetSplitEquiv_symm_apply_inr {m : ℕ} {κ B : MultiIndex m} (hκ : 0 ≤ κ)
    (hκB : κ ≤ B + MultiIndex.const m 1)
    (j : Fin m) (α : ℕ) (hκj : κ j ≤ (α : ℤ)) (hB : (α : ℤ) ≤ B j) :
    (jetSplitEquiv hκ hκB).symm (Sum.inr ⟨j, ⟨α, hκj, hB⟩⟩) =
      ⟨j, ⟨α, by
        have h0 := hκ j; change (0 : ℤ) ≤ κ j at h0; change (0 : ℤ) ≤ (α : ℤ); omega, hB⟩⟩ := rfl

/-- Splice lower derivatives `Z` (`< κ j`) and shifted higher derivatives `W` (`≥ κ j`) into a
joint jet vector on `JetSpace 0 S`. -/
def jetSplice {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 (S - κ)) : JetSpace 0 S :=
  fun ⟨j, ⟨α, h0, hS⟩⟩ ↦
    if hlt : (α : ℤ) < κ j then
      Z ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    else
      W ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
        by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩

lemma jetSplice_def {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 (S - κ)) :
    jetSplice hκ S Z W = fun ⟨j, ⟨α, h0, hS⟩⟩ ↦
      if hlt : (α : ℤ) < κ j then
        Z ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
      else
        W ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
          by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩ := rfl

lemma jetSplice_apply {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 (S - κ))
    (j : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ (α : ℤ)) (hS : (α : ℤ) ≤ S j) :
    jetSplice hκ S Z W ⟨j, ⟨α, h0, hS⟩⟩ =
      if hlt : (α : ℤ) < κ j then
        Z ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
      else
        W ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
          by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩ := rfl

@[simp] lemma jetSplice_apply_lt {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 (S - κ))
    (j : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ (α : ℤ)) (hS : (α : ℤ) ≤ S j)
    (hlt : (α : ℤ) < κ j) :
    jetSplice hκ S Z W ⟨j, ⟨α, h0, hS⟩⟩ =
      Z ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ := by
  dsimp [jetSplice]; split_ifs; rfl

@[simp] lemma jetSplice_apply_ge {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 (S - κ))
    (j : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ (α : ℤ)) (hS : (α : ℤ) ≤ S j)
    (hge : κ j ≤ (α : ℤ)) :
    jetSplice hκ S Z W ⟨j, ⟨α, h0, hS⟩⟩ =
      W ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
        by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩ := by
  dsimp [jetSplice]
  split_ifs with h
  · exact (not_lt.mpr hge h).elim
  · rfl

/-- Splicing `Z` and `W` is `C^∞` jointly in `(Z, W)`. -/
theorem contDiff_jetSplice {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m) :
    ContDiff ℝ ∞ (fun p : JetSpace 0 (κ - MultiIndex.const m 1) × JetSpace 0 (S - κ) ↦
      jetSplice hκ S p.1 p.2) := by
  rw [contDiff_pi]
  rintro ⟨j, ⟨α, h0, hS⟩⟩
  change ContDiff ℝ ∞ (fun p : JetSpace 0 (κ - MultiIndex.const m 1) × JetSpace 0 (S - κ) ↦
    if hlt : (α : ℤ) < κ j then
      p.1 ⟨j, ⟨α, h0, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    else
      p.2 ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _,
        by have hκj : 0 ≤ κ j := hκ j; simp only [Pi.sub_apply]; omega⟩⟩)
  split_ifs
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_fst
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd

@[simp] lemma jetSplice_jetOfSeq {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m)
    (ySeq : ℕ → Fin m → ℝ) :
    jetSplice hκ S (jetOfSeq 0 (κ - MultiIndex.const m 1) ySeq)
      (jetOfSeq 0 (S - κ) (fun k j ↦ ySeq (k + (κ j).toNat) j)) = jetOfSeq 0 S ySeq := by
  ext ⟨j, ⟨α, h0, hS⟩⟩
  dsimp [jetSplice, jetOfSeq]
  split_ifs with hlt
  · rfl
  · have hκj : 0 ≤ κ j := hκ j; congr 1; omega

/-- The formal total time derivative `d/dt (F(y_{[0,B]}))` on jet space `JetSpace 0 (B + 1)`. -/
noncomputable def jetTotalDeriv {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + MultiIndex.const m 1)) : ι → ℝ :=
  AdjointSensitivity.coordJacobian F
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) *ᵥ
    (fun idx : JetIdx 0 B ↦
      Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩)

lemma jetTotalDeriv_def {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + MultiIndex.const m 1)) :
    jetTotalDeriv F Y =
      AdjointSensitivity.coordJacobian F
          (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) *ᵥ
        (fun idx : JetIdx 0 B ↦
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) := rfl

/-- Local congruence for `jetTotalDeriv` under eventual equality near the restricted jet. -/
theorem jetTotalDeriv_congr {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F G : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)}
    (h : F =ᶠ[𝓝 (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)] G) :
    jetTotalDeriv F Y = jetTotalDeriv G Y := by
  rw [jetTotalDeriv_def, jetTotalDeriv_def, AdjointSensitivity.coordJacobian_congr h]

@[simp] lemma jetTotalDeriv_const {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (c : ι → ℝ) (Y : JetSpace 0 (B + MultiIndex.const m 1)) :
    jetTotalDeriv (fun _ : JetSpace 0 B ↦ c) Y = 0 := by
  rw [jetTotalDeriv_def, AdjointSensitivity.coordJacobian_const, Matrix.zero_mulVec]

/-- At any equilibrium jet, the total derivative of `F` vanishes. -/
@[simp] theorem jetTotalDeriv_eqJet {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (ys : Fin m → ℝ) :
    jetTotalDeriv F (eqJet 0 (B + MultiIndex.const m 1) ys) = 0 := by
  rw [jetTotalDeriv_def]
  have hv : (fun idx : JetIdx 0 B ↦
      eqJet 0 (B + MultiIndex.const m 1) ys ⟨idx.1, ⟨idx.2.1 + 1,
        by have := idx.2.2.1; omega,
        by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) = 0 := rfl
  rw [hv, Matrix.mulVec_zero]

private lemma jetEval_shift_hasDerivAt {m : ℕ} (B : MultiIndex m) (y : ℝ → Fin m → ℝ) (t : ℝ)
    (hy : ∀ j, ContDiff ℝ ∞ (fun s ↦ y s j)) :
    HasDerivAt (jetEval 0 B y)
      (fun idx : JetIdx 0 B ↦ jetEval 0 (B + MultiIndex.const m 1) y t
        ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) t := by
  rw [hasDerivAt_pi]
  intro ⟨j, ⟨α, _, _⟩⟩
  have hlt : ((α : ℕ∞) : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top α)
  dsimp only [jetEval]
  rw [iteratedDeriv_succ]
  exact ((hy j).differentiable_iteratedDeriv α hlt t).hasDerivAt

/-- Chain rule along a smooth trajectory `y`: the time derivative of `s ↦ F (jetEval 0 B y s)`
equals `jetTotalDeriv F (jetEval 0 (B + 1) y t)`. -/
theorem hasDerivAt_comp_jetEval {m : ℕ} {ι : Type*} [Finite ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {y : ℝ → Fin m → ℝ} {t : ℝ}
    (hy : ∀ j, ContDiff ℝ ∞ (fun s ↦ y s j)) (hF : DifferentiableAt ℝ F (jetEval 0 B y t)) :
    HasDerivAt (fun s ↦ F (jetEval 0 B y s))
      (jetTotalDeriv F (jetEval 0 (B + MultiIndex.const m 1) y t)) t := by
  cases nonempty_fintype ι
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t (jetEval_shift_hasDerivAt B y t hy)
  have hder : fderiv ℝ F (jetEval 0 B y t)
      (fun idx : JetIdx 0 B ↦ jetEval 0 (B + MultiIndex.const m 1) y t
        ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) =
      jetTotalDeriv F (jetEval 0 (B + MultiIndex.const m 1) y t) := by
    rw [jetTotalDeriv_def, jetRestrict_jetEval, AdjointSensitivity.coordJacobian_mulVec hF]
  rw [hder] at hcomp
  exact hcomp

/-- The `k`-th iterated total time derivative of `F : JetSpace 0 B → (ι → ℝ)`. -/
noncomputable def jetIterTotalDeriv {m : ℕ} {ι : Type*} {B : MultiIndex m} :
    (k : ℕ) → (JetSpace 0 B → (ι → ℝ)) → JetSpace 0 (B + MultiIndex.const m (k : ℤ)) → (ι → ℝ)
  | 0, F, Y => F (jetRestrict le_rfl (MultiIndex.le_add_const B le_rfl) Y)
  | k + 1, F, Y =>
    jetTotalDeriv (jetIterTotalDeriv k F)
      (jetRestrict le_rfl (MultiIndex.add_const_add_one_le B k) Y)

@[simp] lemma jetIterTotalDeriv_zero {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + MultiIndex.const m 0)) :
    jetIterTotalDeriv 0 F Y = F (jetRestrict le_rfl (MultiIndex.le_add_const B le_rfl) Y) := rfl

lemma jetIterTotalDeriv_succ {m : ℕ} {ι : Type*} {B : MultiIndex m} (k : ℕ)
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + MultiIndex.const m ((k + 1 : ℕ) : ℤ))) :
    jetIterTotalDeriv (k + 1) F Y =
      jetTotalDeriv (jetIterTotalDeriv k F)
        (jetRestrict le_rfl (MultiIndex.add_const_add_one_le B k) Y) := rfl

/-- Every positive-order iterated total time derivative vanishes at an equilibrium jet `eqJet`. -/
theorem jetIterTotalDeriv_eqJet_succ {m : ℕ} {ι : Type*} {B : MultiIndex m} (k : ℕ)
    (F : JetSpace 0 B → (ι → ℝ)) (ys : Fin m → ℝ) :
    jetIterTotalDeriv (k + 1) F (eqJet 0 (B + MultiIndex.const m ((k + 1 : ℕ) : ℤ)) ys) = 0 := by
  rw [jetIterTotalDeriv_succ, jetRestrict_eqJet, jetTotalDeriv_eqJet]

end MultiIndexAndJets

/-! ### 2. Generalized State Control Dynamics and Flatness -/

section GeneralizedDynamicsAndFlatness

/-- A nonlinear control system in generalized state representation
`ẋ = f̃(x, u_{[0, B]})` defined on an open subset of `ℝ^n × JetSpace 0 B`. -/
structure GeneralizedDynamics (n m : ℕ) where
  /-- Multi-index of highest input derivative orders entering the dynamics. -/
  B : MultiIndex m
  /-- Nonnegativity of `B`. -/
  nonneg_B : 0 ≤ B
  /-- Right-hand side vector field `f̃(x, u_{[0, B]})`. -/
  rhs : (Fin n → ℝ) → JetSpace 0 B → (Fin n → ℝ)
  /-- Open state-input-jet domain of definition. -/
  domain : Set ((Fin n → ℝ) × JetSpace 0 B)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Smoothness (`C^∞`) of `rhs` on `domain`. -/
  smooth_rhs : ContDiffOn ℝ ∞ (Function.uncurry rhs) domain

/-- Trajectory solution predicate for `GeneralizedDynamics` on a time set `I`. -/
def GeneralizedDynamics.IsSolution {n m : ℕ} (sys : GeneralizedDynamics n m) (I : Set ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ∈ I, (x t, jetEval 0 sys.B u t) ∈ sys.domain ∧
    HasDerivAt x (sys.rhs (x t) (jetEval 0 sys.B u t)) t

lemma GeneralizedDynamics.isSolution_def {n m : ℕ} (sys : GeneralizedDynamics n m) (I : Set ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    sys.IsSolution I x u ↔
      ∀ t ∈ I, (x t, jetEval 0 sys.B u t) ∈ sys.domain ∧
        HasDerivAt x (sys.rhs (x t) (jetEval 0 sys.B u t)) t := Iff.rfl

@[simp, grind =] lemma GeneralizedDynamics.isSolution_iff {n m : ℕ}
    (sys : GeneralizedDynamics n m) (I : Set ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    sys.IsSolution I x u ↔
      ∀ t ∈ I, (x t, jetEval 0 sys.B u t) ∈ sys.domain ∧
        HasDerivAt x (sys.rhs (x t) (jetEval 0 sys.B u t)) t := Iff.rfl

/-- Total time derivative of `g(x, u_{[0, l]})` along the dynamics of `sys`. -/
noncomputable def sysLieDeriv {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l : ℕ} (hl : sys.B ≤ MultiIndex.const m (l : ℤ))
    (g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l : ℤ)) → (ι → ℝ)) :
    (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) → (ι → ℝ) :=
  fun x U ↦
    AdjointSensitivity.partialJacX g x
        (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ l)) U) *ᵥ
      sys.rhs x (jetRestrict le_rfl (hl.trans (MultiIndex.const_nat_le (Nat.le_succ l))) U) +
    jetTotalDeriv (g x) (jetRestrict le_rfl MultiIndex.const_add_one_le_succ U)

lemma sysLieDeriv_def {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l : ℕ} (hl : sys.B ≤ MultiIndex.const m (l : ℤ))
    (g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l : ℤ)) → (ι → ℝ))
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ))) :
    sysLieDeriv sys hl g x U =
      AdjointSensitivity.partialJacX g x
          (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ l)) U) *ᵥ
        sys.rhs x (jetRestrict le_rfl (hl.trans (MultiIndex.const_nat_le (Nat.le_succ l))) U) +
      jetTotalDeriv (g x) (jetRestrict le_rfl MultiIndex.const_add_one_le_succ U) := rfl

/-- Chain rule along a solution `(x, u)` of `sys` for `s ↦ g (x s) (jetEval 0 (const m l) u s)`. -/
theorem hasDerivAt_comp_isSolution {n m : ℕ} {ι : Type*} [Finite ι]
    (sys : GeneralizedDynamics n m) {l : ℕ} (hl : sys.B ≤ MultiIndex.const m (l : ℤ))
    {g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l : ℤ)) → (ι → ℝ)}
    {I : Set ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolution I x u) (ht : t ∈ I) (hu : ∀ j, ContDiff ℝ ∞ (fun s ↦ u s j))
    (hg : DifferentiableAt ℝ (Function.uncurry g)
      (x t, jetEval 0 (MultiIndex.const m (l : ℤ)) u t)) :
    HasDerivAt (fun s ↦ g (x s) (jetEval 0 (MultiIndex.const m (l : ℤ)) u s))
      (sysLieDeriv sys hl g (x t) (jetEval 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) u t)) t := by
  cases nonempty_fintype ι
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t
    ((hsol t ht).2.prodMk (jetEval_shift_hasDerivAt (MultiIndex.const m (l : ℤ)) u t hu))
  have hder : fderiv ℝ (Function.uncurry g) (x t, jetEval 0 (MultiIndex.const m (l : ℤ)) u t)
      (sys.rhs (x t) (jetEval 0 sys.B u t),
        fun idx : JetIdx 0 (MultiIndex.const m (l : ℤ)) ↦
          jetEval 0 (MultiIndex.const m (l : ℤ) + MultiIndex.const m 1) u t
            ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
              by have h := idx.2.2.2; simp only [MultiIndex.const_apply] at h
                 simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) =
      sysLieDeriv sys hl g (x t) (jetEval 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) u t) := by
    rw [AdjointSensitivity.fderiv_uncurry_vec hg, sysLieDeriv_def, jetRestrict_jetEval,
      jetRestrict_jetEval, AdjointSensitivity.partialJacU_def, jetTotalDeriv_def,
      jetRestrict_jetEval]
    congr 1
  rw [hder] at hcomp
  exact hcomp

/-- Iterated time derivative of order `k` along `sys` starting from order `l₀`. -/
noncomputable def sysIterDeriv {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ)) :
    (k : ℕ) → ((Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (ι → ℝ)) →
      (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) → (ι → ℝ)
  | 0, g, x, U => g x (jetRestrict le_rfl (MultiIndex.const_nat_le le_rfl) U)
  | k + 1, g, x, U =>
    sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)))
      (sysIterDeriv sys hl₀ k g) x U

@[simp] lemma sysIterDeriv_zero {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (ι → ℝ))
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m ((l₀ + 0 : ℕ) : ℤ))) :
    sysIterDeriv sys hl₀ 0 g x U =
      g x (jetRestrict le_rfl (MultiIndex.const_nat_le le_rfl) U) := rfl

lemma sysIterDeriv_succ {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ)) (k : ℕ)
    (g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (ι → ℝ))
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m ((l₀ + (k + 1) : ℕ) : ℤ))) :
    sysIterDeriv sys hl₀ (k + 1) g x U =
      sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)))
        (sysIterDeriv sys hl₀ k g) x U := rfl

/-- Bundled output-jet map computing `y_{[0, M]}` from `(x, u_{[0, L]})` along `sys`. -/
noncomputable def sysOutputJet {n m : ℕ} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (M : MultiIndex m) {L : ℕ} (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L)
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m (L : ℤ))) : JetSpace 0 M :=
  fun ⟨j, ⟨β, _, hM⟩⟩ ↦
    sysIterDeriv sys hl₀ β φ x
      (jetRestrict le_rfl (MultiIndex.const_nat_le (by have h1 := hML j; omega)) U) j

lemma sysOutputJet_def {n m : ℕ} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (M : MultiIndex m) {L : ℕ} (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L)
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m (L : ℤ))) :
    sysOutputJet sys hl₀ φ M hML hL x U = fun ⟨j, ⟨β, _, hM⟩⟩ ↦
      sysIterDeriv sys hl₀ β φ x
        (jetRestrict le_rfl (MultiIndex.const_nat_le (by have h1 := hML j; omega)) U) j := rfl

@[simp, grind =] lemma sysOutputJet_apply {n m : ℕ} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (M : MultiIndex m) {L : ℕ} (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L)
    (x : Fin n → ℝ) (U : JetSpace 0 (MultiIndex.const m (L : ℤ)))
    (j : Fin m) (β : ℕ) (h0 : (0 : ℤ) ≤ (β : ℤ)) (hM : (β : ℤ) ≤ M j) :
    sysOutputJet sys hl₀ φ M hML hL x U ⟨j, ⟨β, h0, hM⟩⟩ =
      sysIterDeriv sys hl₀ β φ x
        (jetRestrict le_rfl (MultiIndex.const_nat_le (by have h1 := hML j; omega)) U) j := rfl

/-- Prolongation map sending `Y : JetSpace 0 (S + const m L)` to the input jet
`u_{[0, K]}` via iterated total derivatives of `Fu : JetSpace 0 S → (Fin m → ℝ)`. -/
noncomputable def prolongMap {m : ℕ} {S : MultiIndex m}
    (Fu : JetSpace 0 S → (Fin m → ℝ)) (K : MultiIndex m)
    {L : ℕ} (hKL : K ≤ MultiIndex.const m (L : ℤ))
    (Y : JetSpace 0 (S + MultiIndex.const m (L : ℤ))) : JetSpace 0 K :=
  fun ⟨j, ⟨γ, _, hK⟩⟩ ↦
    jetIterTotalDeriv γ Fu (jetRestrict le_rfl (Pi.le_def.mpr fun i ↦ by
      have hj := hKL j; simp only [Pi.add_apply, MultiIndex.const_apply] at hj ⊢; omega) Y) j

lemma prolongMap_def {m : ℕ} {S : MultiIndex m}
    (Fu : JetSpace 0 S → (Fin m → ℝ)) (K : MultiIndex m)
    {L : ℕ} (hKL : K ≤ MultiIndex.const m (L : ℤ))
    (Y : JetSpace 0 (S + MultiIndex.const m (L : ℤ))) :
    prolongMap Fu K hKL Y = fun ⟨j, ⟨γ, _, hK⟩⟩ ↦
      jetIterTotalDeriv γ Fu (jetRestrict le_rfl (Pi.le_def.mpr fun i ↦ by
        have hj := hKL j; simp only [Pi.add_apply, MultiIndex.const_apply] at hj ⊢; omega) Y) j :=
  rfl

@[simp, grind =] lemma prolongMap_apply {m : ℕ} {S : MultiIndex m}
    (Fu : JetSpace 0 S → (Fin m → ℝ)) (K : MultiIndex m)
    {L : ℕ} (hKL : K ≤ MultiIndex.const m (L : ℤ))
    (Y : JetSpace 0 (S + MultiIndex.const m (L : ℤ)))
    (j : Fin m) (γ : ℕ) (h0 : (0 : ℤ) ≤ (γ : ℤ)) (hK : (γ : ℤ) ≤ K j) :
    prolongMap Fu K hKL Y ⟨j, ⟨γ, h0, hK⟩⟩ =
      jetIterTotalDeriv γ Fu (jetRestrict le_rfl (Pi.le_def.mpr fun i ↦ by
        have hj := hKL j; simp only [Pi.add_apply, MultiIndex.const_apply] at hj ⊢; omega) Y) j :=
  rfl

/-- Differential flatness witness for a generalized state control system `sys` around a nominal
point `(x₀, uSeq₀)` and nominal output jet `ySeq₀`. -/
structure GeneralizedFlatOutput {n m : ℕ} (sys : GeneralizedDynamics n m) where
  /-- Nominal state point `x₀`. -/
  x₀ : Fin n → ℝ
  /-- Nominal input derivative sequence `(u₀, u_{0,[1]}, ...)`. -/
  uSeq₀ : ℕ → Fin m → ℝ
  /-- Nominal flat output derivative sequence `(y₀, y_{0,[1]}, ...)`. -/
  ySeq₀ : ℕ → Fin m → ℝ
  /-- Differential order bound `l₀` for the flat output map `y = φ(x, u_{[0, l₀]})`. -/
  l₀ : ℕ
  /-- Compatibility `sys.B ≤ l₀`. -/
  hB_le : sys.B ≤ MultiIndex.const m (l₀ : ℤ)
  /-- Flat output map `φ(x, u_{[0, l₀]})`. -/
  outputMap : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ)
  /-- Multi-index `R` such that state `x` is parameterized by `y_{[0, R - 1]}`. -/
  R : MultiIndex m
  /-- Multi-index `S` such that input `u` is parameterized by `y_{[0, S]}`. -/
  S : MultiIndex m
  /-- Nonnegativity of `R`. -/
  nonneg_R : 0 ≤ R
  /-- Nonnegativity of `S`. -/
  nonneg_S : 0 ≤ S
  /-- State parameterizing map `F_{x̃}(y_{[0, R - 1]})`. -/
  paramState : JetSpace 0 (R - MultiIndex.const m 1) → (Fin n → ℝ)
  /-- Input parameterizing map `F_u(y_{[0, S]})`. -/
  paramInput : JetSpace 0 S → (Fin m → ℝ)
  /-- Nominal state-input jet lies in `sys.domain`. -/
  mem_domain₀ : (x₀, jetOfSeq 0 sys.B uSeq₀) ∈ sys.domain
  /-- Smoothness (`C^∞`) of `outputMap` near the nominal state-input jet. -/
  smooth_outputMap :
    ContDiffAt ℝ ∞ (Function.uncurry outputMap)
      (x₀, jetOfSeq 0 (MultiIndex.const m (l₀ : ℤ)) uSeq₀)
  /-- Smoothness (`C^∞`) of `paramState` near the nominal output jet. -/
  smooth_paramState : ContDiffAt ℝ ∞ paramState (jetOfSeq 0 (R - MultiIndex.const m 1) ySeq₀)
  /-- Smoothness (`C^∞`) of `paramInput` near the nominal output jet. -/
  smooth_paramInput : ContDiffAt ℝ ∞ paramInput (jetOfSeq 0 S ySeq₀)
  /-- Basepoint compatibility for `paramState`. -/
  paramState_base : paramState (jetOfSeq 0 (R - MultiIndex.const m 1) ySeq₀) = x₀
  /-- Basepoint compatibility for `paramInput` and all its time derivatives. -/
  paramInput_base :
    ∀ γ : ℕ, jetIterTotalDeriv γ paramInput (jetOfSeq 0 (S + MultiIndex.const m (γ : ℤ)) ySeq₀) =
      uSeq₀ γ
  /-- Basepoint compatibility for `outputMap` and all its time derivatives. -/
  outputMap_base :
    ∀ β : ℕ, sysIterDeriv sys hB_le β outputMap x₀
      (jetOfSeq 0 (MultiIndex.const m ((l₀ + β : ℕ) : ℤ)) uSeq₀) = ySeq₀ β
  /-- Local ODE compatibility `(F_{x̃})' = f̃(F_{x̃}, prolongMap F_u)` near `ySeq₀`. -/
  ode_compat :
    let K_B := MultiIndex.natBound sys.B
    let M := R ⊔ (S + MultiIndex.const m (K_B : ℤ))
    ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀),
      jetTotalDeriv paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
        have h : R j ≤ (R ⊔ (S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
        dsimp only [K_B] at h
        simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]
        omega) Y) =
      sys.rhs
        (paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          have h : R j ≤ (R ⊔ (S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
          dsimp only [K_B] at h
          simp only [Pi.sub_apply, MultiIndex.const_apply]
          omega) Y))
        (prolongMap paramInput sys.B (MultiIndex.le_const_natBound sys.B)
          (jetRestrict le_rfl le_sup_right Y))
  /-- Local right-inverse identity `φ_{[k]}(F_{x̃}, F_u, ...) = y_{[k]}` near `ySeq₀`. -/
  right_inv :
    ∀ k : ℕ,
      let M := (R - MultiIndex.const m 1) ⊔ (S + MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) ⊔
        MultiIndex.const m (k : ℤ)
      ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀),
        sysIterDeriv sys hB_le k outputMap
          (paramState (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) Y))
          (prolongMap paramInput (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) le_rfl
            (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) =
        fun j ↦ Y ⟨j, ⟨k, Nat.cast_nonneg k, by
          have h : MultiIndex.const m (k : ℤ) j ≤ M j := le_sup_right
          simpa only [MultiIndex.const_apply] using h⟩⟩
  /-- Local left-inverse identity `F_{x̃}(φ_{[0, R - 1]}(x, u, ...)) = x` near `(x₀, uSeq₀)`. -/
  left_inv_state :
    let K_R := MultiIndex.natBound (R - MultiIndex.const m 1)
    ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((l₀ + K_R : ℕ) : ℤ)) uSeq₀),
      paramState (sysOutputJet sys hB_le outputMap (R - MultiIndex.const m 1) (fun j ↦ by
        have h := MultiIndex.le_const_natBound (R - MultiIndex.const m 1) j
        simp only [MultiIndex.const_apply] at h ⊢; omega) (Nat.le_add_right l₀ K_R) Z.1 Z.2) =
      Z.1
  /-- Local left-inverse identity `(F_u)_{[γ]}(φ_{[0, S + γ]}(x, u, ...)) = u_{[γ]}` near
  `(x₀, uSeq₀)`. -/
  left_inv_input :
    ∀ γ : ℕ,
      let K_S := MultiIndex.natBound (S + MultiIndex.const m (γ : ℤ))
      ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((l₀ + K_S : ℕ) : ℤ)) uSeq₀),
        jetIterTotalDeriv γ paramInput
          (sysOutputJet sys hB_le outputMap (S + MultiIndex.const m (γ : ℤ)) (fun j ↦ by
            have h := MultiIndex.le_const_natBound (S + MultiIndex.const m (γ : ℤ)) j
            simp only [MultiIndex.const_apply] at h ⊢; omega) (Nat.le_add_right l₀ K_S) Z.1 Z.2) =
        fun j ↦ Z.2 ⟨j, ⟨γ, Nat.cast_nonneg γ, by
          have hS : 0 ≤ S j := nonneg_S j
          have htoNat : ((S j + (γ : ℤ)).toNat : ℤ) = S j + (γ : ℤ) :=
            Int.toNat_of_nonneg (add_nonneg hS (Int.natCast_nonneg γ))
          have hle : (S j + (γ : ℤ)).toNat ≤ K_S :=
            Finset.single_le_sum (f := fun r ↦ (S r + (γ : ℤ)).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          simp only [MultiIndex.const_apply]; omega⟩⟩

end GeneralizedDynamicsAndFlatness

/-! ### 3. Classical and Generalized Lagrangian Carriers -/

section LagrangianCarriers

/-- A classical Lagrangian mechanical control system with `p` degrees of freedom, `m` inputs,
Riemannian kinetic energy metric `g(q)`, potential energy `V(q)`, and input matrix `G(q)` on an
open configuration domain. -/
structure MechanicalLagrangian (p m : ℕ) where
  /-- Open configuration domain `Q ⊆ ℝ^p`. -/
  domain : Set (Fin p → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Riemannian kinetic energy metric `g(q)`. -/
  metric : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ
  /-- Smoothness (`C^∞`) of each entry of `metric` on `domain`. -/
  smooth_metric : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ metric q i j) domain
  /-- Positive definiteness of `metric q` on `domain`. -/
  posDef_metric : ∀ q ∈ domain, (metric q).PosDef
  /-- Potential energy `V(q)`. -/
  potential : (Fin p → ℝ) → ℝ
  /-- Smoothness (`C^∞`) of `potential` on `domain`. -/
  smooth_potential : ContDiffOn ℝ ∞ potential domain
  /-- Input matrix `G(q)` mapping control inputs `u` to generalized forces. -/
  inputMatrix : (Fin p → ℝ) → Matrix (Fin p) (Fin m) ℝ
  /-- Smoothness (`C^∞`) of each entry of `inputMatrix` on `domain`. -/
  smooth_inputMatrix : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ inputMatrix q i j) domain

/-- Kinetic energy `(1 / 2) * vᵀ g(q) v`. -/
noncomputable def MechanicalLagrangian.kineticEnergy {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ (L.metric q *ᵥ v))

lemma MechanicalLagrangian.kineticEnergy_def {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) :
    L.kineticEnergy q v = (1 / 2 : ℝ) * (v ⬝ᵥ (L.metric q *ᵥ v)) := rfl

/-- Mechanical Lagrangian `L(q, v) = T(q, v) - V(q)` (kinetic minus potential energy). -/
noncomputable def MechanicalLagrangian.lagrangian {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) : ℝ :=
  L.kineticEnergy q v - L.potential q

lemma MechanicalLagrangian.lagrangian_def {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) :
    L.lagrangian q v = L.kineticEnergy q v - L.potential q := rfl

/-- Coriolis and centrifugal quadratic force vector `C(q, v) v` arising from Christoffel symbols
of the kinetic metric `g(q)`. -/
noncomputable def MechanicalLagrangian.coriolisVec {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ ∑ k : Fin p, ∑ l : Fin p,
    (AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) q l -
      (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) q i) * v k * v l

lemma MechanicalLagrangian.coriolisVec_def {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) :
    L.coriolisVec q v = fun i ↦ ∑ k : Fin p, ∑ l : Fin p,
      (AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) q l -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) q i) * v k * v l :=
  rfl

@[simp, grind =] lemma MechanicalLagrangian.coriolisVec_apply {p m : ℕ}
    (L : MechanicalLagrangian p m) (q v : Fin p → ℝ) (i : Fin p) :
    L.coriolisVec q v i = ∑ k : Fin p, ∑ l : Fin p,
      (AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) q l -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) q i) * v k * v l :=
  rfl

@[simp] lemma MechanicalLagrangian.coriolisVec_zero {p m : ℕ}
    (L : MechanicalLagrangian p m) (q : Fin p → ℝ) : L.coriolisVec q 0 = 0 := by
  ext i; simp [MechanicalLagrangian.coriolisVec_apply]

/-- Classical acceleration vector field
`f(q, v, u) = g(q)⁻¹ * (G(q) u - C(q, v) v - ∇V(q))` solving the Euler-Lagrange equations. -/
noncomputable def MechanicalLagrangian.accelField {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) (u : Fin m → ℝ) : Fin p → ℝ :=
  (L.metric q)⁻¹ *ᵥ (L.inputMatrix q *ᵥ u - L.coriolisVec q v -
    AdjointSensitivity.coordGrad L.potential q)

lemma MechanicalLagrangian.accelField_def {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) (u : Fin m → ℝ) :
    L.accelField q v u = (L.metric q)⁻¹ *ᵥ (L.inputMatrix q *ᵥ u - L.coriolisVec q v -
      AdjointSensitivity.coordGrad L.potential q) := rfl

/-- Equilibrium condition `(q_s, 0, u_s)` for a classical mechanical Lagrangian system. -/
def MechanicalLagrangian.IsEquilibrium {p m : ℕ} (L : MechanicalLagrangian p m)
    (qs : Fin p → ℝ) (us : Fin m → ℝ) : Prop :=
  qs ∈ L.domain ∧ L.accelField qs 0 us = 0

lemma MechanicalLagrangian.isEquilibrium_def {p m : ℕ} (L : MechanicalLagrangian p m)
    (qs : Fin p → ℝ) (us : Fin m → ℝ) :
    L.IsEquilibrium qs us ↔ qs ∈ L.domain ∧ L.accelField qs 0 us = 0 := Iff.rfl

@[simp, grind =] lemma MechanicalLagrangian.isEquilibrium_iff {p m : ℕ}
    (L : MechanicalLagrangian p m) (qs : Fin p → ℝ) (us : Fin m → ℝ) :
    L.IsEquilibrium qs us ↔ qs ∈ L.domain ∧ L.accelField qs 0 us = 0 := Iff.rfl

/-- On `L.domain`, `L.metric q` is invertible as a positive definite matrix. -/
theorem MechanicalLagrangian.isUnit_metric {p m : ℕ} (L : MechanicalLagrangian p m)
    {q : Fin p → ℝ} (hq : q ∈ L.domain) : IsUnit (L.metric q) :=
  (L.posDef_metric q hq).isUnit

/-- Extract the configuration vector `q ∈ ℝ^p` from a classical state `(q, v) ∈ ℝ^{2p}`. -/
def mechQPart {p : ℕ} (x : Fin (2 * p) → ℝ) : Fin p → ℝ :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Extract the velocity vector `v ∈ ℝ^p` from a classical state `(q, v) ∈ ℝ^{2p}`. -/
def mechVPart {p : ℕ} (x : Fin (2 * p) → ℝ) : Fin p → ℝ :=
  fun i ↦ x ⟨p + i.1, by omega⟩

/-- Pack `(q, v) ∈ ℝ^p × ℝ^p` into a `2p`-dimensional classical state vector. -/
def mechStatePair {p : ℕ} (q v : Fin p → ℝ) : Fin (2 * p) → ℝ :=
  fun i ↦ if hi : i.1 < p then q ⟨i.1, hi⟩ else v ⟨i.1 - p, by omega⟩

@[simp] lemma mechQPart_mechStatePair {p : ℕ} (q v : Fin p → ℝ) :
    mechQPart (mechStatePair q v) = q := by
  ext i; simp [mechQPart, mechStatePair, i.2]

@[simp] lemma mechVPart_mechStatePair {p : ℕ} (q v : Fin p → ℝ) :
    mechVPart (mechStatePair q v) = v := by
  ext i
  simp only [mechVPart, mechStatePair]
  have hnot : ¬ (p + i.1 < p) := by omega
  rw [dite_eq_right hnot]
  congr 1; ext; dsimp; omega

@[simp] lemma mechStatePair_parts {p : ℕ} (x : Fin (2 * p) → ℝ) :
    mechStatePair (mechQPart x) (mechVPart x) = x := by
  ext i
  simp only [mechStatePair, mechQPart, mechVPart]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

private lemma contDiffOn_coordGrad_of {p : ℕ} {f : (Fin p → ℝ) → ℝ} {U : Set (Fin p → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (l : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ AdjointSensitivity.coordGrad f q l) U := by
  have hun : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun (_ : Unit) q ↦ f q) (Set.univ ×ˢ U) :=
    hf.comp contDiffOn_snd fun _ h ↦ h.2
  have hc : ContDiffOn ℝ ∞ (fun _ : Unit × (Fin p → ℝ) ↦ (Pi.single l (1 : ℝ) : Fin p → ℝ))
      (Set.univ ×ˢ U) := contDiffOn_const
  exact (((hun.fderiv_right hU).clm_apply hc).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hq ↦ ⟨Set.mem_univ (), hq⟩).congr
    fun q _ ↦ by rw [AdjointSensitivity.coordGrad_apply]; rfl

private lemma contDiffOn_finprod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (D : Set E) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) D) :
    ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) D := by
  have heq : (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, f i := by ext x; simp
  rw [heq]
  exact Finset.prod_induction _ (fun g ↦ ContDiffOn ℝ ∞ g D)
    (fun _ _ h₁ h₂ ↦ h₁.mul h₂) (contDiffOn_const (c := 1)) hf

private lemma smooth_accelField {p m : ℕ} (L : MechanicalLagrangian p m) :
    ContDiffOn ℝ ∞
      (fun pXU : (Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m) ↦
        L.accelField (mechQPart pXU.1) (mechVPart pXU.1)
          (fun j ↦ pXU.2 ⟨j, ⟨0, le_rfl, le_rfl⟩⟩))
      {pXU : (Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m) |
        mechQPart pXU.1 ∈ L.domain} := by
  let D : Set ((Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m)) :=
    {pXU | mechQPart pXU.1 ∈ L.domain}
  let qFn : (Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m) → Fin p → ℝ :=
    fun pXU ↦ mechQPart pXU.1
  have hq_cd : ContDiff ℝ ∞ qFn := contDiff_pi.mpr fun i ↦
    (contDiff_apply ℝ (fun _ : Fin (2 * p) ↦ ℝ) ⟨i.1, by omega⟩).comp contDiff_fst
  have hq_mem : ∀ pXU ∈ D, qFn pXU ∈ L.domain := fun _ h ↦ h
  have hM : ∀ i j, ContDiffOn ℝ ∞ (fun pXU ↦ L.metric (qFn pXU) i j) D :=
    fun i j ↦ (L.smooth_metric i j).comp hq_cd.contDiffOn hq_mem
  have hdet : ContDiffOn ℝ ∞ (fun pXU ↦ (L.metric (qFn pXU)).det) D := by
    simp only [Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul <|
      contDiffOn_finprod _ (fun i pXU ↦ L.metric (qFn pXU) (σ i) i) D fun i _ ↦ hM (σ i) i
  have hadj : ∀ i j, ContDiffOn ℝ ∞ (fun pXU ↦ (L.metric (qFn pXU)).adjugate i j) D := by
    intro i j
    have heq : (fun pXU ↦ (L.metric (qFn pXU)).adjugate i j) = fun pXU ↦ ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin p,
          if σ k = j then (if k = i then (1 : ℝ) else 0) else L.metric (qFn pXU) (σ k) k := by
      ext pXU; rw [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ <| Finset.prod_congr rfl fun k _ ↦ ?_
      change Matrix.updateRow (L.metric (qFn pXU)) j (Pi.single i 1) (σ k) k = _
      by_cases hkj : σ k = j <;> simp [hkj, Pi.single_apply]
    rw [heq]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul <| contDiffOn_finprod _
      (fun k pXU ↦ if σ k = j then (if k = i then (1 : ℝ) else 0)
        else L.metric (qFn pXU) (σ k) k) D fun k _ ↦ ?_
    by_cases hkj : σ k = j
    · simp only [hkj, ↓reduceIte]; exact contDiffOn_const
    · simp only [hkj, ↓reduceIte]; exact hM (σ k) k
  have hinv_entry : ∀ i j, ContDiffOn ℝ ∞ (fun pXU ↦ (L.metric (qFn pXU))⁻¹ i j) D := fun i j ↦
    ((hdet.inv fun pXU hp ↦ (L.posDef_metric (qFn pXU) hp).det_pos.ne').mul (hadj i j)).congr
      fun pXU hp ↦ by
        have hmul : (((L.metric (qFn pXU)).det⁻¹ • (L.metric (qFn pXU)).adjugate) *
            L.metric (qFn pXU)) = 1 := by
          rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
            inv_mul_cancel₀ (L.posDef_metric (qFn pXU) hp).det_pos.ne', one_smul]
        rw [Matrix.inv_eq_left_inv hmul]; rfl
  have hv_cd : ∀ k, ContDiffOn ℝ ∞ (fun pXU : (Fin (2 * p) → ℝ) × _ ↦ mechVPart pXU.1 k) D :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin (2 * p) ↦ ℝ)
      ⟨p + k.1, by omega⟩).comp contDiff_fst).contDiffOn
  have hgm : ∀ a b c, ContDiffOn ℝ ∞
      (fun pXU ↦ AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' a b) (qFn pXU) c) D :=
    fun a b c ↦ (contDiffOn_coordGrad_of L.isOpen_domain (L.smooth_metric a b) c).comp
      hq_cd.contDiffOn hq_mem
  have hcor : ∀ j, ContDiffOn ℝ ∞ (fun pXU ↦ L.coriolisVec (qFn pXU) (mechVPart pXU.1) j) D :=
    fun j ↦ ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
      (((hgm j k l).sub (contDiffOn_const.mul (hgm k l j))).mul (hv_cd k)).mul (hv_cd l)
  have hpot : ∀ j, ContDiffOn ℝ ∞ (fun pXU ↦ AdjointSensitivity.coordGrad L.potential (qFn pXU) j)
      D := fun j ↦ (contDiffOn_coordGrad_of L.isOpen_domain L.smooth_potential j).comp
    hq_cd.contDiffOn hq_mem
  have hGu : ∀ j, ContDiffOn ℝ ∞ (fun pXU : (Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m) ↦
      (L.inputMatrix (qFn pXU) *ᵥ fun r ↦ pXU.2 ⟨r, ⟨0, le_rfl, le_rfl⟩⟩) j) D := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun r _ ↦ ((L.smooth_inputMatrix j r).comp hq_cd.contDiffOn hq_mem).mul
      ((contDiff_apply ℝ (fun _ : JetIdx 0 (0 : MultiIndex m) ↦ ℝ)
        ⟨r, ⟨0, le_rfl, le_rfl⟩⟩).comp contDiff_snd).contDiffOn
  rw [contDiffOn_pi]
  exact fun i ↦ (ContDiffOn.sum (s := Finset.univ) fun j _ ↦ (hinv_entry i j).mul
    (((hGu j).sub (hcor j)).sub (hpot j))).congr fun _ _ ↦ rfl

/-- Classical 2p-dimensional generalized state representation
`(q̇, v̇) = (v, f(q, v, u))` of `L : MechanicalLagrangian p m`. -/
noncomputable def MechanicalLagrangian.toGeneralizedDynamics {p m : ℕ}
    (L : MechanicalLagrangian p m) : GeneralizedDynamics (2 * p) m where
  B := 0
  nonneg_B := le_rfl
  rhs x U := mechStatePair (mechVPart x)
    (L.accelField (mechQPart x) (mechVPart x) (fun j ↦ U ⟨j, ⟨0, le_rfl, le_rfl⟩⟩))
  domain := {pXU | mechQPart pXU.1 ∈ L.domain}
  isOpen_domain := L.isOpen_domain.preimage
    ((continuous_pi fun i : Fin p ↦
      continuous_apply (i := (⟨i.1, by omega⟩ : Fin (2 * p)))).comp continuous_fst)
  smooth_rhs := by
    rw [contDiffOn_pi]
    intro i
    change ContDiffOn ℝ ∞ (fun pXU : (Fin (2 * p) → ℝ) × JetSpace 0 (0 : MultiIndex m) ↦
      mechStatePair (mechVPart pXU.1) (L.accelField (mechQPart pXU.1) (mechVPart pXU.1)
        (fun j ↦ pXU.2 ⟨j, ⟨0, le_rfl, le_rfl⟩⟩)) i) {pXU | mechQPart pXU.1 ∈ L.domain}
    by_cases hi : i.1 < p
    · refine ((contDiff_apply ℝ (fun _ : Fin (2 * p) ↦ ℝ) ⟨p + i.1, by omega⟩).comp
        contDiff_fst).contDiffOn.congr fun pXU _ ↦ ?_
      simp [mechStatePair, mechVPart, hi]
    · refine ((contDiffOn_pi.mp (smooth_accelField L)) ⟨i.1 - p, by omega⟩).congr
        fun pXU _ ↦ ?_
      simp [mechStatePair, hi]

@[simp] lemma MechanicalLagrangian.toGeneralizedDynamics_B {p m : ℕ}
    (L : MechanicalLagrangian p m) : L.toGeneralizedDynamics.B = 0 := rfl

@[simp] lemma MechanicalLagrangian.toGeneralizedDynamics_domain {p m : ℕ}
    (L : MechanicalLagrangian p m) :
    L.toGeneralizedDynamics.domain = {pXU | mechQPart pXU.1 ∈ L.domain} := rfl

lemma MechanicalLagrangian.toGeneralizedDynamics_rhs {p m : ℕ}
    (L : MechanicalLagrangian p m) (x : Fin (2 * p) → ℝ) (U : JetSpace 0 (0 : MultiIndex m)) :
    L.toGeneralizedDynamics.rhs x U =
      mechStatePair (mechVPart x)
        (L.accelField (mechQPart x) (mechVPart x) (fun j ↦ U ⟨j, ⟨0, le_rfl, le_rfl⟩⟩)) :=
  rfl

/-- A minimally underactuated configuration flat classical Lagrangian control system
(`m = p - 1` inputs, `2 ≤ p`) around an equilibrium parameterized by `ys`. -/
structure ConfigFlatClassicalLC (p : ℕ) where
  /-- At least two degrees of freedom (`2 ≤ p`). -/
  two_le_p : 2 ≤ p
  /-- Underlying classical mechanical Lagrangian system with `m = p - 1` inputs. -/
  mech : MechanicalLagrangian p (p - 1)
  /-- Full column rank `p - 1` of the input matrix `G(q)` throughout `mech.domain`. -/
  rank_inputMatrix : ∀ q ∈ mech.domain, (mech.inputMatrix q).rank = p - 1
  /-- Configuration flat output map `y = φ(q)`. -/
  flatOutput : (Fin p → ℝ) → (Fin (p - 1) → ℝ)
  /-- Smoothness (`C^∞`) of `flatOutput` on `mech.domain`. -/
  smooth_flatOutput : ContDiffOn ℝ ∞ flatOutput mech.domain
  /-- Multi-index `R` of highest output derivative orders in the flat parameterization. -/
  R : MultiIndex (p - 1)
  /-- Every component of `R` is at least `2`. -/
  two_le_R : MultiIndex.const (p - 1) 2 ≤ R
  /-- Configuration parameterization `q = F_q(y_{[0, R - 2]})`. -/
  Fq : JetSpace 0 (R - MultiIndex.const (p - 1) 2) → (Fin p → ℝ)
  /-- Velocity parameterization `v = F_v(y_{[0, R - 1]})`. -/
  Fv : JetSpace 0 (R - MultiIndex.const (p - 1) 1) → (Fin p → ℝ)
  /-- Input parameterization `u = F_u(y_{[0, R]})`. -/
  Fu : JetSpace 0 R → (Fin (p - 1) → ℝ)
  /-- Constant equilibrium flat output value `y_s`. -/
  ys : Fin (p - 1) → ℝ
  /-- Open neighborhood of the equilibrium jet on which `Fq` is smooth and defined. -/
  domFq : Set (JetSpace 0 (R - MultiIndex.const (p - 1) 2))
  /-- Open neighborhood of the equilibrium jet on which `Fv` is smooth and defined. -/
  domFv : Set (JetSpace 0 (R - MultiIndex.const (p - 1) 1))
  /-- Open neighborhood of the equilibrium jet on which `Fu` is smooth and defined. -/
  domFu : Set (JetSpace 0 R)
  /-- Openness of `domFq`. -/
  isOpen_domFq : IsOpen domFq
  /-- Openness of `domFv`. -/
  isOpen_domFv : IsOpen domFv
  /-- Openness of `domFu`. -/
  isOpen_domFu : IsOpen domFu
  /-- The equilibrium jet lies in `domFq`. -/
  eqJet_mem_domFq : eqJet 0 (R - MultiIndex.const (p - 1) 2) ys ∈ domFq
  /-- The equilibrium jet lies in `domFv`. -/
  eqJet_mem_domFv : eqJet 0 (R - MultiIndex.const (p - 1) 1) ys ∈ domFv
  /-- The equilibrium jet lies in `domFu`. -/
  eqJet_mem_domFu : eqJet 0 R ys ∈ domFu
  /-- Jet restriction maps `domFv` into `domFq`. -/
  restrict_domFv_subset_domFq :
    ∀ Y ∈ domFv, jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y ∈ domFq
  /-- Jet restriction maps `domFu` into `domFv`. -/
  restrict_domFu_subset_domFv :
    ∀ Y ∈ domFu, jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y ∈ domFv
  /-- Smoothness (`C^∞`) of `Fq` on `domFq`. -/
  smooth_Fq : ContDiffOn ℝ ∞ Fq domFq
  /-- Smoothness (`C^∞`) of `Fv` on `domFv`. -/
  smooth_Fv : ContDiffOn ℝ ∞ Fv domFv
  /-- Smoothness (`C^∞`) of `Fu` on `domFu`. -/
  smooth_Fu : ContDiffOn ℝ ∞ Fu domFu
  /-- `Fq` maps `domFq` into `mech.domain`. -/
  mem_domain_Fq : ∀ Y ∈ domFq, Fq Y ∈ mech.domain
  /-- Right-inverse property `φ(F_q(Y)) = y_{[0]}` on `domFq`. -/
  flatOutput_Fq :
    ∀ Y ∈ domFq, flatOutput (Fq Y) = fun j ↦ Y ⟨j, ⟨0, le_rfl, by
      have h := two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega⟩⟩
  /-- Classical left-inverse state flatness: around the equilibrium
  `(q_s, 0, u_s)`, evaluating `F_q` on the output jet `φ_{[0, R - 2]}` along the classical dynamics
  `mech.toGeneralizedDynamics` recovers the configuration `q`. -/
  left_inv_state :
    let qs := Fq (eqJet 0 (R - MultiIndex.const (p - 1) 2) ys)
    let us := Fu (eqJet 0 R ys)
    let K_R := MultiIndex.natBound (R - MultiIndex.const (p - 1) 2)
    ∀ᶠ Z in 𝓝 (mechStatePair qs 0, eqJet 0 (MultiIndex.const (p - 1) (K_R : ℤ)) us),
      Fq (sysOutputJet mech.toGeneralizedDynamics le_rfl
        (fun x _ ↦ flatOutput (mechQPart x)) (R - MultiIndex.const (p - 1) 2)
        (fun j ↦ by
          have h := MultiIndex.le_const_natBound (R - MultiIndex.const (p - 1) 2) j
          simp only [MultiIndex.const_apply, Nat.sub_zero] at h ⊢; exact h)
        (Nat.zero_le K_R) Z.1 Z.2) =
      mechQPart Z.1
  /-- Kinematic compatibility `F_v = d/dt F_q` on `domFv`. -/
  Fv_eq_deriv :
    ∀ Y ∈ domFv, Fv Y = jetTotalDeriv Fq (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y)
  /-- Dynamic compatibility `d/dt F_v = f(F_q, F_v, F_u)` on `domFu`. -/
  accel_eq_Fu :
    ∀ Y ∈ domFu,
      jetTotalDeriv Fv (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y) =
      mech.accelField
        (Fq (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y))
        (Fv (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y))
        (Fu Y)
  /-- Local submersion of `(F_q, F_v)` at the equilibrium jet `eqJet 0 (R - 1) ys`. -/
  submersive_state :
    Function.Surjective (fderiv ℝ (fun Y : JetSpace 0 (R - MultiIndex.const (p - 1) 1) ↦
      (Fq (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
        simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y), Fv Y))
      (eqJet 0 (R - MultiIndex.const (p - 1) 1) ys))
  /-- Minimality of each component `R j`: `(F_q, F_v, F_u)` cannot simultaneously have zero
  partial derivatives in `y^j_{[R j - 2]}`, `y^j_{[R j - 1]}`, and `y^j_{[R j]}` near `ys`. -/
  minimal_R :
    ∀ j : Fin (p - 1), ¬ (∀ᶠ Y in 𝓝 (eqJet 0 R ys),
      (∀ i, AdjointSensitivity.coordJacobian Fq
        (jetRestrict le_rfl (Pi.le_def.mpr fun k ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) i
        ⟨j, ⟨(R j - 2).toNat, Nat.cast_nonneg _, by
          have h := two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega⟩⟩ =
        0) ∧
      (∀ i, AdjointSensitivity.coordJacobian Fv
        (jetRestrict le_rfl (Pi.le_def.mpr fun k ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) i
        ⟨j, ⟨(R j - 1).toNat, Nat.cast_nonneg _, by
          have h := two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega⟩⟩ =
        0) ∧
      (∀ l, AdjointSensitivity.coordJacobian Fu Y l
        ⟨j, ⟨(R j).toNat, Nat.cast_nonneg _, by
          have h := two_le_R j; simp only [MultiIndex.const_apply] at h ⊢; omega⟩⟩ = 0))

/-- Index splitting for replacing `k` classical force inputs with `k` configuration variables,
reindexing configurations `Fin p`, classical inputs `Fin m`, and generalized inputs `Fin m`. -/
structure ActuationSplit (p m k : ℕ) where
  /-- Partition of configuration indices into replaced coordinates `Fin k` and generalized state
  coordinates `Fin (p - k)`. -/
  configEquiv : Fin k ⊕ Fin (p - k) ≃ Fin p
  /-- Partition of classical input indices into eliminated forces `Fin k` and retained forces
  `Fin (m - k)`. -/
  classicalInputEquiv : Fin k ⊕ Fin (m - k) ≃ Fin m
  /-- Partition of generalized input indices into promoted configuration coordinates `Fin k` and
  retained forces `Fin (m - k)`. -/
  genInputEquiv : Fin k ⊕ Fin (m - k) ≃ Fin m

/-- Canonical prefix actuation split placing the first `k` coordinates and inputs in `Sum.inl`. -/
def ActuationSplit.canonical {p m k : ℕ} (hk : k ≤ m) (hp : k ≤ p) : ActuationSplit p m k where
  configEquiv := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))
  classicalInputEquiv := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  genInputEquiv := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

@[simp] lemma ActuationSplit.canonical_configEquiv_inl {p m k : ℕ} (hk : k ≤ m) (hp : k ≤ p)
    (i : Fin k) :
    (ActuationSplit.canonical hk hp).configEquiv (Sum.inl i) = Fin.castLE hp i := by
  ext; simp [ActuationSplit.canonical]

@[simp] lemma ActuationSplit.canonical_configEquiv_inr {p m k : ℕ} (hk : k ≤ m) (hp : k ≤ p)
    (j : Fin (p - k)) :
    (ActuationSplit.canonical hk hp).configEquiv (Sum.inr j) = ⟨k + j.1, by omega⟩ := by
  ext; simp [ActuationSplit.canonical]

@[simp] lemma ActuationSplit.canonical_classicalInputEquiv_inl {p m k : ℕ}
    (hk : k ≤ m) (hp : k ≤ p) (i : Fin k) :
    (ActuationSplit.canonical hk hp).classicalInputEquiv (Sum.inl i) = Fin.castLE hk i := by
  ext; simp [ActuationSplit.canonical]

@[simp] lemma ActuationSplit.canonical_classicalInputEquiv_inr {p m k : ℕ}
    (hk : k ≤ m) (hp : k ≤ p) (j : Fin (m - k)) :
    (ActuationSplit.canonical hk hp).classicalInputEquiv (Sum.inr j) = ⟨k + j.1, by omega⟩ := by
  ext; simp [ActuationSplit.canonical]

@[simp] lemma ActuationSplit.canonical_genInputEquiv_inl {p m k : ℕ}
    (hk : k ≤ m) (hp : k ≤ p) (i : Fin k) :
    (ActuationSplit.canonical hk hp).genInputEquiv (Sum.inl i) = Fin.castLE hk i := by
  ext; simp [ActuationSplit.canonical]

@[simp] lemma ActuationSplit.canonical_genInputEquiv_inr {p m k : ℕ}
    (hk : k ≤ m) (hp : k ≤ p) (j : Fin (m - k)) :
    (ActuationSplit.canonical hk hp).genInputEquiv (Sum.inr j) = ⟨k + j.1, by omega⟩ := by
  ext; simp [ActuationSplit.canonical]

/-- Actuation split for the planar aerial manipulator (`p = 4`, `m = 3`, `k = 1`):
`q = (x_e, z_e, θ, φ)`, classical input `u = (F_1, F_2, τ)`, generalized state
`q̃ = (x_e, z_e, θ)`, and generalized input `ũ = (φ, F_1, F_2)`. -/
def ActuationSplit.aerialManipulator : ActuationSplit 4 3 1 where
  configEquiv :=
    { toFun := fun | Sum.inl _ => 3 | Sum.inr 0 => 0 | Sum.inr 1 => 1 | Sum.inr 2 => 2
      invFun := fun | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2 | 3 => Sum.inl 0
      left_inv := fun x ↦ by rcases x with i | j; { fin_cases i; rfl }; { fin_cases j <;> rfl }
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  classicalInputEquiv :=
    { toFun := fun | Sum.inl _ => 2 | Sum.inr 0 => 0 | Sum.inr 1 => 1
      invFun := fun | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inl 0
      left_inv := fun x ↦ by rcases x with i | j; { fin_cases i; rfl }; { fin_cases j <;> rfl }
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  genInputEquiv :=
    { toFun := fun | Sum.inl _ => 0 | Sum.inr 0 => 1 | Sum.inr 1 => 2
      invFun := fun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | j; { fin_cases i; rfl }; { fin_cases j <;> rfl }
      right_inv := fun i ↦ by fin_cases i <;> rfl }

@[simp] lemma ActuationSplit.aerialManipulator_configEquiv_inl :
    ActuationSplit.aerialManipulator.configEquiv (Sum.inl 0) = 3 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_configEquiv_inr0 :
    ActuationSplit.aerialManipulator.configEquiv (Sum.inr 0) = 0 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_configEquiv_inr1 :
    ActuationSplit.aerialManipulator.configEquiv (Sum.inr 1) = 1 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_configEquiv_inr2 :
    ActuationSplit.aerialManipulator.configEquiv (Sum.inr 2) = 2 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_classicalInputEquiv_inl :
    ActuationSplit.aerialManipulator.classicalInputEquiv (Sum.inl 0) = 2 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_classicalInputEquiv_inr0 :
    ActuationSplit.aerialManipulator.classicalInputEquiv (Sum.inr 0) = 0 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_classicalInputEquiv_inr1 :
    ActuationSplit.aerialManipulator.classicalInputEquiv (Sum.inr 1) = 1 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_genInputEquiv_inl :
    ActuationSplit.aerialManipulator.genInputEquiv (Sum.inl 0) = 0 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_genInputEquiv_inr0 :
    ActuationSplit.aerialManipulator.genInputEquiv (Sum.inr 0) = 1 := rfl
@[simp] lemma ActuationSplit.aerialManipulator_genInputEquiv_inr1 :
    ActuationSplit.aerialManipulator.genInputEquiv (Sum.inr 1) = 2 := rfl

/-- Physical parameters for the planar aerial manipulator model. -/
structure AerialManipulatorParams where
  /-- Mass `m_c` of the quadrotor carrier body. -/
  mc : ℝ
  /-- Mass `m_g` of the manipulator gripper link. -/
  mg : ℝ
  /-- Moment of inertia `J_c` of the carrier body. -/
  Jc : ℝ
  /-- Moment of inertia `J_g` of the manipulator link. -/
  Jg : ℝ
  /-- Distance `l_c` from the joint to the carrier center of mass. -/
  lc : ℝ
  /-- Length `l_g` of the manipulator link. -/
  lg : ℝ
  /-- Rotor moment arm `l_r` of the quadrotor rotors. -/
  lr : ℝ
  /-- Gravitational acceleration `g`. -/
  grav : ℝ
  /-- Strict positivity of `mc`. -/
  mc_pos : 0 < mc
  /-- Strict positivity of `mg`. -/
  mg_pos : 0 < mg
  /-- Strict positivity of `Jc`. -/
  Jc_pos : 0 < Jc
  /-- Strict positivity of `Jg`. -/
  Jg_pos : 0 < Jg
  /-- Strict positivity of `lc`. -/
  lc_pos : 0 < lc
  /-- Strict positivity of `lg`. -/
  lg_pos : 0 < lg
  /-- Strict positivity of `lr`. -/
  lr_pos : 0 < lr
  /-- Strict positivity of `grav`. -/
  grav_pos : 0 < grav

/-- Total mass `m_g + m_c` of the planar aerial manipulator. -/
def AerialManipulatorParams.totalMass (P : AerialManipulatorParams) : ℝ := P.mg + P.mc

lemma AerialManipulatorParams.totalMass_def (P : AerialManipulatorParams) :
    P.totalMass = P.mg + P.mc := rfl

/-- Reduced mass `m_c m_g / (m_g + m_c)` of the planar aerial manipulator. -/
noncomputable def AerialManipulatorParams.reducedMass (P : AerialManipulatorParams) : ℝ :=
  P.mc * P.mg / (P.mg + P.mc)

lemma AerialManipulatorParams.reducedMass_def (P : AerialManipulatorParams) :
    P.reducedMass = P.mc * P.mg / (P.mg + P.mc) := rfl

/-- Center-of-mass lever arm `r_e = l_c m_c / (m_g + m_c)` appearing in the flat output. -/
noncomputable def AerialManipulatorParams.re (P : AerialManipulatorParams) : ℝ :=
  P.lc * P.mc / (P.mg + P.mc)

lemma AerialManipulatorParams.re_def (P : AerialManipulatorParams) :
    P.re = P.lc * P.mc / (P.mg + P.mc) := rfl

/-- Effective center-of-gravity offset `l_g ((1 / 2) m_g + m_c) / (m_g + m_c)`. -/
noncomputable def AerialManipulatorParams.cgOffset (P : AerialManipulatorParams) : ℝ :=
  P.lg * ((1 / 2 : ℝ) * P.mg + P.mc) / (P.mg + P.mc)

lemma AerialManipulatorParams.cgOffset_def (P : AerialManipulatorParams) :
    P.cgOffset = P.lg * ((1 / 2 : ℝ) * P.mg + P.mc) / (P.mg + P.mc) := rfl

/-- Strict positivity of `totalMass`. -/
theorem AerialManipulatorParams.totalMass_pos (P : AerialManipulatorParams) : 0 < P.totalMass :=
  add_pos P.mg_pos P.mc_pos

/-- Strict positivity of `reducedMass`. -/
theorem AerialManipulatorParams.reducedMass_pos (P : AerialManipulatorParams) :
    0 < P.reducedMass :=
  div_pos (mul_pos P.mc_pos P.mg_pos) (add_pos P.mg_pos P.mc_pos)

/-- Strict positivity of `re`. -/
theorem AerialManipulatorParams.re_pos (P : AerialManipulatorParams) : 0 < P.re :=
  div_pos (mul_pos P.lc_pos P.mc_pos) (add_pos P.mg_pos P.mc_pos)

/-- Strict positivity of `cgOffset`. -/
theorem AerialManipulatorParams.cgOffset_pos (P : AerialManipulatorParams) : 0 < P.cgOffset :=
  div_pos (mul_pos P.lg_pos (add_pos (mul_pos (by norm_num) P.mg_pos) P.mc_pos))
    (add_pos P.mg_pos P.mc_pos)

/-- Unit benchmark parameters (`mc = mg = Jc = Jg = lc = lg = lr = grav = 1`) for the planar
aerial manipulator. -/
def unitAerialManipulatorParams : AerialManipulatorParams where
  mc := 1; mg := 1; Jc := 1; Jg := 1; lc := 1; lg := 1; lr := 1; grav := 1
  mc_pos := one_pos; mg_pos := one_pos; Jc_pos := one_pos; Jg_pos := one_pos
  lc_pos := one_pos; lg_pos := one_pos; lr_pos := one_pos; grav_pos := one_pos

/-- Consistency sanity check across `unitAerialManipulatorParams`, `ActuationSplit.canonical`,
`ActuationSplit.aerialManipulator`, and `MechanicalLagrangian`. -/
theorem aerialManipulator_unit_sanity :
    unitAerialManipulatorParams.totalMass = 2 ∧
    unitAerialManipulatorParams.reducedMass = (1 / 2 : ℝ) ∧
    unitAerialManipulatorParams.re = (1 / 2 : ℝ) ∧
    unitAerialManipulatorParams.cgOffset = (3 / 4 : ℝ) ∧
    (ActuationSplit.canonical (p := 4) (m := 3) (k := 1) (by omega) (by omega)).configEquiv
      (Sum.inl 0) = 0 ∧
    ActuationSplit.aerialManipulator.configEquiv (Sum.inl 0) = 3 ∧
    ∀ {p m : ℕ} (L : MechanicalLagrangian p m) (q : Fin p → ℝ) (us : Fin m → ℝ),
      L.lagrangian q 0 = -L.potential q ∧
      (L.IsEquilibrium q us ↔ q ∈ L.domain ∧ L.accelField q 0 us = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, fun L q us ↦ ?_⟩
  · simp [unitAerialManipulatorParams, AerialManipulatorParams.totalMass_def]; norm_num
  · simp [unitAerialManipulatorParams, AerialManipulatorParams.reducedMass_def]; norm_num
  · simp [unitAerialManipulatorParams, AerialManipulatorParams.re_def]; norm_num
  · simp [unitAerialManipulatorParams, AerialManipulatorParams.cgOffset_def]; norm_num
  · simp [ActuationSplit.canonical]; rfl
  · refine ⟨?_, L.isEquilibrium_iff q us⟩
    simp [MechanicalLagrangian.lagrangian_def, MechanicalLagrangian.kineticEnergy_def]

end LagrangianCarriers

end Papers.arxiv_2402_05023
