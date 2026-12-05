module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuo Tan, Hrvoje Kukina, Jakub Szefer,
   "Securing HHL Quantum Algorithm against Quantum Computer Attacks", arXiv:2410.08010,
   https://arxiv.org/abs/2410.08010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Papers.arxiv_2410_08010.HHL4Qubit

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Level Superconducting Qutrit Model for IIA and HEA

This module formalizes the physical three-level transmon model ($\{|0\rangle, |1\rangle,
|2\rangle\}$) used in Tan, Kukina, and Szefer (`arXiv:2410.08010`, Section 2.3, Section 3, and
Section 6) to analyze Improper Initialization Attacks (IIA, $|1\rangle$) and Higher Energy Attacks
(HEA, $|2\rangle$).

## Main definitions

* `Papers.arxiv_2410_08010.QutritLevel` and `Qutrits`: 3-level transmon basis `Fin 3`
  ($|0\rangle, |1\rangle, |2\rangle$) and $n$-qutrit Hilbert space
  `EuclideanSpace ℂ (Fin n → Fin 3)`.
* `Papers.arxiv_2410_08010.qutritPlace1`, `qutritEval1`, `qutritPlace2`, `qutritEval2`:
  unitary lifting of 1- and 2-qubit gates from `Cslib.Quantum.Gate` onto `Qutrits n` acting on
  the computational subspace $\{|0\rangle, |1\rangle\}$ and leaving higher-energy state $|2\rangle$
  invariant (`main.tex:174, 232, 284`).
* `Papers.arxiv_2410_08010.singleDiscriminatorPOVM` and `wireDiscriminatorPOVM`: projective
  readout discriminator in `Cslib.Quantum.POVM` with $P_0 = |0\rangle\langle 0|$ and
  $P_1 = |1\rangle\langle 1| + |2\rangle\langle 2|$, mapping both $|1\rangle$ and $|2\rangle$ to
  classical readout `true` (`'1'`, `main.tex:174`).
* `Papers.arxiv_2410_08010.projBranch`: unnormalized post-measurement state after projective
  readout on a single wire.
* `Papers.arxiv_2410_08010.resetKraus0`, `resetKraus1`, `resetChannel`: CPTP Kraus reset
  channel resetting $|0\rangle, |1\rangle \mapsto |0\rangle$ while leaving $|2\rangle$ invariant
  (`main.tex:174, 187, 380`).

## Main results

* `Papers.arxiv_2410_08010.qutritEval1_apply`, `qutritEval2_apply`,
  `qutritEval2_controlled_apply`, `qutritEval2_swap_apply`, `qutritEval2_cnot_apply`: exact
  coordinate action of lifted 1- and 2-qubit unitaries on `Qutrits n`, including invariance on
  $|2\rangle$.
* `Papers.arxiv_2410_08010.qutritEval1_agrees_qubit`, `qutritEval2_agrees_qubit`: restriction
  to the qubit subspace $\{|0\rangle, |1\rangle\}^n$ agrees identically with
  `Cslib.Quantum.PlacedGate.eval`.
* `Papers.arxiv_2410_08010.singleDiscriminatorPOVM_prob_ket`,
  `norm_sq_projBranch_eq_prob`, `norm_sq_projBranch_add`: exact readout probabilities and
  Pythagorean norm conservation.
* `Papers.arxiv_2410_08010.resetKraus_complete`, `resetChannel_isDensityMatrix`,
  `resetChannel_pureState_ket`: CPTP completeness, density-matrix preservation, IIA reset
  neutralization, and HEA reset immunity.
-/

public section

namespace Papers.arxiv_2410_08010

open Cslib.Quantum Matrix Complex
open scoped BigOperators ComplexOrder

/-! ### Three-Level Transmon Basis and Subspace Embedding -/

/-- Three-level superconducting transmon energy levels:
`0` = ground state $|0\rangle$, `1` = excited qubit state $|1\rangle$,
`2` = higher-energy leakage state $|2\rangle$ (Section 2.3, `main.tex:169-174`). -/
abbrev QutritLevel : Type := Fin 3

/-- The $n$-qutrit Hilbert space $(\mathbb{C}^3)^{\otimes n}$. -/
abbrev Qutrits (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → QutritLevel)

/-- Hardware readout discriminator map: $|0\rangle \mapsto \mathrm{false}$, while both $|1\rangle$
and higher-energy state $|2\rangle$ read out as $\mathrm{true}$ (`'1'`, `main.tex:174`). -/
def toBit (l : QutritLevel) : Bool := decide (l ≠ 0)

/-- Embedding of computational qubit levels $\{0, 1\}$ into `QutritLevel`. -/
def embedBit (b : Bool) : QutritLevel := if b then 1 else 0

/-- Deterministic level transition of standard qubit reset: resets $|0\rangle, |1\rangle \mapsto
|0\rangle$ while leaving $|2\rangle$ unchanged (`main.tex:174, 187`). -/
def resetLevel (l : QutritLevel) : QutritLevel := if l = 2 then 2 else 0

/-- Embedding a qubit basis configuration `Fin n → Bool` into `Fin n → QutritLevel`. -/
def embedConfig {n : ℕ} (x : Fin n → Bool) : Fin n → QutritLevel := fun i ↦ embedBit (x i)

/-- Embedding an $n$-qubit state vector `Qubits n` into `Qutrits n` supported on `{0, 1}^n`. -/
noncomputable def embedQubits {n : ℕ} (ψ : Qubits n) : Qutrits n :=
  WithLp.toLp 2 fun x : Fin n → QutritLevel ↦
    if ∀ i, x i ≠ 2 then ψ.ofLp (fun i ↦ toBit (x i)) else 0

@[simp] theorem toBit_zero : toBit 0 = false := by rfl
@[simp] theorem toBit_one : toBit 1 = true := by rfl
@[simp] theorem toBit_two : toBit 2 = true := by rfl
@[simp] theorem embedBit_false : embedBit false = 0 := by rfl
@[simp] theorem embedBit_true : embedBit true = 1 := by rfl
@[simp] theorem toBit_embedBit (b : Bool) : toBit (embedBit b) = b := by cases b <;> rfl
@[simp] theorem resetLevel_zero : resetLevel 0 = 0 := by rfl
@[simp] theorem resetLevel_one : resetLevel 1 = 0 := by rfl
@[simp] theorem resetLevel_two : resetLevel 2 = 2 := by rfl

/-- On computational levels `l ≠ 2`, `embedBit (toBit l) = l`. -/
theorem embedBit_toBit {l : QutritLevel} (hl : l ≠ 2) : embedBit (toBit l) = l := by
  fin_cases l
  · rfl
  · rfl
  · exact absurd rfl hl

/-- Two computational qutrit levels agree iff their discriminator bits agree. -/
theorem toBit_eq_iff {a b : QutritLevel} (ha : a ≠ 2) (hb : b ≠ 2) :
    toBit a = toBit b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Coordinate formula for `embedQubits`. -/
theorem embedQubits_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → QutritLevel) :
    (embedQubits ψ).ofLp x = if ∀ i, x i ≠ 2 then ψ.ofLp (fun i ↦ toBit (x i)) else 0 := by
  rfl

/-- `embedQubits` maps computational qubit kets to embedded qutrit kets. -/
theorem embedQubits_ket {n : ℕ} (x : Fin n → Bool) :
    embedQubits (ket x) = ket (embedConfig x) := by
  ext y
  rw [embedQubits_apply, ket_apply, ket_apply]
  by_cases h : ∀ i, y i ≠ 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    have hiff : (fun i ↦ toBit (y i)) = x ↔ y = embedConfig x := by
      constructor
      · intro heq; funext i
        have hi := congrFun heq i
        calc y i = embedBit (toBit (y i)) := (embedBit_toBit (h i)).symm
          _ = embedBit (x i) := by rw [hi]
      · intro heq; subst heq; funext i; simp [embedConfig]
    simp only [hiff]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    have hne : y ≠ embedConfig x := by
      intro heq; apply h; intro i; rw [heq]; simp only [embedConfig]; cases x i <;> decide
    simp only [hne, ↓reduceIte]

/-! ### Unitary Lifting of 1- and 2-Qubit Gates to `Qutrits n` -/

/-- Lift any 1-qubit gate `U : Gate 1` to a single-qutrit unitary `unitaryGroup QutritLevel ℂ`
acting as `U` on $\mathrm{span}\{|0\rangle, |1\rangle\}$ and as identity on $|2\rangle$
(Section 2.3, `main.tex:174`). -/
noncomputable def liftGate1 (U : Gate 1) : unitaryGroup QutritLevel ℂ :=
  ⟨Matrix.of fun y x : QutritLevel ↦
    if y = 2 ∨ x = 2 then (if y = x then 1 else 0)
    else (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ toBit y) (fun _ ↦ toBit x), by
    have hU := U.2.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    by_cases h2 : y = 2 ∨ x = 2
    · rcases h2 with rfl | rfl
      · fin_cases x <;> simp
      · fin_cases y <;> simp
    · push Not at h2
      have h0 : (0 : QutritLevel) ≠ 2 := by decide
      have h1 : (1 : QutritLevel) ≠ 2 := by decide
      simp only [h2.1, h2.2, h0, h1, or_false, or_true, ↓reduceIte, toBit_zero, toBit_one,
        zero_mul, add_zero]
      have h := congrFun (congrFun hU (fun _ ↦ toBit y)) (fun _ ↦ toBit x)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
      have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
          ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
        intro f
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
        rfl
      rw [hsum] at h
      have hiff : (fun _ : Fin 1 ↦ toBit y) = (fun _ : Fin 1 ↦ toBit x) ↔ y = x := by
        constructor
        · intro he; exact (toBit_eq_iff h2.1 h2.2).mp (congrFun he 0)
        · intro he; rw [he]
      simpa only [hiff] using h⟩

/-- Entry formula for `liftGate1 U`. -/
theorem liftGate1_apply (U : Gate 1) (y x : QutritLevel) :
    (liftGate1 U : Matrix QutritLevel QutritLevel ℂ) y x =
      if y = 2 ∨ x = 2 then (if y = x then 1 else 0)
      else (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ toBit y) (fun _ ↦ toBit x) := by
  rfl

/-- Lift any 2-qubit gate `V : Gate 2` to a 2-qutrit unitary acting as `V` on
$\{|0\rangle, |1\rangle\}^{\otimes 2}$ and as identity whenever either qutrit is in $|2\rangle$
(Section 2.3 `main.tex:174`, Section 4.3 `main.tex:232`, Section 6.3 `main.tex:369`). -/
noncomputable def liftGate2 (V : Gate 2) : unitaryGroup (QutritLevel × QutritLevel) ℂ :=
  ⟨Matrix.of fun y x : QutritLevel × QutritLevel ↦
    if y.1 = 2 ∨ y.2 = 2 ∨ x.1 = 2 ∨ x.2 = 2 then (if y = x then 1 else 0)
    else (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (fun i ↦ if i = 0 then toBit y.1 else toBit y.2)
      (fun i ↦ if i = 0 then toBit x.1 else toBit x.2), by
    have hV := V.2.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h2 : y.1 = 2 ∨ y.2 = 2 ∨ x.1 = 2 ∨ x.2 = 2
    · by_cases hy2 : y.1 = 2 ∨ y.2 = 2
      · rw [Finset.sum_eq_single y (fun z _ hz ↦ by
              have hcond : y.1 = 2 ∨ y.2 = 2 ∨ z.1 = 2 ∨ z.2 = 2 := by
                rcases hy2 with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              simp [hcond, hz.symm]) (by simp)]
        have hyy : y.1 = 2 ∨ y.2 = 2 ∨ y.1 = 2 ∨ y.2 = 2 := by
          rcases hy2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hxy : x.1 = 2 ∨ x.2 = 2 ∨ y.1 = 2 ∨ y.2 = 2 := by
          rcases hy2 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        by_cases hyx : y = x
        · subst hyx; simp [hyy]
        · have hxy' : x ≠ y := Ne.symm hyx
          simp [hyy, hxy, hyx, hxy']
      · have hx2 : x.1 = 2 ∨ x.2 = 2 := by tauto
        rw [Finset.sum_eq_single x (fun z _ hz ↦ by
              have hcond : x.1 = 2 ∨ x.2 = 2 ∨ z.1 = 2 ∨ z.2 = 2 := by
                rcases hx2 with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              simp [hcond, hz.symm]) (by simp)]
        have hxx : x.1 = 2 ∨ x.2 = 2 ∨ x.1 = 2 ∨ x.2 = 2 := by
          rcases hx2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        by_cases hyx : y = x
        · subst hyx; exact absurd hx2 hy2
        · simp [h2, hxx, hyx]
    · push Not at h2
      rcases h2 with ⟨hy1, hy2, hx1, hx2⟩
      let f : Bool → Bool → (Fin 2 → Bool) := fun u v i ↦ if i = 0 then u else v
      let emb : (Fin 2 → Bool) → QutritLevel × QutritLevel :=
        fun z ↦ (embedBit (z 0), embedBit (z 1))
      have hinj : Function.Injective emb := by
        intro a b hab
        have h0 : embedBit (a 0) = embedBit (b 0) := congrArg Prod.fst hab
        have h1 : embedBit (a 1) = embedBit (b 1) := congrArg Prod.snd hab
        have ha0 : a 0 = b 0 := by simpa using congrArg toBit h0
        have ha1 : a 1 = b 1 := by simpa using congrArg toBit h1
        funext i; fin_cases i
        · exact ha0
        · exact ha1
      have hzero : ∀ z : QutritLevel × QutritLevel, z ∉ Finset.univ.image emb →
          (if y.1 = 2 ∨ y.2 = 2 ∨ z.1 = 2 ∨ z.2 = 2 then (if y = z then (1 : ℂ) else 0)
            else (V : Matrix _ _ ℂ) (f (toBit y.1) (toBit y.2)) (f (toBit z.1) (toBit z.2))) *
          star (if x.1 = 2 ∨ x.2 = 2 ∨ z.1 = 2 ∨ z.2 = 2 then (if x = z then (1 : ℂ) else 0)
            else (V : Matrix _ _ ℂ) (f (toBit x.1) (toBit x.2))
              (f (toBit z.1) (toBit z.2))) = 0 := by
        intro z hz
        have hz2 : z.1 = 2 ∨ z.2 = 2 := by
          by_contra hnot
          push Not at hnot
          apply hz
          refine Finset.mem_image.mpr ⟨f (toBit z.1) (toBit z.2), Finset.mem_univ _, ?_⟩
          exact Prod.ext (embedBit_toBit hnot.1) (embedBit_toBit hnot.2)
        have hcondy : y.1 = 2 ∨ y.2 = 2 ∨ z.1 = 2 ∨ z.2 = 2 := Or.inr (Or.inr hz2)
        have hyz : y ≠ z := fun he ↦ by subst he; rcases hz2 with h | h <;> contradiction
        simp [hcondy, hyz]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hzero z hz),
        Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      have hterm : ∀ z : Fin 2 → Bool,
          (if y.1 = 2 ∨ y.2 = 2 ∨ (emb z).1 = 2 ∨ (emb z).2 = 2 then
              (if y = emb z then (1 : ℂ) else 0)
            else (V : Matrix _ _ ℂ) (f (toBit y.1) (toBit y.2))
              (f (toBit (emb z).1) (toBit (emb z).2))) *
          star (if x.1 = 2 ∨ x.2 = 2 ∨ (emb z).1 = 2 ∨ (emb z).2 = 2 then
              (if x = emb z then (1 : ℂ) else 0)
            else (V : Matrix _ _ ℂ) (f (toBit x.1) (toBit x.2))
              (f (toBit (emb z).1) (toBit (emb z).2))) =
          (V : Matrix _ _ ℂ) (f (toBit y.1) (toBit y.2)) z *
            star ((V : Matrix _ _ ℂ) (f (toBit x.1) (toBit x.2)) z) := by
        intro z
        have he1 : (emb z).1 ≠ 2 := by simp only [emb]; cases z 0 <;> decide
        have he2 : (emb z).2 ≠ 2 := by simp only [emb]; cases z 1 <;> decide
        have hfz : f (toBit (emb z).1) (toBit (emb z).2) = z := by
          funext i; fin_cases i <;> simp [f, emb]
        simp only [hy1, hy2, hx1, hx2, he1, he2, or_self, ↓reduceIte, hfz]
      rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
      have h := congrFun (congrFun hV (f (toBit y.1) (toBit y.2))) (f (toBit x.1) (toBit x.2))
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
      have hiff : f (toBit y.1) (toBit y.2) = f (toBit x.1) (toBit x.2) ↔ y = x := by
        constructor
        · intro he
          have h0 := (toBit_eq_iff hy1 hx1).mp (congrFun he 0)
          have h1 := (toBit_eq_iff hy2 hx2).mp (congrFun he 1)
          exact Prod.ext h0 h1
        · intro he; rw [he]
      simpa only [hiff] using h⟩

/-- Entry formula for `liftGate2 V`. -/
theorem liftGate2_apply (V : Gate 2) (y x : QutritLevel × QutritLevel) :
    (liftGate2 V : Matrix (QutritLevel × QutritLevel) (QutritLevel × QutritLevel) ℂ) y x =
      if y.1 = 2 ∨ y.2 = 2 ∨ x.1 = 2 ∨ x.2 = 2 then (if y = x then 1 else 0)
      else (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i ↦ if i = 0 then toBit y.1 else toBit y.2)
        (fun i ↦ if i = 0 then toBit x.1 else toBit x.2) := by
  rfl

/-- Place a lifted 1-qubit gate `U : Gate 1` onto wire `w` of an $n$-qutrit system, yielding a
unitary operator in `unitaryGroup (Fin n → QutritLevel) ℂ`. -/
noncomputable def qutritPlace1 {n : ℕ} (U : Gate 1) (w : Fin n) :
    unitaryGroup (Fin n → QutritLevel) ℂ :=
  ⟨Matrix.of fun y x : Fin n → QutritLevel ↦
    if ∀ j, j ≠ w → y j = x j then
      (liftGate1 U : Matrix QutritLevel QutritLevel ℂ) (y w) (x w)
    else 0, by
    have hU := (liftGate1 U).2.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hother : ∀ j, j ≠ w → y j = x j
    · have hzero : ∀ z : Fin n → QutritLevel,
          z ∉ ({Function.update y w 0, Function.update y w 1, Function.update y w 2} :
            Finset (Fin n → QutritLevel)) →
          (if ∀ j, j ≠ w → y j = z j then (liftGate1 U : Matrix _ _ ℂ) (y w) (z w) else 0) *
            star (if ∀ j, j ≠ w → x j = z j then
              (liftGate1 U : Matrix _ _ ℂ) (x w) (z w) else 0) = 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hnot : ¬∀ j, j ≠ w → y j = z j := by
          intro hall
          have hcontra : ∀ l : QutritLevel, z w = l → z = Function.update y w l := by
            intro l hl; funext j
            by_cases hj : j = w
            · subst hj; simp [hl]
            · rw [Function.update_of_ne hj]; exact (hall j hj).symm
          match hzw : z w with
          | 0 => exact hz.1 (hcontra 0 hzw)
          | 1 => exact hz.2.1 (hcontra 1 hzw)
          | 2 => exact hz.2.2 (hcontra 2 hzw)
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hzero z hz)]
      have hne01 : Function.update y w 0 ≠ Function.update y w 1 := fun h ↦ by
        have := congrFun h w; simp at this
      have hne02 : Function.update y w 0 ≠ Function.update y w 2 := fun h ↦ by
        have := congrFun h w; simp at this
      have hne12 : Function.update y w 1 ≠ Function.update y w 2 := fun h ↦ by
        have := congrFun h w; simp at this
      rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
      have hcy : ∀ l : QutritLevel, ∀ j, j ≠ w → y j = Function.update y w l j :=
        fun l j hj ↦ (Function.update_of_ne hj l y).symm
      have hcx : ∀ l : QutritLevel, ∀ j, j ≠ w → x j = Function.update y w l j :=
        fun l j hj ↦ (hother j hj).symm.trans (hcy l j hj)
      have hyx : y = x ↔ y w = x w := by
        constructor
        · intro h; rw [h]
        · intro hw; funext j; by_cases hj : j = w
          · subst hj; exact hw
          · exact hother j hj
      have hEntry := congrFun (congrFun hU (y w)) (x w)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.sum_univ_three] at hEntry
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 0) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcx 0) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 1) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcx 1) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 2) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcx 2) hn)]
      simp only [Function.update_self, hyx]
      linear_combination hEntry
    · have hne : y ≠ x := fun h ↦ hother (fun j _ ↦ congrFun h j)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : ∀ j, j ≠ w → y j = z j
      · have hxz : ¬∀ j, j ≠ w → x j = z j := fun h ↦
          hother fun j hj ↦ (hyz j hj).trans (h j hj).symm
        simp [hxz]
      · simp [hyz]⟩

/-- Place a lifted 2-qubit gate `V : Gate 2` onto distinct wires `w₀ ≠ w₁` of an $n$-qutrit
system, yielding a unitary operator in `unitaryGroup (Fin n → QutritLevel) ℂ`. -/
noncomputable def qutritPlace2 {n : ℕ} (V : Gate 2) (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) :
    unitaryGroup (Fin n → QutritLevel) ℂ :=
  ⟨Matrix.of fun y x : Fin n → QutritLevel ↦
    if ∀ j, j ≠ w₀ → j ≠ w₁ → y j = x j then
      (liftGate2 V : Matrix (QutritLevel × QutritLevel) (QutritLevel × QutritLevel) ℂ)
        (y w₀, y w₁) (x w₀, x w₁)
    else 0, by
    have hV := (liftGate2 V).2.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hother : ∀ j, j ≠ w₀ → j ≠ w₁ → y j = x j
    · let upd : QutritLevel × QutritLevel → (Fin n → QutritLevel) :=
        fun p ↦ Function.update (Function.update y w₀ p.1) w₁ p.2
      have hinj : Function.Injective upd := by
        intro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ heq
        have h0 := congrFun heq w₀
        have h1 := congrFun heq w₁
        simp only [upd, Function.update_self, Function.update_of_ne h] at h0 h1
        exact Prod.ext h0 h1
      have hzero : ∀ z : Fin n → QutritLevel,
          z ∉ Finset.univ.image upd →
          (if ∀ j, j ≠ w₀ → j ≠ w₁ → y j = z j then
              (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) (z w₀, z w₁) else 0) *
            star (if ∀ j, j ≠ w₀ → j ≠ w₁ → x j = z j then
              (liftGate2 V : Matrix _ _ ℂ) (x w₀, x w₁) (z w₀, z w₁) else 0) = 0 := by
        intro z hz
        have hnot : ¬∀ j, j ≠ w₀ → j ≠ w₁ → y j = z j := by
          intro hall
          apply hz
          refine Finset.mem_image.mpr ⟨(z w₀, z w₁), Finset.mem_univ _, ?_⟩
          funext j
          by_cases hj1 : j = w₁
          · subst hj1; simp [upd]
          · by_cases hj0 : j = w₀
            · subst hj0; simp [upd, Function.update_of_ne h]
            · simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0, hall j hj0 hj1]
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hzero z hz),
        Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      have hcy : ∀ p : QutritLevel × QutritLevel, ∀ j, j ≠ w₀ → j ≠ w₁ → y j = upd p j :=
        fun p j hj0 hj1 ↦ by simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0]
      have hcx : ∀ p : QutritLevel × QutritLevel, ∀ j, j ≠ w₀ → j ≠ w₁ → x j = upd p j :=
        fun p j hj0 hj1 ↦ (hother j hj0 hj1).symm.trans (hcy p j hj0 hj1)
      have hupd0 : ∀ p : QutritLevel × QutritLevel, upd p w₀ = p.1 :=
        fun p ↦ by simp [upd, Function.update_of_ne h]
      have hupd1 : ∀ p : QutritLevel × QutritLevel, upd p w₁ = p.2 :=
        fun p ↦ by simp [upd]
      have hterm : ∀ p : QutritLevel × QutritLevel,
          (if ∀ j, j ≠ w₀ → j ≠ w₁ → y j = upd p j then
              (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) (upd p w₀, upd p w₁) else 0) *
            star (if ∀ j, j ≠ w₀ → j ≠ w₁ → x j = upd p j then
              (liftGate2 V : Matrix _ _ ℂ) (x w₀, x w₁) (upd p w₀, upd p w₁) else 0) =
          (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) p *
            star ((liftGate2 V : Matrix _ _ ℂ) (x w₀, x w₁) p) := by
        intro p
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy p) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd (hcx p) hn), hupd0, hupd1]
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
      have hyx : y = x ↔ (y w₀, y w₁) = (x w₀, x w₁) := by
        constructor
        · intro he; rw [he]
        · intro hp
          have h0 : y w₀ = x w₀ := congrArg Prod.fst hp
          have h1 : y w₁ = x w₁ := congrArg Prod.snd hp
          funext j
          by_cases hj0 : j = w₀
          · subst hj0; exact h0
          · by_cases hj1 : j = w₁
            · subst hj1; exact h1
            · exact hother j hj0 hj1
      have hEntry := congrFun (congrFun hV (y w₀, y w₁)) (x w₀, x w₁)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hEntry
      simpa only [hyx] using hEntry
    · have hne : y ≠ x := fun he ↦ hother (fun j _ _ ↦ congrFun he j)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : ∀ j, j ≠ w₀ → j ≠ w₁ → y j = z j
      · have hxz : ¬∀ j, j ≠ w₀ → j ≠ w₁ → x j = z j := fun hz ↦
          hother fun j hj0 hj1 ↦ (hyz j hj0 hj1).trans (hz j hj0 hj1).symm
        simp [hxz]
      · simp [hyz]⟩

/-- Action of a lifted 1-qubit gate `U` on wire `w` as a linear isometry equivalence on
`Qutrits n`. -/
noncomputable def qutritEval1 {n : ℕ} (U : Gate 1) (w : Fin n) : Qutrits n ≃ₗᵢ[ℂ] Qutrits n :=
  unitaryEquiv (qutritPlace1 U w)

/-- Action of a lifted 2-qubit gate `V` on distinct wires `w₀ ≠ w₁` as a linear isometry
equivalence on `Qutrits n`. -/
noncomputable def qutritEval2 {n : ℕ} (V : Gate 2) (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) :
    Qutrits n ≃ₗᵢ[ℂ] Qutrits n :=
  unitaryEquiv (qutritPlace2 V w₀ w₁ h)

/-- Coordinate formula for `qutritEval1 U w ψ`: leaves `y w = 2` invariant and applies `U` on
`{0, 1}`. -/
theorem qutritEval1_apply {n : ℕ} (U : Gate 1) (w : Fin n) (ψ : Qutrits n)
    (y : Fin n → QutritLevel) :
    (qutritEval1 U w ψ).ofLp y =
      if y w = 2 then ψ.ofLp y
      else
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y w)) (fun _ ↦ false) *
            ψ.ofLp (Function.update y w 0) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y w)) (fun _ ↦ true) *
            ψ.ofLp (Function.update y w 1) := by
  simp only [qutritEval1, unitaryEquiv_apply, Matrix.mulVec, dotProduct, qutritPlace1,
    Matrix.of_apply]
  have hzero : ∀ z : Fin n → QutritLevel,
      z ∉ ({Function.update y w 0, Function.update y w 1, Function.update y w 2} :
        Finset (Fin n → QutritLevel)) →
      (if ∀ j, j ≠ w → y j = z j then (liftGate1 U : Matrix _ _ ℂ) (y w) (z w) else 0) *
        ψ.ofLp z = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : ¬∀ j, j ≠ w → y j = z j := by
      intro hall
      have hcontra : ∀ l : QutritLevel, z w = l → z = Function.update y w l := by
        intro l hl; funext j
        by_cases hj : j = w
        · subst hj; simp [hl]
        · rw [Function.update_of_ne hj]; exact (hall j hj).symm
      match hzw : z w with
      | 0 => exact hz.1 (hcontra 0 hzw)
      | 1 => exact hz.2.1 (hcontra 1 hzw)
      | 2 => exact hz.2.2 (hcontra 2 hzw)
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hzero z hz)]
  have hne01 : Function.update y w 0 ≠ Function.update y w 1 := fun h ↦ by
    have := congrFun h w; simp at this
  have hne02 : Function.update y w 0 ≠ Function.update y w 2 := fun h ↦ by
    have := congrFun h w; simp at this
  have hne12 : Function.update y w 1 ≠ Function.update y w 2 := fun h ↦ by
    have := congrFun h w; simp at this
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
  have hcy : ∀ l : QutritLevel, ∀ j, j ≠ w → y j = Function.update y w l j :=
    fun l j hj ↦ (Function.update_of_ne hj l y).symm
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 0) hn),
    ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 1) hn),
    ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy 2) hn)]
  simp only [Function.update_self, liftGate1_apply]
  match hyw : y w with
  | 0 => simp
  | 1 => simp
  | 2 =>
    have hself : Function.update y w 2 = y := Function.update_eq_self_iff.mpr hyw.symm
    simp [hself]

/-- Coordinate formula for `qutritEval2 V w₀ w₁ h ψ`: leaves `y w₀ = 2 ∨ y w₁ = 2` invariant and
applies `V` on `{0, 1} × {0, 1}`. -/
theorem qutritEval2_apply {n : ℕ} (V : Gate 2) (w₀ w₁ : Fin n) (h : w₀ ≠ w₁)
    (ψ : Qutrits n) (y : Fin n → QutritLevel) :
    (qutritEval2 V w₀ w₁ h ψ).ofLp y =
      if y w₀ = 2 ∨ y w₁ = 2 then ψ.ofLp y
      else
        ∑ b₀ : Bool, ∑ b₁ : Bool,
          (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (fun i ↦ if i = 0 then toBit (y w₀) else toBit (y w₁))
            (fun i ↦ if i = 0 then b₀ else b₁) *
          ψ.ofLp (Function.update (Function.update y w₀ (embedBit b₀)) w₁ (embedBit b₁)) := by
  simp only [qutritEval2, unitaryEquiv_apply, Matrix.mulVec, dotProduct, qutritPlace2,
    Matrix.of_apply]
  let upd : QutritLevel × QutritLevel → (Fin n → QutritLevel) :=
    fun p ↦ Function.update (Function.update y w₀ p.1) w₁ p.2
  have hinj : Function.Injective upd := by
    intro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ heq
    have h0 := congrFun heq w₀
    have h1 := congrFun heq w₁
    simp only [upd, Function.update_self, Function.update_of_ne h] at h0 h1
    exact Prod.ext h0 h1
  have hzero : ∀ z : Fin n → QutritLevel, z ∉ Finset.univ.image upd →
      (if ∀ j, j ≠ w₀ → j ≠ w₁ → y j = z j then
          (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) (z w₀, z w₁) else 0) * ψ.ofLp z = 0 := by
    intro z hz
    have hnot : ¬∀ j, j ≠ w₀ → j ≠ w₁ → y j = z j := by
      intro hall
      apply hz
      refine Finset.mem_image.mpr ⟨(z w₀, z w₁), Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj1 : j = w₁
      · subst hj1; simp [upd]
      · by_cases hj0 : j = w₀
        · subst hj0; simp [upd, Function.update_of_ne h]
        · simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0, hall j hj0 hj1]
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hzero z hz),
    Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  have hcy : ∀ p : QutritLevel × QutritLevel, ∀ j, j ≠ w₀ → j ≠ w₁ → y j = upd p j :=
    fun p j hj0 hj1 ↦ by simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0]
  have hupd0 : ∀ p : QutritLevel × QutritLevel, upd p w₀ = p.1 :=
    fun p ↦ by simp [upd, Function.update_of_ne h]
  have hupd1 : ∀ p : QutritLevel × QutritLevel, upd p w₁ = p.2 :=
    fun p ↦ by simp [upd]
  have hterm : ∀ p : QutritLevel × QutritLevel,
      (if ∀ j, j ≠ w₀ → j ≠ w₁ → y j = upd p j then
          (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) (upd p w₀, upd p w₁) else 0) *
        ψ.ofLp (upd p) =
      (liftGate2 V : Matrix _ _ ℂ) (y w₀, y w₁) p * ψ.ofLp (upd p) := by
    intro p
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcy p) hn), hupd0, hupd1]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Fintype.sum_prod_type]
  by_cases h2 : y w₀ = 2 ∨ y w₁ = 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
    have hself : upd (y w₀, y w₁) = y := by
      funext j
      by_cases hj1 : j = w₁
      · subst hj1; simp [upd]
      · by_cases hj0 : j = w₀
        · subst hj0; simp [upd, Function.update_of_ne h]
        · simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0]
    have hcond : ∀ a b : QutritLevel, y w₀ = 2 ∨ y w₁ = 2 ∨ a = 2 ∨ b = 2 := fun a b ↦ by
      rcases h2 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    rw [Finset.sum_eq_single (y w₀) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          have hne : (y w₀, y w₁) ≠ (a, b) := fun he ↦ ha (congrArg Prod.fst he).symm
          rw [liftGate2_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond a b) hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), zero_mul]) (by simp),
      Finset.sum_eq_single (y w₁) (fun b _ hb ↦ by
          have hne : (y w₀, y w₁) ≠ (y w₀, b) := fun he ↦ hb (congrArg Prod.snd he).symm
          rw [liftGate2_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond (y w₀) b) hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), zero_mul]) (by simp)]
    rw [liftGate2_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond (y w₀) (y w₁)) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), one_mul, hself]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    push Not at h2
    have h02 : (0 : QutritLevel) ≠ 2 := by decide
    have h12 : (1 : QutritLevel) ≠ 2 := by decide
    have hne2 : ∀ a b : QutritLevel, (a = 2 ∨ b = 2) → (y w₀, y w₁) ≠ (a, b) := by
      intro a b hab he
      have h0 : y w₀ = a := congrArg Prod.fst he
      have h1 : y w₁ = b := congrArg Prod.snd he
      rcases hab with rfl | rfl
      · exact h2.1 h0
      · exact h2.2 h1
    simp only [Fin.sum_univ_three, Fintype.sum_bool, liftGate2_apply, h2.1, h2.2, h02, h12,
      hne2 _ _ (Or.inl rfl), hne2 _ _ (Or.inr rfl), or_true, true_or, false_or, ↓reduceIte,
      zero_mul, add_zero, embedBit_false, embedBit_true, toBit_zero, toBit_one, upd]
    ring

/-- Coordinate formula for lifted Pauli-$X$ (`Gate.not`) on `Qutrits n`. -/
theorem qutritEval1_not_apply {n : ℕ} (w : Fin n) (ψ : Qutrits n) (y : Fin n → QutritLevel) :
    (qutritEval1 Gate.not w ψ).ofLp y =
      if y w = 2 then ψ.ofLp y
      else ψ.ofLp (Function.update y w (if y w = 0 then 1 else 0)) := by
  rw [qutritEval1_apply, Gate.not_apply, Gate.not_apply]
  have hiff1 : ∀ a b : Bool, (fun _ : Fin 1 ↦ a) = (fun _ : Fin 1 ↦ b) ↔ a = b := fun a b ↦
    ⟨fun h ↦ congrFun h 0, fun h ↦ by funext _; exact h⟩
  simp only [hiff1]
  match hyw : y w with
  | 0 => simp
  | 1 => simp
  | 2 => simp

/-- Action of lifted Pauli-$X$ (`Gate.not`) on a computational qutrit ket: swaps `0 ↔ 1` and
fixes `2` (Section 2.3, `main.tex:174`). -/
theorem qutritEval1_not_ket {n : ℕ} (w : Fin n) (x : Fin n → QutritLevel) :
    qutritEval1 Gate.not w (ket x) =
      ket (Function.update x w (match x w with | 0 => 1 | 1 => 0 | 2 => 2)) := by
  ext y
  rw [qutritEval1_not_apply, ket_apply, ket_apply, ket_apply]
  by_cases hother : ∀ j, j ≠ w → y j = x j
  · have hyx : y = x ↔ y w = x w :=
      ⟨fun h ↦ by rw [h], fun hw ↦ funext fun j ↦ by
        by_cases hj : j = w
        · subst hj; exact hw
        · exact hother j hj⟩
    have hupd : ∀ l : QutritLevel, Function.update y w l = x ↔ x w = l := fun l ↦
      ⟨fun h ↦ by rw [← h]; simp, fun hw ↦ funext fun j ↦ by
        by_cases hj : j = w
        · subst hj; simp [hw]
        · rw [Function.update_of_ne hj]; exact hother j hj⟩
    have htarget : ∀ l : QutritLevel, y = Function.update x w l ↔ y w = l := fun l ↦
      ⟨fun h ↦ by rw [h]; simp, fun hw ↦ funext fun j ↦ by
        by_cases hj : j = w
        · subst hj; simp [hw]
        · rw [Function.update_of_ne hj]; exact hother j hj⟩
    simp only [hyx, hupd, htarget]
    match hyw : y w, hxw : x w with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  · have h1 : y ≠ x := fun h ↦ hother fun j _ ↦ congrFun h j
    have h2 : ∀ l : QutritLevel, Function.update y w l ≠ x := fun l h ↦ hother fun j hj ↦ by
      have := congrFun h j; rwa [Function.update_of_ne hj] at this
    have h3 : ∀ l : QutritLevel, y ≠ Function.update x w l := fun l h ↦ hother fun j hj ↦ by
      have := congrFun h j; rwa [Function.update_of_ne hj] at this
    simp [h1, h2, h3]

/-- Coordinate formula for lifted `Gate.controlled U` on wires `(c, t)` of `Qutrits n`:
applies `U` to target wire `t` iff control `y c = 1` and target `y t ≠ 2`; otherwise acts as
identity. -/
theorem qutritEval2_controlled_apply {n : ℕ} (U : Gate 1) (c t : Fin n) (h : c ≠ t)
    (ψ : Qutrits n) (y : Fin n → QutritLevel) :
    (qutritEval2 (Gate.controlled U) c t h ψ).ofLp y =
      if y c = 1 ∧ y t ≠ 2 then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y t)) (fun _ ↦ false) *
            ψ.ofLp (Function.update y t 0) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y t)) (fun _ ↦ true) *
            ψ.ofLp (Function.update y t 1)
      else ψ.ofLp y := by
  rw [qutritEval2_apply]
  by_cases h2 : y c = 2 ∨ y t = 2
  · have hnot : ¬(y c = 1 ∧ y t ≠ 2) := by
      rintro ⟨hc, ht⟩; rcases h2 with h2c | h2t
      · exact absurd (hc.symm.trans h2c) (by decide)
      · exact ht h2t
    simp [h2, hnot]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    push Not at h2
    have hfin1 : ∀ b : Bool,
        (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ if j = 0 then toBit (y c) else toBit (y t)) i.succ) =
          (fun _ : Fin 1 ↦ toBit (y t)) := fun _ ↦ by funext i; fin_cases i; rfl
    have hfin1' : ∀ b₀ b₁ : Bool,
        (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ if j = 0 then b₀ else b₁) i.succ) =
          (fun _ : Fin 1 ↦ b₁) := fun _ _ ↦ by funext i; fin_cases i; rfl
    match hyc : y c with
    | 2 => exact absurd hyc h2.1
    | 0 =>
      have hnot : ¬((0 : QutritLevel) = 1 ∧ y t ≠ 2) := by simp
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
      have hself0 : Function.update y c 0 = y := Function.update_eq_self_iff.mpr hyc.symm
      simp only [Fintype.sum_bool, Gate.controlled_apply, toBit_zero, Bool.false_eq_true,
        ↓reduceIte, zero_mul, add_zero, zero_add, embedBit_false, hself0]
      match hyt : y t with
      | 2 => exact absurd hyt h2.2
      | 0 =>
        have hselft : Function.update y t 0 = y := Function.update_eq_self_iff.mpr hyt.symm
        simp [hselft]
      | 1 =>
        have hselft : Function.update y t 1 = y := Function.update_eq_self_iff.mpr hyt.symm
        simp [hselft]
    | 1 =>
      have hcond : (1 : QutritLevel) = 1 ∧ y t ≠ 2 := ⟨rfl, h2.2⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
      have hself1 : Function.update y c 1 = y := Function.update_eq_self_iff.mpr hyc.symm
      simp only [Fintype.sum_bool, Gate.controlled_apply, toBit_one, Bool.true_eq_false,
        ↓reduceIte, zero_mul, add_zero, embedBit_true, embedBit_false, hself1]
      rw [add_comm]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]

/-- Coordinate formula for lifted `swapGate` on wires `w₀ ≠ w₁` of `Qutrits n`. -/
theorem qutritEval2_swap_apply {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁)
    (ψ : Qutrits n) (y : Fin n → QutritLevel) :
    (qutritEval2 swapGate w₀ w₁ h ψ).ofLp y =
      if y w₀ = 2 ∨ y w₁ = 2 then ψ.ofLp y
      else ψ.ofLp (Function.update (Function.update y w₀ (y w₁)) w₁ (y w₀)) := by
  rw [qutritEval2_apply]
  by_cases h2 : y w₀ = 2 ∨ y w₁ = 2
  · simp [h2]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    push Not at h2
    have hiff : ∀ a b c d : Bool,
        (fun i : Fin 2 ↦ if i = 0 then a else b) = (fun i : Fin 2 ↦ if i = 0 then c else d) ↔
          a = c ∧ b = d := fun a b c d ↦
      ⟨fun he ↦ ⟨by simpa using congrFun he 0, by simpa using congrFun he 1⟩,
       fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
    simp only [Fintype.sum_bool, swapGate_apply]
    have hsimp : ∀ b₀ b₁ : Bool,
        ((fun i : Fin 2 ↦ if i = 0 then toBit (y w₀) else toBit (y w₁)) =
          fun i : Fin 2 ↦ if i = 0 then b₁ else b₀) ↔
          toBit (y w₀) = b₁ ∧ toBit (y w₁) = b₀ := fun b₀ b₁ ↦ hiff _ _ _ _
    simp only [hsimp]
    have h0 : embedBit (toBit (y w₀)) = y w₀ := embedBit_toBit h2.1
    have h1 : embedBit (toBit (y w₁)) = y w₁ := embedBit_toBit h2.2
    cases hb0 : toBit (y w₀) <;> cases hb1 : toBit (y w₁) <;>
      (simp only [hb0, hb1, embedBit_false, embedBit_true] at h0 h1;
       simp [← h0, ← h1])

/-- Coordinate formula for lifted `CNOT` (`Gate.cnot`) on wires `(c, t)` of `Qutrits n`. -/
theorem qutritEval2_cnot_apply {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (ψ : Qutrits n) (y : Fin n → QutritLevel) :
    (qutritEval2 Gate.cnot c t h ψ).ofLp y =
      if y c = 1 ∧ y t ≠ 2 then
        ψ.ofLp (Function.update y t (if y t = 0 then 1 else 0))
      else ψ.ofLp y := by
  rw [qutritEval2_apply]
  by_cases h2 : y c = 2 ∨ y t = 2
  · have hnot : ¬(y c = 1 ∧ y t ≠ 2) := by
      rintro ⟨hc, ht⟩; rcases h2 with h2c | h2t
      · exact absurd (hc.symm.trans h2c) (by decide)
      · exact ht h2t
    simp [h2, hnot]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    push Not at h2
    have hfn2 : ∀ p q : Fin 2 → Bool, p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := fun p q ↦
      ⟨fun he ↦ ⟨congrFun he 0, congrFun he 1⟩,
       fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> assumption⟩
    simp only [Fintype.sum_bool, Gate.cnot_apply, hfn2, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    match hyc : y c with
    | 2 => exact absurd hyc h2.1
    | 0 =>
      match hyt : y t with
      | 2 => exact absurd hyt h2.2
      | 0 =>
        have huc : Function.update y c 0 = y := Function.update_eq_self_iff.mpr hyc.symm
        have hut : Function.update y t 0 = y := Function.update_eq_self_iff.mpr hyt.symm
        simp [huc, hut]
      | 1 =>
        have huc : Function.update y c 0 = y := Function.update_eq_self_iff.mpr hyc.symm
        have hut : Function.update y t 1 = y := Function.update_eq_self_iff.mpr hyt.symm
        simp [huc, hut]
    | 1 =>
      match hyt : y t with
      | 2 => exact absurd hyt h2.2
      | 0 =>
        have huc : Function.update y c 1 = y := Function.update_eq_self_iff.mpr hyc.symm
        simp [huc]
      | 1 =>
        have huc : Function.update y c 1 = y := Function.update_eq_self_iff.mpr hyc.symm
        simp [huc]

/-- Action of lifted `CNOT` (`Gate.cnot`) on a computational qutrit ket: flips target `0 ↔ 1` iff
control is `1` and target is in `{0, 1}`; leaves all states with control or target in `|2⟩`
unchanged (Section 6.3–6.4, `main.tex:369, 380`). -/
theorem qutritEval2_cnot_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → QutritLevel) :
    qutritEval2 Gate.cnot c t h (ket x) =
      ket (if x c = 1 ∧ x t ≠ 2 then
          Function.update x t (if x t = 0 then 1 else 0)
        else x) := by
  ext y
  rw [qutritEval2_cnot_apply, ket_apply, ket_apply, ket_apply]
  by_cases hother : ∀ j, j ≠ c → j ≠ t → y j = x j
  · have hyx : y = x ↔ y c = x c ∧ y t = x t :=
      ⟨fun he ↦ by rw [he]; exact ⟨rfl, rfl⟩, fun ⟨hc, ht⟩ ↦ funext fun j ↦ by
        by_cases hjc : j = c
        · subst hjc; exact hc
        · by_cases hjt : j = t
          · subst hjt; exact ht
          · exact hother j hjc hjt⟩
    have hupd : ∀ l : QutritLevel, Function.update y t l = x ↔ y c = x c ∧ x t = l := fun l ↦
      ⟨fun he ↦ ⟨by have := congrFun he c; rwa [Function.update_of_ne h] at this,
                  by have := congrFun he t; simpa using this.symm⟩,
       fun ⟨hc, ht⟩ ↦ funext fun j ↦ by
         by_cases hjt : j = t
         · subst hjt; simp [ht]
         · by_cases hjc : j = c
           · subst hjc; simp [Function.update_of_ne h, hc]
           · simp [Function.update_of_ne hjt, hother j hjc hjt]⟩
    have hyupd : ∀ l : QutritLevel, y = Function.update x t l ↔ y c = x c ∧ y t = l := fun l ↦
      ⟨fun he ↦ by rw [he]; simp [Function.update_of_ne h],
       fun ⟨hc, ht⟩ ↦ funext fun j ↦ by
         by_cases hjt : j = t
         · subst hjt; simp [ht]
         · by_cases hjc : j = c
           · subst hjc; simp [Function.update_of_ne h, hc]
           · simp [Function.update_of_ne hjt, hother j hjc hjt]⟩
    by_cases hxc1 : x c = 1 ∧ x t ≠ 2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxc1 hn)]
      simp only [hyupd, hupd, hyx]
      rcases hxc1 with ⟨hxc1, hxt2⟩
      rw [hxc1]
      match hyc : y c with
      | 0 => simp
      | 2 => simp
      | 1 =>
        match hyt : y t with
        | 2 =>
          match hxt : x t with
          | 0 => simp
          | 1 => simp
          | 2 => exact absurd hxt hxt2
        | 0 =>
          match hxt : x t with
          | 0 => simp
          | 1 => simp
          | 2 => exact absurd hxt hxt2
        | 1 =>
          match hxt : x t with
          | 0 => simp
          | 1 => simp
          | 2 => exact absurd hxt hxt2
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxc1)]
      simp only [hupd, hyx]
      match hyc : y c with
      | 0 => simp
      | 2 => simp
      | 1 =>
        match hyt : y t with
        | 2 => simp
        | 0 =>
          have hnot : ¬(x c = 1 ∧ x t = 1) := by
            rintro ⟨h1, h2⟩; exact hxc1 ⟨h1, by rw [h2]; decide⟩
          have hnot0 : ¬(x c = 1 ∧ x t = 0) := by
            rintro ⟨h1, h2⟩; exact hxc1 ⟨h1, by rw [h2]; decide⟩
          simp [hnot, hnot0, eq_comm]
        | 1 =>
          have hnot : ¬(x c = 1 ∧ x t = 0) := by
            rintro ⟨h1, h2⟩; exact hxc1 ⟨h1, by rw [h2]; decide⟩
          have hnot1 : ¬(x c = 1 ∧ x t = 1) := by
            rintro ⟨h1, h2⟩; exact hxc1 ⟨h1, by rw [h2]; decide⟩
          simp [hnot, hnot1, eq_comm]
  · have h1 : y ≠ x := fun he ↦ hother fun j _ _ ↦ congrFun he j
    have h2 : ∀ l : QutritLevel, Function.update y t l ≠ x := fun l he ↦ hother fun j _ hjt ↦ by
      have := congrFun he j; rwa [Function.update_of_ne hjt] at this
    have h3 : y ≠ (if x c = 1 ∧ x t ≠ 2 then
        Function.update x t (if x t = 0 then 1 else 0) else x) := by
      by_cases hxc : x c = 1 ∧ x t ≠ 2
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxc hn)]
        intro he; apply hother; intro j _ hjt
        have := congrFun he j; rwa [Function.update_of_ne hjt] at this
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxc)]
        exact h1
    simp [h1, h2, h3]

/-- Lifted 1-qubit gates agree identically with `Cslib.Quantum.PlacedGate.eval` on the embedded
computational qubit subspace `{0, 1}^n` (`embedQubits`). -/
theorem qutritEval1_agrees_qubit {n : ℕ} (U : Gate 1) (w : Fin n) (ψ : Qubits n) :
    qutritEval1 U w (embedQubits ψ) =
      embedQubits ((PlacedGate.mk 1 U (wire1 w)).eval ψ) := by
  ext y
  rw [qutritEval1_apply, embedQubits_apply, embedQubits_apply, embedQubits_apply,
    embedQubits_apply]
  by_cases hy2 : ∀ i, y i ≠ 2
  · have hyw : y w ≠ 2 := hy2 w
    have h0 : ∀ i, Function.update y w 0 i ≠ 2 := fun i ↦ by
      by_cases hi : i = w
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hy2 i
    have h1 : ∀ i, Function.update y w 1 i ≠ 2 := fun i ↦ by
      by_cases hi : i = w
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hy2 i
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hyw),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    have hplace : ((PlacedGate.mk 1 U (wire1 w)).eval ψ).ofLp (fun i ↦ toBit (y i)) =
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y w)) (fun _ ↦ false) *
            ψ.ofLp (Function.update (fun i ↦ toBit (y i)) w false) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ toBit (y w)) (fun _ ↦ true) *
            ψ.ofLp (Function.update (fun i ↦ toBit (y i)) w true) := by
      simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        PlacedGate.matrix_apply]
      let yb : Fin n → Bool := fun i ↦ toBit (y i)
      have hne : Function.update yb w false ≠ Function.update yb w true := fun h ↦ by
        have := congrFun h w; simp at this
      have hzero : ∀ x : Fin n → Bool,
          x ∉ ({Function.update yb w false, Function.update yb w true} : Finset (Fin n → Bool)) →
          (if ∀ j, (¬∃ i, wire1 w i = j) → yb j = x j then
              (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (yb ∘ wire1 w) (x ∘ wire1 w)
            else 0) * ψ.ofLp x = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hnot : ¬∀ j, (¬∃ i, wire1 w i = j) → yb j = x j := by
          intro hall
          cases hxw : x w
          · apply hx.1; funext j; by_cases hj : j = w
            · subst hj; simp [hxw]
            · rw [Function.update_of_ne hj]
              exact (hall j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
          · apply hx.2; funext j; by_cases hj : j = w
            · subst hj; simp [hxw]
            · rw [Function.update_of_ne hj]
              exact (hall j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hzero x hx),
        Finset.sum_pair hne]
      have hcond : ∀ b : Bool, ∀ j, (¬∃ i, wire1 w i = j) → yb j = Function.update yb w b j := by
        intro b j hj
        have hne' : j ≠ w := fun he ↦ hj ⟨0, by simp [he]⟩
        exact (Function.update_of_ne hne' b yb).symm
      have hcomp : ∀ b : Bool, (Function.update yb w b) ∘ wire1 w = fun _ ↦ b := fun b ↦ by
        funext i; simp
      have hycomp : yb ∘ wire1 w = fun _ ↦ yb w := by funext i; simp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond false) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond true) hn), hcomp, hcomp, hycomp]
    rw [hplace]
    have hu0 : (fun i ↦ toBit (Function.update y w 0 i)) =
        Function.update (fun i ↦ toBit (y i)) w false := by
      funext i; by_cases hi : i = w
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have hu1 : (fun i ↦ toBit (Function.update y w 1 i)) =
        Function.update (fun i ↦ toBit (y i)) w true := by
      funext i; by_cases hi : i = w
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    rw [hu0, hu1]
  · by_cases hyw : y w = 2
    · simp [hyw, hy2]
    · have h0 : ¬∀ i, Function.update y w 0 i ≠ 2 := by
        intro h; apply hy2; intro i; by_cases hi : i = w
        · subst hi; exact hyw
        · have := h i; rwa [Function.update_of_ne hi] at this
      have h1 : ¬∀ i, Function.update y w 1 i ≠ 2 := by
        intro h; apply hy2; intro i; by_cases hi : i = w
        · subst hi; exact hyw
        · have := h i; rwa [Function.update_of_ne hi] at this
      simp [hy2, hyw, h0, h1]

/-- Lifted 2-qubit gates agree identically with `Cslib.Quantum.PlacedGate.eval` on the embedded
computational qubit subspace `{0, 1}^n` (`embedQubits`). -/
theorem qutritEval2_agrees_qubit {n : ℕ} (V : Gate 2) (w₀ w₁ : Fin n) (h : w₀ ≠ w₁)
    (ψ : Qubits n) :
    qutritEval2 V w₀ w₁ h (embedQubits ψ) =
      embedQubits ((PlacedGate.mk 2 V (wire2 w₀ w₁ h)).eval ψ) := by
  ext y
  rw [qutritEval2_apply]
  conv_rhs => rw [embedQubits_apply]
  by_cases hy2 : ∀ i, y i ≠ 2
  · have hy01 : ¬(y w₀ = 2 ∨ y w₁ = 2) := by
      rintro (h0 | h1)
      · exact hy2 w₀ h0
      · exact hy2 w₁ h1
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy01),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy2 hn)]
    let yb : Fin n → Bool := fun i ↦ toBit (y i)
    let updB : Bool × Bool → (Fin n → Bool) :=
      fun p ↦ Function.update (Function.update yb w₀ p.1) w₁ p.2
    have hinj : Function.Injective updB := by
      intro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ heq
      have h0 := congrFun heq w₀
      have h1 := congrFun heq w₁
      simp only [updB, Function.update_self, Function.update_of_ne h] at h0 h1
      exact Prod.ext h0 h1
    have hplace : ((PlacedGate.mk 2 V (wire2 w₀ w₁ h)).eval ψ).ofLp yb =
        ∑ b₀ : Bool, ∑ b₁ : Bool,
          (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (fun i ↦ if i = 0 then toBit (y w₀) else toBit (y w₁))
            (fun i ↦ if i = 0 then b₀ else b₁) *
          ψ.ofLp (updB (b₀, b₁)) := by
      simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        PlacedGate.matrix_apply]
      have hzero : ∀ x : Fin n → Bool, x ∉ Finset.univ.image updB →
          (if ∀ j, (¬∃ i, wire2 w₀ w₁ h i = j) → yb j = x j then
              (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
                (yb ∘ wire2 w₀ w₁ h) (x ∘ wire2 w₀ w₁ h) else 0) * ψ.ofLp x = 0 := by
        intro x hx
        have hnot : ¬∀ j, (¬∃ i, wire2 w₀ w₁ h i = j) → yb j = x j := by
          intro hall
          apply hx
          refine Finset.mem_image.mpr ⟨(x w₀, x w₁), Finset.mem_univ _, ?_⟩
          funext j
          by_cases hj1 : j = w₁
          · subst hj1; simp [updB]
          · by_cases hj0 : j = w₀
            · subst hj0; simp [updB, Function.update_of_ne h]
            · simp only [updB, Function.update_of_ne hj1, Function.update_of_ne hj0]
              exact hall j (by
                rintro ⟨i, hi⟩; fin_cases i
                · exact hj0 (by simpa using hi.symm)
                · exact hj1 (by simpa using hi.symm))
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hzero x hx),
        Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
      have hcond : ∀ j, (¬∃ i, wire2 w₀ w₁ h i = j) → yb j = updB (b₀, b₁) j := by
        intro j hj
        have hj0 : j ≠ w₀ := fun he ↦ hj ⟨0, by simp [he]⟩
        have hj1 : j ≠ w₁ := fun he ↦ hj ⟨1, by simp [he]⟩
        simp [updB, Function.update_of_ne hj1, Function.update_of_ne hj0]
      have hycomp : yb ∘ wire2 w₀ w₁ h = fun i ↦ if i = 0 then toBit (y w₀) else toBit (y w₁) := by
        funext i; fin_cases i <;> simp [yb]
      have hxcomp : updB (b₀, b₁) ∘ wire2 w₀ w₁ h = fun i ↦ if i = 0 then b₀ else b₁ := by
        funext i; fin_cases i <;> simp [updB, Function.update_of_ne h]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hycomp, hxcomp]
    rw [hplace]
    refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    congr 1
    rw [embedQubits_apply]
    have hall : ∀ i, Function.update (Function.update y w₀ (embedBit b₀)) w₁ (embedBit b₁) i ≠ 2 :=
      fun i ↦ by
        by_cases hi1 : i = w₁
        · subst hi1; cases b₁ <;> simp
        · by_cases hi0 : i = w₀
          · subst hi0; rw [Function.update_of_ne hi1, Function.update_self]; cases b₀ <;> simp
          · rw [Function.update_of_ne hi1, Function.update_of_ne hi0]; exact hy2 i
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn)]
    apply congrArg ψ.ofLp
    funext i
    by_cases hi1 : i = w₁
    · subst hi1; simp [updB]
    · by_cases hi0 : i = w₀
      · subst hi0; simp [updB, Function.update_of_ne h]
      · simp [updB, yb, Function.update_of_ne hi1, Function.update_of_ne hi0]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy2)]
    by_cases hy01 : y w₀ = 2 ∨ y w₁ = 2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy01 hn), embedQubits_apply,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy2)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy01)]
      push Not at hy01
      refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
      have hnot : ¬∀ i,
          Function.update (Function.update y w₀ (embedBit b₀)) w₁ (embedBit b₁) i ≠ 2 := by
        intro hall; apply hy2; intro i
        by_cases hi1 : i = w₁
        · subst hi1; exact hy01.2
        · by_cases hi0 : i = w₀
          · subst hi0; exact hy01.1
          · have := hall i
            rwa [Function.update_of_ne hi1, Function.update_of_ne hi0] at this
      rw [embedQubits_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), mul_zero]

/-! ### Projective Readout Discriminator POVM and Post-Measurement Branching -/

/-- Single-qutrit projective readout discriminator in `Cslib.Quantum.POVM`:
$P_0 = |0\rangle\langle 0|$ and $P_1 = |1\rangle\langle 1| + |2\rangle\langle 2|$,
discriminating both $|1\rangle$ and $|2\rangle$ as `'1'` (`true`, Section 2.3 `main.tex:174`). -/
noncomputable def singleDiscriminatorPOVM : POVM Bool QutritLevel where
  effect b := Matrix.diagonal fun l : QutritLevel ↦ if toBit l = b then 1 else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun l ↦ by
    split_ifs <;> simp
  sum_effect := by
    ext i j
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; cases toBit i <;> simp
    · simp [hij]

/-- Single-qutrit discriminator gives exact probabilities:
`prob |0⟩ false = 1`, `prob |1⟩ true = 1`, `prob |2⟩ true = 1` (`main.tex:174`). -/
theorem singleDiscriminatorPOVM_prob_ket (l : QutritLevel) (b : Bool) :
    singleDiscriminatorPOVM.prob (ket l) b = if toBit l = b then 1 else 0 := by
  have h := singleDiscriminatorPOVM.ofReal_prob (ket l) b
  have hc : (singleDiscriminatorPOVM.prob (ket l) b : ℂ) =
      ((if toBit l = b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [h]
    simp only [singleDiscriminatorPOVM, Matrix.mulVec_diagonal, dotProduct, ket_apply,
      Pi.star_apply, Fin.sum_univ_three]
    fin_cases l <;> cases b <;> simp
  exact Complex.ofReal_injective hc

/-- Multi-qutrit projective readout discriminator on wire `w : Fin n` in `Cslib.Quantum.POVM`. -/
noncomputable def wireDiscriminatorPOVM {n : ℕ} (w : Fin n) :
    POVM Bool (Fin n → QutritLevel) where
  effect b := Matrix.diagonal fun x : Fin n → QutritLevel ↦ if toBit (x w) = b then 1 else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun x ↦ by
    split_ifs <;> simp
  sum_effect := by
    ext x y
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; cases toBit (x w) <;> simp
    · simp [hxy]

/-- The wire discriminator effects are genuine orthogonal projectors (`P_b * P_b = P_b`). -/
theorem wireDiscriminatorPOVM_isProjective {n : ℕ} (w : Fin n) (b : Bool) :
    (wireDiscriminatorPOVM w).effect b * (wireDiscriminatorPOVM w).effect b =
      (wireDiscriminatorPOVM w).effect b := by
  simp only [wireDiscriminatorPOVM, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp

/-- Unnormalized post-measurement state after projecting wire `w` onto readout outcome `b`. -/
noncomputable def projBranch {n : ℕ} (w : Fin n) (b : Bool) (ψ : Qutrits n) : Qutrits n :=
  WithLp.toLp 2 fun x : Fin n → QutritLevel ↦ if toBit (x w) = b then ψ.ofLp x else 0

/-- Coordinate formula for `projBranch`. -/
@[simp] theorem projBranch_apply {n : ℕ} (w : Fin n) (b : Bool) (ψ : Qutrits n)
    (x : Fin n → QutritLevel) :
    (projBranch w b ψ).ofLp x = if toBit (x w) = b then ψ.ofLp x else 0 := by
  rfl

/-- `projBranch` on a computational ket keeps `ket x` iff `toBit (x w) = b`. -/
theorem projBranch_ket {n : ℕ} (w : Fin n) (b : Bool) (x : Fin n → QutritLevel) :
    projBranch w b (ket x) = if toBit (x w) = b then ket x else 0 := by
  ext y
  rw [projBranch_apply]
  by_cases h : toBit (x w) = b
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp [h]
    · simp [hyx]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp [h]
    · simp [hyx]

/-- `projBranch` is linear in the state vector. -/
theorem projBranch_add {n : ℕ} (w : Fin n) (b : Bool) (ψ φ : Qutrits n) :
    projBranch w b (ψ + φ) = projBranch w b ψ + projBranch w b φ := by
  ext x; simp only [projBranch_apply, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp

/-- `projBranch` commutes with scalar multiplication. -/
theorem projBranch_smul {n : ℕ} (w : Fin n) (b : Bool) (c : ℂ) (ψ : Qutrits n) :
    projBranch w b (c • ψ) = c • projBranch w b ψ := by
  ext x; simp only [projBranch_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The squared norm of `projBranch w b ψ` equals the Born readout probability
`(wireDiscriminatorPOVM w).prob ψ b`. -/
theorem norm_sq_projBranch_eq_prob {n : ℕ} (w : Fin n) (b : Bool) (ψ : Qutrits n) :
    ‖projBranch w b ψ‖ ^ 2 = (wireDiscriminatorPOVM w).prob ψ b := by
  have h := (wireDiscriminatorPOVM w).ofReal_prob ψ b
  have hnorm : ((‖projBranch w b ψ‖ ^ 2 : ℝ) : ℂ) =
      star ψ.ofLp ⬝ᵥ ((wireDiscriminatorPOVM w).effect b *ᵥ ψ.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [wireDiscriminatorPOVM, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply,
      Complex.star_def, projBranch_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [one_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · simp
  exact Complex.ofReal_injective (hnorm.trans h.symm)

/-- Total probability conservation across the two readout branches `false` and `true`. -/
theorem norm_sq_projBranch_add {n : ℕ} (w : Fin n) (ψ : Qutrits n) :
    ‖projBranch w false ψ‖ ^ 2 + ‖projBranch w true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [norm_sq_projBranch_eq_prob, norm_sq_projBranch_eq_prob]
  have hsum := (wireDiscriminatorPOVM w).sum_prob ψ
  simpa [Fintype.sum_bool, add_comm] using hsum

/-! ### CPTP Kraus Reset Channel (`|0⟩, |1⟩ ↦ |0⟩`, `|2⟩ ↦ |2⟩`) -/

/-- First Kraus operator $K_0$ of qubit reset on wire `w`: projects onto `{|0⟩, |2⟩}` on wire `w`
(leaves ground and higher-energy states unchanged). -/
def resetKraus0 {n : ℕ} (w : Fin n) :
    Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ :=
  Matrix.diagonal fun x ↦ if x w = 1 then 0 else 1

/-- Second Kraus operator $K_1$ of qubit reset on wire `w`: maps $|1\rangle_w \mapsto |0\rangle_w$
and annihilates $|0\rangle_w, |2\rangle_w$. -/
def resetKraus1 {n : ℕ} (w : Fin n) :
    Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ :=
  Matrix.of fun y x ↦ if x w = 1 ∧ y = Function.update x w 0 then 1 else 0

/-- Trace-preservation completeness relation $K_0^\dagger K_0 + K_1^\dagger K_1 = I$
of the qutrit reset channel. -/
theorem resetKraus_complete {n : ℕ} (w : Fin n) :
    (resetKraus0 w)ᴴ * resetKraus0 w + (resetKraus1 w)ᴴ * resetKraus1 w = 1 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    resetKraus0, resetKraus1, Matrix.diagonal_apply, Matrix.of_apply]
  have h0 : ∑ z, star (if z = x then (if z w = 1 then (0 : ℂ) else 1) else 0) *
      (if z = y then (if z w = 1 then 0 else 1) else 0) =
      if x = y then (if x w = 1 then 0 else 1) else 0 := by
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz]) (by simp)]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x w = 1 <;> simp [hx]
    · simp [hxy]
  have h1 : ∑ z, star (if x w = 1 ∧ z = Function.update x w 0 then (1 : ℂ) else 0) *
      (if y w = 1 ∧ z = Function.update y w 0 then 1 else 0) =
      if x = y then (if x w = 1 then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single (Function.update x w 0)
      (fun z _ hz ↦ by simp [hz]) (by simp)]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x w = 1 <;> simp [hx]
    · simp only [hxy, ↓reduceIte]
      by_cases hx1 : x w = 1
      · by_cases hy1 : y w = 1
        · have hne : Function.update x w 0 ≠ Function.update y w 0 := by
            intro heq; apply hxy; funext j
            by_cases hj : j = w
            · subst hj; rw [hx1, hy1]
            · have := congrFun heq j
              rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
          simp [hx1, hy1, hne]
        · simp [hy1]
      · simp [hx1]
  rw [h0, h1]
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x w = 1 <;> simp [hx]
  · simp [hxy]

/-- The CPTP qubit reset channel $\mathcal{E}_{\mathrm{reset}, w}(\rho) =
K_0 \rho K_0^\dagger + K_1 \rho K_1^\dagger$ on $n$-qutrit density matrices
(Section 2.3 `main.tex:174`, Section 3 `main.tex:187`, Section 6.4 `main.tex:380`). -/
def resetChannel {n : ℕ} (w : Fin n)
    (ρ : Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ) :
    Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ :=
  resetKraus0 w * ρ * (resetKraus0 w)ᴴ + resetKraus1 w * ρ * (resetKraus1 w)ᴴ

/-- `resetChannel w` preserves `Cslib.Quantum.IsDensityMatrix` (CPTP validity). -/
theorem resetChannel_isDensityMatrix {n : ℕ} (w : Fin n)
    {ρ : Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (resetChannel w ρ) := by
  refine ⟨?_, ?_⟩
  · exact (hρ.posSemidef.mul_mul_conjTranspose_same (resetKraus0 w)).add
      (hρ.posSemidef.mul_mul_conjTranspose_same (resetKraus1 w))
  · simp only [resetChannel, Matrix.trace_add]
    rw [Matrix.trace_mul_cycle (resetKraus0 w) ρ (resetKraus0 w)ᴴ,
      Matrix.trace_mul_cycle (resetKraus1 w) ρ (resetKraus1 w)ᴴ,
      ← Matrix.trace_add, ← Matrix.add_mul, resetKraus_complete w, one_mul, hρ.trace_eq_one]

/-- On any computational qutrit basis state `|x⟩⟨x|`, `resetChannel w` maps `|0⟩, |1⟩ ↦ |0⟩`
(neutralizing IIA) and leaves `|2⟩` invariant (HEA immunity, `main.tex:174, 187, 380`). -/
theorem resetChannel_pureState_ket {n : ℕ} (w : Fin n) (x : Fin n → QutritLevel) :
    resetChannel w (pureState (ket x)) =
      pureState (ket (Function.update x w (resetLevel (x w)))) := by
  ext y z
  simp only [resetChannel, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureState_apply, ket_apply]
  have hsum : ∀ (K : Matrix (Fin n → QutritLevel) (Fin n → QutritLevel) ℂ),
      (∑ a, (∑ b, K y b * ((if b = x then (1 : ℂ) else 0) *
          star (if a = x then (1 : ℂ) else 0))) * star (K z a)) =
      K y x * star (K z x) := by
    intro K
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single x (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  rw [hsum (resetKraus0 w), hsum (resetKraus1 w)]
  simp only [resetKraus0, resetKraus1, Matrix.diagonal_apply, Matrix.of_apply]
  match hxw : x w with
  | 0 =>
    have hupd : Function.update x w 0 = x := Function.update_eq_self_iff.mpr hxw.symm
    by_cases hyx : y = x
    · subst hyx; by_cases hzx : z = y <;> simp [hzx, hxw, hupd]
    · simp [hyx, hupd]
  | 1 =>
    by_cases hyx : y = x
    · subst hyx; simp [hxw]
    · by_cases hzx : z = x
      · subst hzx; simp [hxw]
      · simp [hyx, hzx]
  | 2 =>
    have hupd : Function.update x w 2 = x := Function.update_eq_self_iff.mpr hxw.symm
    by_cases hyx : y = x
    · subst hyx; by_cases hzx : z = y <;> simp [hzx, hxw, hupd]
    · simp [hyx, hupd]

end Papers.arxiv_2410_08010
