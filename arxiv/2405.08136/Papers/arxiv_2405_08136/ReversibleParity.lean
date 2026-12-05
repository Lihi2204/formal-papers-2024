module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2405_08136.PrimitiveGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ternary Classical Reversible Circuits and Parity Analysis (arXiv:2405.08136)

This module formalizes the permutation-lifting infrastructure and the Case-1 parity analysis and
sharp repairs for Theorem A.1 (`thm:daryrev`, `main.tex:1228`):

* `liftPerm`, `placeQutrit_permGate`, and `sign_liftPerm`: lifting a `k`-qutrit permutation onto
  `n` qutrits preserves permutation parity (the complementary fiber has odd cardinality `3^(n-k)`).
* `thm_daryrev_counterexample` & `thm_daryrev_counterexample_concrete`: public disproof under
  standard Lean axioms showing no circuit over `{X, C_{|0⟩} X}` (even with arbitrarily many
  borrowed ancillae) can represent any odd permutation.
* `even_generated_by_three_cycles`, `thm_daryrev_even`, and `thm_daryrev_with_swap`: sharp
  repairs proving `{X, C_{|0⟩} X}` generates the full alternating group `A_{3^n}` ancilla-free for
  all `n : ℕ`, while `{X, P_{12}, C_{|0⟩} X}` generates the full symmetric group `S_{3^n}`
  ancilla-free for all `n ≥ 1`.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

/-- Every element of `ZMod 3` is `0`, `1`, or `2`. -/
theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

/-- `g (g⁻¹ x) = x` for a permutation `g`. -/
theorem perm_apply_inv_self {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x

/-- `g⁻¹ (g x) = x` for a permutation `g`. -/
theorem perm_inv_apply_self {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x

/-- Wire embedding of a single wire `i : Fin n`. -/
@[expose] def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Evaluation of `wire1`. -/
theorem wire1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wire1 i a = i := rfl

/-- Wire embedding of two distinct wires `i ≠ j` in `Fin n`. -/
@[expose] def wire2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k ↦ if k.1 = 0 then i else j, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Evaluation of `wire2`. -/
theorem wire2_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin 2) :
    wire2 i j hij k = if k.1 = 0 then i else j := rfl

/-- Wire embedding of three pairwise distinct wires `i, j, k` in `Fin n`. -/
@[expose] def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fin 3 ↪ Fin n :=
  ⟨fun t ↦ if t.1 = 0 then i else if t.1 = 1 then j else k, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Evaluation of `wire3`. -/
theorem wire3_apply {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Fin 3) :
    wire3 i j k hij hik hjk t = if t.1 = 0 then i else if t.1 = 1 then j else k := rfl

/-! ### Lifting Permutations onto Wire Subsets and Parity Preservation -/

/-- Lift a `k`-qutrit permutation `σ` onto `k` distinct wires `wires : Fin k ↪ Fin n`, leaving all
other wires fixed. -/
noncomputable def liftPerm {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3))
    (wires : Fin k ↪ Fin n) : Equiv.Perm (Fin n → ZMod 3) where
  toFun x := patchWires x wires (σ (x ∘ wires))
  invFun x := patchWires x wires (σ.symm (x ∘ wires))
  left_inv x := by
    dsimp only
    have hcomp : patchWires x wires (σ (x ∘ wires)) ∘ wires = σ (x ∘ wires) :=
      patchWires_comp x wires _
    rw [hcomp, Equiv.symm_apply_apply]
    exact patchWires_eq_self wires fun i hi ↦ patchWires_not_mem x wires _ hi
  right_inv x := by
    dsimp only
    have hcomp : patchWires x wires (σ.symm (x ∘ wires)) ∘ wires = σ.symm (x ∘ wires) :=
      patchWires_comp x wires _
    rw [hcomp, Equiv.apply_symm_apply]
    exact patchWires_eq_self wires fun i hi ↦ patchWires_not_mem x wires _ hi

/-- Restricted value of `liftPerm σ wires x` on the target wires `wires`. -/
theorem liftPerm_comp {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3))
    (wires : Fin k ↪ Fin n) (x : Fin n → ZMod 3) :
    liftPerm σ wires x ∘ wires = σ (x ∘ wires) :=
  patchWires_comp x wires _

/-- `liftPerm σ wires x` leaves wires outside `wires` unchanged. -/
theorem liftPerm_not_mem {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3))
    (wires : Fin k ↪ Fin n) (x : Fin n → ZMod 3) {i : Fin n} (hi : ∀ a : Fin k, wires a ≠ i) :
    liftPerm σ wires x i = x i :=
  patchWires_not_mem x wires _ hi

/-- `liftPerm 1 wires = 1`. -/
@[simp]
theorem liftPerm_one {k n : ℕ} (wires : Fin k ↪ Fin n) :
    liftPerm (1 : Equiv.Perm (Fin k → ZMod 3)) wires = 1 := by
  ext x i
  by_cases hi : ∃ a : Fin k, wires a = i
  · obtain ⟨a, rfl⟩ := hi
    exact congrFun (liftPerm_comp 1 wires x) a
  · push Not at hi
    exact liftPerm_not_mem 1 wires x hi

/-- `liftPerm` preserves permutation multiplication. -/
theorem liftPerm_mul {k n : ℕ} (σ τ : Equiv.Perm (Fin k → ZMod 3)) (wires : Fin k ↪ Fin n) :
    liftPerm (σ * τ) wires = liftPerm σ wires * liftPerm τ wires := by
  ext x i
  by_cases hi : ∃ a : Fin k, wires a = i
  · obtain ⟨a, rfl⟩ := hi
    have h1 := congrFun (liftPerm_comp (σ * τ) wires x) a
    have h2 := congrFun (liftPerm_comp σ wires (liftPerm τ wires x)) a
    rw [liftPerm_comp τ wires x] at h2
    exact h1.trans h2.symm
  · push Not at hi
    rw [Equiv.Perm.mul_apply, liftPerm_not_mem _ wires _ hi, liftPerm_not_mem _ wires _ hi,
      liftPerm_not_mem _ wires _ hi]

/-- `liftPerm` commutes with inverses. -/
theorem liftPerm_inv {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3)) (wires : Fin k ↪ Fin n) :
    liftPerm σ⁻¹ wires = (liftPerm σ wires)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← liftPerm_mul, mul_inv_cancel, liftPerm_one]

/-- `liftPerm` commutes with embedding composition. -/
theorem liftPerm_trans {k n m : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3))
    (w₁ : Fin k ↪ Fin n) (w₂ : Fin n ↪ Fin m) :
    liftPerm (liftPerm σ w₁) w₂ = liftPerm σ (w₁.trans w₂) := by
  ext x i
  by_cases h1 : ∃ a : Fin k, w₂ (w₁ a) = i
  · obtain ⟨a, rfl⟩ := h1
    have hL := congrFun (liftPerm_comp (liftPerm σ w₁) w₂ x) (w₁ a)
    have hL' := congrFun (liftPerm_comp σ w₁ (x ∘ w₂)) a
    have hR := congrFun (liftPerm_comp σ (w₁.trans w₂) x) a
    exact (hL.trans hL').trans hR.symm
  · push Not at h1
    rw [liftPerm_not_mem σ (w₁.trans w₂) x h1]
    by_cases h2 : ∃ b : Fin n, w₂ b = i
    · obtain ⟨b, rfl⟩ := h2
      have hb : ∀ a : Fin k, w₁ a ≠ b := fun a ha ↦ h1 a (congrArg w₂ ha)
      have hL := congrFun (liftPerm_comp (liftPerm σ w₁) w₂ x) b
      exact hL.trans (liftPerm_not_mem σ w₁ (x ∘ w₂) hb)
    · push Not at h2
      exact liftPerm_not_mem (liftPerm σ w₁) w₂ x h2

/-- Placing a permutation gate onto `wires` produces the permutation gate of `liftPerm`. -/
theorem placeQutrit_permGate {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3))
    (wires : Fin k ↪ Fin n) :
    placeQutrit (permGate σ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) wires =
      (permGate (liftPerm σ wires) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  ext x y
  rw [placeQutrit_apply, permGate_apply, permGate_apply]
  have hiff : ((∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i) ∧
      x ∘ wires = σ (y ∘ wires)) ↔ x = liftPerm σ wires y := by
    constructor
    · rintro ⟨hrest, hcomp⟩
      ext i
      by_cases hi : ∃ a : Fin k, wires a = i
      · obtain ⟨a, rfl⟩ := hi
        exact (congrFun hcomp a).trans (congrFun (liftPerm_comp σ wires y) a).symm
      · push Not at hi
        exact (hrest i hi).trans (liftPerm_not_mem σ wires y hi).symm
    · rintro rfl
      exact ⟨fun i hi ↦ liftPerm_not_mem σ wires y hi, liftPerm_comp σ wires y⟩
  by_cases h : x = liftPerm σ wires y
  · subst h
    have ⟨h1, h2⟩ := hiff.mpr rfl
    simp only [↓reduceIte, h2]
    split_ifs
    rfl
  · simp only [h, ↓reduceIte]
    split_ifs with hr hc
    · exact absurd (hiff.mp ⟨hr, hc⟩) h
    · rfl
    · rfl

/-- Lifting a qutrit permutation onto a larger register preserves its permutation sign
(since the complementary fiber has odd cardinality `3^(n - k)`). -/
theorem sign_liftPerm {k n : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3)) (wires : Fin k ↪ Fin n) :
    Equiv.Perm.sign (liftPerm σ wires) = Equiv.Perm.sign σ := by
  classical
  let Rest := { i : Fin n // ∀ a : Fin k, wires a ≠ i }
  let e : (Fin k → ZMod 3) × (Rest → ZMod 3) ≃ (Fin n → ZMod 3) :=
    { toFun := fun p i ↦
        if h : ∃ a : Fin k, wires a = i then p.1 (Classical.choose h)
        else p.2 ⟨i, fun a ha ↦ h ⟨a, ha⟩⟩
      invFun := fun x ↦ (x ∘ wires, fun r ↦ x r.1)
      left_inv := fun p ↦ by
        apply Prod.ext
        · ext a
          have hex : ∃ b : Fin k, wires b = wires a := ⟨a, rfl⟩
          simp only [Function.comp_apply, hex, ↓reduceDIte]
          exact congrArg p.1 (wires.injective (Classical.choose_spec hex))
        · ext r
          have hnot : ¬ ∃ a : Fin k, wires a = r.1 := fun ⟨a, ha⟩ ↦ r.2 a ha
          simp only [hnot, ↓reduceDIte]; rfl
      right_inv := fun x ↦ by
        ext i
        by_cases h : ∃ a : Fin k, wires a = i
        · simp only [h, ↓reduceDIte, Function.comp_apply, Classical.choose_spec h]
        · simp only [h, ↓reduceDIte] }
  let eSwap : (Rest → ZMod 3) × (Fin k → ZMod 3) ≃ (Fin n → ZMod 3) :=
    (Equiv.prodComm (Rest → ZMod 3) (Fin k → ZMod 3)).trans e
  have hconj : liftPerm σ wires =
      eSwap.permCongr (Equiv.prodCongrRight (fun _ : Rest → ZMod 3 ↦ σ)) := by
    ext x i
    rw [Equiv.permCongr_apply]
    change liftPerm σ wires x i = e (σ (x ∘ wires), fun r ↦ x r.1) i
    by_cases h : ∃ a : Fin k, wires a = i
    · obtain ⟨a, rfl⟩ := h
      have hex : ∃ b : Fin k, wires b = wires a := ⟨a, rfl⟩
      have hL := congrFun (liftPerm_comp σ wires x) a
      have hR : e (σ (x ∘ wires), fun r ↦ x r.1) (wires a) = σ (x ∘ wires) a := by
        change (if h : ∃ b : Fin k, wires b = wires a then σ (x ∘ wires) (Classical.choose h)
          else x (wires a)) = σ (x ∘ wires) a
        simp only [hex, ↓reduceDIte]
        exact congrArg (σ (x ∘ wires)) (wires.injective (Classical.choose_spec hex))
      exact hL.trans hR.symm
    · have hnot : ∀ a : Fin k, wires a ≠ i := fun a ha ↦ h ⟨a, ha⟩
      rw [liftPerm_not_mem σ wires x hnot]
      change x i = if h' : ∃ b : Fin k, wires b = i then σ (x ∘ wires) (Classical.choose h')
        else x i
      simp only [h, ↓reduceDIte]
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, ZMod.card]
  have hodd : Odd (3 ^ Fintype.card Rest) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  rw [hm, pow_succ, pow_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- `sign permX = 1` (single 3-cycle). -/
theorem sign_permX : Equiv.Perm.sign permX = 1 := by decide

/-- `sign permP12 = -1` (single transposition `|1⟩ ↔ |2⟩`). -/
theorem sign_permP12 : Equiv.Perm.sign permP12 = -1 := by decide

/-- `sign permC0X = 1` (single 3-cycle on `{0} × ZMod 3`). -/
theorem sign_permC0X : Equiv.Perm.sign permC0X = 1 := by decide

/-- `sign permCX = 1` (two disjoint 3-cycles). -/
theorem sign_permCX : Equiv.Perm.sign permCX = 1 := by decide

/-- `sign permCCX = 1` (four disjoint 3-cycles). -/
theorem sign_permCCX : Equiv.Perm.sign permCCX = 1 := by decide

/-! ### Case-1 Disproof of Literal `thm:daryrev` (`main.tex:1228`) -/

/-- Every circuit over `classicalRevGateSet = {X, C_{|0⟩} X}` denotes an even permutation matrix. -/
theorem classicalRevCircuit_eq_even_perm {n : ℕ} {C : QutritCircuit n}
    (hC : QutritCircuit.IsOver classicalRevGateSet C) :
    ∃ σ : Equiv.Perm (Fin n → ZMod 3),
      Equiv.Perm.sign σ = 1 ∧
      QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  induction C with
  | nil =>
    refine ⟨1, Equiv.Perm.sign_one, ?_⟩
    rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one]
  | cons g gs ih =>
    have hC' := QutritCircuit.isOver_iff.mp hC
    have hg : (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ classicalRevGateSet :=
      PlacedQutritGate.isOver_iff.mp (hC' g (by simp))
    have hgs : QutritCircuit.IsOver classicalRevGateSet gs :=
      QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
    obtain ⟨τ, hτ_sign, hτ_mat⟩ := ih hgs
    rw [mem_classicalRevGateSet_iff] at hg
    rcases hg with h | h
    · cases g with
      | mk ar gt w =>
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, hgt⟩ := h
        have hgt' : gt = gateX := eq_of_heq hgt
        subst hgt'
        refine ⟨liftPerm permX w * τ, ?_, ?_⟩
        · rw [map_mul, sign_liftPerm, sign_permX, hτ_sign, mul_one]
        · rw [QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, gateX_eq_permGate,
            placeQutrit_permGate, hτ_mat, permGate_mul]; rfl
    · cases g with
      | mk ar gt w =>
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, hgt⟩ := h
        have hgt' : gt = gateC0X := eq_of_heq hgt
        subst hgt'
        refine ⟨liftPerm permC0X w * τ, ?_, ?_⟩
        · rw [map_mul, sign_liftPerm, sign_permC0X, hτ_sign, mul_one]
        · rw [QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, gateC0X_eq_permGate,
            placeQutrit_permGate, hτ_mat, permGate_mul]; rfl

/-- Disproof of the literal statement of Theorem A.1 (`thm:daryrev`, `main.tex:1228`):
for any `n`, any ancilla count `a`, and any odd permutation `σ` (such as a transposition), `σ`
cannot be represented by any circuit over `{X, C_{|0⟩} X}`, even with `a` borrowed ancillae. -/
theorem thm_daryrev_counterexample {n a : ℕ} {σ : Equiv.Perm (Fin n → ZMod 3)}
    (hodd : Equiv.Perm.sign σ = -1) :
    ¬ RepresentsBorrowed classicalRevGateSet n a
      (ofTritMatrix (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) := by
  intro hrep
  obtain ⟨C, hC_over, hC_rep⟩ := representsBorrowed_iff.mp hrep
  obtain ⟨τ, hτ_sign, hτ_mat⟩ := classicalRevCircuit_eq_even_perm hC_over
  have hmat := circuitRepresentsBorrowed_iff.mp hC_rep
  rw [toTritMatrix_ofTritMatrix, placeQutrit_permGate, hτ_mat] at hmat
  have hperm : τ = liftPerm σ (Fin.castAddEmb a) := permGate_injective hmat
  rw [hperm, sign_liftPerm, hodd] at hτ_sign
  exact absurd hτ_sign (by decide)

/-- Concrete `n = 1`, `a = 0` counterexample witness to literal `thm:daryrev`: swapping `|0⟩` and
`|1⟩` is an odd permutation and cannot be represented over `{X, C_{|0⟩} X}`. -/
theorem thm_daryrev_counterexample_concrete :
    ¬ RepresentsBorrowed classicalRevGateSet 1 0
      (ofTritMatrix (permGate (Equiv.swap (fun _ : Fin 1 ↦ (0 : ZMod 3)) (fun _ ↦ 1)) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) :=
  thm_daryrev_counterexample (Equiv.Perm.sign_swap (by decide))

/-! ### Sharp Repairs of `thm:daryrev`: `A_{3^n}` and `S_{3^n}` -/

/-- Any subgroup of `Equiv.Perm α` containing all 3-cycles `swap a b * swap b c` contains every
even permutation. -/
theorem even_generated_by_three_cycles {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α))
    (h3 : ∀ a b c : α, a ≠ b → b ≠ c → a ≠ c → Equiv.swap a b * Equiv.swap b c ∈ H) :
    ∀ σ : Equiv.Perm α, Equiv.Perm.sign σ = 1 → σ ∈ H := by
  have hpair : ∀ a b c d : α, a ≠ b → c ≠ d → Equiv.swap a b * Equiv.swap c d ∈ H := by
    intro a b c d hab hcd
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd; rw [Equiv.swap_mul_self]; exact H.one_mem
      · rw [Equiv.swap_comm a b]; exact h3 b a d hab.symm hcd hbd
    · by_cases hbc : b = c
      · subst hbc
        by_cases had : a = d
        · subst had; rw [Equiv.swap_comm b a, Equiv.swap_mul_self]; exact H.one_mem
        · exact h3 a b d hab hcd had
      · by_cases hbd : b = d
        · subst hbd; rw [Equiv.swap_comm c b]; exact h3 a b c hab hcd.symm hac
        · by_cases had : a = d
          · subst had
            rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
            exact h3 b a c hab.symm hcd.symm hbc
          · have h1 : Equiv.swap a b * Equiv.swap b c ∈ H := h3 a b c hab hbc hac
            have h2 : Equiv.swap b c * Equiv.swap c d ∈ H := h3 b c d hbc hcd hbd
            have hprod : (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) =
                Equiv.swap a b * Equiv.swap c d := by
              rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]
            rw [← hprod]; exact H.mul_mem h1 h2
  have hind : ∀ σ : Equiv.Perm α,
      (Equiv.Perm.sign σ = 1 → σ ∈ H) ∧
      (∀ a b : α, a ≠ b → Equiv.Perm.sign σ = -1 → Equiv.swap a b * σ ∈ H) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      exact ⟨fun _ ↦ H.one_mem, fun _ _ _ h ↦ absurd h (by simp)⟩
    | swap_mul τ x y hxy ih =>
      constructor
      · intro hsign
        rw [map_mul, Equiv.Perm.sign_swap hxy] at hsign
        have hτ : Equiv.Perm.sign τ = -1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
          · rw [h] at hsign; exact absurd hsign (by decide)
          · exact h
        exact ih.2 x y hxy hτ
      · intro a b hab hsign
        rw [map_mul, Equiv.Perm.sign_swap hxy] at hsign
        have hτ : Equiv.Perm.sign τ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
          · exact h
          · rw [h] at hsign; exact absurd hsign (by decide)
        rw [← mul_assoc]
        exact H.mul_mem (hpair a b x y hab hxy) (ih.1 hτ)
  exact fun σ h ↦ (hind σ).1 h

/-- Subgroup of `Equiv.Perm (Fin n → ZMod 3)` generated by placed `X` and `C_{|0⟩} X` gates. -/
noncomputable def revSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ZMod 3)) :=
  Subgroup.closure
    ({ σ | ∃ w : Fin 1 ↪ Fin n, σ = liftPerm permX w } ∪
     { σ | ∃ w : Fin 2 ↪ Fin n, σ = liftPerm permC0X w })

/-- Every element of `revSubgroup n` is represented by an ancilla-free circuit over
`classicalRevGateSet = {X, C_{|0⟩} X}`. -/
theorem circuit_of_mem_revSubgroup {n : ℕ} {σ : Equiv.Perm (Fin n → ZMod 3)}
    (hσ : σ ∈ revSubgroup n) :
    ∃ C : QutritCircuit n, QutritCircuit.IsOver classicalRevGateSet C ∧
      QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  refine Subgroup.closure_induction (p := fun τ _ ↦ ∃ C : QutritCircuit n,
    QutritCircuit.IsOver classicalRevGateSet C ∧
    QutritCircuit.matrix C = (permGate τ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ))
    ?_ ?_ ?_ ?_ hσ
  · rintro τ (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · refine ⟨[⟨1, gateX, w⟩], QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_, ?_⟩
      · rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
        simp [mem_classicalRevGateSet_iff]
      · rw [QutritCircuit.matrix_singleton, PlacedQutritGate.matrix_eq, gateX_eq_permGate,
          placeQutrit_permGate]
    · refine ⟨[⟨2, gateC0X, w⟩], QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_, ?_⟩
      · rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
        simp [mem_classicalRevGateSet_iff]
      · rw [QutritCircuit.matrix_singleton, PlacedQutritGate.matrix_eq, gateC0X_eq_permGate,
          placeQutrit_permGate]
  · refine ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
    rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one]
  · rintro τ₁ τ₂ _ _ ⟨C₁, h1, hm1⟩ ⟨C₂, h2, hm2⟩
    refine ⟨C₁ ++ C₂, h1.append h2, ?_⟩
    rw [QutritCircuit.matrix_append, hm1, hm2, permGate_mul]; rfl
  · rintro τ _ ⟨C, hC, hm⟩
    have hfin : ∃ k : ℕ, τ ^ (k + 1) = 1 :=
      ⟨orderOf τ - 1, by
        have hpos : 0 < orderOf τ := orderOf_pos τ
        rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one]⟩
    obtain ⟨k, hk⟩ := hfin
    have hinv : τ⁻¹ = τ ^ k := by
      have : τ * τ ^ k = 1 := by rw [← pow_succ', hk]
      exact inv_eq_of_mul_eq_one_right this
    have hpow : ∀ m : ℕ, ∃ Cm : QutritCircuit n, QutritCircuit.IsOver classicalRevGateSet Cm ∧
        QutritCircuit.matrix Cm =
          (permGate (τ ^ m) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
      intro m
      induction m with
      | zero =>
        refine ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
        rw [QutritCircuit.matrix_nil, pow_zero, permGate_one, OneMemClass.coe_one]
      | succ m ih =>
        obtain ⟨Cm, hCm, hmCm⟩ := ih
        refine ⟨Cm ++ C, hCm.append hC, ?_⟩
        rw [QutritCircuit.matrix_append, hmCm, hm, pow_succ, permGate_mul]; rfl
    rw [hinv]; exact hpow k

/-- Lifting an element of `revSubgroup n` along `emb : Fin n ↪ Fin m` stays in `revSubgroup m`. -/
theorem liftPerm_mem_revSubgroup {n m : ℕ} {σ : Equiv.Perm (Fin n → ZMod 3)}
    (hσ : σ ∈ revSubgroup n) (emb : Fin n ↪ Fin m) :
    liftPerm σ emb ∈ revSubgroup m := by
  refine Subgroup.closure_induction (p := fun τ _ ↦ liftPerm τ emb ∈ revSubgroup m)
    ?_ ?_ ?_ ?_ hσ
  · rintro τ (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · rw [liftPerm_trans]; exact Subgroup.subset_closure (Or.inl ⟨w.trans emb, rfl⟩)
    · rw [liftPerm_trans]; exact Subgroup.subset_closure (Or.inr ⟨w.trans emb, rfl⟩)
  · rw [liftPerm_one]; exact (revSubgroup m).one_mem
  · intro τ₁ τ₂ _ _ h1 h2
    rw [liftPerm_mul]; exact (revSubgroup m).mul_mem h1 h2
  · intro τ _ h
    rw [liftPerm_inv]; exact (revSubgroup m).inv_mem h

/-- Base case `n = 2`: `revSubgroup 2` contains every even permutation on `Fin 2 → ZMod 3`. -/
private theorem mem_revSubgroup_two (σ : Equiv.Perm (Fin 2 → ZMod 3))
    (hσ : Equiv.Perm.sign σ = 1) : σ ∈ revSubgroup 2 := by
  let H := revSubgroup 2
  let x0 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permX (wire1 (0 : Fin 2))
  let x1 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permX (wire1 (1 : Fin 2))
  let c01 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permC0X (wire2 0 1 (by decide))
  let c10 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permC0X (wire2 1 0 (by decide))
  have hx0 : x0 ∈ H := Subgroup.subset_closure (Or.inl ⟨wire1 0, rfl⟩)
  have hx1 : x1 ∈ H := Subgroup.subset_closure (Or.inl ⟨wire1 1, rfl⟩)
  have hc01 : c01 ∈ H := Subgroup.subset_closure (Or.inr ⟨wire2 0 1 (by decide), rfl⟩)
  have hc10 : c10 ∈ H := Subgroup.subset_closure (Or.inr ⟨wire2 1 0 (by decide), rfl⟩)
  have hx0_eval : ∀ v : Fin 2 → ZMod 3, x0 v = ![v 0 + 1, v 1] := fun v ↦ by
    ext i; fin_cases i
    · exact congrFun (liftPerm_comp permX (wire1 (0 : Fin 2)) v) 0
    · exact liftPerm_not_mem permX (wire1 (0 : Fin 2)) v fun a ↦ by fin_cases a; decide
  have hx1_eval : ∀ v : Fin 2 → ZMod 3, x1 v = ![v 0, v 1 + 1] := fun v ↦ by
    ext i; fin_cases i
    · exact liftPerm_not_mem permX (wire1 (1 : Fin 2)) v fun a ↦ by fin_cases a; decide
    · exact congrFun (liftPerm_comp permX (wire1 (1 : Fin 2)) v) 0
  have hc01_eval : ∀ v : Fin 2 → ZMod 3,
      c01 v = ![v 0, v 1 + if v 0 = 0 then 1 else 0] := fun v ↦ by
    ext i; fin_cases i
    · exact congrFun (liftPerm_comp permC0X (wire2 (0 : Fin 2) 1 (by decide)) v) 0
    · exact congrFun (liftPerm_comp permC0X (wire2 (0 : Fin 2) 1 (by decide)) v) 1
  have hc10_eval : ∀ v : Fin 2 → ZMod 3,
      c10 v = ![v 0 + if v 1 = 0 then 1 else 0, v 1] := fun v ↦ by
    ext i; fin_cases i
    · exact congrFun (liftPerm_comp permC0X (wire2 (1 : Fin 2) 0 (by decide)) v) 1
    · exact congrFun (liftPerm_comp permC0X (wire2 (1 : Fin 2) 0 (by decide)) v) 0
  let c1_01 := x0 * c01 * x0⁻¹
  let c2_01 := x0⁻¹ * c01 * x0
  let c1_10 := x1 * c10 * x1⁻¹
  let c2_10 := x1⁻¹ * c10 * x1
  have hc1_01 : c1_01 ∈ H := H.mul_mem (H.mul_mem hx0 hc01) (H.inv_mem hx0)
  have hc2_01 : c2_01 ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hx0) hc01) hx0
  have hc1_10 : c1_10 ∈ H := H.mul_mem (H.mul_mem hx1 hc10) (H.inv_mem hx1)
  have hc2_10 : c2_10 ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hx1) hc10) hx1
  have hx0_inv : ∀ v : Fin 2 → ZMod 3, x0⁻¹ v = ![v 0 - 1, v 1] := fun v ↦
    Equiv.Perm.inv_eq_iff_eq.mpr (by rw [hx0_eval]; ext i; fin_cases i <;> simp)
  have hx1_inv : ∀ v : Fin 2 → ZMod 3, x1⁻¹ v = ![v 0, v 1 - 1] := fun v ↦
    Equiv.Perm.inv_eq_iff_eq.mpr (by rw [hx1_eval]; ext i; fin_cases i <;> simp)
  have hadd1_eq0 : ∀ a : ZMod 3, (a + 1 = 0) ↔ (a = 2) := by decide
  have hc1_01_eval : ∀ v : Fin 2 → ZMod 3,
      c1_01 v = ![v 0, v 1 + if v 0 = 1 then 1 else 0] := fun v ↦ by
    ext i
    simp only [c1_01, Equiv.Perm.mul_apply, hx0_inv, hc01_eval, hx0_eval,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · simp
    · simp only [sub_eq_zero]; rfl
  have hc2_01_eval : ∀ v : Fin 2 → ZMod 3,
      c2_01 v = ![v 0, v 1 + if v 0 = 2 then 1 else 0] := fun v ↦ by
    ext i
    simp only [c2_01, Equiv.Perm.mul_apply, hx0_inv, hc01_eval, hx0_eval,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · simp
    · simp only [hadd1_eq0]; rfl
  have hc1_10_eval : ∀ v : Fin 2 → ZMod 3,
      c1_10 v = ![v 0 + if v 1 = 1 then 1 else 0, v 1] := fun v ↦ by
    ext i
    simp only [c1_10, Equiv.Perm.mul_apply, hx1_inv, hc10_eval, hx1_eval,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · simp only [sub_eq_zero]; rfl
    · simp
  have hc2_10_eval : ∀ v : Fin 2 → ZMod 3,
      c2_10 v = ![v 0 + if v 1 = 2 then 1 else 0, v 1] := fun v ↦ by
    ext i
    simp only [c2_10, Equiv.Perm.mul_apply, hx1_inv, hc10_eval, hx1_eval,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · simp only [hadd1_eq0]; rfl
    · simp
  let p00 : Fin 2 → ZMod 3 := ![0, 0]
  let p01 : Fin 2 → ZMod 3 := ![0, 1]
  let p02 : Fin 2 → ZMod 3 := ![0, 2]
  -- Step A: 1-transitivity
  have hsub3 : ∀ a : ZMod 3, ((3 - a.val : ℕ) : ZMod 3) = -a := by decide
  have htrans1 : ∀ a : Fin 2 → ZMod 3, ∃ g ∈ H, g a = p00 := fun a ↦ by
    refine ⟨x0 ^ (3 - (a 0).val) * x1 ^ (3 - (a 1).val),
      H.mul_mem (H.pow_mem hx0 _) (H.pow_mem hx1 _), ?_⟩
    have hx0p : ∀ (m : ℕ) (v : Fin 2 → ZMod 3), (x0 ^ m) v = ![v 0 + m, v 1] := fun m ↦ by
      induction m with
      | zero => intro v; ext i; fin_cases i <;> simp
      | succ m ih =>
        intro v; rw [pow_succ', Equiv.Perm.mul_apply, ih, hx0_eval]
        ext i; fin_cases i <;> simp [Nat.cast_add]; ring
    have hx1p : ∀ (m : ℕ) (v : Fin 2 → ZMod 3), (x1 ^ m) v = ![v 0, v 1 + m] := fun m ↦ by
      induction m with
      | zero => intro v; ext i; fin_cases i <;> simp
      | succ m ih =>
        intro v; rw [pow_succ', Equiv.Perm.mul_apply, ih, hx1_eval]
        ext i; fin_cases i <;> simp [Nat.cast_add]; ring
    rw [Equiv.Perm.mul_apply, hx1p, hx0p]
    ext i; fin_cases i
    · change a 0 + ((3 - (a 0).val : ℕ) : ZMod 3) = 0
      rw [hsub3, add_neg_cancel]
    · change a 1 + ((3 - (a 1).val : ℕ) : ZMod 3) = 0
      rw [hsub3, add_neg_cancel]
  have h1_01_p00 : c1_01 p00 = p00 := by rw [hc1_01_eval]; ext i; fin_cases i <;> decide
  have h2_01_p00 : c2_01 p00 = p00 := by rw [hc2_01_eval]; ext i; fin_cases i <;> decide
  have h1_10_p00 : c1_10 p00 = p00 := by rw [hc1_10_eval]; ext i; fin_cases i <;> decide
  have h2_10_p00 : c2_10 p00 = p00 := by rw [hc2_10_eval]; ext i; fin_cases i <;> decide
  have h1_01_p01 : c1_01 p01 = p01 := by rw [hc1_01_eval]; ext i; fin_cases i <;> decide
  have h2_01_p01 : c2_01 p01 = p01 := by rw [hc2_01_eval]; ext i; fin_cases i <;> decide
  have h2_10_p01 : c2_10 p01 = p01 := by rw [hc2_10_eval]; ext i; fin_cases i <;> decide
  -- Step B: 2-transitivity fixing p00
  have htrans2 : ∀ b : Fin 2 → ZMod 3, b ≠ p00 → ∃ g ∈ H, g p00 = p00 ∧ g b = p01 := by
    intro b hb
    have hb_eq : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
    rw [hb_eq] at hb ⊢
    rcases zmod3_cases (b 0) with hx | hx | hx <;> rcases zmod3_cases (b 1) with hy | hy | hy <;>
      rw [hx, hy] at hb ⊢
    · exact absurd rfl hb
    · exact ⟨1, H.one_mem, rfl, rfl⟩
    · refine ⟨c1_10 * c1_10 * c1_01 * c1_01 * c2_10,
        H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hc1_10 hc1_10) hc1_01) hc1_01) hc2_10, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_10_p00, h1_01_p00, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc2_10_eval, hc1_01_eval, hc1_10_eval]
        ext i; fin_cases i <;> decide
    · refine ⟨c1_10 * c1_10 * c1_01, H.mul_mem (H.mul_mem hc1_10 hc1_10) hc1_01, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h1_01_p00, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc1_01_eval, hc1_10_eval]
        ext i; fin_cases i <;> decide
    · refine ⟨c1_10 * c1_10, H.mul_mem hc1_10 hc1_10, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc1_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c1_10 * c1_10 * c1_01 * c1_01,
        H.mul_mem (H.mul_mem (H.mul_mem hc1_10 hc1_10) hc1_01) hc1_01, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h1_01_p00, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc1_01_eval, hc1_10_eval]
        ext i; fin_cases i <;> decide
    · refine ⟨c1_10 * c2_01, H.mul_mem hc1_10 hc2_01, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_01_p00, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc2_01_eval, hc1_10_eval]
        ext i; fin_cases i <;> decide
    · refine ⟨c1_10, hc1_10, h1_10_p00, ?_⟩
      rw [hc1_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c1_10 * c2_01 * c2_01, H.mul_mem (H.mul_mem hc1_10 hc2_01) hc2_01, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_01_p00, h1_10_p00]
      · simp only [Equiv.Perm.mul_apply, hc2_01_eval, hc1_10_eval]
        ext i; fin_cases i <;> decide
  -- Step C: 3-transitivity fixing p00 and p01
  have htrans3 : ∀ c : Fin 2 → ZMod 3, c ≠ p00 → c ≠ p01 →
      ∃ g ∈ H, g p00 = p00 ∧ g p01 = p01 ∧ g c = p02 := by
    intro c hc0 hc1
    have hc_eq : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
    rw [hc_eq] at hc0 hc1 ⊢
    rcases zmod3_cases (c 0) with hx | hx | hx <;> rcases zmod3_cases (c 1) with hy | hy | hy <;>
      rw [hx, hy] at hc0 hc1 ⊢
    · exact absurd rfl hc0
    · exact absurd rfl hc1
    · exact ⟨1, H.one_mem, rfl, rfl, rfl⟩
    · refine ⟨c2_10 * c2_10 * c1_01 * c1_01,
        H.mul_mem (H.mul_mem (H.mul_mem hc2_10 hc2_10) hc1_01) hc1_01, ?_, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h1_01_p00, h2_10_p00]
      · simp only [Equiv.Perm.mul_apply, h1_01_p01, h2_10_p01]
      · simp only [Equiv.Perm.mul_apply, hc1_01_eval, hc2_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c2_10 * c2_10 * c1_01, H.mul_mem (H.mul_mem hc2_10 hc2_10) hc1_01, ?_, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h1_01_p00, h2_10_p00]
      · simp only [Equiv.Perm.mul_apply, h1_01_p01, h2_10_p01]
      · simp only [Equiv.Perm.mul_apply, hc1_01_eval, hc2_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c2_10 * c2_10, H.mul_mem hc2_10 hc2_10, ?_, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_10_p00]
      · simp only [Equiv.Perm.mul_apply, h2_10_p01]
      · simp only [Equiv.Perm.mul_apply, hc2_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c2_10 * c2_01 * c2_01, H.mul_mem (H.mul_mem hc2_10 hc2_01) hc2_01, ?_, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_01_p00, h2_10_p00]
      · simp only [Equiv.Perm.mul_apply, h2_01_p01, h2_10_p01]
      · simp only [Equiv.Perm.mul_apply, hc2_01_eval, hc2_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c2_10 * c2_01, H.mul_mem hc2_10 hc2_01, ?_, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, h2_01_p00, h2_10_p00]
      · simp only [Equiv.Perm.mul_apply, h2_01_p01, h2_10_p01]
      · simp only [Equiv.Perm.mul_apply, hc2_01_eval, hc2_10_eval]; ext i; fin_cases i <;> decide
    · refine ⟨c2_10, hc2_10, h2_10_p00, h2_10_p01, ?_⟩
      rw [hc2_10_eval]; ext i; fin_cases i <;> decide
  -- Step D: c01 is the 3-cycle (p00, p01, p02); conjugate to get every 3-cycle
  have hc01_cyc : c01 = Equiv.swap p00 p01 * Equiv.swap p01 p02 := by
    apply Equiv.ext; intro v
    rw [hc01_eval]
    have hv_eq : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv_eq]
    rcases zmod3_cases (v 0) with hu | hu | hu <;> rcases zmod3_cases (v 1) with hw | hw | hw <;>
      rw [hu, hw] <;> ext i <;> fin_cases i <;> decide
  refine even_generated_by_three_cycles H (fun a b c hab hbc hac ↦ ?_) σ hσ
  obtain ⟨g1, hg1, h1a⟩ := htrans1 a
  have h1b_ne : g1 b ≠ p00 := fun h ↦ hab (g1.injective (h1a.trans h.symm))
  obtain ⟨g2, hg2, h20, h2b⟩ := htrans2 (g1 b) h1b_ne
  have h21a : g2 (g1 a) = p00 := by rw [h1a, h20]
  have h21c_ne0 : g2 (g1 c) ≠ p00 := fun h ↦ hac (g1.injective (g2.injective (h21a.trans h.symm)))
  have h21c_ne1 : g2 (g1 c) ≠ p01 := fun h ↦ hbc (g1.injective (g2.injective (h2b.trans h.symm)))
  obtain ⟨g3, hg3, h30, h31, h3c⟩ := htrans3 (g2 (g1 c)) h21c_ne0 h21c_ne1
  let g := g3 * g2 * g1
  have hg : g ∈ H := H.mul_mem (H.mul_mem hg3 hg2) hg1
  have hga : g a = p00 := by simp only [g, Equiv.Perm.mul_apply, h1a, h20, h30]
  have hgb : g b = p01 := by simp only [g, Equiv.Perm.mul_apply, h2b, h31]
  have hgc : g c = p02 := by simp only [g, Equiv.Perm.mul_apply, h3c]
  have hp001 : p00 ≠ p01 := by decide
  have hp012 : p01 ≠ p02 := by decide
  have hp002 : p00 ≠ p02 := by decide
  have heq : Equiv.swap a b * Equiv.swap b c = g⁻¹ * c01 * g := by
    rw [hc01_cyc]
    apply Equiv.ext; intro x
    apply g.injective
    simp only [Equiv.Perm.mul_apply, perm_apply_inv_self]
    by_cases hxa : x = a
    · subst hxa; rw [hga]
      rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, hgb,
        Equiv.swap_apply_of_ne_of_ne hp001 hp002, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb; rw [hgb]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hgc,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp002.symm hp012.symm]
      · by_cases hxc : x = c
        · subst hxc; rw [hgc]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right, hga,
            Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have hga' : g x ≠ p00 := fun h ↦ hxa (g.injective (h.trans hga.symm))
          have hgb' : g x ≠ p01 := fun h ↦ hxb (g.injective (h.trans hgb.symm))
          have hgc' : g x ≠ p02 := fun h ↦ hxc (g.injective (h.trans hgc.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
            Equiv.swap_apply_of_ne_of_ne hgb' hgc', Equiv.swap_apply_of_ne_of_ne hga' hgb']
  rw [heq]; exact H.mul_mem (H.mul_mem (H.inv_mem hg) hc01) hg

/-- Helper: given a finite type `α` of cardinality `≥ 5`, `A_α` is 3-transitive on `α`. -/
private theorem exists_even_perm_triple {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) {a b c a' b' c' : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hac' : a' ≠ c') :
    ∃ τ : Equiv.Perm α, Equiv.Perm.sign τ = 1 ∧ τ a = a' ∧ τ b = b' ∧ τ c = c' := by
  let τ1 := Equiv.swap a a'
  have h1a : τ1 a = a' := Equiv.swap_apply_left a a'
  let b1 := τ1 b
  have hb1 : b1 ≠ a' := fun h ↦ hab (τ1.injective (h1a.trans h.symm))
  let τ2 := Equiv.swap b1 b' * τ1
  have h2a : τ2 a = a' := by
    rw [Equiv.Perm.mul_apply, h1a, Equiv.swap_apply_of_ne_of_ne hb1.symm hab']
  have h2b : τ2 b = b' := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  let c2 := τ2 c
  have hc2a : c2 ≠ a' := fun h ↦ hac (τ2.injective (h2a.trans h.symm))
  have hc2b : c2 ≠ b' := fun h ↦ hbc (τ2.injective (h2b.trans h.symm))
  let τ0 := Equiv.swap c2 c' * τ2
  have h0a : τ0 a = a' := by
    rw [Equiv.Perm.mul_apply, h2a, Equiv.swap_apply_of_ne_of_ne hc2a.symm hac']
  have h0b : τ0 b = b' := by
    rw [Equiv.Perm.mul_apply, h2b, Equiv.swap_apply_of_ne_of_ne hc2b.symm hbc']
  have h0c : τ0 c = c' := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ0) with hs | hs
  · exact ⟨τ0, hs, h0a, h0b, h0c⟩
  · let S : Finset α := {a', b', c'}
    have hScard : S.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hrem : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    have hdn : d ∉ S := (Finset.mem_sdiff.mp hd).2
    have hen : e ∉ S := (Finset.mem_sdiff.mp he).2
    have hda : d ≠ a' := fun h ↦ hdn (by simp [S, h])
    have hdb : d ≠ b' := fun h ↦ hdn (by simp [S, h])
    have hdc : d ≠ c' := fun h ↦ hdn (by simp [S, h])
    have hea : e ≠ a' := fun h ↦ hen (by simp [S, h])
    have heb : e ≠ b' := fun h ↦ hen (by simp [S, h])
    have hec : e ≠ c' := fun h ↦ hen (by simp [S, h])
    refine ⟨Equiv.swap d e * τ0, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap hde, hs]; decide
    · rw [Equiv.Perm.mul_apply, h0a, Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm]
    · rw [Equiv.Perm.mul_apply, h0b, Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm]
    · rw [Equiv.Perm.mul_apply, h0c, Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm]

/-- Inductive step `n → n + 1` (`n ≥ 2`): `revSubgroup (n + 1)` contains every even permutation. -/
private theorem mem_revSubgroup_succ {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ τ : Equiv.Perm (Fin n → ZMod 3), Equiv.Perm.sign τ = 1 → τ ∈ revSubgroup n)
    (σ : Equiv.Perm (Fin (n + 1) → ZMod 3)) (hσ : Equiv.Perm.sign σ = 1) :
    σ ∈ revSubgroup (n + 1) := by
  let H := revSubgroup (n + 1)
  let embL : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  let embR : Fin n ↪ Fin (n + 1) := Fin.succEmb n
  let pre (x : Fin (n + 1) → ZMod 3) : Fin n → ZMod 3 := x ∘ embL
  let mkP (u : Fin n → ZMod 3) (s : ZMod 3) : Fin (n + 1) → ZMod 3 :=
    fun i ↦ if h : i.1 < n then u ⟨i.1, h⟩ else s
  have hmkP_pre : ∀ u s, pre (mkP u s) = u := fun u s ↦ by
    ext j; simp only [pre, Function.comp_apply, embL, Fin.castSuccEmb_apply, mkP,
      Fin.val_castSucc, j.isLt, ↓reduceDIte]
  have hmkP_last : ∀ u s, mkP u s (Fin.last n) = s := fun u s ↦ by simp [mkP]
  have hmkP_eta : ∀ x : Fin (n + 1) → ZMod 3, mkP (pre x) (x (Fin.last n)) = x := fun x ↦ by
    ext i
    by_cases hi : i.1 < n
    · simp only [mkP, hi, ↓reduceDIte, pre, Function.comp_apply, embL, Fin.castSuccEmb_apply]
      exact congrArg x (Fin.ext rfl)
    · simp only [mkP, hi, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
  -- Construct two 3-cycles on left and right overlapping in the single point 0
  let u1 : Fin n → ZMod 3 := fun _ ↦ 0
  let u2 : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then 1 else 0
  let u3 : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 then 1 else 0
  have hu12 : u1 ≠ u2 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp only [u1, u2, ↓reduceIte] at this
    exact absurd this (by decide)
  have hu23 : u2 ≠ u3 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp only [u2, u3, ↓reduceIte] at this
    exact absurd this (by decide)
  have hu13 : u1 ≠ u3 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp only [u1, u3, ↓reduceIte] at this
    exact absurd this (by decide)
  let g1 : Equiv.Perm (Fin n → ZMod 3) := Equiv.swap u1 u2 * Equiv.swap u2 u3
  have hg1_sign : Equiv.Perm.sign g1 = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap hu12, Equiv.Perm.sign_swap hu23]; decide
  let G1 : Equiv.Perm (Fin (n + 1) → ZMod 3) := liftPerm g1 embL
  have hG1 : G1 ∈ H := liftPerm_mem_revSubgroup (ih g1 hg1_sign) embL
  let v1 : Fin n → ZMod 3 := fun _ ↦ 0
  let v2 : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 2 else if i.1 = n - 1 then 1 else 0
  let v3 : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 2 else if i.1 = n - 1 then 2 else 0
  have hv12 : v1 ≠ v2 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp only [v1, v2, ↓reduceIte] at this
    exact absurd this (by decide)
  have hv23 : v2 ≠ v3 := fun h ↦ by
    have := congrFun h ⟨n - 1, by omega⟩
    have hne0 : n - 1 ≠ 0 := by omega
    simp only [v2, v3, hne0, ↓reduceIte] at this
    exact absurd this (by decide)
  have hv13 : v1 ≠ v3 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp only [v1, v3, ↓reduceIte] at this
    exact absurd this (by decide)
  let g2 : Equiv.Perm (Fin n → ZMod 3) := Equiv.swap v1 v2 * Equiv.swap v2 v3
  have hg2_sign : Equiv.Perm.sign g2 = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap hv12, Equiv.Perm.sign_swap hv23]; decide
  let G2 : Equiv.Perm (Fin (n + 1) → ZMod 3) := liftPerm g2 embR
  have hG2 : G2 ∈ H := liftPerm_mem_revSubgroup (ih g2 hg2_sign) embR
  let p0 : Fin (n + 1) → ZMod 3 := fun _ ↦ 0
  let p1 : Fin (n + 1) → ZMod 3 := G1 p0
  let p2 : Fin (n + 1) → ZMod 3 := G2 p0
  have hp0_pre : pre p0 = u1 := rfl
  have hp0_R : p0 ∘ embR = v1 := rfl
  have hp1_pre : pre p1 = u2 := by
    change liftPerm g1 embL p0 ∘ embL = u2
    rw [liftPerm_comp]
    change g1 (pre p0) = u2
    rw [hp0_pre]
    simp [g1, Equiv.swap_apply_of_ne_of_ne hu12 hu13]
  have hp1_last : p1 (Fin.last n) = 0 :=
    liftPerm_not_mem g1 embL p0 fun a ha ↦ by
      have := congrArg Fin.val ha; simp [embL] at this; omega
  have hp2_R : p2 ∘ embR = v2 := by
    change liftPerm g2 embR p0 ∘ embR = v2
    rw [liftPerm_comp, hp0_R]
    simp [g2, Equiv.swap_apply_of_ne_of_ne hv12 hv13]
  have hp2_zero : p2 ⟨0, by omega⟩ = 0 :=
    liftPerm_not_mem g2 embR p0 fun a ha ↦ by
      have := congrArg Fin.val ha; simp [embR] at this
  have hp2_last : p2 (Fin.last n) = 1 := by
    have h := congrFun hp2_R ⟨n - 1, by omega⟩
    have hidx : embR ⟨n - 1, by omega⟩ = Fin.last n := Fin.ext (by simp [embR]; omega)
    rw [Function.comp_apply, hidx] at h
    have hne0 : n - 1 ≠ 0 := by omega
    simpa [v2, hne0] using h
  -- Supports of G1 and G2 intersect ONLY at p0
  have hG1_supp : ∀ x, G1 x ≠ x → pre x = u1 ∨ pre x = u2 ∨ pre x = u3 := by
    intro x hx
    by_contra hall; push Not at hall
    apply hx; ext i
    by_cases hi : ∃ a : Fin n, embL a = i
    · obtain ⟨a, rfl⟩ := hi
      have h1 := congrFun (liftPerm_comp g1 embL x) a
      have hfix : g1 (pre x) = pre x := by
        simp only [g1, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hall.2.1 hall.2.2,
          Equiv.swap_apply_of_ne_of_ne hall.1 hall.2.1]
      exact h1.trans (congrFun hfix a)
    · push Not at hi; exact liftPerm_not_mem g1 embL x hi
  have hG2_supp : ∀ x, G2 x ≠ x → x ∘ embR = v1 ∨ x ∘ embR = v2 ∨ x ∘ embR = v3 := by
    intro x hx
    by_contra hall; push Not at hall
    apply hx; ext i
    by_cases hi : ∃ a : Fin n, embR a = i
    · obtain ⟨a, rfl⟩ := hi
      have h1 := congrFun (liftPerm_comp g2 embR x) a
      have hfix : g2 (x ∘ embR) = x ∘ embR := by
        simp only [g2, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hall.2.1 hall.2.2,
          Equiv.swap_apply_of_ne_of_ne hall.1 hall.2.1]
      exact h1.trans (congrFun hfix a)
    · push Not at hi; exact liftPerm_not_mem g2 embR x hi
  have hidxL1 : embL ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
  have hidxR0 : embR ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [embR])
  have hinter : ∀ x, G1 x ≠ x → G2 x ≠ x → x = p0 := by
    intro x h1 h2
    have hs1 := hG1_supp x h1
    have hs2 := hG2_supp x h2
    have hx1_L : x ⟨1, by omega⟩ = 0 ∨ x ⟨1, by omega⟩ = 1 := by
      rcases hs1 with h | h | h
      · left; have := congrFun h ⟨1, by omega⟩
        simp only [pre, Function.comp_apply, hidxL1, u1] at this; exact this
      · right; have := congrFun h ⟨1, by omega⟩
        simp only [pre, Function.comp_apply, hidxL1, u2] at this; simpa using this
      · right; have := congrFun h ⟨1, by omega⟩
        simp only [pre, Function.comp_apply, hidxL1, u3] at this; simpa using this
    have hx1_R : x ⟨1, by omega⟩ = 0 ∨ x ⟨1, by omega⟩ = 2 := by
      rcases hs2 with h | h | h
      · left; have := congrFun h ⟨0, by omega⟩
        simp only [Function.comp_apply, hidxR0, v1] at this; exact this
      · right; have := congrFun h ⟨0, by omega⟩
        simp only [Function.comp_apply, hidxR0, v2] at this; simpa using this
      · right; have := congrFun h ⟨0, by omega⟩
        simp only [Function.comp_apply, hidxR0, v3] at this; simpa using this
    have hx1_0 : x ⟨1, by omega⟩ = 0 := by
      rcases hx1_L with hL | hL <;> rcases hx1_R with hR | hR
      · exact hL
      · exact hL
      · exact hR
      · rw [hL] at hR; exact absurd hR (by decide)
    have hpre0 : pre x = u1 := by
      rcases hs1 with h | h | h
      · exact h
      · exfalso; have := congrFun h ⟨1, by omega⟩
        simp only [pre, Function.comp_apply, hidxL1, u2] at this
        rw [hx1_0] at this; simp at this
      · exfalso; have := congrFun h ⟨1, by omega⟩
        simp only [pre, Function.comp_apply, hidxL1, u3] at this
        rw [hx1_0] at this; simp at this
    have hR0 : x ∘ embR = v1 := by
      rcases hs2 with h | h | h
      · exact h
      · exfalso; have := congrFun h ⟨0, by omega⟩
        simp only [Function.comp_apply, hidxR0, v2] at this
        rw [hx1_0] at this; exact absurd (by simpa using this : (0 : ZMod 3) = 2) (by decide)
      · exfalso; have := congrFun h ⟨0, by omega⟩
        simp only [Function.comp_apply, hidxR0, v3] at this
        rw [hx1_0] at this; exact absurd (by simpa using this : (0 : ZMod 3) = 2) (by decide)
    ext i
    by_cases hi : i.1 < n
    · have := congrFun hpre0 ⟨i.1, hi⟩
      have hi' : embL ⟨i.1, hi⟩ = i := Fin.ext rfl
      simp only [pre, Function.comp_apply, hi', u1] at this; exact this
    · have hi' : i = embR ⟨n - 1, by omega⟩ := Fin.ext (by simp [embR]; omega)
      rw [hi']; simpa [v1, p0] using congrFun hR0 ⟨n - 1, by omega⟩
  -- Hence commutator c0 = swap p0 p1 * swap p1 p2
  have hG1_p0_ne : G1 p0 ≠ p0 := fun h ↦ by
    have : u2 = u1 := by rw [← hp1_pre, ← hp0_pre, show p1 = p0 from h]
    exact hu12 this.symm
  have hG2_p0_ne : G2 p0 ≠ p0 := fun h ↦ by
    have : v2 = v1 := by rw [← hp2_R, ← hp0_R, show p2 = p0 from h]
    exact hv12 this.symm
  have hG1_inv_p0_ne : G1⁻¹ p0 ≠ p0 := fun h ↦
    hG1_p0_ne (by conv_lhs => rw [← h]; rw [perm_apply_inv_self])
  have hG2_inv_p0_ne : G2⁻¹ p0 ≠ p0 := fun h ↦
    hG2_p0_ne (by conv_lhs => rw [← h]; rw [perm_apply_inv_self])
  have hG1_fix_G2 : ∀ y, G2 y ≠ y → y ≠ p0 → G1 y = y := fun y h2 hne ↦ by
    by_contra h1; exact hne (hinter y h1 h2)
  have hG2_fix_G1 : ∀ y, G1 y ≠ y → y ≠ p0 → G2 y = y := fun y h1 hne ↦ by
    by_contra h2; exact hne (hinter y h1 h2)
  have hG1_inv_fix : ∀ y, G1 y = y → G1⁻¹ y = y := fun y h ↦
    Equiv.Perm.inv_eq_iff_eq.mpr h.symm
  have hG2_inv_fix : ∀ y, G2 y = y → G2⁻¹ y = y := fun y h ↦
    Equiv.Perm.inv_eq_iff_eq.mpr h.symm
  have hp01 : p0 ≠ p1 := hG1_p0_ne.symm
  have hp02 : p0 ≠ p2 := hG2_p0_ne.symm
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun f : Fin (n + 1) → ZMod 3 ↦ f (Fin.last n)) h
    rw [hp1_last, hp2_last] at this; exact absurd this (by decide)
  let c0 : Equiv.Perm (Fin (n + 1) → ZMod 3) := G1 * G2 * G1⁻¹ * G2⁻¹
  have hc0_mem : c0 ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem hG1 hG2) (H.inv_mem hG1)) (H.inv_mem hG2)
  have hc0_eq : c0 = Equiv.swap p0 p1 * Equiv.swap p1 p2 := by
    apply Equiv.ext; intro x
    simp only [c0, Equiv.Perm.mul_apply]
    by_cases hx0 : x = p0
    · subst hx0
      have hG2i_supp : G2 (G2⁻¹ p0) ≠ G2⁻¹ p0 := by
        rw [perm_apply_inv_self]; exact hG2_inv_p0_ne.symm
      have h1fix : G1⁻¹ (G2⁻¹ p0) = G2⁻¹ p0 :=
        hG1_inv_fix _ (hG1_fix_G2 _ hG2i_supp hG2_inv_p0_ne)
      rw [h1fix, perm_apply_inv_self]
      rw [Equiv.swap_apply_of_ne_of_ne hp01 hp02, Equiv.swap_apply_left]
    · by_cases hx1 : x = p1
      · subst hx1
        have hG1_p1 : G1 p1 ≠ p1 := fun h ↦ hp01 (G1.injective h.symm)
        have h2fix : G2⁻¹ p1 = p1 := hG2_inv_fix _ (hG2_fix_G1 p1 hG1_p1 hp01.symm)
        have h1fix_p2 : G1 p2 = p2 :=
          hG1_fix_G2 p2 (fun h ↦ hp02 (G2.injective h.symm)) hp02.symm
        rw [h2fix, show G1⁻¹ p1 = p0 from perm_inv_apply_self G1 p0,
          show G2 p0 = p2 from rfl, h1fix_p2]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm]
      · by_cases hx2 : x = p2
        · subst hx2
          have hG1i_supp : G1 (G1⁻¹ p0) ≠ G1⁻¹ p0 := by
            rw [perm_apply_inv_self]; exact hG1_inv_p0_ne.symm
          have h2fix : G2 (G1⁻¹ p0) = G1⁻¹ p0 := hG2_fix_G1 _ hG1i_supp hG1_inv_p0_ne
          rw [show G2⁻¹ p2 = p0 from perm_inv_apply_self G2 p0, h2fix,
            perm_apply_inv_self]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
          by_cases h2 : G2 x = x
          · rw [hG2_inv_fix x h2]
            by_cases h1 : G1 x = x
            · rw [hG1_inv_fix x h1, h2, h1]
            · have hG1ix_ne0 : G1⁻¹ x ≠ p0 := fun h ↦
                hx1 (by change x = G1 p0; rw [← h, perm_apply_inv_self])
              have hG1ix_supp : G1 (G1⁻¹ x) ≠ G1⁻¹ x := by
                rw [perm_apply_inv_self]
                exact fun h ↦ h1 (by conv_lhs => rw [h]; rw [perm_apply_inv_self])
              rw [hG2_fix_G1 _ hG1ix_supp hG1ix_ne0, perm_apply_inv_self]
          · have hG2ix_ne0 : G2⁻¹ x ≠ p0 := fun h ↦
              hx2 (by change x = G2 p0; rw [← h, perm_apply_inv_self])
            have hG2ix_supp : G2 (G2⁻¹ x) ≠ G2⁻¹ x := by
              rw [perm_apply_inv_self]
              exact fun h ↦ h2 (by conv_lhs => rw [h]; rw [perm_apply_inv_self])
            rw [hG1_inv_fix _ (hG1_fix_G2 _ hG2ix_supp hG2ix_ne0), perm_apply_inv_self,
              hG1_fix_G2 x h2 hx0]
  -- Conjugate c0 by A_{3^n} on prefix and X on wire n to get all Type-(2,1) 3-cycles
  have hpre_p2_ne0 : pre p2 ≠ u1 := fun h ↦ by
    have h1 := congrFun h ⟨1, by omega⟩
    have h2 := congrFun hp2_R ⟨0, by omega⟩
    simp only [pre, Function.comp_apply, hidxL1, u1] at h1
    simp only [Function.comp_apply, hidxR0, v2] at h2
    rw [h1] at h2; exact absurd (by simpa using h2 : (0 : ZMod 3) = 2) (by decide)
  have hpre_p2_ne1 : pre p2 ≠ u2 := fun h ↦ by
    have h1 := congrFun h ⟨0, by omega⟩
    have hidx0 : embL ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
    simp only [pre, Function.comp_apply, hidx0, u2] at h1
    rw [hp2_zero] at h1; simp at h1
  have hcard_n : 5 ≤ Fintype.card (Fin n → ZMod 3) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc 5 ≤ 3 ^ 2 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hxn_mem : liftPerm permX (wire1 (Fin.last n)) ∈ H :=
    Subgroup.subset_closure (Or.inl ⟨wire1 (Fin.last n), rfl⟩)
  have htype21 : ∀ (a b c : Fin n → ZMod 3) (s : ZMod 3),
      a ≠ b → b ≠ c → a ≠ c →
      Equiv.swap (mkP a s) (mkP b s) * Equiv.swap (mkP b s) (mkP c (s + 1)) ∈ H := by
    intro a b c s hab hbc hac
    obtain ⟨τ, hτ_sign, hτa, hτb, hτc⟩ := exists_even_perm_triple hcard_n
      hu12 hpre_p2_ne1.symm hpre_p2_ne0.symm hab hbc hac
    let Lτ : Equiv.Perm (Fin (n + 1) → ZMod 3) := liftPerm τ embL
    have hLτ_mem : Lτ ∈ H := liftPerm_mem_revSubgroup (ih τ hτ_sign) embL
    let Xs : Equiv.Perm (Fin (n + 1) → ZMod 3) := liftPerm permX (wire1 (Fin.last n)) ^ s.val
    have hXs_mem : Xs ∈ H := H.pow_mem hxn_mem s.val
    let g := Xs * Lτ
    have hg_mem : g ∈ H := H.mul_mem hXs_mem hLτ_mem
    have hXs_eval : ∀ (m : ℕ) (u : Fin n → ZMod 3) (t : ZMod 3),
        (liftPerm permX (wire1 (Fin.last n)) ^ m) (mkP u t) = mkP u (t + m) := fun m ↦ by
      induction m with
      | zero => intro u t; simp
      | succ m ihm =>
        intro u t
        rw [pow_succ', Equiv.Perm.mul_apply, ihm]
        ext i
        by_cases hi : i.1 < n
        · have hne : ∀ a : Fin 1, wire1 (Fin.last n) a ≠ i := fun _ h ↦ by
            have hv : (Fin.last n).1 = i.1 := congrArg Fin.val h
            rw [Fin.val_last] at hv; omega
          rw [liftPerm_not_mem _ _ _ hne]; simp [mkP, hi]
        · have hi' : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hi'
          have h1 := congrFun (liftPerm_comp permX (wire1 (Fin.last n)) (mkP u (t + m))) 0
          change (liftPerm permX (wire1 (Fin.last n)) (mkP u (t + m))) (Fin.last n) =
            mkP u (t + m) (Fin.last n) + 1 at h1
          rw [h1, hmkP_last, hmkP_last, Nat.cast_add, Nat.cast_one, add_assoc]
    have hLτ_eval : ∀ (u : Fin n → ZMod 3) (t : ZMod 3), Lτ (mkP u t) = mkP (τ u) t := fun u t ↦ by
      ext i
      by_cases hi : i.1 < n
      · have h1 := congrFun (liftPerm_comp τ embL (mkP u t)) ⟨i.1, hi⟩
        have hidx : embL ⟨i.1, hi⟩ = i := Fin.ext rfl
        rw [Function.comp_apply, hidx] at h1
        change liftPerm τ embL (mkP u t) i = _
        rw [h1]; change τ (pre (mkP u t)) ⟨i.1, hi⟩ = _; rw [hmkP_pre]; simp [mkP, hi]
      · have hi' : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi'
        rw [liftPerm_not_mem _ _ _
          (fun a ha ↦ by have := congrArg Fin.val ha; simp [embL] at this; omega)]
        simp [mkP]
    have hg0 : g p0 = mkP a s := by
      have hp0_eq : p0 = mkP u1 0 := by rw [← hp0_pre]; exact (hmkP_eta p0).symm
      rw [hp0_eq]; simp only [g, Equiv.Perm.mul_apply, hLτ_eval, hτa, hXs_eval, Xs,
        ZMod.natCast_zmod_val, zero_add]
    have hg1 : g p1 = mkP b s := by
      have hp1_eq : p1 = mkP u2 0 := by rw [← hp1_pre, ← hp1_last]; exact (hmkP_eta p1).symm
      rw [hp1_eq]; simp only [g, Equiv.Perm.mul_apply, hLτ_eval, hτb, hXs_eval, Xs,
        ZMod.natCast_zmod_val, zero_add]
    have hg2 : g p2 = mkP c (s + 1) := by
      have hp2_eq : p2 = mkP (pre p2) 1 := by rw [← hp2_last]; exact (hmkP_eta p2).symm
      rw [hp2_eq]; simp only [g, Equiv.Perm.mul_apply, hLτ_eval, hτc, hXs_eval, Xs,
        ZMod.natCast_zmod_val, add_comm (1 : ZMod 3)]
    have hconj : Equiv.swap (mkP a s) (mkP b s) * Equiv.swap (mkP b s) (mkP c (s + 1)) =
        g * c0 * g⁻¹ := by
      rw [hc0_eq]
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.mul_apply]
      have hba : mkP b s ≠ mkP a s := fun h ↦ hab.symm (by rw [← hmkP_pre b s, h, hmkP_pre])
      have hcb : mkP c (s + 1) ≠ mkP b s := fun h ↦
        hbc.symm (by rw [← hmkP_pre c (s + 1), h, hmkP_pre])
      have hca : mkP c (s + 1) ≠ mkP a s := fun h ↦
        hac.symm (by rw [← hmkP_pre c (s + 1), h, hmkP_pre])
      by_cases hxa : x = mkP a s
      · subst hxa
        have hga : g⁻¹ (mkP a s) = p0 := by rw [← hg0, perm_inv_apply_self]
        rw [hga, Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hp01 hp02, Equiv.swap_apply_left, hg1]
      · by_cases hxb : x = mkP b s
        · subst hxb
          have hgb : g⁻¹ (mkP b s) = p1 := by rw [← hg1, perm_inv_apply_self]
          rw [hgb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hcb,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm, hg2]
        · by_cases hxc : x = mkP c (s + 1)
          · subst hxc
            have hgc : g⁻¹ (mkP c (s + 1)) = p2 := by rw [← hg2, perm_inv_apply_self]
            rw [hgc, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_right, hg0]
          · have h0 : g⁻¹ x ≠ p0 := fun h ↦ hxa (by rw [← hg0, ← h, perm_apply_inv_self])
            have h1 : g⁻¹ x ≠ p1 := fun h ↦ hxb (by rw [← hg1, ← h, perm_apply_inv_self])
            have h2 : g⁻¹ x ≠ p2 := fun h ↦ hxc (by rw [← hg2, ← h, perm_apply_inv_self])
            rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h0 h1,
              perm_apply_inv_self]
    rw [hconj]; exact H.mul_mem (H.mul_mem hg_mem hc0_mem) (H.inv_mem hg_mem)
  -- Pick a prefix avoiding up to 4 forbidden prefixes (since 3^n ≥ 9 ≥ 5)
  have hpick_pre : ∀ (S : Finset (Fin n → ZMod 3)), S.card ≤ 4 →
      ∃ w : Fin n → ZMod 3, w ∉ S := fun S hS ↦ by
    have hlt : S.card < (Finset.univ : Finset (Fin n → ZMod 3)).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w, hw⟩
  have hcard4 : ∀ (a b c d : Fin n → ZMod 3), ({a, b, c, d} : Finset _).card ≤ 4 := fun a b c d ↦ by
    have := Finset.card_insert_le a {b, c, d}
    have := Finset.card_insert_le b {c, d}
    have := Finset.card_insert_le c {d}; simp at *; omega
  -- Single hop: move (u, s) → (w, s + 1) fixing y, z whenever u ≠ w
  have hhop : ∀ (u w : Fin n → ZMod 3) (s : ZMod 3) (y z : Fin (n + 1) → ZMod 3),
      mkP u s ≠ y → mkP u s ≠ z → mkP w (s + 1) ≠ y → mkP w (s + 1) ≠ z → u ≠ w →
      ∃ g ∈ H, g (mkP u s) = mkP w (s + 1) ∧ g y = y ∧ g z = z := by
    intro u w s y z huy huz hwy hwz huw
    obtain ⟨v, hv⟩ := hpick_pre {u, w, pre y, pre z} (hcard4 u w (pre y) (pre z))
    have hvu : v ≠ u := fun h ↦ hv (by simp [h])
    have hvw : v ≠ w := fun h ↦ hv (by simp [h])
    have hvy : v ≠ pre y := fun h ↦ hv (by simp [h])
    have hvz : v ≠ pre z := fun h ↦ hv (by simp [h])
    have hvy' : mkP v s ≠ y := fun h ↦ hvy (by rw [← hmkP_pre v s, h])
    have hvz' : mkP v s ≠ z := fun h ↦ hvz (by rw [← hmkP_pre v s, h])
    let T := Equiv.swap (mkP u s) (mkP v s) * Equiv.swap (mkP v s) (mkP w (s + 1))
    have hT : T ∈ H := htype21 u v w s hvu.symm hvw huw
    refine ⟨T⁻¹, H.inv_mem hT, ?_, ?_, ?_⟩
    · apply T.injective; rw [perm_apply_inv_self]
      simp [T]
    · apply T.injective; rw [perm_apply_inv_self]
      simp [T, Equiv.swap_apply_of_ne_of_ne hvy'.symm hwy.symm,
        Equiv.swap_apply_of_ne_of_ne huy.symm hvy'.symm]
    · apply T.injective; rw [perm_apply_inv_self]
      simp [T, Equiv.swap_apply_of_ne_of_ne hvz'.symm hwz.symm,
        Equiv.swap_apply_of_ne_of_ne huz.symm hvz'.symm]
  -- Move any x ∉ {y, z} to any x' ∉ {y, z} while fixing y, z
  have hmove1 : ∀ (x x' y z : Fin (n + 1) → ZMod 3),
      x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
      ∃ g ∈ H, g x = x' ∧ g y = y ∧ g z = z := by
    intro x x' y z hxy hxz hx'y hx'z
    rw [← hmkP_eta x] at hxy hxz ⊢
    rw [← hmkP_eta x'] at hx'y hx'z ⊢
    generalize pre x = u at hxy hxz ⊢; generalize x (Fin.last n) = s at hxy hxz ⊢
    generalize pre x' = u' at hx'y hx'z ⊢; generalize x' (Fin.last n) = s' at hx'y hx'z ⊢
    have hstep_safe : ∀ (w : Fin n → ZMod 3) (t : ZMod 3),
        mkP w t ≠ y → mkP w t ≠ z →
        ∃ w' : Fin n → ZMod 3, w' ≠ u' ∧ w' ≠ pre y ∧ w' ≠ pre z ∧
          ∃ g ∈ H, g (mkP w t) = mkP w' (t + 1) ∧ g y = y ∧ g z = z := fun w t hwy hwz ↦ by
      obtain ⟨w', hw'⟩ := hpick_pre {w, u', pre y, pre z} (hcard4 w u' (pre y) (pre z))
      have hw'w : w' ≠ w := fun h ↦ hw' (by simp [h])
      have hw'u' : w' ≠ u' := fun h ↦ hw' (by simp [h])
      have hw'y : w' ≠ pre y := fun h ↦ hw' (by simp [h])
      have hw'z : w' ≠ pre z := fun h ↦ hw' (by simp [h])
      have hmy : mkP w' (t + 1) ≠ y := fun h ↦ hw'y (by rw [← hmkP_pre w' (t + 1), h])
      have hmz : mkP w' (t + 1) ≠ z := fun h ↦ hw'z (by rw [← hmkP_pre w' (t + 1), h])
      obtain ⟨g, hg, h1, h2, h3⟩ := hhop w w' t y z hwy hwz hmy hmz hw'w.symm
      exact ⟨w', hw'u', hw'y, hw'z, g, hg, h1, h2, h3⟩
    obtain ⟨w1, hw1u', hw1y, hw1z, g1, hg1, h1x, h1y, h1z⟩ := hstep_safe u s hxy hxz
    have hm1y : mkP w1 (s + 1) ≠ y := fun h ↦ hw1y (by rw [← hmkP_pre w1 (s + 1), h])
    have hm1z : mkP w1 (s + 1) ≠ z := fun h ↦ hw1z (by rw [← hmkP_pre w1 (s + 1), h])
    have hdiff : ∀ a b : ZMod 3, a + 1 = b + 2 ∨ a + 2 = b + 2 ∨ a = b + 2 := by decide
    have hfin : (s' + 2) + 1 = s' := by
      rw [add_assoc, show (2 + 1 : ZMod 3) = 0 by decide, add_zero]
    rcases hdiff s s' with hd | hd | hd
    · rw [hd] at h1x hm1y hm1z
      obtain ⟨gf, hgf, hfx, hfy, hfz⟩ := hhop w1 u' (s' + 2) y z hm1y hm1z
        (by rw [hfin]; exact hx'y) (by rw [hfin]; exact hx'z) hw1u'
      rw [hfin] at hfx
      exact ⟨gf * g1, H.mul_mem hgf hg1, by simp [h1x, hfx], by simp [h1y, hfy], by simp [h1z, hfz]⟩
    · obtain ⟨w2, hw2u', hw2y, hw2z, g2, hg2, h2x, h2y, h2z⟩ := hstep_safe w1 (s + 1) hm1y hm1z
      have hs2 : s + 1 + 1 = s' + 2 := by rw [add_assoc, show (1 + 1 : ZMod 3) = 2 by decide, hd]
      rw [hs2] at h2x
      have hm2y : mkP w2 (s' + 2) ≠ y := fun h ↦ hw2y (by rw [← hmkP_pre w2 (s' + 2), h])
      have hm2z : mkP w2 (s' + 2) ≠ z := fun h ↦ hw2z (by rw [← hmkP_pre w2 (s' + 2), h])
      obtain ⟨gf, hgf, hfx, hfy, hfz⟩ := hhop w2 u' (s' + 2) y z hm2y hm2z
        (by rw [hfin]; exact hx'y) (by rw [hfin]; exact hx'z) hw2u'
      rw [hfin] at hfx
      exact ⟨gf * g2 * g1, H.mul_mem (H.mul_mem hgf hg2) hg1,
        by simp [h1x, h2x, hfx], by simp [h1y, h2y, hfy], by simp [h1z, h2z, hfz]⟩
    · obtain ⟨w2, _, hw2y, hw2z, g2, hg2, h2x, h2y, h2z⟩ := hstep_safe w1 (s + 1) hm1y hm1z
      have hm2y : mkP w2 (s + 1 + 1) ≠ y := fun h ↦ hw2y (by rw [← hmkP_pre w2 _, h])
      have hm2z : mkP w2 (s + 1 + 1) ≠ z := fun h ↦ hw2z (by rw [← hmkP_pre w2 _, h])
      obtain ⟨w3, hw3u', hw3y, hw3z, g3, hg3, h3x, h3y, h3z⟩ :=
        hstep_safe w2 (s + 1 + 1) hm2y hm2z
      have hs3 : s + 1 + 1 + 1 = s' + 2 := by
        rw [add_assoc, add_assoc, show (1 + (1 + 1) : ZMod 3) = 0 by decide, add_zero, hd]
      rw [hs3] at h3x
      have hm3y : mkP w3 (s' + 2) ≠ y := fun h ↦ hw3y (by rw [← hmkP_pre w3 (s' + 2), h])
      have hm3z : mkP w3 (s' + 2) ≠ z := fun h ↦ hw3z (by rw [← hmkP_pre w3 (s' + 2), h])
      obtain ⟨gf, hgf, hfx, hfy, hfz⟩ := hhop w3 u' (s' + 2) y z hm3y hm3z
        (by rw [hfin]; exact hx'y) (by rw [hfin]; exact hx'z) hw3u'
      rw [hfin] at hfx
      exact ⟨gf * g3 * g2 * g1, H.mul_mem (H.mul_mem (H.mul_mem hgf hg3) hg2) hg1,
        by simp [h1x, h2x, h3x, hfx], by simp [h1y, h2y, h3y, hfy], by simp [h1z, h2z, h3z, hfz]⟩
  -- Hence H is 3-transitive on Fin (n+1) → ZMod 3, so conjugating c0 yields ALL 3-cycles
  have hpick_full : ∀ (S : Finset (Fin (n + 1) → ZMod 3)), S.card ≤ 8 →
      ∃ d : Fin (n + 1) → ZMod 3, d ∉ S := fun S hS ↦ by
    have hcard_full : 9 ≤ Fintype.card (Fin (n + 1) → ZMod 3) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc 9 ≤ 3 ^ 3 := by decide
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : S.card < (Finset.univ : Finset (Fin (n + 1) → ZMod 3)).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨d, hd⟩
  refine even_generated_by_three_cycles H (fun a b c hab hbc hac ↦ ?_) σ hσ
  let S0 : Finset (Fin (n + 1) → ZMod 3) := {a, b, c, p0, p1, p2}
  have hS0 : S0.card ≤ 6 := by
    have := Finset.card_insert_le a {b, c, p0, p1, p2}
    have := Finset.card_insert_le b {c, p0, p1, p2}
    have := Finset.card_insert_le c {p0, p1, p2}
    have := Finset.card_insert_le p0 {p1, p2}
    have := Finset.card_insert_le p1 {p2}; simp [S0] at *; omega
  obtain ⟨d0, hd0⟩ := hpick_full S0 (by omega)
  obtain ⟨d1, hd1⟩ := hpick_full (insert d0 S0) (le_trans (Finset.card_insert_le _ _) (by omega))
  obtain ⟨d2, hd2⟩ := hpick_full (insert d1 (insert d0 S0))
    (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by omega))))
  have hd0b : d0 ≠ b := fun h ↦ hd0 (by simp [S0, h])
  have hd0c : d0 ≠ c := fun h ↦ hd0 (by simp [S0, h])
  have hd1d0 : d1 ≠ d0 := fun h ↦ hd1 (by simp [h])
  have hd1c : d1 ≠ c := fun h ↦ hd1 (by simp [S0, h])
  have hd2d0 : d2 ≠ d0 := fun h ↦ hd2 (by simp [h])
  have hd2d1 : d2 ≠ d1 := fun h ↦ hd2 (by simp [h])
  have hp0d1 : p0 ≠ d1 := fun h ↦ hd1 (by simp [S0, h])
  have hp0d2 : p0 ≠ d2 := fun h ↦ hd2 (by simp [S0, h])
  have hp1d2 : p1 ≠ d2 := fun h ↦ hd2 (by simp [S0, h])
  obtain ⟨m1, hm1, m1a, m1b, m1c⟩ := hmove1 a d0 b c hab hac hd0b hd0c
  obtain ⟨m2, hm2, m2b, m2d0, m2c⟩ := hmove1 b d1 d0 c hd0b.symm hbc hd1d0 hd1c
  obtain ⟨m3, hm3, m3c, m3d0, m3d1⟩ := hmove1 c d2 d0 d1 hd0c.symm hd1c.symm hd2d0 hd2d1
  obtain ⟨m4, hm4, m4d0, m4d1, m4d2⟩ := hmove1 d0 p0 d1 d2 hd1d0.symm hd2d0.symm hp0d1 hp0d2
  obtain ⟨m5, hm5, m5d1, m5p0, m5d2⟩ := hmove1 d1 p1 p0 d2 hp0d1.symm hd2d1.symm hp01.symm hp1d2
  obtain ⟨m6, hm6, m6d2, m6p0, m6p1⟩ := hmove1 d2 p2 p0 p1 hp0d2.symm hp1d2.symm hp02.symm hp12.symm
  let g := m6 * m5 * m4 * m3 * m2 * m1
  have hg : g ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hm6 hm5) hm4) hm3) hm2) hm1
  have hga : g a = p0 := by simp [g, m1a, m2d0, m3d0, m4d0, m5p0, m6p0]
  have hgb : g b = p1 := by simp [g, m1b, m2b, m3d1, m4d1, m5d1, m6p1]
  have hgc : g c = p2 := by simp [g, m1c, m2c, m3c, m4d2, m5d2, m6d2]
  have heq : Equiv.swap a b * Equiv.swap b c = g⁻¹ * c0 * g := by
    rw [hc0_eq]
    apply Equiv.ext; intro x
    apply g.injective
    simp only [Equiv.Perm.mul_apply, perm_apply_inv_self]
    by_cases hxa : x = a
    · subst hxa; rw [hga]
      simp [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hp01 hp02, hgb]
    · by_cases hxb : x = b
      · subst hxb; rw [hgb]
        simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm, hgc]
      · by_cases hxc : x = c
        · subst hxc; rw [hgc]; simp [hga]
        · have hga' : g x ≠ p0 := fun h ↦ hxa (g.injective (h.trans hga.symm))
          have hgb' : g x ≠ p1 := fun h ↦ hxb (g.injective (h.trans hgb.symm))
          have hgc' : g x ≠ p2 := fun h ↦ hxc (g.injective (h.trans hgc.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
            Equiv.swap_apply_of_ne_of_ne hgb' hgc', Equiv.swap_apply_of_ne_of_ne hga' hgb']
  rw [heq]; exact H.mul_mem (H.mul_mem (H.inv_mem hg) hc0_mem) hg

/-- Sharp repair of Theorem A.1 (`thm:daryrev`): for every `n : ℕ`, every even permutation
`σ ∈ A_{3^n}` can be represented by an ancilla-free circuit over
`classicalRevGateSet = {X, C_{|0⟩} X}`. -/
theorem thm_daryrev_even {n : ℕ} (σ : Equiv.Perm (Fin n → ZMod 3))
    (hσ : Equiv.Perm.sign σ = 1) :
    RepresentsBorrowed classicalRevGateSet n 0
      (ofTritMatrix (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) := by
  have hmem : σ ∈ revSubgroup n := by
    match n with
    | 0 =>
      have h1 : σ = 1 := Subsingleton.elim _ _
      rw [h1]; exact (revSubgroup 0).one_mem
    | 1 =>
      have hx : liftPerm permX (wire1 (0 : Fin 1)) ∈ revSubgroup 1 :=
        Subgroup.subset_closure (Or.inl ⟨wire1 0, rfl⟩)
      have hxe : liftPerm permX (wire1 (0 : Fin 1)) = permX := by
        ext v i; fin_cases i
        exact congrFun (liftPerm_comp permX (wire1 (0 : Fin 1)) v) 0
      rw [hxe] at hx
      let z0 : Fin 1 → ZMod 3 := fun _ ↦ 0
      let z1 : Fin 1 → ZMod 3 := fun _ ↦ 1
      let z2 : Fin 1 → ZMod 3 := fun _ ↦ 2
      have hsub3 : ∀ a : ZMod 3, ((3 - a.val : ℕ) : ZMod 3) = -a := by decide
      let k := 3 - (σ z0 0).val
      let τ := permX ^ k * σ
      have hpowX : ∀ (m : ℕ) (v : Fin 1 → ZMod 3), (permX ^ m) v 0 = v 0 + m := fun m ↦ by
        induction m with
        | zero => intro v; simp
        | succ m ihm =>
          intro v; rw [pow_succ', Equiv.Perm.mul_apply]
          change (permX ^ m) v 0 + 1 = v 0 + ↑(m + 1)
          rw [ihm, Nat.cast_add, Nat.cast_one, add_assoc]
      have hτ0 : τ z0 = z0 := by
        ext i; fin_cases i
        change (permX ^ k) (σ z0) 0 = 0
        rw [hpowX, show (k : ZMod 3) = -(σ z0 0) from hsub3 (σ z0 0), add_neg_cancel]
      have hτ_sign : Equiv.Perm.sign τ = 1 := by
        rw [map_mul, map_pow, sign_permX, one_pow, one_mul, hσ]
      have hτ1 : τ z1 = z1 := by
        have hne0 : τ z1 0 ≠ 0 := fun h ↦ by
          have : τ z1 = τ z0 := by ext i; fin_cases i; rw [hτ0]; exact h
          have := congrFun (τ.injective this) 0; exact absurd this (by decide)
        rcases zmod3_cases (τ z1 0) with h | h | h
        · exact absurd h hne0
        · ext i; fin_cases i; exact h
        · exfalso
          have hτ2 : τ z2 = z1 := by
            have hne0' : τ z2 0 ≠ 0 := fun h0 ↦ by
              have : τ z2 = τ z0 := by ext i; fin_cases i; rw [hτ0]; exact h0
              have := congrFun (τ.injective this) 0; exact absurd this (by decide)
            have hne2' : τ z2 0 ≠ 2 := fun h2 ↦ by
              have : τ z2 = τ z1 := by ext i; fin_cases i; change τ z2 0 = τ z1 0; rw [h2, h]
              have := congrFun (τ.injective this) 0; exact absurd this (by decide)
            rcases zmod3_cases (τ z2 0) with h0 | h1 | h2
            · exact absurd h0 hne0'
            · ext i; fin_cases i; exact h1
            · exact absurd h2 hne2'
          have hτ_eq : τ = permP12 := by
            apply Equiv.ext; intro v
            have hv : v = z0 ∨ v = z1 ∨ v = z2 := by
              rcases zmod3_cases (v 0) with h0 | h1 | h2
              · left; ext i; fin_cases i; exact h0
              · right; left; ext i; fin_cases i; exact h1
              · right; right; ext i; fin_cases i; exact h2
            rcases hv with rfl | rfl | rfl
            · rw [hτ0]; ext i; fin_cases i; decide
            · ext i; fin_cases i; change τ z1 0 = permP12 z1 0; rw [h]; decide
            · rw [hτ2]; ext i; fin_cases i; decide
          rw [hτ_eq, sign_permP12] at hτ_sign; exact absurd hτ_sign (by decide)
      have hτ_one : τ = 1 := by
        apply Equiv.ext; intro v
        rcases zmod3_cases (v 0) with h0 | h1 | h2
        · have hv : v = z0 := by ext i; fin_cases i; exact h0
          rw [hv, hτ0]; rfl
        · have hv : v = z1 := by ext i; fin_cases i; exact h1
          rw [hv, hτ1]; rfl
        · have hv : v = z2 := by ext i; fin_cases i; exact h2
          rw [hv]
          have hne0' : τ z2 0 ≠ 0 := fun h0 ↦ by
            have : τ z2 = τ z0 := by ext i; fin_cases i; rw [hτ0]; exact h0
            have := congrFun (τ.injective this) 0; exact absurd this (by decide)
          have hne1' : τ z2 0 ≠ 1 := fun h1 ↦ by
            have : τ z2 = τ z1 := by ext i; fin_cases i; rw [hτ1]; exact h1
            have := congrFun (τ.injective this) 0; exact absurd this (by decide)
          rcases zmod3_cases (τ z2 0) with h0 | h1 | h2
          · exact absurd h0 hne0'
          · exact absurd h1 hne1'
          · ext i; fin_cases i; exact h2
      have hσ_eq : σ = (permX ^ k)⁻¹ := by
        symm; exact inv_eq_of_mul_eq_one_right hτ_one
      rw [hσ_eq]; exact (revSubgroup 1).inv_mem ((revSubgroup 1).pow_mem hx k)
    | m + 2 =>
      induction m with
      | zero => exact mem_revSubgroup_two σ hσ
      | succ m ih => exact mem_revSubgroup_succ (by omega) ih σ hσ
  obtain ⟨C, hC_over, hC_mat⟩ := circuit_of_mem_revSubgroup hmem
  refine representsBorrowed_iff.mpr ⟨C, hC_over, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [hC_mat, toTritMatrix_ofTritMatrix, placeQutrit_permGate]
  have h1 : liftPerm σ (Fin.castAddEmb 0) = σ := by
    ext x i
    exact congrFun (liftPerm_comp σ (Fin.castAddEmb 0) x) i
  rw [h1]

/-- Companion sharp repair of Theorem A.1 (`thm:daryrev`): adjoining the odd single-qutrit swap
`P_{12}` (`fullClassicalRevGateSet = {X, P_{12}, C_{|0⟩} X}`) generates the ENTIRE symmetric
group `S_{3^n}` ancilla-free for every `n ≥ 1`. -/
theorem thm_daryrev_with_swap {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n → ZMod 3)) :
    RepresentsBorrowed fullClassicalRevGateSet n 0
      (ofTritMatrix (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) := by
  have hsub : classicalRevGateSet ⊆ fullClassicalRevGateSet := by
    intro p hp; simp [mem_classicalRevGateSet_iff, mem_fullClassicalRevGateSet_iff] at hp ⊢; tauto
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with heven | hodd
  · exact (thm_daryrev_even σ heven).mono hsub
  · let w0 : Fin 1 ↪ Fin n := wire1 ⟨0, by omega⟩
    let p := liftPerm permP12 w0
    have hp_sign : Equiv.Perm.sign p = -1 := by rw [sign_liftPerm, sign_permP12]
    have hτ_sign : Equiv.Perm.sign (p * σ) = 1 := by rw [map_mul, hp_sign, hodd]; decide
    obtain ⟨C, hC_over, hC_rep⟩ :=
      representsBorrowed_iff.mp ((thm_daryrev_even (p * σ) hτ_sign).mono hsub)
    let gP : PlacedQutritGate (n + 0) := ⟨1, gateP12, w0.trans (Fin.castAddEmb 0)⟩
    have hgP : gP.IsOver fullClassicalRevGateSet := by
      rw [PlacedQutritGate.isOver_iff]; simp [gP, mem_fullClassicalRevGateSet_iff]
    refine representsBorrowed_iff.mpr
      ⟨gP :: C, QutritCircuit.isOver_iff.mpr (fun g hg ↦ by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hgP
        · exact QutritCircuit.isOver_iff.mp hC_over g hg'),
      circuitRepresentsBorrowed_iff.mpr ?_⟩
    rw [QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq]
    dsimp only [gP]
    rw [gateP12_eq_permGate, placeQutrit_permGate, circuitRepresentsBorrowed_iff.mp hC_rep,
      toTritMatrix_ofTritMatrix, placeQutrit_permGate, toTritMatrix_ofTritMatrix,
      placeQutrit_permGate]
    have hmul : (permGate (liftPerm permP12 (w0.trans (Fin.castAddEmb 0)) *
        liftPerm (p * σ) (Fin.castAddEmb 0)) :
        Matrix (Fin (n + 0) → ZMod 3) (Fin (n + 0) → ZMod 3) ℂ) =
        (permGate (liftPerm σ (Fin.castAddEmb 0)) :
          Matrix (Fin (n + 0) → ZMod 3) (Fin (n + 0) → ZMod 3) ℂ) := by
      rw [← liftPerm_trans, ← liftPerm_mul, ← mul_assoc]
      have hp2 : p * p = 1 := by
        rw [← liftPerm_mul]
        have : permP12 * permP12 = 1 := by ext x i; fin_cases i; simp [permP12_apply]
        rw [this, liftPerm_one]
      rw [hp2, one_mul]
    rw [permGate_mul] at hmul; exact hmul

end

end Papers.arxiv_2405_08136
