module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.MultiControl
public import Papers.arxiv_2411_01131.RattewBlockEncoding
import Papers.arxiv_2411_01131.CoordSuperposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Elementary Circuits for Rattew–Koczor Diagonal Block-Encodings

Constructs the `0`-extra-clean-ancilla elementary circuit `rattewCircuitGen` realizing
`rattewBlockEncGen initB U_S p` over `{1-qubit, CNOT}` using only `2` calls to `cCtrlS / cCtrlS†`,
together with its data-register preservation property (`rattewBlockEncGen_preserves_data`) needed
for zero-interference piecewise polynomial composition in Theorem 2.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

theorem unitaryEquiv_ket_apply {n : ℕ} (U : Gate n) (x y : Fin n → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp [ket_apply]

theorem ao_placeOne_matrix_mul {N : ℕ} (U V : Gate 1) (w : Fin N) :
    (placeOne U w).matrix * (placeOne V w).matrix = (placeOne (U * V) w).matrix := by
  apply Subtype.ext; ext y x
  have hv := congrArg (fun φ : Qubits N ↦ φ.ofLp y) (eval_placeOne_mul U V w (ket x))
  rw [PlacedGate.eval, PlacedGate.eval, PlacedGate.eval, ← unitaryEquiv_mul,
    unitaryEquiv_ket_apply, unitaryEquiv_ket_apply] at hv
  exact hv.symm

/-- Offset embedding `i ↦ offset + i` from `Fin m` into `Fin N`. -/
def aoShiftEmb {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) : Fin m ↪ Fin N where
  toFun i := ⟨offset + i.1, by omega⟩
  inj' _ _ hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp only at hv; omega)

@[simp]
theorem aoShiftEmb_apply {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) (i : Fin m) :
    aoShiftEmb offset h i = ⟨offset + i.1, by omega⟩ := by rfl

theorem aoShift_ne_zero {N m : ℕ} (offset : ℕ) (hoff : 0 < offset)
    (h : offset + m ≤ N) : ∀ i : Fin m, aoShiftEmb offset h i ≠ ⟨0, by omega⟩ := fun i heq ↦ by
  have hv := congrArg Fin.val heq; rw [aoShiftEmb_apply] at hv; dsimp only at hv; omega

private def aoCtrlReflEmb (h : ℕ) : Fin (1 + h) ↪ Fin (1 + ((h + 1) + h)) where
  toFun i := ⟨i.1, by have := i.2; omega⟩
  inj' _ _ hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp only at hv; exact hv)

@[simp]
private theorem aoCtrlReflEmb_apply (h : ℕ) (i : Fin (1 + h)) :
    aoCtrlReflEmb h i = ⟨i.1, by have := i.2; omega⟩ := rfl

private theorem aoCtrlRefl_ne_B (h : ℕ) :
    ∀ i : Fin (1 + h), aoCtrlReflEmb h i ≠ ⟨1 + h, by omega⟩ := fun i heq ↦ by
  have hv := congrArg Fin.val heq; rw [aoCtrlReflEmb_apply] at hv; have := i.2
  dsimp only at hv; omega

private theorem aoCtrlRefl_ne_C (h : ℕ) (hh : 2 ≤ h) :
    ∀ (i : Fin (1 + h)) (j : Fin (1 + h - 2)),
      aoCtrlReflEmb h i ≠ aoShiftEmb (1 + (h + 1)) (by omega) j := fun i j heq ↦ by
  have hv := congrArg Fin.val heq; rw [aoCtrlReflEmb_apply, aoShiftEmb_apply] at hv
  have := i.2; dsimp only at hv; omega

private theorem aoC_ne_B (h : ℕ) (hh : 2 ≤ h) :
    ∀ j : Fin (1 + h - 2),
      aoShiftEmb (N := 1 + ((h + 1) + h)) (m := 1 + h - 2) (1 + (h + 1)) (by omega) j ≠
        (⟨1 + h, by omega⟩ : Fin (1 + ((h + 1) + h))) := fun j heq ↦ by
  have hv := congrArg Fin.val heq; rw [aoShiftEmb_apply] at hv; dsimp only at hv; omega

/-- Elementary circuit implementing `C^b_R` on `1 + ((h + 1) + h)` qubits (`h ≥ 2`):
multiplies `|x⟩` by `-1` iff `x 0 = b ∧ A = 0^h ∧ B = 0`, using `32h - 28` 1q gates,
`24h - 24` CNOTs, borrowing `h - 1 ≤ h` dirty ancillas from `C` (`0` clean ancillas). -/
noncomputable def ctrlReflCircuit {h : ℕ} (hh : 2 ≤ h) (bL : Bool) :
    Circuit (1 + ((h + 1) + h)) :=
  let bPat : Fin (1 + h) → Bool := fun i ↦ if i.1 = 0 then bL else false
  let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
  let dirtyC : Fin (1 + h - 2) ↪ Fin (1 + ((h + 1) + h)) := aoShiftEmb (1 + (h + 1)) (by omega)
  let mcnot := multiControlNotDirty (by omega : 3 ≤ 1 + h) bPat
    (aoCtrlReflEmb h) wB dirtyC (aoCtrlRefl_ne_B h) (aoCtrlRefl_ne_C h hh) (aoC_ne_B h hh)
  [placeOne Gate.not wB, placeOne Gate.hadamard wB] ++ mcnot ++
    [placeOne Gate.hadamard wB, placeOne Gate.not wB]

theorem isOver_elementary_ctrlReflCircuit {h : ℕ} (hh : 2 ≤ h) (bL : Bool) :
    (ctrlReflCircuit hh bL).IsOver elementaryGateSet := by
  unfold ctrlReflCircuit
  let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
  have hp : Circuit.IsOver elementaryGateSet [placeOne Gate.not wB, placeOne Gate.hadamard wB] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact placeOne_mem_elementary _ _
  have hq : Circuit.IsOver elementaryGateSet [placeOne Gate.hadamard wB, placeOne Gate.not wB] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact placeOne_mem_elementary _ _
  exact isOver_append (isOver_append hp (isOver_elementary_multiControlNotDirty _ _ _ _ _ _ _ _)) hq

theorem oneQubitCount_ctrlReflCircuit {h : ℕ} (hh : 2 ≤ h) (bL : Bool) :
    oneQubitCount (ctrlReflCircuit hh bL) = 32 * h - 28 := by
  unfold ctrlReflCircuit
  simp only [oneQubitCount_append, oneQubitCount_multiControlNotDirty, oneQubitCount_cons,
    oneQubitCount_nil, placeOne_arity, ↓reduceIte]
  omega

theorem cnotCount_ctrlReflCircuit {h : ℕ} (hh : 2 ≤ h) (bL : Bool) :
    cnotCount (ctrlReflCircuit hh bL) = 24 * h - 24 := by
  unfold ctrlReflCircuit
  simp only [cnotCount_append, cnotCount_multiControlNotDirty, cnotCount_cons,
    cnotCount_nil, placeOne_arity, OfNat.one_ne_ofNat, ↓reduceIte]
  omega

theorem matrix_ctrlReflCircuit {h : ℕ} (hh : 2 ≤ h) (bL : Bool) :
    (ctrlReflCircuit hh bL).matrix =
      if bL then ctrlLGate 1 (reflAB h) else ctrlLGate (reflAB h) 1 := by
  apply Subtype.ext; ext y x
  have hv := congrArg (fun φ : Qubits (1 + ((h + 1) + h)) ↦ φ.ofLp y)
    (by
      change Circuit.eval (ctrlReflCircuit hh bL) (ket x) =
        unitaryEquiv (if bL then ctrlLGate 1 (reflAB h) else ctrlLGate (reflAB h) 1) (ket x)
      unfold ctrlReflCircuit
      set wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
      set bPat : Fin (1 + h) → Bool := fun i ↦ if i.1 = 0 then bL else false
      set cond : Bool := decide (∀ i : Fin (1 + h), x (aoCtrlReflEmb h i) = bPat i)
      have hcond_upd (v : Bool) :
          decide (∀ i : Fin (1 + h), Function.update x wB v (aoCtrlReflEmb h i) = bPat i) =
            cond := by
        refine decide_eq_decide.mpr (forall_congr' fun i ↦ ?_)
        rw [Function.update_of_ne (aoCtrlRefl_ne_B h i)]
      rw [Circuit.eval_append, Circuit.eval_append]
      have hwB_eq : (⟨1 + h, by omega⟩ : Fin (1 + ((h + 1) + h))) = wB := rfl
      simp only [Circuit.eval_cons, Circuit.eval_nil, hwB_eq, eval_placeNot_ket,
        eval_placeHadamard_ket, map_add, map_smul, eval_multiControlNotDirty_ket,
        Function.update_self, Function.update_idem, hcond_upd, Bool.not_false, Bool.not_true]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hlhs :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x wB true) +
              ((if (false ^^ cond) = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
                ket (Function.update x wB false)) +
          ((if (!x wB) = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x wB true) +
              ((if (true ^^ cond) = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
                ket (Function.update x wB false)) =
          (if cond = true ∧ x wB = false then (-1 : ℂ) else 1) • ket x := by
        have hself : Function.update x wB (x wB) = x := Function.update_eq_self wB x
        cases hcb : cond <;> cases hxb : x wB <;> (
          rw [hxb] at hself
          ext z
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, true_and, false_and, hself]
          first
          | linear_combination (ket x).ofLp z * (2 * hsq2)
          | linear_combination -(ket x).ofLp z * (2 * hsq2))
      rw [hlhs]
      ext z
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, unitaryEquiv_ket_apply]
      have hiff : (cond = true ∧ x wB = false) ↔
          (x 0 = bL ∧ (splitBits (splitBits x).2).1 = zeroBits (h + 1)) := by
        simp only [cond, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, hB⟩
          refine ⟨?_, ?_⟩
          · have h0 := h1 ⟨0, by omega⟩; simpa [bPat] using h0
          · funext i
            by_cases hi : i.1 < h
            · have hi' := h1 ⟨i.1 + 1, by omega⟩
              have hidx : aoCtrlReflEmb h ⟨i.1 + 1, by omega⟩ =
                  Fin.natAdd 1 (Fin.castAdd h i) := Fin.ext (by simp; omega)
              rw [hidx] at hi'
              simpa [bPat, zeroBits_apply] using hi'
            · have hih : i.1 = h := by have := i.2; omega
              have hidx : Fin.natAdd 1 (Fin.castAdd h i) = wB := Fin.ext (by simp [wB, hih])
              simpa [zeroBits_apply, hidx] using hB
        · rintro ⟨hx0, hAB⟩
          refine ⟨fun i ↦ ?_, ?_⟩
          · dsimp only [bPat]
            by_cases hi0 : i.1 = 0
            · rw [ite_eq_left hi0]
              have : aoCtrlReflEmb h i = 0 := Fin.ext (by simp [hi0])
              rw [this]; exact hx0
            · rw [ite_eq_right hi0]
              have hidx : aoCtrlReflEmb h i =
                  Fin.natAdd 1 (Fin.castAdd h ⟨i.1 - 1, by have := i.2; omega⟩) :=
                Fin.ext (by simp; omega)
              rw [hidx]
              have := congrFun hAB ⟨i.1 - 1, by have := i.2; omega⟩
              simp only [splitBits_fst, splitBits_snd, zeroBits_apply] at this
              exact this
          · have hidx : wB = Fin.natAdd 1 (Fin.castAdd h ⟨h, by omega⟩) := Fin.ext (by simp [wB])
            rw [hidx]
            have := congrFun hAB ⟨h, by omega⟩
            simp only [splitBits_fst, splitBits_snd, zeroBits_apply] at this
            exact this
      rw [if_congr hiff rfl rfl]
      cases bL <;> simp only [Bool.false_eq_true, ↓reduceIte, ctrlLGate_apply, reflAB_apply,
        OneMemClass.coe_one, Matrix.one_apply] <;>
      · by_cases hzx : z = x
        · subst hzx; cases hz0 : z 0 <;> simp
        · rw [ite_eq_right hzx, mul_zero]
          by_cases h0 : z 0 = x 0
          · have h2 : (splitBits z).2 ≠ (splitBits x).2 := fun h ↦ hzx (by
              rw [← joinBits_splitBits z, ← joinBits_splitBits x, h]
              congr 1; funext i; rw [Fin.eq_zero i]; exact h0)
            cases x 0 <;> simp [h0, h2]
          · simp [h0] :
      unitaryEquiv (ctrlReflCircuit hh bL).matrix (ket x) =
        unitaryEquiv (if bL then ctrlLGate 1 (reflAB h) else ctrlLGate (reflAB h) 1) (ket x))
  simpa [unitaryEquiv_ket_apply] using hv

/-- Elementary `U_Copy` circuit on `1 + ((h + 1) + h)` qubits (`8h` 1q, `6h` CNOTs). -/
noncomputable def uCopyCircuit (h : ℕ) : Circuit (1 + ((h + 1) + h)) :=
  (List.finRange h).flatMap fun i ↦
    genToffoliCircuit true true false
      ⟨1 + h, by omega⟩ ⟨1 + (h + 1) + i.1, by omega⟩ ⟨1 + i.1, by omega⟩
      (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; omega)
      (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; have := i.2; omega)
      (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; have := i.2; omega)

theorem isOver_elementary_uCopyCircuit (h : ℕ) :
    (uCopyCircuit h).IsOver elementaryGateSet := by
  unfold uCopyCircuit
  intro g hg; rw [List.mem_flatMap] at hg
  rcases hg with ⟨i, _, hgi⟩
  exact isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _ g hgi

theorem oneQubitCount_uCopyCircuit (h : ℕ) :
    oneQubitCount (uCopyCircuit h) = 8 * h := by
  unfold uCopyCircuit
  rw [oneQubitCount_flatMap, list_sum_finRange]
  simp only [oneQubitCount_genToffoliCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

theorem cnotCount_uCopyCircuit (h : ℕ) :
    cnotCount (uCopyCircuit h) = 6 * h := by
  unfold uCopyCircuit
  rw [cnotCount_flatMap, list_sum_finRange]
  simp only [cnotCount_genToffoliCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

theorem matrix_uCopyCircuit (h : ℕ) :
    (uCopyCircuit h).matrix = ctrlLGate (uCopy h) (uCopy h) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ h) (x : Fin (1 + ((h + 1) + h)) → Bool),
      Circuit.eval (((List.finRange h).take m).flatMap fun i ↦
        genToffoliCircuit true true false
          ⟨1 + h, by omega⟩ ⟨1 + (h + 1) + i.1, by omega⟩ ⟨1 + i.1, by omega⟩
          (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; omega)
          (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; have := i.2; omega)
          (fun heq ↦ by have hv := congrArg Fin.val heq; simp only at hv; have := i.2; omega))
        (ket x) =
      ket (fun w ↦
        if hw : 1 ≤ w.1 ∧ w.1 < 1 + m then
          if x ⟨1 + h, by omega⟩ then x w ^^ x ⟨1 + (h + 1) + (w.1 - 1), by omega⟩ else x w
        else x w) := by
    intro m hm x
    induction m with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, Circuit.eval_nil]
      congr 1; funext w; rw [dite_eq_right (by omega)]
    | succ m ih =>
      have htake : (List.finRange h).take (m + 1) =
          (List.finRange h).take m ++ [⟨m, by omega⟩] := by
        have hlen : m < (List.finRange h).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]; simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append, ih (by omega),
        eval_genToffoliCircuit_ket]
      congr 1; funext w
      by_cases hwm : w = ⟨1 + m, by omega⟩
      · subst hwm
        simp only [Function.update_self,
          show ¬(1 ≤ 1 + h ∧ 1 + h < 1 + m) by omega,
          show ¬(1 ≤ 1 + (h + 1) + m ∧ 1 + (h + 1) + m < 1 + m) by omega,
          show (1 ≤ 1 + m ∧ 1 + m < 1 + (m + 1)) by omega,
          ↓reduceDIte, beq_true, Bool.xor_false, show 1 + m - 1 = m by omega]
        cases x ⟨1 + h, by omega⟩ <;> simp
      · rw [Function.update_of_ne hwm]
        have hne_val : w.1 ≠ 1 + m := fun hv ↦ hwm (Fin.ext hv)
        by_cases hw1 : 1 ≤ w.1 ∧ w.1 < 1 + m
        · rw [dite_eq_left hw1, dite_eq_left (by omega)]
        · rw [dite_eq_right hw1, dite_eq_right (by omega)]
  apply Subtype.ext; ext y x
  have htake : (List.finRange h).take h = List.finRange h := by
    rw [List.take_of_length_le]; simp
  have h1 := hprefix h le_rfl x
  rw [htake] at h1
  have hv := congrArg (fun φ : Qubits (1 + ((h + 1) + h)) ↦ φ.ofLp y) h1
  change ((uCopyCircuit h).eval (ket x)).ofLp y = (ket _).ofLp y at hv
  rw [Circuit.eval, unitaryEquiv_ket_apply, ket_apply] at hv
  rw [hv, ctrlLGate_apply, uCopy_apply]
  have hmatch :
      (y = fun w ↦ if hw : 1 ≤ w.1 ∧ w.1 < 1 + h then
          if x ⟨1 + h, by omega⟩ then x w ^^ x ⟨1 + (h + 1) + (w.1 - 1), by omega⟩ else x w
        else x w) ↔
      (y 0 = x 0 ∧
        (splitBits y).2 = fun w ↦
          if hw : w.1 < h then
            if (splitBits x).2 ⟨h, by omega⟩ then
              (splitBits x).2 w ^^ (splitBits x).2 ⟨h + 1 + w.1, by omega⟩
            else (splitBits x).2 w
          else (splitBits x).2 w) := by
    constructor
    · intro hy; refine ⟨?_, ?_⟩
      · have h0 := congrFun hy 0; simpa using h0
      · funext w; have hw := congrFun hy (Fin.natAdd 1 w)
        simp only [splitBits_snd, Fin.natAdd] at hw ⊢
        by_cases hlt : w.1 < h
        · rw [dite_eq_left (by omega)] at hw; rw [dite_eq_left hlt]
          have hsub : 1 + w.1 - 1 = w.1 := by omega
          have hidx : (⟨1 + (h + 1) + (1 + w.1 - 1), by omega⟩ : Fin (1 + ((h + 1) + h))) =
              ⟨1 + (h + 1 + w.1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at hw; exact hw
        · rw [dite_eq_right (by omega)] at hw; rw [dite_eq_right hlt]; exact hw
    · rintro ⟨hy0, hy2⟩; funext w
      refine Fin.addCases (fun i0 ↦ ?_) (fun u ↦ ?_) w
      · rw [Fin.eq_zero i0]; exact hy0
      · have hu := congrFun hy2 u
        simp only [splitBits_snd, Fin.natAdd] at hu ⊢
        by_cases hlt : u.1 < h
        · rw [dite_eq_left hlt] at hu; rw [dite_eq_left (by omega)]
          have hidx : (⟨1 + (h + 1) + (1 + u.1 - 1), by omega⟩ : Fin (1 + ((h + 1) + h))) =
              ⟨1 + (h + 1 + u.1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hu
        · rw [dite_eq_right hlt] at hu; rw [dite_eq_right (by omega)]; exact hu
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0]
    have hiff' :
        (y = fun w ↦ if hw : 1 ≤ w.1 ∧ w.1 < 1 + h then
          if x ⟨1 + h, by omega⟩ then x w ^^ x ⟨1 + (h + 1) + (w.1 - 1), by omega⟩ else x w
        else x w) ↔
        ((splitBits y).2 = fun w ↦
          if hw : w.1 < h then
            if (splitBits x).2 ⟨h, by omega⟩ then
              (splitBits x).2 w ^^ (splitBits x).2 ⟨h + 1 + w.1, by omega⟩
            else (splitBits x).2 w
          else (splitBits x).2 w) := by
      rw [hmatch]; exact and_iff_right h0
    rw [if_congr hiff' rfl rfl]
    cases x 0 <;> rfl
  · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hmatch.mp h).1)]

/-- Elementary `W_p` circuit on `1 + ((h + 1) + h)` qubits. -/
noncomputable def rattewWCircuitGen {h : ℕ} (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) : Circuit (1 + ((h + 1) + h)) :=
  let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
  [placeOne initB wB] ++ cCtrlS ++ uCopyCircuit h ++
    (if p then [placeOne phaseS wB] else []) ++ [placeOne Gate.hadamard wB]

theorem rattewWCircuitGen_eq {h : ℕ} (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) :
    rattewWCircuitGen initB p cCtrlS =
      let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
      [placeOne initB wB] ++ cCtrlS ++ uCopyCircuit h ++
        (if p then [placeOne phaseS wB] else []) ++ [placeOne Gate.hadamard wB] := by
  rfl

/-- Explicit elementary circuit for `rattewBlockEncGen initB U_S p` (`h ≥ 2`), using ONLY `2` calls
to `cCtrlS / adjointCircuit cCtrlS`, `80h - 46 + (if p then 2 else 0)` extra 1q gates,
`60h - 48` extra CNOTs, and ZERO extra clean workspace ancillas. -/
noncomputable def rattewCircuitGen {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) : Circuit (1 + ((h + 1) + h)) :=
  let wL : Fin (1 + ((h + 1) + h)) := ⟨0, by omega⟩
  let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
  [placeOne Gate.hadamard wL] ++ ctrlReflCircuit hh true ++
    rattewWCircuitGen initB p cCtrlS ++ [placeOne Gate.pauliZ wB] ++
    adjointCircuit (rattewWCircuitGen initB p cCtrlS) ++
    ctrlReflCircuit hh false ++
    [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
      placeOne Gate.not wL]

theorem rattewCircuitGen_eq {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) :
    rattewCircuitGen hh initB p cCtrlS =
      let wL : Fin (1 + ((h + 1) + h)) := ⟨0, by omega⟩
      let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
      [placeOne Gate.hadamard wL] ++ ctrlReflCircuit hh true ++
        rattewWCircuitGen initB p cCtrlS ++ [placeOne Gate.pauliZ wB] ++
        adjointCircuit (rattewWCircuitGen initB p cCtrlS) ++
        ctrlReflCircuit hh false ++
        [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
          placeOne Gate.not wL] := by
  rfl

theorem isOver_elementary_rattewCircuitGen {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) (hcS : cCtrlS.IsOver elementaryGateSet) :
    (rattewCircuitGen hh initB p cCtrlS).IsOver elementaryGateSet := by
  unfold rattewCircuitGen
  let wL : Fin (1 + ((h + 1) + h)) := ⟨0, by omega⟩
  let wB : Fin (1 + ((h + 1) + h)) := ⟨1 + h, by omega⟩
  have h1 (U : Gate 1) (w : Fin (1 + ((h + 1) + h))) :
      Circuit.IsOver elementaryGateSet [placeOne U w] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  have hS : Circuit.IsOver elementaryGateSet
      (if p then [placeOne phaseS wB] else ([] : Circuit (1 + ((h + 1) + h)))) := by
    cases p
    · intro g hg; cases hg
    · exact h1 phaseS wB
  have hcW : (rattewWCircuitGen initB p cCtrlS).IsOver elementaryGateSet := by
    unfold rattewWCircuitGen
    exact isOver_append (isOver_append (isOver_append (isOver_append (h1 initB wB) hcS)
      (isOver_elementary_uCopyCircuit h)) hS) (h1 Gate.hadamard wB)
  have htail : Circuit.IsOver elementaryGateSet
      [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
        placeOne Gate.not wL] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact placeOne_mem_elementary _ _
  exact isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
    (isOver_append (h1 Gate.hadamard wL) (isOver_elementary_ctrlReflCircuit hh true)) hcW)
    (h1 Gate.pauliZ wB)) (isOver_elementary_adjointCircuit hcW))
    (isOver_elementary_ctrlReflCircuit hh false)) htail

theorem oneQubitCount_rattewCircuitGen {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) :
    oneQubitCount (rattewCircuitGen hh initB p cCtrlS) =
      2 * oneQubitCount cCtrlS + 80 * h - 46 + if p then 2 else 0 := by
  unfold rattewCircuitGen rattewWCircuitGen
  simp only [oneQubitCount_append, oneQubitCount_adjointCircuit, oneQubitCount_ctrlReflCircuit,
    oneQubitCount_uCopyCircuit, oneQubitCount_cons, oneQubitCount_nil, placeOne_arity, ↓reduceIte]
  cases p <;> simp <;> omega

theorem cnotCount_rattewCircuitGen {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h))) :
    cnotCount (rattewCircuitGen hh initB p cCtrlS) =
      2 * cnotCount cCtrlS + 60 * h - 48 := by
  unfold rattewCircuitGen rattewWCircuitGen
  simp only [cnotCount_append, cnotCount_adjointCircuit, cnotCount_ctrlReflCircuit,
    cnotCount_uCopyCircuit, cnotCount_cons, cnotCount_nil, placeOne_arity,
    OfNat.one_ne_ofNat, ↓reduceIte]
  cases p <;> simp <;> omega

private theorem placeOne_tail_eq_ctrlLGate {m : ℕ} (U : Gate 1) (w : Fin m) :
    (placeOne U (Fin.natAdd 1 w)).matrix =
      ctrlLGate (placeOne U w).matrix (placeOne U w).matrix := by
  apply Subtype.ext; ext y x
  rw [ctrlLGate_apply]
  have h1 : ((placeOne U (Fin.natAdd 1 w)).matrix : Matrix _ _ ℂ) y x =
      ((placeOne U (Fin.natAdd 1 w)).eval (ket x)).ofLp y := by
    rw [PlacedGate.eval_ket_apply]
  have h2 : ((placeOne U w).matrix : Matrix _ _ ℂ) (splitBits y).2 (splitBits x).2 =
      ((placeOne U w).eval (ket (splitBits x).2)).ofLp (splitBits y).2 := by
    rw [PlacedGate.eval_ket_apply]
  rw [h1, eval_placeOne_ket]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0]
    cases x 0 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, h2, eval_placeOne_ket, WithLp.ofLp_add,
        Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      have harg : x (Fin.natAdd 1 w) = (splitBits x).2 w := rfl
      rw [harg]
      have heq (v : Bool) :
          (y = Function.update x (Fin.natAdd 1 w) v) ↔
            (splitBits y).2 = Function.update (splitBits x).2 w v := by
        constructor
        · intro h; funext j; have hj := congrFun h (Fin.natAdd 1 j)
          by_cases hjw : j = w
          · subst hjw; simpa using hj
          · have hne : Fin.natAdd 1 j ≠ Fin.natAdd 1 w := fun he ↦
              hjw (Fin.ext (by
                have := congrArg Fin.val he
                simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at this
                exact this))
            simpa [Function.update_of_ne hjw, Function.update_of_ne hne] using hj
        · intro h; funext i
          refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
          · rw [Fin.eq_zero i0]
            have hne : Fin.castAdd m 0 ≠ Fin.natAdd 1 w := fun he ↦ by
              have := congrArg Fin.val he; simp at this; omega
            rw [Function.update_of_ne hne]; exact h0
          · have hj := congrFun h j
            by_cases hjw : j = w
            · subst hjw; simpa using hj
            · have hne : Fin.natAdd 1 j ≠ Fin.natAdd 1 w := fun he ↦
                hjw (Fin.ext (by
                  have := congrArg Fin.val he
                  simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at this
                  exact this))
              simpa [Function.update_of_ne hjw, Function.update_of_ne hne] using hj
      rw [if_congr (heq false) rfl rfl, if_congr (heq true) rfl rfl])
  · rw [ite_eq_right h0]
    have hne (v : Bool) : y ≠ Function.update x (Fin.natAdd 1 w) v := fun h ↦ h0 (by
      have h0' := congrFun h 0
      have hne0 : (0 : Fin (1 + m)) ≠ Fin.natAdd 1 w := fun he ↦ by
        have := congrArg Fin.val he; simp at this; omega
      simpa [Function.update_of_ne hne0] using h0')
    simp [hne false, hne true]

theorem matrix_rattewWCircuitGen {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h)))
    (hcS : cCtrlS.matrix = ctrlLGate (uCtrlS U_S) (uCtrlS U_S)) :
    (rattewWCircuitGen initB p cCtrlS).matrix =
      ctrlLGate (rattewWGen initB U_S p) (rattewWGen initB U_S p) := by
  have hwB : (⟨1 + h, by omega⟩ : Fin (1 + ((h + 1) + h))) = Fin.natAdd 1 ⟨h, by omega⟩ :=
    Fin.ext (by simp)
  unfold rattewWCircuitGen
  simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    hwB, placeOne_tail_eq_ctrlLGate, hcS, matrix_uCopyCircuit]
  have hp_mat :
      ((if p then [placeOne phaseS (Fin.natAdd 1 ⟨h, by omega⟩)] else ([] : Circuit _)) :
        Circuit (1 + ((h + 1) + h))).matrix =
      ctrlLGate (if p then sTilde h else 1) (if p then sTilde h else 1) := by
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil]
      apply Subtype.ext; ext y x
      rw [ctrlLGate_apply, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; cases y 0 <;> simp [OneMemClass.coe_one]
      · rw [ite_eq_right hyx]
        by_cases h0 : y 0 = x 0
        · have h2 : (splitBits y).2 ≠ (splitBits x).2 := fun h ↦ hyx (by
            rw [← joinBits_splitBits y, ← joinBits_splitBits x, h]
            congr 1; funext i; rw [Fin.eq_zero i]; exact h0)
          cases x 0 <;> simp [h0, h2, OneMemClass.coe_one]
        · simp [h0]
    · simp only [↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
        placeOne_tail_eq_ctrlLGate, sTilde_eq]
  rw [hp_mat, ctrlLGate_mul, ctrlLGate_mul, ctrlLGate_mul, ctrlLGate_mul, rattewWGen_eq,
    hTilde_eq]
  simp only [mul_assoc]

theorem matrix_rattewCircuitGen {h : ℕ} (hh : 2 ≤ h) (initB : Gate 1) (U_S : Gate h) (p : Bool)
    (cCtrlS : Circuit (1 + ((h + 1) + h)))
    (hcS : cCtrlS.matrix = ctrlLGate (uCtrlS U_S) (uCtrlS U_S)) :
    (rattewCircuitGen hh initB p cCtrlS).matrix = rattewBlockEncGen initB U_S p := by
  rw [rattewBlockEncGen_factored]
  unfold rattewCircuitGen
  have hwB : (⟨1 + h, by omega⟩ : Fin (1 + ((h + 1) + h))) = Fin.natAdd 1 ⟨h, by omega⟩ :=
    Fin.ext (by simp)
  simp only [Circuit.matrix_append, matrix_adjointCircuit, matrix_ctrlReflCircuit,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ↓reduceIte, Bool.false_eq_true]
  rw [matrix_rattewWCircuitGen initB U_S p cCtrlS hcS, ctrlLGate_inv, hwB,
    placeOne_tail_eq_ctrlLGate, ← zTilde_eq]
  let w0 : Fin (1 + ((h + 1) + h)) := ⟨0, by omega⟩
  have hxzx :
      (placeOne Gate.not w0).matrix * (placeOne Gate.pauliZ w0).matrix *
        (placeOne Gate.not w0).matrix =
      (placeOne (Gate.not * Gate.pauliZ * Gate.not) w0).matrix := by
    rw [ao_placeOne_matrix_mul, ao_placeOne_matrix_mul]
  have hmid :
      ctrlLGate (rattewWGen initB U_S p)⁻¹ (rattewWGen initB U_S p)⁻¹ *
        (ctrlLGate (zTilde h) (zTilde h) *
          ctrlLGate (rattewWGen initB U_S p) (rattewWGen initB U_S p)) =
      ctrlLGate ((rattewWGen initB U_S p)⁻¹ * zTilde h * rattewWGen initB U_S p)
        ((rattewWGen initB U_S p)⁻¹ * zTilde h * rattewWGen initB U_S p) := by
    rw [ctrlLGate_mul, ctrlLGate_mul, mul_assoc]
  rw [hxzx, ← hmid]
  dsimp only [w0]
  simp only [mul_assoc]

private theorem gate_preserves_mul {N : ℕ} {α : Type*} (proj : (Fin N → Bool) → α)
    (U V : Gate N)
    (hU : ∀ y x, proj y ≠ proj x → (U : Matrix _ _ ℂ) y x = 0)
    (hV : ∀ y x, proj y ≠ proj x → (V : Matrix _ _ ℂ) y x = 0) :
    ∀ y x, proj y ≠ proj x → ((U * V : Gate N) : Matrix _ _ ℂ) y x = 0 := by
  intro y x hne
  change ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
    (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hwx : proj w = proj x
  · rw [hU y w (by rw [hwx]; exact hne), zero_mul]
  · rw [hV w x hwx, mul_zero]

private theorem gate_preserves_inv {N : ℕ} {α : Type*} (proj : (Fin N → Bool) → α)
    (U : Gate N) (hU : ∀ y x, proj y ≠ proj x → (U : Matrix _ _ ℂ) y x = 0) :
    ∀ y x, proj y ≠ proj x → ((U⁻¹ : Gate N) : Matrix _ _ ℂ) y x = 0 := by
  intro y x hne
  change star ((U : Matrix _ _ ℂ) x y) = 0
  rw [hU x y hne.symm, star_zero]

/-- `rattewBlockEncGen initB U_S p` preserves the trailing `h`-qubit data basis `|k⟩`
(every off-diagonal matrix entry between distinct `C`-register bitstrings is zero). -/
theorem rattewBlockEncGen_preserves_data {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool)
    (y x : Fin (1 + ((h + 1) + h)) → Bool)
    (hne : (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2) :
    (rattewBlockEncGen initB U_S p : Matrix _ _ ℂ) y x = 0 := by
  let pC : (Fin ((h + 1) + h) → Bool) → (Fin h → Bool) := fun z ↦ (splitBits z).2
  let pC1 : (Fin (1 + ((h + 1) + h)) → Bool) → (Fin h → Bool) :=
    fun z ↦ (splitBits (splitBits z).2).2
  have hplace0 (U : Gate 1) :
      ∀ y x, pC1 y ≠ pC1 x →
        ((placeOne U (⟨0, by omega⟩ : Fin (1 + ((h + 1) + h)))).matrix : Matrix _ _ ℂ) y x = 0 := by
    intro y x hne'; rw [← unitaryEquiv_ket_apply]; change ((placeOne U _).eval (ket x)).ofLp y = 0
    rw [eval_placeOne_ket]
    have hupd (b : Bool) : y ≠ Function.update x (0 : Fin (1 + ((h + 1) + h))) b :=
      fun hy ↦ hne' (by
        rw [hy]; funext i; simp only [pC1, splitBits_snd, Fin.natAdd]
        rw [Function.update_of_ne (fun h0 ↦ by
          have hv := congrArg Fin.val h0; simp only [Fin.val_zero] at hv; omega)])
    simp [ket_apply, hupd false, hupd true]
  have hplaceB (U : Gate 1) :
      ∀ y x, pC y ≠ pC x →
        ((placeOne U (⟨h, by omega⟩ : Fin ((h + 1) + h))).matrix : Matrix _ _ ℂ) y x = 0 := by
    intro y x hne'; rw [← unitaryEquiv_ket_apply]; change ((placeOne U _).eval (ket x)).ofLp y = 0
    rw [eval_placeOne_ket]
    have hupd (b : Bool) : y ≠ Function.update x (⟨h, by omega⟩ : Fin ((h + 1) + h)) b :=
      fun hy ↦ hne' (by
        rw [hy]; funext i; simp only [pC, splitBits_snd, Fin.natAdd]
        rw [Function.update_of_ne (fun h0 ↦ by
          have hv := congrArg Fin.val h0; simp only at hv; omega)])
    simp [ket_apply, hupd false, hupd true]
  have huCtrlS : ∀ y x, pC y ≠ pC x → (uCtrlS U_S : Matrix _ _ ℂ) y x = 0 := by
    intro y x hne'; rw [uCtrlS_eq, place_apply]
    have hnot : ¬∀ j, (¬∃ i : Fin (1 + h), uCtrlSEmb h i = j) → y j = x j := by
      intro hall; apply hne'; funext j
      refine hall (Fin.natAdd (h + 1) j) ?_
      rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi
      rw [uCtrlSEmb_apply] at hv
      split_ifs at hv <;> simp only [Fin.val_natAdd] at hv <;> omega
    rw [ite_eq_right hnot]
  have huCopy : ∀ y x, pC y ≠ pC x → (uCopy h : Matrix _ _ ℂ) y x = 0 := by
    intro y x hne'; rw [uCopy_apply]
    have hnot : y ≠ fun w ↦ if hw : w.1 < h then
        if x ⟨h, by omega⟩ then x w ^^ x ⟨h + 1 + w.1, by omega⟩ else x w else x w := by
      intro hy; apply hne'; funext j
      have hj := congrFun hy (Fin.natAdd (h + 1) j)
      simpa [pC, show ¬(h + 1 + j.1 < h) by omega] using hj
    rw [ite_eq_right hnot]
  have hrefl : ∀ y x, pC y ≠ pC x → (reflAB h : Matrix _ _ ℂ) y x = 0 := fun y x hne' ↦ by
    rw [reflAB_apply, ite_eq_right (fun h ↦ hne' (congrArg pC h))]
  have hone : ∀ y x, pC y ≠ pC x → ((1 : Gate ((h + 1) + h)) : Matrix _ _ ℂ) y x = 0 :=
    fun y x hne' ↦ by simp [show y ≠ x from fun h ↦ hne' (congrArg pC h)]
  have hctrl (U₀ U₁ : Gate ((h + 1) + h))
      (h0 : ∀ y x, pC y ≠ pC x → (U₀ : Matrix _ _ ℂ) y x = 0)
      (h1 : ∀ y x, pC y ≠ pC x → (U₁ : Matrix _ _ ℂ) y x = 0) :
      ∀ y x, pC1 y ≠ pC1 x → (ctrlLGate U₀ U₁ : Matrix _ _ ℂ) y x = 0 := by
    intro y x hne'; rw [ctrlLGate_apply]
    split_ifs with h0' h1'
    · exact h1 _ _ hne'
    · exact h0 _ _ hne'
    · rfl
  have hsB : ∀ y x, pC y ≠ pC x → ((if p then sTilde h else 1 : Gate ((h + 1) + h)) :
      Matrix _ _ ℂ) y x = 0 := by
    cases p
    · simpa using hone
    · simpa [sTilde_eq] using hplaceB phaseS
  have hW : ∀ y x, pC y ≠ pC x → (rattewWGen initB U_S p : Matrix _ _ ℂ) y x = 0 := by
    rw [rattewWGen_eq, hTilde_eq]
    exact gate_preserves_mul pC _ _
      (gate_preserves_mul pC _ _
        (gate_preserves_mul pC _ _
          (gate_preserves_mul pC _ _ (hplaceB Gate.hadamard) hsB)
          huCopy)
        huCtrlS)
      (hplaceB initB)
  have hzB : ∀ y x, pC y ≠ pC x → (zTilde h : Matrix _ _ ℂ) y x = 0 := by
    rw [zTilde_eq]; exact hplaceB Gate.pauliZ
  have hmid := gate_preserves_mul pC _ _
    (gate_preserves_mul pC _ _ (gate_preserves_inv pC _ hW) hzB) hW
  rw [rattewBlockEncGen_factored]
  exact gate_preserves_mul pC1 _ _
    (gate_preserves_mul pC1 _ _
      (gate_preserves_mul pC1 _ _
        (gate_preserves_mul pC1 _ _
          (gate_preserves_mul pC1 _ _ (hplace0 _) (hplace0 _))
          (hctrl _ _ hrefl hone))
        (hctrl _ _ hmid hmid))
      (hctrl _ _ hone hrefl))
    (hplace0 _) y x hne

end Papers.arxiv_2411_01131
