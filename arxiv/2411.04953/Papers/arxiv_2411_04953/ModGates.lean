module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.QuditMod
public import Papers.arxiv_2411_04953.Bootstrapping
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum `MOD` Gates and the Constant-Depth Collapse (`QNC^0[p] = QNC^0_{wf}`)

This module completes Section 4 ("Quantum `MOD` gates are powerful even on their own",
`main.tex:444-550`) of Daniel Grier and Jackson Morris, *"Quantum Threshold is Powerful"*
(`arXiv:2411.04953`):

* **Theorem `NCMOD` (`theorem_ncmod`, `main.tex:450-452, 488-543`)**: combining the encoded qudit
  Fanout circuit from `QuditMod` with one-hot bit-to-qudit conversion and Moore's Proposition
  `cat-to-fanout` yields exact constant-depth linear-size `Fanout_n` over `qncModGates p` and hence
  `QNCMod p i = QNCwf i` for every integer `p ≥ 2` and every `i : ℕ`.
* **Five-way collapse & corollaries (`theorem_qacMod_eq_qacWf`, `constant_depth_collapse_five`,
  `corollary_qncMod_gt_one`, `theorem_intro_mod`, `main.tex:116-118, 446-456, 545-550`)**:
  `QNC^0[p] = QNC^0_{wf} = QAC^0_{wf} = QAC^0[q] = QTC^0_{wf}` for all `p, q ≥ 2`.
* **Joint non-vacuity witnesses**: `parityLang_mem_qncWf`, `parityLang_mem_bqtc`,
  `parityLang_mem_qncMod`, and `theorem2_twoHalfCentralSlice_nonvacuous` (witnessing all hypotheses
  of Theorem 2 `theorem_intro_general` with `d₂ = 1` on a non-trivial parity-restricted family).

## Main definitions

* `parityLang`: the `Parity` language (odd Hamming weight bitstrings).
* `twoHalfCentralSlice`: product of two central Hamming slices witnessing Theorem 2.

## Main results

* `exists_exact_fanout_over_qncMod`: constant-depth, linear-size exact simulation of `fanoutGate n`
  over `qncModGates p` for every `p ≥ 2`.
* `theorem_ncmod`, `theorem_qacMod_eq_qacWf`, `constant_depth_collapse_five`,
  `corollary_qncMod_gt_one`, `theorem_intro_mod`.
* `parityLang_mem_qncWf`, `parityLang_mem_bqtc`, `parityLang_mem_qncMod`,
  `theorem2_twoHalfCentralSlice_nonvacuous`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Exact Constant-Depth `Fanout_n` over `QNC[p]` (`main.tex:532-543`) -/

private theorem eval_cnot_emb_ket {N : ℕ} {Ccnot : LayeredCircuit 2}
    (hM : Ccnot.matrix = Gate.cnot) (e : Fin 2 ↪ Fin N) (w : Fin N → Bool) :
    (Ccnot.mapWires e).eval (ket w) = ket (Function.update w (e 1) (w (e 1) ^^ w (e 0))) := by
  have hab : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hM, Gate.cnot_apply, ket_apply]
  by_cases hA : AgreeOff e y w
  · rw [ite_eq_left hA]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext j
      by_cases hjb : j = e 1
      · subst hjb; have h1 := congrFun h 1
        simpa [Bool.xor_comm] using h1
      · by_cases hja : j = e 0
        · subst hja; have h0 := congrFun h 0
          simpa [hab] using h0
        · have hnot : ∀ i : Fin 2, e i ≠ j := fun i => by
            fin_cases i
            · exact Ne.symm hja
            · exact Ne.symm hjb
          simp [hA j hnot, hjb]
    · intro h; funext i; fin_cases i
      · have ha := congrFun h (e 0)
        simpa [hab] using ha
      · have hb := congrFun h (e 1)
        simpa [Bool.xor_comm] using hb
  · rw [ite_eq_right hA]
    refine (ite_eq_right fun hy => hA fun j hj => ?_).symm
    have hjb : j ≠ e 1 := (hj 1).symm
    rw [hy]; simp [hjb]

private def modDataWire (m p : ℕ) (i : Fin (m + 1)) (k : Fin p) :
    Fin ((m + 1) * p + (p * p + p * p)) :=
  Fin.castAdd (p * p + p * p) (quditWire (m + 1) p i k)

private def modRShift (p : ℕ) (hp : 2 ≤ p) (r : Fin p) (_hr : r.1 ≠ 1) : Fin (p - 1) :=
  if h0 : r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 - 1, by omega⟩

private def modRUnshift (p : ℕ) (hp : 2 ≤ p) (t : Fin (p - 1)) : Fin p :=
  if h0 : t.1 = 0 then ⟨0, by omega⟩ else ⟨t.1 + 1, by omega⟩

private def modCatEquiv (m p : ℕ) (hp : 2 ≤ p) :
    Fin ((m + 1) * p + (p * p + p * p)) ≃
      Fin ((m + 1) + ((p - 1) * (m + 1) + (p * p + p * p))) :=
  let M : ℕ := (m + 1) * p
  let Amod : ℕ := p * p + p * p
  let aCat : ℕ := (p - 1) * (m + 1) + Amod
  have hp_pos : 0 < p := by omega
  have hdim : M + Amod = (m + 1) + aCat := by
    dsimp only [M, aCat]
    have hp1 : 1 + (p - 1) = p := by omega
    calc
      (m + 1) * p + Amod = (m + 1) * (1 + (p - 1)) + Amod := by rw [hp1]
      _ = (m + 1) + ((p - 1) * (m + 1) + Amod) := by ring
  { toFun := fun q =>
      if hq : q.1 < M then
        let i : Fin (m + 1) :=
          ⟨q.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (mul_comm _ _))⟩
        let r : Fin p := ⟨q.1 % p, Nat.mod_lt q.1 hp_pos⟩
        if hr : r.1 = 1 then Fin.castAdd aCat i
        else Fin.natAdd (m + 1) (Fin.castAdd Amod ⟨i.1 * (p - 1) + (modRShift p hp r hr).1, by
          have hmul : (i.1 + 1) * (p - 1) ≤ (m + 1) * (p - 1) :=
            Nat.mul_le_mul_right (p - 1) i.isLt
          rw [Nat.add_mul, one_mul, mul_comm (m + 1) (p - 1)] at hmul
          have := (modRShift p hp r hr).isLt; omega⟩)
      else Fin.natAdd (m + 1) (Fin.natAdd ((p - 1) * (m + 1)) ⟨q.1 - M, by omega⟩)
    invFun := fun w =>
      if hw1 : w.1 < m + 1 then modDataWire m p ⟨w.1, hw1⟩ ⟨1, by omega⟩
      else if hw2 : w.1 - (m + 1) < (p - 1) * (m + 1) then
        let idx := w.1 - (m + 1)
        let i : Fin (m + 1) := ⟨idx / (p - 1), Nat.div_lt_of_lt_mul hw2⟩
        let t : Fin (p - 1) := ⟨idx % (p - 1), Nat.mod_lt idx (by omega)⟩
        modDataWire m p i (modRUnshift p hp t)
      else Fin.natAdd M ⟨w.1 - (m + 1) - (p - 1) * (m + 1), by omega⟩
    left_inv := fun q => by
      dsimp only
      by_cases hq : q.1 < M
      · rw [dite_eq_left hq]
        set i : Fin (m + 1) :=
          ⟨q.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (mul_comm _ _))⟩
        set r : Fin p := ⟨q.1 % p, Nat.mod_lt q.1 hp_pos⟩
        by_cases hr : r.1 = 1
        · have hi_lt : (Fin.castAdd aCat i).1 < m + 1 := i.isLt
          rw [dite_eq_left hr, dite_eq_left hi_lt]
          apply Fin.ext
          simp only [modDataWire, Fin.val_castAdd, quditWire_val]
          have hdm := Nat.div_add_mod q.1 p
          have hr1 : q.1 % p = 1 := hr
          rw [mul_comm] at hdm; omega
        · rw [dite_eq_right hr, dite_eq_right (by simp; omega)]
          have hidx_lt : i.1 * (p - 1) + (modRShift p hp r hr).1 < (p - 1) * (m + 1) := by
            have hmul : (i.1 + 1) * (p - 1) ≤ (m + 1) * (p - 1) :=
              Nat.mul_le_mul_right (p - 1) i.isLt
            rw [Nat.add_mul, one_mul, mul_comm (m + 1) (p - 1)] at hmul
            have := (modRShift p hp r hr).isLt; omega
          have hlt2 : (Fin.natAdd (m + 1) (Fin.castAdd Amod
              (⟨i.1 * (p - 1) + (modRShift p hp r hr).1, hidx_lt⟩ :
                Fin ((p - 1) * (m + 1))))).1 - (m + 1) < (p - 1) * (m + 1) := by
            simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_sub_cancel_left]
            exact hidx_lt
          rw [dite_eq_left hlt2]
          apply Fin.ext
          simp only [modDataWire, Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left,
            quditWire_val]
          have hp1_pos : 0 < p - 1 := by omega
          have hdiv : (i.1 * (p - 1) + (modRShift p hp r hr).1) / (p - 1) = i.1 := by
            rw [mul_comm i.1 (p - 1), Nat.mul_add_div hp1_pos,
              Nat.div_eq_of_lt (modRShift p hp r hr).isLt, add_zero]
          have hmod : (i.1 * (p - 1) + (modRShift p hp r hr).1) % (p - 1) =
              (modRShift p hp r hr).1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (modRShift p hp r hr).isLt]
          have hru : (modRUnshift p hp ⟨(i.1 * (p - 1) + (modRShift p hp r hr).1) % (p - 1),
              Nat.mod_lt _ hp1_pos⟩).1 = r.1 := by
            have hfin : (⟨(i.1 * (p - 1) + (modRShift p hp r hr).1) % (p - 1),
                Nat.mod_lt _ hp1_pos⟩ : Fin (p - 1)) = modRShift p hp r hr := Fin.ext hmod
            rw [hfin]
            dsimp only [modRUnshift, modRShift]
            by_cases hr0 : r.1 = 0
            · rw [dite_eq_left hr0, dite_eq_left rfl]; exact hr0.symm
            · rw [dite_eq_right hr0, dite_eq_right (by dsimp only; omega)]; dsimp only; omega
          rw [hdiv, hru]
          have hdm := Nat.div_add_mod q.1 p; rw [mul_comm] at hdm; omega
      · rw [dite_eq_right hq, dite_eq_right (by simp; omega), dite_eq_right (by simp)]
        apply Fin.ext; simp only [Fin.val_natAdd]; omega
    right_inv := fun w => by
      dsimp only
      by_cases hw1 : w.1 < m + 1
      · rw [dite_eq_left hw1]
        have hltM : (modDataWire m p ⟨w.1, hw1⟩ ⟨1, by omega⟩).1 < M :=
          (quditWire (m + 1) p _ _).isLt
        rw [dite_eq_left hltM]
        have hdiv : (w.1 * p + 1) / p = w.1 := by
          rw [mul_comm w.1 p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : 1 < p),
            add_zero]
        have hmod : (w.1 * p + 1) % p = 1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
        rw [dite_eq_left (by simpa [modDataWire, quditWire_val] using hmod)]
        apply Fin.ext; simp only [Fin.val_castAdd, modDataWire, quditWire_val, hdiv]
      · rw [dite_eq_right hw1]
        by_cases hw2 : w.1 - (m + 1) < (p - 1) * (m + 1)
        · rw [dite_eq_left hw2]
          set idx := w.1 - (m + 1)
          set i : Fin (m + 1) := ⟨idx / (p - 1), Nat.div_lt_of_lt_mul hw2⟩
          set t : Fin (p - 1) := ⟨idx % (p - 1), Nat.mod_lt idx (by omega)⟩
          have hltM : (modDataWire m p i (modRUnshift p hp t)).1 < M :=
            (quditWire (m + 1) p _ _).isLt
          rw [dite_eq_left hltM]
          have hdiv : (i.1 * p + (modRUnshift p hp t).1) / p = i.1 := by
            rw [mul_comm i.1 p, Nat.mul_add_div hp_pos,
              Nat.div_eq_of_lt (modRUnshift p hp t).isLt, add_zero]
          have hmod : (i.1 * p + (modRUnshift p hp t).1) % p = (modRUnshift p hp t).1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (modRUnshift p hp t).isLt]
          have hne1 : (modRUnshift p hp t).1 ≠ 1 := by
            dsimp only [modRUnshift]; split_ifs <;> dsimp only <;> omega
          rw [dite_eq_right (by simpa [modDataWire, quditWire_val, hmod] using hne1)]
          apply Fin.ext
          simp only [Fin.val_natAdd, Fin.val_castAdd, modDataWire, quditWire_val, hdiv, hmod]
          have hrs : (modRShift p hp (modRUnshift p hp t) hne1).1 = t.1 := by
            dsimp only [modRShift]
            by_cases ht0 : t.1 = 0
            · have h0 : (modRUnshift p hp t).1 = 0 := by
                dsimp only [modRUnshift]; rw [dite_eq_left ht0]
              rw [dite_eq_left h0]; exact ht0.symm
            · have h1 : (modRUnshift p hp t).1 = t.1 + 1 := by
                dsimp only [modRUnshift]; rw [dite_eq_right ht0]
              have hne0 : (modRUnshift p hp t).1 ≠ 0 := by omega
              rw [dite_eq_right hne0]; dsimp only; omega
          have hmod_eq (h1 : (modRUnshift p hp t).1 < p)
              (h2 : (⟨(modRUnshift p hp t).1, h1⟩ : Fin p).1 ≠ 1) :
              (modRShift p hp ⟨(modRUnshift p hp t).1, h1⟩ h2).1 = t.1 := hrs
          rw [hmod_eq (modRUnshift p hp t).isLt hne1]; dsimp only [i, t, idx]
          have hdm := Nat.div_add_mod (w.1 - (m + 1)) (p - 1); rw [mul_comm] at hdm; omega
        · rw [dite_eq_right hw2, dite_eq_right (by simp)]
          apply Fin.ext; simp only [Fin.val_natAdd]; omega }

private theorem modCatEquiv_dataWire_one {m p : ℕ} (hp : 2 ≤ p) (i : Fin (m + 1)) :
    modCatEquiv m p hp (modDataWire m p i ⟨1, by omega⟩) =
      Fin.castAdd ((p - 1) * (m + 1) + (p * p + p * p)) i := by
  have hp_pos : 0 < p := by omega
  have hltM : (modDataWire m p i ⟨1, by omega⟩).1 < (m + 1) * p :=
    (quditWire (m + 1) p _ _).isLt
  have hdiv : (i.1 * p + 1) / p = i.1 := by
    rw [mul_comm i.1 p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : 1 < p), add_zero]
  have hmod : (i.1 * p + 1) % p = 1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
  dsimp only [modCatEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_left hltM, dite_eq_left (by simpa [modDataWire, quditWire_val] using hmod)]
  apply Fin.ext; simp only [Fin.val_castAdd, modDataWire, quditWire_val, hdiv]

private theorem modCatEquiv_dataWire_zero {m p : ℕ} (hp : 2 ≤ p) (i : Fin (m + 1)) :
    modCatEquiv m p hp (modDataWire m p i ⟨0, by omega⟩) =
      Fin.natAdd (m + 1) (Fin.castAdd (p * p + p * p) ⟨i.1 * (p - 1), by
        have hmul : (i.1 + 1) * (p - 1) ≤ (m + 1) * (p - 1) :=
          Nat.mul_le_mul_right (p - 1) i.isLt
        rw [Nat.add_mul, one_mul, mul_comm (m + 1) (p - 1)] at hmul; omega⟩) := by
  have hp_pos : 0 < p := by omega
  have hltM : (modDataWire m p i ⟨0, by omega⟩).1 < (m + 1) * p :=
    (quditWire (m + 1) p _ _).isLt
  have hdiv : (i.1 * p + 0) / p = i.1 := by rw [add_zero, Nat.mul_div_cancel _ hp_pos]
  dsimp only [modCatEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_left hltM, dite_eq_right (by simp [modDataWire, quditWire_val])]
  apply Fin.ext
  simp only [Fin.val_natAdd, Fin.val_castAdd, modDataWire, quditWire_val, hdiv, modRShift]
  rw [dite_eq_left (by simp)]; simp

private theorem modCatEquiv_ge_of_ne_one {m p : ℕ} (hp : 2 ≤ p) (i : Fin (m + 1))
    (r : Fin p) (hr1 : r.1 ≠ 1) :
    m + 1 ≤ (modCatEquiv m p hp (modDataWire m p i r)).1 := by
  have hltM : (modDataWire m p i r).1 < (m + 1) * p := (quditWire (m + 1) p _ _).isLt
  have hmod : (modDataWire m p i r).1 % p = r.1 := by
    simp only [modDataWire, Fin.val_castAdd, quditWire_val]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  dsimp only [modCatEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_left hltM, dite_eq_right (by simpa [hmod] using hr1)]; simp

private theorem modCatEquiv_ge_of_not_lt {m p : ℕ} (hp : 2 ≤ p)
    (q : Fin ((m + 1) * p + (p * p + p * p))) (hq : ¬q.1 < (m + 1) * p) :
    m + 1 ≤ (modCatEquiv m p hp q).1 := by
  dsimp only [modCatEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_right hq]; simp

private theorem exists_catCopy_of_encoded_quditFanout {p m dE sE : ℕ} (hp : 2 ≤ p) [NeZero p]
    {Ccnot : LayeredCircuit 2} (hCcnot_over : Ccnot.IsOver (qncModGates p))
    (hCcnot_mat : Ccnot.matrix = Gate.cnot)
    {encFanoutCircuit : LayeredCircuit ((m + 1) * p + (p * p + p * p))}
    (hencFan_d : encFanoutCircuit.depth ≤ dE)
    (hencFan_s : encFanoutCircuit.size ≤ sE * (m + 1))
    (hencFan_over : encFanoutCircuit.IsOver (qncModGates p))
    (hencFanout_eval : ∀ x : Fin (m + 1) → ZMod p,
      encFanoutCircuit.eval (embedZero (ket (oneHotTuple (m + 1) p x))) =
        embedZero (ket (oneHotTuple (m + 1) p (quditFanoutPerm m p x)))) :
    ∃ Ccat : LayeredCircuit ((m + 1) + ((p - 1) * (m + 1) + (p * p + p * p))),
      Ccat.depth ≤ dE + 2 * Ccnot.depth ∧
      Ccat.size ≤ (sE + 2 * Ccnot.size) * (m + 1) ∧
      Ccat.IsOver (qncModGates p) ∧
      ImplementsCatCopy (m + 1) ((p - 1) * (m + 1) + (p * p + p * p)) Ccat := by
  classical
  have : Fact (1 < p) := ⟨by omega⟩
  have hp_pos : 0 < p := by omega
  let M : ℕ := (m + 1) * p
  let Amod : ℕ := p * p + p * p
  let aCat : ℕ := (p - 1) * (m + 1) + Amod
  let catEquiv := modCatEquiv m p hp
  let dataWire := modDataWire m p
  let pairEmb (i : Fin (m + 1)) : Fin 2 ↪ Fin ((m + 1) + aCat) :=
    ⟨fun b => if b = 0 then catEquiv (dataWire i ⟨1, by omega⟩)
      else catEquiv (dataWire i ⟨0, hp_pos⟩),
    fun b₁ b₂ h => by
      dsimp only at h
      fin_cases b₁ <;> fin_cases b₂
      · rfl
      · exfalso
        have h1 := catEquiv.injective h
        have hr := (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ h1)).2
        have := congrArg Fin.val hr; simp at this
      · exfalso
        have h1 := catEquiv.injective h
        have hr := (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ h1)).2
        have := congrArg Fin.val hr; simp at this
      · rfl⟩
  have hpairEmb_apply (i : Fin (m + 1)) (b : Fin 2) :
      pairEmb i b = if b = 0 then catEquiv (dataWire i ⟨1, by omega⟩)
        else catEquiv (dataWire i ⟨0, hp_pos⟩) := rfl
  let xOnZeroAll : LayeredCircuit ((m + 1) + aCat) :=
    LayeredCircuit.ofSingles
      ((List.finRange (m + 1)).map fun i =>
        ⟨1, Gate.not, ⟨fun _ => catEquiv (dataWire i ⟨0, hp_pos⟩),
          fun a b _ => Subsingleton.elim a b⟩⟩)
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl)
  let cnotAll : LayeredCircuit ((m + 1) + aCat) :=
    LayeredCircuit.parallelCopies Ccnot ((List.finRange (m + 1)).map pairEmb) (by
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 1)).imp fun {i₁ i₂} hi b₁ b₂ h => ?_
      rw [hpairEmb_apply, hpairEmb_apply] at h
      split_ifs at h <;>
        exact hi (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).1)
  let Ccat : LayeredCircuit ((m + 1) + aCat) :=
    LayeredCircuit.seq
      [Ccnot.mapWires (pairEmb 0),
       xOnZeroAll,
       encFanoutCircuit.mapWires catEquiv.toEmbedding,
       xOnZeroAll,
       cnotAll]
  have hCcat_d : Ccat.depth ≤ dE + 2 * Ccnot.depth := by
    have hcnotAll_d : cnotAll.depth ≤ Ccnot.depth :=
      LayeredCircuit.depth_parallelCopies_le _ _ _
    simp only [Ccat, xOnZeroAll, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_ofSingles]
    omega
  have hCcat_s : Ccat.size ≤ (sE + 2 * Ccnot.size) * (m + 1) := by
    have hcnotAll_s : cnotAll.size = (m + 1) * Ccnot.size := by
      simp [cnotAll, LayeredCircuit.size_parallelCopies]
    simp only [Ccat, xOnZeroAll, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_add, LayeredCircuit.size_mapWires,
      LayeredCircuit.size_ofSingles, hcnotAll_s]
    have h1 : Ccnot.size ≤ (m + 1) * Ccnot.size := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    calc
      Ccnot.size + (encFanoutCircuit.size + (m + 1) * Ccnot.size)
          ≤ (m + 1) * Ccnot.size + (sE * (m + 1) + (m + 1) * Ccnot.size) := by omega
      _ = (sE + 2 * Ccnot.size) * (m + 1) := by ring
  have hCcat_over : Ccat.IsOver (qncModGates p) := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact LayeredCircuit.isOver_mapWires _ hCcnot_over
    · exact LayeredCircuit.isOver_ofSingles _ _ _
    · exact LayeredCircuit.isOver_mapWires _ hencFan_over
    · exact LayeredCircuit.isOver_ofSingles _ _ _
    · exact LayeredCircuit.isOver_parallelCopies hCcnot_over _ _
  have hxOnZero_ket (w : Fin ((m + 1) + aCat) → Bool) :
      xOnZeroAll.eval (ket w) =
        ket (fun q => if ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) =
          q then !w q else w q) := by
    have hnot_g (q₀ : Fin ((m + 1) + aCat)) (u : Fin ((m + 1) + aCat) → Bool) :
        (⟨1, Gate.not, ⟨fun _ => q₀, fun a b _ => Subsingleton.elim a b⟩⟩ :
          PlacedGate ((m + 1) + aCat)).eval (ket u) = ket (Function.update u q₀ (!u q₀)) := by
      have hgw (i : Fin 1) :
          (⟨1, Gate.not, ⟨fun _ => q₀, fun a b _ => Subsingleton.elim a b⟩⟩ :
            PlacedGate ((m + 1) + aCat)).wires i = q₀ := rfl
      ext y
      rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single u]
      · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, ket_apply, Gate.not_apply]
        simp only [Function.comp_def, hgw]
        by_cases hy : y = Function.update u q₀ (!u q₀)
        · subst hy
          rw [ite_eq_left rfl,
            ite_eq_left (fun j hj => Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _),
            ite_eq_left (funext fun _ => by simp)]
        · rw [ite_eq_right hy]
          by_cases hoff : ∀ j, (¬∃ _ : Fin 1, q₀ = j) → y j = u j
          · rw [ite_eq_left hoff]
            refine ite_eq_right fun h => hy (funext fun j => ?_)
            by_cases hj : j = q₀
            · subst hj; simpa using congrFun h 0
            · rw [Function.update_of_ne hj]; exact hoff j fun ⟨_, hq⟩ => hj hq.symm
          · rw [ite_eq_right hoff]
      · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlist : ∀ (is : List (Fin (m + 1))) (hnd : is.Nodup) (u : Fin ((m + 1) + aCat) → Bool),
        Circuit.eval (is.map fun i =>
          (⟨1, Gate.not, ⟨fun _ => catEquiv (dataWire i ⟨0, hp_pos⟩),
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate ((m + 1) + aCat))) (ket u) =
        ket (fun q => if ∃ i ∈ is, catEquiv (dataWire i ⟨0, hp_pos⟩) = q then !u q else u q) := by
      intro is
      induction is with
      | nil => intro _ u; simp
      | cons i rest ih =>
        intro hnd u
        obtain ⟨hinot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, Circuit.eval_cons, hnot_g, ih hnd']
        congr 1; funext q
        by_cases hq : q = catEquiv (dataWire i ⟨0, hp_pos⟩)
        · subst hq
          have hnotR : ¬∃ j ∈ rest, catEquiv (dataWire j ⟨0, hp_pos⟩) =
              catEquiv (dataWire i ⟨0, hp_pos⟩) := by
            rintro ⟨j, hj, h⟩
            exact hinot ((quditWire_inj (m +
              1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).1 ▸ hj)
          rw [ite_eq_right hnotR, Function.update_self, ite_eq_left ⟨i, List.mem_cons_self, rfl⟩]
        · have hiff : (∃ j ∈ rest, catEquiv (dataWire j ⟨0, hp_pos⟩) = q) ↔
              (∃ j ∈ i :: rest, catEquiv (dataWire j ⟨0, hp_pos⟩) = q) :=
            ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, fun ⟨j, hj, h⟩ =>
              (List.mem_cons.mp hj).elim (fun hEq => absurd (hEq ▸ h).symm hq) fun hr => ⟨j, hr, h⟩⟩
          rw [Function.update_of_ne hq, if_congr hiff rfl rfl]
    rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles,
      hlist (List.finRange (m + 1)) (List.nodup_finRange _) w]
    congr 1; funext q
    exact if_congr ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, List.mem_finRange i, h⟩⟩ rfl rfl
  have hcnot_pair_ket (i : Fin (m + 1)) (w : Fin ((m + 1) + aCat) → Bool) :
      (Ccnot.mapWires (pairEmb i)).eval (ket w) =
        ket (Function.update w (catEquiv (dataWire i ⟨0, hp_pos⟩))
          (w (catEquiv (dataWire i ⟨0, hp_pos⟩)) ^^ w (catEquiv (dataWire i ⟨1, by omega⟩)))) :=
    eval_cnot_emb_ket hCcnot_mat (pairEmb i) w
  have hcnotAll_ket (w : Fin ((m + 1) + aCat) → Bool) :
      cnotAll.eval (ket w) =
        ket (fun q => if hq : ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
          w q ^^ w (catEquiv (dataWire hq.choose ⟨1, by omega⟩)) else w q) := by
    rw [LayeredCircuit.eval_parallelCopies_eq_seq, List.map_map]
    have hstep : ∀ (is : List (Fin (m + 1))) (hnd : is.Nodup) (u : Fin ((m + 1) + aCat) → Bool),
        (LayeredCircuit.seq (is.map fun i => Ccnot.mapWires (pairEmb i))).eval (ket u) =
          ket (fun q => if hq : ∃ i ∈ is, catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
            u q ^^ u (catEquiv (dataWire hq.choose ⟨1, by omega⟩)) else u q) := by
      intro is
      induction is with
      | nil => intro _ u; simp
      | cons i rest ih =>
        intro hnd u
        obtain ⟨hinot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, LayeredCircuit.eval_seq_cons, hcnot_pair_ket, ih hnd']
        congr 1; funext q
        have hne1 (j : Fin (m + 1)) :
            catEquiv (dataWire j ⟨1, by omega⟩) ≠ catEquiv (dataWire i ⟨0, hp_pos⟩) := fun h => by
          have hr := (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).2
          have := congrArg Fin.val hr; simp at this
        by_cases hqi : q = catEquiv (dataWire i ⟨0, hp_pos⟩)
        · subst hqi
          have hnotR : ¬∃ j ∈ rest, catEquiv (dataWire j ⟨0, hp_pos⟩) =
              catEquiv (dataWire i ⟨0, hp_pos⟩) := by
            rintro ⟨j, hj, h⟩
            exact hinot ((quditWire_inj (m +
              1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).1 ▸ hj)
          have hexC : ∃ j ∈ i :: rest, catEquiv (dataWire j ⟨0, hp_pos⟩) =
              catEquiv (dataWire i ⟨0, hp_pos⟩) := ⟨i, List.mem_cons_self, rfl⟩
          have hch : hexC.choose = i :=
            (quditWire_inj (m +
              1) p (Fin.castAdd_injective _ _ (catEquiv.injective hexC.choose_spec.2))).1
          rw [dite_eq_right hnotR, dite_eq_left hexC, hch, Function.update_self]
        · have hiff : (∃ j ∈ rest, catEquiv (dataWire j ⟨0, hp_pos⟩) = q) ↔
              (∃ j ∈ i :: rest, catEquiv (dataWire j ⟨0, hp_pos⟩) = q) :=
            ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, fun ⟨j, hj, h⟩ =>
              (List.mem_cons.mp hj).elim (fun hEq => absurd (hEq ▸ h).symm hqi) fun hr => ⟨j, hr,
                h⟩⟩
          by_cases hR : ∃ j ∈ rest, catEquiv (dataWire j ⟨0, hp_pos⟩) = q
          · have hC := hiff.mp hR
            have hch : hR.choose = hC.choose :=
              (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ (catEquiv.injective
                (hR.choose_spec.2.trans hC.choose_spec.2.symm)))).1
            rw [dite_eq_left hR, dite_eq_left hC, hch, Function.update_of_ne hqi,
              Function.update_of_ne (hne1 _)]
          · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h)),
              Function.update_of_ne hqi]
    rw [show ((List.finRange (m + 1)).map ((Ccnot.mapWires ·) ∘ pairEmb)) =
        (List.finRange (m + 1)).map (fun i => Ccnot.mapWires (pairEmb i)) from rfl,
      hstep (List.finRange (m + 1)) (List.nodup_finRange _) w]
    congr 1; funext q
    have hiff : (∃ i ∈ List.finRange (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q) ↔
        (∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q) :=
      ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, List.mem_finRange i, h⟩⟩
    by_cases h1 : ∃ i ∈ List.finRange (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q
    · have h2 := hiff.mp h1
      have hch : h1.choose = h2.choose :=
        (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ (catEquiv.injective
          (h1.choose_spec.2.trans h2.choose_spec.symm)))).1
      rw [dite_eq_left h1, dite_eq_left h2, hch]
    · rw [dite_eq_right h1, dite_eq_right (fun h => h1 (hiff.mpr h))]
  have hcat_basis (b : Bool) :
      Ccat.eval (ket (fun t : Fin ((m + 1) + aCat) => if b then decide (t.1 = 0) else false)) =
        ket (fun t : Fin ((m + 1) + aCat) => if b then decide (t.1 < m + 1) else false) := by
    let bZ : ZMod p := if b then 1 else 0
    have hbZ_val : bZ.val = if b then 1 else 0 := by
      cases b
      · simp [bZ]
      · simp only [bZ, ↓reduceIte]; exact ZMod.val_one p
    let inVec : Fin (m + 1) → ZMod p := fun i => if i = 0 then bZ else 0
    let outVec : Fin (m + 1) → ZMod p := fun _ => bZ
    have hfan_vec : quditFanoutPerm m p inVec = outVec := by
      funext i
      rw [quditFanoutPerm_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [inVec, outVec]
      · simp [inVec, outVec]
    have hmap_enc :
        (encFanoutCircuit.mapWires catEquiv.toEmbedding).eval
          (ket (inputPad M Amod (oneHotTuple (m + 1) p inVec) ∘ catEquiv.symm)) =
        ket (inputPad M Amod (oneHotTuple (m + 1) p outVec) ∘ catEquiv.symm) := by
      have hket_eq (v : Fin (m + 1) → ZMod p) :
          ket (inputPad M Amod (oneHotTuple (m + 1) p v) ∘ catEquiv.symm) =
            embedState catEquiv.toEmbedding (fun _ => false)
              (embedZero (a := Amod) (ket (oneHotTuple (m + 1) p v))) := by
        rw [embedZero_ket, embedState_ket]; congr 1; funext w
        have hw : w = catEquiv.toEmbedding (catEquiv.symm w) := (catEquiv.apply_symm_apply w).symm
        conv_rhs => rw [hw, glue_apply_emb]
        rfl
      rw [hket_eq inVec, LayeredCircuit.eval_mapWires_embedState, hencFanout_eval, hfan_vec,
        ← hket_eq outVec]
    let w0 : Fin ((m + 1) + aCat) → Bool := fun t => if b then decide (t.1 = 0) else false
    have hprep_eq :
        (fun q => if ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
            !(Function.update w0 (catEquiv (dataWire 0 ⟨0, hp_pos⟩))
              (w0 (catEquiv (dataWire 0 ⟨0, hp_pos⟩)) ^^ w0 (catEquiv (dataWire 0 ⟨1,
                by omega⟩))) q)
          else Function.update w0 (catEquiv (dataWire 0 ⟨0, hp_pos⟩))
            (w0 (catEquiv (dataWire 0 ⟨0, hp_pos⟩)) ^^ w0 (catEquiv (dataWire 0 ⟨1,
              by omega⟩))) q) =
        inputPad M Amod (oneHotTuple (m + 1) p inVec) ∘ catEquiv.symm := by
      have hw0_1 : w0 (catEquiv (dataWire 0 ⟨1, by omega⟩)) = b := by
        rw [modCatEquiv_dataWire_one hp 0]
        cases b
        · simp [w0]
        · simp [w0, -Fin.val_eq_zero_iff]
      have hw0_0 (i : Fin (m + 1)) : w0 (catEquiv (dataWire i ⟨0, hp_pos⟩)) = false := by
        rw [modCatEquiv_dataWire_zero hp i]; cases b <;> simp [w0]
      funext w
      obtain ⟨q, rfl⟩ := catEquiv.surjective w
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      by_cases hq : q.1 < M
      · rw [inputPad_apply, dite_eq_left hq]
        let i₀ : Fin (m + 1) :=
          ⟨q.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (mul_comm _ _))⟩
        let r₀ : Fin p := ⟨q.1 % p, Nat.mod_lt q.1 hp_pos⟩
        have hqeq : q = dataWire i₀ r₀ := Fin.ext (by
          simp only [dataWire, modDataWire, Fin.val_castAdd, quditWire_val, i₀, r₀]
          have := Nat.div_add_mod q.1 p; rw [mul_comm] at this; omega)
        have hfin : (⟨q.1, hq⟩ : Fin M) = quditWire (m + 1) p i₀ r₀ := Fin.ext (by
          simp only [quditWire_val, i₀, r₀]
          have := Nat.div_add_mod q.1 p; rw [mul_comm] at this; omega)
        rw [hfin, oneHotTuple_quditWire, hqeq]
        by_cases hr0 : r₀.1 = 0
        · have hr0_eq : r₀ = ⟨0, hp_pos⟩ := Fin.ext hr0
          rw [hr0_eq]
          rw [ite_eq_left ⟨i₀, rfl⟩]
          by_cases hi0 : i₀ = 0
          · rw [hi0, Function.update_self, hw0_0, hw0_1, Bool.false_xor]
            cases b <;> simp [inVec, oneHotBit_apply, bZ, ZMod.val_one]
          · have hne : catEquiv (dataWire i₀ ⟨0, hp_pos⟩) ≠ catEquiv (dataWire 0 ⟨0, hp_pos⟩) :=
              fun h => hi0 (quditWire_inj (m +
                1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).1
            rw [Function.update_of_ne hne, hw0_0]
            simp [inVec, hi0, oneHotBit_apply]
        · have hnot0 : ¬∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) =
              catEquiv (dataWire i₀ r₀) := by
            rintro ⟨i, h⟩
            have hr := (quditWire_inj (m +
              1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).2
            have := congrArg Fin.val hr; exact hr0 this.symm
          have hne0 : catEquiv (dataWire i₀ r₀) ≠ catEquiv (dataWire 0 ⟨0, hp_pos⟩) :=
            fun h => hnot0 ⟨0, h.symm⟩
          rw [ite_eq_right hnot0, Function.update_of_ne hne0]
          by_cases hr1 : r₀.1 = 1
          · have hr1_eq : r₀ = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr1_eq, modCatEquiv_dataWire_one hp i₀]
            by_cases hi0 : i₀ = 0
            · rw [hi0]
              cases b
              · simp [w0, inVec, oneHotBit_apply, bZ]
              · simp [w0, -Fin.val_eq_zero_iff, inVec, oneHotBit_apply, bZ, ZMod.val_one]
            · have hne_val : i₀.1 ≠ 0 := fun h => hi0 (Fin.ext h)
              cases b
              · simp [w0, inVec, hi0, oneHotBit_apply]
              · simp [w0, -Fin.val_eq_zero_iff, hne_val, inVec, hi0, oneHotBit_apply]
          · have hge_n : m + 1 ≤ (catEquiv (dataWire i₀ r₀)).1 :=
              modCatEquiv_ge_of_ne_one hp i₀ r₀ hr1
            have hw0_f : w0 (catEquiv (dataWire i₀ r₀)) = false := by
              cases b
              · simp [w0]
              · simp only [w0, ↓reduceIte, decide_eq_false_iff_not]; omega
            rw [hw0_f, oneHotBit_apply]
            by_cases hi0 : i₀ = 0
            · rw [hi0]; simp only [inVec, ↓reduceIte, hbZ_val]
              cases b <;> simp [hr0, hr1]
            · simp [inVec, hi0, hr0]
      · rw [inputPad_apply, dite_eq_right hq]
        have hnot0 : ¬∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = catEquiv q := by
          rintro ⟨i, h⟩; have hq' := catEquiv.injective h
          exact hq (hq' ▸ (quditWire (m + 1) p i ⟨0, hp_pos⟩).isLt)
        have hne0 : catEquiv q ≠ catEquiv (dataWire 0 ⟨0, hp_pos⟩) := fun h => hnot0 ⟨0, h.symm⟩
        rw [ite_eq_right hnot0, Function.update_of_ne hne0]
        have hge_n : m + 1 ≤ (catEquiv q).1 := modCatEquiv_ge_of_not_lt hp q hq
        cases b
        · simp [w0]
        · simp only [w0, ↓reduceIte, decide_eq_false_iff_not]; omega
    have huncomp_eq :
        (fun q =>
          if hq : ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
            (if ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
              !(inputPad M Amod (oneHotTuple (m + 1) p outVec) (catEquiv.symm q))
            else inputPad M Amod (oneHotTuple (m + 1) p outVec) (catEquiv.symm q)) ^^
            (if ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) =
                catEquiv (dataWire hq.choose ⟨1, by omega⟩) then
              !(inputPad M Amod (oneHotTuple (m + 1) p outVec)
                (catEquiv.symm (catEquiv (dataWire hq.choose ⟨1, by omega⟩))))
            else inputPad M Amod (oneHotTuple (m + 1) p outVec)
              (catEquiv.symm (catEquiv (dataWire hq.choose ⟨1, by omega⟩))))
          else if ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = q then
            !(inputPad M Amod (oneHotTuple (m + 1) p outVec) (catEquiv.symm q))
          else inputPad M Amod (oneHotTuple (m + 1) p outVec) (catEquiv.symm q)) =
        fun t : Fin ((m + 1) + aCat) => if b then decide (t.1 < m + 1) else false := by
      funext w
      obtain ⟨q, rfl⟩ := catEquiv.surjective w
      rw [Equiv.symm_apply_apply]
      by_cases hq : q.1 < M
      · let i₀ : Fin (m + 1) :=
          ⟨q.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (mul_comm _ _))⟩
        let r₀ : Fin p := ⟨q.1 % p, Nat.mod_lt q.1 hp_pos⟩
        have hqeq : q = dataWire i₀ r₀ := Fin.ext (by
          simp only [dataWire, modDataWire, Fin.val_castAdd, quditWire_val, i₀, r₀]
          have := Nat.div_add_mod q.1 p; rw [mul_comm] at this; omega)
        have hfin : (⟨q.1, hq⟩ : Fin M) = quditWire (m + 1) p i₀ r₀ := Fin.ext (by
          simp only [quditWire_val, i₀, r₀]
          have := Nat.div_add_mod q.1 p; rw [mul_comm] at this; omega)
        by_cases hr0 : r₀.1 = 0
        · have hr0_eq : r₀ = ⟨0, hp_pos⟩ := Fin.ext hr0
          rw [hr0_eq] at hqeq hfin
          have hex : ∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = catEquiv q :=
            ⟨i₀, by rw [hqeq]⟩
          have hch : hex.choose = i₀ :=
            (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ (catEquiv.injective
              (hex.choose_spec.trans (congrArg catEquiv hqeq))))).1
          have hnot1 : ¬∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) =
              catEquiv (dataWire i₀ ⟨1, by omega⟩) := by
            rintro ⟨i, h⟩
            have hr := (quditWire_inj (m +
              1) p (Fin.castAdd_injective _ _ (catEquiv.injective h))).2
            have := congrArg Fin.val hr; simp at this
          have hlt1 : (dataWire i₀ ⟨1, by omega⟩).1 < M :=
            (quditWire (m + 1) p i₀ ⟨1, by omega⟩).isLt
          rw [dite_eq_left hex, ite_eq_left hex, hch, ite_eq_right hnot1, Equiv.symm_apply_apply,
            inputPad_apply, dite_eq_left hq, hfin, oneHotTuple_quditWire,
            inputPad_apply, dite_eq_left hlt1]
          have hfin1 : (⟨(dataWire i₀ ⟨1, by omega⟩).1, hlt1⟩ : Fin M) =
              quditWire (m + 1) p i₀ ⟨1, by omega⟩ := Fin.ext rfl
          have hcat_q : catEquiv q = catEquiv (dataWire i₀ ⟨0, hp_pos⟩) := congrArg catEquiv hqeq
          rw [hfin1, oneHotTuple_quditWire, hcat_q, modCatEquiv_dataWire_zero hp i₀]
          cases b
          · simp [outVec, oneHotBit_apply, bZ]
          · simp [outVec, oneHotBit_apply, bZ, ZMod.val_one]; omega
        · have hnot0 : ¬∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = catEquiv q := by
            rintro ⟨i, h⟩
            have hq' := catEquiv.injective h; rw [hqeq] at hq'
            have hr := (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ hq')).2
            have := congrArg Fin.val hr; exact hr0 this.symm
          rw [dite_eq_right hnot0, ite_eq_right hnot0, inputPad_apply, dite_eq_left hq, hfin,
            oneHotTuple_quditWire, hqeq]
          by_cases hr1 : r₀.1 = 1
          · have hr1_eq : r₀ = ⟨1, by omega⟩ := Fin.ext hr1
            have hi_lt : i₀.1 < m + 1 := i₀.isLt
            rw [hr1_eq, modCatEquiv_dataWire_one hp i₀]
            cases b
            · simp [outVec, oneHotBit_apply, bZ]
            · simp [outVec, oneHotBit_apply, bZ, ZMod.val_one, hi_lt]
          · have hge_n : m + 1 ≤ (catEquiv (dataWire i₀ r₀)).1 :=
              modCatEquiv_ge_of_ne_one hp i₀ r₀ hr1
            have hnot_lt : ¬((catEquiv (dataWire i₀ r₀)).1 < m + 1) := by omega
            cases b
            · simp [outVec, oneHotBit_apply, bZ, hr0]
            · simp [outVec, oneHotBit_apply, bZ, ZMod.val_one, hr1, hnot_lt]
      · have hnot0 : ¬∃ i : Fin (m + 1), catEquiv (dataWire i ⟨0, hp_pos⟩) = catEquiv q := by
          rintro ⟨i, h⟩; have hq' := catEquiv.injective h
          exact hq (hq' ▸ (quditWire (m + 1) p i ⟨0, hp_pos⟩).isLt)
        rw [dite_eq_right hnot0, ite_eq_right hnot0, inputPad_apply, dite_eq_right hq]
        have hnot_lt : ¬((catEquiv q).1 < m + 1) := by
          have : m + 1 ≤ (catEquiv q).1 := modCatEquiv_ge_of_not_lt hp q hq; omega
        cases b <;> simp [hnot_lt]
    simp only [Ccat, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    change cnotAll.eval (xOnZeroAll.eval ((encFanoutCircuit.mapWires catEquiv.toEmbedding).eval
      (xOnZeroAll.eval ((Ccnot.mapWires (pairEmb 0)).eval (ket w0))))) = _
    rw [hcnot_pair_ket, hxOnZero_ket, hprep_eq, hmap_enc, hxOnZero_ket, hcnotAll_ket]
    simp only [Function.comp_apply]
    rw [huncomp_eq]
  refine ⟨Ccat, hCcat_d, hCcat_s, hCcat_over, (implementsCatCopy_iff_basis Ccat).mpr ?_⟩
  exact ⟨by simpa using hcat_basis false, by simpa using hcat_basis true⟩

/-- For every `p ≥ 2`, there exist constant-depth, linear-size, linear-ancilla circuits over
`qncModGates p` implementing `fanoutGate n` exactly (`main.tex:488-543`). -/
theorem exists_exact_fanout_over_qncMod {p : ℕ} (hp : 2 ≤ p) :
    ∃ (dF sF aF : ℕ), ∀ n : ℕ,
      ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
        a ≤ aF * (n + 1) ∧ C.depth ≤ dF ∧ C.size ≤ sF * (n + 1) ∧
        C.IsOver (qncModGates p) ∧ ExactImplements (fanoutGate n) C := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨dE, sE, hEnc⟩ := exists_exact_encoded_quditFanout hp
  have hStar : StarClosed (qncModGates p) := starClosed_qncModGates p
  have hCNOT_mod : HasCNOT (qncModGates p) :=
    hasCNOT_of_qncGates_subset (qncGates_subset_qncModGates p)
  obtain ⟨Ccnot, hCcnot_over, hCcnot_mat⟩ := hasCNOT_iff.mp hCNOT_mod
  let dCat : ℕ := dE + 2 * Ccnot.depth
  let sCat : ℕ := sE + 2 * Ccnot.size
  let dF : ℕ := max 1 (2 * dCat + Ccnot.depth)
  let sF : ℕ := max 1 (2 * sCat + Ccnot.size)
  let aF : ℕ := 1 + p + 2 * p * p
  refine ⟨dF, sF, aF, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, LayeredCircuit.singleGate ⟨1, fanoutGate 0, Function.Embedding.refl _⟩,
      by omega, by simp [dF], by simp [sF],
      LayeredCircuit.isOver_singleGate
        (qncGates_subset_qncModGates p (mem_qncGates_iff.mpr (Or.inl rfl))),
      exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv]
    congr 2; apply Subtype.ext; ext y x
    rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
      ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]
    rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨encFanoutCircuit, hencFan_d, hencFan_s, hencFan_over, hencFanout_eval⟩ := hEnc m
  obtain ⟨Ccat, hCcat_d, hCcat_s, hCcat_over, hCat⟩ :=
    exists_catCopy_of_encoded_quditFanout hp hCcnot_over hCcnot_mat
      hencFan_d hencFan_s hencFan_over hencFanout_eval
  obtain ⟨hD_d, hD_s, hD_over, hD_par⟩ :=
    parityOfCatCopy_spec (Nat.succ_pos m) hStar hCcnot_over hCcnot_mat hCcat_over hCat
  obtain ⟨hF_d, hF_s, hF_over, hF_ex⟩ := exactImplements_fanout_of_parity hD_par
  refine ⟨m + ((p - 1) * (m + 1) + (p * p + p * p)), _, ?_, ?_, ?_,
    hF_over (qncModGates p) hD_over, hF_ex⟩
  · dsimp only [aF]
    have h1 : (p - 1) * (m + 1) ≤ p * (m + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : p * p + p * p ≤ 2 * p * p * (m + 1 + 1) := by
      have : p * p + p * p = 2 * p * p := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    calc
      m + ((p - 1) * (m + 1) + (p * p + p * p))
          ≤ (m + 1 + 1) + p * (m + 1 + 1) + 2 * p * p * (m + 1 + 1) := by omega
      _ = (1 + p + 2 * p * p) * (m + 1 + 1) := by ring
  · dsimp only [dF, dCat]; omega
  · rw [hF_s, hD_s]
    have hsF_ge : 2 * sCat + Ccnot.size ≤ sF := le_max_right _ _
    have hc_le : (m + 1) * Ccnot.size ≤ Ccnot.size * (m + 1 + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hcat_le : 2 * Ccat.size ≤ 2 * sCat * (m + 1 + 1) := by
      calc
        2 * Ccat.size ≤ 2 * (sCat * (m + 1)) := Nat.mul_le_mul_left 2 hCcat_s
        _ = 2 * sCat * (m + 1) := by ring
        _ ≤ 2 * sCat * (m + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      2 * Ccat.size + (m + 1) * Ccnot.size
          ≤ 2 * sCat * (m + 1 + 1) + Ccnot.size * (m + 1 + 1) := Nat.add_le_add hcat_le hc_le
      _ = (2 * sCat + Ccnot.size) * (m + 1 + 1) := by ring
      _ ≤ sF * (m + 1 + 1) := Nat.mul_le_mul_right _ hsF_ge

/-! ### Complexity-Class Collapses (`main.tex:116-118, 446-456, 545-550`) -/

private theorem sim_qncWfGate_over_qncMod {p : ℕ} (hp : 2 ≤ p) :
    ∃ (dF sF aF : ℕ), ∀ {k : ℕ} (U : Gate k),
      (⟨k, U⟩ : Σ k, Gate k) ∈ qncWfGates →
        ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
          a ≤ aF * k ∧ C.depth ≤ max 1 dF ∧ C.size ≤ max 1 (sF * k) ∧
          C.IsOver (qncModGates p) ∧ ExactImplements U C := by
  obtain ⟨dF, sF, aF, hF⟩ := exists_exact_fanout_over_qncMod hp
  refine ⟨dF, sF, aF, fun {k} U hU => ?_⟩
  rcases hU with hqnc | ⟨n, hEq⟩
  · refine ⟨0, LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩, by omega,
      by simp, by simp,
      LayeredCircuit.isOver_singleGate (qncGates_subset_qncModGates p hqnc),
      exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv]
    congr 2; apply Subtype.ext; ext y x
    rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
      ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
  · cases hEq
    obtain ⟨a, C, ha, hd, hs, hB, hEx⟩ := hF n
    exact ⟨a, C, ha, hd.trans (le_max_right _ _), hs.trans (le_max_right _ _), hB, hEx⟩

/-- `QNC^i_{wf} ⊆ QNC^i[p]` for every integer `p ≥ 2` and every `i : ℕ`. -/
theorem qncWf_subset_qncMod {p : ℕ} (hp : 2 ≤ p) (i : ℕ) : QNCwf i ⊆ QNCMod p i := by
  obtain ⟨dF, sF, aF, hsim⟩ := sim_qncWfGate_over_qncMod hp
  refine exactClass_subset_of_exact_gate_sim
    (hasCNOT_of_qncGates_subset (qncGates_subset_qncModGates p))
    (max 1 dF) (fun k => max 1 (sF * k)) (fun k => aF * k)
    (isPolyBounded_iff.mpr ⟨max 1 sF, 1, fun k => by
      simp only [pow_one]; rcases le_or_gt 1 sF with h | h
      · rw [max_eq_right h]
        rcases eq_or_ne k 0 with rfl | hk
        · simp; omega
        · have : 1 ≤ sF * k := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk)
          rw [max_eq_right this]; nlinarith
      · have hs0 : sF = 0 := by omega
        subst hs0; simp⟩)
    (isPolyBounded_iff.mpr ⟨aF, 1, fun k => by simp; nlinarith⟩) hsim i

/-- **Theorem `NCMOD` (`main.tex:450-452`, generalized to all integers `p ≥ 2` and all `i : ℕ`)**:
`QNC^i[p] = QNC^i_{wf}` for every `p ≥ 2` and `i : ℕ`. -/
theorem theorem_ncmod {p : ℕ} (hp : 2 ≤ p) (i : ℕ) : QNCMod p i = QNCwf i :=
  Set.Subset.antisymm (qncMod_subset_qncWf p i) (qncWf_subset_qncMod hp i)

/-- **Theorem 4.6 of `[qacc]` (`main.tex:446-448`)**: `QAC^i[p] = QAC^i_{wf}` for every `p ≥ 2`. -/
theorem theorem_qacMod_eq_qacWf {p : ℕ} (hp : 2 ≤ p) (i : ℕ) : QACMod p i = QACwf i := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (qacMod_subset_qncWf p i).trans (qacWf_eq_qncWf i).symm.subset
  · rw [qacWf_eq_qncWf i]
    exact (qncWf_subset_qncMod hp i).trans (ExactClass.mono (qncModGates_subset_qacModGates p) i)

/-- **Five-way collapse (`main.tex:455`)**: for all `p, q ≥ 2` and all `i : ℕ`,
`QNC^i[p] = QNC^i_{wf} = QAC^i_{wf} = QAC^i[q] = QTC^i_{wf}`. -/
theorem constant_depth_collapse_five {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (i : ℕ) :
    QNCMod p i = QNCwf i ∧
    QNCwf i = QACwf i ∧
    QACwf i = QACMod q i ∧
    QACMod q i = QTCwf i := by
  have h1 := theorem_ncmod hp i
  have h2 := (qacWf_eq_qncWf i).symm
  have h3 := (theorem_qacMod_eq_qacWf hq i).symm
  have h4 := qtcWf_eq_qncWf i
  refine ⟨h1, h2, h3, ?_⟩
  rw [← h3, ← h2, ← h4]

/-- **Corollary (`main.tex:545-550`)**: `QNC^0[a] = QNC^0_{wf}` for every `a > 1`. -/
theorem corollary_qncMod_gt_one {a : ℕ} (ha : 1 < a) : QNCMod a 0 = QNCwf 0 :=
  theorem_ncmod ha 0

/-- **Theorem 3 (`main.tex:116-118`)**: `QNC^0[p] = QNC^0_{wf}` for all `p ≥ 2` (in particular
all primes `p`). -/
theorem theorem_intro_mod {p : ℕ} (hp : 2 ≤ p) : QNCMod p 0 = QNCwf 0 :=
  theorem_ncmod hp 0

/-- **Full Theorem 3 (`main.tex:116-118`, all integers `p, q ≥ 2`)**: constant-depth polynomial-size
`QNC[p]` circuits implement `MOD_{n, q}` gates exactly, and therefore `QNC^0[p] = QNC^0[q]`. -/
theorem theorem_intro_mod_pair {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∃ (dM Cs Ca : ℕ), ∀ n : ℕ,
      ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
        a ≤ Ca * (n + 1) ^ 6 ∧ C.depth ≤ dM ∧ C.size ≤ Cs * (n + 1) ^ 6 ∧
        C.IsOver (qncModGates p) ∧ ExactImplements (modGate n q) C) ∧
    QNCMod p 0 = QNCMod q 0 := by
  classical
  obtain ⟨dF, sF, aF, hsim⟩ := sim_qncWfGate_over_qncMod hp
  refine ⟨⟨27 * max 1 dF, 44 + 660 * sF, 14 + 660 * aF, fun n => ?_⟩,
    (theorem_ncmod hp 0).trans (theorem_ncmod hq 0).symm⟩
  obtain ⟨a_wf, C_wf, ha_wf, hd_wf, hs_wf, hOver_wf, hEx_wf⟩ := exact_modGate_over_qncWf n q
  let width : ℕ := (n + 1) + a_wf
  let sim : GateSimSpec {g ∈ qncWfGates | g.1 ≤ width} (qncModGates p)
      (max 1 dF) (max 1 (sF * width)) (aF * width) 0 :=
    { anc := fun {k} U h => (hsim U h.1).choose
      circ := fun {k} U h => (hsim U h.1).choose_spec.choose
      anc_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.1.trans (Nat.mul_le_mul_left aF h.2)
      depth_le := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.1
      size_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.2.2.1.trans
          (max_le_max le_rfl (Nat.mul_le_mul_left sF h.2))
      isOver := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.1
      approx := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.2.toApprox le_rfl }
  have hOverW : C_wf.IsOver {g ∈ qncWfGates | g.1 ≤ width} := by
    rw [LayeredCircuit.isOver_iff]
    intro L hL g hg
    refine ⟨(LayeredCircuit.isOver_iff.mp hOver_wf) L hL g hg, ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g.wires g.wires.injective
  let D : LayeredCircuit (width + C_wf.size * (aF * width)) := substituteLayered sim C_wf hOverW
  let e : Fin (((n + 1) + a_wf) + C_wf.size * (aF * width)) ≃
      Fin ((n + 1) + (a_wf + C_wf.size * (aF * width))) :=
    finCongr (add_assoc (n + 1) a_wf _)
  have hn1_pow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (n + 1)
  have hpow3_pow6 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hpow6_eq : (n + 1) ^ 3 * (n + 1) ^ 3 = (n + 1) ^ 6 := by ring
  have hwidth : width ≤ 15 * (n + 1) ^ 3 := by dsimp only [width]; nlinarith
  refine ⟨a_wf + C_wf.size * (aF * width), D.mapWires e.toEmbedding, ?_, ?_, ?_,
    LayeredCircuit.isOver_mapWires _ (isOver_substituteLayered sim C_wf hOverW),
    exactImplements_comp_exact hEx_wf (exactImplements_substituteLayered sim C_wf hOverW)⟩
  · have hmul : C_wf.size * (aF * width) ≤ 660 * aF * (n + 1) ^ 6 := by
      have h1 : C_wf.size * (aF * width) ≤ (44 * (n + 1) ^ 3) * (aF * (15 * (n + 1) ^ 3)) :=
        Nat.mul_le_mul hs_wf (Nat.mul_le_mul_left aF hwidth)
      calc
        C_wf.size * (aF * width) ≤ (44 * (n + 1) ^ 3) * (aF * (15 * (n + 1) ^ 3)) := h1
        _ = 660 * aF * ((n + 1) ^ 3 * (n + 1) ^ 3) := by ring
        _ = 660 * aF * (n + 1) ^ 6 := by rw [hpow6_eq]
    have ha_wf6 : a_wf ≤ 14 * (n + 1) ^ 6 := ha_wf.trans (Nat.mul_le_mul_left 14 hpow3_pow6)
    nlinarith
  · rw [LayeredCircuit.depth_mapWires]
    exact (depth_substituteLayered_le sim C_wf hOverW).trans (Nat.mul_le_mul_right _ hd_wf)
  · rw [LayeredCircuit.size_mapWires]
    have hs_inner : max 1 (sF * width) ≤ (1 + 15 * sF) * (n + 1) ^ 3 := by
      have h1 : 1 ≤ (1 + 15 * sF) * (n + 1) ^ 3 :=
        Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos n) 3)
      have h2 : sF * width ≤ (1 + 15 * sF) * (n + 1) ^ 3 := by nlinarith
      exact max_le h1 h2
    calc
      D.size ≤ C_wf.size * max 1 (sF * width) := size_substituteLayered_le sim C_wf hOverW
      _ ≤ (44 * (n + 1) ^ 3) * ((1 + 15 * sF) * (n + 1) ^ 3) :=
          Nat.mul_le_mul hs_wf hs_inner
      _ = (44 + 660 * sF) * ((n + 1) ^ 3 * (n + 1) ^ 3) := by ring
      _ = (44 + 660 * sF) * (n + 1) ^ 6 := by rw [hpow6_eq]

/-! ### Joint Non-Vacuity Witnesses for Main Complexity Classes and Theorem 2 -/

/-- The `Parity` language: Boolean strings of odd Hamming weight
(`{w ∈ {0, 1}^* | |w| % 2 = 1}`). -/
def parityLang : Language Bool :=
  {w | w.count true % 2 = 1}

private theorem list_ofFn_count_true {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = hammingWeight x := by
  induction n with
  | zero => simp [hammingWeight_eq]
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => x i.succ), hammingWeight_eq, hammingWeight_eq]
    have hbij : (Finset.univ.filter fun i : Fin (m + 1) => x i = true).card =
        (Finset.univ.filter fun i : Fin m => x i.succ = true).card +
          if x 0 = true then 1 else 0 := by
      let sTail : Finset (Fin (m + 1)) :=
        (Finset.univ.filter fun i : Fin m => x i.succ = true).map
          ⟨Fin.succ, Fin.succ_injective m⟩
      have h0not : (0 : Fin (m + 1)) ∉ sTail := by
        simp [sTail]
      cases hx0 : x 0
      · have hEq : (Finset.univ.filter fun i : Fin (m + 1) => x i = true) = sTail := by
          ext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp [hx0, sTail]
          · simp [sTail]
        rw [hEq, Finset.card_map]; simp
      · have hEq : (Finset.univ.filter fun i : Fin (m + 1) => x i = true) = insert 0 sTail := by
          ext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp [hx0, sTail]
          · simp [sTail]
        rw [hEq, Finset.card_insert_of_notMem h0not, Finset.card_map]; simp
    rw [hbij]
    cases x 0 <;> simp

/-- Non-vacuity witness: `parityLang ∈ QNC^0_{wf}` (implemented by `parityCircuit` in depth `1`,
size `1`, with 1 ancilla bit placed at the last wire `Fin.last n`). -/
theorem parityLang_mem_qncWf : parityLang ∈ QNCwf 0 := by
  let rotEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun k => if hk : k.1 = 0 then Fin.last n else ⟨k.1 - 1, by omega⟩
      invFun := fun q => if hq : q.1 < n then ⟨q.1 + 1, by omega⟩ else 0
      left_inv := fun k => by
        dsimp only
        by_cases hk : k.1 = 0
        · rw [dite_eq_left hk, dite_eq_right (by simp)]; exact Fin.ext hk.symm
        · rw [dite_eq_right hk, dite_eq_left (by dsimp only; omega)]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun q => by
        dsimp only
        by_cases hq : q.1 < n
        · rw [dite_eq_left hq, dite_eq_right (by dsimp only; omega)]
          exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right hq, dite_eq_left (by simp)]; exact Fin.ext (by simp; omega) }
  let F : QuantumCircuitFamily :=
    { ancilla := fun _ => 1
      circuit := fun n => (parityCircuit n).mapWires (rotEquiv n).toEmbedding }
  refine mem_exactClass_iff.mpr ⟨F, inResourceBound_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    exact LayeredCircuit.isOver_mapWires _ (isOver_parityCircuit n)
  · exact isPolyBounded_const 1
  · refine isPolyBounded_mono (fun n => ?_) (isPolyBounded_const 1)
    change ((parityCircuit n).mapWires (rotEquiv n).toEmbedding).size ≤ 1
    rw [LayeredCircuit.size_mapWires, size_parityCircuit]
  · refine ⟨1, fun n => ?_⟩
    change ((parityCircuit n).mapWires (rotEquiv n).toEmbedding).depth ≤ _
    rw [LayeredCircuit.depth_mapWires, depth_parityCircuit, pow_zero, mul_one]
  · rw [exactComputes_iff]
    intro n _ x
    dsimp only [F]
    rw [lastQubitAcceptProb_eq]
    have hin : ket (inputPad n 1 x) =
        embedState (rotEquiv n).toEmbedding (fun _ => false) (ket (consBit false x)) := by
      rw [embedState_ket]; congr 1; funext q
      have hqe : q = (rotEquiv n).toEmbedding ((rotEquiv n).symm q) :=
        ((rotEquiv n).apply_symm_apply q).symm
      conv_rhs => rw [hqe, glue_apply_emb]
      dsimp only [rotEquiv, Equiv.coe_fn_symm_mk]
      rw [inputPad_apply]
      by_cases hq : q.1 < n
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hs : (⟨q.1 + 1, by omega⟩ : Fin (n + 1)) = (⟨q.1, hq⟩ : Fin n).succ := Fin.ext rfl
        rw [hs, consBit_apply, Fin.cons_succ]
      · rw [dite_eq_right hq, dite_eq_right hq, consBit_zero]
    rw [hin, LayeredCircuit.eval_mapWires_embedState, eval_parityCircuit_ket, Bool.false_xor,
      embedState_ket]
    have hlast : (⟨n + 1 - 1, Nat.sub_lt (by omega : 0 < n + 1) one_pos⟩ : Fin (n + 1)) =
        (rotEquiv n).toEmbedding 0 := by
      apply Fin.ext; simp [rotEquiv]
    have hbit : glue (rotEquiv n).toEmbedding (consBit (decide (hammingWeight x % 2 = 1)) x)
        (fun _ => false) ⟨n + 1 - 1, Nat.sub_lt (by omega : 0 < n + 1) one_pos⟩ =
        decide (hammingWeight x % 2 = 1) := by
      rw [hlast, glue_apply_emb, consBit_zero]
    have hmem : List.ofFn x ∈ parityLang ↔ hammingWeight x % 2 = 1 := by
      change (List.ofFn x).count true % 2 = 1 ↔ _
      rw [list_ofFn_count_true]
    have hmeas : measureProb (ket (glue (rotEquiv n).toEmbedding
          (consBit (decide (hammingWeight x % 2 = 1)) x) (fun _ => false)))
        (Finset.univ.filter fun y : Fin (n + 1) → Bool =>
          y ⟨n + 1 - 1, Nat.sub_lt (by omega : 0 < n + 1) one_pos⟩ = true) =
        if hammingWeight x % 2 = 1 then 1 else 0 := by
      simp only [measureProb, ket_apply, apply_ite (‖·‖ ^ 2), norm_one, one_pow, norm_zero,
        zero_pow two_ne_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbit]
      by_cases hpar : hammingWeight x % 2 = 1
      · simp [hpar]
      · simp [hpar]
    rw [hmeas, hmem]
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- Non-vacuity witness: `parityLang ∈ BQTC^0` (hence `BQTC^0 = BQNC^0_{wf}` is inhabited on a
genuinely non-trivial global function). -/
theorem parityLang_mem_bqtc : parityLang ∈ BQTC 0 := by
  rw [bqtc_zero_eq_bqncWf_zero]
  exact exactClass_subset_boundedErrorClass qncWfGates 0 parityLang_mem_qncWf

/-- Non-vacuity witness: `parityLang ∈ QNC^0[p]` for every `p ≥ 2`. -/
theorem parityLang_mem_qncMod {p : ℕ} (hp : 2 ≤ p) : parityLang ∈ QNCMod p 0 := by
  rw [theorem_ncmod hp 0]
  exact parityLang_mem_qncWf


/-- Product of two central Hamming slices on the first `m / 2` bits and remaining `m - m / 2` bits:
`x ∈ twoHalfCentralSlice m` iff its first `m / 2` bits have Hamming weight `(m / 2) / 2` and its
remaining `m - m / 2` bits have Hamming weight `(m - m / 2) / 2`. -/
def twoHalfCentralSlice (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x =>
    hammingWeight (fun i : Fin (m / 2) => x ⟨i.1, by omega⟩) = (m / 2) / 2 ∧
    hammingWeight (fun j : Fin (m - m / 2) => x ⟨m / 2 + j.1, by omega⟩) = (m - m / 2) / 2

private theorem choose_half_mul_sqrt_le_two_pow (a : ℕ) :
    (a.choose (a / 2) : ℝ) * Real.sqrt ((a : ℝ) + 1) ≤ (2 ^ a : ℝ) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    have hcb : (k + k).choose k = k.centralBinom := by rw [Nat.centralBinom, two_mul]
    rw [hdiv, hcb]
    have h := Nat.centralBinom_mul_sqrt_le_four_pow k
    have h4 : (4 : ℝ) ^ k = (2 ^ (k + k) : ℝ) := by
      rw [← two_mul, pow_mul]; norm_num
    have hadd : (↑(k + k) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hadd, ← h4]; exact h
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have h2 : 2 * (2 * k + 1).choose k = (k + 1).centralBinom := by
      rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        rwa [show 2 * k + 1 - k = k + 1 by omega] at h
      rw [Nat.succ_eq_add_one, hsym]; ring
    have hub := Nat.centralBinom_mul_sqrt_le_four_pow (k + 1)
    have h4 : (4 : ℝ) ^ (k + 1) = 2 * (2 ^ (2 * k + 1) : ℝ) := by
      rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
    have hsq : Real.sqrt ((↑(2 * k + 1) : ℝ) + 1) ≤ Real.sqrt (2 * (↑(k + 1) : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt; push_cast; linarith
    have hmul : ((2 * k + 1).choose k : ℝ) * Real.sqrt ((↑(2 * k + 1) : ℝ) + 1) ≤
        ((2 * k + 1).choose k : ℝ) * Real.sqrt (2 * (↑(k + 1) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have h2r : (2 : ℝ) * ((2 * k + 1).choose k : ℝ) = ((k + 1).centralBinom : ℝ) := by
      exact_mod_cast h2
    have h3 : (2 : ℝ) * (((2 * k + 1).choose k : ℝ) * Real.sqrt (2 * (↑(k + 1) : ℝ) + 1)) ≤
        2 * (2 ^ (2 * k + 1) : ℝ) := by
      rw [← mul_assoc, h2r, ← h4]; exact hub
    linarith

/-- **Joint non-vacuity witness for Theorem 2 (`theorem_intro_general`)**: `twoHalfCentralSlice` is
a parity-restricted family satisfying the exact `Θ(2^m / poly(m))` bounds (`c₁ = 1, c₂ = 2, d₁ = 2,
d₂ = 1, m₀ = 0`, with `1 ≤ d₂`), and therefore Theorem 2 applies non-vacuously to it. -/
theorem theorem2_twoHalfCentralSlice_nonvacuous :
    (∀ m : ℕ, IsParityRestricted (twoHalfCentralSlice m)) ∧
    (∀ m : ℕ, (1 : ℝ) * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ ((twoHalfCentralSlice m).card : ℝ) ∧
      ((twoHalfCentralSlice m).card : ℝ) ≤ (2 : ℝ) * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ 1) ∧
    BQNCwf 0 ⊆ BoundedErrorClass (qacParityFamilyGates twoHalfCentralSlice) 0 := by
  have hPar : ∀ m : ℕ, IsParityRestricted (twoHalfCentralSlice m) := fun m => by
    have hwt (x : Fin m → Bool) (hx : x ∈ twoHalfCentralSlice m) :
        hammingWeight x = (m / 2) / 2 + (m - m / 2) / 2 := by
      rw [twoHalfCentralSlice, Finset.mem_filter] at hx
      rcases hx with ⟨_, h1, h2⟩
      rw [← h1, ← h2, hammingWeight_eq, hammingWeight_eq, hammingWeight_eq]
      let eL : Fin (m / 2) ↪ Fin m := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by
        simpa using congrArg Fin.val h)⟩
      let eR : Fin (m - m / 2) ↪ Fin m := ⟨fun j => ⟨m / 2 + j.1, by omega⟩, fun a b h => Fin.ext
        (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      have heL (i : Fin (m / 2)) : eL i = ⟨i.1, by omega⟩ := rfl
      have heR (j : Fin (m - m / 2)) : eR j = ⟨m / 2 + j.1, by omega⟩ := rfl
      let sL := (Finset.univ.filter fun i : Fin (m / 2) => x (eL i) = true).map eL
      let sR := (Finset.univ.filter fun j : Fin (m - m / 2) => x (eR j) = true).map eR
      have hdisj : Disjoint sL sR := by
        refine Finset.disjoint_left.mpr fun q hqL hqR => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hqL
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hqR
        have hv := congrArg Fin.val hj
        rw [heL, heR] at hv
        dsimp only at hv; omega
      have hunion : (Finset.univ.filter fun q : Fin m => x q = true) = sL ∪ sR := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sL, sR,
          Finset.mem_map, heL, heR]
        by_cases hq : q.1 < m / 2
        · constructor
          · intro hx; left; exact ⟨⟨q.1, hq⟩, hx, Fin.ext rfl⟩
          · rintro (⟨i, hi, rfl⟩ | ⟨j, _, hj⟩)
            · exact hi
            · have hv := congrArg Fin.val hj; dsimp only at hv; omega
        · constructor
          · intro hx; right
            refine ⟨⟨q.1 - m / 2, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            have hqeq : (⟨m / 2 + (q.1 - m / 2), by omega⟩ : Fin m) = q :=
              Fin.ext (by dsimp only; omega)
            rwa [hqeq]
          · rintro (⟨i, _, hi⟩ | ⟨j, hj, rfl⟩)
            · have hv := congrArg Fin.val hi; dsimp only at hv; omega
            · exact hj
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      simp only [heL, heR]
    rw [isParityRestricted_iff]
    intro s₁ hs₁ s₂ hs₂
    rw [hwt s₁ hs₁, hwt s₂ hs₂]
  have hCard (m : ℕ) : (twoHalfCentralSlice m).card =
      (m / 2).choose ((m / 2) / 2) * (m - m / 2).choose ((m - m / 2) / 2) := by
    let e : (Fin (m / 2) → Bool) × (Fin (m - m / 2) → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun p q => if hq : q.1 < m / 2 then p.1 ⟨q.1, hq⟩ else p.2 ⟨q.1 - m / 2, by omega⟩
        invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨m / 2 + j.1, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext
          (funext fun i => by dsimp only; rw [dite_eq_left i.isLt])
          (funext fun j => by
            dsimp only; rw [dite_eq_right (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega)
        right_inv := fun x => funext fun q => by
          dsimp only
          by_cases hq : q.1 < m / 2
          · rw [dite_eq_left hq]
          · rw [dite_eq_right hq]; congr 1; apply Fin.ext; dsimp only; omega }
    have hmap : twoHalfCentralSlice m =
        (exactWeightSet (m / 2) ((m / 2) / 2) ×ˢ
          exactWeightSet (m - m / 2) ((m - m / 2) / 2)).map e.toEmbedding := by
      ext x
      simp only [twoHalfCentralSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, mem_exactWeightSet_iff, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨e.symm x, ⟨h1, h2⟩, e.apply_symm_apply x⟩
      · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
        constructor
        · convert h1 using 2; funext i; dsimp only [e, Equiv.coe_fn_mk]; rw [dite_eq_left i.isLt]
        · convert h2 using 2; funext j; dsimp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
    rw [hmap, Finset.card_map, Finset.card_product, card_exactWeightSet, card_exactWeightSet]
  have hBounds : ∀ m : ℕ,
      (1 : ℝ) * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ ((twoHalfCentralSlice m).card : ℝ) ∧
      ((twoHalfCentralSlice m).card : ℝ) ≤ (2 : ℝ) * (2 ^ m : ℝ) / ((m : ℝ) + 1) ^ 1 := by
    intro m
    set a := m / 2
    set b := m - m / 2
    have hab : a + b = m := by omega
    rw [hCard m, Nat.cast_mul]
    constructor
    · have hmid (k : ℕ) : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := by
        calc
          2 ^ k = ∑ j ∈ Finset.range (k + 1), k.choose j := (Nat.sum_range_choose k).symm
          _ ≤ ∑ _j ∈ Finset.range (k + 1), k.choose (k / 2) :=
              Finset.sum_le_sum fun j _ => Nat.choose_le_middle j k
          _ = (k + 1) * k.choose (k / 2) := by simp
      have hprod : 2 ^ m ≤ (m + 1) ^ 2 * (a.choose (a / 2) * b.choose (b / 2)) := by
        have h1 := Nat.mul_le_mul (hmid a) (hmid b)
        rw [← pow_add, hab] at h1
        have h2 : (a + 1) * (b + 1) ≤ (m + 1) ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        calc
          2 ^ m ≤ (a + 1) * a.choose (a / 2) * ((b + 1) * b.choose (b / 2)) := h1
          _ = (a + 1) * (b + 1) * (a.choose (a / 2) * b.choose (b / 2)) := by ring
          _ ≤ (m + 1) ^ 2 * (a.choose (a / 2) * b.choose (b / 2)) :=
              Nat.mul_le_mul_right _ h2
      have hreal : (2 ^ m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 *
          ((a.choose (a / 2) : ℝ) * (b.choose (b / 2) : ℝ)) := by exact_mod_cast hprod
      rw [one_mul, div_le_iff₀ (by positivity)]
      linarith
    · have ha := choose_half_mul_sqrt_le_two_pow a
      have hb := choose_half_mul_sqrt_le_two_pow b
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      have hpow : (2 ^ a : ℝ) * (2 ^ b : ℝ) = (2 ^ m : ℝ) := by
        rw [← pow_add, hab]
      have hsq : ((m : ℝ) + 1) / 2 ≤ Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((b : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
        have hnat : (m + 1) ^ 2 ≤ 4 * ((a + 1) * (b + 1)) := by
          have ha2 : m + 1 ≤ 2 * (a + 1) := by omega
          have hb2 : m + 1 ≤ 2 * (b + 1) := by omega
          nlinarith
        have hreal : ((m : ℝ) + 1) ^ 2 ≤ 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
          exact_mod_cast hnat
        linarith
      have hcomb : ((a.choose (a / 2) : ℝ) * (b.choose (b / 2) : ℝ)) * (((m : ℝ) + 1) / 2) ≤
          (2 ^ m : ℝ) := by
        calc
          ((a.choose (a / 2) : ℝ) * (b.choose (b / 2) : ℝ)) * (((m : ℝ) + 1) / 2)
              ≤ ((a.choose (a / 2) : ℝ) * (b.choose (b / 2) : ℝ)) *
                  (Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((b : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((a.choose (a / 2) : ℝ) * Real.sqrt ((a : ℝ) + 1)) *
                ((b.choose (b / 2) : ℝ) * Real.sqrt ((b : ℝ) + 1)) := by ring
          _ ≤ (2 ^ a : ℝ) * (2 ^ b : ℝ) := hmul
          _ = (2 ^ m : ℝ) := hpow
      rw [pow_one, le_div_iff₀ (by positivity)]
      linarith
  exact ⟨hPar, hBounds,
    (theorem_intro_general twoHalfCentralSlice hPar zero_lt_one zero_lt_two (m₀ := 0) le_rfl
      (fun m _ => hBounds m)).2⟩

end Papers.arxiv_2411_04953
