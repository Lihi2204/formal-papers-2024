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

public import Papers.arxiv_2405_08136.BasisMovers
public import Papers.arxiv_2405_08136.ControlledGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.2: Circuit Constructions for `G_1` Generators (arXiv:2405.08136)

This module constructs explicit circuits over `G_1 = {X, CX, CCX, H, Z}` for all elements of the
generating set `S_{3^n}` (`genSet (3 ^ n)`), formalizing `main.tex:1382-1476`:

* `lem_TCZ`: multiply-controlled `Z` gate (`TCZ`, `main.tex:1400`).
* `lem_w1lvl`: 1-level `(ω)_{[x]}` over `G_1` with 1 borrowed ancilla (`TCS`, `main.tex:1412`).
* `lem_TCHmw`: multiply-controlled `(-ω H)` over `G_1` with 1 borrowed ancilla (`main.tex:1428`).
* `lem_minus1`: 1-level `(-1)_{[x]}` over `G_1` with 2 borrowed ancillae (`main.tex:1436`).
* `lem_TCH`: 3-level `H_{[x₁, x₂, x₃]}` over `G_1` with 1 borrowed ancilla (`main.tex:1449`).
* `swap_2level_G1`: 2-level `X_{[x₁, x₂]}` over `G_1` with 1 borrowed ancilla.
* `prop_circuits_G1`: Proposition (`prop:circuits`, `main.tex:1461`) giving exact borrowed-ancilla
  counts `2, 1, 1, 1` (hence `≤ 2` borrowed ancillae for all `U ∈ genSet (3 ^ n)`).
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private theorem placeQutrit_smul {k n : ℕ} (c : ℂ)
    (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) (emb : Fin k ↪ Fin n) :
    placeQutrit (c • U) emb = c • placeQutrit U emb := by
  ext x y; simp only [placeQutrit_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-! ### Appendix A.2 Constructions over `G_1`: `TCZ`, `TCS`, `TCHmw`, `TCminus1`, `TCH` -/

/-- Helper: `C^m_{|2…2⟩} X` on `m + 1` wires compiles in-place into `G_1` with 0 extra ancillae
whenever `2 ≤ m` (`m + 1 ≥ 3` wires). -/
theorem multiCtrlX_in_place_G1 {m : ℕ} (hm : 2 ≤ m) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 0
      (ofTritMatrix (gateMultiCtrlX m :
        Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)) := by
  obtain ⟨C0, hC0o, hC0r⟩ := representsBorrowed_iff.mp (multiCtrlX_ancilla_free_classicalRev m)
  obtain ⟨C1, hC1o, hC1m, _⟩ := compile_in_place_classicalRev (by omega : 3 ≤ m + 1) 1 C0 hC0o
  refine representsBorrowed_iff.mpr ⟨C1, hC1o, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [hC1m, circuitRepresentsBorrowed_iff.mp hC0r]

/-- Lemma (`TCZ`, `main.tex:1400`), in-place form for `2 ≤ m` (0 extra ancillae over `G_1`). -/
theorem lem_TCZ_in_place {m : ℕ} (hm : 2 ≤ m) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 0
      (ofTritMatrix (ctrlMat m (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ))) := by
  obtain ⟨CX, hCXo, hCXr⟩ := representsBorrowed_iff.mp (multiCtrlX_in_place_G1 hm)
  have hCXm := circuitRepresentsBorrowed_iff.mp hCXr
  rw [toTritMatrix_ofTritMatrix] at hCXm
  have hid : placeQutrit (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) _ ℂ)
      (Fin.castAddEmb 0) = (gateMultiCtrlX m : Matrix _ _ ℂ) := by
    ext x y; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hid] at hCXm
  let gH : PlacedQutritGate (m + 1) := ⟨1, gateH, wire1 (Fin.last m)⟩
  let C : QutritCircuit (m + 1) := [gH] ++ CX ++ [gH, gH, gH]
  have hCo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C := by
    have hH : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gH] :=
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
        simp [gH, mem_cliffordCyclotomicGateSet_iff]
    exact (hH.append hCXo).append (hH.append (hH.append hH))
  refine representsBorrowed_iff.mpr ⟨C, hCo, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hidZ : placeQutrit (ctrlMat m (gateZ : Matrix _ _ ℂ)) (Fin.castAddEmb 0) =
      ctrlMat m (gateZ : Matrix _ _ ℂ) := by
    ext x y; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hidZ]
  have hH3 : gH.matrix * (gH.matrix * gH.matrix) =
      placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) (wire1 (Fin.last m)) := by
    simp only [gH, PlacedQutritGate.matrix_eq, ← placeQutrit_mul]
    congr 1; rw [show gateH ^ 3 = gateH * (gateH * gateH) by rw [pow_succ, sq, mul_assoc]]; rfl
  have hH1 : gH.matrix = placeQutrit (gateH : Matrix _ _ ℂ) (wire1 (Fin.last m)) :=
    PlacedQutritGate.matrix_eq gH
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
    Matrix.mul_one, hCXm]
  rw [hH3, hH1, ← ctrlMat_gateX, placeQutrit_last_mul_ctrlMat_mul_last]
  · exact congrArg (ctrlMat m) (congrArg Subtype.val gateH_mul_gateX_mul_gateH_cube)
  · change ((gateH * gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [← pow_succ', gateH_pow_four]; rfl

/-- Lemma (`TCZ`, `main.tex:1400`): multiply-controlled `Z` gate over `G_1` using at most 1 borrowed
ancilla for every `m : ℕ`. -/
theorem lem_TCZ (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 1
      (ofTritMatrix (ctrlMat m (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ))) := by
  obtain ⟨_, hCX_lin⟩ := multiCtrlX_linear_G1
  obtain ⟨CX, hCXo, hCXr, _⟩ := hCX_lin m
  have hCXm := circuitRepresentsBorrowed_iff.mp hCXr
  rw [toTritMatrix_ofTritMatrix] at hCXm
  let wlast : Fin 1 ↪ Fin ((m + 1) + 1) := wire1 (Fin.castAddEmb 1 (Fin.last m))
  let gH : PlacedQutritGate ((m + 1) + 1) := ⟨1, gateH, wlast⟩
  let C : QutritCircuit ((m + 1) + 1) := [gH] ++ CX ++ [gH, gH, gH]
  have hH : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gH] :=
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
      simp [gH, mem_cliffordCyclotomicGateSet_iff]
  refine representsBorrowed_iff.mpr ⟨C, (hH.append hCXo).append (hH.append (hH.append hH)),
    circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hH3 : gH.matrix * (gH.matrix * gH.matrix) =
      placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) wlast := by
    simp only [gH, PlacedQutritGate.matrix_eq, ← placeQutrit_mul]
    congr 1; rw [show gateH ^ 3 = gateH * (gateH * gateH) by rw [pow_succ, sq, mul_assoc]]; rfl
  have hwlast : (wire1 (Fin.last m)).trans (Fin.castAddEmb 1) = wlast := by
    ext a; fin_cases a; rfl
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
    Matrix.mul_one, hCXm]
  have hH1 : gH.matrix = placeQutrit (gateH : Matrix _ _ ℂ) wlast := PlacedQutritGate.matrix_eq gH
  rw [hH3, hH1, ← hwlast,
    ← placeQutrit_placeQutrit, ← placeQutrit_placeQutrit, ← placeQutrit_mul, ← placeQutrit_mul,
    ← ctrlMat_gateX, placeQutrit_last_mul_ctrlMat_mul_last]
  · exact congrArg (fun M ↦ placeQutrit (ctrlMat m M) (Fin.castAddEmb 1))
      (congrArg Subtype.val gateH_mul_gateX_mul_gateH_cube)
  · change ((gateH * gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [← pow_succ', gateH_pow_four]; rfl

/-- Helper: conjugating `RepresentsBorrowed G n a M` by `shiftAllCircuit` (`X` gates only)
preserves the exact ancilla count `a`. -/
private theorem representsBorrowed_conj_shiftAll {n a k : ℕ}
    {M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ}
    (hM : RepresentsBorrowed (cliffordCyclotomicGateSet k) n a (ofTritMatrix M))
    (s : Fin n → ZMod 3) :
    RepresentsBorrowed (cliffordCyclotomicGateSet k) n a
      (ofTritMatrix ((permGate (shiftAllPerm s)⁻¹ : Matrix _ _ ℂ) * M *
        (permGate (shiftAllPerm s) : Matrix _ _ ℂ))) := by
  obtain ⟨C, hCo, hCr⟩ := representsBorrowed_iff.mp hM
  have hCm := circuitRepresentsBorrowed_iff.mp hCr
  rw [toTritMatrix_ofTritMatrix] at hCm
  have hCS_over : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) (shiftAllCircuit s) :=
    shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet k)
      (by simp [mem_cliffordCyclotomicGateSet_iff]) s
  have hCSi_over : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) (shiftAllCircuit (-s)) :=
    shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet k)
      (by simp [mem_cliffordCyclotomicGateSet_iff]) (-s)
  have hCSm := (shiftAllCircuit_spec s).2.1
  have hCSim := (shiftAllCircuit_spec (-s)).2.1
  have hinv_eq : shiftAllPerm (-s) = (shiftAllPerm s)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]; ext x i; simp [Equiv.Perm.mul_apply, shiftAllPerm_apply]
  rw [hinv_eq] at hCSim
  let C' : QutritCircuit (n + a) :=
    QutritCircuit.mapWires (Fin.castAddEmb a) (shiftAllCircuit (-s)) ++ C ++
      QutritCircuit.mapWires (Fin.castAddEmb a) (shiftAllCircuit s)
  refine representsBorrowed_iff.mpr ⟨C', ((hCSi_over.mapWires _).append hCo).append
    (hCS_over.mapWires _), circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  simp only [C', QutritCircuit.matrix_append, QutritCircuit.matrix_mapWires, hCSm, hCSim, hCm,
    ← placeQutrit_mul]

/-- Lemma 11 (`lem:w1lvl`, `TCS`, `main.tex:1412`): for every `n : ℕ` and `x : Fin (3 ^ n)`, the
1-level matrix `(ω)_{[x]}` is representable over `G_1` using exactly 1 borrowed ancilla. -/
theorem lem_w1lvl (n : ℕ) (x : Fin (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genOmega x) := by
  -- First build `phase1LevelMat n (omega 1)` with 1 borrowed ancilla for all `n`
  have htop : RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1
      (ofTritMatrix (phase1LevelMat n (omega 1))) := by
    match n with
    | 0 =>
      -- On 0 data wires + 1 borrowed ancilla, `Z^2 X^2 Z X = ω I_3`!
      let gZ : PlacedQutritGate 1 := ⟨1, gateT 1, wire1 0⟩
      let gX : PlacedQutritGate 1 := ⟨1, gateX, wire1 0⟩
      let C : QutritCircuit 1 := [gZ, gZ, gX, gX, gZ, gX]
      have hCo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C := by
        rw [QutritCircuit.isOver_iff]; intro g hg
        simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gZ, gX]
      refine representsBorrowed_iff.mpr ⟨C, hCo, circuitRepresentsBorrowed_iff.mpr ?_⟩
      rw [toTritMatrix_ofTritMatrix, ← ctrlMat_smul_one 0 (omega 1),
        ← gateZ_sq_mul_X_sq_mul_Z_mul_X]
      have hid0 : ∀ (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ),
          ctrlMat 0 U = U := fun U ↦ by
        ext u v; rw [ctrlMat_apply]
        have h0 : ∀ j : Fin 0, u (Fin.castSucc j) = v (Fin.castSucc j) := fun j ↦ Fin.elim0 j
        have h2 : ∀ j : Fin 0, u (Fin.castSucc j) = 2 := fun j ↦ Fin.elim0 j
        rw [ite_of_true' h0, ite_of_true' h2]
        have hu : (fun _ : Fin 1 ↦ u (Fin.last 0)) = u := funext fun i ↦ by fin_cases i; rfl
        have hv : (fun _ : Fin 1 ↦ v (Fin.last 0)) = v := funext fun i ↦ by fin_cases i; rfl
        rw [hu, hv]
      rw [hid0]
      have hpl : ∀ (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ),
          placeQutrit U (wire1 (0 : Fin 1)) = U := fun U ↦ by
        ext u v; rw [placeQutrit_apply]
        have hc : ∀ i : Fin 1, (∀ a : Fin 1, wire1 (0 : Fin 1) a ≠ i) → u i = v i := fun i hi ↦
          absurd (by fin_cases i; rfl) (hi 0)
        rw [ite_of_true' hc]
        have hu : u ∘ wire1 (0 : Fin 1) = u := funext fun i ↦ by fin_cases i; rfl
        have hv : v ∘ wire1 (0 : Fin 1) = v := funext fun i ↦ by fin_cases i; rfl
        rw [hu, hv]
      simp only [C, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil, Matrix.mul_one,
        PlacedQutritGate.matrix_eq, gZ, gX, gateT_one_eq_gateZ, hpl]
      simp only [sq, MulMemClass.coe_mul, Matrix.mul_assoc]
    | 1 =>
      have hS_eq : phase1LevelMat 1 (omega 1) = (gateS : Matrix _ _ ℂ) := by
        rw [← ctrlMat_gateS 0]
        ext u v; rw [ctrlMat_apply]
        have h0 : ∀ j : Fin 0, u (Fin.castSucc j) = v (Fin.castSucc j) := fun j ↦ Fin.elim0 j
        have h2 : ∀ j : Fin 0, u (Fin.castSucc j) = 2 := fun j ↦ Fin.elim0 j
        rw [ite_of_true' h0, ite_of_true' h2]
        have hu : (fun _ : Fin 1 ↦ u (Fin.last 0)) = u := funext fun i ↦ by fin_cases i; rfl
        have hv : (fun _ : Fin 1 ↦ v (Fin.last 0)) = v := funext fun i ↦ by fin_cases i; rfl
        rw [hu, hv]
      rw [hS_eq]; exact gateS_two_qutrit_G1
    | m + 2 =>
      -- `TCS`: `(C^{m+2} Z)^2 · X_a^2 · (C^{m+2} Z) · X_a = (ω)_{[2…2]} ⊗ I_3` on `m + 3 ≥ 3` wires
      obtain ⟨CZ, hCZo, hCZr⟩ :=
        representsBorrowed_iff.mp (lem_TCZ_in_place (by omega : 2 ≤ m + 2))
      have hCZm := circuitRepresentsBorrowed_iff.mp hCZr
      rw [toTritMatrix_ofTritMatrix] at hCZm
      have hid : placeQutrit (ctrlMat (m + 2) (gateZ : Matrix _ _ ℂ)) (Fin.castAddEmb 0) =
          ctrlMat (m + 2) (gateZ : Matrix _ _ ℂ) := by
        ext u v; rw [placeQutrit_apply]; split_ifs with h
        · rfl
        · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
      rw [hid] at hCZm
      let gX : PlacedQutritGate (m + 2 + 1) := ⟨1, gateX, wire1 (Fin.last (m + 2))⟩
      have hXo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gX] :=
        QutritCircuit.isOver_iff.mpr fun g hg ↦ by
          rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
          simp [gX, mem_cliffordCyclotomicGateSet_iff]
      let C : QutritCircuit (m + 2 + 1) := CZ ++ CZ ++ [gX, gX] ++ CZ ++ [gX]
      refine representsBorrowed_iff.mpr ⟨C,
        (((hCZo.append hCZo).append (hXo.append hXo)).append hCZo).append hXo,
        circuitRepresentsBorrowed_iff.mpr ?_⟩
      rw [toTritMatrix_ofTritMatrix, ← ctrlMat_smul_one (m + 2) (omega 1),
        ← gateZ_sq_mul_X_sq_mul_Z_mul_X]
      simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_cons,
        QutritCircuit.matrix_nil, Matrix.mul_one, hCZm]
      have hX2 : gX.matrix * gX.matrix =
          placeQutrit ((gateX ^ 2 : QutritGate 1) : Matrix _ _ ℂ) (wire1 (Fin.last (m + 2))) := by
        simp only [gX, PlacedQutritGate.matrix_eq, ← placeQutrit_mul, sq, MulMemClass.coe_mul]
      have hX1 : gX.matrix = placeQutrit (gateX : Matrix _ _ ℂ) (wire1 (Fin.last (m + 2))) :=
        PlacedQutritGate.matrix_eq gX
      have hZ2 : ctrlMat (m + 2) (gateZ : Matrix _ _ ℂ) *
          ctrlMat (m + 2) (gateZ : Matrix _ _ ℂ) =
          ctrlMat (m + 2) ((gateZ ^ 2 : QutritGate 1) : Matrix _ _ ℂ) := by
        rw [← ctrlMat_mul, sq, MulMemClass.coe_mul]
      rw [hZ2, hX2, hX1,
        Matrix.mul_assoc (ctrlMat (m + 2) ((gateZ ^ 2 : QutritGate 1) : Matrix _ _ ℂ)),
        Matrix.mul_assoc (ctrlMat (m + 2) ((gateZ ^ 2 : QutritGate 1) : Matrix _ _ ℂ)),
        placeQutrit_last_mul_ctrlMat_mul_last, ← ctrlMat_mul]
      · simp only [MulMemClass.coe_mul, Matrix.mul_assoc]
      · change ((gateX ^ 2 * gateX : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
        rw [← pow_succ, gateX_pow_three]; rfl
  -- Conjugate `phase1LevelMat n (omega 1)` by `shiftAllCircuit` (`X` gates only) to move `x`!
  let s : Fin n → ZMod 3 := fun i ↦ 2 - (tritEquiv n).symm x i
  have hσ : shiftAllPerm s ((tritEquiv n).symm x) = topState2 n := by
    ext i; simp [shiftAllPerm_apply, s, topState2_apply]
  have hconj := representsBorrowed_conj_shiftAll htop s
  rwa [permGate_conj_phase1LevelMat (omega 1) x (shiftAllPerm s) hσ,
    ofTritMatrix_toTritMatrix] at hconj

/-- Lemma 12 (`lem:TCHmw`, `main.tex:1428`): `C^m_{|2…2⟩}(-ω H)` on `m + 1` qutrits is
representable over `G_1` using 1 borrowed ancilla. -/
theorem lem_TCHmw (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 1
      (ofTritMatrix (ctrlMat m ((-omega 1) • (gateH : Matrix (Fin 1 → ZMod 3) _ ℂ)))) := by
  -- Use `ctrlMat m gateS = phase1LevelMat (m + 1) (omega 1)` (1 borrowed ancilla by `lem_w1lvl`)
  have hCS : RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 1
      (ofTritMatrix (ctrlMat m (gateS : Matrix _ _ ℂ))) := by
    rw [ctrlMat_gateS m]
    have htop := lem_w1lvl (m + 1) (tritEquiv (m + 1) (topState2 (m + 1)))
    have heq : genOmega (tritEquiv (m + 1) (topState2 (m + 1))) =
        ofTritMatrix (phase1LevelMat (m + 1) (omega 1)) := by
      have h := permGate_conj_phase1LevelMat (omega 1) (tritEquiv (m + 1) (topState2 (m + 1))) 1
        (by simp)
      rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h
      rw [← ofTritMatrix_toTritMatrix (genOmega _), genOmega_eq_levelMatrix, ← h]
    rwa [heq] at htop
  obtain ⟨CS, hCSo, hCSr⟩ := representsBorrowed_iff.mp hCS
  have hCSm := circuitRepresentsBorrowed_iff.mp hCSr
  rw [toTritMatrix_ofTritMatrix] at hCSm
  let wlast : Fin 1 ↪ Fin ((m + 1) + 1) := wire1 (Fin.castAddEmb 1 (Fin.last m))
  let gH : PlacedQutritGate ((m + 1) + 1) := ⟨1, gateH, wlast⟩
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gH] :=
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
      simp [gH, mem_cliffordCyclotomicGateSet_iff]
  let C : QutritCircuit ((m + 1) + 1) := CS ++ [gH] ++ CS ++ [gH] ++ CS ++ [gH, gH]
  refine representsBorrowed_iff.mpr ⟨C,
    ((((hCSo.append hHo).append hCSo).append hHo).append hCSo).append (hHo.append hHo),
    circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hwlast : (wire1 (Fin.last m)).trans (Fin.castAddEmb 1) = wlast := by ext a; fin_cases a; rfl
  have hH1 : gH.matrix =
      placeQutrit (placeQutrit (gateH : Matrix _ _ ℂ) (wire1 (Fin.last m))) (Fin.castAddEmb 1) := by
    rw [placeQutrit_placeQutrit, hwlast]; exact PlacedQutritGate.matrix_eq gH
  have hH2 : gH.matrix * gH.matrix =
      placeQutrit (placeQutrit ((gateH ^ 2 : QutritGate 1) : Matrix _ _ ℂ) (wire1 (Fin.last m)))
        (Fin.castAddEmb 1) := by
    rw [placeQutrit_placeQutrit, hwlast]
    simp only [gH, PlacedQutritGate.matrix_eq, ← placeQutrit_mul, sq, MulMemClass.coe_mul]
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
    Matrix.mul_one, hCSm, hH2]
  rw [hH1]
  simp only [← placeQutrit_mul]
  congr 1
  rw [ctrlMat_interleave_three, gateS_mul_H_mul_S_mul_H_mul_S_mul_H_sq]
  · change ((gateH * gateH * gateH ^ 2 : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [show gateH * gateH * gateH ^ 2 = gateH ^ 4 by rw [← sq, ← pow_add], gateH_pow_four]; rfl
  · change ((gateH * gateH ^ 2 * gateH : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [show gateH * gateH ^ 2 * gateH = gateH ^ 4 by
      rw [mul_assoc, ← pow_succ, ← pow_succ'], gateH_pow_four]; rfl
  · change ((gateH ^ 2 * (gateH * gateH) : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [show gateH ^ 2 * (gateH * gateH) = gateH ^ 4 by rw [← sq, ← pow_add], gateH_pow_four]; rfl

/-- Helper: `sign` of controlled-`P_{12}` (`C^n(P_{12})_a`) on `n + 1` wires is `-1`. -/
private def permCtrlP12 (n : ℕ) : Equiv.Perm (Fin (n + 1) → ZMod 3) where
  toFun x i :=
    if i = Fin.last n then
      if ∀ j : Fin n, x (Fin.castSucc j) = 2 then -(x i) else x i
    else x i
  invFun x i :=
    if i = Fin.last n then
      if ∀ j : Fin n, x (Fin.castSucc j) = 2 then -(x i) else x i
    else x i
  left_inv x := funext fun i ↦ by
    dsimp only
    have hc : (∀ j : Fin n, (if Fin.castSucc j = Fin.last n then
          if ∀ r : Fin n, x (Fin.castSucc r) = 2 then -x (Fin.castSucc j) else x (Fin.castSucc j)
          else x (Fin.castSucc j)) = 2) ↔ ∀ j : Fin n, x (Fin.castSucc j) = 2 :=
      forall_congr' fun j ↦ by simp [Fin.castSucc_ne_last j]
    by_cases hi : i = Fin.last n
    · subst hi; rw [ite_of_true' rfl, ite_of_true' rfl]
      by_cases h2 : ∀ j : Fin n, x (Fin.castSucc j) = 2
      · rw [ite_of_true' (hc.mpr h2), ite_of_true' h2, neg_neg]
      · rw [ite_of_false' (fun h ↦ h2 (hc.mp h)), ite_of_false' h2]
    · rw [ite_of_false' hi, ite_of_false' hi]
  right_inv x := funext fun i ↦ by
    dsimp only
    have hc : (∀ j : Fin n, (if Fin.castSucc j = Fin.last n then
          if ∀ r : Fin n, x (Fin.castSucc r) = 2 then -x (Fin.castSucc j) else x (Fin.castSucc j)
          else x (Fin.castSucc j)) = 2) ↔ ∀ j : Fin n, x (Fin.castSucc j) = 2 :=
      forall_congr' fun j ↦ by simp [Fin.castSucc_ne_last j]
    by_cases hi : i = Fin.last n
    · subst hi; rw [ite_of_true' rfl, ite_of_true' rfl]
      by_cases h2 : ∀ j : Fin n, x (Fin.castSucc j) = 2
      · rw [ite_of_true' (hc.mpr h2), ite_of_true' h2, neg_neg]
      · rw [ite_of_false' (fun h ↦ h2 (hc.mp h)), ite_of_false' h2]
    · rw [ite_of_false' hi, ite_of_false' hi]

private theorem sign_permCtrlP12 (n : ℕ) : Equiv.Perm.sign (permCtrlP12 n) = -1 := by
  have heq : permCtrlP12 n = Equiv.swap (topState1 (n + 1)) (topState2 (n + 1)) := by
    ext x i
    have htop1 : (x = topState1 (n + 1)) ↔
        (∀ j : Fin n, x (Fin.castSucc j) = 2) ∧ x (Fin.last n) = 1 :=
      ⟨fun h ↦ ⟨fun j ↦ by rw [h]; simp [topState1_apply, show j.1 ≠ n by omega],
        by rw [h]; simp [topState1_apply]⟩,
        fun ⟨hp, hl⟩ ↦ funext fun k ↦ Fin.lastCases (by simp [topState1_apply, hl])
          (fun j ↦ by simp [topState1_apply, show j.1 ≠ n by omega, hp j]) k⟩
    have htop2 : (x = topState2 (n + 1)) ↔
        (∀ j : Fin n, x (Fin.castSucc j) = 2) ∧ x (Fin.last n) = 2 :=
      ⟨fun h ↦ ⟨fun j ↦ by rw [h]; rfl, by rw [h]; rfl⟩,
        fun ⟨hp, hl⟩ ↦ funext fun k ↦ Fin.lastCases hl hp k⟩
    simp only [permCtrlP12, Equiv.coe_fn_mk]
    by_cases hc : ∀ j : Fin n, x (Fin.castSucc j) = 2
    · rcases zmod3_cases (x (Fin.last n)) with h0 | h1 | h2
      · have hne1 : x ≠ topState1 (n + 1) := fun h ↦ by rw [(htop1.mp h).2] at h0; revert h0; decide
        have hne2 : x ≠ topState2 (n + 1) := fun h ↦ by rw [(htop2.mp h).2] at h0; revert h0; decide
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        by_cases hi : i = Fin.last n
        · subst hi; rw [ite_of_true' rfl, ite_of_true' hc, h0]; decide
        · rw [ite_of_false' hi]
      · rw [show Equiv.swap (topState1 (n + 1)) (topState2 (n + 1)) x = topState2 (n + 1) by
          rw [htop1.mpr ⟨hc, h1⟩, Equiv.swap_apply_left]]
        by_cases hi : i = Fin.last n
        · subst hi; rw [ite_of_true' rfl, ite_of_true' hc, h1]; simp only [topState2_apply]; decide
        · rw [ite_of_false' hi]
          revert hi
          refine Fin.lastCases (fun hi ↦ absurd rfl hi)
            (fun j _ ↦ by simp [topState2_apply, hc j]) i
      · rw [show Equiv.swap (topState1 (n + 1)) (topState2 (n + 1)) x = topState1 (n + 1) by
          rw [htop2.mpr ⟨hc, h2⟩, Equiv.swap_apply_right]]
        by_cases hi : i = Fin.last n
        · subst hi
          rw [ite_of_true' rfl, ite_of_true' hc, h2]
          simp only [topState1_apply, Fin.val_last, Nat.add_sub_cancel, ↓reduceIte]; decide
        · rw [ite_of_false' hi]
          revert hi
          refine Fin.lastCases (fun hi ↦ absurd rfl hi)
            (fun j _ ↦ by simp [topState1_apply, show j.1 ≠ n by omega, hc j]) i
    · have hne1 : x ≠ topState1 (n + 1) := fun h ↦ hc (htop1.mp h).1
      have hne2 : x ≠ topState2 (n + 1) := fun h ↦ hc (htop2.mp h).1
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      by_cases hi : i = Fin.last n
      · rw [ite_of_true' hi, ite_of_false' hc]
      · rw [ite_of_false' hi]
  rw [heq, Equiv.Perm.sign_swap]
  intro h; have := congrFun h (Fin.last n)
  simp only [topState1_apply, topState2_apply, Fin.val_last, Nat.add_sub_cancel, ↓reduceIte] at this
  exact absurd this (by decide)

private theorem permGate_permCtrlP12 (n : ℕ) :
    (permGate (permCtrlP12 n) : Matrix (Fin (n + 1) → ZMod 3) (Fin (n + 1) → ZMod 3) ℂ) =
      ctrlMat n (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  ext x y
  rw [permGate_apply, ctrlMat_apply]
  by_cases hpref : ∀ j : Fin n, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hy_iff : (∀ j : Fin n, y (Fin.castSucc j) = 2) ↔ ∀ j : Fin n, x (Fin.castSucc j) = 2 :=
      forall_congr' fun j ↦ by rw [hpref j]
    have hxy : (x = permCtrlP12 n y) ↔
        x (Fin.last n) = if ∀ j : Fin n, y (Fin.castSucc j) = 2 then -(y (Fin.last n))
          else y (Fin.last n) := by
      constructor
      · intro h; simpa [permCtrlP12] using congrFun h (Fin.last n)
      · intro hl; funext i
        refine Fin.lastCases (by simpa [permCtrlP12] using hl) (fun j ↦ ?_) i
        simp [permCtrlP12, Fin.castSucc_ne_last j, hpref j]
    by_cases hc : ∀ j : Fin n, x (Fin.castSucc j) = 2
    · rw [ite_of_true' hc, gateP12, permGate_apply]
      have hpf : ((fun _ : Fin 1 ↦ x (Fin.last n)) = permP12 (fun _ : Fin 1 ↦ y (Fin.last n))) ↔
          x (Fin.last n) = -(y (Fin.last n)) :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      simp only [hxy, ite_of_true' (hy_iff.mpr hc), hpf]
    · rw [ite_of_false' hc]
      simp only [hxy, ite_of_false' (fun h ↦ hc (hy_iff.mp h))]
  · rw [ite_of_false' hpref]
    have hne : x ≠ permCtrlP12 n y := fun h ↦ hpref fun j ↦ by
      simpa [permCtrlP12, Fin.castSucc_ne_last j] using congrFun h (Fin.castSucc j)
    rw [ite_of_false' hne]

/-- Helper: global `(-1) · I` on 2 qutrits over `G_1` (implementing `(S_0 X_0 H_0)^3` with wire 1 as
the borrowed ancilla for `S_0`). -/
theorem neg_one_two_qutrit_G1 :
    ∃ C : QutritCircuit 2, QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
      QutritCircuit.matrix C = (-1 : ℂ) • (1 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) := by
  obtain ⟨CS, hCSo, hCSr⟩ := representsBorrowed_iff.mp gateS_two_qutrit_G1
  have hCSm := circuitRepresentsBorrowed_iff.mp hCSr
  rw [toTritMatrix_ofTritMatrix] at hCSm
  let w0 : Fin 1 ↪ Fin 2 := Fin.castAddEmb 1
  let gX : PlacedQutritGate 2 := ⟨1, gateX, w0⟩
  let gH : PlacedQutritGate 2 := ⟨1, gateH, w0⟩
  have hXo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gX] :=
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
      simp [gX, mem_cliffordCyclotomicGateSet_iff]
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gH] :=
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
      simp [gH, mem_cliffordCyclotomicGateSet_iff]
  let block : QutritCircuit 2 := CS ++ [gX, gH]
  refine ⟨block ++ block ++ block,
    ((hCSo.append (hXo.append hHo)).append (hCSo.append (hXo.append hHo))).append
      (hCSo.append (hXo.append hHo)), ?_⟩
  have hbm : QutritCircuit.matrix block =
      placeQutrit ((gateS * gateX * gateH : QutritGate 1) : Matrix _ _ ℂ) w0 := by
    simp only [block, QutritCircuit.matrix_append, QutritCircuit.matrix_cons,
      QutritCircuit.matrix_nil, Matrix.mul_one, hCSm, PlacedQutritGate.matrix_eq, gX, gH, w0,
      ← placeQutrit_mul]
    simp only [MulMemClass.coe_mul, Matrix.mul_assoc]
  simp only [QutritCircuit.matrix_append, hbm, ← placeQutrit_mul]
  have h3 : ((gateS * gateX * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateS * gateX * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateS * gateX * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = (-1 : ℂ) • 1 := by
    rw [← sq, ← pow_succ, gateS_mul_X_mul_H_cube]
  rw [h3, placeQutrit_smul, placeQutrit_one]

/-- Lemma 13 (`lem:minus1`, `TCminus1`, `main.tex:1436`): for every `n : ℕ` and `x : Fin (3 ^ n)`,
the 1-level matrix `(-1)_{[x]}` is representable over `G_1` using exactly 2 borrowed ancillae. -/
theorem lem_minus1 (n : ℕ) (x : Fin (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 2 (genNegOne x) := by
  -- First build `phase1LevelMat n (-1)` with 2 borrowed ancillae `(a = n, b = n + 1)`
  have htop : RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 2
      (ofTritMatrix (phase1LevelMat n (-1))) := by
    cases n with
    | zero =>
      obtain ⟨C, hCo, hCm⟩ := neg_one_two_qutrit_G1
      refine representsBorrowed_iff.mpr ⟨C, hCo, circuitRepresentsBorrowed_iff.mpr ?_⟩
      rw [toTritMatrix_ofTritMatrix, hCm]
      ext u v
      rw [placeQutrit_apply, phase1LevelMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have htop0 : (u ∘ Fin.castAddEmb 2) = topState2 0 := funext fun i ↦ Fin.elim0 i
      have hce0 : (u ∘ Fin.castAddEmb 2) = (v ∘ Fin.castAddEmb 2) := funext fun i ↦ Fin.elim0 i
      have hcond : (∀ i : Fin 2, (∀ a : Fin 0, Fin.castAddEmb 2 a ≠ i) → u i = v i) ↔ u = v :=
        ⟨fun h ↦ funext fun i ↦ h i fun a ↦ Fin.elim0 a, fun h i _ ↦ congrFun h i⟩
      by_cases huv : u = v
      · subst huv; rw [ite_of_true' rfl, ite_of_true' (hcond.mpr rfl), ite_of_true' hce0,
          ite_of_true' htop0]; ring
      · rw [ite_of_false' huv, mul_zero, ite_of_false' (fun h ↦ huv (hcond.mp h))]
    | succ m =>
      -- On `N = (m + 1) + 2 ≥ 3` wires:
      -- `(C^{m+1}(-ω H)_a)^2 · σ · H_b^2 · (-I)_{a,b} · (ω)_{[2…2]}`,
      -- where `σ = liftPerm (permCtrlP12 (m + 1)) (castAdd 1) * liftPerm permP12 (wire1 b)` is even
      let n1 := m + 1
      let N := n1 + 2
      have hN3 : 3 ≤ N := by dsimp [N, n1]; omega
      -- 1. `C^{n1}(-ω H)` on wires `0..n1` borrowing wire `n1 + 1` (`lem_TCHmw`)
      obtain ⟨CH, hCHo, hCHr⟩ := representsBorrowed_iff.mp (lem_TCHmw n1)
      have hCHm := circuitRepresentsBorrowed_iff.mp hCHr
      rw [toTritMatrix_ofTritMatrix] at hCHm
      -- 2. Even permutation `σ = C^{n1}(P_{12})_a * P_{12, b}` compiled in-place on `N ≥ 3` wires!
      let wb : Fin 1 ↪ Fin N := wire1 (Fin.last (n1 + 1))
      let σ : Equiv.Perm (Fin N → ZMod 3) :=
        liftPerm (permCtrlP12 n1) (Fin.castAddEmb 1) * liftPerm permP12 wb
      have hsign_σ : Equiv.Perm.sign σ = 1 := by
        rw [map_mul, sign_liftPerm, sign_liftPerm, sign_permCtrlP12, sign_permP12]; decide
      obtain ⟨Cσ0, hCσ0o, hCσ0r⟩ := representsBorrowed_iff.mp (thm_daryrev_even σ hsign_σ)
      obtain ⟨Cσ, hCσo, hCσm, _⟩ := compile_in_place_classicalRev hN3 1 Cσ0 hCσ0o
      have hCσ_mat : QutritCircuit.matrix Cσ = (permGate σ : Matrix (Fin N → ZMod 3) _ ℂ) := by
        rw [hCσm, circuitRepresentsBorrowed_iff.mp hCσ0r, toTritMatrix_ofTritMatrix,
          placeQutrit_permGate]
        congr 1; apply congrArg permGate; ext u i
        exact congrFun (liftPerm_comp σ (Fin.castAddEmb 0) u) i
      -- 3. `H_b^2 = (-1) • P_{12, b}` on wire `b = Fin.last (n1 + 1)`
      let gHb : PlacedQutritGate N := ⟨1, gateH, wb⟩
      have hHbo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gHb] :=
        QutritCircuit.isOver_iff.mpr fun g hg ↦ by
          rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
          simp [gHb, mem_cliffordCyclotomicGateSet_iff]
      -- 4. Global `(-1) • I` on wires `(a, b)` via `neg_one_two_qutrit_G1`
      obtain ⟨Cneg, hCnego, hCnegm⟩ := neg_one_two_qutrit_G1
      let wab : Fin 2 ↪ Fin N :=
        wire2 ⟨n1, by dsimp [N]; omega⟩ (Fin.last (n1 + 1))
          (by intro h; have := Fin.mk.inj h; omega)
      -- 5. `(ω)_{[2…2]}` on wires `0..n1-1` borrowing wire `a = n1` (`lem_w1lvl`)
      have hOm : RepresentsBorrowed (cliffordCyclotomicGateSet 1) n1 1
          (ofTritMatrix (phase1LevelMat n1 (omega 1))) := by
        have h := lem_w1lvl n1 (tritEquiv n1 (topState2 n1))
        have heq : genOmega (tritEquiv n1 (topState2 n1)) =
            ofTritMatrix (phase1LevelMat n1 (omega 1)) := by
          have h1 := permGate_conj_phase1LevelMat (omega 1)
            (tritEquiv n1 (topState2 n1)) 1 (by simp)
          rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
          rw [← ofTritMatrix_toTritMatrix (genOmega _), genOmega_eq_levelMatrix, ← h1]
        rwa [heq] at h
      obtain ⟨COm, hCOmo, hCOmr⟩ := representsBorrowed_iff.mp hOm
      have hCOmm := circuitRepresentsBorrowed_iff.mp hCOmr
      rw [toTritMatrix_ofTritMatrix] at hCOmm
      let C : QutritCircuit N :=
        CH ++ CH ++ Cσ ++ [gHb, gHb] ++ QutritCircuit.mapWires wab Cneg ++
          QutritCircuit.mapWires (Fin.castAddEmb 1) COm
      refine representsBorrowed_iff.mpr ⟨C,
        ((((hCHo.append hCHo).append hCσo).append (hHbo.append hHbo)).append
          (hCnego.mapWires wab)).append (hCOmo.mapWires _),
        circuitRepresentsBorrowed_iff.mpr ?_⟩
      rw [toTritMatrix_ofTritMatrix]
      -- Assemble all 5 factors inside `Fin N`:
      have h1 : QutritCircuit.matrix (CH ++ CH) =
          placeQutrit (ctrlMat n1 ((-omega 1 ^ 2) • (gateP12 : Matrix _ _ ℂ)))
            (Fin.castAddEmb 1) := by
        rw [QutritCircuit.matrix_append, hCHm, ← placeQutrit_mul, ← ctrlMat_mul]
        congr 2
        have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
            -(gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
          rw [← sq, gateH_sq]
        rw [Matrix.smul_mul, Matrix.mul_smul, hHsq, smul_smul, smul_neg, ← neg_smul]
        congr 1; ring
      have h2 : QutritCircuit.matrix Cσ =
          placeQutrit (ctrlMat n1 (gateP12 : Matrix _ _ ℂ)) (Fin.castAddEmb 1) *
            placeQutrit (gateP12 : Matrix _ _ ℂ) wb := by
        have hmul_σ : (permGate σ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) =
            (permGate (liftPerm (permCtrlP12 n1) (Fin.castAddEmb 1)) :
              Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
              (permGate (liftPerm permP12 wb) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
          rw [← MulMemClass.coe_mul, ← permGate_mul]
        rw [hCσ_mat, hmul_σ, ← placeQutrit_permGate, ← placeQutrit_permGate, permGate_permCtrlP12,
          gateP12_eq_permGate]
      have h3 : QutritCircuit.matrix [gHb, gHb] =
          (-1 : ℂ) • placeQutrit (gateP12 : Matrix _ _ ℂ) wb := by
        simp only [QutritCircuit.matrix_cons, QutritCircuit.matrix_nil, Matrix.mul_one,
          PlacedQutritGate.matrix_eq, gHb, ← placeQutrit_mul]
        have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
            (-1 : ℂ) • (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
          rw [← sq, gateH_sq, neg_one_smul]
        rw [hHsq, placeQutrit_smul]
      have h4 : QutritCircuit.matrix (QutritCircuit.mapWires wab Cneg) =
          (-1 : ℂ) • (1 : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
        rw [QutritCircuit.matrix_mapWires, hCnegm, placeQutrit_smul, placeQutrit_one]
      have h5 : QutritCircuit.matrix (QutritCircuit.mapWires (Fin.castAddEmb 1) COm) =
          placeQutrit (ctrlMat n1 (omega 1 • (1 : Matrix _ _ ℂ))) (Fin.castAddEmb 1) := by
        rw [QutritCircuit.matrix_mapWires, hCOmm, ctrlMat_smul_one]
      have hP2_1 : (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
          (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1 := by
        rw [← MulMemClass.coe_mul, ← sq, gateP12_sq]; rfl
      have hP12_sq : placeQutrit (gateP12 : Matrix _ _ ℂ) wb *
          placeQutrit (gateP12 : Matrix _ _ ℂ) wb = 1 := by
        rw [← placeQutrit_mul, hP2_1, placeQutrit_one]
      have hcast2 : (Fin.castAddEmb 1).trans (Fin.castAddEmb 1 : Fin (n1 + 1) ↪ Fin N) =
          Fin.castAddEmb 2 := by ext a; rfl
      simp only [C, QutritCircuit.matrix_append]
      rw [← QutritCircuit.matrix_append CH CH, h1, h2, h3, h4, h5]
      calc placeQutrit (ctrlMat n1 ((-omega 1 ^ 2) • (gateP12 : Matrix _ _ ℂ))) (Fin.castAddEmb 1) *
            (placeQutrit (ctrlMat n1 (gateP12 : Matrix _ _ ℂ)) (Fin.castAddEmb 1) *
              placeQutrit (gateP12 : Matrix _ _ ℂ) wb) *
            ((-1 : ℂ) • placeQutrit (gateP12 : Matrix _ _ ℂ) wb) *
            ((-1 : ℂ) • (1 : Matrix _ _ ℂ)) *
            placeQutrit (ctrlMat n1 (omega 1 • (1 : Matrix _ _ ℂ))) (Fin.castAddEmb 1)
          = ((-1 : ℂ) * (-1 : ℂ)) •
              ((placeQutrit (ctrlMat n1 ((-omega 1 ^ 2) • (gateP12 : Matrix _ _ ℂ)))
                  (Fin.castAddEmb 1) *
                placeQutrit (ctrlMat n1 (gateP12 : Matrix _ _ ℂ)) (Fin.castAddEmb 1)) *
                (placeQutrit (gateP12 : Matrix _ _ ℂ) wb *
                  placeQutrit (gateP12 : Matrix _ _ ℂ) wb) *
                placeQutrit (ctrlMat n1 (omega 1 • (1 : Matrix _ _ ℂ))) (Fin.castAddEmb 1)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one,
              Matrix.mul_assoc]
        _ = placeQutrit (ctrlMat n1 (((-omega 1 ^ 2) • (gateP12 : Matrix _ _ ℂ)) *
              (gateP12 : Matrix _ _ ℂ) * (omega 1 • 1))) (Fin.castAddEmb 1) := by
            rw [show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_smul, hP12_sq, Matrix.mul_one,
              ← placeQutrit_mul, ← placeQutrit_mul, ← ctrlMat_mul, ← ctrlMat_mul]
        _ = placeQutrit (ctrlMat n1 ((-1 : ℂ) • 1)) (Fin.castAddEmb 1) := by
            congr 2
            rw [Matrix.smul_mul, hP2_1, Matrix.mul_smul, Matrix.mul_one, smul_smul]
            congr 1; linear_combination -omega_one_pow_three
        _ = placeQutrit (phase1LevelMat n1 (-1)) (Fin.castAddEmb 2) := by
            rw [ctrlMat_smul_one, placeQutrit_placeQutrit, hcast2]
  -- Conjugate `phase1LevelMat n (-1)` by `shiftAllCircuit` (`X` gates only) to move `x`!
  let s : Fin n → ZMod 3 := fun i ↦ 2 - (tritEquiv n).symm x i
  have hσ : shiftAllPerm s ((tritEquiv n).symm x) = topState2 n := by
    ext i; simp [shiftAllPerm_apply, s, topState2_apply]
  have hconj := representsBorrowed_conj_shiftAll htop s
  rwa [permGate_conj_phase1LevelMat (-1) x (shiftAllPerm s) hσ,
    ofTritMatrix_toTritMatrix] at hconj

/-- Helper: `C^m_{|2…2⟩}(H)` on `m + 1` qutrits over `G_1` with 1 borrowed ancilla. -/
theorem ctrlMat_gateH_G1 (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m + 1) 1
      (ofTritMatrix (ctrlMat m (gateH : Matrix (Fin 1 → ZMod 3) _ ℂ))) := by
  -- `C^m(H) = C^m(-ω H) · C^m(-1 · I) · C^m(ω^2 · I)`!
  -- Notice `C^m(-1 · I) = phase1LevelMat m (-1) ⊗ I_3` (uses wire `m` + ancilla `a` = 2 borrowed!),
  -- and `C^m(ω^2 · I) = (phase1LevelMat m ω)^2 ⊗ I_3` (uses wire `m` = 1 borrowed!).
  obtain ⟨CH, hCHo, hCHr⟩ := representsBorrowed_iff.mp (lem_TCHmw m)
  have hCHm := circuitRepresentsBorrowed_iff.mp hCHr
  rw [toTritMatrix_ofTritMatrix] at hCHm
  have hNeg : RepresentsBorrowed (cliffordCyclotomicGateSet 1) m 2
      (ofTritMatrix (phase1LevelMat m (-1))) := by
    have h := lem_minus1 m (tritEquiv m (topState2 m))
    have heq : genNegOne (tritEquiv m (topState2 m)) = ofTritMatrix (phase1LevelMat m (-1)) := by
      have h1 := permGate_conj_phase1LevelMat (-1) (tritEquiv m (topState2 m)) 1 (by simp)
      rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
      rw [← ofTritMatrix_toTritMatrix (genNegOne _), genNegOne_eq_levelMatrix, ← h1]
    rwa [heq] at h
  obtain ⟨CNeg, hCNego, hCNegr⟩ := representsBorrowed_iff.mp hNeg
  have hCNegm := circuitRepresentsBorrowed_iff.mp hCNegr
  rw [toTritMatrix_ofTritMatrix] at hCNegm
  have hOm : RepresentsBorrowed (cliffordCyclotomicGateSet 1) m 1
      (ofTritMatrix (phase1LevelMat m (omega 1))) := by
    have h := lem_w1lvl m (tritEquiv m (topState2 m))
    have heq : genOmega (tritEquiv m (topState2 m)) =
        ofTritMatrix (phase1LevelMat m (omega 1)) := by
      have h1 := permGate_conj_phase1LevelMat (omega 1) (tritEquiv m (topState2 m)) 1 (by simp)
      rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
      rw [← ofTritMatrix_toTritMatrix (genOmega _), genOmega_eq_levelMatrix, ← h1]
    rwa [heq] at h
  obtain ⟨COm, hCOmo, hCOmr⟩ := representsBorrowed_iff.mp hOm
  have hCOmm := circuitRepresentsBorrowed_iff.mp hCOmr
  rw [toTritMatrix_ofTritMatrix] at hCOmm
  let C : QutritCircuit ((m + 1) + 1) :=
    CH ++ CNeg ++ QutritCircuit.mapWires (Fin.castAddEmb 1) (COm ++ COm)
  refine representsBorrowed_iff.mpr ⟨C,
    (hCHo.append hCNego).append ((hCOmo.append hCOmo).mapWires _),
    circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hcast2 : (Fin.castAddEmb 1 : Fin m ↪ Fin (m + 1)).trans (Fin.castAddEmb 1) =
      Fin.castAddEmb 2 := by ext a; rfl
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_mapWires, hCHm, hCNegm, hCOmm]
  rw [← hcast2, ← placeQutrit_placeQutrit, ← ctrlMat_smul_one m (-1),
    ← ctrlMat_smul_one m (omega 1), ← placeQutrit_mul, ← placeQutrit_mul]
  simp only [← ctrlMat_mul]
  congr 2
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [show omega 1 * omega 1 * (-1 * -omega 1) = 1 by linear_combination omega_one_pow_three,
    one_smul]

/-- Helper: conjugating `M` on `n` qutrits (`n + a ≥ 3`) by a `{X, C_{|0⟩} X}` permutation circuit
preserves `RepresentsBorrowed (cliffordCyclotomicGateSet 1) n a` with zero extra ancillae! -/
private theorem representsBorrowed_conj_classicalRev {n a : ℕ} (hN : 3 ≤ n + a)
    {M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ}
    (hM : RepresentsBorrowed (cliffordCyclotomicGateSet 1) n a (ofTritMatrix M))
    {Cσ : QutritCircuit n} {σ : Equiv.Perm (Fin n → ZMod 3)}
    (hCσo : QutritCircuit.IsOver classicalRevGateSet Cσ)
    (hCσm : QutritCircuit.matrix Cσ = (permGate σ : Matrix (Fin n → ZMod 3) _ ℂ)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n a
      (ofTritMatrix ((permGate σ⁻¹ : Matrix _ _ ℂ) * M * (permGate σ : Matrix _ _ ℂ))) := by
  obtain ⟨CM, hCMo, hCMr⟩ := representsBorrowed_iff.mp hM
  have hCMm := circuitRepresentsBorrowed_iff.mp hCMr
  rw [toTritMatrix_ofTritMatrix] at hCMm
  have hCσ_pad : QutritCircuit.IsOver classicalRevGateSet
      (QutritCircuit.mapWires (Fin.castAddEmb a) Cσ) := hCσo.mapWires _
  have hCσi_pad : QutritCircuit.IsOver classicalRevGateSet
      (QutritCircuit.mapWires (Fin.castAddEmb a) (invertClassicalRevCircuit Cσ)) :=
    (invertClassicalRevCircuit_isOver hCσo).mapWires _
  obtain ⟨C1, hC1o, hC1m, _⟩ := compile_in_place_classicalRev hN 1 _ hCσ_pad
  obtain ⟨C2, hC2o, hC2m, _⟩ := compile_in_place_classicalRev hN 1 _ hCσi_pad
  refine representsBorrowed_iff.mpr ⟨C2 ++ CM ++ C1, (hC2o.append hCMo).append hC1o,
    circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix, QutritCircuit.matrix_append, QutritCircuit.matrix_append,
    hC2m, hC1m, hCMm, QutritCircuit.matrix_mapWires, QutritCircuit.matrix_mapWires,
    invertClassicalRevCircuit_matrix hCσo hCσm, hCσm, ← placeQutrit_mul, ← placeQutrit_mul]

/-- Lemma 14 (`lem:TCH`, `main.tex:1449`): for every `n : ℕ` and `x₁ < x₂ < x₃` in `Fin (3 ^ n)`,
the 3-level Hadamard matrix `H_{[x₁, x₂, x₃]}` is representable over `G_1` using 1 borrowed
ancilla. -/
theorem lem_TCH {n : ℕ} (x₁ x₂ x₃ : Fin (3 ^ n)) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genHadamard x₁ x₂ x₃ h12 h23) := by
  cases n with
  | zero => exact absurd (lt_trans h12 h23) (by omega)
  | succ m =>
    cases m with
    | zero =>
      -- `n = 1`: `x₁ < x₂ < x₃` in `Fin 3` forces `x₁ = 0, x₂ = 1, x₃ = 2`, so `genHadamard = H`!
      have hx12 : x₁.1 < x₂.1 := h12
      have hx23 : x₂.1 < x₃.1 := h23
      have hx3lt : x₃.1 < 3 := x₃.isLt
      have hx1 : x₁ = ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
      have hx2 : x₂ = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
      have hx3 : x₃ = ⟨2, by decide⟩ := Fin.ext (by dsimp; omega)
      subst hx1 hx2 hx3
      have hH_eq : genHadamard (n := 3 ^ (0 + 1)) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
          h12 h23 = ofTritMatrix (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
        rw [← ofTritMatrix_toTritMatrix (genHadamard _ _ _ _ _)]
        congr 1; ext u v
        have hH : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) u v =
            matHadamard (tritEquiv 1 u) (tritEquiv 1 v) := by
          rw [coe_gateH]; exact toTritMatrix_apply (n := 1) matHadamard u v
        rw [toTritMatrix_apply, genHadamard_eq_levelMatrix, hH]
        have hrg : ∀ k : Fin 3,
            emb3 (n := 3 ^ (0 + 1)) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ h12 h23 k =
              k := fun k ↦ by
          fin_cases k <;> rfl
        have hr := levelMatrix_apply_range matHadamard
          (emb3 (n := 3 ^ (0 + 1)) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ h12 h23)
          (tritEquiv 1 u) (tritEquiv 1 v)
        rw [hrg, hrg] at hr; exact hr
      rw [hH_eq]
      exact (representsBorrowed_of_mem
        (by simp [mem_cliffordCyclotomicGateSet_iff]) 0).pad (by omega)
    | succ m' =>
      -- `n = m' + 2`: `n + 1 = m' + 3 ≥ 3`; conjugate `ctrlMat (m' + 1) gateH` by `triple_mover`
      let e := tritEquiv (m' + 2)
      obtain ⟨Cσ, σ, hCσo, hCσm, hσ1, hσ23, _⟩ :=
        triple_mover_linear (by omega : 1 ≤ m' + 2) (e.symm x₁) (e.symm x₂) (e.symm x₃)
          (fun h ↦ ne_of_lt h12 (e.symm.injective h))
          (fun h ↦ ne_of_lt (lt_trans h12 h23) (e.symm.injective h))
          (fun h ↦ ne_of_lt h23 (e.symm.injective h))
      have hconj := representsBorrowed_conj_classicalRev (by omega : 3 ≤ (m' + 2) + 1)
        (ctrlMat_gateH_G1 (m' + 1)) hCσo hCσm
      rwa [permGate_conj_ctrlMat_H x₁ x₂ x₃ h12 h23 σ hσ1 hσ23,
        ofTritMatrix_toTritMatrix] at hconj

/-- 2-level swap `X_{[x₁, x₂]}` over `G_1` with 1 borrowed ancilla (`prop:circuits`). -/
theorem swap_2level_G1 {n : ℕ} (x₁ x₂ : Fin (3 ^ n)) (h12 : x₁ < x₂) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genSwap x₁ x₂ h12) := by
  cases n with
  | zero => exact absurd h12 (by omega)
  | succ m =>
    cases m with
    | zero =>
      -- `n = 1`: build `P_{12} = (-I) · H^2` with 1 borrowed ancilla, then shift by `X^d`!
      have hP12 : RepresentsBorrowed (cliffordCyclotomicGateSet 1) 1 1
          (ofTritMatrix (gateP12 : Matrix (Fin 1 → ZMod 3) _ ℂ)) := by
        obtain ⟨Cneg, hCnego, hCnegm⟩ := neg_one_two_qutrit_G1
        let gH0 : PlacedQutritGate 2 := ⟨1, gateH, Fin.castAddEmb 1⟩
        have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [gH0] :=
          QutritCircuit.isOver_iff.mpr fun g hg ↦ by
            rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
            simp [gH0, mem_cliffordCyclotomicGateSet_iff]
        refine representsBorrowed_iff.mpr ⟨Cneg ++ [gH0, gH0],
          hCnego.append (hHo.append hHo), circuitRepresentsBorrowed_iff.mpr ?_⟩
        rw [toTritMatrix_ofTritMatrix, QutritCircuit.matrix_append, hCnegm,
          QutritCircuit.matrix_cons, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
          Matrix.mul_one, PlacedQutritGate.matrix_eq, ← placeQutrit_mul]
        have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
            (-1 : ℂ) • (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
          rw [← sq, gateH_sq, neg_one_smul]
        rw [show gH0.wires = Fin.castAddEmb 1 from rfl, hHsq, placeQutrit_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        simp
      -- On `n = 1`, shift the unique element `z ∉ {x₁, x₂}` to `0` using `shiftAllCircuit`!
      have hsymm : ∀ (c : Fin (3 ^ 1)), (tritEquiv 1).symm c = fun _ ↦ (c.1 : ZMod 3) := fun c ↦ by
        apply (tritEquiv 1).injective
        rw [Equiv.apply_symm_apply]
        have hc3 : c.1 < 3 := by simp
        apply Fin.ext; rw [tritEquiv_one_val, ZMod.val_natCast, Nat.mod_eq_of_lt hc3]
      have hex : ∃ d : ZMod 3,
          (shiftAllPerm (fun _ : Fin 1 ↦ d) ((tritEquiv 1).symm x₁) = topState1 1 ∧
            shiftAllPerm (fun _ : Fin 1 ↦ d) ((tritEquiv 1).symm x₂) = topState2 1) ∨
          (shiftAllPerm (fun _ : Fin 1 ↦ d) ((tritEquiv 1).symm x₁) = topState2 1 ∧
            shiftAllPerm (fun _ : Fin 1 ↦ d) ((tritEquiv 1).symm x₂) = topState1 1) := by
        have hlt : x₁.1 < x₂.1 := h12
        fin_cases x₁ <;> fin_cases x₂
        all_goals try (dsimp only at hlt; omega)
        · refine ⟨1, Or.inl ⟨?_, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
            simp only [shiftAllPerm_apply, hsymm, topState1_apply, topState2_apply] <;> decide
        · refine ⟨2, Or.inr ⟨?_, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
            simp only [shiftAllPerm_apply, hsymm, topState1_apply, topState2_apply] <;> decide
        · refine ⟨0, Or.inl ⟨?_, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
            simp only [shiftAllPerm_apply, hsymm, topState1_apply, topState2_apply] <;> decide
      obtain ⟨d, hd⟩ := hex
      have hconj := representsBorrowed_conj_shiftAll hP12 (fun _ ↦ d)
      have h0P : (gateP12 : Matrix _ _ ℂ) = ctrlMat 0 (gateP12 : Matrix _ _ ℂ) := by
        ext u v; rw [ctrlMat_apply]
        have h0 : ∀ j : Fin 0, u (Fin.castSucc j) = v (Fin.castSucc j) := fun j ↦ Fin.elim0 j
        have h2 : ∀ j : Fin 0, u (Fin.castSucc j) = 2 := fun j ↦ Fin.elim0 j
        rw [ite_of_true' h0, ite_of_true' h2]
        have hu : (fun _ : Fin 1 ↦ u (Fin.last 0)) = u := funext fun i ↦ by fin_cases i; rfl
        have hv : (fun _ : Fin 1 ↦ v (Fin.last 0)) = v := funext fun i ↦ by fin_cases i; rfl
        rw [hu, hv]
      rw [h0P, permGate_conj_ctrlMat_P12 x₁ x₂ h12 (shiftAllPerm (fun _ ↦ d)) hd,
        ofTritMatrix_toTritMatrix] at hconj
      exact hconj
    | succ m' =>
      -- `n = m' + 2`: `C^{m'+1}(P_{12}) = C^{m'+1}(-1 · I) · (C^{m'+1}(H))^2` (1 borrowed ancilla!)
      have hctrlP12 : RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m' + 2) 1
          (ofTritMatrix (ctrlMat (m' + 1) (gateP12 : Matrix _ _ ℂ))) := by
        obtain ⟨CH, hCHo, hCHr⟩ := representsBorrowed_iff.mp (ctrlMat_gateH_G1 (m' + 1))
        have hCHm := circuitRepresentsBorrowed_iff.mp hCHr
        rw [toTritMatrix_ofTritMatrix] at hCHm
        have hNeg : RepresentsBorrowed (cliffordCyclotomicGateSet 1) (m' + 1) 2
            (ofTritMatrix (phase1LevelMat (m' + 1) (-1))) := by
          have h := lem_minus1 (m' + 1) (tritEquiv (m' + 1) (topState2 (m' + 1)))
          have heq : genNegOne (tritEquiv (m' + 1) (topState2 (m' + 1))) =
              ofTritMatrix (phase1LevelMat (m' + 1) (-1)) := by
            have h1 := permGate_conj_phase1LevelMat (-1)
              (tritEquiv (m' + 1) (topState2 (m' + 1))) 1 (by simp)
            rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
            rw [← ofTritMatrix_toTritMatrix (genNegOne _), genNegOne_eq_levelMatrix, ← h1]
          rwa [heq] at h
        obtain ⟨CNeg, hCNego, hCNegr⟩ := representsBorrowed_iff.mp hNeg
        have hCNegm := circuitRepresentsBorrowed_iff.mp hCNegr
        rw [toTritMatrix_ofTritMatrix] at hCNegm
        refine representsBorrowed_iff.mpr ⟨CNeg ++ CH ++ CH, (hCNego.append hCHo).append hCHo,
          circuitRepresentsBorrowed_iff.mpr ?_⟩
        rw [toTritMatrix_ofTritMatrix]
        have hcast2 : (Fin.castAddEmb 1 : Fin (m' + 1) ↪ Fin (m' + 2)).trans (Fin.castAddEmb 1) =
            Fin.castAddEmb 2 := by ext a; rfl
        simp only [QutritCircuit.matrix_append, hCNegm, hCHm]
        rw [← hcast2, ← placeQutrit_placeQutrit, ← ctrlMat_smul_one (m' + 1) (-1),
          ← placeQutrit_mul, ← placeQutrit_mul, ← ctrlMat_mul, ← ctrlMat_mul]
        congr 2
        have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
            (-1 : ℂ) • (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
          rw [← sq, gateH_sq, neg_one_smul]
        rw [Matrix.mul_assoc, hHsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        simp
      let e := tritEquiv (m' + 2)
      obtain ⟨Cσ, σ, hCσo, hCσm, hσ, _⟩ :=
        pair_mover_linear (by omega : 1 ≤ m' + 2) (e.symm x₁) (e.symm x₂)
          (fun h ↦ ne_of_lt h12 (e.symm.injective h))
      have hconj := representsBorrowed_conj_classicalRev (by omega : 3 ≤ (m' + 2) + 1)
        hctrlP12 hCσo hCσm
      rwa [permGate_conj_ctrlMat_P12 x₁ x₂ h12 σ hσ, ofTritMatrix_toTritMatrix] at hconj

/-- Proposition (`prop:circuits`, `main.tex:751, 1461`): explicit borrowed-ancilla requirements for
every element of `S_{3^n}` over `G_1`:
* `(-1)_{[x]}` requires 2 borrowed ancillae,
* `(ω)_{[x]}` requires 1 borrowed ancilla,
* `X_{[x₁, x₂]}` requires 1 borrowed ancilla,
* `H_{[x₁, x₂, x₃]}` requires 1 borrowed ancilla. -/
theorem prop_circuits_G1 (n : ℕ) :
    (∀ x : Fin (3 ^ n), RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 2 (genNegOne x)) ∧
    (∀ x : Fin (3 ^ n), RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genOmega x)) ∧
    (∀ (x₁ x₂ : Fin (3 ^ n)) (h12 : x₁ < x₂),
      RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genSwap x₁ x₂ h12)) ∧
    (∀ (x₁ x₂ x₃ : Fin (3 ^ n)) (h12 : x₁ < x₂) (h23 : x₂ < x₃),
      RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 1 (genHadamard x₁ x₂ x₃ h12 h23)) :=
  ⟨lem_minus1 n, lem_w1lvl n, fun _ _ h ↦ swap_2level_G1 _ _ h,
    fun _ _ _ h12 h23 ↦ lem_TCH _ _ _ h12 h23⟩

/-- Corollary of `prop:circuits`: every `U ∈ genSet (3 ^ n)` is representable over `G_1` using at
most 2 borrowed ancillae. -/
theorem genSet_representsBorrowed_G1 {n : ℕ} {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hU : U ∈ genSet (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) n 2 U := by
  rcases hU with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x₁, x₂, h12, rfl⟩ | ⟨x₁, x₂, x₃, h12, h23, rfl⟩
  · exact lem_minus1 n x
  · exact (lem_w1lvl n x).pad (by omega)
  · exact (swap_2level_G1 x₁ x₂ h12).pad (by omega)
  · exact (lem_TCH x₁ x₂ x₃ h12 h23).pad (by omega)


end

end Papers.arxiv_2405_08136
