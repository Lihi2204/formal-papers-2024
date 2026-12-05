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

public import Papers.arxiv_2405_08136.CircuitConstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.2: Higher-Degree Clifford-Cyclotomic Constructions (arXiv:2405.08136)

This module formalizes the `G_2` (Clifford+`T`) and general `G_k` (`k ≥ 1`) circuit constructions
at the end of Appendix A.2 (`main.tex:1493-1585`), together with exact zero-ancilla gate-set
inclusion compilers (`compile_G1_to_Gk_zero`, `compile_cliffordCyclotomic_mono_zero`):

* `compile_G1_to_Gk_zero`: every `G_1`-circuit compiles into `G_k` (`k : ℕ`) with `0` extra
  ancillae and length `≤ 5 * C.length` (via `Z = H X H^3`).
* `compile_cliffordCyclotomic_mono_zero`: for `1 ≤ k ≤ k'`, every `G_k`-circuit compiles into
  `G_{k'}` with `0` extra ancillae (via `T_{k'}^{3^{k'-k}} = T_k`).
* `lem_omegak1`, `lem_omegak2`, `lem_w2Sdag`: ancilla-free multiply-controlled
  `M_k = diag(1, ω_k, ω_k⁻¹)` and `ω_k (ω_{k-1}†)_{[2]}` gates over `G_k` (`k ≥ 2`).
* `prop_app_ct`: Proposition (`prop:app-ct`, `main.tex:1536`) giving exact borrowed-ancilla counts
  `(-1): 1, (ω₂): 2, X: 0, H: 0` over `G_2`.
* `lem_w2`, `prop_omegaK_1level`: Lemma (`lem:w2`, `main.tex:1528`) and final Proposition
  (`main.tex:1557`) constructing `(ω_k)_{[x]}` over `G_k` using `k` borrowed ancillae for all
  `k ≥ 1`.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### Zero-Ancilla Compilers Between Clifford-Cyclotomic Gate Sets -/

/-- Compiling any `G_1`-circuit into `G_k` (for every `k : ℕ`) with `0` extra ancillae and
constant factor `≤ 5` blowup, replacing `T_1 = Z` by `H X H^3`. -/
theorem compile_G1_to_Gk_zero {N : ℕ} (k : ℕ) (C : QutritCircuit N)
    (hC : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C) :
    ∃ C' : QutritCircuit N,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C' ∧
      QutritCircuit.matrix C' = QutritCircuit.matrix C ∧
      C'.length ≤ 5 * C.length := by
  induction C with
  | nil =>
    exact ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, rfl, by simp⟩
  | cons g rest ih =>
    have hrest : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) rest :=
      QutritCircuit.isOver_iff.mpr fun h hh ↦
        QutritCircuit.isOver_iff.mp hC h (List.mem_cons_of_mem g hh)
    obtain ⟨R', hR'o, hR'm, hR'l⟩ := ih hrest
    have hg : g.IsOver (cliffordCyclotomicGateSet 1) :=
      QutritCircuit.isOver_iff.mp hC g (List.mem_cons_self)
    rcases g with ⟨ar, G, w⟩
    have hg_mem : (⟨ar, G⟩ : Σ m, QutritGate m) ∈ cliffordCyclotomicGateSet 1 :=
      PlacedQutritGate.isOver_iff.mp hg
    rw [mem_cliffordCyclotomicGateSet_iff] at hg_mem
    have hstep : ∃ L : QutritCircuit N,
        QutritCircuit.IsOver (cliffordCyclotomicGateSet k) L ∧
        QutritCircuit.matrix L = (⟨ar, G, w⟩ : PlacedQutritGate N).matrix ∧
        L.length ≤ 5 := by
      rcases hg_mem with h | h | h | h | h
      · cases h
        refine ⟨[⟨1, gateX, w⟩], ?_, ?_, by simp⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨2, gateCX, w⟩], ?_, ?_, by simp⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨3, gateCCX, w⟩], ?_, ?_, by simp⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨1, gateH, w⟩], ?_, ?_, by simp⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        let gH : PlacedQutritGate N := ⟨1, gateH, w⟩
        let gX : PlacedQutritGate N := ⟨1, gateX, w⟩
        refine ⟨[gH, gX, gH, gH, gH], ?_, ?_, by simp⟩
        · rw [QutritCircuit.isOver_iff]; intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;>
            simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gH, gX]
        · simp only [QutritCircuit.matrix_cons, QutritCircuit.matrix_nil, Matrix.mul_one,
            PlacedQutritGate.matrix_eq, gH, gX, ← placeQutrit_mul, gateT_one_eq_gateZ]
          congr 1
          have h1 := congrArg Subtype.val gateH_mul_gateX_mul_gateH_cube
          have h3 : (gateH ^ 3 : QutritGate 1) = gateH * (gateH * gateH) := by
            rw [pow_succ, sq, mul_assoc]
          rw [h3] at h1
          simpa only [MulMemClass.coe_mul, Matrix.mul_assoc] using h1
    obtain ⟨L, hLo, hLm, hLl⟩ := hstep
    refine ⟨L ++ R', hLo.append hR'o, ?_, ?_⟩
    · rw [QutritCircuit.matrix_append, hLm, hR'm, QutritCircuit.matrix_cons]
    · simp only [List.length_append, List.length_cons]; omega

/-- For `1 ≤ k ≤ k'`, `gateT k' ^ (3 ^ (k' - k)) = gateT k`. -/
theorem gateT_pow_three_pow {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    gateT k' ^ (3 ^ (k' - k)) = gateT k := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  clear hkk'
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, gateT_pow_three (by omega), ih]

/-- Helper: repeating a single placed gate `r` times implements its `r`-th power. -/
private theorem matrix_replicate_placed {N a : ℕ} (G : QutritGate a) (w : Fin a ↪ Fin N) (r : ℕ) :
    QutritCircuit.matrix (List.replicate r (⟨a, G, w⟩ : PlacedQutritGate N)) =
      placeQutrit ((G ^ r : QutritGate a) :
        Matrix (Fin a → ZMod 3) (Fin a → ZMod 3) ℂ) w := by
  induction r with
  | zero => simp [placeQutrit_one]
  | succ r ih =>
    rw [List.replicate_succ, QutritCircuit.matrix_cons, ih, PlacedQutritGate.matrix_eq,
      ← placeQutrit_mul]
    congr 1
    rw [pow_succ']
    rfl

/-- Compiling any `G_k`-circuit into `G_{k'}` (`1 ≤ k ≤ k'`) with `0` extra ancillae. -/
theorem compile_cliffordCyclotomic_mono_zero {N k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k')
    (C : QutritCircuit N) (hC : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C) :
    ∃ C' : QutritCircuit N,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k') C' ∧
      QutritCircuit.matrix C' = QutritCircuit.matrix C ∧
      C'.length ≤ 3 ^ (k' - k) * C.length := by
  have h1le : 1 ≤ 3 ^ (k' - k) := Nat.one_le_pow _ _ (by decide)
  induction C with
  | nil =>
    exact ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, rfl, by simp⟩
  | cons g rest ih =>
    have hrest : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) rest :=
      QutritCircuit.isOver_iff.mpr fun h hh ↦
        QutritCircuit.isOver_iff.mp hC h (List.mem_cons_of_mem g hh)
    obtain ⟨R', hR'o, hR'm, hR'l⟩ := ih hrest
    have hg : g.IsOver (cliffordCyclotomicGateSet k) :=
      QutritCircuit.isOver_iff.mp hC g (List.mem_cons_self)
    rcases g with ⟨ar, G, w⟩
    have hg_mem : (⟨ar, G⟩ : Σ m, QutritGate m) ∈ cliffordCyclotomicGateSet k :=
      PlacedQutritGate.isOver_iff.mp hg
    rw [mem_cliffordCyclotomicGateSet_iff] at hg_mem
    have hstep : ∃ L : QutritCircuit N,
        QutritCircuit.IsOver (cliffordCyclotomicGateSet k') L ∧
        QutritCircuit.matrix L = (⟨ar, G, w⟩ : PlacedQutritGate N).matrix ∧
        L.length ≤ 3 ^ (k' - k) := by
      rcases hg_mem with h | h | h | h | h
      · cases h
        refine ⟨[⟨1, gateX, w⟩], ?_, ?_, h1le⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨2, gateCX, w⟩], ?_, ?_, h1le⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨3, gateCCX, w⟩], ?_, ?_, h1le⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        refine ⟨[⟨1, gateH, w⟩], ?_, ?_, h1le⟩
        · simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
            mem_cliffordCyclotomicGateSet_iff]
        · simp
      · cases h
        let gTk' : PlacedQutritGate N := ⟨1, gateT k', w⟩
        refine ⟨List.replicate (3 ^ (k' - k)) gTk', ?_, ?_, by simp⟩
        · rw [QutritCircuit.isOver_iff]; intro u hu
          rw [List.eq_of_mem_replicate hu]
          simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gTk']
        · rw [matrix_replicate_placed, gateT_pow_three_pow hk hkk', PlacedQutritGate.matrix_eq]
    obtain ⟨L, hLo, hLm, hLl⟩ := hstep
    refine ⟨L ++ R', hLo.append hR'o, ?_, ?_⟩
    · rw [QutritCircuit.matrix_append, hLm, hR'm, QutritCircuit.matrix_cons]
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega

/-- Monotonicity of `RepresentsBorrowed (cliffordCyclotomicGateSet k)` with zero extra ancillae
for `1 ≤ k ≤ k'` (`main.tex:1493`). -/
theorem representsBorrowed_cliffordCyclotomic_mono {n a k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k')
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hU : RepresentsBorrowed (cliffordCyclotomicGateSet k) n a U) :
    RepresentsBorrowed (cliffordCyclotomicGateSet k') n a U := by
  obtain ⟨C, hCo, hCr⟩ := representsBorrowed_iff.mp hU
  obtain ⟨C', hC'o, hC'm, _⟩ := compile_cliffordCyclotomic_mono_zero hk hkk' C hCo
  refine representsBorrowed_iff.mpr ⟨C', hC'o, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [hC'm, circuitRepresentsBorrowed_iff.mp hCr]

/-- Helper: `gateT k` raised to `3^k - 1` is the inverse of `gateT k`. -/
theorem gateT_pow_pred_mul_self (k : ℕ) : gateT k ^ (3 ^ k - 1) * gateT k = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide)), gateT_pow_order]

theorem gateT_mul_pow_pred_self (k : ℕ) : gateT k * gateT k ^ (3 ^ k - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide)), gateT_pow_order]

/-! ### Ancilla-Free `S`, `-I`, `P_{12}` and Controlled `P_{12}` over `G_k` (`k ≥ 2`) -/

private theorem placeQutrit_wire1_zero (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) :
    placeQutrit U (wire1 (0 : Fin 1)) = U := by
  ext x y; rw [placeQutrit_apply]
  have hc : ∀ i : Fin 1, (∀ a : Fin 1, wire1 (0 : Fin 1) a ≠ i) → x i = y i := fun i hi ↦
    absurd (by fin_cases i; rfl) (hi 0)
  rw [ite_of_true' hc]
  have hx : x ∘ wire1 (0 : Fin 1) = x := funext fun a ↦ by fin_cases a; rfl
  have hy : y ∘ wire1 (0 : Fin 1) = y := funext fun a ↦ by fin_cases a; rfl
  rw [hx, hy]

/-- For `k ≥ 2`, `gateS` is representable over `G_k` with `0` ancillae (from `lem:sgate`). -/
theorem gateS_zero_Gk {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : QutritCircuit 1,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C = (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  let gT2 : PlacedQutritGate 1 := ⟨1, gateT 2, wire1 0⟩
  let gH : PlacedQutritGate 1 := ⟨1, gateH, wire1 0⟩
  let C2 : QutritCircuit 1 :=
    List.replicate 2 gT2 ++ List.replicate 2 gH ++ List.replicate 8 gT2 ++ List.replicate 2 gH
  have hT2o : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) (List.replicate 2 gT2) := by
    rw [QutritCircuit.isOver_iff]; intro u hu; rw [List.eq_of_mem_replicate hu]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gT2]
  have hT8o : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) (List.replicate 8 gT2) := by
    rw [QutritCircuit.isOver_iff]; intro u hu; rw [List.eq_of_mem_replicate hu]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gT2]
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) (List.replicate 2 gH) := by
    rw [QutritCircuit.isOver_iff]; intro u hu; rw [List.eq_of_mem_replicate hu]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gH]
  have hC2o : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) C2 :=
    ((hT2o.append hHo).append hT8o).append hHo
  have hC2m : QutritCircuit.matrix C2 = (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    simp only [C2, QutritCircuit.matrix_append, gT2, gH, matrix_replicate_placed,
      placeQutrit_wire1_zero]
    have hs := congrArg Subtype.val lem_sgate
    simpa only [MulMemClass.coe_mul] using hs.symm
  obtain ⟨C, hCo, hCm, _⟩ := compile_cliffordCyclotomic_mono_zero (by decide : 1 ≤ 2) hk C2 hC2o
  exact ⟨C, hCo, hCm.trans hC2m⟩

/-- For `k ≥ 2`, global `-I_3` on 1 qutrit is representable over `G_k` with `0` ancillae via
`(S X H)^3 = -I_3`. -/
theorem neg_one_single_qutrit_Gk {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : QutritCircuit 1,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C =
        (-1 : ℂ) • (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  obtain ⟨CS, hCSo, hCSm⟩ := gateS_zero_Gk hk
  let gX : PlacedQutritGate 1 := ⟨1, gateX, wire1 0⟩
  let gH : PlacedQutritGate 1 := ⟨1, gateH, wire1 0⟩
  have hXo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) [gX] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gX]
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) [gH] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gH]
  let B : QutritCircuit 1 := CS ++ [gX, gH]
  have hBo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) B := hCSo.append (hXo.append hHo)
  have hBm : QutritCircuit.matrix B =
      ((gateS * gateX * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    simp only [B, QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
      Matrix.mul_one, hCSm, PlacedQutritGate.matrix_eq, gX, gH, placeQutrit_wire1_zero]
    simp only [MulMemClass.coe_mul, Matrix.mul_assoc]
  refine ⟨B ++ B ++ B, (hBo.append hBo).append hBo, ?_⟩
  simp only [QutritCircuit.matrix_append, hBm]
  simpa [pow_succ, sq] using gateS_mul_X_mul_H_cube

/-- For `k ≥ 2`, `gateP12 = (-I_3) · H^2` is representable over `G_k` with `0` ancillae. -/
theorem gateP12_zero_Gk {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : QutritCircuit 1,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C = (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  obtain ⟨Cneg, hCnego, hCnegm⟩ := neg_one_single_qutrit_Gk hk
  let gH : PlacedQutritGate 1 := ⟨1, gateH, wire1 0⟩
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) [gH] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gH]
  refine ⟨Cneg ++ [gH, gH], hCnego.append (hHo.append hHo), ?_⟩
  simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
    Matrix.mul_one, hCnegm, PlacedQutritGate.matrix_eq, gH, placeQutrit_wire1_zero]
  have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (-1 : ℂ) • (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    rw [← sq, gateH_sq, neg_one_smul]
  rw [hHsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  simp

/-- Any odd permutation `τ` on `n ≥ 1` qutrits is representable over `G_k` (`k ≥ 2`) with `0`
ancillae by factoring `τ = P_{12, 0} · (P_{12, 0} · τ)` where `P_{12, 0} · τ` is even. -/
theorem permGate_zero_Gk {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (τ : Equiv.Perm (Fin n → ZMod 3)) :
    ∃ C : QutritCircuit n,
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C = (permGate τ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  by_cases hsign : Equiv.Perm.sign τ = 1
  · obtain ⟨C0, hC0o, hC0r⟩ := representsBorrowed_iff.mp (thm_daryrev_even τ hsign)
    obtain ⟨C, hCo, hCm⟩ := compile_classicalRev_zero_Gk hk C0 hC0o
    refine ⟨C, hCo, ?_⟩
    rw [hCm, circuitRepresentsBorrowed_iff.mp hC0r, toTritMatrix_ofTritMatrix, placeQutrit_permGate]
    congr 1; apply congrArg permGate; ext x i
    exact congrFun (liftPerm_comp τ (Fin.castAddEmb 0) x) i
  · have hodd : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · exact absurd h hsign
      · exact h
    let w0 : Fin 1 ↪ Fin n := wire1 ⟨0, by omega⟩
    let p0 : Equiv.Perm (Fin n → ZMod 3) := liftPerm permP12 w0
    let σ : Equiv.Perm (Fin n → ZMod 3) := p0 * τ
    have hsign_p0 : Equiv.Perm.sign p0 = -1 := by
      rw [sign_liftPerm, sign_permP12]
    have hsign_σ : Equiv.Perm.sign σ = 1 := by
      rw [map_mul, hsign_p0, hodd]; decide
    obtain ⟨C0, hC0o, hC0r⟩ := representsBorrowed_iff.mp (thm_daryrev_even σ hsign_σ)
    obtain ⟨Cσ, hCσo, hCσm⟩ := compile_classicalRev_zero_Gk hk C0 hC0o
    obtain ⟨CP, hCPo, hCPm⟩ := gateP12_zero_Gk hk
    have hCσ_mat : QutritCircuit.matrix Cσ = (permGate σ : Matrix (Fin n → ZMod 3) _ ℂ) := by
      rw [hCσm, circuitRepresentsBorrowed_iff.mp hC0r, toTritMatrix_ofTritMatrix,
        placeQutrit_permGate]
      congr 1; apply congrArg permGate; ext x i
      exact congrFun (liftPerm_comp σ (Fin.castAddEmb 0) x) i
    refine ⟨QutritCircuit.mapWires w0 CP ++ Cσ, (hCPo.mapWires w0).append hCσo, ?_⟩
    rw [QutritCircuit.matrix_append, QutritCircuit.matrix_mapWires, hCPm, hCσ_mat,
      gateP12_eq_permGate,
      placeQutrit_permGate]
    change ((permGate p0 * permGate σ : QutritGate n) :
      Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = _
    rw [← permGate_mul]
    congr 2
    have hp0_sq : p0 * p0 = 1 := by
      have h := congrArg (fun g : QutritGate 1 ↦ placeQutrit
        (g : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w0) gateP12_sq
      rw [sq, MulMemClass.coe_mul, OneMemClass.coe_one, placeQutrit_mul, placeQutrit_one,
        gateP12_eq_permGate, placeQutrit_permGate] at h
      have h' : (permGate (p0 * p0) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) =
          (permGate (1 : Equiv.Perm (Fin n → ZMod 3)) :
            Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
        simpa [permGate_mul, permGate_one] using h
      exact permGate_injective h'
    calc p0 * (p0 * τ) = (p0 * p0) * τ := (mul_assoc _ _ _).symm
      _ = 1 * τ := by rw [hp0_sq]
      _ = τ := one_mul τ

/-- For `k ≥ 2` and `m : ℕ`, `ctrlMat m gateP12` is representable over `G_k` with `0` ancillae. -/
theorem ctrlMat_P12_zero_Gk {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∃ C : QutritCircuit (m + 1),
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C =
        ctrlMat m (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  let τ : Equiv.Perm (Fin (m + 1) → ZMod 3) :=
    Equiv.swap (topState1 (m + 1)) (topState2 (m + 1))
  obtain ⟨C, hCo, hCm⟩ := permGate_zero_Gk (by omega : 1 ≤ m + 1) hk τ
  refine ⟨C, hCo, hCm.trans ?_⟩
  have htop1 : ∀ u : Fin (m + 1) → ZMod 3, u = topState1 (m + 1) ↔
      (∀ j : Fin m, u (Fin.castSucc j) = 2) ∧ u (Fin.last m) = 1 := fun u ↦
    ⟨fun h ↦ ⟨fun j ↦ by rw [h]; simp [topState1_apply, show j.1 ≠ m by omega],
      by rw [h]; simp [topState1_apply]⟩,
      fun ⟨hp, hl⟩ ↦ funext fun i ↦ Fin.lastCases (by simp [topState1_apply, hl])
        (fun j ↦ by simp [topState1_apply, show j.1 ≠ m by omega, hp j]) i⟩
  have htop2 : ∀ u : Fin (m + 1) → ZMod 3, u = topState2 (m + 1) ↔
      (∀ j : Fin m, u (Fin.castSucc j) = 2) ∧ u (Fin.last m) = 2 := fun u ↦
    ⟨fun h ↦ ⟨fun j ↦ by rw [h]; rfl, by rw [h]; rfl⟩,
      fun ⟨hp, hl⟩ ↦ funext fun i ↦ Fin.lastCases hl hp i⟩
  ext x y
  rw [permGate_apply, ctrlMat_apply]
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hxy : x = y ↔ x (Fin.last m) = y (Fin.last m) :=
      ⟨fun h ↦ congrFun h (Fin.last m), fun hl ↦ funext fun i ↦ Fin.lastCases hl hpref i⟩
    by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
    · rw [ite_of_true' hc, gateP12, permGate_apply]
      have hyc : ∀ j : Fin m, y (Fin.castSucc j) = 2 := fun j ↦ (hpref j).symm.trans (hc j)
      have hpf : ((fun _ : Fin 1 ↦ x (Fin.last m)) = permP12 (fun _ : Fin 1 ↦ y (Fin.last m))) ↔
          x (Fin.last m) = -(y (Fin.last m)) :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      have hτy : x = τ y ↔ x (Fin.last m) = -(y (Fin.last m)) := by
        rcases zmod3_cases (y (Fin.last m)) with hy0 | hy1 | hy2
        · have hne1 : y ≠ topState1 (m + 1) := fun h ↦ by
            have := (htop1 y).mp h; rw [hy0] at this; exact absurd this.2 (by decide)
          have hne2 : y ≠ topState2 (m + 1) := fun h ↦ by
            have := (htop2 y).mp h; rw [hy0] at this; exact absurd this.2 (by decide)
          rw [show τ y = y from Equiv.swap_apply_of_ne_of_ne hne1 hne2, hxy, hy0]
          simp [show -(0 : ZMod 3) = 0 by decide]
        · rw [hy1, show y = topState1 (m + 1) from (htop1 y).mpr ⟨hyc, hy1⟩]
          have hswap : τ (topState1 (m + 1)) = topState2 (m + 1) := Equiv.swap_apply_left _ _
          rw [hswap, htop2 x]
          simp [hc, show -(1 : ZMod 3) = 2 by decide]
        · rw [hy2, show y = topState2 (m + 1) from (htop2 y).mpr ⟨hyc, hy2⟩]
          have hswap : τ (topState2 (m + 1)) = topState1 (m + 1) := Equiv.swap_apply_right _ _
          rw [hswap, htop1 x]
          simp [hc, show -(2 : ZMod 3) = 1 by decide]
      simp only [hτy, hpf]
    · rw [ite_of_false' hc]
      have hyc : ¬ ∀ j : Fin m, y (Fin.castSucc j) = 2 := fun h ↦
        hc fun j ↦ (hpref j).trans (h j)
      have hne1 : y ≠ topState1 (m + 1) := fun h ↦ hyc ((htop1 y).mp h).1
      have hne2 : y ≠ topState2 (m + 1) := fun h ↦ hyc ((htop2 y).mp h).1
      rw [show τ y = y from Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp only [hxy]
  · rw [ite_of_false' hpref]
    have hτpref : ∀ j : Fin m, τ y (Fin.castSucc j) = y (Fin.castSucc j) := fun j ↦ by
      by_cases hy1 : y = topState1 (m + 1)
      · subst hy1
        have hswap : τ (topState1 (m + 1)) = topState2 (m + 1) := Equiv.swap_apply_left _ _
        rw [hswap]; simp [topState1_apply, topState2_apply, show j.1 ≠ m by omega]
      · by_cases hy2 : y = topState2 (m + 1)
        · subst hy2
          have hswap : τ (topState2 (m + 1)) = topState1 (m + 1) := Equiv.swap_apply_right _ _
          rw [hswap]; simp [topState1_apply, topState2_apply, show j.1 ≠ m by omega]
        · rw [show τ y = y from Equiv.swap_apply_of_ne_of_ne hy1 hy2]
    have hne : x ≠ τ y := fun h ↦ hpref fun j ↦ (congrFun h (Fin.castSucc j)).trans (hτpref j)
    rw [ite_of_false' hne]

/-! ### `lem:omegak1`, `lem:omegak2` (`lem:w2Sdag`), and `G_2` Controlled-`(-H)` -/

/-- The single-qutrit diagonal matrix `M_k = diag(1, ω_k, ω_k⁻¹)` of `omegak1` (`main.tex:1565`). -/
noncomputable def omegaKMMat (k : ℕ) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ :=
  Matrix.diagonal fun x ↦
    if x 0 = 0 then 1 else if x 0 = 1 then omega k else (omega k)⁻¹

/-- The single-qutrit diagonal matrix `ω_k (ω_{k-1}†)_{[2]} = diag(ω_k, ω_k, ω_k ω_{k-1}⁻¹)` of
`lem:w2Sdag` (`k = 2`, `main.tex:1510`) and `omegak2` (`main.tex:1570`). -/
noncomputable def omegaKPredSdagMat (k : ℕ) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ :=
  Matrix.diagonal fun x ↦
    omega k * if x 0 = 2 then (omega (k - 1))⁻¹ else 1

/-- Single-qutrit identity for `omegak1`: `P_{12} T_k P_{12} T_k† = diag(1, ω_k, ω_k⁻¹)`. -/
theorem gateP12_mul_gateT_mul_P12_mul_gateT_inv (k : ℕ) :
    (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateT k : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateT k ^ (3 ^ k - 1) : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = omegaKMMat k := by
  have hTinv : ((gateT k ^ (3 ^ k - 1) : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      Matrix.diagonal (fun x : Fin 1 → ZMod 3 ↦ (omega k ^ (x 0).val)⁻¹) := by
    rw [gateT, diagGate_pow]
    ext x y; rw [diagGate_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide)), ← pow_mul, mul_comm,
        pow_mul, omega_pow_three_pow, one_pow]
    · simp [hxy]
  ext x y
  rw [hTinv, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single (permP12 y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (permP12 y)]
    · simp only [gateP12, permGate_apply, gateT, diagGate_apply, ↓reduceIte, mul_one,
        omegaKMMat, Matrix.diagonal_apply]
      have hpp : permP12 (permP12 y) = y := funext fun i ↦ by fin_cases i; simp [permP12_apply]
      rw [hpp]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, one_mul, permP12_apply]
        have hne := omega_ne_zero k
        rcases zmod3_cases (x 0) with h0 | h1 | h2
        · simp [h0]
        · simp only [h1, show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte,
            show -(1 : ZMod 3) = 2 by decide, show (2 : ZMod 3).val = 2 from rfl,
            show (1 : ZMod 3).val = 1 from rfl]
          field_simp [hne]
        · simp only [h2, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
            ↓reduceIte, show -(2 : ZMod 3) = 1 by decide, show (2 : ZMod 3).val = 2 from rfl,
            show (1 : ZMod 3).val = 1 from rfl]
          field_simp [hne]
      · simp [hxy]
    · intro z _ hz; simp [gateT, diagGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [gateP12, permGate_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equation (`omegak1`, `main.tex:1566`): for `k ≥ 2`, `C^m_{|2…2⟩}(M_k)` is representable over
`G_k` with `0` extra ancillae. -/
theorem lem_omegak1 {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∃ C : QutritCircuit (m + 1),
      QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
      QutritCircuit.matrix C = ctrlMat m (omegaKMMat k) := by
  obtain ⟨CP, hCPo, hCPm⟩ := ctrlMat_P12_zero_Gk hk m
  let wlast : Fin 1 ↪ Fin (m + 1) := wire1 (Fin.last m)
  let gT : PlacedQutritGate (m + 1) := ⟨1, gateT k, wlast⟩
  have hTo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) [gT] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gT]
  let CTi : QutritCircuit (m + 1) := List.replicate (3 ^ k - 1) gT
  have hCTio : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) CTi := by
    rw [QutritCircuit.isOver_iff]; intro u hu
    rw [List.eq_of_mem_replicate hu]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gT]
  refine ⟨CP ++ [gT] ++ CP ++ CTi, ((hCPo.append hTo).append hCPo).append hCTio, ?_⟩
  simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_singleton, hCPm, CTi,
    matrix_replicate_placed, PlacedQutritGate.matrix_eq, gT]
  rw [Matrix.mul_assoc (ctrlMat m _), Matrix.mul_assoc (ctrlMat m _),
    placeQutrit_last_mul_ctrlMat_mul_last, ← ctrlMat_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, gateP12_mul_gateT_mul_P12_mul_gateT_inv]
  have h1 := congrArg Subtype.val (gateT_mul_pow_pred_self k)
  simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using h1

/-- Single-qutrit identity for `omegak2` / `lem:w2Sdag`: for `k ≥ 2`,
`T_k† * X^2 * T_k * X = ω_k · (ω_{k-1}†)_{[2]}`. -/
theorem gateT_inv_mul_X_sq_mul_T_mul_X {k : ℕ} (hk : 2 ≤ k) :
    ((gateT k ^ (3 ^ k - 1) : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateX ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateT k : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = omegaKPredSdagMat k := by
  have hTinv : ((gateT k ^ (3 ^ k - 1) : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      Matrix.diagonal (fun x : Fin 1 → ZMod 3 ↦ (omega k ^ (x 0).val)⁻¹) := by
    rw [gateT, diagGate_pow]
    ext x y; rw [diagGate_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide)), ← pow_mul, mul_comm,
        pow_mul, omega_pow_three_pow, one_pow]
    · simp [hxy]
  have hX2 : ((gateX ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (permGate (permX ^ 2) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    rw [gateX, sq, sq, ← permGate_mul]
  ext x y
  rw [hTinv, hX2, Matrix.mul_apply, Finset.sum_eq_single (permX y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (permX y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp only [Matrix.diagonal_apply, gateT, diagGate_apply, gateX, permGate_apply, ↓reduceIte,
          mul_one, omegaKPredSdagMat]
        have hpx : permX ^ 2 * permX = 1 := by
          ext v i; fin_cases i
          change v 0 + 1 + 1 + 1 = v 0
          rw [show v 0 + 1 + 1 + 1 = v 0 + (3 : ZMod 3) by ring,
            show (3 : ZMod 3) = 0 by decide, add_zero]
        have hpx2 : (permX ^ 2) (permX y) = y := by
          have := congrFun (congrArg Equiv.toFun hpx) y; simpa [Equiv.Perm.mul_apply] using this
        rw [hpx2]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, mul_one, permX_apply]
          have hne := omega_ne_zero k
          have h3 := omega_pow_three hk
          rcases zmod3_cases (x 0) with h0 | h1 | h2
          · simp only [h0, show (0 : ZMod 3) ≠ 2 by decide, ↓reduceIte, zero_add,
              show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
              pow_zero, inv_one, one_mul, pow_one, mul_one]
          · simp only [h1, show (1 : ZMod 3) ≠ 2 by decide, ↓reduceIte,
              show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3).val = 1 from rfl,
              show (2 : ZMod 3).val = 2 from rfl, pow_one, mul_one]
            field_simp [hne]
          · simp only [h2, ↓reduceIte, show (2 : ZMod 3) + 1 = 0 by decide,
              show (2 : ZMod 3).val = 2 from rfl, show (0 : ZMod 3).val = 0 from rfl,
              pow_zero, mul_one]
            rw [← h3]
            have hne3 : omega k ^ 3 ≠ 0 := pow_ne_zero 3 hne
            field_simp [hne, hne3]
        · simp [hxy]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro z _ hz; simp [gateT, diagGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [gateX, permGate_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equation (`omegak2`, `main.tex:1572`): for `k ≥ 2` and `m : ℕ`,
`C^m_{|2…2⟩}(ω_k (ω_{k-1}†)_{[2]})` is representable over `G_k` with `0` extra ancillae. -/
theorem lem_omegak2 {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet k) (m + 1) 0
      (ofTritMatrix (ctrlMat m (omegaKPredSdagMat k))) := by
  obtain ⟨CX, hCXo, hCXr⟩ := representsBorrowed_iff.mp (multiCtrlX_ancilla_free_Gk hk m)
  have hCXm := circuitRepresentsBorrowed_iff.mp hCXr
  rw [toTritMatrix_ofTritMatrix] at hCXm
  have hidX : placeQutrit (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) _ ℂ)
      (Fin.castAddEmb 0) = (gateMultiCtrlX m : Matrix _ _ ℂ) := by
    ext x y; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hidX] at hCXm
  let wlast : Fin 1 ↪ Fin (m + 1) := wire1 (Fin.last m)
  let gT : PlacedQutritGate (m + 1) := ⟨1, gateT k, wlast⟩
  have hTo : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) [gT] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gT]
  let CTi : QutritCircuit (m + 1) := List.replicate (3 ^ k - 1) gT
  have hCTio : QutritCircuit.IsOver (cliffordCyclotomicGateSet k) CTi := by
    rw [QutritCircuit.isOver_iff]; intro u hu
    rw [List.eq_of_mem_replicate hu]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, gT]
  let C : QutritCircuit (m + 1) := CTi ++ CX ++ CX ++ [gT] ++ CX
  refine representsBorrowed_iff.mpr ⟨C,
    (((hCTio.append hCXo).append hCXo).append hTo).append hCXo,
    circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hid : placeQutrit (ctrlMat m (omegaKPredSdagMat k)) (Fin.castAddEmb 0) =
      ctrlMat m (omegaKPredSdagMat k) := by
    ext x y; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hid]
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_singleton, hCXm, CTi,
    matrix_replicate_placed, PlacedQutritGate.matrix_eq, gT]
  have hX2 : (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) _ ℂ) *
      (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) _ ℂ) =
      ctrlMat m ((gateX ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    rw [← ctrlMat_gateX, ← ctrlMat_mul, sq]; rfl
  rw [Matrix.mul_assoc (placeQutrit _ wlast), hX2, placeQutrit_last_mul_ctrlMat_mul_last,
    ← ctrlMat_gateX, ← ctrlMat_mul, gateT_inv_mul_X_sq_mul_T_mul_X hk]
  have h1 := congrArg Subtype.val (gateT_pow_pred_mul_self k)
  simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using h1

/-- Lemma (`lem:w2Sdag`, `main.tex:1510`): for every `m : ℕ`, `C^m_{|2…2⟩}(ω_2 S†)` is
representable over `G_2` with `0` extra ancillae. -/
theorem lem_w2Sdag (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 2) (m + 1) 0
      (ofTritMatrix (ctrlMat m (omegaKPredSdagMat 2))) :=
  lem_omegak2 le_rfl m

/-- Algebraic identity `(ω_2 S†)^2 = ω_2^2 · S`, hence
`(ω_2 S†)^2 H (ω_2 S†)^2 H (ω_2 S†)^2 H^2 = -H`. -/
theorem omega2Sdag_interleave_H :
    let W := omegaKPredSdagMat 2
    (W * W) * (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (W * W) * (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (W * W) * ((gateH ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (-1 : ℂ) • (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  intro W
  have hW2 : W * W = (omega 2 ^ 2) • (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    ext x y
    rw [show W = omegaKPredSdagMat 2 from rfl, omegaKPredSdagMat, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.smul_apply, gateS_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      by_cases h2 : x 0 = 2
      · simp only [h2, ↓reduceIte]
        have hne := omega_ne_zero 1
        have h3 := omega_one_pow_three
        have hinv2 : (omega 1)⁻¹ * (omega 1)⁻¹ = omega 1 := by
          field_simp [hne]; linear_combination h3.symm
        calc (omega 2 * (omega 1)⁻¹) * (omega 2 * (omega 1)⁻¹)
            = omega 2 ^ 2 * ((omega 1)⁻¹ * (omega 1)⁻¹) := by ring
          _ = omega 2 ^ 2 * omega 1 := by rw [hinv2]
      · simp only [h2, ↓reduceIte]; ring
    · simp [hxy]
  rw [hW2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [gateS_mul_H_mul_S_mul_H_mul_S_mul_H_sq, smul_smul]
  congr 1
  have h23 : omega 2 ^ 3 = omega 1 := omega_pow_three le_rfl
  have h13 : omega 1 ^ 3 = 1 := omega_one_pow_three
  calc omega 2 ^ 2 * (omega 2 ^ 2 * omega 2 ^ 2) * -omega 1
      = -(omega 2 ^ 3) ^ 2 * omega 1 := by ring
    _ = -omega 1 ^ 3 := by rw [h23]; ring
    _ = -1 := by rw [h13]

/-- For every `m : ℕ`, `C^m_{|2…2⟩}(-H)` is representable over `G_2` with `0` extra ancillae. -/
theorem ctrlMat_neg_gateH_G2 (m : ℕ) :
    ∃ C : QutritCircuit (m + 1),
      QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) C ∧
      QutritCircuit.matrix C =
        ctrlMat m ((-1 : ℂ) • (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) := by
  obtain ⟨CW, hCWo, hCWr⟩ := representsBorrowed_iff.mp (lem_w2Sdag m)
  have hCWm := circuitRepresentsBorrowed_iff.mp hCWr
  rw [toTritMatrix_ofTritMatrix] at hCWm
  have hid : placeQutrit (ctrlMat m (omegaKPredSdagMat 2)) (Fin.castAddEmb 0) =
      ctrlMat m (omegaKPredSdagMat 2) := by
    ext x y; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hid] at hCWm
  let wlast : Fin 1 ↪ Fin (m + 1) := wire1 (Fin.last m)
  let gH : PlacedQutritGate (m + 1) := ⟨1, gateH, wlast⟩
  have hHo : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) [gH] := by
    simp [QutritCircuit.isOver_iff, PlacedQutritGate.isOver_iff,
      mem_cliffordCyclotomicGateSet_iff, gH]
  let CW2 := CW ++ CW
  have hCW2o : QutritCircuit.IsOver (cliffordCyclotomicGateSet 2) CW2 := hCWo.append hCWo
  have hCW2m : QutritCircuit.matrix CW2 =
      ctrlMat m (omegaKPredSdagMat 2 * omegaKPredSdagMat 2) := by
    rw [QutritCircuit.matrix_append, hCWm, ← ctrlMat_mul]
  let C : QutritCircuit (m + 1) := CW2 ++ [gH] ++ CW2 ++ [gH] ++ CW2 ++ [gH, gH]
  refine ⟨C, ((((hCW2o.append hHo).append hCW2o).append hHo).append hCW2o).append (hHo.append hHo),
    ?_⟩
  have hH2 : gH.matrix * gH.matrix =
      placeQutrit ((gateH ^ 2 : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) wlast := by
    simp only [gH, PlacedQutritGate.matrix_eq, ← placeQutrit_mul, sq, MulMemClass.coe_mul]
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
    Matrix.mul_one, hCW2m, hH2]
  rw [PlacedQutritGate.matrix_eq gH]
  rw [ctrlMat_interleave_three, omega2Sdag_interleave_H]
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

/-! ### Proposition (`prop:app-ct`, `main.tex:1536`) & Final Proposition (`main.tex:1557`) -/

/-- Helper: conjugating `RepresentsBorrowed (G_k) n a` by `shiftAllCircuit` (`X`-only) preserves
the exact ancilla count `a`. -/
private theorem representsBorrowed_conj_shiftAll_Gk {n a k : ℕ}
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

/-- 1-level `(-1)_{[x]}` over `G_2` with `1` borrowed ancilla (`prop:app-ct` item 1). -/
theorem neg_one_1level_G2 (n : ℕ) (x : Fin (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 1 (genNegOne x) := by
  have htop : RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 1
      (ofTritMatrix (phase1LevelMat n (-1))) := by
    obtain ⟨CH, hCHo, hCHm⟩ := ctrlMat_neg_gateH_G2 n
    obtain ⟨CP, hCPo, hCPm⟩ := ctrlMat_P12_zero_Gk le_rfl n
    refine representsBorrowed_iff.mpr ⟨CH ++ CH ++ CP, (hCHo.append hCHo).append hCPo,
      circuitRepresentsBorrowed_iff.mpr ?_⟩
    rw [toTritMatrix_ofTritMatrix, QutritCircuit.matrix_append, QutritCircuit.matrix_append,
      hCHm, hCPm, ← ctrlMat_mul, ← ctrlMat_mul, ← ctrlMat_smul_one]
    congr 1
    have hHsq : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
        (-1 : ℂ) • (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
      rw [← sq, gateH_sq, neg_one_smul]
    have hP2 : (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1 := by
      rw [← MulMemClass.coe_mul, ← sq, gateP12_sq]; rfl
    rw [Matrix.smul_mul, Matrix.mul_smul, hHsq, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, hP2, smul_smul, smul_smul]
    norm_num
  let s : Fin n → ZMod 3 := fun i ↦ 2 - (tritEquiv n).symm x i
  have hσ : shiftAllPerm s ((tritEquiv n).symm x) = topState2 n := by
    ext i; simp [shiftAllPerm_apply, s, topState2_apply]
  have hconj := representsBorrowed_conj_shiftAll_Gk htop s
  rwa [permGate_conj_phase1LevelMat (-1) x (shiftAllPerm s) hσ,
    ofTritMatrix_toTritMatrix] at hconj

/-- 2-level swap `X_{[x₁, x₂]}` over `G_2` with `0` borrowed ancillae (`prop:app-ct` item 3). -/
theorem swap_2level_G2 {n : ℕ} (x₁ x₂ : Fin (3 ^ n)) (h12 : x₁ < x₂) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 0 (genSwap x₁ x₂ h12) := by
  have hn : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0; exact absurd h12 (by omega)
  let e := tritEquiv n
  let τ : Equiv.Perm (Fin n → ZMod 3) := Equiv.swap (e.symm x₁) (e.symm x₂)
  obtain ⟨C, hCo, hCm⟩ := permGate_zero_Gk hn le_rfl τ
  refine representsBorrowed_iff.mpr ⟨C, hCo, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [hCm]
  have hid : placeQutrit (toTritMatrix (genSwap x₁ x₂ h12)) (Fin.castAddEmb 0) =
      toTritMatrix (genSwap x₁ x₂ h12) := by
    ext u v; rw [placeQutrit_apply]; split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hid]
  ext u v
  rw [permGate_apply, toTritMatrix_apply, genSwap_eq_levelMatrix]
  have hr0 : emb2 x₁ x₂ h12 0 = x₁ := rfl
  have hr1 : emb2 x₁ x₂ h12 1 = x₂ := rfl
  have hne12 : x₁ ≠ x₂ := ne_of_lt h12
  by_cases hv1 : e v = x₁
  · have hv_eq : v = e.symm x₁ := by rw [← hv1, Equiv.symm_apply_apply]
    have hτv : τ v = e.symm x₂ := by rw [hv_eq]; exact Equiv.swap_apply_left _ _
    rw [hτv]
    by_cases hu2 : e u = x₂
    · have hu_eq : u = e.symm x₂ := by rw [← hu2, Equiv.symm_apply_apply]
      rw [ite_of_true' hu_eq, hu2, hv1]
      exact (levelMatrix_apply_range matSwap (emb2 x₁ x₂ h12) 1 0).symm
    · have hne : u ≠ e.symm x₂ := fun h ↦ hu2 (by rw [h, Equiv.apply_symm_apply])
      rw [ite_of_false' hne]
      by_cases hu1 : e u = x₁
      · rw [hu1, hv1]
        exact (levelMatrix_apply_range matSwap (emb2 x₁ x₂ h12) 0 0).symm
      · have hnot : e u ∉ Set.range (emb2 x₁ x₂ h12) := by
          rintro ⟨a, ha⟩; fin_cases a
          · exact hu1 (ha.symm.trans hr0)
          · exact hu2 (ha.symm.trans hr1)
        rw [levelMatrix_apply_of_not_mem_left _ _ hnot, ite_of_false' (by rw [hv1]; exact hu1)]
  · by_cases hv2 : e v = x₂
    · have hv_eq : v = e.symm x₂ := by rw [← hv2, Equiv.symm_apply_apply]
      have hτv : τ v = e.symm x₁ := by rw [hv_eq]; exact Equiv.swap_apply_right _ _
      rw [hτv]
      by_cases hu1 : e u = x₁
      · have hu_eq : u = e.symm x₁ := by rw [← hu1, Equiv.symm_apply_apply]
        rw [ite_of_true' hu_eq, hu1, hv2]
        exact (levelMatrix_apply_range matSwap (emb2 x₁ x₂ h12) 0 1).symm
      · have hne : u ≠ e.symm x₁ := fun h ↦ hu1 (by rw [h, Equiv.apply_symm_apply])
        rw [ite_of_false' hne]
        by_cases hu2 : e u = x₂
        · rw [hu2, hv2]
          exact (levelMatrix_apply_range matSwap (emb2 x₁ x₂ h12) 1 1).symm
        · have hnot : e u ∉ Set.range (emb2 x₁ x₂ h12) := by
            rintro ⟨a, ha⟩; fin_cases a
            · exact hu1 (ha.symm.trans hr0)
            · exact hu2 (ha.symm.trans hr1)
          rw [levelMatrix_apply_of_not_mem_left _ _ hnot, ite_of_false' (by rw [hv2]; exact hu2)]
    · have hnv1 : v ≠ e.symm x₁ := fun h ↦ hv1 (by rw [h, Equiv.apply_symm_apply])
      have hnv2 : v ≠ e.symm x₂ := fun h ↦ hv2 (by rw [h, Equiv.apply_symm_apply])
      rw [show τ v = v from Equiv.swap_apply_of_ne_of_ne hnv1 hnv2]
      have hnot : e v ∉ Set.range (emb2 x₁ x₂ h12) := by
        rintro ⟨a, ha⟩; fin_cases a
        · exact hv1 (ha.symm.trans hr0)
        · exact hv2 (ha.symm.trans hr1)
      rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot]
      by_cases huv : u = v <;> simp [e, huv]

/-- 3-level Hadamard `H_{[x₁, x₂, x₃]}` over `G_2` with `0` borrowed ancillae (`prop:app-ct`
item 4). -/
theorem hadamard_3level_G2 {n : ℕ} (x₁ x₂ x₃ : Fin (3 ^ n)) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 0 (genHadamard x₁ x₂ x₃ h12 h23) := by
  cases n with
  | zero => exact absurd (lt_trans h12 h23) (by omega)
  | succ m =>
    -- Build `ctrlMat m gateH = ctrlMat m (-H) * ctrlMat m (-I)` with 0 external ancillae!
    obtain ⟨CmH, hCmHo, hCmHm⟩ := ctrlMat_neg_gateH_G2 m
    have hNeg : RepresentsBorrowed (cliffordCyclotomicGateSet 2) m 1
        (ofTritMatrix (phase1LevelMat m (-1))) := by
      have h := neg_one_1level_G2 m (tritEquiv m (topState2 m))
      have heq : genNegOne (tritEquiv m (topState2 m)) = ofTritMatrix (phase1LevelMat m (-1)) := by
        have h1 := permGate_conj_phase1LevelMat (-1) (tritEquiv m (topState2 m)) 1 (by simp)
        rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
        rw [← ofTritMatrix_toTritMatrix (genNegOne _), genNegOne_eq_levelMatrix, ← h1]
      rwa [heq] at h
    obtain ⟨CNeg, hCNego, hCNegr⟩ := representsBorrowed_iff.mp hNeg
    have hCNegm := circuitRepresentsBorrowed_iff.mp hCNegr
    rw [toTritMatrix_ofTritMatrix] at hCNegm
    have hctrlH_m : QutritCircuit.matrix (CmH ++ CNeg) =
        ctrlMat m (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
      rw [QutritCircuit.matrix_append, hCmHm, hCNegm, ← ctrlMat_smul_one, ← ctrlMat_mul]
      congr 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      norm_num
    let e := tritEquiv (m + 1)
    obtain ⟨Cσ0, σ, hCσ0o, hCσ0m, hσ1, hσ23, _⟩ :=
      triple_mover_linear (by omega : 1 ≤ m + 1) (e.symm x₁) (e.symm x₂) (e.symm x₃)
        (fun h ↦ ne_of_lt h12 (e.symm.injective h))
        (fun h ↦ ne_of_lt (lt_trans h12 h23) (e.symm.injective h))
        (fun h ↦ ne_of_lt h23 (e.symm.injective h))
    obtain ⟨Cσ, hCσo, hCσm⟩ := compile_classicalRev_zero_Gk (k := 2) le_rfl Cσ0 hCσ0o
    obtain ⟨Cσi, hCσio, hCσim⟩ :=
      compile_classicalRev_zero_Gk (k := 2) le_rfl (invertClassicalRevCircuit Cσ0)
        (invertClassicalRevCircuit_isOver hCσ0o)
    refine representsBorrowed_iff.mpr ⟨Cσi ++ (CmH ++ CNeg) ++ Cσ,
      (hCσio.append (hCmHo.append hCNego)).append hCσo, circuitRepresentsBorrowed_iff.mpr ?_⟩
    have hid : placeQutrit (toTritMatrix (genHadamard x₁ x₂ x₃ h12 h23)) (Fin.castAddEmb 0) =
        toTritMatrix (genHadamard x₁ x₂ x₃ h12 h23) := by
      ext u v; rw [placeQutrit_apply]; split_ifs with h
      · rfl
      · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
    rw [hid, QutritCircuit.matrix_append, QutritCircuit.matrix_append, hCσim, hCσm, hctrlH_m,
      invertClassicalRevCircuit_matrix hCσ0o hCσ0m, hCσ0m,
      permGate_conj_ctrlMat_H x₁ x₂ x₃ h12 h23 σ hσ1 hσ23]

/-- 1-level `ω_k` phase matrix `(ω_k)_{[x]}` on `n` qutrits (`main.tex:1557`). -/
noncomputable def genOmegaK (k : ℕ) {n : ℕ} (x : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  levelMatrix (Matrix.of fun (_ _ : Fin 1) ↦ omega k) (emb1 x)

/-- Final Proposition (`main.tex:1557`, `omegak3`): for every `k ≥ 1`, `n : ℕ`, and
`x : Fin (3 ^ n)`, the 1-level matrix `(ω_k)_{[x]}` is representable over `G_k` using `k`
borrowed ancillae. -/
theorem prop_omegaK_1level {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x : Fin (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet k) n k (genOmegaK k x) := by
  induction k generalizing n with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => exact lem_w1lvl n x
    | succ m =>
      -- `k = m + 2 ≥ 2`: build `phase1LevelMat n (omega (m + 2))` using `1 + (m + 1) = m + 2`
      -- borrowed ancillae from `lem_omegak2` and the IH for `m + 1`!
      have htop : RepresentsBorrowed (cliffordCyclotomicGateSet (m + 2)) n (m + 2)
          (ofTritMatrix (phase1LevelMat n (omega (m + 2)))) := by
        obtain ⟨CW, hCWo, hCWr⟩ :=
          representsBorrowed_iff.mp (lem_omegak2 (k := m + 2) (by omega) n)
        have hCWm := circuitRepresentsBorrowed_iff.mp hCWr
        rw [toTritMatrix_ofTritMatrix] at hCWm
        have hidW : placeQutrit (ctrlMat n (omegaKPredSdagMat (m + 2))) (Fin.castAddEmb 0) =
            ctrlMat n (omegaKPredSdagMat (m + 2)) := by
          ext u v; rw [placeQutrit_apply]; split_ifs with h
          · rfl
          · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
        rw [hidW] at hCWm
        have hprev_raw :=
          representsBorrowed_cliffordCyclotomic_mono (k' := m + 2) (by omega : 1 ≤ m + 1) (by omega)
            (ih (by omega : 1 ≤ m + 1) (n + 1) (tritEquiv (n + 1) (topState2 (n + 1))))
        have hprev_eq : genOmegaK (m + 1) (tritEquiv (n + 1) (topState2 (n + 1))) =
            ofTritMatrix (phase1LevelMat (n + 1) (omega (m + 1))) := by
          have h1 := permGate_conj_phase1LevelMat (omega (m + 1))
            (tritEquiv (n + 1) (topState2 (n + 1))) 1 (by simp)
          rw [inv_one, permGate_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
          rw [← ofTritMatrix_toTritMatrix (genOmegaK (m + 1) _), genOmegaK, ← h1]
        rw [hprev_eq] at hprev_raw
        obtain ⟨CP, hCPo, hCPr⟩ := representsBorrowed_iff.mp hprev_raw
        have hCPm := circuitRepresentsBorrowed_iff.mp hCPr
        rw [toTritMatrix_ofTritMatrix] at hCPm
        let emb_n1 : Fin (n + 1) ↪ Fin (n + (m + 2)) :=
          (Fin.castAddEmb (m + 1)).trans (Fin.castOrderIso (by omega)).toEmbedding
        let emb_p : Fin ((n + 1) + (m + 1)) ↪ Fin (n + (m + 2)) :=
          (Fin.castOrderIso (by omega)).toEmbedding
        let C : QutritCircuit (n + (m + 2)) :=
          QutritCircuit.mapWires emb_n1 CW ++ QutritCircuit.mapWires emb_p CP
        refine representsBorrowed_iff.mpr ⟨C, (hCWo.mapWires _).append (hCPo.mapWires _),
          circuitRepresentsBorrowed_iff.mpr ?_⟩
        rw [toTritMatrix_ofTritMatrix, QutritCircuit.matrix_append, QutritCircuit.matrix_mapWires,
          QutritCircuit.matrix_mapWires, hCWm, hCPm, placeQutrit_placeQutrit]
        have heq_emb : (Fin.castAddEmb (m + 1) : Fin (n + 1) ↪ Fin ((n + 1) + (m + 1))).trans
            emb_p = emb_n1 := by ext a; rfl
        rw [heq_emb, ← placeQutrit_mul]
        have hph_ctrl : phase1LevelMat (n + 1) (omega (m + 1)) =
            ctrlMat n (Matrix.diagonal fun u : Fin 1 → ZMod 3 ↦
              if u 0 = 2 then omega (m + 1) else 1) := by
          ext u v; rw [phase1LevelMat_apply, ctrlMat_apply]
          by_cases hpref : ∀ j : Fin n, u (Fin.castSucc j) = v (Fin.castSucc j)
          · rw [ite_of_true' hpref]
            have huv : u = v ↔ u (Fin.last n) = v (Fin.last n) :=
              ⟨fun h ↦ congrFun h (Fin.last n),
                fun hl ↦ funext fun i ↦ Fin.lastCases hl hpref i⟩
            have htop : u = topState2 (n + 1) ↔
                (∀ j : Fin n, u (Fin.castSucc j) = 2) ∧ u (Fin.last n) = 2 :=
              ⟨fun h ↦ ⟨fun j ↦ congrFun h (Fin.castSucc j), congrFun h (Fin.last n)⟩,
                fun ⟨hp, hl⟩ ↦ funext fun i ↦ Fin.lastCases hl hp i⟩
            by_cases hlast : u (Fin.last n) = v (Fin.last n)
            · rw [ite_of_true' (huv.mpr hlast)]
              by_cases hc : ∀ j : Fin n, u (Fin.castSucc j) = 2
              · rw [ite_of_true' hc, Matrix.diagonal_apply]
                have hf : (fun _ : Fin 1 ↦ u (Fin.last n)) = (fun _ : Fin 1 ↦ v (Fin.last n)) :=
                  funext fun _ ↦ hlast
                rw [ite_of_true' hf]
                by_cases h2 : u (Fin.last n) = 2
                · rw [ite_of_true' h2, ite_of_true' (htop.mpr ⟨hc, h2⟩)]
                · rw [ite_of_false' h2, ite_of_false' (fun h ↦ h2 (htop.mp h).2)]
              · rw [ite_of_false' hc, ite_of_true' hlast,
                  ite_of_false' (fun h ↦ hc (htop.mp h).1)]
            · rw [ite_of_false' (fun h ↦ hlast (huv.mp h))]
              by_cases hc : ∀ j : Fin n, u (Fin.castSucc j) = 2
              · rw [ite_of_true' hc, Matrix.diagonal_apply]
                have hf : (fun _ : Fin 1 ↦ u (Fin.last n)) ≠ (fun _ : Fin 1 ↦ v (Fin.last n)) :=
                  fun h ↦ hlast (congrFun h 0)
                rw [ite_of_false' hf]
              · rw [ite_of_false' hc, ite_of_false' hlast]
          · rw [ite_of_false' hpref]
            have hne : u ≠ v := fun h ↦ hpref fun j ↦ congrFun h (Fin.castSucc j)
            rw [ite_of_false' hne]
        rw [hph_ctrl, ← ctrlMat_mul]
        have hdiag_prod : omegaKPredSdagMat (m + 2) *
            (Matrix.diagonal fun u : Fin 1 → ZMod 3 ↦ if u 0 = 2 then omega (m + 1) else 1) =
            omega (m + 2) • (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
          ext u v
          rw [omegaKPredSdagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, mul_one]
            by_cases h2 : u 0 = 2
            · simp only [h2, ↓reduceIte]
              rw [show m + 2 - 1 = m + 1 by omega, mul_assoc,
                inv_mul_cancel₀ (omega_ne_zero (m + 1)), mul_one]
            · simp [h2]
          · simp [huv]
        rw [hdiag_prod, ctrlMat_smul_one, placeQutrit_placeQutrit]
        congr 1
      let s : Fin n → ZMod 3 := fun i ↦ 2 - (tritEquiv n).symm x i
      have hσ : shiftAllPerm s ((tritEquiv n).symm x) = topState2 n := by
        ext i; simp [shiftAllPerm_apply, s, topState2_apply]
      have hconj := representsBorrowed_conj_shiftAll_Gk htop s
      rwa [permGate_conj_phase1LevelMat (omega (m + 2)) x (shiftAllPerm s) hσ,
        ofTritMatrix_toTritMatrix] at hconj

/-- Lemma (`lem:w2`, `main.tex:1528`): `(ω_2)_{[x]}` is representable over `G_2` using `2`
borrowed ancillae. -/
theorem lem_w2 (n : ℕ) (x : Fin (3 ^ n)) :
    RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 2 (genOmegaK 2 x) :=
  prop_omegaK_1level (by decide : 1 ≤ 2) n x

/-- Proposition (`prop:app-ct`, `main.tex:1536`): exact borrowed-ancilla requirements over
`G_2 = {X, CX, CCX, H, T_2}`:
* `(-1)_{[x]}` requires `1` borrowed ancilla,
* `(ω_2)_{[x]}` requires `2` borrowed ancillae,
* `X_{[x₁, x₂]}` requires `0` borrowed ancillae,
* `H_{[x₁, x₂, x₃]}` requires `0` borrowed ancillae. -/
theorem prop_app_ct (n : ℕ) :
    (∀ x : Fin (3 ^ n), RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 1 (genNegOne x)) ∧
    (∀ x : Fin (3 ^ n), RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 2 (genOmegaK 2 x)) ∧
    (∀ (x₁ x₂ : Fin (3 ^ n)) (h12 : x₁ < x₂),
      RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 0 (genSwap x₁ x₂ h12)) ∧
    (∀ (x₁ x₂ x₃ : Fin (3 ^ n)) (h12 : x₁ < x₂) (h23 : x₂ < x₃),
      RepresentsBorrowed (cliffordCyclotomicGateSet 2) n 0 (genHadamard x₁ x₂ x₃ h12 h23)) :=
  ⟨neg_one_1level_G2 n, lem_w2 n, fun _ _ h ↦ swap_2level_G2 _ _ h,
    fun _ _ _ h12 h23 ↦ hadamard_3level_G2 _ _ _ h12 h23⟩

end

end Papers.arxiv_2405_08136
