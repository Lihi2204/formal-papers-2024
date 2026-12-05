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

public import Papers.arxiv_2405_08136.ReversibleLinear

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear-Size Basis-State Movers and In-Place Reversible Compilation (arXiv:2405.08136)

This module builds the explicit `O(n)` ancilla-free basis-state mover circuits over
`classicalRevGateSet = {X, C_{|0⟩} X}`, together with in-place compilation into `G_k`:

* `invertClassicalRevCircuit`: explicit length-`2 L` inverse for any `{X, C_{|0⟩} X}`-circuit.
* `compile_in_place_classicalRev`: compiles any `{X, C_{|0⟩} X}`-circuit on `N ≥ 3` wires into
  `G_k` (`k ≥ 1`) with zero extra ancillae and at most `7 * C.length` gates.
* `compile_classicalRev_zero_Gk`: compiles any `{X, C_{|0⟩} X}`-circuit on `N` wires into `G_k`
  (`k ≥ 2`) with zero extra ancillae.
* `topState2`, `topState1`, `topState0`: the canonical top computational basis states
  `(2,…,2)`, `(2,…,2,1)`, `(2,…,2,0)`.
* `single_mover_linear` (`≤ 2n`, using `X` only), `pair_mover_linear` (`≤ 8n + 8`), and
  `triple_mover_linear` (`≤ 14n + 14`): explicit ancilla-free `{X, C_{|0⟩} X}` circuits moving
  1, 2, or 3 distinct basis states to the top states.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

/-! ### Explicit Inverse and In-Place Compilation of `{X, C_{|0⟩} X}` Circuits -/

/-- Invert any circuit over `classicalRevGateSet = {X, C_{|0⟩} X}` by reversing and duplicating
every gate twice (since `X^3 = 1` and `(C_{|0⟩} X)^3 = 1`). Length is `2 * C.length`. -/
def invertClassicalRevCircuit {n : ℕ} (C : QutritCircuit n) : QutritCircuit n :=
  C.reverse.flatMap fun g ↦ [g, g]

theorem invertClassicalRevCircuit_length {n : ℕ} (C : QutritCircuit n) :
    (invertClassicalRevCircuit C).length = 2 * C.length := by
  induction C with
  | nil => simp [invertClassicalRevCircuit]
  | cons g gs ih =>
    simp only [invertClassicalRevCircuit, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem invertClassicalRevCircuit_isOver {n : ℕ} {C : QutritCircuit n}
    (hC : QutritCircuit.IsOver classicalRevGateSet C) :
    QutritCircuit.IsOver classicalRevGateSet (invertClassicalRevCircuit C) := by
  rw [QutritCircuit.isOver_iff] at hC ⊢
  intro g hg
  simp only [invertClassicalRevCircuit, List.mem_flatMap, List.mem_reverse,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨g₀, hg₀, rfl | rfl⟩ := hg <;> exact hC g hg₀

/-- `invertClassicalRevCircuit C` implements the inverse permutation `σ⁻¹` whenever `C` implements
`σ` over `classicalRevGateSet`. -/
theorem invertClassicalRevCircuit_matrix {n : ℕ} {C : QutritCircuit n}
    (hC : QutritCircuit.IsOver classicalRevGateSet C) {σ : Equiv.Perm (Fin n → ZMod 3)}
    (hm : QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) :
    QutritCircuit.matrix (invertClassicalRevCircuit C) =
      (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  have hmul : QutritCircuit.matrix (invertClassicalRevCircuit C) * QutritCircuit.matrix C = 1 := by
    clear hm σ
    induction C with
    | nil => simp [invertClassicalRevCircuit]
    | cons g gs ih =>
      have hC' := QutritCircuit.isOver_iff.mp hC
      have hg : g.IsOver classicalRevGateSet := hC' g (by simp)
      have hgs : QutritCircuit.IsOver classicalRevGateSet gs :=
        QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
      have hcube : g.matrix * g.matrix * g.matrix = 1 := by
        rw [PlacedQutritGate.matrix_eq, ← placeQutrit_mul, ← placeQutrit_mul]
        have h3 : ((g.gate ^ 3 : QutritGate g.arity) :
            Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) = 1 := by
          have hp := PlacedQutritGate.isOver_iff.mp hg
          rw [mem_classicalRevGateSet_iff] at hp
          cases g with
          | mk ar gt w =>
            simp only [Sigma.mk.inj_iff] at hp
            rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · have h' : gt = gateX := eq_of_heq h; subst h'; rw [gateX_pow_three]; rfl
            · have h' : gt = gateC0X := eq_of_heq h; subst h'; rw [gateC0X_pow_three]; rfl
        have h3' : (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) *
            (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) *
            (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) = 1 := by
          simpa [pow_succ, sq, SubmonoidClass.coe_pow] using h3
        rw [h3', placeQutrit_one]
      simp only [invertClassicalRevCircuit, List.reverse_cons, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, QutritCircuit.matrix_append,
        QutritCircuit.matrix_cons, QutritCircuit.matrix_nil, Matrix.mul_one]
      calc QutritCircuit.matrix (invertClassicalRevCircuit gs) * (g.matrix * g.matrix) *
            (g.matrix * QutritCircuit.matrix gs)
          = QutritCircuit.matrix (invertClassicalRevCircuit gs) *
              (g.matrix * g.matrix * g.matrix) * QutritCircuit.matrix gs := by
            simp only [Matrix.mul_assoc]
        _ = QutritCircuit.matrix (invertClassicalRevCircuit gs) * QutritCircuit.matrix gs := by
            rw [hcube, Matrix.mul_one]
        _ = 1 := ih hgs
  have hinv : (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) *
      (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = 1 := by
    change ((permGate σ * permGate σ⁻¹ : QutritGate n) :
      Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = 1
    rw [← permGate_mul, mul_inv_cancel, permGate_one]; rfl
  calc QutritCircuit.matrix (invertClassicalRevCircuit C)
      = QutritCircuit.matrix (invertClassicalRevCircuit C) * 1 := (Matrix.mul_one _).symm
    _ = QutritCircuit.matrix (invertClassicalRevCircuit C) *
          ((permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) *
            (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) := by rw [hinv]
    _ = (QutritCircuit.matrix (invertClassicalRevCircuit C) * QutritCircuit.matrix C) *
          (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
        rw [← hm, Matrix.mul_assoc]
    _ = (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by rw [hmul, Matrix.one_mul]

/-- Any circuit over `classicalRevGateSet = {X, C_{|0⟩} X}` on `N ≥ 3` wires compiles in-place
into `cliffordCyclotomicGateSet k` (`k ≥ 1`) with zero extra ancillae and length `≤ 7 * C.length`,
borrowing one unused wire inside `Fin N` for each 2-qutrit `C_{|0⟩} X` gate. -/
theorem compile_in_place_classicalRev {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    (C : QutritCircuit N) (hC : QutritCircuit.IsOver classicalRevGateSet C) :
    ∃ C' : QutritCircuit N, QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C' ∧
      QutritCircuit.matrix C' = QutritCircuit.matrix C ∧ C'.length ≤ 7 * C.length := by
  have hsim := classicalRev_sim_cliffordCyclotomic_bound k
  induction C with
  | nil =>
    exact ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, rfl, by simp⟩
  | cons g gs ih =>
    have hC' := QutritCircuit.isOver_iff.mp hC
    have hg : (⟨g.arity, g.gate⟩ : Σ m, QutritGate m) ∈ classicalRevGateSet :=
      PlacedQutritGate.isOver_iff.mp (hC' g (by simp))
    have hgs : QutritCircuit.IsOver classicalRevGateSet gs :=
      QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
    have har : g.arity ≤ 2 := by
      rw [mem_classicalRevGateSet_iff] at hg
      rcases hg with h | h
      · have := (Sigma.mk.inj_iff.mp h).1; omega
      · have := (Sigma.mk.inj_iff.mp h).1; omega
    obtain ⟨Cg, hCgo, hCgr, hCgl⟩ := hsim ⟨g.arity, g.gate⟩ hg
    obtain ⟨Cgs, hCgso, hCgsm, hCgsl⟩ := ih hgs
    have hlt : (Finset.univ.image g.wires).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_image_of_injective _ g.wires.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨wfree, _, hwfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hwfree' : ∀ a : Fin g.arity, g.wires a ≠ wfree := fun a ha ↦
      hwfree (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    let emb : Fin (g.arity + 1) ↪ Fin N :=
      { toFun := fun i ↦ if h : i.1 < g.arity then g.wires ⟨i.1, h⟩ else wfree
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij with hi hj hj
          · exact Fin.ext (Fin.mk.inj (g.wires.injective hij))
          · exact absurd hij (hwfree' _)
          · exact absurd hij.symm (hwfree' _)
          · exact Fin.ext (by omega) }
    have hemb_cast : (Fin.castAddEmb 1).trans emb = g.wires := by
      ext a
      change (if h : a.1 < g.arity then g.wires ⟨a.1, h⟩ else wfree).1 = (g.wires a).1
      split_ifs with h
      · rfl
      · exact absurd a.isLt h
    refine ⟨QutritCircuit.mapWires emb Cg ++ Cgs, (hCgo.mapWires emb).append hCgso, ?_, ?_⟩
    · rw [QutritCircuit.matrix_append, hCgr.matrix_mapWires emb, hemb_cast,
        toTritMatrix_ofTritMatrix, hCgsm, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq]
    · simp only [List.length_append, QutritCircuit.length_mapWires, List.length_cons]
      omega

/-- Any circuit over `classicalRevGateSet` compiles ancilla-free into `G_k` for all `k ≥ 2`. -/
theorem compile_classicalRev_zero_Gk {N k : ℕ} (hk : 2 ≤ k)
    (C : QutritCircuit N) (hC : QutritCircuit.IsOver classicalRevGateSet C) :
    ∃ C' : QutritCircuit N, QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C' ∧
      QutritCircuit.matrix C' = QutritCircuit.matrix C := by
  have hrep := compile_circuit_borrowed (classicalRev_sim_Gk_zero hk) C hC
  obtain ⟨C', hC'o, hC'r⟩ := representsBorrowed_iff.mp hrep
  have hm := circuitRepresentsBorrowed_iff.mp hC'r
  rw [toTritMatrix_ofTritMatrix] at hm
  have hid : placeQutrit (QutritCircuit.matrix C) (Fin.castAddEmb 0) = QutritCircuit.matrix C := by
    ext x y; rw [placeQutrit_apply]
    split_ifs with h
    · rfl
    · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
  rw [hid] at hm
  exact ⟨C', hC'o, hm⟩

/-! ### Top Basis States and Primitive Wire/Controlled Shifts -/

/-- The all-`2` basis state `|2…2⟩`. -/
@[expose] def topState2 (n : ℕ) : Fin n → ZMod 3 := fun _ ↦ 2

/-- Entrywise formula for `topState2`. -/
theorem topState2_apply (n : ℕ) (i : Fin n) : topState2 n i = 2 := rfl

/-- The second-largest basis state `|2…21⟩` (`n ≥ 1`). -/
@[expose] def topState1 (n : ℕ) : Fin n → ZMod 3 :=
  fun i ↦ if i.1 = n - 1 then 1 else 2

/-- Entrywise formula for `topState1`. -/
theorem topState1_apply (n : ℕ) (i : Fin n) :
    topState1 n i = if i.1 = n - 1 then 1 else 2 := rfl

/-- The third-largest basis state `|2…20⟩` (`n ≥ 1`). -/
@[expose] def topState0 (n : ℕ) : Fin n → ZMod 3 :=
  fun i ↦ if i.1 = n - 1 then 0 else 2

/-- Entrywise formula for `topState0`. -/
theorem topState0_apply (n : ℕ) (i : Fin n) :
    topState0 n i = if i.1 = n - 1 then 0 else 2 := rfl

private theorem permGate_coe_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n → ZMod 3)) :
    (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) *
      (permGate τ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) =
      (permGate (σ * τ) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  change ((permGate σ * permGate τ : QutritGate n) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = _
  rw [← permGate_mul]

/-- Primitive `X^d` on wire `i` (`d : ZMod 3`), length `≤ 2` over `{X}` (hence over both
`classicalRevGateSet` and `cliffordCyclotomicGateSet k`). -/
private def wireShiftCircuit {n : ℕ} (i : Fin n) (d : ZMod 3) : QutritCircuit n :=
  List.replicate d.val ⟨1, gateX, wire1 i⟩

private def wireShiftPerm {n : ℕ} (i : Fin n) (d : ZMod 3) : Equiv.Perm (Fin n → ZMod 3) where
  toFun x k := if k = i then x k + d else x k
  invFun x k := if k = i then x k - d else x k
  left_inv x := funext fun k ↦ by by_cases h : k = i <;> simp [h]
  right_inv x := funext fun k ↦ by by_cases h : k = i <;> simp [h]

private theorem wireShiftCircuit_isOver_G {n : ℕ} (G : Set (Σ m, QutritGate m))
    (hX : (⟨1, gateX⟩ : Σ m, QutritGate m) ∈ G) (i : Fin n) (d : ZMod 3) :
    QutritCircuit.IsOver G (wireShiftCircuit i d) :=
  QutritCircuit.isOver_iff.mpr fun g hg ↦ by
    rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]; exact hX

private theorem wireShiftCircuit_spec {n : ℕ} (i : Fin n) (d : ZMod 3) :
    QutritCircuit.IsOver classicalRevGateSet (wireShiftCircuit i d) ∧
    QutritCircuit.matrix (wireShiftCircuit i d) =
      (permGate (wireShiftPerm i d) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
    (wireShiftCircuit i d).length ≤ 2 := by
  refine ⟨wireShiftCircuit_isOver_G classicalRevGateSet (by simp [mem_classicalRevGateSet_iff]) i d,
    ?_, by simp only [wireShiftCircuit, List.length_replicate]; exact Nat.le_of_lt_succ d.val_lt⟩
  have hrep : ∀ m : ℕ,
      QutritCircuit.matrix (List.replicate m ⟨1, gateX, wire1 i⟩) =
        (permGate (wireShiftPerm i (m : ZMod 3)) :
          Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
    intro m; induction m with
    | zero =>
      simp only [List.replicate_zero, QutritCircuit.matrix_nil, Nat.cast_zero]
      have h1 : wireShiftPerm i 0 = 1 := by ext x k; by_cases h : k = i <;> simp [wireShiftPerm, h]
      rw [h1, permGate_one, OneMemClass.coe_one]
    | succ m ih =>
      rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
        gateX_eq_permGate, placeQutrit_permGate, permGate_coe_mul]
      congr 1; apply congrArg permGate; ext x k
      rw [Equiv.Perm.mul_apply]
      by_cases hk : k = i
      · subst hk
        have h1 := congrFun (liftPerm_comp permX (wire1 k) (wireShiftPerm k m x)) 0
        change liftPerm permX (wire1 k) (wireShiftPerm k m x) k = wireShiftPerm k m x k + 1 at h1
        rw [h1]; simp [wireShiftPerm, add_assoc]
      · rw [liftPerm_not_mem _ _ _ fun a ha ↦ hk (ha.symm.trans rfl)]
        simp [wireShiftPerm, hk]
  simpa only [wireShiftCircuit, ZMod.natCast_zmod_val] using hrep d.val

/-- Apply independent `X^{s i}` shifts across all wires `i : Fin n`, using only `X` gates
(length `≤ 2 * n`). -/
def shiftAllCircuit {n : ℕ} (s : Fin n → ZMod 3) : QutritCircuit n :=
  (List.finRange n).flatMap fun i ↦ wireShiftCircuit i (s i)

/-- Permutation implemented by `shiftAllCircuit s`: adds `s k` to coordinate `k`. -/
@[expose] def shiftAllPerm {n : ℕ} (s : Fin n → ZMod 3) : Equiv.Perm (Fin n → ZMod 3) where
  toFun x k := x k + s k
  invFun x k := x k - s k
  left_inv x := funext fun k ↦ by ring
  right_inv x := funext fun k ↦ by ring

/-- Entrywise formula for `shiftAllPerm`. -/
theorem shiftAllPerm_apply {n : ℕ} (s x : Fin n → ZMod 3) (k : Fin n) :
    shiftAllPerm s x k = x k + s k := rfl

theorem shiftAllCircuit_isOver_G {n : ℕ} (G : Set (Σ m, QutritGate m))
    (hX : (⟨1, gateX⟩ : Σ m, QutritGate m) ∈ G) (s : Fin n → ZMod 3) :
    QutritCircuit.IsOver G (shiftAllCircuit s) := by
  rw [QutritCircuit.isOver_iff]
  intro g hg
  simp only [shiftAllCircuit, List.mem_flatMap] at hg
  obtain ⟨i, _, hgi⟩ := hg
  exact QutritCircuit.isOver_iff.mp (wireShiftCircuit_isOver_G G hX i (s i)) g hgi

theorem shiftAllCircuit_spec {n : ℕ} (s : Fin n → ZMod 3) :
    QutritCircuit.IsOver classicalRevGateSet (shiftAllCircuit s) ∧
    QutritCircuit.matrix (shiftAllCircuit s) =
      (permGate (shiftAllPerm s) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
    (shiftAllCircuit s).length ≤ 2 * n := by
  refine ⟨shiftAllCircuit_isOver_G classicalRevGateSet
      (by simp [mem_classicalRevGateSet_iff]) s, ?_, ?_⟩
  · have hfold : ∀ (L : List (Fin n)) (hnd : L.Nodup),
        QutritCircuit.matrix (L.flatMap fun i ↦ wireShiftCircuit i (s i)) =
          (permGate (shiftAllPerm fun k ↦ if k ∈ L then s k else 0) :
            Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
      intro L hnd; induction L with
      | nil =>
        simp only [List.flatMap_nil, QutritCircuit.matrix_nil]
        have h1 : shiftAllPerm (fun k : Fin n ↦ if k ∈ ([] : List (Fin n)) then s k else 0) = 1 :=
          by ext x k; simp [shiftAllPerm]
        rw [h1, permGate_one, OneMemClass.coe_one]
      | cons i is ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, QutritCircuit.matrix_append, (wireShiftCircuit_spec i (s i)).2.1,
          ih hnd.2, permGate_coe_mul]
        congr 1; apply congrArg permGate; ext x k
        rw [Equiv.Perm.mul_apply]
        by_cases hk : k = i
        · subst hk; simp [wireShiftPerm, shiftAllPerm, hnd.1]
        · simp [wireShiftPerm, shiftAllPerm, hk]
    have hfin := hfold (List.finRange n) (List.nodup_finRange n)
    have heq : (fun k : Fin n ↦ if k ∈ List.finRange n then s k else 0) = s := by
      funext k; simp
    simpa only [shiftAllCircuit, heq] using hfin
  · have hlen : ∀ (L : List (Fin n)),
        (L.flatMap fun i ↦ wireShiftCircuit i (s i)).length ≤ 2 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := (wireShiftCircuit_spec i (s i)).2.2
        omega
    simpa only [shiftAllCircuit, List.length_finRange] using hlen (List.finRange n)

/-- Primitive `C_{|val⟩} X^d` from control `c` to target `t` (`c ≠ t`), length `≤ 6` over
`classicalRevGateSet`. -/
private def ctrlShiftCircuit {n : ℕ} (c t : Fin n) (hct : c ≠ t) (val d : ZMod 3) :
    QutritCircuit n :=
  wireShiftCircuit c val ++
    List.replicate d.val ⟨2, gateC0X, wire2 c t hct⟩ ++
    wireShiftCircuit c (-val)

private def ctrlShiftPerm {n : ℕ} (c t : Fin n) (hct : c ≠ t) (val d : ZMod 3) :
    Equiv.Perm (Fin n → ZMod 3) where
  toFun x k := if k = t then x k + if x c = val then d else 0 else x k
  invFun x k := if k = t then x k - if x c = val then d else 0 else x k
  left_inv x := funext fun k ↦ by
    dsimp only
    simp only [hct, ↓reduceIte]
    by_cases hk : k = t <;> simp [hk]
  right_inv x := funext fun k ↦ by
    dsimp only
    simp only [hct, ↓reduceIte]
    by_cases hk : k = t <;> simp [hk]

private theorem ctrlShiftCircuit_spec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (val d : ZMod 3) :
    QutritCircuit.IsOver classicalRevGateSet (ctrlShiftCircuit c t hct val d) ∧
    QutritCircuit.matrix (ctrlShiftCircuit c t hct val d) =
      (permGate (ctrlShiftPerm c t hct val d) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
    (ctrlShiftCircuit c t hct val d).length ≤ 6 := by
  have hmid_over : QutritCircuit.IsOver classicalRevGateSet
      (List.replicate d.val ⟨2, gateC0X, wire2 c t hct⟩) :=
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]
      simp [mem_classicalRevGateSet_iff]
  refine ⟨((wireShiftCircuit_spec c val).1.append hmid_over).append
      (wireShiftCircuit_spec c (-val)).1, ?_, ?_⟩
  · have hrep : ∀ m : ℕ,
        QutritCircuit.matrix (List.replicate m ⟨2, gateC0X, wire2 c t hct⟩) =
          (permGate (ctrlShiftPerm c t hct 0 (m : ZMod 3)) :
            Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
      intro m; induction m with
      | zero =>
        simp only [List.replicate_zero, QutritCircuit.matrix_nil, Nat.cast_zero]
        have h1 : ctrlShiftPerm c t hct 0 0 = 1 := by
          ext x k; by_cases hk : k = t <;> simp [ctrlShiftPerm, hk]
        rw [h1, permGate_one, OneMemClass.coe_one]
      | succ m ih =>
        rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
          gateC0X_eq_permGate, placeQutrit_permGate, permGate_coe_mul]
        congr 1; apply congrArg permGate; ext x k
        rw [Equiv.Perm.mul_apply]
        by_cases hk : k = t
        · subst hk
          have h1 :=
            congrFun (liftPerm_comp permC0X (wire2 c k hct) (ctrlShiftPerm c k hct 0 m x)) 1
          change liftPerm permC0X (wire2 c k hct) (ctrlShiftPerm c k hct 0 m x) k =
            ctrlShiftPerm c k hct 0 m x k +
              (if ctrlShiftPerm c k hct 0 m x c = 0 then 1 else 0) at h1
          rw [h1]
          simp only [ctrlShiftPerm, Equiv.coe_fn_mk, hct, ↓reduceIte]
          by_cases hxc : x c = 0 <;> simp [hxc, add_assoc]
        · by_cases hkc : k = c
          · subst hkc
            have h0 := congrFun
              (liftPerm_comp permC0X (wire2 k t hct) (ctrlShiftPerm k t hct 0 m x)) 0
            change liftPerm permC0X (wire2 k t hct) (ctrlShiftPerm k t hct 0 m x) k =
              ctrlShiftPerm k t hct 0 m x k at h0
            rw [h0]; simp [ctrlShiftPerm, hct]
          · rw [liftPerm_not_mem _ _ _ fun a ha ↦ by
              fin_cases a
              · exact hkc (by simpa [wire2_apply] using ha.symm)
              · exact hk (by simpa [wire2_apply] using ha.symm)]
            simp [ctrlShiftPerm, hk]
    simp only [ctrlShiftCircuit, QutritCircuit.matrix_append, (wireShiftCircuit_spec c val).2.1,
      (wireShiftCircuit_spec c (-val)).2.1, hrep d.val, ZMod.natCast_zmod_val]
    have hprod : (permGate (wireShiftPerm c val) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) *
        (permGate (ctrlShiftPerm c t hct 0 d) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) *
        (permGate (wireShiftPerm c (-val)) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) =
        (permGate (wireShiftPerm c val * ctrlShiftPerm c t hct 0 d * wireShiftPerm c (-val)) :
          Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
      change ((permGate _ * permGate _ * permGate _ : QutritGate n) :
        Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = _
      simp only [permGate_mul]
    rw [hprod]; congr 1; apply congrArg permGate; ext x k
    simp only [Equiv.Perm.mul_apply, wireShiftPerm, ctrlShiftPerm, Equiv.coe_fn_mk]
    by_cases hkt : k = t
    · subst hkt
      simp only [hct.symm, ↓reduceIte]
      have hiff : x c + -val = 0 ↔ x c = val := by
        constructor <;> intro h
        · calc x c = (x c + -val) + val := by ring
            _ = val := by rw [h, zero_add]
        · rw [h]; ring
      simp only [hiff]
    · by_cases hkc : k = c
      · subst hkc; simp only [hct, ↓reduceIte]; ring
      · simp only [hkt, hkc, ↓reduceIte]
  · simp only [ctrlShiftCircuit, List.length_append, List.length_replicate]
    have h1 := (wireShiftCircuit_spec c val).2.2
    have h2 := (wireShiftCircuit_spec c (-val)).2.2
    have h3 : d.val ≤ 2 := Nat.le_of_lt_succ d.val_lt
    omega

/-- Controlled prefix alignment: controlled on `x last = val`, shifts every wire `i ≠ last` by
`s i` (`length ≤ 6 * n`, fixes every state with `x last ≠ val`). -/
private def ctrlAlignPrefixCircuit {n : ℕ} (hn : 1 ≤ n) (val : ZMod 3) (s : Fin n → ZMod 3) :
    QutritCircuit n :=
  let last : Fin n := ⟨n - 1, by omega⟩
  (List.finRange n).flatMap fun i ↦
    if h : last = i then [] else ctrlShiftCircuit last i h val (s i)

private def ctrlAlignPrefixPerm {n : ℕ} (hn : 1 ≤ n) (val : ZMod 3) (s : Fin n → ZMod 3) :
    Equiv.Perm (Fin n → ZMod 3) where
  toFun x k :=
    let last : Fin n := ⟨n - 1, by omega⟩
    if k = last then x k else x k + if x last = val then s k else 0
  invFun x k :=
    let last : Fin n := ⟨n - 1, by omega⟩
    if k = last then x k else x k - if x last = val then s k else 0
  left_inv x := funext fun k ↦ by
    dsimp only; simp only [↓reduceIte]
    by_cases hk : k = ⟨n - 1, by omega⟩ <;> simp [hk]
  right_inv x := funext fun k ↦ by
    dsimp only; simp only [↓reduceIte]
    by_cases hk : k = ⟨n - 1, by omega⟩ <;> simp [hk]

private theorem ctrlAlignPrefixCircuit_spec {n : ℕ} (hn : 1 ≤ n) (val : ZMod 3)
    (s : Fin n → ZMod 3) :
    QutritCircuit.IsOver classicalRevGateSet (ctrlAlignPrefixCircuit hn val s) ∧
    QutritCircuit.matrix (ctrlAlignPrefixCircuit hn val s) =
      (permGate (ctrlAlignPrefixPerm hn val s) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
    (ctrlAlignPrefixCircuit hn val s).length ≤ 6 * n := by
  let last : Fin n := ⟨n - 1, by omega⟩
  refine ⟨QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_, ?_, ?_⟩
  · simp only [ctrlAlignPrefixCircuit, List.mem_flatMap] at hg
    obtain ⟨i, _, hgi⟩ := hg
    split_ifs at hgi with h
    · exact absurd hgi List.not_mem_nil
    · exact QutritCircuit.isOver_iff.mp (ctrlShiftCircuit_spec last i h val (s i)).1 g hgi
  · have hfold : ∀ (L : List (Fin n)) (hnd : L.Nodup),
        QutritCircuit.matrix (L.flatMap fun i ↦
            if h : last = i then [] else ctrlShiftCircuit last i h val (s i)) =
          (permGate (ctrlAlignPrefixPerm hn val fun k ↦ if k ∈ L then s k else 0) :
            Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
      intro L hnd; induction L with
      | nil =>
        simp only [List.flatMap_nil, QutritCircuit.matrix_nil]
        have h1 : ctrlAlignPrefixPerm hn val (fun k : Fin n ↦
            if k ∈ ([] : List (Fin n)) then s k else 0) = 1 := by
          ext x k; by_cases hk : k = last <;> simp [ctrlAlignPrefixPerm, last, hk]
        rw [h1, permGate_one, OneMemClass.coe_one]
      | cons i is ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, QutritCircuit.matrix_append, ih hnd.2]
        by_cases hli : last = i
        · subst hli
          simp only [↓reduceDIte, QutritCircuit.matrix_nil, Matrix.one_mul]
          congr 1; apply congrArg permGate; ext x k
          by_cases hk : k = last <;> simp [ctrlAlignPrefixPerm, last, hk]
        · simp only [hli, ↓reduceDIte]
          rw [(ctrlShiftCircuit_spec last i hli val (s i)).2.1, permGate_coe_mul]
          congr 1; apply congrArg permGate; ext x k
          rw [Equiv.Perm.mul_apply]
          simp only [ctrlShiftPerm, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last]
          by_cases hkl : k = ⟨n - 1, by omega⟩
          · subst hkl; simp [show ⟨n - 1, by omega⟩ ≠ i from hli]
          · by_cases hki : k = i
            · subst hki; simp [hkl, hnd.1]
            · simp [hkl, hki]
    have hfin := hfold (List.finRange n) (List.nodup_finRange n)
    have heq : (fun k : Fin n ↦ if k ∈ List.finRange n then s k else 0) = s := by
      funext k; simp
    simpa only [ctrlAlignPrefixCircuit, heq] using hfin
  · have hlen : ∀ (L : List (Fin n)),
        (L.flatMap fun i ↦ if h : last = i then [] else ctrlShiftCircuit last i h val (s i)).length
          ≤ 6 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        split_ifs with h
        · simp only [List.length_nil]; omega
        · have h1 := (ctrlShiftCircuit_spec last i h val (s i)).2.2
          omega
    simpa only [ctrlAlignPrefixCircuit, List.length_finRange] using hlen (List.finRange n)

/-! ### Linear `O(n)` Ancilla-Free Basis-State Movers -/

/-- Single basis-state mover: maps any `x : Fin n → ZMod 3` to `topState2 n = (2,…,2)` using only
`X` gates (`length ≤ 2 * n`). -/
theorem single_mover_linear {n : ℕ} (x : Fin n → ZMod 3) :
    ∃ (C : QutritCircuit n) (σ : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C ∧
      (∀ k, QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C) ∧
      QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      σ x = topState2 n ∧
      C.length ≤ 2 * n := by
  let s : Fin n → ZMod 3 := fun i ↦ 2 - x i
  obtain ⟨hCo, hCm, hCl⟩ := shiftAllCircuit_spec s
  refine ⟨shiftAllCircuit s, shiftAllPerm s, hCo,
    fun k ↦ shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet k)
      (by simp [mem_cliffordCyclotomicGateSet_iff]) s,
    hCm, ?_, hCl⟩
  ext i; simp [shiftAllPerm, s, topState2]

/-- Helper composing two permutation circuits over `classicalRevGateSet`. -/
private theorem compose_perm_circuits {n : ℕ} {C₁ C₂ : QutritCircuit n}
    {σ₁ σ₂ : Equiv.Perm (Fin n → ZMod 3)}
    (h₁ : QutritCircuit.matrix C₁ = (permGate σ₁ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ))
    (h₂ : QutritCircuit.matrix C₂ = (permGate σ₂ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) :
    QutritCircuit.matrix (C₁ ++ C₂) =
      (permGate (σ₁ * σ₂) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) := by
  rw [QutritCircuit.matrix_append, h₁, h₂]
  change ((permGate σ₁ * permGate σ₂ : QutritGate n) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = _
  rw [← permGate_mul]

/-- Pair basis-state mover (`n ≥ 1`): maps any distinct pair `(x₁, x₂)` to
`{topState1 n, topState2 n}` (unordered) using an ancilla-free `{X, C_{|0⟩} X}` circuit of length
`≤ 8 * n + 8`. -/
theorem pair_mover_linear {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ : Fin n → ZMod 3) (h12 : x₁ ≠ x₂) :
    ∃ (C : QutritCircuit n) (σ : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C ∧
      QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      ((σ x₁ = topState1 n ∧ σ x₂ = topState2 n) ∨
        (σ x₁ = topState2 n ∧ σ x₂ = topState1 n)) ∧
      C.length ≤ 8 * n + 8 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  -- Step 1: shift x₂ to topState2 n
  obtain ⟨C1, σ1, h1o, _, h1m, h1x2, h1l⟩ := single_mover_linear x₂
  let y₁ := σ1 x₁
  have hy1_ne : y₁ ≠ topState2 n := fun heq ↦ h12 (σ1.injective (heq.trans h1x2.symm))
  -- Step 2: ensure y₁ last ≠ 2 while fixing topState2 n
  have hstep2 : ∃ (C2 : QutritCircuit n) (σ2 : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C2 ∧
      QutritCircuit.matrix C2 = (permGate σ2 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      σ2 (topState2 n) = topState2 n ∧ σ2 y₁ last ≠ 2 ∧ C2.length ≤ 6 := by
    by_cases hlast : y₁ last = 2
    · have hex : ∃ j : Fin n, y₁ j ≠ 2 := by
        by_contra hall; push Not at hall; exact hy1_ne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hjl : j ≠ last := fun heq ↦ hj (heq ▸ hlast)
      obtain ⟨hCo, hCm, hCl⟩ := ctrlShiftCircuit_spec j last hjl (y₁ j) 1
      refine ⟨ctrlShiftCircuit j last hjl (y₁ j) 1, ctrlShiftPerm j last hjl (y₁ j) 1,
        hCo, hCm, ?_, ?_, hCl⟩
      · ext k; simp only [ctrlShiftPerm, Equiv.coe_fn_mk, topState2]
        by_cases hk : k = last <;> simp [hk, Ne.symm hj]
      · simp only [ctrlShiftPerm, Equiv.coe_fn_mk, ↓reduceIte, hlast]
        decide
    · exact ⟨[], 1, QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil,
        by rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one], rfl, hlast, by simp⟩
  obtain ⟨C2, σ2, h2o, h2m, h2top, h2last, h2l⟩ := hstep2
  let z₁ := σ2 y₁
  -- Step 3: align prefix of z₁ to all 2s while fixing topState2 n
  obtain ⟨h3o, h3m, h3l⟩ := ctrlAlignPrefixCircuit_spec hn (z₁ last) (fun i ↦ 2 - z₁ i)
  let σ3 := ctrlAlignPrefixPerm hn (z₁ last) (fun i ↦ 2 - z₁ i)
  have h3top : σ3 (topState2 n) = topState2 n := by
    ext k; simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, topState2]
    by_cases hk : k = last
    · simp [hk, last]
    · have hne : (2 : ZMod 3) ≠ z₁ last := Ne.symm h2last
      simp [hk, last, hne]
  have h3z1_pref : ∀ k : Fin n, k ≠ last → σ3 z₁ k = 2 := fun k hk ↦ by
    simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, hk, ↓reduceIte]
    ring
  have h3z1_last : σ3 z₁ last = z₁ last := by
    simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, ↓reduceIte]
  -- Step 4: if z₁ last = 0, shift last wire by 2 (swapping 0 ↦ 2, 2 ↦ 1)
  have hstep4 : ∃ (C4 : QutritCircuit n) (σ4 : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C4 ∧
      QutritCircuit.matrix C4 = (permGate σ4 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      ((σ4 (σ3 z₁) = topState1 n ∧ σ4 (topState2 n) = topState2 n) ∨
        (σ4 (σ3 z₁) = topState2 n ∧ σ4 (topState2 n) = topState1 n)) ∧
      C4.length ≤ 2 := by
    rcases zmod3_cases (z₁ last) with h0 | h1 | h2
    · obtain ⟨hCo, hCm, hCl⟩ := wireShiftCircuit_spec last 2
      refine ⟨wireShiftCircuit last 2, wireShiftPerm last 2, hCo, hCm, Or.inr ⟨?_, ?_⟩, hCl⟩
      · ext k; simp only [wireShiftPerm, Equiv.coe_fn_mk, topState2]
        by_cases hk : k = last
        · subst hk; simp only [↓reduceIte, h3z1_last, h0]; decide
        · simp only [hk, ↓reduceIte, h3z1_pref k hk]
      · ext k; simp only [wireShiftPerm, Equiv.coe_fn_mk, topState2, topState1]
        by_cases hk : k = last
        · subst hk; simp only [last, ↓reduceIte]; decide
        · have hkval : k.1 ≠ n - 1 := fun hv ↦ hk (Fin.ext hv)
          simp [hk, hkval]
    · refine ⟨[], 1, QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil,
        by rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one],
        Or.inl ⟨?_, rfl⟩, by simp⟩
      ext k; simp only [Equiv.Perm.one_apply, topState1]
      by_cases hk : k = last
      · subst hk; simp [last, h3z1_last, h1]
      · have hkval : k.1 ≠ n - 1 := fun hv ↦ hk (Fin.ext hv)
        simp [hkval, h3z1_pref k hk]
    · exact absurd h2 h2last
  obtain ⟨C4, σ4, h4o, h4m, h4pair, h4l⟩ := hstep4
  refine ⟨C4 ++ ctrlAlignPrefixCircuit hn (z₁ last) (fun i ↦ 2 - z₁ i) ++ C2 ++ C1,
    σ4 * σ3 * σ2 * σ1, ((h4o.append h3o).append h2o).append h1o, ?_, ?_, ?_⟩
  · rw [compose_perm_circuits (compose_perm_circuits (compose_perm_circuits h4m h3m) h2m) h1m]
  · simpa only [Equiv.Perm.mul_apply, h1x2, h2top, h3top, y₁, z₁] using h4pair
  · simp only [List.length_append]; omega

/-- Triple basis-state mover (`n ≥ 1`): maps any pairwise distinct triple `(x₁, x₂, x₃)` so that
`σ x₁ = topState0 n` and `{σ x₂, σ x₃} = {topState1 n, topState2 n}` using an ancilla-free
`{X, C_{|0⟩} X}` circuit of length `≤ 14 * n + 14`. -/
theorem triple_mover_linear {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ x₃ : Fin n → ZMod 3)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ (C : QutritCircuit n) (σ : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C ∧
      QutritCircuit.matrix C = (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      σ x₁ = topState0 n ∧
      ((σ x₂ = topState1 n ∧ σ x₃ = topState2 n) ∨
        (σ x₂ = topState2 n ∧ σ x₃ = topState1 n)) ∧
      C.length ≤ 14 * n + 14 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  -- Step 1: shift x₁ to topState0 n
  let s1 : Fin n → ZMod 3 := fun i ↦ topState0 n i - x₁ i
  obtain ⟨h1o, h1m, h1l⟩ := shiftAllCircuit_spec s1
  let σ1 := shiftAllPerm s1
  have h1x1 : σ1 x₁ = topState0 n := by ext i; simp [σ1, shiftAllPerm, s1]
  let y₂ := σ1 x₂
  let y₃ := σ1 x₃
  have hy2_ne : y₂ ≠ topState0 n := fun heq ↦ h12 (σ1.injective (h1x1.trans heq.symm))
  -- Step 2: ensure y₂ last ≠ 0 while fixing topState0 n
  have hstep2 : ∃ (C2 : QutritCircuit n) (σ2 : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C2 ∧
      QutritCircuit.matrix C2 = (permGate σ2 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      σ2 (topState0 n) = topState0 n ∧ σ2 y₂ last ≠ 0 ∧ C2.length ≤ 6 := by
    by_cases hlast : y₂ last = 0
    · have hex : ∃ j : Fin n, y₂ j ≠ topState0 n j := by
        by_contra hall; push Not at hall; exact hy2_ne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hjl : j ≠ last := fun heq ↦ hj (by rw [heq, hlast]; simp [topState0, last])
      obtain ⟨hCo, hCm, hCl⟩ := ctrlShiftCircuit_spec j last hjl (y₂ j) 1
      refine ⟨ctrlShiftCircuit j last hjl (y₂ j) 1, ctrlShiftPerm j last hjl (y₂ j) 1,
        hCo, hCm, ?_, ?_, hCl⟩
      · ext k; simp only [ctrlShiftPerm, Equiv.coe_fn_mk]
        by_cases hk : k = last <;> simp [hk, Ne.symm hj]
      · simp only [ctrlShiftPerm, Equiv.coe_fn_mk, ↓reduceIte, hlast]; decide
    · exact ⟨[], 1, QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil,
        by rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one], rfl, hlast, by simp⟩
  obtain ⟨C2, σ2, h2o, h2m, h2t0, h2last, h2l⟩ := hstep2
  let z₂ := σ2 y₂
  let z₃ := σ2 y₃
  -- Step 3: align prefix of z₂ to all 2s while fixing topState0 n
  obtain ⟨h3o, h3m, h3l⟩ := ctrlAlignPrefixCircuit_spec hn (z₂ last) (fun i ↦ 2 - z₂ i)
  let σ3 := ctrlAlignPrefixPerm hn (z₂ last) (fun i ↦ 2 - z₂ i)
  have h3t0 : σ3 (topState0 n) = topState0 n := by
    ext k; simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk]
    by_cases hk : k = last
    · simp [hk, last]
    · have h0 : topState0 n last = 0 := by simp [topState0, last]
      have hne : (0 : ZMod 3) ≠ z₂ last := Ne.symm h2last
      simp [hk, last, h0, hne]
  have h3z2_pref : ∀ k : Fin n, k ≠ last → σ3 z₂ k = 2 := fun k hk ↦ by
    simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, hk, ↓reduceIte]
    ring
  have h3z2_last : σ3 z₂ last = z₂ last := by
    simp only [σ3, ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, ↓reduceIte]
  let w₂ := σ3 z₂
  let w₃ := σ3 z₃
  have hw3_ne0 : w₃ ≠ topState0 n := fun heq ↦
    h13 (σ1.injective (σ2.injective (σ3.injective (by
      rw [h1x1, h2t0, h3t0]; exact heq.symm))))
  have hw3_ne2 : w₃ ≠ w₂ := fun heq ↦
    h23 (σ1.injective (σ2.injective (σ3.injective heq.symm)))
  let t : ZMod 3 := z₂ last
  let u : ZMod 3 := if t = 1 then 2 else 1
  have hu_ne0 : u ≠ 0 := by
    dsimp only [u]; split_ifs <;> decide
  have hu_net : u ≠ t := by
    rcases zmod3_cases t with h0 | h1 | h2
    · exact absurd h0 h2last
    · dsimp only [u]; simp only [h1, ↓reduceIte]; decide
    · dsimp only [u]; simp only [h2, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]; decide
  -- Step 4: map w₃ to the remaining top state (prefix 2, last u) while fixing topState0 n and w₂
  have hstep4 : ∃ (C4 : QutritCircuit n) (σ4 : Equiv.Perm (Fin n → ZMod 3)),
      QutritCircuit.IsOver classicalRevGateSet C4 ∧
      QutritCircuit.matrix C4 = (permGate σ4 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) ∧
      σ4 (topState0 n) = topState0 n ∧ σ4 w₂ = w₂ ∧
      (∀ k : Fin n, k ≠ last → σ4 w₃ k = 2) ∧ σ4 w₃ last = u ∧ C4.length ≤ 6 * n + 6 := by
    by_cases hpref : ∀ k : Fin n, k ≠ last → w₃ k = 2
    · refine ⟨[], 1, QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil,
        by rw [QutritCircuit.matrix_nil, permGate_one, OneMemClass.coe_one],
        rfl, rfl, hpref, ?_, by simp⟩
      have hw3l_ne0 : w₃ last ≠ 0 := fun h0 ↦ hw3_ne0 (funext fun k ↦ by
        by_cases hk : k = last
        · subst hk; simp [topState0, last, h0]
        · have hkval : k.1 ≠ n - 1 := fun hv ↦ hk (Fin.ext hv)
          simp [topState0, hkval, hpref k hk])
      have hw3l_net : w₃ last ≠ t := fun ht ↦ hw3_ne2 (funext fun k ↦ by
        by_cases hk : k = last
        · subst hk; exact ht.trans h3z2_last.symm
        · exact (hpref k hk).trans (h3z2_pref k hk).symm)
      rcases zmod3_cases (w₃ last) with h0 | h1 | h2
      · exact absurd h0 hw3l_ne0
      · rcases zmod3_cases t with ht0 | ht1 | ht2
        · exact absurd ht0 h2last
        · exact absurd (h1.trans ht1.symm) hw3l_net
        · rw [Equiv.Perm.one_apply, h1]; dsimp only [u]
          simp only [ht2, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
      · rcases zmod3_cases t with ht0 | ht1 | ht2
        · exact absurd ht0 h2last
        · simp [u, ht1, h2]
        · exact absurd (h2.trans ht2.symm) hw3l_net
    · push Not at hpref
      obtain ⟨j, hjl, hj⟩ := hpref
      obtain ⟨h4ao, h4am, h4al⟩ := ctrlShiftCircuit_spec j last hjl (w₃ j) (u - w₃ last)
      let σ4a := ctrlShiftPerm j last hjl (w₃ j) (u - w₃ last)
      have h4a_t0 : σ4a (topState0 n) = topState0 n := by
        ext k; simp only [σ4a, ctrlShiftPerm, Equiv.coe_fn_mk]
        have hjval : j.1 ≠ n - 1 := fun hv ↦ hjl (Fin.ext hv)
        have ht0j : topState0 n j = 2 := by simp [topState0, hjval]
        by_cases hk : k = last <;> simp [hk, ht0j, Ne.symm hj]
      have h4a_w2 : σ4a w₂ = w₂ := by
        ext k; simp only [σ4a, ctrlShiftPerm, Equiv.coe_fn_mk]
        have hw2j : w₂ j = 2 := h3z2_pref j hjl
        by_cases hk : k = last
        · simp [hk, hw2j, Ne.symm hj]
        · simp [hk]
      let q₃ := σ4a w₃
      have hq3_last : q₃ last = u := by
        simp only [q₃, σ4a, ctrlShiftPerm, Equiv.coe_fn_mk, ↓reduceIte]; ring
      obtain ⟨h4bo, h4bm, h4bl⟩ := ctrlAlignPrefixCircuit_spec hn u (fun i ↦ 2 - q₃ i)
      let σ4b := ctrlAlignPrefixPerm hn u (fun i ↦ 2 - q₃ i)
      have h4b_t0 : σ4b (topState0 n) = topState0 n := by
        ext k; simp only [σ4b, ctrlAlignPrefixPerm, Equiv.coe_fn_mk]
        by_cases hk : k = last
        · simp [hk, last]
        · have h0 : topState0 n last = 0 := by simp [topState0, last]
          simp [hk, last, h0, Ne.symm hu_ne0]
      have h4b_w2 : σ4b w₂ = w₂ := by
        ext k; simp only [σ4b, ctrlAlignPrefixPerm, Equiv.coe_fn_mk]
        by_cases hk : k = last
        · simp [hk, last]
        · simp [hk, last, show w₂ last = t from h3z2_last, Ne.symm hu_net]
      refine ⟨ctrlAlignPrefixCircuit hn u (fun i ↦ 2 - q₃ i) ++
          ctrlShiftCircuit j last hjl (w₃ j) (u - w₃ last),
        σ4b * σ4a, h4bo.append h4ao, compose_perm_circuits h4bm h4am,
        by rw [Equiv.Perm.mul_apply, h4a_t0, h4b_t0],
        by rw [Equiv.Perm.mul_apply, h4a_w2, h4b_w2],
        fun k hk ↦ by
          rw [Equiv.Perm.mul_apply]
          change ctrlAlignPrefixPerm hn u (fun i ↦ 2 - q₃ i) q₃ k = 2
          simp only [ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, hk, ↓reduceIte,
            show q₃ ⟨n - 1, by omega⟩ = u from hq3_last]
          ring,
        by rw [Equiv.Perm.mul_apply]
           change ctrlAlignPrefixPerm hn u (fun i ↦ 2 - q₃ i) q₃ last = u
           simp only [ctrlAlignPrefixPerm, Equiv.coe_fn_mk, last, ↓reduceIte]
           exact hq3_last,
        by simp only [List.length_append]; omega⟩
  obtain ⟨C4, σ4, h4o, h4m, h4t0, h4w2, h4w3p, h4w3l, h4l⟩ := hstep4
  refine ⟨C4 ++ ctrlAlignPrefixCircuit hn (z₂ last) (fun i ↦ 2 - z₂ i) ++ C2 ++ shiftAllCircuit s1,
    σ4 * σ3 * σ2 * σ1, ((h4o.append h3o).append h2o).append h1o,
    compose_perm_circuits (compose_perm_circuits (compose_perm_circuits h4m h3m) h2m) h1m,
    by simp only [Equiv.Perm.mul_apply, h1x1, h2t0, h3t0, h4t0], ?_,
    by simp only [List.length_append]; omega⟩
  have hw2_eq : (σ4 * σ3 * σ2 * σ1) x₂ = w₂ := by
    simp only [Equiv.Perm.mul_apply, y₂, z₂, w₂, h4w2]
  have hw3_eq : (σ4 * σ3 * σ2 * σ1) x₃ = σ4 w₃ := by
    simp only [Equiv.Perm.mul_apply, y₃, z₃, w₃]
  rw [hw2_eq, hw3_eq]
  rcases zmod3_cases t with ht0 | ht1 | ht2
  · exact absurd ht0 h2last
  · left
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · by_cases hk : k = last
      · subst hk; simp [topState1, last, w₂, h3z2_last, t, ht1]
      · have hkval : k.1 ≠ n - 1 := fun hv ↦ hk (Fin.ext hv)
        simp [topState1, hkval, w₂, h3z2_pref k hk]
    · by_cases hk : k = last
      · subst hk; simp [topState2, h4w3l, u, ht1]
      · simp [topState2, h4w3p k hk]
  · right
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · by_cases hk : k = last
      · subst hk; simp [topState2, w₂, h3z2_last, t, ht2]
      · simp [topState2, w₂, h3z2_pref k hk]
    · by_cases hk : k = last
      · subst hk; simp [topState1, last, h4w3l, u, ht2]
      · have hkval : k.1 ≠ n - 1 := fun hv ↦ hk (Fin.ext hv)
        simp [topState1, hkval, h4w3p k hk]

end

end Papers.arxiv_2405_08136
