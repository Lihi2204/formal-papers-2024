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

public import Papers.arxiv_2405_08136.LinearSynthesis
public import Papers.arxiv_2405_08136.HigherDegreePhases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3.5, 5 & 6: Exact Synthesis & Circuit Complexity (arXiv:2405.08136)

This module proves the main exact-synthesis characterization and circuit-complexity bounds of
Glaudell–Ross–van de Wetering–Yeh (`arXiv:2405.08136`):

* `prop_exactsynthbase_bound` / `prop_exactsynthbase` (Theorem `prop:exactsynthbase`,
  `main.tex:760`): every `U ∈ U_{3^n}(ℤ[1/3, ω])` is represented over `G_1` with `2` fresh ancillae
  and `O((n + 1) · 2^{3^n} · (lde(U) + 1))` gates.
* `prepCatalystAux` / `uncompCatalystAux`: explicit `G_k`-circuits preparing and uncomputing the
  iterated catalyst `|c_k⟩ ⊗ ⋯ ⊗ |c_2⟩` (up to the unit global phase `(-ω^2)^{k-1}`, which
  cancels identically upon uncomputation via `H^3 · T_ℓ`; see `Formalization Notes`).
* `prop_exactsynthstep_bound` / `prop_exactsynthstep` (Proposition `prop:exactsynthstep`,
  `main.tex:974`): for `k ≥ 2`, every `U ∈ U_{3^n}(ℤ[1/3, ω_k])` is represented over `G_k` with
  `k + 1` fresh ancillae and `O((n + k) · 2^{3^{n+k-1}} · (lde(U) + 1))` gates.
* `thm_characterization` / `thm_characterization_ancillae` (Theorem `thm:characterization`,
  `main.tex:1026`): for `k ≥ 1`, a `3^n × 3^n` unitary `U` is representable over `G_k` iff
  `U ∈ U_{3^n}(ℤ[1/3, ω_k])`, and `k + 1` fresh ancillae always suffice.
* `thm_complexitystep` (Theorem `thm:complexitystep`, `main.tex:1080`): uniform worst-case bound
  `O((n + k) · 2^{3^{n+k-1}} · lde(U))` (and `O((n + k) · 2^{3^{n+k-1}} · (lde(U) + 1))` for all
  `lde(U) ∈ ℕ`) with a single constant independent of `n`, `k`, and `U`.
* Unconditional non-degenerate non-vacuity witnesses (`witness_unitary_H_T2`,
  `witness_thm_characterization`, `witness_thm_complexitystep`).
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### Theorem (`prop:exactsynthbase`, `main.tex:760`): `G_1` Exact Synthesis & Gate Count -/

/-- Quantitative Theorem (`prop:exactsynthbase`, `main.tex:760`): there is a universal constant
`C_base` such that every `U ∈ U_{3^n}(ℤ[1/3, ω])` is represented by an `(n + 2)`-qutrit circuit
over `G_1` using `2` fresh ancillae with at most `C_base * (n + 1) * 2^{3^n} * (lde(U) + 1)` gates
(and `C_base * (n + 1) * 2^{3^n} * lde(U)` gates whenever `1 ≤ lde(U)`). -/
theorem prop_exactsynthbase_bound :
    ∃ C_base : ℕ, ∀ (n : ℕ) (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ),
      MemUnitaryCyclotomic (3 ^ n) 1 U →
        ∃ C : QutritCircuit (n + 2),
          QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
          CircuitRepresentsFresh C U ∧
          C.length ≤ C_base * (n + 1) * 2 ^ (3 ^ n) * (matLde 1 U + 1) ∧
          (1 ≤ matLde 1 U → C.length ≤ C_base * (n + 1) * 2 ^ (3 ^ n) * matLde 1 U) := by
  obtain ⟨C_gen, h_gen⟩ := genSet_representable_G1_linear
  refine ⟨12 * C_gen, fun n U hU ↦ ?_⟩
  obtain ⟨gs, hmem, hprod, hlen1, hlen2⟩ := complexity_base hU
  have hlist : ∀ L : List (Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ),
      (∀ G ∈ L, G ∈ genSet (3 ^ n)) →
        ∃ C : QutritCircuit (n + 2),
          QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
          CircuitRepresentsFresh C L.prod ∧
          C.length ≤ C_gen * (n + 1) * L.length := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil,
        (circuitRepresentsBorrowed_one n 2).toFresh, by simp⟩
    | cons G rest ih =>
      intro hL
      obtain ⟨CG, hCGo, hCGr, hCGl⟩ := h_gen n G (hL G List.mem_cons_self)
      obtain ⟨CR, hCRo, hCRr, hCRl⟩ := ih fun H hH ↦ hL H (List.mem_cons_of_mem G hH)
      refine ⟨CG ++ CR, hCGo.append hCRo, ?_, ?_⟩
      · simpa only [List.prod_cons] using hCGr.mul hCRr
      · rw [List.length_append, List.length_cons, Nat.mul_add_one]; omega
  obtain ⟨C, hCo, hCr, hCl⟩ := hlist gs hmem
  rw [hprod] at hCr
  refine ⟨C, hCo, hCr, ?_, ?_⟩
  · calc C.length ≤ C_gen * (n + 1) * gs.length := hCl
      _ ≤ C_gen * (n + 1) * (12 * 2 ^ (3 ^ n) * (matLde 1 U + 1)) :=
          Nat.mul_le_mul_left _ hlen1
      _ = 12 * C_gen * (n + 1) * 2 ^ (3 ^ n) * (matLde 1 U + 1) := by ring
  · intro h1
    calc C.length ≤ C_gen * (n + 1) * gs.length := hCl
      _ ≤ C_gen * (n + 1) * (12 * 2 ^ (3 ^ n) * matLde 1 U) :=
          Nat.mul_le_mul_left _ (hlen2 h1)
      _ = 12 * C_gen * (n + 1) * 2 ^ (3 ^ n) * matLde 1 U := by ring

/-- Theorem (`prop:exactsynthbase`, `main.tex:760`): every `U ∈ U_{3^n}(ℤ[1/3, ω])` can be
represented by an `n`-qutrit circuit over `G_1` using at most `2` fresh ancillae. -/
theorem prop_exactsynthbase {n : ℕ} {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hU : MemUnitaryCyclotomic (3 ^ n) 1 U) :
    RepresentsFresh (cliffordCyclotomicGateSet 1) n 2 U := by
  obtain ⟨_, hbase⟩ := prop_exactsynthbase_bound
  obtain ⟨C, hCo, hCr, _, _⟩ := hbase n U hU
  exact representsFresh_iff.mpr ⟨C, hCo, hCr⟩

/-! ### Catalyst State Preparation and Uncomputation over `G_k` (`k ≥ 2`) -/

private theorem matrix_replicate_placed' {N a : ℕ} (G : QutritGate a) (w : Fin a ↪ Fin N)
    (r : ℕ) :
    QutritCircuit.matrix (List.replicate r (⟨a, G, w⟩ : PlacedQutritGate N)) =
      placeQutrit ((G ^ r : QutritGate a) :
        Matrix (Fin a → ZMod 3) (Fin a → ZMod 3) ℂ) w := by
  induction r with
  | zero => simp [placeQutrit_one]
  | succ r ih =>
    rw [List.replicate_succ, QutritCircuit.matrix_cons, ih, PlacedQutritGate.matrix_eq,
      ← placeQutrit_mul]
    congr 1; rw [pow_succ']; rfl

/-- Single-qutrit catalyst preparation identity: for every `ℓ : ℕ`,
`(T_ℓ^{3^ℓ - 1} · H) |0⟩ = (-ω^2) · |c_ℓ⟩` on `Fin (3 ^ 1)`. -/
theorem catalyst_prep_one (ℓ : ℕ) :
    ofTritMatrix (((gateT ℓ ^ (3 ^ ℓ - 1) * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) *ᵥ Pi.single ⟨0, by decide⟩ (1 : ℂ) =
      (-omega 1 ^ 2) • catalystVec ℓ := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by decide⟩ : Fin (3 ^ 1))]
  · rw [Pi.single_eq_same, mul_one, ofTritMatrix_apply, MulMemClass.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single ((tritEquiv 1).symm i)]
    · have h0 : (tritEquiv 1).symm (⟨0, by decide⟩ : Fin (3 ^ 1)) = fun _ ↦ 0 := by
        apply (tritEquiv 1).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (tritEquiv_zero_vec 1).symm
      have hH0 : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
          ((tritEquiv 1).symm i) (fun _ ↦ 0) = -omega 1 ^ 2 / lam := by
        change toTritMatrix matHadamard ((tritEquiv 1).symm i) (fun _ ↦ 0) = -omega 1 ^ 2 / lam
        rw [toTritMatrix_apply (n := 1) matHadamard, Equiv.apply_symm_apply]
        have hz : tritEquiv 1 (fun _ ↦ 0) = ⟨0, by decide⟩ := Fin.ext (tritEquiv_zero_vec 1)
        rw [hz]; simp [matHadamard_apply]
      have hTinv : ((gateT ℓ ^ (3 ^ ℓ - 1) : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
          ((tritEquiv 1).symm i) ((tritEquiv 1).symm i) = (omega ℓ)⁻¹ ^ i.1 := by
        rw [gateT_pow_apply, ite_of_true' rfl]
        have hval : (((tritEquiv 1).symm i) 0).val = i.1 := by
          have := tritEquiv_one_val ((tritEquiv 1).symm i)
          rw [Equiv.apply_symm_apply] at this; exact this.symm
        rw [hval, inv_pow]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow ℓ 3 (by decide)),
          ← pow_mul, mul_comm, pow_mul, omega_pow_three_pow, one_pow]
      rw [h0, hTinv, hH0, Pi.smul_apply, smul_eq_mul, catalystVec_apply]
      ring
    · intro z _ hz
      rw [gateT_pow_apply, ite_of_false' (Ne.symm hz), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit `G_k`-circuit on `m + 1` wires (`m + 2 ≤ k`) preparing
`(-ω^2)^{m+1} · iterCatalyst (m + 2)` from `|0^{m+1}⟩`. -/
noncomputable def prepCatalystAux (k : ℕ) : (m : ℕ) → m + 2 ≤ k → QutritCircuit (m + 1)
  | 0, _ =>
      List.replicate (3 ^ (k - 2) * (3 ^ 2 - 1)) (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate 1) ++
        [⟨1, gateH, wire1 0⟩]
  | m + 1, hm =>
      List.replicate (3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1))
          (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate (m + 2)) ++
        [⟨1, gateH, wire1 0⟩] ++
        QutritCircuit.mapWires (Fin.succEmb (m + 1)) (prepCatalystAux k m (by omega))

/-- Explicit inverse `G_k`-circuit on `m + 1` wires (`m + 2 ≤ k`) satisfying
`(uncompCatalystAux k m hm).matrix * (prepCatalystAux k m hm).matrix = 1`. -/
noncomputable def uncompCatalystAux (k : ℕ) : (m : ℕ) → m + 2 ≤ k → QutritCircuit (m + 1)
  | 0, _ =>
      [⟨1, gateH, wire1 0⟩, ⟨1, gateH, wire1 0⟩, ⟨1, gateH, wire1 0⟩] ++
        List.replicate (3 ^ (k - 2)) (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate 1)
  | m + 1, hm =>
      QutritCircuit.mapWires (Fin.succEmb (m + 1)) (uncompCatalystAux k m (by omega)) ++
        [⟨1, gateH, wire1 0⟩, ⟨1, gateH, wire1 0⟩, ⟨1, gateH, wire1 0⟩] ++
        List.replicate (3 ^ (k - (m + 3))) (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate (m + 2))

private theorem prepCatalystAux_isOver {k m : ℕ} (hm : m + 2 ≤ k) :
    QutritCircuit.IsOver (cliffordCyclotomicGateSet k) (prepCatalystAux k m hm) := by
  induction m with
  | zero =>
    unfold prepCatalystAux
    refine (QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_).append
      (QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_)
    · rw [List.eq_of_mem_replicate hg]
      simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
    · rw [List.mem_singleton.mp hg]
      simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
  | succ m ih =>
    unfold prepCatalystAux
    refine ((QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_).append
      (QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_)).append ((ih (by omega)).mapWires _)
    · rw [List.eq_of_mem_replicate hg]
      simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
    · rw [List.mem_singleton.mp hg]
      simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]

private theorem uncompCatalystAux_isOver {k m : ℕ} (hm : m + 2 ≤ k) :
    QutritCircuit.IsOver (cliffordCyclotomicGateSet k) (uncompCatalystAux k m hm) := by
  induction m with
  | zero =>
    unfold uncompCatalystAux
    have hH : QutritCircuit.IsOver (cliffordCyclotomicGateSet k)
        [⟨1, gateH, wire1 (0 : Fin 1)⟩] :=
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg]
        simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
    refine (hH.append (hH.append hH)).append (QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_)
    rw [List.eq_of_mem_replicate hg]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
  | succ m ih =>
    unfold uncompCatalystAux
    have hH : QutritCircuit.IsOver (cliffordCyclotomicGateSet k)
        [⟨1, gateH, wire1 (0 : Fin (m + 2))⟩] :=
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg]
        simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]
    refine (((ih (by omega)).mapWires _).append (hH.append (hH.append hH))).append
      (QutritCircuit.isOver_iff.mpr fun g hg ↦ ?_)
    rw [List.eq_of_mem_replicate hg]
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff]

private theorem prepCatalystAux_length {k m : ℕ} (hm : m + 2 ≤ k) :
    (prepCatalystAux k m hm).length ≤ (m + 1) * (3 ^ k + 1) := by
  induction m with
  | zero =>
    unfold prepCatalystAux
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    have hpow : 3 ^ (k - 2) * (3 ^ 2 - 1) ≤ 3 ^ k := by
      calc 3 ^ (k - 2) * (3 ^ 2 - 1) ≤ 3 ^ (k - 2) * 3 ^ 2 :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (k - 2 + 2) := (pow_add 3 (k - 2) 2).symm
        _ = 3 ^ k := by rw [Nat.sub_add_cancel hm]
    omega
  | succ m ih =>
    unfold prepCatalystAux
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      QutritCircuit.length_mapWires]
    have h1 := ih (by omega)
    have hpow : 3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1) ≤ 3 ^ k := by
      calc 3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1) ≤ 3 ^ (k - (m + 3)) * 3 ^ (m + 3) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        _ = 3 ^ (k - (m + 3) + (m + 3)) := (pow_add 3 _ _).symm
        _ = 3 ^ k := by rw [Nat.sub_add_cancel hm]
    have hmul : (m + 1 + 1) * (3 ^ k + 1) = (m + 1) * (3 ^ k + 1) + (3 ^ k + 1) := by ring
    omega

private theorem uncompCatalystAux_length {k m : ℕ} (hm : m + 2 ≤ k) :
    (uncompCatalystAux k m hm).length ≤ (m + 1) * (3 ^ k + 3) := by
  induction m with
  | zero =>
    unfold uncompCatalystAux
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have hpow : 3 ^ (k - 2) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ m ih =>
    unfold uncompCatalystAux
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      QutritCircuit.length_mapWires]
    have h1 := ih (by omega)
    have hpow : 3 ^ (k - (m + 3)) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : (m + 1 + 1) * (3 ^ k + 3) = (m + 1) * (3 ^ k + 3) + (3 ^ k + 3) := by ring
    omega

private theorem uncomp_mul_prep_one {k ℓ N : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (w : Fin 1 ↪ Fin N) :
    placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w *
      placeQutrit ((gateT k ^ (3 ^ (k - ℓ)) : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w *
      (placeQutrit ((gateT k ^ (3 ^ (k - ℓ) * (3 ^ ℓ - 1)) : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w *
      placeQutrit (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w) = 1 := by
  simp only [← placeQutrit_mul]
  have hT1 : gateT k ^ (3 ^ (k - ℓ)) = gateT ℓ := gateT_pow_three_pow hℓ hℓk
  have hT2 : gateT k ^ (3 ^ (k - ℓ) * (3 ^ ℓ - 1)) = gateT ℓ ^ (3 ^ ℓ - 1) := by
    rw [pow_mul, hT1]
  rw [hT1, hT2]
  have hprod : ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateT ℓ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (((gateT ℓ ^ (3 ^ ℓ - 1) : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) = 1 := by
    change (((gateH ^ 3 * gateT ℓ) * (gateT ℓ ^ (3 ^ ℓ - 1) * gateH) : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
    rw [mul_assoc, ← mul_assoc (gateT ℓ), gateT_mul_pow_pred_self, one_mul,
      ← pow_succ, gateH_pow_four]; rfl
  rw [hprod, placeQutrit_one]

/-- Exact left-inverse property: `uncompCatalystAux` inverts `prepCatalystAux` identically. -/
theorem uncompCatalystAux_mul_prepCatalystAux {k m : ℕ} (hm : m + 2 ≤ k) :
    QutritCircuit.matrix (uncompCatalystAux k m hm) *
      QutritCircuit.matrix (prepCatalystAux k m hm) = 1 := by
  induction m with
  | zero =>
    unfold uncompCatalystAux prepCatalystAux
    simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
      Matrix.mul_one, matrix_replicate_placed', PlacedQutritGate.matrix_eq, ← placeQutrit_mul]
    have hH3 : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        ((gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
          (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) =
        ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
      rw [show gateH ^ 3 = gateH * (gateH * gateH) by rw [pow_succ, sq, mul_assoc]]; rfl
    rw [hH3]
    have := uncomp_mul_prep_one (k := k) (ℓ := 2) (by decide) hm (wire1 (0 : Fin 1))
    simpa only [← placeQutrit_mul] using this
  | succ m ih =>
    unfold uncompCatalystAux prepCatalystAux
    simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
      Matrix.mul_one, QutritCircuit.matrix_mapWires, matrix_replicate_placed',
      PlacedQutritGate.matrix_eq]
    have hH3 : placeQutrit (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (wire1 0) *
        (placeQutrit (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (wire1 0) *
          placeQutrit (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (wire1 0)) =
        placeQutrit ((gateH ^ 3 : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (wire1 (0 : Fin (m + 2))) := by
      simp only [← placeQutrit_mul]
      congr 1; rw [show gateH ^ 3 = gateH * (gateH * gateH) by rw [pow_succ, sq, mul_assoc]]; rfl
    rw [hH3]
    have hmid := uncomp_mul_prep_one (k := k) (ℓ := m + 3) (by omega) hm (wire1 (0 : Fin (m + 2)))
    let se := Fin.succEmb (m + 1)
    calc placeQutrit (QutritCircuit.matrix (uncompCatalystAux k m (by omega))) se *
          placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) (wire1 0) *
          placeQutrit ((gateT k ^ (3 ^ (k - (m + 3))) : QutritGate 1) : Matrix _ _ ℂ) (wire1 0) *
          (placeQutrit ((gateT k ^ (3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1)) : QutritGate 1) :
            Matrix _ _ ℂ) (wire1 0) *
            placeQutrit (gateH : Matrix _ _ ℂ) (wire1 0) *
            placeQutrit (QutritCircuit.matrix (prepCatalystAux k m (by omega))) se)
        = placeQutrit (QutritCircuit.matrix (uncompCatalystAux k m (by omega))) se *
            (placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) (wire1 0) *
              placeQutrit ((gateT k ^ (3 ^ (k - (m + 3))) : QutritGate 1) : Matrix _ _ ℂ)
                (wire1 0) *
              (placeQutrit ((gateT k ^ (3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1)) : QutritGate 1) :
                Matrix _ _ ℂ) (wire1 0) *
                placeQutrit (gateH : Matrix _ _ ℂ) (wire1 0))) *
            placeQutrit (QutritCircuit.matrix (prepCatalystAux k m (by omega))) se := by
          simp only [Matrix.mul_assoc]
      _ = placeQutrit (QutritCircuit.matrix (uncompCatalystAux k m (by omega))) se *
            placeQutrit (QutritCircuit.matrix (prepCatalystAux k m (by omega))) se := by
          rw [hmid, Matrix.mul_one]
      _ = 1 := by
          rw [← placeQutrit_mul, ih (by omega), placeQutrit_one]

/-- Helper: `placeQutrit A (wire1 0) * placeQutrit B (Fin.succEmb (m + 1))` on `Fin (m + 2)` acts
entrywise as `A (fun _ ↦ x 0) (fun _ ↦ y 0) * B (Fin.tail x) (Fin.tail y)`. -/
private theorem placeQutrit_wire0_mul_succEmb {m : ℕ}
    (A : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
    (B : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)
    (x y : Fin (m + 2) → ZMod 3) :
    (placeQutrit A (wire1 (0 : Fin (m + 2))) * placeQutrit B (Fin.succEmb (m + 1))) x y =
      A (fun _ ↦ x 0) (fun _ ↦ y 0) * B (Fin.tail x) (Fin.tail y) := by
  let z0 : Fin (m + 2) → ZMod 3 := Fin.cons (y 0) (Fin.tail x)
  rw [Matrix.mul_apply, Finset.sum_eq_single z0]
  · rw [placeQutrit_apply, placeQutrit_apply]
    have hc1 : ∀ i : Fin (m + 2), (∀ a : Fin 1, wire1 (0 : Fin (m + 2)) a ≠ i) → x i = z0 i :=
      Fin.cases (fun hi ↦ absurd rfl (hi 0)) (fun j _ ↦ by simp [z0, Fin.tail])
    have hc2 : ∀ i : Fin (m + 2), (∀ a : Fin (m + 1), Fin.succEmb (m + 1) a ≠ i) →
        z0 i = y i :=
      Fin.cases (fun _ ↦ by simp [z0]) (fun j hi ↦ absurd rfl (hi j))
    rw [ite_of_true' hc1, ite_of_true' hc2]
    have h1 : x ∘ wire1 (0 : Fin (m + 2)) = fun _ ↦ x 0 := funext fun a ↦ by fin_cases a; rfl
    have h2 : z0 ∘ wire1 (0 : Fin (m + 2)) = fun _ ↦ y 0 := funext fun a ↦ by fin_cases a; rfl
    have h3 : z0 ∘ Fin.succEmb (m + 1) = Fin.tail x := funext fun j ↦ by simp [z0, Fin.tail]
    have h4 : y ∘ Fin.succEmb (m + 1) = Fin.tail y := funext fun j ↦ rfl
    rw [h1, h2, h3, h4]
  · intro z _ hz
    by_cases htail : Fin.tail x = Fin.tail z
    · have h0 : z 0 ≠ y 0 := fun h0 ↦ hz <| funext fun i ↦
        Fin.cases (by simp [z0, h0])
          (fun j ↦ by simp only [z0, Fin.cons_succ]; exact (congrFun htail j).symm) i
      have hnot : ¬ ∀ i : Fin (m + 2), (∀ a : Fin (m + 1), Fin.succEmb (m + 1) a ≠ i) →
          z i = y i :=
        fun hc ↦ h0 (hc 0 fun a ha ↦ Fin.succ_ne_zero a ha)
      rw [placeQutrit_apply B, ite_of_false' hnot, mul_zero]
    · have hnot : ¬ ∀ i : Fin (m + 2), (∀ a : Fin 1, wire1 (0 : Fin (m + 2)) a ≠ i) →
          x i = z i := fun hc ↦ htail <| funext fun j ↦
        hc j.succ fun a ha ↦ Fin.succ_ne_zero j ha.symm
      rw [placeQutrit_apply A, ite_of_false' hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ z0) h

/-- Exact catalyst preparation on `m + 1` qutrits (`m + 2 ≤ k`):
`prepCatalystAux k m hm |0^{m+1}⟩ = (-ω^2)^{m+1} · iterCatalyst (m + 2)`. -/
theorem prepCatalystAux_mulVec_zero {k m : ℕ} (hm : m + 2 ≤ k) :
    ofTritMatrix (QutritCircuit.matrix (prepCatalystAux k m hm)) *ᵥ
        Pi.single ⟨0, by positivity⟩ (1 : ℂ) =
      ((-omega 1 ^ 2) ^ (m + 1)) • iterCatalyst (m + 2) := by
  induction m with
  | zero =>
    unfold prepCatalystAux
    have hpl : ∀ U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ,
        placeQutrit U (wire1 (0 : Fin 1)) = U := fun U ↦ by
      ext x y; rw [placeQutrit_apply]
      have hc : ∀ i : Fin 1, (∀ a : Fin 1, wire1 (0 : Fin 1) a ≠ i) → x i = y i := fun i hi ↦
        absurd (by fin_cases i; rfl) (hi 0)
      rw [ite_of_true' hc]
      have hx : x ∘ wire1 (0 : Fin 1) = x := funext fun a ↦ by fin_cases a; rfl
      have hy : y ∘ wire1 (0 : Fin 1) = y := funext fun a ↦ by fin_cases a; rfl
      rw [hx, hy]
    have hmat : QutritCircuit.matrix
        (List.replicate (3 ^ (k - 2) * (3 ^ 2 - 1)) (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate 1) ++
          [⟨1, gateH, wire1 0⟩]) =
        ((gateT 2 ^ (3 ^ 2 - 1) * gateH : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
      simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_singleton,
        matrix_replicate_placed', PlacedQutritGate.matrix_eq, hpl]
      rw [pow_mul, gateT_pow_three_pow (by decide : 1 ≤ 2) hm, MulMemClass.coe_mul]
    ext idx
    have h1 := congrFun (catalyst_prep_one 2) idx
    rw [hmat, h1, pow_one (-omega 1 ^ 2), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      iterCatalyst_two]
  | succ m ih =>
    unfold prepCatalystAux
    have h1 := ih (by omega)
    have hT : gateT k ^ (3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1)) =
        gateT (m + 3) ^ (3 ^ (m + 3) - 1) := by
      rw [pow_mul, gateT_pow_three_pow (by omega) hm]
    have hmat : QutritCircuit.matrix
        (List.replicate (3 ^ (k - (m + 3)) * (3 ^ (m + 3) - 1))
            (⟨1, gateT k, wire1 0⟩ : PlacedQutritGate (m + 2)) ++
          [⟨1, gateH, wire1 0⟩] ++
          QutritCircuit.mapWires (Fin.succEmb (m + 1)) (prepCatalystAux k m (by omega))) =
        placeQutrit ((gateT (m + 3) ^ (3 ^ (m + 3) - 1) * gateH : QutritGate 1) :
            Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (wire1 0) *
          placeQutrit (QutritCircuit.matrix (prepCatalystAux k m (by omega)))
            (Fin.succEmb (m + 1)) := by
      simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_singleton,
        QutritCircuit.matrix_mapWires, matrix_replicate_placed', PlacedQutritGate.matrix_eq,
        ← placeQutrit_mul, hT, MulMemClass.coe_mul]
    rw [hmat]
    ext idx
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by positivity⟩ : Fin (3 ^ (m + 2)))]
    · rw [Pi.single_eq_same, mul_one, ofTritMatrix_apply]
      have h0 : (tritEquiv (m + 2)).symm (⟨0, by positivity⟩ : Fin (3 ^ (m + 2))) = fun _ ↦ 0 := by
        apply (tritEquiv (m + 2)).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (tritEquiv_zero_vec (m + 2)).symm
      rw [h0, placeQutrit_wire0_mul_succEmb]
      have hhead : ((gateT (m + 3) ^ (3 ^ (m + 3) - 1) * gateH : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
          (fun _ ↦ (tritEquiv (m + 2)).symm idx 0) (fun _ ↦ 0) =
          (-omega 1 ^ 2) * catalystVec (m + 3)
            (tritEquiv 1 (fun _ ↦ (tritEquiv (m + 2)).symm idx 0)) := by
        have hstep := congrFun (catalyst_prep_one (m + 3))
          (tritEquiv 1 (fun _ ↦ (tritEquiv (m + 2)).symm idx 0))
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by decide⟩ : Fin (3 ^ 1))] at hstep
        · rw [Pi.single_eq_same, mul_one, ofTritMatrix_apply, Equiv.symm_apply_apply] at hstep
          have hz1 : (tritEquiv 1).symm (⟨0, by decide⟩ : Fin (3 ^ 1)) = fun _ ↦ 0 := by
            apply (tritEquiv 1).injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext (tritEquiv_zero_vec 1).symm
          rw [hz1] at hstep
          exact hstep
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htail : QutritCircuit.matrix (prepCatalystAux k m (by omega))
          (Fin.tail ((tritEquiv (m + 2)).symm idx))
          (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : ZMod 3))) =
          (-omega 1 ^ 2) ^ (m + 1) * iterCatalyst (m + 2)
            (tritEquiv (m + 1) (Fin.tail ((tritEquiv (m + 2)).symm idx))) := by
        have hstep := congrFun h1 (tritEquiv (m + 1) (Fin.tail ((tritEquiv (m + 2)).symm idx)))
        rw [Matrix.mulVec, dotProduct,
          Finset.sum_eq_single (⟨0, by positivity⟩ : Fin (3 ^ (m + 1)))] at hstep
        · rw [Pi.single_eq_same, mul_one, ofTritMatrix_apply, Equiv.symm_apply_apply] at hstep
          have hzm : (tritEquiv (m + 1)).symm (⟨0, by positivity⟩ : Fin (3 ^ (m + 1))) =
              fun _ ↦ 0 := by
            apply (tritEquiv (m + 1)).injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext (tritEquiv_zero_vec (m + 1)).symm
          rw [hzm] at hstep
          exact hstep
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hhead, htail, Pi.smul_apply, smul_eq_mul, iterCatalyst_add_three]
      have hcast_idx :
          Fin.cast (pow_succ' 3 (m + 1)) idx =
          finProdFinEquiv
            (tritEquiv 1 (fun _ ↦ (tritEquiv (m + 2)).symm idx 0),
              tritEquiv (m + 1) (Fin.tail ((tritEquiv (m + 2)).symm idx))) := by
        apply Fin.ext
        have hv := tritEquiv_succ_val ((tritEquiv (m + 2)).symm idx)
        rw [Equiv.apply_symm_apply] at hv
        simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, tritEquiv_one_val]
        omega
      rw [hcast_idx, vecTensor_apply, pow_succ']
      ring
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Proposition 5.1 (`prop:exactsynthstep`), Theorem 5.2 & Theorem 6.2 -/

private theorem fin_append_lt {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (i : Fin (a + b)) (hi : i.1 < a) :
    Fin.append u v i = u ⟨i.1, hi⟩ := by
  have heq : i = Fin.castAdd b ⟨i.1, hi⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  rw [Fin.append_left]

private theorem fin_append_ge {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (i : Fin (a + b)) (hi : ¬ i.1 < a) :
    Fin.append u v i = v ⟨i.1 - a, by omega⟩ := by
  have heq : i = Fin.natAdd a ⟨i.1 - a, by omega⟩ := Fin.ext (by dsimp; omega)
  conv_lhs => rw [heq]
  rw [Fin.append_right]

/-- Quantitative Proposition (`prop:exactsynthstep`, `main.tex:974`) & `k ≥ 2` case of
Theorem (`thm:complexitystep`, `main.tex:1080`): for `k ≥ 2` and `U ∈ U_{3^n}(ℤ[1/3, ω_k])`,
there is a `G_k`-circuit on `n + (k + 1)` qutrits representing `U` with `k + 1` fresh ancillae
and length bounded uniformly by `C_step * (n + k) * 2^{3^{n + k - 1}} * (lde(U) + 1)` (and without
`+ 1` when `1 ≤ lde(U)`). -/
theorem prop_exactsynthstep_bound :
    ∃ C_step : ℕ, ∀ (n k : ℕ), 2 ≤ k →
      ∀ (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ),
        MemUnitaryCyclotomic (3 ^ n) k U →
          ∃ D : QutritCircuit (n + (k + 1)),
            QutritCircuit.IsOver (cliffordCyclotomicGateSet k) D ∧
            CircuitRepresentsFresh D U ∧
            D.length ≤ C_step * (n + k) * 2 ^ (3 ^ (n + k - 1)) * (matLde k U + 1) ∧
            (1 ≤ matLde k U →
              D.length ≤ C_step * (n + k) * 2 ^ (3 ^ (n + k - 1)) * matLde k U) := by
  obtain ⟨C_base, hbase⟩ := prop_exactsynthbase_bound
  refine ⟨10 * C_base + 10, fun n k hk U hU ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨e, hcat, hlde⟩ := exists_catEmbIter (m + 2) hk
  have hU_and := memUnitaryCyclotomic_iff_and.mp hU
  let pU : Σ r : ℕ, Matrix.unitaryGroup (Fin r) ℂ := ⟨3 ^ n, ⟨U, hU_and.1⟩⟩
  have hpU : pU ∈ AllUnitaryCyclotomic (m + 2) :=
    mem_allUnitaryCyclotomic_iff.mpr (mem_unitaryCyclotomic_iff.mpr hU_and.2)
  have hpow_dim : 3 ^ n * 3 ^ (m + 2 - 1) = 3 ^ (n + (m + 1)) := by
    simp [pow_add]
  let Φ_raw : Matrix (Fin (3 ^ n * 3 ^ (m + 2 - 1))) (Fin (3 ^ n * 3 ^ (m + 2 - 1))) ℂ :=
    (e.map pU hpU : Matrix _ _ ℂ)
  let Φ : Matrix (Fin (3 ^ (n + (m + 1)))) (Fin (3 ^ (n + (m + 1)))) ℂ :=
    Φ_raw.submatrix (Fin.cast hpow_dim.symm) (Fin.cast hpow_dim.symm)
  have hΦ_mem : MemUnitaryCyclotomic (3 ^ (n + (m + 1))) 1 Φ := by
    have hraw_mem : MemUnitaryCyclotomic (3 ^ n * 3 ^ (m + 2 - 1)) 1 Φ_raw := by
      have hm := mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp (e.map_mem pU hpU))
      exact memUnitaryCyclotomic_iff_and.mpr ⟨(e.map pU hpU).2, hm⟩
    have hΦ_unit : Φ ∈ Matrix.unitaryGroup (Fin (3 ^ (n + (m + 1)))) ℂ := by
      have hcast : ∀ {a b : ℕ} (h : a = b) (M : Matrix.unitaryGroup (Fin a) ℂ),
          (M : Matrix (Fin a) (Fin a) ℂ).submatrix (Fin.cast h.symm) (Fin.cast h.symm) ∈
            Matrix.unitaryGroup (Fin b) ℂ := by
        rintro a b rfl M; exact M.2
      exact hcast hpow_dim (e.map pU hpU)
    rw [memUnitaryCyclotomic_iff_and]
    exact ⟨hΦ_unit, fun i j ↦
      (memUnitaryCyclotomic_iff_and.mp hraw_mem).2 (Fin.cast hpow_dim.symm i)
        (Fin.cast hpow_dim.symm j)⟩
  have hΦ_lde : matLde 1 Φ ≤ matLde (m + 2) U := by
    have hcast_lde : ∀ {a b : ℕ} (h : a = b) (M : Matrix (Fin a) (Fin a) ℂ),
        matLde 1 (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) = matLde 1 M := by
      rintro a b rfl M; rfl
    rw [hcast_lde hpow_dim Φ_raw]
    exact hlde pU hpU
  -- Synthesize `Φ` over `G_1` with `2` fresh ancillae, then compile into `G_{m+2}` with `≤ 5×`
  obtain ⟨C1, hC1o, hC1r, hC1l, _⟩ := hbase (n + (m + 1)) Φ hΦ_mem
  obtain ⟨Ck_raw, hCk_raw_o, hCk_raw_m, hCk_raw_l⟩ := compile_G1_to_Gk_zero (m + 2) C1 hC1o
  -- Reindex `(n + (m + 1)) + 2` onto `n + (m + 3)` via `Fin.castOrderIso`
  let castN : Fin ((n + (m + 1)) + 2) ↪ Fin (n + (m + 2 + 1)) :=
    (Fin.castOrderIso (by omega)).toEmbedding
  let Ck : QutritCircuit (n + (m + 2 + 1)) := QutritCircuit.mapWires castN Ck_raw
  let w_cat : Fin (m + 1) ↪ Fin (n + (m + 2 + 1)) :=
    { toFun := fun j ↦ ⟨n + j.1, by omega⟩
      inj' := fun i j hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega) }
  let P_circ := prepCatalystAux (m + 2) m le_rfl
  let Q_circ := uncompCatalystAux (m + 2) m le_rfl
  let D : QutritCircuit (n + (m + 2 + 1)) :=
    QutritCircuit.mapWires w_cat Q_circ ++ Ck ++ QutritCircuit.mapWires w_cat P_circ
  have hDo : QutritCircuit.IsOver (cliffordCyclotomicGateSet (m + 2)) D :=
    (((uncompCatalystAux_isOver le_rfl).mapWires w_cat).append (hCk_raw_o.mapWires castN)).append
      ((prepCatalystAux_isOver le_rfl).mapWires w_cat)
  -- Prove `CircuitRepresentsFresh D U` via `circuitRepresentsFresh_iff_mulVec`!
  have hDr : CircuitRepresentsFresh D U := by
    rw [circuitRepresentsFresh_iff_mulVec]
    intro u idx
    -- Work in trit coordinates `Fin (n + (m + 3)) → ZMod 3` via `Fin.append`!
    let Pmat := QutritCircuit.matrix P_circ
    let Qmat := QutritCircuit.matrix Q_circ
    have hQP : Qmat * Pmat = 1 := uncompCatalystAux_mul_prepCatalystAux le_rfl
    have hP0_trit : ∀ x : Fin (m + 1) → ZMod 3,
        Pmat x (fun _ ↦ 0) =
          (-omega 1 ^ 2) ^ (m + 1) * iterCatalyst (m + 2) (tritEquiv (m + 1) x) := by
      intro x
      have h := congrFun (prepCatalystAux_mulVec_zero (k := m + 2) (m := m) le_rfl)
        (tritEquiv (m + 1) x)
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (⟨0, by positivity⟩ : Fin (3 ^ (m + 1)))] at h
      · rw [Pi.single_eq_same, mul_one, ofTritMatrix_apply, Equiv.symm_apply_apply] at h
        have hz : (tritEquiv (m + 1)).symm (⟨0, by positivity⟩ : Fin (3 ^ (m + 1))) =
            fun _ ↦ 0 := by
          apply (tritEquiv (m + 1)).injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (tritEquiv_zero_vec (m + 1)).symm
        rw [hz] at h; exact h
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    -- Decompose `z : Fin (n + (m + 3)) → ZMod 3` into `(data, cat, anc)`
    let e3 : ((Fin n → ZMod 3) × (Fin (m + 1) → ZMod 3) × (Fin 2 → ZMod 3)) ≃
        (Fin (n + (m + 2 + 1)) → ZMod 3) :=
      { toFun := fun ⟨x, c, a⟩ i ↦
          if h1 : i.1 < n then x ⟨i.1, h1⟩
          else if h2 : i.1 < n + (m + 1) then c ⟨i.1 - n, by omega⟩
          else a ⟨i.1 - (n + (m + 1)), by omega⟩
        invFun := fun z ↦
          (fun i : Fin n ↦ z ⟨i.1, by omega⟩,
           fun j : Fin (m + 1) ↦ z ⟨n + j.1, by omega⟩,
           fun r : Fin 2 ↦ z ⟨n + (m + 1) + r.1, by omega⟩)
        left_inv := fun ⟨x, c, a⟩ ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_))
          · dsimp only; simp only [i.isLt, ↓reduceDIte]
          · dsimp only
            have h1 : ¬ n + j.1 < n := by omega
            have h2 : n + j.1 < n + (m + 1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · dsimp only
            have h1 : ¬ n + (m + 1) + r.1 < n := by omega
            have h2 : ¬ n + (m + 1) + r.1 < n + (m + 1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun z ↦ funext fun i ↦ by
          dsimp only
          split_ifs with h1 h2
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega) }
    have he3_zero : ∀ y : Fin n → ZMod 3,
        e3 (y, fun _ ↦ 0, fun _ ↦ 0) = Fin.append y (fun _ : Fin (m + 2 + 1) ↦ 0) := fun y ↦ by
      ext i
      dsimp only [e3, Equiv.coe_fn_mk]
      by_cases h1 : i.1 < n
      · simp only [h1, ↓reduceDIte]; rw [fin_append_lt y _ i h1]
      · simp only [h1, ↓reduceDIte]; rw [fin_append_ge y _ i h1]; split_ifs <;> rfl
    have hP_e3 : ∀ (x y : Fin n → ZMod 3) (c d : Fin (m + 1) → ZMod 3) (a b : Fin 2 → ZMod 3),
        QutritCircuit.matrix (QutritCircuit.mapWires w_cat P_circ) (e3 (x, c, a)) (e3 (y, d, b)) =
          if x = y ∧ a = b then Pmat c d else 0 := fun x y c d a b ↦ by
      rw [QutritCircuit.matrix_mapWires, placeQutrit_apply]
      have hc1 : e3 (x, c, a) ∘ w_cat = c := funext fun j ↦
        congrFun (congrArg (·.2.1) (e3.left_inv (x, c, a))) j
      have hc2 : e3 (y, d, b) ∘ w_cat = d := funext fun j ↦
        congrFun (congrArg (·.2.1) (e3.left_inv (y, d, b))) j
      have hiff : (∀ i : Fin (n + (m + 2 + 1)),
            (∀ j : Fin (m + 1), w_cat j ≠ i) → e3 (x, c, a) i = e3 (y, d, b) i) ↔
            x = y ∧ a = b := by
        constructor
        · intro hall
          refine ⟨funext fun i ↦ ?_, funext fun r ↦ ?_⟩
          · have h := hall ⟨i.1, by omega⟩ fun j hj ↦ by have := Fin.mk.inj hj; omega
            have hl := congrFun (congrArg (·.1) (e3.left_inv (x, c, a))) i
            have hr := congrFun (congrArg (·.1) (e3.left_inv (y, d, b))) i
            exact hl.symm.trans (h.trans hr)
          · have h := hall ⟨n + (m + 1) + r.1, by omega⟩ fun j hj ↦ by
              have := Fin.mk.inj hj; omega
            have hl := congrFun (congrArg (·.2.2) (e3.left_inv (x, c, a))) r
            have hr := congrFun (congrArg (·.2.2) (e3.left_inv (y, d, b))) r
            exact hl.symm.trans (h.trans hr)
        · rintro ⟨rfl, rfl⟩ i hi
          have hnot : ¬ (n ≤ i.1 ∧ i.1 < n + (m + 1)) := fun ⟨hlo, hhi⟩ ↦
            hi ⟨i.1 - n, by omega⟩ (Fin.ext (by change n + (i.1 - n) = i.1; omega))
          dsimp only [e3, Equiv.coe_fn_mk]
          by_cases h1 : i.1 < n
          · simp only [h1, ↓reduceDIte]
          · have h2 : ¬ i.1 < n + (m + 1) := by omega
            simp only [h1, h2, ↓reduceDIte]
      simp only [hiff, hc1, hc2]; rfl
    have hQ_e3 : ∀ (x y : Fin n → ZMod 3) (c d : Fin (m + 1) → ZMod 3) (a b : Fin 2 → ZMod 3),
        QutritCircuit.matrix (QutritCircuit.mapWires w_cat Q_circ) (e3 (x, c, a)) (e3 (y, d, b)) =
          if x = y ∧ a = b then Qmat c d else 0 := fun x y c d a b ↦ by
      rw [QutritCircuit.matrix_mapWires, placeQutrit_apply]
      have hc1 : e3 (x, c, a) ∘ w_cat = c := funext fun j ↦
        congrFun (congrArg (·.2.1) (e3.left_inv (x, c, a))) j
      have hc2 : e3 (y, d, b) ∘ w_cat = d := funext fun j ↦
        congrFun (congrArg (·.2.1) (e3.left_inv (y, d, b))) j
      have hiff : (∀ i : Fin (n + (m + 2 + 1)),
            (∀ j : Fin (m + 1), w_cat j ≠ i) → e3 (x, c, a) i = e3 (y, d, b) i) ↔
            x = y ∧ a = b := by
        constructor
        · intro hall
          refine ⟨funext fun i ↦ ?_, funext fun r ↦ ?_⟩
          · have h := hall ⟨i.1, by omega⟩ fun j hj ↦ by have := Fin.mk.inj hj; omega
            exact (congrFun (congrArg (·.1) (e3.left_inv (x, c, a))) i).symm.trans
              (h.trans (congrFun (congrArg (·.1) (e3.left_inv (y, d, b))) i))
          · have h := hall ⟨n + (m + 1) + r.1, by omega⟩ fun j hj ↦ by
              have := Fin.mk.inj hj; omega
            exact (congrFun (congrArg (·.2.2) (e3.left_inv (x, c, a))) r).symm.trans
              (h.trans (congrFun (congrArg (·.2.2) (e3.left_inv (y, d, b))) r))
        · rintro ⟨rfl, rfl⟩ i hi
          have hnot : ¬ (n ≤ i.1 ∧ i.1 < n + (m + 1)) := fun ⟨hlo, hhi⟩ ↦
            hi ⟨i.1 - n, by omega⟩ (Fin.ext (by change n + (i.1 - n) = i.1; omega))
          dsimp only [e3, Equiv.coe_fn_mk]
          by_cases h1 : i.1 < n
          · simp only [h1, ↓reduceDIte]
          · have h2 : ¬ i.1 < n + (m + 1) := by omega
            simp only [h1, h2, ↓reduceDIte]
      simp only [hiff, hc1, hc2]; rfl
    have hCk_e3 : ∀ (x y : Fin n → ZMod 3) (c d : Fin (m + 1) → ZMod 3) (a : Fin 2 → ZMod 3),
        QutritCircuit.matrix Ck (e3 (x, c, a)) (e3 (y, d, fun _ ↦ 0)) =
          if a = fun _ ↦ 0 then toTritMatrix Φ (Fin.append x c) (Fin.append y d) else 0 := by
      intro x y c d a
      rw [show QutritCircuit.matrix Ck = placeQutrit (QutritCircuit.matrix C1) castN by
        rw [QutritCircuit.matrix_mapWires, hCk_raw_m], placeQutrit_apply]
      have hsurj : ∀ i : Fin (n + (m + 2 + 1)),
          (∀ j : Fin ((n + (m + 1)) + 2), castN j ≠ i) →
            e3 (x, c, a) i = e3 (y, d, fun _ ↦ 0) i := fun i hi ↦
        absurd (Fin.ext rfl) (hi ⟨i.1, by omega⟩)
      rw [ite_of_true' hsurj]
      have hcomp : ∀ (x' : Fin n → ZMod 3) (c' : Fin (m + 1) → ZMod 3) (a' : Fin 2 → ZMod 3),
          e3 (x', c', a') ∘ castN = Fin.append (Fin.append x' c') a' := fun x' c' a' ↦ by
        ext k
        have hval : (castN k).1 = k.1 := rfl
        dsimp only [Function.comp_apply, e3, Equiv.coe_fn_mk]
        by_cases h1 : k.1 < n
        · have h1' : (castN k).1 < n := by omega
          simp only [h1', ↓reduceDIte]
          rw [fin_append_lt (Fin.append x' c') a' k (by omega),
            fin_append_lt x' c' ⟨k.1, by omega⟩ h1]
          rfl
        · by_cases h2 : k.1 < n + (m + 1)
          · have h1' : ¬ (castN k).1 < n := by omega
            have h2' : (castN k).1 < n + (m + 1) := by omega
            simp only [h1', h2', ↓reduceDIte]
            rw [fin_append_lt (Fin.append x' c') a' k h2,
              fin_append_ge x' c' ⟨k.1, h2⟩ h1]
            rfl
          · have h1' : ¬ (castN k).1 < n := by omega
            have h2' : ¬ (castN k).1 < n + (m + 1) := by omega
            simp only [h1', h2', ↓reduceDIte]
            rw [fin_append_ge (Fin.append x' c') a' k h2]
            rfl
      rw [hcomp, hcomp]
      exact circuitRepresentsFresh_iff.mp hC1r (Fin.append x c) a (Fin.append y d)
    -- Evaluate `D` on `vecTensor u |0^{m+3}⟩` entrywise via `e3`!
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hpair : ∀ (p : Fin (3 ^ n)) (q : Fin (3 ^ (m + 2 + 1))),
        (tritEquiv (n + (m + 2 + 1))).symm
          (Fin.cast (pow_add 3 n (m + 2 + 1)).symm (finProdFinEquiv (p, q))) =
        Fin.append ((tritEquiv n).symm p) ((tritEquiv (m + 2 + 1)).symm q) := fun p q ↦ by
      apply (tritEquiv (n + (m + 2 + 1))).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.cast_injective (pow_add 3 n (m + 2 + 1))
      rw [cast_tritEquiv_append, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Fin.cast_cast, Fin.cast_eq_self]
    let z_out := Fin.append ((tritEquiv n).symm i₁) ((tritEquiv (m + 2 + 1)).symm i₂)
    obtain ⟨⟨x_out, c_out, a_out⟩, hz_out⟩ := e3.surjective z_out
    have hD_col : ∀ y : Fin n → ZMod 3,
        QutritCircuit.matrix D (e3 (x_out, c_out, a_out)) (e3 (y, fun _ ↦ 0, fun _ ↦ 0)) =
          if a_out = fun _ ↦ 0 then
            ∑ d : Fin (m + 1) → ZMod 3,
              Qmat c_out d *
                (∑ c : Fin (m + 1) → ZMod 3,
                  toTritMatrix Φ (Fin.append x_out d) (Fin.append y c) * Pmat c (fun _ ↦ 0))
          else 0 := fun y ↦ by
      simp only [D, QutritCircuit.matrix_append]
      rw [Matrix.mul_apply, ← Equiv.sum_comp e3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hP_e3]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_comm, Finset.sum_eq_single (fun _ : Fin 2 ↦ (0 : ZMod 3))]
        · simp only [and_self, ↓reduceIte]
          have hleft : ∀ c : Fin (m + 1) → ZMod 3,
              (QutritCircuit.matrix (QutritCircuit.mapWires w_cat Q_circ) *
                  QutritCircuit.matrix Ck) (e3 (x_out, c_out, a_out)) (e3 (y, c, fun _ ↦ 0)) =
                if a_out = fun _ ↦ 0 then
                  ∑ d : Fin (m + 1) → ZMod 3,
                    Qmat c_out d * toTritMatrix Φ (Fin.append x_out d) (Fin.append y c)
                else 0 := fun c ↦ by
            rw [Matrix.mul_apply, ← Equiv.sum_comp e3, Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, hQ_e3]
            rw [Finset.sum_eq_single x_out]
            · rw [Finset.sum_comm, Finset.sum_eq_single a_out]
              · simp only [and_self, ↓reduceIte, hCk_e3]
                by_cases ha : a_out = fun _ ↦ 0
                · simp only [ha, ↓reduceIte]
                · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero]
              · intro b _ hb
                refine Finset.sum_eq_zero fun _ _ ↦ ?_
                rw [ite_of_false' (fun h ↦ hb h.2.symm), zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'
              refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
              rw [ite_of_false' (fun h ↦ hx' h.1.symm), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hleft]
          by_cases ha : a_out = fun _ ↦ 0
          · simp only [ha, ↓reduceIte, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _
          · simp only [ha, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        · intro b _ hb
          refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [ite_of_false' (fun h ↦ hb h.2), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [ite_of_false' (fun h ↦ hy' h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Now compute the vector action of `D` on `vecTensor u |0^{m+3}⟩`!
    rw [vecTensor_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, ofTritMatrix_apply, hpair, vecTensor_apply]
    have hsum0 : ∀ j₁ : Fin (3 ^ n),
        (∑ j₂ : Fin (3 ^ (m + 2 + 1)),
          QutritCircuit.matrix D z_out
            (Fin.append ((tritEquiv n).symm j₁) ((tritEquiv (m + 2 + 1)).symm j₂)) *
            (u j₁ * Pi.single (M := fun _ ↦ ℂ)
              (⟨0, by positivity⟩ : Fin (3 ^ (m + 2 + 1))) (1 : ℂ) j₂)) =
        QutritCircuit.matrix D (e3 (x_out, c_out, a_out))
          (e3 ((tritEquiv n).symm j₁, fun _ ↦ 0, fun _ ↦ 0)) * u j₁ := fun j₁ ↦ by
      rw [Finset.sum_eq_single (⟨0, by positivity⟩ : Fin (3 ^ (m + 2 + 1)))]
      · have hz0 : (tritEquiv (m + 2 + 1)).symm (⟨0, by positivity⟩ : Fin (3 ^ (m + 2 + 1))) =
            fun _ ↦ 0 := by
          apply (tritEquiv (m + 2 + 1)).injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (tritEquiv_zero_vec (m + 2 + 1)).symm
        rw [Pi.single_eq_same, mul_one, hz0, ← hz_out, ← he3_zero]
      · intro j₂ _ hj₂; rw [Pi.single_eq_of_ne hj₂, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs_collapse :
        (∑ j₁ : Fin (3 ^ n),
          ∑ j₂ : Fin (3 ^ (m + 2 + 1)),
            QutritCircuit.matrix D z_out
              (Fin.append ((tritEquiv n).symm j₁) ((tritEquiv (m + 2 + 1)).symm j₂)) *
              (u j₁ * Pi.single (M := fun _ ↦ ℂ)
                (⟨0, by positivity⟩ : Fin (3 ^ (m + 2 + 1))) (1 : ℂ) j₂)) =
        ∑ j₁ : Fin (3 ^ n),
          (if a_out = fun _ ↦ 0 then
            ∑ d : Fin (m + 1) → ZMod 3,
              Qmat c_out d *
                (∑ c : Fin (m + 1) → ZMod 3,
                  toTritMatrix Φ (Fin.append x_out d)
                    (Fin.append ((tritEquiv n).symm j₁) c) * Pmat c (fun _ ↦ 0))
          else 0) * u j₁ :=
      Finset.sum_congr rfl fun j₁ _ ↦ by rw [hsum0 j₁, hD_col]
    rw [hlhs_collapse]
    -- Use `e.catalytic_eq` to collapse the inner sum over `j₁` and `c`!
    have hcat_step : ∀ d : Fin (m + 1) → ZMod 3,
        (∑ j₁ : Fin (3 ^ n),
          (∑ c : Fin (m + 1) → ZMod 3,
            toTritMatrix Φ (Fin.append x_out d) (Fin.append ((tritEquiv n).symm j₁) c) *
              Pmat c (fun _ ↦ 0)) * u j₁) =
        (U *ᵥ u) (tritEquiv n x_out) * Pmat d (fun _ ↦ 0) := fun d ↦ by
      have heq := congrFun (e.catalytic_eq pU hpU u)
        (finProdFinEquiv (tritEquiv n x_out, tritEquiv (m + 1) d))
      rw [hcat, vecTensor_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type] at heq
      have hlhs_eq :
          (∑ j₁ : Fin (3 ^ n),
            (∑ c : Fin (m + 1) → ZMod 3,
              toTritMatrix Φ (Fin.append x_out d) (Fin.append ((tritEquiv n).symm j₁) c) *
                Pmat c (fun _ ↦ 0)) * u j₁) =
          (-omega 1 ^ 2) ^ (m + 1) *
            ∑ j₁ : Fin (3 ^ n), ∑ j₂ : Fin (3 ^ (m + 2 - 1)),
              Φ_raw (finProdFinEquiv (tritEquiv n x_out, tritEquiv (m + 1) d))
                (finProdFinEquiv (j₁, j₂)) * vecTensor u (iterCatalyst (m + 2))
                (finProdFinEquiv (j₁, j₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Fintype.sum_equiv (tritEquiv (m + 1)) _ _ fun c ↦ ?_
        rw [hP0_trit c, vecTensor_apply, toTritMatrix_apply]
        have hidx1 : Fin.cast hpow_dim.symm (tritEquiv (n + (m + 1)) (Fin.append x_out d)) =
            finProdFinEquiv (tritEquiv n x_out, tritEquiv (m + 1) d) := by
          apply Fin.ext
          have := congrArg Fin.val (cast_tritEquiv_append x_out d)
          simpa [finProdFinEquiv] using this
        have hidx2 : Fin.cast hpow_dim.symm
              (tritEquiv (n + (m + 1)) (Fin.append ((tritEquiv n).symm j₁) c)) =
            finProdFinEquiv (j₁, tritEquiv (m + 1) c) := by
          apply Fin.ext
          have := congrArg Fin.val (cast_tritEquiv_append ((tritEquiv n).symm j₁) c)
          simpa [finProdFinEquiv] using this
        dsimp only [Φ]
        rw [Matrix.submatrix_apply, hidx1, hidx2]
        ring
      rw [hlhs_eq, heq, hP0_trit d]; ring
    have hx_out : x_out = (tritEquiv n).symm i₁ := by
      ext j
      have h1 := congrFun hz_out ⟨j.1, by omega⟩
      have h2 := congrFun (congrArg (·.1) (e3.left_inv (x_out, c_out, a_out))) j
      have h3 : z_out ⟨j.1, by omega⟩ = (tritEquiv n).symm i₁ j :=
        fin_append_lt _ _ ⟨j.1, by omega⟩ j.isLt
      exact h2.symm.trans (h1.trans h3)
    have hca_zero : (a_out = (fun _ ↦ 0) ∧ c_out = (fun _ ↦ 0)) ↔
        i₂ = ⟨0, by positivity⟩ := by
      have hz_i2 :
          ((tritEquiv (m + 2 + 1)).symm i₂ = fun _ ↦ 0) ↔ i₂ = ⟨0, by positivity⟩ := by
        constructor
        · intro h
          apply (tritEquiv (m + 2 + 1)).symm.injective
          rw [h]; apply (tritEquiv (m + 2 + 1)).injective
          rw [Equiv.apply_symm_apply]; exact Fin.ext (tritEquiv_zero_vec _)
        · rintro rfl; apply (tritEquiv (m + 2 + 1)).injective
          rw [Equiv.apply_symm_apply]; exact Fin.ext (tritEquiv_zero_vec _).symm
      rw [← hz_i2]
      constructor
      · rintro ⟨ha, hc⟩; ext j
        have h1 := congrFun hz_out (Fin.natAdd n j)
        have h2 : z_out (Fin.natAdd n j) = (tritEquiv (m + 2 + 1)).symm i₂ j :=
          Fin.append_right _ _ j
        rw [← h2, ← h1, ha, hc, he3_zero, Fin.append_right]
      · intro h0
        have heq_e3 : e3 (x_out, c_out, a_out) = e3 (x_out, fun _ ↦ 0, fun _ ↦ 0) := by
          rw [hz_out, he3_zero, hx_out]; dsimp only [z_out]; rw [h0]
        have hinj := e3.injective heq_e3
        exact ⟨(Prod.mk.inj (Prod.mk.inj hinj).2).2, (Prod.mk.inj (Prod.mk.inj hinj).2).1⟩
    by_cases ha : a_out = fun _ ↦ 0
    · simp only [ha, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hsum_d :
          (∑ d : Fin (m + 1) → ZMod 3,
            ∑ j₁ : Fin (3 ^ n),
              Qmat c_out d *
                (∑ c : Fin (m + 1) → ZMod 3,
                  toTritMatrix Φ (Fin.append x_out d) (Fin.append ((tritEquiv n).symm j₁) c) *
                    Pmat c (fun _ ↦ 0)) * u j₁) =
          (U *ᵥ u) (tritEquiv n x_out) * (Qmat * Pmat) c_out (fun _ ↦ 0) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have := hcat_step d
        calc ∑ j₁ : Fin (3 ^ n),
              Qmat c_out d *
                (∑ c : Fin (m + 1) → ZMod 3,
                  toTritMatrix Φ (Fin.append x_out d) (Fin.append ((tritEquiv n).symm j₁) c) *
                    Pmat c (fun _ ↦ 0)) * u j₁
            = Qmat c_out d * ∑ j₁ : Fin (3 ^ n),
                (∑ c : Fin (m + 1) → ZMod 3,
                  toTritMatrix Φ (Fin.append x_out d) (Fin.append ((tritEquiv n).symm j₁) c) *
                    Pmat c (fun _ ↦ 0)) * u j₁ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ by ring
          _ = Qmat c_out d * ((U *ᵥ u) (tritEquiv n x_out) * Pmat d (fun _ ↦ 0)) := by rw [this]
          _ = (U *ᵥ u) (tritEquiv n x_out) * (Qmat c_out d * Pmat d (fun _ ↦ 0)) := by ring
      rw [hsum_d, hQP, Matrix.one_apply, hx_out, Equiv.apply_symm_apply]
      by_cases hc : c_out = fun _ ↦ 0
      · have hi2 : i₂ = ⟨0, by positivity⟩ := hca_zero.mp ⟨ha, hc⟩
        rw [ite_of_true' hc, mul_one, hi2, Pi.single_eq_same, mul_one]
      · have hi2 : i₂ ≠ ⟨0, by positivity⟩ := fun h ↦ hc (hca_zero.mpr h).2
        rw [ite_of_false' hc, mul_zero, Pi.single_eq_of_ne hi2, mul_zero]
    · simp only [ha, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hi2 : i₂ ≠ ⟨0, by positivity⟩ := fun h ↦ ha (hca_zero.mpr h).1
      rw [Pi.single_eq_of_ne hi2, mul_zero]
  -- Now prove the uniform length bounds for `D`!
  refine ⟨D, hDo, hDr, ?_, ?_⟩
  · have hP_len : P_circ.length ≤ (m + 1) * (3 ^ (m + 2) + 1) :=
      prepCatalystAux_length (k := m + 2) (m := m) le_rfl
    have hQ_len : Q_circ.length ≤ (m + 1) * (3 ^ (m + 2) + 3) :=
      uncompCatalystAux_length (k := m + 2) (m := m) le_rfl
    have h3k_le : 3 ^ (m + 2) ≤ 3 * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
      have h1 : 3 ^ (m + 1) ≤ 3 ^ (n + (m + 2) - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 ^ (n + (m + 2) - 1) ≤ 2 ^ (3 ^ (n + (m + 2) - 1)) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      calc 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
        _ ≤ 3 * 3 ^ (n + (m + 2) - 1) := Nat.mul_le_mul_left 3 h1
        _ ≤ 3 * 2 ^ (3 ^ (n + (m + 2) - 1)) := Nat.mul_le_mul_left 3 h2
    have hpow2_pos : 1 ≤ 2 ^ (3 ^ (n + (m + 2) - 1)) := Nat.one_le_pow _ _ (by decide)
    have hPQ_bound : (m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1) ≤
        10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
      have h1 : 3 ^ (m + 2) + 3 + (3 ^ (m + 2) + 1) ≤ 10 * 2 ^ (3 ^ (n + (m + 2) - 1)) := by omega
      calc (m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1)
          = (m + 1) * (3 ^ (m + 2) + 3 + (3 ^ (m + 2) + 1)) := by ring
        _ ≤ (n + (m + 2)) * (10 * 2 ^ (3 ^ (n + (m + 2) - 1))) :=
            Nat.mul_le_mul (by omega) h1
        _ = 10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by ring
    have hCk_bound : Ck.length ≤
        5 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde (m + 2) U + 1) := by
      have hcoeff : C_base * (n + (m + 1) + 1) * 2 ^ (3 ^ (n + (m + 1))) =
          C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
        have heq_exp : n + (m + 1) = n + (m + 2) - 1 := by omega
        have heq_add : n + (m + 1) + 1 = n + (m + 2) := by omega
        rw [heq_add, heq_exp]
      calc Ck.length = Ck_raw.length := QutritCircuit.length_mapWires _ _
        _ ≤ 5 * C1.length := hCk_raw_l
        _ ≤ 5 * (C_base * (n + (m + 1) + 1) * 2 ^ (3 ^ (n + (m + 1))) * (matLde 1 Φ + 1)) :=
            Nat.mul_le_mul_left 5 hC1l
        _ = 5 * (C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde 1 Φ + 1)) := by
            rw [hcoeff]
        _ ≤ 5 * (C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) *
              (matLde (m + 2) U + 1)) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hΦ_lde 1))
        _ = 5 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) *
              (matLde (m + 2) U + 1) := by ring
    have hD_len : D.length = Q_circ.length + Ck.length + P_circ.length := by
      dsimp only [D]; simp only [List.length_append, QutritCircuit.length_mapWires]
    have h1_le : 1 ≤ matLde (m + 2) U + 1 := by omega
    calc D.length = Q_circ.length + Ck.length + P_circ.length := hD_len
      _ ≤ (m + 1) * (3 ^ (m + 2) + 3) + Ck.length + (m + 1) * (3 ^ (m + 2) + 1) := by omega
      _ = Ck.length + ((m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1)) := by ring
      _ ≤ 5 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde (m + 2) U + 1) +
            10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde (m + 2) U + 1) := by
          have hPQ' : 10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) ≤
              10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde (m + 2) U + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
      _ ≤ (10 * C_base + 10) * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) *
            (matLde (m + 2) U + 1) := by nlinarith
  · intro hlde1
    have hP_len : P_circ.length ≤ (m + 1) * (3 ^ (m + 2) + 1) :=
      prepCatalystAux_length (k := m + 2) (m := m) le_rfl
    have hQ_len : Q_circ.length ≤ (m + 1) * (3 ^ (m + 2) + 3) :=
      uncompCatalystAux_length (k := m + 2) (m := m) le_rfl
    have h3k_le : 3 ^ (m + 2) ≤ 3 * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
      have h1 : 3 ^ (m + 1) ≤ 3 ^ (n + (m + 2) - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 ^ (n + (m + 2) - 1) ≤ 2 ^ (3 ^ (n + (m + 2) - 1)) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      calc 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
        _ ≤ 3 * 3 ^ (n + (m + 2) - 1) := Nat.mul_le_mul_left 3 h1
        _ ≤ 3 * 2 ^ (3 ^ (n + (m + 2) - 1)) := Nat.mul_le_mul_left 3 h2
    have hpow2_pos : 1 ≤ 2 ^ (3 ^ (n + (m + 2) - 1)) := Nat.one_le_pow _ _ (by decide)
    have hPQ_bound : (m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1) ≤
        10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
      have h1 : 3 ^ (m + 2) + 3 + (3 ^ (m + 2) + 1) ≤ 10 * 2 ^ (3 ^ (n + (m + 2) - 1)) := by omega
      calc (m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1)
          = (m + 1) * (3 ^ (m + 2) + 3 + (3 ^ (m + 2) + 1)) := by ring
        _ ≤ (n + (m + 2)) * (10 * 2 ^ (3 ^ (n + (m + 2) - 1))) :=
            Nat.mul_le_mul (by omega) h1
        _ = 10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by ring
    have hCk_bound : Ck.length ≤
        10 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * matLde (m + 2) U := by
      have hcoeff : C_base * (n + (m + 1) + 1) * 2 ^ (3 ^ (n + (m + 1))) =
          C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) := by
        have heq_exp : n + (m + 1) = n + (m + 2) - 1 := by omega
        have heq_add : n + (m + 1) + 1 = n + (m + 2) := by omega
        rw [heq_add, heq_exp]
      have h2lde : matLde 1 Φ + 1 ≤ 2 * matLde (m + 2) U := by omega
      calc Ck.length = Ck_raw.length := QutritCircuit.length_mapWires _ _
        _ ≤ 5 * C1.length := hCk_raw_l
        _ ≤ 5 * (C_base * (n + (m + 1) + 1) * 2 ^ (3 ^ (n + (m + 1))) * (matLde 1 Φ + 1)) :=
            Nat.mul_le_mul_left 5 hC1l
        _ = 5 * (C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * (matLde 1 Φ + 1)) := by
            rw [hcoeff]
        _ ≤ 5 * (C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) *
              (2 * matLde (m + 2) U)) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ h2lde)
        _ = 10 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * matLde (m + 2) U := by
            ring
    have hD_len : D.length = Q_circ.length + Ck.length + P_circ.length := by
      dsimp only [D]; simp only [List.length_append, QutritCircuit.length_mapWires]
    have hPQ' : 10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) ≤
        10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * matLde (m + 2) U :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc D.length = Q_circ.length + Ck.length + P_circ.length := hD_len
      _ ≤ (m + 1) * (3 ^ (m + 2) + 3) + Ck.length + (m + 1) * (3 ^ (m + 2) + 1) := by omega
      _ = Ck.length + ((m + 1) * (3 ^ (m + 2) + 3) + (m + 1) * (3 ^ (m + 2) + 1)) := by ring
      _ ≤ 10 * C_base * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * matLde (m + 2) U +
            10 * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) * matLde (m + 2) U := by omega
      _ = (10 * C_base + 10) * (n + (m + 2)) * 2 ^ (3 ^ (n + (m + 2) - 1)) *
            matLde (m + 2) U := by ring

/-- Proposition 5.1 (`prop:exactsynthstep`, `main.tex:974`): for `k ≥ 2`, every
`U ∈ U_{3^n}(ℤ[1/3, ω_k])` can be represented by an `n`-qutrit circuit over `G_k` using at most
`k + 1` fresh ancillae. -/
theorem prop_exactsynthstep {n k : ℕ} (hk : 2 ≤ k)
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} (hU : MemUnitaryCyclotomic (3 ^ n) k U) :
    RepresentsFresh (cliffordCyclotomicGateSet k) n (k + 1) U := by
  obtain ⟨_, hstep⟩ := prop_exactsynthstep_bound
  obtain ⟨D, hDo, hDr, _, _⟩ := hstep n k hk U hU
  exact representsFresh_iff.mpr ⟨D, hDo, hDr⟩

/-- Theorem 5.2 (`thm:characterization`, `main.tex:1026`), ancilla sufficiency: for `k ≥ 1`, every
`U ∈ U_{3^n}(ℤ[1/3, ω_k])` can be represented by an `n`-qutrit circuit over `G_k` using at most
`k + 1` fresh ancillae. -/
theorem thm_characterization_ancillae {n k : ℕ} (hk : 1 ≤ k)
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} (hU : MemUnitaryCyclotomic (3 ^ n) k U) :
    RepresentsFresh (cliffordCyclotomicGateSet k) n (k + 1) U := by
  by_cases h1 : k = 1
  · subst h1; exact prop_exactsynthbase hU
  · exact prop_exactsynthstep (by omega) hU

/-- Theorem 5.2 (`thm:characterization`, `main.tex:1026`): for `k ≥ 1` and any `3^n × 3^n` unitary
matrix `U`, `U` can be represented by an `n`-qutrit circuit over `G_k` (with fresh ancillae) if and
only if `U ∈ U_{3^n}(ℤ[1/3, ω_k])`; moreover, `k + 1` fresh ancillae always suffice. -/
theorem thm_characterization {n k : ℕ} (hk : 1 ≤ k)
    (U : Matrix.unitaryGroup (Fin (3 ^ n)) ℂ) :
    (∃ a : ℕ, RepresentsFresh (cliffordCyclotomicGateSet k) n a (U : Matrix _ _ ℂ)) ↔
      MemUnitaryCyclotomic (3 ^ n) k (U : Matrix _ _ ℂ) :=
  ⟨fun ⟨_, hrep⟩ ↦ memUnitaryCyclotomic_of_representsFresh hk U.2 hrep,
   fun hU ↦ ⟨k + 1, thm_characterization_ancillae hk hU⟩⟩

/-- Theorem 6.2 (`thm:complexitystep`, `main.tex:1080`): there is a universal constant `C` such
that for all `n : ℕ`, `k ≥ 1`, and `U ∈ U_{3^n}(ℤ[1/3, ω_k])`, the synthesis algorithm of Theorem
5.2 represents `U` as an `(n + (k + 1))`-qutrit circuit over `G_k` with `k + 1` fresh ancillae and
at most `C * (n + k) * 2^{3^{n + k - 1}} * lde(U)` gates whenever `1 ≤ lde(U)` (and
`C * (n + k) * 2^{3^{n + k - 1}} * (lde(U) + 1)` gates for all `lde(U) ∈ ℕ`). -/
theorem thm_complexitystep :
    ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ k →
      ∀ (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ),
        MemUnitaryCyclotomic (3 ^ n) k U →
          ∃ circ : QutritCircuit (n + (k + 1)),
            QutritCircuit.IsOver (cliffordCyclotomicGateSet k) circ ∧
            CircuitRepresentsFresh circ U ∧
            circ.length ≤ C * (n + k) * 2 ^ (3 ^ (n + k - 1)) * (matLde k U + 1) ∧
            (1 ≤ matLde k U →
              circ.length ≤ C * (n + k) * 2 ^ (3 ^ (n + k - 1)) * matLde k U) := by
  obtain ⟨C_base, hbase⟩ := prop_exactsynthbase_bound
  obtain ⟨C_step, hstep⟩ := prop_exactsynthstep_bound
  refine ⟨max C_base C_step, fun n k hk U hU ↦ ?_⟩
  by_cases h1 : k = 1
  · subst h1
    obtain ⟨circ, hco, hcr, hcl1, hcl2⟩ := hbase n U hU
    refine ⟨circ, hco, hcr, ?_, ?_⟩
    · have hle : C_base ≤ max C_base C_step := le_max_left _ _
      simpa only [Nat.add_sub_cancel] using
        le_trans hcl1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ hle)))
    · intro hlde1
      have hle : C_base ≤ max C_base C_step := le_max_left _ _
      simpa only [Nat.add_sub_cancel] using
        le_trans (hcl2 hlde1) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ hle)))
  · obtain ⟨circ, hco, hcr, hcl1, hcl2⟩ := hstep n k (by omega) U hU
    refine ⟨circ, hco, hcr, ?_, ?_⟩
    · have hle : C_step ≤ max C_base C_step := le_max_right _ _
      exact le_trans hcl1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hle)))
    · intro hlde1
      have hle : C_step ≤ max C_base C_step := le_max_right _ _
      exact le_trans (hcl2 hlde1) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hle)))

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate 1-qutrit unitary witness `H · T_2 ∈ U_3(ℤ[1/3, ω_2])`: genuinely non-identity,
non-diagonal, with `lde_2(H · T_2) ≥ 1`. -/
noncomputable def witnessUnitaryHT2 : Matrix.unitaryGroup (Fin (3 ^ 1)) ℂ :=
  ⟨ofTritMatrix ((gateH * gateT 2 : QutritGate 1) :
      Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ),
    ofTritMatrix_mem_unitaryGroup (gateH * gateT 2 : QutritGate 1).2⟩

/-- Non-vacuity witness for `thm_characterization` and `thm_complexitystep` at `n = 1, k = 2`:
`H · T_2` belongs to `U_3(ℤ[1/3, ω_2])`, is not the identity, has `1 ≤ matLde 2`, and is
represented over `G_2` using `3` fresh ancillae. -/
theorem witness_main_theorems :
    MemUnitaryCyclotomic (3 ^ 1) 2 (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) ∧
    (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) ≠ 1 ∧
    1 ≤ matLde 2 (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) ∧
    RepresentsFresh (cliffordCyclotomicGateSet 2) 1 3
      (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) := by
  have hmem : MemUnitaryCyclotomic (3 ^ 1) 2
      (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) := by
    rw [memUnitaryCyclotomic_iff_and]
    refine ⟨witnessUnitaryHT2.2, fun i j ↦ ?_⟩
    dsimp only [witnessUnitaryHT2]
    rw [ofTritMatrix_apply, MulMemClass.coe_mul, Matrix.mul_apply]
    refine sum_mem fun z _ ↦ mul_mem ?_ ?_
    · exact cliffordCyclotomicGateSet_mem_localizedCyclotomic (by decide : 1 ≤ 2)
        ⟨1, gateH⟩ (by simp [mem_cliffordCyclotomicGateSet_iff]) _ _
    · exact cliffordCyclotomicGateSet_mem_localizedCyclotomic (by decide : 1 ≤ 2)
        ⟨1, gateT 2⟩ (by simp [mem_cliffordCyclotomicGateSet_iff]) _ _
  have hentry : (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ)
      ⟨1, by decide⟩ ⟨0, by decide⟩ = -omega 1 ^ 2 / lam := by
    dsimp only [witnessUnitaryHT2]
    rw [ofTritMatrix_apply, MulMemClass.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single ((tritEquiv 1).symm ⟨0, by decide⟩)]
    · have h0 : (tritEquiv 1).symm (⟨0, by decide⟩ : Fin (3 ^ 1)) = fun _ ↦ 0 := by
        apply (tritEquiv 1).injective
        rw [Equiv.apply_symm_apply]; exact Fin.ext (tritEquiv_zero_vec 1).symm
      rw [h0, gateT_apply, ite_of_true' rfl, show (0 : ZMod 3).val = 0 from rfl,
        pow_zero, mul_one]
      change toTritMatrix matHadamard ((tritEquiv 1).symm ⟨1, by decide⟩) (fun _ ↦ 0) = _
      rw [toTritMatrix_apply (n := 1) matHadamard, Equiv.apply_symm_apply,
        show tritEquiv 1 (fun _ ↦ 0) = ⟨0, by decide⟩ from Fin.ext (tritEquiv_zero_vec 1)]
      simp [matHadamard_apply]
    · intro z _ hz
      rw [gateT_apply, ite_of_false' hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne1 : (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) ≠ 1 := by
    intro h
    have h0 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    rw [hentry, Matrix.one_apply_ne (by decide)] at h0
    have hnum : -omega 1 ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (omega_ne_zero 1))
    exact hnum (div_eq_zero_iff.mp h0 |>.resolve_right lam_ne_zero)
  have hlde1 : 1 ≤ matLde 2 (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) := by
    by_contra h0
    have hzero : matLde 2 (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ) = 0 := by omega
    have hmem_int :
        (witnessUnitaryHT2 : Matrix (Fin (3 ^ 1)) (Fin (3 ^ 1)) ℂ)
          ⟨1, by decide⟩ ⟨0, by decide⟩ ∈ cyclotomicInt 2 := by
      have hden := isDenomExp_iff_mul_mem.mp <|
        (isMatDenomExp_iff.mp <| isMatDenomExp_matLde (by decide : 1 ≤ 2)
          (memUnitaryCyclotomic_iff_and.mp hmem).2) ⟨1, by decide⟩ ⟨0, by decide⟩
      rw [hzero, pow_zero, one_mul] at hden
      exact hden
    rw [hentry] at hmem_int
    have hω1 : omega 1 ∈ cyclotomicInt 2 := by
      rw [← omega_pow_three (by decide : 2 ≤ 2)]
      exact pow_mem (omega_mem_cyclotomicInt 2) 3
    have hinv_mem : (1 / lam : ℂ) ∈ cyclotomicInt 2 := by
      have h' := mul_mem (neg_mem hω1) hmem_int
      have heq : -omega 1 * (-omega 1 ^ 2 / lam) = 1 / lam := by
        have h3 := omega_one_pow_three
        field_simp [lam_ne_zero]; linear_combination h3
      rwa [heq] at h'
    have hthird : (1 / 3 : ℂ) ∈ cyclotomicInt 2 := by
      have h := mul_mem (neg_mem hω1) (mul_mem hinv_mem hinv_mem)
      have heq : -omega 1 * (1 / lam * (1 / lam)) = 1 / 3 := by
        have hl2 := lam_sq
        field_simp [lam_ne_zero]
        linear_combination -hl2
      rwa [heq] at h
    obtain ⟨⟨a, b, c⟩, hsum, _⟩ := existsUnique_decomp_cyclotomicInt_succ (k := 2) le_rfl hthird
    have h3c_mem : ∀ x : ℂ, x ∈ cyclotomicInt 1 → (3 : ℂ) * x ∈ cyclotomicInt 1 := fun x hx ↦
      mul_mem (by rw [show (3 : ℂ) = (3 : ℕ) by norm_num]; exact natCast_mem _ 3) hx
    have h3a : (3 : ℂ) * a.1 - 1 ∈ cyclotomicInt 1 := sub_mem (h3c_mem a.1 a.2) (one_mem _)
    have h3b : (3 : ℂ) * b.1 ∈ cyclotomicInt 1 := h3c_mem b.1 b.2
    have h3c : (3 : ℂ) * c.1 ∈ cyclotomicInt 1 := h3c_mem c.1 c.2
    have h3eq : ((3 : ℂ) * a.1 - 1) + ((3 : ℂ) * b.1) * omega 2 +
        ((3 : ℂ) * c.1) * omega 2 ^ 2 = 0 := by
      have := congrArg (3 * ·) hsum
      dsimp only at this
      linear_combination -this
    have ha_eq : (3 : ℂ) * a.1 - 1 = 0 :=
      (linear_indep_cyclotomicInt (k := 2) le_rfl h3a h3b h3c h3eq).1
    obtain ⟨m_z, n_z, ha_decomp⟩ := mem_cyclotomicInt_one_iff.mp a.2
    have hzero_1 : (0 : ℂ) ∈ cyclotomicInt 1 := zero_mem _
    obtain ⟨p0, _, huniq1⟩ := existsUnique_decomp_cyclotomicInt_one hzero_1
    have hlin : (0 : ℂ) = ((3 * m_z - 1 : ℤ) : ℂ) + ((3 * n_z : ℤ) : ℂ) * omega 1 := by
      rw [ha_decomp] at ha_eq
      push_cast; linear_combination -ha_eq
    have hp_eq : (3 * m_z - 1, 3 * n_z) = (0, 0) :=
      (huniq1 (3 * m_z - 1, 3 * n_z) hlin).trans (huniq1 (0, 0) (by simp)).symm
    have hmz : 3 * m_z - 1 = 0 := congrArg Prod.fst hp_eq
    omega
  exact ⟨hmem, hne1, hlde1, thm_characterization_ancillae (by decide : 1 ≤ 2) hmem⟩

end

end Papers.arxiv_2405_08136
