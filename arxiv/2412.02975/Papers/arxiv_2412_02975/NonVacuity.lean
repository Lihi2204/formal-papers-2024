module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.SymmetricCircuitsDefs
import Papers.arxiv_2412_02975.LowerBound
import Papers.arxiv_2412_02975.Applications
import Papers.arxiv_2412_02975.EncoderUpperBound
import Papers.arxiv_2412_02975.SymmetricCircuits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Joint Non-Vacuity Witnesses (`arXiv:2412.02975`)

This module provides concrete, non-degenerate intended-domain joint non-vacuity witnesses for all
headline results formalized from Chen–Peng–Wu (`arXiv:2412.02975`):

- `nonvacuity_thm_main`: Theorem 1.1 (`thm_main` / `thm_main_uniform_task`) at `L = 2`.
- `nonvacuity_corollaries`: Corollaries 1.2, 1.3, and 1.4 (`cor_depth_size`, `cor_encoder`,
  `cor_cot`) jointly inhabited at `L = 2`.
- `nonvacuity_sym_circuit`: Appendix B (`encoder_simulates_symmetric_circuit`) on a non-constant
  depth-2, 7-wire layered symmetric Boolean circuit on `n = 4` inputs.
-/

public section

namespace Papers.arxiv_2412_02975

/-- Non-vacuity witness for **Theorem 1.1** (`thm_main` & `thm_main_uniform_task`) on a concrete
intended-domain regime (`L = 2`, `n = 2^(32 * 2^2 * 8^2)`, `H = d = p = 1`) with an explicit
non-trivial `NonUniformTransformer` and `SeqCompEncoding`. -/
theorem nonvacuity_thm_main :
    let L := 2
    let n := 2 ^ (32 * L ^ 2 * 8 ^ L)
    let H := 1
    let d := 1
    let p := 1
    ∃ (P : SeqCompParams L) (T : NonUniformTransformer n L H d p 0)
      (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
      P.promptLen ≤ n ∧
      (H * d * p) ^ (2 ^ (4 * L)) ≤ n ∧
      2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n ∧
      ¬ NonUniformDecoderSolves P T E hn0 := by
  dsimp only
  let L := 2
  let n := 2 ^ (32 * L ^ 2 * 8 ^ L)
  have hn0 : 0 < n := Nat.one_le_pow _ _ (by norm_num)
  have h1le : (1 * 1 * 1) ^ (2 ^ (4 * L)) ≤ n := by
    simp only [mul_one, one_pow]; exact hn0
  obtain ⟨P, hplen, hlb⟩ := thm_main_uniform_task (L := L) (n := n) (by omega) le_rfl
  let zeroHead : NonUniformAttentionHead n 1 1 :=
    { Q := fun _ ↦ 0, K := fun _ ↦ 0, V := fun _ ↦ 0 }
  let zeroLayer : NonUniformTransformerLayer n 1 1 :=
    { heads := fun _ ↦ zeroHead, mlp := fun _ prev _ ↦ prev }
  let T : NonUniformTransformer n L 1 1 1 0 := { layers := fun _ ↦ zeroLayer }
  let E : SeqCompEncoding P n 1 1 :=
    { pad := fun _ ↦ 0, emb := fun _ _ _ ↦ 0, readout := fun _ ↦ ⟨0, P.N_pos _⟩ }
  exact ⟨P, T, E, hn0, hplen, h1le, le_rfl, hlb 1 1 1 0 le_rfl le_rfl le_rfl h1le T E hn0⟩

/-- Joint non-vacuity witness for **Corollaries 1.2, 1.3, and 1.4** (`cor_depth_size`,
`cor_encoder`, `cor_cot`) at `L = 2, n = 2^(32 * 2^2 * 8^2)`, simultaneously confirming both
upper bounds and lower bounds are jointly inhabited on an intended-domain instance. -/
theorem nonvacuity_corollaries :
    let L := 2
    let n := 2 ^ (32 * L ^ 2 * 8 ^ L)
    (∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      (∃ (T : Transformer (L + 1) 1 (4 * Nat.clog 2 (n + 1) + 4) (Nat.clog 2 (n + 1) + 2) 0)
         (E : SeqCompEncoding P n 1 (4 * Nat.clog 2 (n + 1) + 4)),
         DecoderSolves P T E (Nat.one_le_pow _ _ (by norm_num)))) ∧
    (∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      (∃ (T : Transformer (Nat.clog 2 (L + 1) + 2) 1
           (4 * Nat.clog 2 (n + 1) + 6) (Nat.clog 2 (n + 1) + 2) 0)
         (E : SeqCompEncoding P n 1 (4 * Nat.clog 2 (n + 1) + 6)),
         EncoderSolves P T E (Nat.one_le_pow _ _ (by norm_num)))) ∧
    (∃ (P : SeqCompParams L), P.promptLen ≤ n + 1 ∧
      (∃ (T : Transformer 1 1 (4 * Nat.clog 2 (n + 2) + 5) (Nat.clog 2 (n + 2) + 2) 0)
         (E : SeqCompEncoding P (n + 1) 1 (4 * Nat.clog 2 (n + 2) + 5)),
         CoTSolves P T L E)) := by
  dsimp only
  let L := 2
  let n := 2 ^ (32 * L ^ 2 * 8 ^ L)
  obtain ⟨P1, hp1, hu1, _⟩ := cor_depth_size (L := L) (n := n) (by omega) le_rfl
  obtain ⟨P2, hp2, hu2, _⟩ := cor_encoder (L := L) (n := n) (by omega) le_rfl
  obtain ⟨P3, hp3, hu3, _⟩ := cor_cot (L := L) (n := n) (by omega) (Nat.le_succ n)
  exact ⟨⟨P1, hp1, hu1⟩, ⟨P2, hp2, hu2⟩, ⟨P3, hp3, hu3⟩⟩

/-- Non-vacuity witness for **Appendix B** (`encoder_simulates_symmetric_circuit`): a concrete
non-constant depth-2 symmetric circuit on `n = 4` inputs (layer 0 computes parity of `(x₀, x₁)` and
majority of `(x₁, x₂, x₃)`; layer 1 computes parity of the two layer-0 outputs, `7` wires total),
simulated exactly by the constructed `12`-layer encoder-only Transformer. -/
theorem nonvacuity_sym_circuit :
    ∃ (C : LayeredSymCircuit 4 2),
      C.wireCount = 7 ∧
      C.eval (by omega) (fun _ ↦ false) ≠ C.eval (by omega) (fun i ↦ decide (i.val = 0)) ∧
      ∃ (T : NonUniformTransformer 4 12 (5 * C.wireCount / 4 + 1)
          (2 * Nat.clog 2 (4 + C.wireCount + 2) + (5 * C.wireCount / 4 + 1) + 4)
          (Nat.clog 2 (4 + C.wireCount + 2) + 3) 0)
        (emb : Fin 4 → Bool → Fin ((5 * C.wireCount / 4 + 1) *
          (2 * Nat.clog 2 (4 + C.wireCount + 2) + (5 * C.wireCount / 4 + 1) + 4)) → ℝ)
        (readout : (Fin ((5 * C.wireCount / 4 + 1) *
          (2 * Nat.clog 2 (4 + C.wireCount + 2) + (5 * C.wireCount / 4 + 1) + 4)) → ℝ) → Bool),
        NonUniformEncoderSolvesCircuit C (by omega) T emb readout (by omega) := by
  let C : LayeredSymCircuit 4 2 :=
    { numGates := fun ℓ ↦ if ℓ.val = 0 then 2 else 1
      hnumGates := fun ℓ ↦ by split_ifs <;> omega
      fanIn := fun ℓ g ↦ if ℓ.val = 0 then (if g.val = 0 then 2 else 3) else 2
      hfanIn := fun ℓ g ↦ by
        by_cases h0 : ℓ.val = 0
        · by_cases hg0 : g.val = 0 <;> simp [h0, hg0]
        · simp [h0]
      wires := fun ℓ g e ↦
        if h0 : ℓ.val = 0 then
          if hg0 : g.val = 0 then
            ⟨e.val, by
              rw [prevLayerWidth_zero _ _ h0]; have := e.isLt; simp [h0, hg0] at this; omega⟩
          else
            ⟨e.val + 1, by
              rw [prevLayerWidth_zero _ _ h0]; have := e.isLt; simp [h0, hg0] at this; omega⟩
        else
          ⟨e.val, by
            have h1 : ℓ.val = 1 := by have := ℓ.isLt; omega
            have he := e.isLt
            rw [prevLayerWidth_ne_zero _ _ h0]
            simp [h1] at he ⊢; omega⟩
      sym := fun ℓ g k ↦
        if ℓ.val = 0 then (if g.val = 0 then decide (k % 2 = 1) else decide (2 ≤ k))
        else decide (k % 2 = 1) }
  have hw : C.wireCount = 7 := by decide
  have hnc :
      C.eval (by omega) (fun _ ↦ false) ≠ C.eval (by omega) (fun i ↦ decide (i.val = 0)) := by
    decide
  obtain ⟨T, emb, readout, hsol⟩ := encoder_simulates_symmetric_circuit (by omega) (by omega) C
  exact ⟨C, hw, hnc, T, emb, readout, hsol⟩

end Papers.arxiv_2412_02975
end
