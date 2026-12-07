module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2407_10056.CircuitComplexity
public import Papers.arxiv_2407_10056.Defs
import Mathlib.Tactic.Ring

/-!
# Composite Multi-Split Quantum Circuits and Table 1 Resource Counts

This module constructs the full composite `Cslib.Quantum.Circuit` objects for:

* `simonAlgorithmCircuit` (Section 2.2, `main.tex:152-160`): repeating `simonCircuit F`
  `c * n` times on `n + m` qubits;
* `findImpoDiffCircuit` (Section 3.2–3.3, `main.tex:318-398`): running `findStructCircuit`
  `c(m + 2n)` times on `E^{(r₁)}` and `(E^{(r₂)})⁻¹` across all `r - 1` splits on `m + 3n` qubits;
* `findImpoDiff2Circuit` (Section 4.1–4.2, `main.tex:458-545`): running `findStructCircuit`
  `c(1 + n + m)` times on `E^{(r₁)}[i]` and `(E^{(r₂)})⁻¹[i]` across all `r - 1` splits and
  `n` bit positions on `m + n + 2` qubits.

Every Section 2.2, Section 3.3, Section 4.2, and Table 1 Hadamard count, elementary CNOT count,
oracle call count, and oracle gate cost identity is then proved directly on these concrete
composite `Circuit` objects.
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Quantum

/-- Repeat a `W`-qubit quantum circuit `k` times sequentially (`C ++ ⋯ ++ C`). -/
noncomputable def repeatCircuit {W : ℕ} : ℕ → Circuit W → Circuit W
  | 0, _ => []
  | k + 1, C => C ++ repeatCircuit k C

@[simp]
theorem repeatCircuit_zero {W : ℕ} (C : Circuit W) : repeatCircuit 0 C = [] := by rfl

@[simp]
theorem repeatCircuit_succ {W : ℕ} (k : ℕ) (C : Circuit W) :
    repeatCircuit (k + 1) C = C ++ repeatCircuit k C := by rfl

/-- Composite `(n + m)`-qubit quantum circuit repeating Simon's subroutine `c * n` times
(`main.tex:152-160`). -/
noncomputable def simonAlgorithmCircuit {n m : ℕ} (F : BitString n → BitString m)
    (c : ℕ) : Circuit (n + m) :=
  repeatCircuit (c * n) (simonCircuit F)

theorem simonAlgorithmCircuit_def {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    simonAlgorithmCircuit F c = repeatCircuit (c * n) (simonCircuit F) := by rfl

/-- Composite `(m + 3n)`-qubit quantum circuit for a single split `r₁ = splitIndex j` of
Algorithm `FindImpoDiff` (`main.tex:320-329`, `main.tex:371-398`). -/
noncomputable def findImpoDiffSplitCircuit {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) : Circuit ((m + n) + n + n) :=
  repeatCircuit (c * (m + 2 * n))
    (findStructCircuit (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j)))) ++
  repeatCircuit (c * (m + 2 * n))
    (findStructCircuit (keyedPermInvAsFun (E.suffixPerm (splitIndex j))))

theorem findImpoDiffSplitCircuit_def {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) :
    findImpoDiffSplitCircuit E c j =
      repeatCircuit (c * (m + 2 * n))
        (findStructCircuit (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j)))) ++
      repeatCircuit (c * (m + 2 * n))
        (findStructCircuit (keyedPermInvAsFun (E.suffixPerm (splitIndex j)))) := by rfl

/-- Composite `(m + 3n)`-qubit multi-split quantum circuit for all `r - 1` splits of
Algorithm `FindImpoDiff` (`main.tex:318-344`, `main.tex:371-398`). -/
noncomputable def findImpoDiffCircuit {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) : Circuit ((m + n) + n + n) :=
  (List.finRange (r - 1)).flatMap (findImpoDiffSplitCircuit E c)

theorem findImpoDiffCircuit_def {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    findImpoDiffCircuit E c =
      (List.finRange (r - 1)).flatMap (findImpoDiffSplitCircuit E c) := by rfl

/-- Composite `(m + n + 2)`-qubit quantum circuit for a single `(r₁, i)` iteration of Algorithm
`FindImpoDiff2` (`main.tex:461-478`, `main.tex:518-545`). -/
noncomputable def findImpoDiff2IterCircuit {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) (i : Fin n) : Circuit ((m + n) + 1 + 1) :=
  repeatCircuit (c * (1 + n + m))
    (findStructCircuit (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i)) ++
  repeatCircuit (c * (1 + n + m))
    (findStructCircuit (componentInvFun (E.suffixPerm (splitIndex j)) i))

theorem findImpoDiff2IterCircuit_def {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) (i : Fin n) :
    findImpoDiff2IterCircuit E c j i =
      repeatCircuit (c * (1 + n + m))
        (findStructCircuit (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i)) ++
      repeatCircuit (c * (1 + n + m))
        (findStructCircuit (componentInvFun (E.suffixPerm (splitIndex j)) i)) := by rfl

/-- Composite `(m + n + 2)`-qubit quantum circuit for all `i : Fin n` at split `j` of
Algorithm `FindImpoDiff2`. -/
noncomputable def findImpoDiff2SplitCircuit {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) : Circuit ((m + n) + 1 + 1) :=
  (List.finRange n).flatMap (findImpoDiff2IterCircuit E c j)

theorem findImpoDiff2SplitCircuit_def {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) :
    findImpoDiff2SplitCircuit E c j =
      (List.finRange n).flatMap (findImpoDiff2IterCircuit E c j) := by rfl

/-- Composite `(m + n + 2)`-qubit multi-split quantum circuit for the full quantum phase of
Algorithm `FindImpoDiff2` (`main.tex:458-487`, `main.tex:518-545`). -/
noncomputable def findImpoDiff2Circuit {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) : Circuit ((m + n) + 1 + 1) :=
  (List.finRange (r - 1)).flatMap (findImpoDiff2SplitCircuit E c)

theorem findImpoDiff2Circuit_def {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    findImpoDiff2Circuit E c =
      (List.finRange (r - 1)).flatMap (findImpoDiff2SplitCircuit E c) := by rfl

private theorem sum_map_finRange (N : ℕ) (g : Fin N → ℕ) :
    ((List.finRange N).map g).sum = ∑ j : Fin N, g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    congr 1
    rw [List.map_map]
    exact ih (fun j => g j.succ)

private theorem additive_repeat {W : ℕ} (f : Circuit W → ℕ)
    (hf0 : f [] = 0) (hfapp : ∀ C₁ C₂, f (C₁ ++ C₂) = f C₁ + f C₂) :
    ∀ (k : ℕ) (C : Circuit W), f (repeatCircuit k C) = k * f C
  | 0, _ => by simp [hf0]
  | k + 1, C => by
    rw [repeatCircuit_succ, hfapp, additive_repeat f hf0 hfapp k C, Nat.succ_mul, Nat.add_comm]

private theorem additive_flatMap_finRange {W N : ℕ} (f : Circuit W → ℕ)
    (hf0 : f [] = 0) (hfapp : ∀ C₁ C₂, f (C₁ ++ C₂) = f C₁ + f C₂)
    (g : Fin N → Circuit W) :
    f ((List.finRange N).flatMap g) = ∑ j : Fin N, f (g j) := by
  rw [← sum_map_finRange]
  induction List.finRange N with
  | nil => simp [hf0]
  | cons a l ih => simp only [List.flatMap_cons, hfapp, List.map_cons, List.sum_cons, ih]

/-- **Section 2.2 (`main.tex:160`)**: repeating Simon's subroutine `c * n` times uses `2cn²`
Hadamard gates (`O(n²)` when `c` is constant). -/
theorem simonAlgorithmCircuit_hadamard_count {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    countHadamard (simonAlgorithmCircuit F c) = 2 * c * n ^ 2 := by
  rw [simonAlgorithmCircuit_def,
    additive_repeat countHadamard countHadamard_nil countHadamard_append,
    simonCircuit_hadamard_count]
  ring

/-- **Section 2.2 (`main.tex:160`)**: repeating Simon's subroutine `c * n` times makes `cn`
oracle queries to `U_F`. -/
theorem simonAlgorithmCircuit_oracle_count {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    countOracle (simonOracleGate F) (simonAlgorithmCircuit F c) = c * n := by
  rw [simonAlgorithmCircuit_def,
    additive_repeat (countOracle (simonOracleGate F)) (countOracle_nil _) (countOracle_append _),
    simonCircuit_oracle_count, Nat.mul_one]

/-- **Section 3.3 (`main.tex:374-376`) & Table 1 (`main.tex:561`)**: total Hadamard gates in
the composite multi-split circuit `findImpoDiffCircuit E c`, with `τ = c * (r - 1)`. -/
theorem findImpoDiffCircuit_hadamard_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    countHadamard (findImpoDiffCircuit E c) =
      4 * (c * (r - 1)) * (m ^ 2 + 4 * n ^ 2 + 4 * m * n) := by
  rw [findImpoDiffCircuit_def,
    additive_flatMap_finRange countHadamard countHadamard_nil countHadamard_append]
  simp only [findImpoDiffSplitCircuit_def, countHadamard_append,
    additive_repeat countHadamard countHadamard_nil countHadamard_append,
    findStructCircuit_hadamard_count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:382-384`) & Table 1 (`main.tex:561`)**: total elementary CNOT gates
in the composite multi-split circuit `findImpoDiffCircuit E c`, with `τ = c * (r - 1)`. -/
theorem findImpoDiffCircuit_cnot_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    countCircuitElementaryCnot (m + n) n (findImpoDiffCircuit E c) =
      2 * (c * (r - 1)) * (2 * n ^ 2 + n * m) := by
  rw [findImpoDiffCircuit_def,
    additive_flatMap_finRange (countCircuitElementaryCnot (m + n) n)
      (countCircuitElementaryCnot_nil _ _) (countCircuitElementaryCnot_append _ _)]
  simp only [findImpoDiffSplitCircuit_def, countCircuitElementaryCnot_append,
    additive_repeat (countCircuitElementaryCnot (m + n) n)
      (countCircuitElementaryCnot_nil _ _) (countCircuitElementaryCnot_append _ _),
    countCircuitElementaryCnot_findStructCircuit, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:390-393`) & Table 1 (`main.tex:561`)**: total oracle gate cost on
the composite multi-split circuit `findImpoDiffCircuit E c` when
`|U_{E⁽ʳ¹⁾}| + |U_{(E⁽ʳ²⁾)⁻¹}| = |U_{E⁽ʳ⁾}|` at each split. -/
theorem findImpoDiffCircuit_oracle_cost {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c uFull : ℕ) (uCost : (BitString (m + n) → BitString n) → ℕ)
    (hsum : ∀ j : Fin (r - 1),
      uCost (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))) +
        uCost (keyedPermInvAsFun (E.suffixPerm (splitIndex j))) = uFull) :
    circuitOracleCost uCost (findImpoDiffCircuit E c) = (c * (r - 1)) * (m + 2 * n) * uFull := by
  rw [findImpoDiffCircuit_def,
    additive_flatMap_finRange (circuitOracleCost uCost)
      (circuitOracleCost_nil uCost) (circuitOracleCost_append uCost)]
  simp only [findImpoDiffSplitCircuit_def, circuitOracleCost_append,
    additive_repeat (circuitOracleCost uCost)
      (circuitOracleCost_nil uCost) (circuitOracleCost_append uCost),
    circuitOracleCost_findStructCircuit, ← mul_add, hsum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:387-396`)**: total oracle calls in the composite multi-split circuit
`findImpoDiffCircuit E c`. -/
theorem findImpoDiffCircuit_oracle_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    circuitOracleCost (fun _ => 1) (findImpoDiffCircuit E c) =
      2 * (c * (r - 1)) * (m + 2 * n) := by
  rw [findImpoDiffCircuit_oracle_cost E c 2 (fun _ => 1) (fun _ => rfl)]
  ring

/-- **Section 4.2 (`main.tex:521-523`) & Table 1 (`main.tex:562`)**: total Hadamard gates in
the composite multi-split circuit `findImpoDiff2Circuit E c`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff2Circuit_hadamard_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    countHadamard (findImpoDiff2Circuit E c) =
      4 * (c * (r - 1)) * n * (n + m + 1) ^ 2 := by
  rw [findImpoDiff2Circuit_def,
    additive_flatMap_finRange countHadamard countHadamard_nil countHadamard_append]
  simp only [findImpoDiff2SplitCircuit_def,
    additive_flatMap_finRange countHadamard countHadamard_nil countHadamard_append,
    findImpoDiff2IterCircuit_def, countHadamard_append,
    additive_repeat countHadamard countHadamard_nil countHadamard_append,
    findStructCircuit_hadamard_count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:529-530`) & Table 1 (`main.tex:562`)**: total elementary CNOT gates
in the composite multi-split circuit `findImpoDiff2Circuit E c`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff2Circuit_cnot_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    countCircuitElementaryCnot (m + n) 1 (findImpoDiff2Circuit E c) =
      2 * (c * (r - 1)) * (n ^ 2 + n * m + n) := by
  rw [findImpoDiff2Circuit_def,
    additive_flatMap_finRange (countCircuitElementaryCnot (m + n) 1)
      (countCircuitElementaryCnot_nil _ _) (countCircuitElementaryCnot_append _ _)]
  simp only [findImpoDiff2SplitCircuit_def,
    additive_flatMap_finRange (countCircuitElementaryCnot (m + n) 1)
      (countCircuitElementaryCnot_nil _ _) (countCircuitElementaryCnot_append _ _),
    findImpoDiff2IterCircuit_def, countCircuitElementaryCnot_append,
    additive_repeat (countCircuitElementaryCnot (m + n) 1)
      (countCircuitElementaryCnot_nil _ _) (countCircuitElementaryCnot_append _ _),
    countCircuitElementaryCnot_findStructCircuit, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:536-539`) & Table 1 (`main.tex:562`)**: total oracle gate cost on
the composite multi-split circuit `findImpoDiff2Circuit E c` when component costs sum to the
split cipher costs and `|U_{E⁽ʳ¹⁾}| + |U_{E⁽ʳ²⁾}| = |U_{E⁽ʳ⁾}|`. -/
theorem findImpoDiff2Circuit_oracle_cost {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c uFull : ℕ) (uCost : (BitString (m + n) → BitString 1) → ℕ)
    (hsum : ∀ j : Fin (r - 1),
      (∑ i : Fin n,
        uCost (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i)) +
        (∑ i : Fin n,
          uCost (componentInvFun (E.suffixPerm (splitIndex j)) i)) = uFull) :
    circuitOracleCost uCost (findImpoDiff2Circuit E c) =
      (c * (r - 1)) * (1 + n + m) * uFull := by
  rw [findImpoDiff2Circuit_def,
    additive_flatMap_finRange (circuitOracleCost uCost)
      (circuitOracleCost_nil uCost) (circuitOracleCost_append uCost)]
  simp only [findImpoDiff2SplitCircuit_def,
    additive_flatMap_finRange (circuitOracleCost uCost)
      (circuitOracleCost_nil uCost) (circuitOracleCost_append uCost),
    findImpoDiff2IterCircuit_def, circuitOracleCost_append,
    additive_repeat (circuitOracleCost uCost)
      (circuitOracleCost_nil uCost) (circuitOracleCost_append uCost),
    circuitOracleCost_findStructCircuit]
  have hinner : ∀ j : Fin (r - 1),
      ∑ i : Fin n, (c * (1 + n + m) * uCost (componentFun
          (E.prefixPerm (splitIndex j) (splitIndex_le j)) i) +
        c * (1 + n + m) * uCost (componentInvFun (E.suffixPerm (splitIndex j)) i)) =
        c * (1 + n + m) * uFull := by
    intro j; rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_add, hsum j]
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:533-541`)**: total oracle calls in the composite multi-split circuit
`findImpoDiff2Circuit E c`. -/
theorem findImpoDiff2Circuit_oracle_count {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    circuitOracleCost (fun _ => 1) (findImpoDiff2Circuit E c) =
      2 * (c * (r - 1)) * n * (1 + n + m) := by
  rw [findImpoDiff2Circuit_oracle_cost E c (2 * n) (fun _ => 1)
    (fun _ => by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring)]
  ring

end Papers.arxiv_2407_10056
