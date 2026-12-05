module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.QuantumGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Reusable Quantum Circuit Gadgets

This module provides explicit polynomial-time uniform circuit gadgets over `QGateCode` together
with their exact basis-state evaluation semantics:

## Main definitions

* `Papers.arxiv_2404_13699.hadamardLayer`: uniform superposition layer on `[o, o + p)`.
* `Papers.arxiv_2404_13699.copyLayer`: bitwise CNOT XOR layer.
* `Papers.arxiv_2404_13699.swapLayer`: bitwise 3-CNOT SWAP layer.
* `Papers.arxiv_2404_13699.pauliZGate`: `H X H` phase flip on a single qubit.
* `Papers.arxiv_2404_13699.affineHashCircuit`: reversible affine hash `y ^= A k + b` over `F₂`.
* `Papers.arxiv_2404_13699.eqCheckCircuit`: reversible classical equality check on `n` qubits.

## Main results

* `Papers.arxiv_2404_13699.eval_hadamardLayer_ket`, `eval_copyLayer_ket`,
  `eval_swapLayer_ket`, `eval_pauliZGate_ket`, `eval_affineHashCircuit_ket`,
  `eval_eqCheckCircuit_ket`: exact basis-state semantics.
* `Papers.arxiv_2404_13699.computableInPolyTime_hadamardLayer`,
  `computableInPolyTime_copyLayer`, `computableInPolyTime_swapLayer`,
  `computableInPolyTime_affineHashCircuit`: polynomial-time uniformity.
-/

public section

namespace Papers.arxiv_2404_13699

open Cslib.Quantum Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Reusable Circuit Gadgets -/

private theorem blockEmb_apply {N o p : ℕ} (h : o + p ≤ N) (k : Fin p) :
    blockEmb o h k = ⟨o + k.1, by omega⟩ :=
  Fin.ext (by rw [blockEmb_apply_val]; exact Nat.add_comm _ _)

/-- Hadamard layer on wires `[o, o + p)`. -/
def hadamardLayer (o p : ℕ) : List QGateCode :=
  (List.range p).map fun j => QGateCode.hadamard (o + j)

theorem length_hadamardLayer (o p : ℕ) : (hadamardLayer o p).length = p := by
  simp [hadamardLayer]

theorem wellFormed_hadamardLayer {N o p : ℕ} (h : o + p ≤ N) :
    ∀ g ∈ hadamardLayer o p, g.WellFormed N := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hj
  exact QGateCode.wellFormed_hadamard (by omega)

/-- A Hadamard layer on zero qubits `[o, o + p)` prepares the uniform superposition over
`Fin p → Bool`. -/
theorem eval_hadamardLayer_ket {N o p : ℕ} (h : o + p ≤ N) (X : Fin N → Bool)
    (hX : ∀ i : Fin p, X (blockEmb o h i) = false) :
    QGateCode.eval N (hadamardLayer o p) (ket X) =
      ∑ r : Fin p → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p • ket (glue (blockEmb o h) r X) := by
  induction p with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r X = X := by
      funext i; rw [glue_blockEmb_apply]; exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardLayer, hg]
  | succ p ih =>
    have h' : o + p ≤ N := by omega
    have ht : o + p < N := by omega
    rw [hadamardLayer, List.range_succ, List.map_append, QGateCode.eval_append]
    change QGateCode.eval N [QGateCode.hadamard (o + p)]
      (QGateCode.eval N (hadamardLayer o p) (ket X)) = _
    rw [ih h' fun i => by
      rw [show blockEmb o h' i = blockEmb o h (Fin.castSucc i) from Fin.ext (by simp)]
      exact hX _]
    simp only [map_sum, map_smul, QGateCode.eval_hadamard_ket ht]
    have hlast (r : Fin p → Bool) : glue (blockEmb o h') r X ⟨o + p, ht⟩ = false := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp),
        show (⟨o + p, ht⟩ : Fin N) = blockEmb o h (Fin.last p) from Fin.ext (by simp; omega)]
      exact hX _
    have hupd (r : Fin p → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun hne => hi (congrArg Fin.val hne)),
          glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    simp only [hlast, Bool.false_eq_true, ↓reduceIte, one_smul, hupd, smul_add, smul_smul]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool, add_comm, pow_succ]
    rfl

/-- Bitwise CNOT layer XORing `[src, src + p)` into `[dst, dst + p)`. -/
def copyLayer (src dst p : ℕ) : List QGateCode :=
  (List.range p).map fun j => QGateCode.cnot (src + j) (dst + j)

theorem length_copyLayer (src dst p : ℕ) : (copyLayer src dst p).length = p := by
  simp [copyLayer]

theorem wellFormed_copyLayer {N src dst p : ℕ} (hsrc : src + p ≤ N) (hdst : dst + p ≤ N)
    (hdisj : src + p ≤ dst ∨ dst + p ≤ src) :
    ∀ g ∈ copyLayer src dst p, g.WellFormed N := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hj
  exact QGateCode.wellFormed_cnot (by omega) (by omega) (by omega)

/-- Bitwise CNOT layer XORs `[src, src + p)` into `[dst, dst + p)`. -/
theorem eval_copyLayer_ket {N src dst p : ℕ} (hsrc : src + p ≤ N) (hdst : dst + p ≤ N)
    (hdisj : src + p ≤ dst ∨ dst + p ≤ src) (X : Fin N → Bool) :
    QGateCode.eval N (copyLayer src dst p) (ket X) =
      ket (glue (blockEmb dst hdst) (fun i => X (blockEmb dst hdst i) ^^ X (blockEmb src hsrc i))
        X) := by
  induction p with
  | zero =>
    simp only [copyLayer, List.range_zero, List.map_nil, QGateCode.eval_nil]
    congr 1
  | succ p ih =>
    have hsrc' : src + p ≤ N := by omega
    have hdst' : dst + p ≤ N := by omega
    have hdisj' : src + p ≤ dst ∨ dst + p ≤ src := by omega
    rw [copyLayer, List.range_succ, List.map_append, QGateCode.eval_append]
    change QGateCode.eval N [QGateCode.cnot (src + p) (dst + p)]
      (QGateCode.eval N (copyLayer src dst p) (ket X)) = _
    rw [ih hsrc' hdst' hdisj', QGateCode.eval_cnot_ket (by omega) (by omega) (by omega)]
    congr 1; funext i
    by_cases hi : (i : ℕ) = dst + p
    · have hi' : i = ⟨dst + p, by omega⟩ := Fin.ext hi
      rw [hi', Function.update_self, glue_blockEmb_apply, glue_blockEmb_apply, glue_blockEmb_apply]
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [blockEmb_apply]
      congr 2 <;> exact Fin.ext (by dsimp; omega)
    · rw [Function.update_of_ne (fun h => hi (congrArg Fin.val h)),
        glue_blockEmb_apply, glue_blockEmb_apply]
      by_cases hi' : dst ≤ (i : ℕ) ∧ (i : ℕ) < dst + p
      · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
        simp only [blockEmb_apply]
      · rw [dite_eq_right hi', dite_eq_right (by omega)]

/-- Bitwise SWAP layer exchanging disjoint blocks `[a, a + p)` and `[b, b + p)` via 3 CNOTs per
qubit. -/
def swapLayer (a b p : ℕ) : List QGateCode :=
  copyLayer a b p ++ copyLayer b a p ++ copyLayer a b p

theorem length_swapLayer (a b p : ℕ) : (swapLayer a b p).length = 3 * p := by
  simp only [swapLayer, List.length_append, length_copyLayer]
  omega

theorem wellFormed_swapLayer {N a b p : ℕ} (ha : a + p ≤ N) (hb : b + p ≤ N)
    (hdisj : a + p ≤ b ∨ b + p ≤ a) :
    ∀ g ∈ swapLayer a b p, g.WellFormed N := by
  intro g hg
  simp only [swapLayer, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact wellFormed_copyLayer ha hb hdisj g hg
  · exact wellFormed_copyLayer hb ha hdisj.symm g hg
  · exact wellFormed_copyLayer ha hb hdisj g hg

/-- Bitwise SWAP exchanges the contents of disjoint blocks `[a, a + p)` and `[b, b + p)`. -/
theorem eval_swapLayer_ket {N a b p : ℕ} (ha : a + p ≤ N) (hb : b + p ≤ N)
    (hdisj : a + p ≤ b ∨ b + p ≤ a) (X : Fin N → Bool) :
    QGateCode.eval N (swapLayer a b p) (ket X) =
      ket (glue (blockEmb a ha) (fun i => X (blockEmb b hb i))
        (glue (blockEmb b hb) (fun i => X (blockEmb a ha i)) X)) := by
  rw [swapLayer, QGateCode.eval_append, QGateCode.eval_append,
    eval_copyLayer_ket ha hb hdisj, eval_copyLayer_ket hb ha hdisj.symm,
    eval_copyLayer_ket ha hb hdisj]
  congr 1; funext i
  simp only [glue_blockEmb_apply]
  by_cases hia : a ≤ (i : ℕ) ∧ (i : ℕ) < a + p
  · have hib : ¬(b ≤ (i : ℕ) ∧ (i : ℕ) < b + p) := by omega
    rw [dite_eq_right hib, dite_eq_left hia, dite_eq_left hia]
    have hidx : (⟨a + ((i : ℕ) - a), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    have hsub : b + ((i : ℕ) - a) - b = (i : ℕ) - a := by omega
    simp only [blockEmb_apply, hidx, hsub, dite_eq_right hib,
      dite_eq_left (show b ≤ b + ((i : ℕ) - a) ∧ b + ((i : ℕ) - a) < b + p by omega)]
    cases X i <;> cases X ⟨b + ((i : ℕ) - a), by omega⟩ <;> rfl
  · by_cases hib : b ≤ (i : ℕ) ∧ (i : ℕ) < b + p
    · rw [dite_eq_left hib, dite_eq_right hia, dite_eq_left hib]
      have hidx : (⟨b + ((i : ℕ) - b), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      have hsub1 : a + ((i : ℕ) - b) - a = (i : ℕ) - b := by omega
      simp only [blockEmb_apply, hidx, hsub1, dite_eq_right hia, dite_eq_left hib,
        dite_eq_left (show a ≤ a + ((i : ℕ) - b) ∧ a + ((i : ℕ) - b) < a + p by omega),
        dite_eq_right (show ¬(b ≤ a + ((i : ℕ) - b) ∧ a + ((i : ℕ) - b) < b + p) by omega)]
      cases X i <;> cases X ⟨a + ((i : ℕ) - b), by omega⟩ <;> rfl
    · simp only [dite_eq_right hia, dite_eq_right hib]

/-- Pauli-`Z` implemented as `H X H` on qubit `t`. -/
def pauliZGate (t : ℕ) : List QGateCode :=
  [QGateCode.hadamard t, QGateCode.not t, QGateCode.hadamard t]

theorem length_pauliZGate (t : ℕ) : (pauliZGate t).length = 3 := by rfl

theorem wellFormed_pauliZGate {N t : ℕ} (ht : t < N) :
    ∀ g ∈ pauliZGate t, g.WellFormed N := by
  intro g hg
  simp only [pauliZGate, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact QGateCode.wellFormed_hadamard ht
  · exact QGateCode.wellFormed_not ht
  · exact QGateCode.wellFormed_hadamard ht

/-- `pauliZGate t` applies phase `(-1)^{x t}` to basis state `|x⟩`. -/
theorem eval_pauliZGate_ket {N t : ℕ} (ht : t < N) (x : Fin N → Bool) :
    QGateCode.eval N (pauliZGate t) (ket x) =
      (if x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket x := by
  have hlin_smul (gs : List QGateCode) (c : ℂ) (ψ : Qubits N) :
      QGateCode.eval N gs (c • ψ) = c • QGateCode.eval N gs ψ := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_smul, ← QGateCode.eval_eq_unitaryEquiv]
  have hlin_add (gs : List QGateCode) (ψ φ : Qubits N) :
      QGateCode.eval N gs (ψ + φ) = QGateCode.eval N gs ψ + QGateCode.eval N gs φ := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_add, ← QGateCode.eval_eq_unitaryEquiv,
      ← QGateCode.eval_eq_unitaryEquiv]
  have hsplit : pauliZGate t = [QGateCode.hadamard t] ++ [QGateCode.not t] ++
      [QGateCode.hadamard t] := rfl
  rw [hsplit, QGateCode.eval_append, QGateCode.eval_append, QGateCode.eval_hadamard_ket ht x]
  simp only [hlin_smul, hlin_add, QGateCode.eval_not_ket ht, Function.update_self,
    Function.update_idem, Bool.not_false, Bool.not_true, QGateCode.eval_hadamard_ket ht]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases hxt : x ⟨t, ht⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    have hxf : Function.update x ⟨t, ht⟩ false = x := by
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; simp [hxt]
      · simp [Function.update_of_ne hj]
    rw [hxf]
    ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination 2 * (ket x).ofLp y * hinv2
  · simp only [↓reduceIte]
    have hxt' : Function.update x ⟨t, ht⟩ true = x := by
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; simp [hxt]
      · simp [Function.update_of_ne hj]
    rw [hxt']
    ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination -2 * (ket x).ofLp y * hinv2

/-- Reversible circuit computing the affine hash `y_i ^= b_i ⊕ ⊕_{j < kLen} (A_{i, j} ∧ k_j)`
from disjoint blocks `k` at `[kOff, kOff + kLen)`, `A` at `[aOff, aOff + mLen * kLen)` (row-major),
`b` at `[bOff, bOff + mLen)`, into `y` at `[yOff, yOff + mLen)`. -/
def affineHashCircuit (kOff aOff bOff yOff kLen mLen : ℕ) : List QGateCode :=
  copyLayer bOff yOff mLen ++
    (List.range mLen).flatMap fun i =>
      (List.range kLen).map fun j =>
        QGateCode.toffoli (aOff + i * kLen + j) (kOff + j) (yOff + i)

theorem wellFormed_affineHashCircuit {N kOff aOff bOff yOff kLen mLen : ℕ}
    (hk : kOff + kLen ≤ N) (ha : aOff + mLen * kLen ≤ N)
    (hb : bOff + mLen ≤ N) (hy : yOff + mLen ≤ N)
    (h_by : bOff + mLen ≤ yOff ∨ yOff + mLen ≤ bOff)
    (h_ak : aOff + mLen * kLen ≤ kOff ∨ kOff + kLen ≤ aOff)
    (h_ay : aOff + mLen * kLen ≤ yOff ∨ yOff + mLen ≤ aOff)
    (h_ky : kOff + kLen ≤ yOff ∨ yOff + mLen ≤ kOff) :
    ∀ g ∈ affineHashCircuit kOff aOff bOff yOff kLen mLen, g.WellFormed N := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_copyLayer hb hy h_by g hg
  · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have hik : i * kLen + j < mLen * kLen := by
      have : (i + 1) * kLen ≤ mLen * kLen := Nat.mul_le_mul_right kLen hi'
      nlinarith
    exact QGateCode.wellFormed_toffoli (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

private theorem eval_toffoliRow_ket {N kOff aOff yOff kLen mLen i : ℕ}
    (hi : i < mLen) (hk : kOff + kLen ≤ N) (ha : aOff + mLen * kLen ≤ N) (hy : yOff + mLen ≤ N)
    (h_ak : aOff + mLen * kLen ≤ kOff ∨ kOff + kLen ≤ aOff)
    (h_ay : aOff + mLen * kLen ≤ yOff ∨ yOff + mLen ≤ aOff)
    (h_ky : kOff + kLen ≤ yOff ∨ yOff + mLen ≤ kOff)
    (p : ℕ) (hp : p ≤ kLen) (X : Fin N → Bool) :
    QGateCode.eval N ((List.range p).map fun j =>
        QGateCode.toffoli (aOff + i * kLen + j) (kOff + j) (yOff + i)) (ket X) =
      ket (Function.update X ⟨yOff + i, by omega⟩
        (Fin.foldl p (fun acc j => acc ^^ (X ⟨aOff + i * kLen + j.1, by
            have hj := j.2
            have : (i + 1) * kLen ≤ mLen * kLen := Nat.mul_le_mul_right kLen hi
            nlinarith⟩ &&
          X ⟨kOff + j.1, by omega⟩)) (X ⟨yOff + i, by omega⟩))) := by
  induction p with
  | zero =>
    simp [Fin.foldl_zero]
  | succ p ih =>
    have hp' : p ≤ kLen := by omega
    have hp_lt : p < kLen := by omega
    have hik : i * kLen + p < mLen * kLen := by
      have : (i + 1) * kLen ≤ mLen * kLen := Nat.mul_le_mul_right kLen hi; nlinarith
    rw [List.range_succ, List.map_append, QGateCode.eval_append, ih hp']
    change QGateCode.eval N [QGateCode.toffoli (aOff + i * kLen + p) (kOff + p) (yOff + i)] _ = _
    rw [QGateCode.eval_toffoli_ket (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    congr 1
    rw [Function.update_idem, Function.update_self,
      Function.update_of_ne (show (⟨aOff + i * kLen + p, by omega⟩ : Fin N) ≠ ⟨yOff + i, by omega⟩
        from fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      Function.update_of_ne (show (⟨kOff + p, by omega⟩ : Fin N) ≠ ⟨yOff + i, by omega⟩
        from fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      Fin.foldl_succ_last]
    rfl

/-- Exact evaluation of `affineHashCircuit` on a basis state `|X⟩`: XORs `A * k + b` (over
`Bool`/`ZMod 2`) into block `y` while leaving `k`, `A`, `b` untouched. -/
theorem eval_affineHashCircuit_ket {N kOff aOff bOff yOff kLen mLen : ℕ}
    (hk : kOff + kLen ≤ N) (ha : aOff + mLen * kLen ≤ N)
    (hb : bOff + mLen ≤ N) (hy : yOff + mLen ≤ N)
    (h_by : bOff + mLen ≤ yOff ∨ yOff + mLen ≤ bOff)
    (h_ak : aOff + mLen * kLen ≤ kOff ∨ kOff + kLen ≤ aOff)
    (h_ay : aOff + mLen * kLen ≤ yOff ∨ yOff + mLen ≤ aOff)
    (h_ky : kOff + kLen ≤ yOff ∨ yOff + mLen ≤ kOff)
    (X : Fin N → Bool) :
    QGateCode.eval N (affineHashCircuit kOff aOff bOff yOff kLen mLen) (ket X) =
      ket (glue (blockEmb yOff hy)
        (fun i => Fin.foldl kLen
          (fun acc j => acc ^^ (X ⟨aOff + i.1 * kLen + j.1, by
              have hj := j.2
              have : (i.1 + 1) * kLen ≤ mLen * kLen := Nat.mul_le_mul_right kLen i.2
              nlinarith⟩ && X ⟨kOff + j.1, by omega⟩))
          (X (blockEmb yOff hy i) ^^ X (blockEmb bOff hb i))) X) := by
  rw [affineHashCircuit, QGateCode.eval_append, eval_copyLayer_ket hb hy h_by]
  let X0 := glue (blockEmb yOff hy) (fun i => X (blockEmb yOff hy i) ^^ X (blockEmb bOff hb i)) X
  let rowVal (r : Fin N) (hr : yOff ≤ r.1 ∧ r.1 < yOff + mLen) : Bool :=
    Fin.foldl kLen
      (fun acc j => acc ^^ (X ⟨aOff + (r.1 - yOff) * kLen + j.1, by
        have hj := j.2
        have : (r.1 - yOff + 1) * kLen ≤ mLen * kLen :=
          Nat.mul_le_mul_right kLen (by omega)
        nlinarith⟩ && X ⟨kOff + j.1, by omega⟩))
      (X r ^^ X ⟨bOff + (r.1 - yOff), by omega⟩)
  suffices hrows : ∀ q (hq : q ≤ mLen),
      QGateCode.eval N ((List.range q).flatMap fun i =>
          (List.range kLen).map fun j =>
            QGateCode.toffoli (aOff + i * kLen + j) (kOff + j) (yOff + i)) (ket X0) =
        ket (fun r : Fin N =>
          if hr : yOff ≤ r.1 ∧ r.1 < yOff + q then
            rowVal r ⟨hr.1, by omega⟩
          else X0 r) by
    rw [hrows mLen le_rfl]
    congr 1; funext r
    rw [glue_blockEmb_apply]
    by_cases hr : yOff ≤ r.1 ∧ r.1 < yOff + mLen
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hr' : (⟨yOff + (r.1 - yOff), by omega⟩ : Fin N) = r := Fin.ext (by dsimp; omega)
      simp only [rowVal, blockEmb_apply, hr']
    · rw [dite_eq_right hr, dite_eq_right hr]
      simp [X0, glue_blockEmb_apply, hr]
  intro q hq
  induction q with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, QGateCode.eval_nil]
    congr 1; funext r; rw [dite_eq_right (by omega)]
  | succ q ih =>
    have hq' : q ≤ mLen := by omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, QGateCode.eval_append,
      ih hq', eval_toffoliRow_ket (by omega) hk ha hy h_ak h_ay h_ky kLen le_rfl]
    congr 1; funext r
    have hqk (j : Fin kLen) : q * kLen + j.1 < mLen * kLen := by
      have hj := j.2
      have : (q + 1) * kLen ≤ mLen * kLen := Nat.mul_le_mul_right kLen (by omega)
      nlinarith
    have hX0_a (j : Fin kLen) :
        X0 ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩ =
        X ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩ := by
      have := hqk j
      simp only [X0, glue_blockEmb_apply]; rw [dite_eq_right (by omega)]
    have hX0_k (j : Fin kLen) : X0 ⟨kOff + j.1, by omega⟩ = X ⟨kOff + j.1, by omega⟩ := by
      simp only [X0, glue_blockEmb_apply]; rw [dite_eq_right (by omega)]
    by_cases hr : r = ⟨yOff + q, by omega⟩
    · subst hr
      dsimp only
      rw [Function.update_self,
        dite_eq_left (show yOff ≤ yOff + q ∧ yOff + q < yOff + (q + 1) by omega)]
      have hX0_y : X0 ⟨yOff + q, by omega⟩ =
          (X ⟨yOff + q, by omega⟩ ^^ X ⟨bOff + q, by omega⟩) := by
        simp only [X0, glue_blockEmb_apply, dite_eq_left (show yOff ≤ yOff + q ∧
          yOff + q < yOff + mLen by omega), blockEmb_apply]
        have hsub : yOff + q - yOff = q := by omega
        simp only [hsub]
      have hno_y : ¬(yOff ≤ yOff + q ∧ yOff + q < yOff + q) := by omega
      rw [dite_eq_right hno_y, hX0_y]
      dsimp only [rowVal]
      have hsub : yOff + q - yOff = q := by omega
      have ha_off (j : Fin kLen) :
          (if hr' : yOff ≤ aOff + q * kLen + j.1 ∧ aOff + q * kLen + j.1 < yOff + q then
            rowVal ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩
              ⟨hr'.1, hr'.2.trans_le (by omega)⟩
          else X0 ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩) =
          X ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩ := by
        have := hqk j
        rw [dite_eq_right (by omega), hX0_a j]
      have hk_off (j : Fin kLen) :
          (if hr' : yOff ≤ kOff + j.1 ∧ kOff + j.1 < yOff + q then
            rowVal ⟨kOff + j.1, by omega⟩ ⟨hr'.1, hr'.2.trans_le (by omega)⟩
          else X0 ⟨kOff + j.1, by omega⟩) = X ⟨kOff + j.1, by omega⟩ := by
        rw [dite_eq_right (by omega), hX0_k j]
      have hfn :
          (fun (acc : Bool) (j : Fin kLen) =>
            acc ^^ ((if hr' : yOff ≤ aOff + q * kLen + j.1 ∧ aOff + q * kLen + j.1 < yOff + q then
                rowVal ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩
                  ⟨hr'.1, hr'.2.trans_le (by omega)⟩
              else X0 ⟨aOff + q * kLen + j.1, by have := hqk j; omega⟩) &&
              (if hr' : yOff ≤ kOff + j.1 ∧ kOff + j.1 < yOff + q then
                rowVal ⟨kOff + j.1, by omega⟩ ⟨hr'.1, hr'.2.trans_le (by omega)⟩
              else X0 ⟨kOff + j.1, by omega⟩))) =
          (fun (acc : Bool) (j : Fin kLen) =>
            acc ^^ (X ⟨aOff + (yOff + q - yOff) * kLen + j.1, by
                have hj := j.2
                have : (yOff + q - yOff + 1) * kLen ≤ mLen * kLen :=
                  Nat.mul_le_mul_right kLen (by omega)
                nlinarith⟩ && X ⟨kOff + j.1, by omega⟩)) := by
        funext acc j
        rw [ha_off j, hk_off j]
        simp only [hsub]
      rw [hfn]
      simp only [hsub]
    · rw [Function.update_of_ne hr]
      have hne_val : r.1 ≠ yOff + q := fun h => hr (Fin.ext h)
      by_cases hr' : yOff ≤ r.1 ∧ r.1 < yOff + q
      · rw [dite_eq_left hr', dite_eq_left (by omega)]
      · rw [dite_eq_right hr', dite_eq_right (by omega)]

/-- Reversible equality-check circuit: given `target : List Bool` of length `n` on wires
`[xOff, xOff + n)` and `n` clean ancillas `[ancOff, ancOff + n)` (starting in `|0...0⟩`) and
disjoint output qubit `outQ`, flips `outQ` iff the register `[xOff, xOff + n)` equals `target`,
restoring all ancillas to `|0...0⟩` and leaving `[xOff, xOff + n)` unchanged. -/
def eqCheckCircuit (xOff ancOff outQ : ℕ) (target : List Bool) : List QGateCode :=
  match target with
  | [] => [QGateCode.not outQ]
  | _ :: rest =>
    let flipZeros : List QGateCode :=
      (target.zipIdx).flatMap fun p => if p.1 then [] else [QGateCode.not (xOff + p.2)]
    let fwd : List QGateCode :=
      QGateCode.cnot xOff ancOff ::
        (List.range rest.length).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))
    flipZeros ++ fwd ++ [QGateCode.cnot (ancOff + rest.length) outQ] ++
      QGateCode.reverseInv fwd ++ flipZeros

theorem wellFormed_eqCheckCircuit {N xOff ancOff outQ : ℕ} (target : List Bool)
    (hx : xOff + target.length ≤ N) (hanc : ancOff + target.length ≤ N) (hout : outQ < N)
    (h_xa : xOff + target.length ≤ ancOff ∨ ancOff + target.length ≤ xOff)
    (h_xo : outQ < xOff ∨ xOff + target.length ≤ outQ)
    (h_ao : outQ < ancOff ∨ ancOff + target.length ≤ outQ) :
    ∀ g ∈ eqCheckCircuit xOff ancOff outQ target, g.WellFormed N := by
  cases target with
  | nil =>
    intro g hg; simp only [eqCheckCircuit, List.mem_singleton] at hg; subst hg
    exact QGateCode.wellFormed_not hout
  | cons b₀ rest =>
    have hlen : (b₀ :: rest).length = rest.length + 1 := rfl
    have hflip : ∀ g ∈ ((b₀ :: rest).zipIdx.flatMap fun p =>
        if p.1 then [] else [QGateCode.not (xOff + p.2)]), g.WellFormed N := by
      intro g hg
      obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hg
      have hp_lt : p.2 < (b₀ :: rest).length := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
        have hlenZ : (b₀ :: rest).zipIdx.length = (b₀ :: rest).length := List.length_zipIdx
        have hk' : k < (b₀ :: rest).length := by omega
        have hzip := List.getElem_zipIdx (l := b₀ :: rest) (i := k) (h := hk)
        rw [hget] at hzip
        have h2 : p.2 = k := by simpa using (congrArg Prod.snd hzip)
        omega
      split_ifs at hmem with hb
      · simp at hmem
      · rw [List.mem_singleton.mp hmem]; exact QGateCode.wellFormed_not (by omega)
    have hfwd : ∀ g ∈ (QGateCode.cnot xOff ancOff ::
        (List.range rest.length).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))), g.WellFormed N := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact QGateCode.wellFormed_cnot (by omega) (by omega) (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hi
        exact QGateCode.wellFormed_toffoli (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
    intro g hg
    simp only [eqCheckCircuit, List.mem_append, List.mem_singleton] at hg
    rcases hg with (((hg | hg) | rfl) | hg) | hg
    · exact hflip g hg
    · exact hfwd g hg
    · exact QGateCode.wellFormed_cnot (by omega) hout (by omega)
    · exact QGateCode.wellFormed_reverseInv hfwd g hg
    · exact hflip g hg

private theorem eval_flipZeros_ket {N xOff : ℕ} (target : List Bool) (hx : xOff + target.length ≤ N)
    (X : Fin N → Bool) :
    QGateCode.eval N ((target.zipIdx).flatMap fun p =>
        if p.1 then [] else [QGateCode.not (xOff + p.2)]) (ket X) =
      ket (fun r : Fin N =>
        if hr : xOff ≤ r.1 ∧ r.1 < xOff + target.length then
          if target[r.1 - xOff]'(by omega) then X r else !X r
        else X r) := by
  suffices h : ∀ (l : List Bool) (o : ℕ) (ho : xOff + o + l.length ≤ N) (Y : Fin N → Bool),
      QGateCode.eval N ((l.zipIdx o).flatMap fun p =>
          if p.1 then [] else [QGateCode.not (xOff + p.2)]) (ket Y) =
        ket (fun r : Fin N =>
          if hr : xOff + o ≤ r.1 ∧ r.1 < xOff + o + l.length then
            if l[r.1 - (xOff + o)]'(by omega) then Y r else !Y r
          else Y r) by
    have h0 := h target 0 (by omega) X
    simpa [Nat.add_zero] using h0
  intro l
  induction l with
  | nil =>
    intro o _ Y
    simp only [List.zipIdx_nil, List.flatMap_nil, QGateCode.eval_nil, List.length_nil]
    congr 1; funext r; rw [dite_eq_right (by omega)]
  | cons b l ih =>
    intro o ho Y
    simp only [List.length_cons] at ho
    simp only [List.zipIdx_cons, List.flatMap_cons, QGateCode.eval_append]
    have hstep : QGateCode.eval N (if b then [] else [QGateCode.not (xOff + o)]) (ket Y) =
        ket (fun r : Fin N => if r.1 = xOff + o then (if b then Y r else !Y r) else Y r) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [QGateCode.eval_not_ket (m := N) (t := xOff + o) (by omega) Y]
        congr 1; funext r
        by_cases hr : r = ⟨xOff + o, by omega⟩
        · subst hr; simp
        · simp [Function.update_of_ne hr, show r.1 ≠ xOff + o from fun h => hr (Fin.ext h)]
      · simp
    rw [hstep, ih (o + 1) (by omega)]
    congr 1; funext r
    simp only [List.length_cons]
    by_cases hr0 : r.1 = xOff + o
    · rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left hr0]
      simp [show r.1 - (xOff + o) = 0 by omega]
    · by_cases hr : xOff + (o + 1) ≤ r.1 ∧ r.1 < xOff + (o + 1) + l.length
      · rw [dite_eq_left hr, dite_eq_left (by omega)]
        have hidx : r.1 - (xOff + o) = (r.1 - (xOff + (o + 1))) + 1 := by omega
        simp [ite_eq_right hr0, hidx]
      · rw [dite_eq_right hr, dite_eq_right (by omega), ite_eq_right hr0]

private theorem eval_andChain_ket {N xOff ancOff : ℕ} (k : ℕ)
    (hx : xOff + (k + 1) ≤ N) (hanc : ancOff + (k + 1) ≤ N)
    (h_xa : xOff + (k + 1) ≤ ancOff ∨ ancOff + (k + 1) ≤ xOff)
    (Y : Fin N → Bool) (hanc0 : ∀ i : Fin (k + 1), Y ⟨ancOff + i.1, by omega⟩ = false) :
    QGateCode.eval N (QGateCode.cnot xOff ancOff ::
        (List.range k).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))) (ket Y) =
      ket (fun r : Fin N =>
        if hr : ancOff ≤ r.1 ∧ r.1 < ancOff + (k + 1) then
          decide (∀ j : Fin (r.1 - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true)
        else Y r) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.map_nil]
    rw [QGateCode.eval_cnot_ket (m := N) (c := xOff) (t := ancOff) (by omega) (by omega) (by omega)]
    congr 1; funext r
    by_cases hr : r = ⟨ancOff, by omega⟩
    · subst hr
      dsimp only
      have ha0 := hanc0 ⟨0, by omega⟩
      simp only [Nat.add_zero] at ha0
      rw [Function.update_self, ha0, Bool.false_xor, dite_eq_left (by omega)]
      cases h : Y ⟨xOff, by omega⟩
      · rw [eq_comm, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨0, by omega⟩, by simp [h]⟩
      · rw [eq_comm, decide_eq_true_eq]
        intro j
        have hj0 : j.1 = 0 := by omega
        simp [hj0, h]
    · rw [Function.update_of_ne hr, dite_eq_right (by
        intro ⟨h1, h2⟩; exact hr (Fin.ext (by dsimp; omega)))]
  | succ k ih =>
    have hx' : xOff + (k + 1) ≤ N := by omega
    have hanc' : ancOff + (k + 1) ≤ N := by omega
    have h_xa' : xOff + (k + 1) ≤ ancOff ∨ ancOff + (k + 1) ≤ xOff := by omega
    have hsplit :
        (QGateCode.cnot xOff ancOff :: (List.range (k + 1)).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))) =
        (QGateCode.cnot xOff ancOff :: (List.range k).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))) ++
        [QGateCode.toffoli (ancOff + k) (xOff + (k + 1)) (ancOff + (k + 1))] := by
      simp [List.range_succ]
    rw [hsplit, QGateCode.eval_append,
      ih hx' hanc' h_xa' (fun i => hanc0 ⟨i.1, by omega⟩),
      QGateCode.eval_toffoli_ket (m := N) (c₁ := ancOff + k) (c₂ := xOff + (k + 1))
        (t := ancOff + (k + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1; funext r
    by_cases hr : r = ⟨ancOff + (k + 1), by omega⟩
    · subst hr
      dsimp only
      rw [Function.update_self,
        dite_eq_left (show ancOff ≤ ancOff + (k + 1) ∧
          ancOff + (k + 1) < ancOff + (k + 1 + 1) by omega),
        dite_eq_right (show ¬(ancOff ≤ ancOff + (k + 1) ∧ ancOff + (k + 1) < ancOff + (k + 1))
          by omega),
        dite_eq_left (show ancOff ≤ ancOff + k ∧ ancOff + k < ancOff + (k + 1) by omega),
        dite_eq_right (show ¬(ancOff ≤ xOff + (k + 1) ∧ xOff + (k + 1) < ancOff + (k + 1))
          by omega)]
      have ha_last := hanc0 ⟨k + 1, by omega⟩
      rw [ha_last, Bool.false_xor]
      have hleft_iff :
          (∀ j : Fin (ancOff + k - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true) ↔
            (∀ j : Fin (k + 1), Y ⟨xOff + j.1, by omega⟩ = true) :=
        ⟨fun h j => h ⟨j.1, by omega⟩, fun h j => h ⟨j.1, by omega⟩⟩
      have hright_iff :
          (∀ j : Fin (ancOff + (k + 1) - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true) ↔
            (∀ j : Fin (k + 2), Y ⟨xOff + j.1, by omega⟩ = true) :=
        ⟨fun h j => h ⟨j.1, by omega⟩, fun h j => h ⟨j.1, by omega⟩⟩
      by_cases hall : ∀ j : Fin (k + 1), Y ⟨xOff + j.1, by omega⟩ = true
      · have hdec_l :
            decide (∀ j : Fin (ancOff + k - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true) =
              true :=
          decide_eq_true (hleft_iff.mpr hall)
        rw [hdec_l, Bool.true_and]
        cases hlast : Y ⟨xOff + (k + 1), by omega⟩
        · rw [eq_comm, decide_eq_false_iff_not, hright_iff, not_forall]
          exact ⟨⟨k + 1, by omega⟩, by simp [hlast]⟩
        · rw [eq_comm, decide_eq_true_eq, hright_iff]
          intro j
          by_cases hjk : j.1 = k + 1
          · simpa [hjk] using hlast
          · exact hall ⟨j.1, by omega⟩
      · have hdec_l :
            decide (∀ j : Fin (ancOff + k - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true) =
              false :=
          decide_eq_false (fun h => hall (hleft_iff.mp h))
        rw [hdec_l, Bool.false_and, eq_comm, decide_eq_false_iff_not, hright_iff]
        intro h; exact hall fun j => h ⟨j.1, by omega⟩
    · rw [Function.update_of_ne hr]
      have hne : r.1 ≠ ancOff + (k + 1) := fun h => hr (Fin.ext h)
      by_cases hr' : ancOff ≤ r.1 ∧ r.1 < ancOff + (k + 1)
      · rw [dite_eq_left hr', dite_eq_left (by omega)]
      · rw [dite_eq_right hr', dite_eq_right (by omega)]

/-- Exact evaluation of `eqCheckCircuit` on a basis state `|X⟩` with clean ancillas: flips `outQ`
iff `[xOff, xOff + target.length)` matches `target`, leaving all other wires unchanged. -/
theorem eval_eqCheckCircuit_ket {N xOff ancOff outQ : ℕ} (target : List Bool)
    (hx : xOff + target.length ≤ N) (hanc : ancOff + target.length ≤ N) (hout : outQ < N)
    (h_xa : xOff + target.length ≤ ancOff ∨ ancOff + target.length ≤ xOff)
    (h_xo : outQ < xOff ∨ xOff + target.length ≤ outQ)
    (h_ao : outQ < ancOff ∨ ancOff + target.length ≤ outQ)
    (X : Fin N → Bool)
    (hanc0 : ∀ i : Fin target.length, X ⟨ancOff + i.1, by omega⟩ = false) :
    QGateCode.eval N (eqCheckCircuit xOff ancOff outQ target) (ket X) =
      ket (Function.update X ⟨outQ, hout⟩
        (X ⟨outQ, hout⟩ ^^
          decide (∀ i : Fin target.length, X ⟨xOff + i.1, by omega⟩ = target[i]))) := by
  cases target with
  | nil =>
    simp [eqCheckCircuit, QGateCode.eval_not_ket hout]
  | cons b₀ rest =>
    set target := b₀ :: rest
    have hlen : target.length = rest.length + 1 := rfl
    set flipZeros : List QGateCode :=
      (target.zipIdx).flatMap fun p => if p.1 then [] else [QGateCode.not (xOff + p.2)]
    set fwd : List QGateCode :=
      QGateCode.cnot xOff ancOff ::
        (List.range rest.length).map fun i =>
          QGateCode.toffoli (ancOff + i) (xOff + (i + 1)) (ancOff + (i + 1))
    have hfwd_wf : ∀ g ∈ fwd, g.WellFormed N := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact QGateCode.wellFormed_cnot (by omega) (by omega) (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hi
        exact QGateCode.wellFormed_toffoli (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
    simp only [eqCheckCircuit, QGateCode.eval_append]
    rw [eval_flipZeros_ket target hx X]
    let Y : Fin N → Bool := fun r =>
      if hr : xOff ≤ r.1 ∧ r.1 < xOff + target.length then
        if target[r.1 - xOff]'(by omega) then X r else !X r
      else X r
    have hY_anc : ∀ i : Fin (rest.length + 1), Y ⟨ancOff + i.1, by omega⟩ = false := fun i => by
      simp only [Y,
        dite_eq_right (show ¬(xOff ≤ ancOff + i.1 ∧ ancOff + i.1 < xOff + target.length) by omega)]
      exact hanc0 i
    rw [eval_andChain_ket rest.length hx hanc h_xa Y hY_anc]
    let Z : Fin N → Bool := fun r =>
      if hr : ancOff ≤ r.1 ∧ r.1 < ancOff + (rest.length + 1) then
        decide (∀ j : Fin (r.1 - ancOff + 1), Y ⟨xOff + j.1, by omega⟩ = true)
      else Y r
    rw [QGateCode.eval_cnot_ket (by omega) hout (by omega) Z]
    let matched : Bool := decide (∀ i : Fin target.length, X ⟨xOff + i.1, by omega⟩ = target[i])
    have hZ_top : Z ⟨ancOff + rest.length, by omega⟩ = matched := by
      simp only [Z, dite_eq_left (show ancOff ≤ ancOff + rest.length ∧
        ancOff + rest.length < ancOff + (rest.length + 1) by omega), matched]
      simp only [decide_eq_decide]
      constructor
      · intro h i
        have hi := h ⟨i.1, by omega⟩
        simp only [Y,
          dite_eq_left (show xOff ≤ xOff + i.1 ∧ xOff + i.1 < xOff + target.length by omega),
          show xOff + i.1 - xOff = i.1 by omega] at hi
        cases ht : target[i.1]'i.2 <;> simp_all
      · intro h j
        have hi := h ⟨j.1, by omega⟩
        simp only [Y,
          dite_eq_left (show xOff ≤ xOff + j.1 ∧ xOff + j.1 < xOff + target.length by omega),
          show xOff + j.1 - xOff = j.1 by omega]
        cases ht : target[j.1]'(by omega) <;> simp_all
    have hZ_out : Z ⟨outQ, hout⟩ = X ⟨outQ, hout⟩ := by
      simp only [Z, Y,
        dite_eq_right (show ¬(ancOff ≤ outQ ∧ outQ < ancOff + (rest.length + 1)) by omega),
        dite_eq_right (show ¬(xOff ≤ outQ ∧ outQ < xOff + target.length) by omega)]
    let Y' : Fin N → Bool := Function.update Y ⟨outQ, hout⟩ (X ⟨outQ, hout⟩ ^^ matched)
    have hY'_anc : ∀ i : Fin (rest.length + 1), Y' ⟨ancOff + i.1, by omega⟩ = false := fun i => by
      dsimp only [Y']
      rw [Function.update_of_ne (show (⟨ancOff + i.1, by omega⟩ : Fin N) ≠ ⟨outQ, hout⟩ from
        fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      exact hY_anc i
    have hfwd_Y' : QGateCode.eval N fwd (ket Y') =
        ket (Function.update Z ⟨outQ, hout⟩
          (Z ⟨outQ, hout⟩ ^^ Z ⟨ancOff + rest.length, by omega⟩)) := by
      rw [eval_andChain_ket rest.length hx hanc h_xa Y' hY'_anc, hZ_out, hZ_top]
      congr 1; funext r
      by_cases hr : r = ⟨outQ, hout⟩
      · subst hr
        rw [Function.update_self,
          dite_eq_right (show ¬(ancOff ≤ outQ ∧ outQ < ancOff + (rest.length + 1)) by omega)]
        simp [Y']
      · rw [Function.update_of_ne hr]
        by_cases hra : ancOff ≤ r.1 ∧ r.1 < ancOff + (rest.length + 1)
        · rw [dite_eq_left hra]
          simp only [Z, dite_eq_left hra]
          congr 1; apply propext; constructor <;> intro h j
          · have hj := h j
            dsimp only [Y'] at hj
            rwa [Function.update_of_ne (show (⟨xOff + j.1, by omega⟩ : Fin N) ≠ ⟨outQ, hout⟩ from
              fun he => by have := congrArg Fin.val he; dsimp at this; omega)] at hj
          · dsimp only [Y']
            rw [Function.update_of_ne (show (⟨xOff + j.1, by omega⟩ : Fin N) ≠ ⟨outQ, hout⟩ from
              fun he => by have := congrArg Fin.val he; dsimp at this; omega)]
            exact h j
        · rw [dite_eq_right hra]
          simp only [Z, dite_eq_right hra, Y', Function.update_of_ne hr]
    rw [← hfwd_Y', QGateCode.eval_reverseInv hfwd_wf, eval_flipZeros_ket target hx Y']
    congr 1; funext r
    by_cases hr : r = ⟨outQ, hout⟩
    · subst hr
      rw [Function.update_self,
        dite_eq_right (show ¬(xOff ≤ outQ ∧ outQ < xOff + target.length) by omega)]
      simp only [Y', Function.update_self, matched]
      rfl
    · rw [Function.update_of_ne hr]
      by_cases hrx : xOff ≤ r.1 ∧ r.1 < xOff + target.length
      · rw [dite_eq_left hrx]
        simp only [Y', Function.update_of_ne hr, Y, dite_eq_left hrx]
        cases target[r.1 - xOff]'(by omega) <;> simp
      · rw [dite_eq_right hrx]
        simp only [Y', Function.update_of_ne hr, Y, dite_eq_right hrx]

/-- Length upper bound for `eqCheckCircuit`. -/
theorem length_eqCheckCircuit_le (xOff ancOff outQ : ℕ) (target : List Bool) :
    (eqCheckCircuit xOff ancOff outQ target).length ≤ 4 * target.length + 1 := by
  cases target with
  | nil => simp [eqCheckCircuit]
  | cons b₀ rest =>
    simp only [eqCheckCircuit, List.length_append, List.length_cons, List.length_nil,
      QGateCode.length_reverseInv, List.length_map, List.length_range]
    have hflip : (((b₀ :: rest).zipIdx).flatMap fun p =>
        if p.1 then [] else [QGateCode.not (xOff + p.2)]).length ≤ (b₀ :: rest).length := by
      have hle : ∀ l : List (Bool × ℕ),
          (l.flatMap fun p => if p.1 then [] else [QGateCode.not (xOff + p.2)]).length ≤
            l.length := by
        intro l; induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          cases p.1 <;>
            simp only [↓reduceIte, Bool.false_eq_true, List.length_nil, List.length_singleton] <;>
            omega
      exact (hle _).trans (by simp)
    simp only [List.length_cons] at hflip
    omega

/-! ### Polynomial-Time Uniformity of Gadgets -/

/-- `hadamardLayer` is computable in polynomial time. -/
theorem computableInPolyTime_hadamardLayer {γ : Type} {enc : γ ↪ List Bool}
    {o p : γ → ℕ} (ho : ComputableInPolyTime o enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x => hadamardLayer (o x) (p x)) enc (encList encQGateCode) := by
  unfold hadamardLayer
  fun_prop

/-- `copyLayer` is computable in polynomial time. -/
theorem computableInPolyTime_copyLayer {γ : Type} {enc : γ ↪ List Bool}
    {src dst p : γ → ℕ} (hsrc : ComputableInPolyTime src enc encUnary)
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x => copyLayer (src x) (dst x) (p x)) enc (encList encQGateCode) := by
  unfold copyLayer
  fun_prop

/-- `swapLayer` is computable in polynomial time. -/
theorem computableInPolyTime_swapLayer {γ : Type} {enc : γ ↪ List Bool}
    {a b p : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x => swapLayer (a x) (b x) (p x)) enc (encList encQGateCode) := by
  unfold swapLayer
  have h1 := computableInPolyTime_copyLayer ha hb hp
  have h2 := computableInPolyTime_copyLayer hb ha hp
  fun_prop

/-- `affineHashCircuit` is computable in polynomial time. -/
theorem computableInPolyTime_affineHashCircuit {γ : Type} {enc : γ ↪ List Bool}
    {kOff aOff bOff yOff kLen mLen : γ → ℕ}
    (hkOff : ComputableInPolyTime kOff enc encUnary)
    (haOff : ComputableInPolyTime aOff enc encUnary)
    (hbOff : ComputableInPolyTime bOff enc encUnary)
    (hyOff : ComputableInPolyTime yOff enc encUnary)
    (hkLen : ComputableInPolyTime kLen enc encUnary)
    (hmLen : ComputableInPolyTime mLen enc encUnary) :
    ComputableInPolyTime
      (fun x => affineHashCircuit (kOff x) (aOff x) (bOff x) (yOff x) (kLen x) (mLen x))
      enc (encList encQGateCode) := by
  unfold affineHashCircuit
  have hcopy := computableInPolyTime_copyLayer hbOff hyOff hmLen
  have hinner : ComputableInPolyTime
      (fun p : γ × ℕ => (List.range (kLen p.1)).map fun j =>
        QGateCode.toffoli (aOff p.1 + p.2 * kLen p.1 + j) (kOff p.1 + j) (yOff p.1 + p.2))
      (encPair enc encUnary) (encList encQGateCode) := by
    have hstep : ComputableInPolyTime
        (fun q : (γ × ℕ) × ℕ =>
          QGateCode.toffoli (aOff q.1.1 + q.1.2 * kLen q.1.1 + q.2) (kOff q.1.1 + q.2)
            (yOff q.1.1 + q.1.2))
        (encPair (encPair enc encUnary) encUnary) encQGateCode := by
      fun_prop
    exact ComputableInPolyTime.mapWithInput (by fun_prop) hstep
  have houter : ComputableInPolyTime
      (fun x => (List.range (mLen x)).flatMap fun i =>
        (List.range (kLen x)).map fun j =>
          QGateCode.toffoli (aOff x + i * kLen x + j) (kOff x + j) (yOff x + i))
      enc (encList encQGateCode) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) hinner
  fun_prop

end Papers.arxiv_2404_13699
