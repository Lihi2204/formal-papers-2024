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

public import Papers.arxiv_2411_04953.Substitution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority-of-9 Error Amplification and Bounded-Error Gate Simulation

This module proves that whenever a gate set `B₂` supports constant-depth `CNOT` and 9-qubit
majority (`Th_{9, 5}`), any gate set `B₁` whose gates can be `1/poly(n)`-approximated in
constant depth and polynomial size over `B₂` satisfies
`BoundedErrorClass B₁ i ⊆ BoundedErrorClass B₂ i`.

We use an explicit 4-layer binary CNOT tree `copyBit9` replicated in parallel across all `n`
input bits (`copyInput9`), execute 9 parallel copies of the `1/30`-approximated circuit
(shifting acceptance probabilities from `[2/3, 1]` / `[0, 1/3]` to `[3/5, 1]` / `[0, 2/5]`),
and apply `Th_{9, 5}` to amplify the acceptance gap back beyond `[2/3, 1]` / `[0, 1/3]`.

## Main definitions

* `maj9Poly`: the degree-9 majority amplification polynomial
  `∑_{k=5}^9 C(9, k) p^k (1 - p)^{9 - k}`.
* `copyBit9`, `copyInput9`: a depth-4 binary CNOT tree copying `n` input bits into 9 registers.
* `amplifyNineCopies`: 9-copy parallel amplification with `Th_{9, 5}` readout on the last qubit.

## Main results

* `maj9Poly_mono`, `maj9Poly_three_fifths`, `maj9Poly_two_fifths`: monotonicity and gap bounds
  (`maj9Poly (3/5) ≥ 2/3`, `maj9Poly (2/5) ≤ 1/3`).
* `lastQubitAcceptProb_amplifyNineCopies`: exact acceptance probability equals `maj9Poly p`.
* `boundedErrorClass_subset_of_approx_gate_sim`: bounded-error simulation theorem for `BQ`
  classes.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### The Majority-of-9 Amplification Polynomial -/

/-- The probability that at least 5 of 9 independent `Bernoulli(p)` trials succeed. -/
def maj9Poly (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 5 9, (Nat.choose 9 k : ℝ) * p ^ k * (1 - p) ^ (9 - k)

theorem maj9Poly_expanded (p : ℝ) :
    maj9Poly p =
      126 * p ^ 5 * (1 - p) ^ 4 + 84 * p ^ 6 * (1 - p) ^ 3 +
      36 * p ^ 7 * (1 - p) ^ 2 + 9 * p ^ 8 * (1 - p) + p ^ 9 := by
  rw [maj9Poly]
  have hIcc : Finset.Icc 5 9 = {5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

private theorem hasDerivAt_maj9Poly (p : ℝ) :
    HasDerivAt maj9Poly (630 * p ^ 4 * (1 - p) ^ 4) p := by
  have heq : maj9Poly = fun q : ℝ =>
      126 * q ^ 5 * (1 - q) ^ 4 + 84 * q ^ 6 * (1 - q) ^ 3 +
      36 * q ^ 7 * (1 - q) ^ 2 + 9 * q ^ 8 * (1 - q) + q ^ 9 :=
    funext maj9Poly_expanded
  rw [heq]
  have h1m : HasDerivAt (fun q : ℝ => 1 - q) (0 - 1) p :=
    (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
  have hterm (c : ℝ) (a b : ℕ) :
      HasDerivAt (fun q : ℝ => c * q ^ a * (1 - q) ^ b)
        (c * (a * p ^ (a - 1)) * (1 - p) ^ b +
          c * p ^ a * (b * (1 - p) ^ (b - 1) * (0 - 1))) p :=
    ((hasDerivAt_pow a p).const_mul c).mul (h1m.pow b)
  have h5 := hterm 126 5 4
  have h6 := hterm 84 6 3
  have h7 := hterm 36 7 2
  have h8 : HasDerivAt (fun q : ℝ => 9 * q ^ 8 * (1 - q))
      (9 * (8 * p ^ 7) * (1 - p) + 9 * p ^ 8 * (0 - 1)) p :=
    ((hasDerivAt_pow 8 p).const_mul (9 : ℝ)).mul h1m
  have h9 := hasDerivAt_pow 9 p
  have hall := (((h5.add h6).add h7).add h8).add h9
  convert hall using 1
  norm_num
  ring

theorem maj9Poly_mono : Monotone maj9Poly := by
  refine monotone_of_deriv_nonneg (fun p => (hasDerivAt_maj9Poly p).differentiableAt) fun p => ?_
  rw [(hasDerivAt_maj9Poly p).deriv]
  positivity

theorem maj9Poly_three_fifths : (2 : ℝ) / 3 ≤ maj9Poly (3 / 5) := by
  rw [maj9Poly_expanded]; norm_num

theorem maj9Poly_two_fifths : maj9Poly (2 / 5) ≤ (1 : ℝ) / 3 := by
  rw [maj9Poly_expanded]; norm_num

/-! ### 9-Way Single-Bit Binary CNOT Tree and Input Fanout -/

private def pairEmb {N : ℕ} (a b : Fin N) (hab : a ≠ b) : Fin 2 ↪ Fin N :=
  ⟨fun i => if i = 0 then a else b, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem pairEmb_zero {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    pairEmb a b hab 0 = a := rfl

private theorem pairEmb_one {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    pairEmb a b hab 1 = b := rfl

private theorem eval_cnot_pair_ket {N : ℕ} {Ccnot : LayeredCircuit 2}
    (hM : Ccnot.matrix = Gate.cnot) (a b : Fin N) (hab : a ≠ b) (x : Fin N → Bool) :
    (Ccnot.mapWires (pairEmb a b hab)).eval (ket x) =
      ket (Function.update x b (x b ^^ x a)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hM, Gate.cnot_apply, ket_apply]
  by_cases hA : AgreeOff (pairEmb a b hab) y x
  · rw [ite_eq_left hA]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext j
      by_cases hjb : j = b
      · subst hjb; have h1 := congrFun h 1
        simpa [pairEmb_zero, pairEmb_one] using h1
      · by_cases hja : j = a
        · subst hja; have h0 := congrFun h 0
          simpa [pairEmb_zero, hab] using h0
        · have hnot : ∀ i : Fin 2, pairEmb a b hab i ≠ j := fun i => by
            fin_cases i
            · change pairEmb a b hab 0 ≠ j; rw [pairEmb_zero]; exact Ne.symm hja
            · change pairEmb a b hab 1 ≠ j; rw [pairEmb_one]; exact Ne.symm hjb
          simp [hA j hnot, hjb]
    · intro h; funext i; fin_cases i
      · have ha := congrFun h a
        simp only [Function.comp_apply, Function.update_apply, pairEmb_zero, hab] at ha ⊢
        exact ha
      · have hb := congrFun h b
        simp only [Function.comp_apply, Function.update_self, pairEmb_zero, pairEmb_one] at hb ⊢
        exact hb
  · rw [ite_eq_right hA]
    refine (ite_eq_right fun hy => hA fun j hj => ?_).symm
    have hjb : j ≠ b := (hj 1).symm
    rw [hy]; simp [hjb]

/-- A 4-layer binary tree of 8 CNOTs copying qubit `0` into qubits `0, ..., 8` when qubits `1..8`
start in `|0⟩`. -/
def copyBit9 (Ccnot : LayeredCircuit 2) : LayeredCircuit 9 :=
  let e01 : Fin 2 ↪ Fin 9 := pairEmb 0 1 (by decide)
  let e02 : Fin 2 ↪ Fin 9 := pairEmb 0 2 (by decide)
  let e13 : Fin 2 ↪ Fin 9 := pairEmb 1 3 (by decide)
  let e04 : Fin 2 ↪ Fin 9 := pairEmb 0 4 (by decide)
  let e15 : Fin 2 ↪ Fin 9 := pairEmb 1 5 (by decide)
  let e26 : Fin 2 ↪ Fin 9 := pairEmb 2 6 (by decide)
  let e37 : Fin 2 ↪ Fin 9 := pairEmb 3 7 (by decide)
  let e08 : Fin 2 ↪ Fin 9 := pairEmb 0 8 (by decide)
  let L1 : LayeredCircuit 9 := Ccnot.mapWires e01
  let L2 : LayeredCircuit 9 := LayeredCircuit.parallelCopies Ccnot [e02, e13]
    (List.Pairwise.cons (fun e he => by
        rw [List.mem_singleton.mp he]
        intro i j; fin_cases i <;> fin_cases j <;> decide)
      (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil))
  let L3 : LayeredCircuit 9 := LayeredCircuit.parallelCopies Ccnot [e04, e15, e26, e37]
    (List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h <;> (rw [h]; intro i j; fin_cases i <;> fin_cases j <;> decide))
      (List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h <;> (rw [h]; intro i j; fin_cases i <;> fin_cases j <;> decide))
      (List.Pairwise.cons (fun e he => by
        rw [List.mem_singleton.mp he]
        intro i j; fin_cases i <;> fin_cases j <;> decide)
      (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil))))
  let L4 : LayeredCircuit 9 := Ccnot.mapWires e08
  LayeredCircuit.seq [L1, L2, L3, L4]

theorem depth_copyBit9_le (Ccnot : LayeredCircuit 2) :
    (copyBit9 Ccnot).depth ≤ 4 * Ccnot.depth := by
  simp only [copyBit9, LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.depth_mapWires]
  refine (Nat.add_le_add_left (Nat.add_le_add (LayeredCircuit.depth_parallelCopies_le _ _ _)
    (Nat.add_le_add (LayeredCircuit.depth_parallelCopies_le _ _ _)
      (le_refl Ccnot.depth))) _).trans ?_
  omega

theorem size_copyBit9 (Ccnot : LayeredCircuit 2) :
    (copyBit9 Ccnot).size = 8 * Ccnot.size := by
  calc
    (copyBit9 Ccnot).size =
        Ccnot.size + (2 * Ccnot.size + (4 * Ccnot.size + Ccnot.size)) := by
      simp only [copyBit9, LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, LayeredCircuit.size_mapWires, LayeredCircuit.size_parallelCopies,
        List.length_cons, List.length_nil]
    _ = 8 * Ccnot.size := by ring

theorem isOver_copyBit9 {B : Set (Σ k, Gate k)} {Ccnot : LayeredCircuit 2} (hC : Ccnot.IsOver B) :
    (copyBit9 Ccnot).IsOver B := by
  refine LayeredCircuit.isOver_seq fun D hD => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact LayeredCircuit.isOver_mapWires _ hC
  · exact LayeredCircuit.isOver_parallelCopies hC _ _
  · exact LayeredCircuit.isOver_parallelCopies hC _ _
  · exact LayeredCircuit.isOver_mapWires _ hC

theorem eval_copyBit9_ket {Ccnot : LayeredCircuit 2} (hM : Ccnot.matrix = Gate.cnot) (b : Bool) :
    (copyBit9 Ccnot).eval (ket (fun i : Fin 9 => if i = 0 then b else false)) =
      ket (fun _ : Fin 9 => b) := by
  simp only [copyBit9, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  rw [LayeredCircuit.eval_parallelCopies_eq_seq, LayeredCircuit.eval_parallelCopies_eq_seq]
  simp only [List.map_cons, List.map_nil, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  repeat rw [eval_cnot_pair_ket hM]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Copy embedding for block `c : Fin 9` of width `m` inside `N` qubits (`9 * m ≤ N`). -/
def copyBlockEmb (m N : ℕ) (h : 9 * m ≤ N) (c : Fin 9) : Fin m ↪ Fin N :=
  ⟨fun j => ⟨c.1 * m + j.1, by have := c.isLt; have := j.isLt; nlinarith⟩,
    fun i j hij => Fin.ext (by
      have hv := congrArg Fin.val hij
      dsimp only at hv; omega)⟩

@[simp]
theorem copyBlockEmb_val (m N : ℕ) (h : 9 * m ≤ N) (c : Fin 9) (j : Fin m) :
    (copyBlockEmb m N h c j).1 = c.1 * m + j.1 := by
  unfold copyBlockEmb; rfl

private def bitAcrossCopiesEmb {m N : ℕ} (h : 9 * m ≤ N) (n : ℕ) (hn : n ≤ m) (j : Fin n) :
    Fin 9 ↪ Fin N :=
  ⟨fun c => copyBlockEmb m N h c ⟨j.1, by omega⟩, fun c₁ c₂ heq => by
    have hv := congrArg Fin.val heq
    simp only [copyBlockEmb_val] at hv
    have hm : 0 < m := by omega
    have h1 : (c₁.1 * m + j.1) / m = c₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (c₂.1 * m + j.1) / m = c₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    exact Fin.ext (by rw [← h1, ← h2, hv])⟩

private theorem bitAcrossCopiesEmb_val {m N : ℕ} (h : 9 * m ≤ N) (n : ℕ) (hn : n ≤ m)
    (j : Fin n) (c : Fin 9) :
    (bitAcrossCopiesEmb h n hn j c).1 = c.1 * m + j.1 := rfl

private theorem bitAcrossCopiesEmb_pairwise {m N : ℕ} (h : 9 * m ≤ N) (n : ℕ) (hn : n ≤ m) :
    ((List.finRange n).map (bitAcrossCopiesEmb h n hn)).Pairwise
      (fun e₁ e₂ => ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂) := by
  refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).map _ ?_
  intro j₁ j₂ hne c₁ c₂ heq
  have hv := congrArg Fin.val heq
  rw [bitAcrossCopiesEmb_val, bitAcrossCopiesEmb_val] at hv
  have h1 : (c₁.1 * m + j₁.1) % m = j₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (c₂.1 * m + j₂.1) % m = j₂.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact hne (Fin.ext (by rw [← h1, ← h2, hv]))

/-- Copy `n` input bits from block `0` into all 9 disjoint blocks of width `m` inside `N` qubits. -/
def copyInput9 {m N : ℕ} (h : 9 * m ≤ N) (Ccnot : LayeredCircuit 2) (n : ℕ) (hn : n ≤ m) :
    LayeredCircuit N :=
  LayeredCircuit.parallelCopies (copyBit9 Ccnot)
    ((List.finRange n).map (bitAcrossCopiesEmb h n hn))
    (bitAcrossCopiesEmb_pairwise h n hn)

theorem depth_copyInput9_le {m N : ℕ} (h : 9 * m ≤ N) (Ccnot : LayeredCircuit 2) (n : ℕ)
    (hn : n ≤ m) :
    (copyInput9 h Ccnot n hn).depth ≤ 4 * Ccnot.depth :=
  (LayeredCircuit.depth_parallelCopies_le _ _ _).trans (depth_copyBit9_le Ccnot)

theorem size_copyInput9 {m N : ℕ} (h : 9 * m ≤ N) (Ccnot : LayeredCircuit 2) (n : ℕ)
    (hn : n ≤ m) :
    (copyInput9 h Ccnot n hn).size = n * (8 * Ccnot.size) := by
  rw [copyInput9, LayeredCircuit.size_parallelCopies (copyBit9 Ccnot), List.length_map,
    List.length_finRange, size_copyBit9 Ccnot]

theorem isOver_copyInput9 {m N : ℕ} (h : 9 * m ≤ N) {B : Set (Σ k, Gate k)}
    {Ccnot : LayeredCircuit 2} (hC : Ccnot.IsOver B) (n : ℕ) (hn : n ≤ m) :
    (copyInput9 h Ccnot n hn).IsOver B :=
  LayeredCircuit.isOver_parallelCopies (isOver_copyBit9 hC) _ _

/-- Basis string holding `inputPad n a x` in each of the 9 blocks of width `m = n + a` and `false`
on all qubits `≥ 9 * m`. -/
def copiedInput9 {n a N : ℕ} (_h : 9 * (n + a) ≤ N) (x : Fin n → Bool) : Fin N → Bool :=
  fun q =>
    if q.1 < 9 * (n + a) then
      if hrem : q.1 % (n + a) < n then x ⟨q.1 % (n + a), hrem⟩ else false
    else false

theorem eval_copyInput9_ket {n a N : ℕ} (h : 9 * (n + a) ≤ N) {Ccnot : LayeredCircuit 2}
    (hM : Ccnot.matrix = Gate.cnot) (x : Fin n → Bool) :
    (copyInput9 h Ccnot n (Nat.le_add_right n a)).eval
        (ket (fun q : Fin N => if hq : q.1 < n then x ⟨q.1, hq⟩ else false)) =
      ket (copiedInput9 h x) := by
  let x₀ : Fin N → Bool := fun q => if hq : q.1 < n then x ⟨q.1, hq⟩ else false
  let m := n + a
  have hm : m = n + a := rfl
  ext y
  rw [copyInput9, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_parallelCopies, ket_apply]
  have hcopyMat (b : Bool) (z : Fin 9 → Bool) :
      ((copyBit9 Ccnot).matrix : Matrix _ _ ℂ) z (fun i : Fin 9 => if i = 0 then b else false) =
        if z = (fun _ : Fin 9 => b) then 1 else 0 := by
    rw [← LayeredCircuit.eval_ket_apply, eval_copyBit9_ket hM b, ket_apply]
  have hx₀_comp (j : Fin n) :
      x₀ ∘ bitAcrossCopiesEmb h n (Nat.le_add_right n a) j =
        fun c : Fin 9 => if c = 0 then x j else false := by
    funext c
    dsimp only [Function.comp_apply, x₀]
    rw [bitAcrossCopiesEmb_val]
    by_cases hc : c = 0
    · subst hc; simp [j.isLt]
    · have hge : n ≤ c.1 * (n + a) + j.1 := by
        have hcpos : 1 ≤ c.1 := Nat.pos_of_ne_zero (fun h0 => hc (Fin.ext h0))
        nlinarith
      rw [ite_eq_right hc, dite_eq_right (not_lt.mpr hge)]
  by_cases hy : y = copiedInput9 h x
  · subst hy
    have hoff : ∀ q : Fin N,
        (∀ e ∈ (List.finRange n).map (bitAcrossCopiesEmb h n (Nat.le_add_right n a)),
          ∀ i, e i ≠ q) → copiedInput9 h x q = x₀ q := by
      intro q hq
      dsimp only [copiedInput9, x₀]
      by_cases hq9 : q.1 < 9 * m
      · rw [ite_eq_left hq9]
        by_cases hrem : q.1 % m < n
        · exfalso
          have hmpos : 0 < m := by omega
          have hdivlt : q.1 / m < 9 := by
            have := Nat.div_lt_of_lt_mul (by omega : q.1 < m * 9); omega
          refine hq (bitAcrossCopiesEmb h n (Nat.le_add_right n a) ⟨q.1 % m, hrem⟩)
            (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩) ⟨q.1 / m, hdivlt⟩ ?_
          apply Fin.ext
          rw [bitAcrossCopiesEmb_val]
          have := Nat.div_add_mod q.1 m
          nlinarith
        · rw [dite_eq_right hrem]
          have hnotn : ¬q.1 < n := fun hlt => hrem (by
            rw [Nat.mod_eq_of_lt (by omega)]; exact hlt)
          rw [dite_eq_right hnotn]
      · rw [ite_eq_right hq9, dite_eq_right (by omega : ¬q.1 < n)]
    rw [ite_eq_left hoff, ite_eq_left rfl, List.map_map]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    dsimp only [Function.comp_apply]
    rw [hx₀_comp j, hcopyMat (x j)]
    have hyj : copiedInput9 h x ∘ bitAcrossCopiesEmb h n (Nat.le_add_right n a) j =
        fun _ : Fin 9 => x j := by
      funext c
      dsimp only [Function.comp_apply, copiedInput9]
      rw [bitAcrossCopiesEmb_val]
      have hlt : c.1 * m + j.1 < 9 * m := by have := c.isLt; have := j.isLt; nlinarith
      have hmod : (c.1 * m + j.1) % m = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left hlt, dite_eq_left (by omega : (c.1 * m + j.1) % m < n)]
      exact congrArg x (Fin.ext hmod)
    rw [hyj, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    by_cases hoff : ∀ q : Fin N,
        (∀ e ∈ (List.finRange n).map (bitAcrossCopiesEmb h n (Nat.le_add_right n a)),
          ∀ i, e i ≠ q) → y q = x₀ q
    · rw [ite_eq_left hoff, List.map_map]
      apply List.prod_eq_zero
      by_contra hnone
      apply hy; funext q
      by_cases hhit : ∃ (j : Fin n) (c : Fin 9),
          bitAcrossCopiesEmb h n (Nat.le_add_right n a) j c = q
      · obtain ⟨j, c, rfl⟩ := hhit
        have hnz : ((copyBit9 Ccnot).matrix : Matrix _ _ ℂ)
            (y ∘ bitAcrossCopiesEmb h n (Nat.le_add_right n a) j)
            (x₀ ∘ bitAcrossCopiesEmb h n (Nat.le_add_right n a) j) ≠ 0 := fun h0 =>
          hnone (List.mem_map.mpr ⟨j, List.mem_finRange j, h0⟩)
        rw [hx₀_comp j, hcopyMat (x j)] at hnz
        have hyj : y ∘ bitAcrossCopiesEmb h n (Nat.le_add_right n a) j = fun _ : Fin 9 => x j := by
          by_contra hne; exact hnz (ite_eq_right hne)
        have h1 := congrFun hyj c
        dsimp only [Function.comp_apply] at h1
        dsimp only [copiedInput9]
        rw [bitAcrossCopiesEmb_val]
        have hlt : c.1 * m + j.1 < 9 * m := by have := c.isLt; have := j.isLt; nlinarith
        have hmod : (c.1 * m + j.1) % m = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, ite_eq_left hlt, dite_eq_left (by omega : (c.1 * m + j.1) % m < n)]
        congr 1; exact Fin.ext hmod.symm
      · push Not at hhit
        have hnot : ∀ e ∈ (List.finRange n).map (bitAcrossCopiesEmb h n (Nat.le_add_right n a)),
            ∀ c, e c ≠ q := by
          intro e he c
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
          exact hhit j c
        rw [hoff q hnot]
        dsimp only [copiedInput9, x₀]
        by_cases hq9 : q.1 < 9 * m
        · rw [ite_eq_left hq9]
          by_cases hrem : q.1 % m < n
          · exfalso
            have hmpos : 0 < m := by omega
            have hdivlt : q.1 / m < 9 := by
              have := Nat.div_lt_of_lt_mul (by omega : q.1 < m * 9); omega
            refine hhit ⟨q.1 % m, hrem⟩ ⟨q.1 / m, hdivlt⟩ (Fin.ext ?_)
            rw [bitAcrossCopiesEmb_val]
            have := Nat.div_add_mod q.1 m
            nlinarith
          · rw [dite_eq_right hrem]
            have hnotn : ¬q.1 < n := fun hlt => hrem (by
              rw [Nat.mod_eq_of_lt (by omega)]; exact hlt)
            rw [dite_eq_right hnotn]
        · rw [ite_eq_right hq9, dite_eq_right (by omega : ¬q.1 < n)]
    · rw [ite_eq_right hoff]

/-! ### 9-Copy Majority Amplification Circuit and Exact Acceptance Formula -/

private theorem copyBlockEmb_pairwise (m N : ℕ) (h : 9 * m ≤ N) :
    ((List.finRange 9).map (copyBlockEmb m N h)).Pairwise
      (fun e₁ e₂ => ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂) := by
  refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 9)).map _ ?_
  intro c₁ c₂ hne i₁ i₂ heq
  have hv := congrArg Fin.val heq
  simp only [copyBlockEmb_val] at hv
  have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
  have h1 : (c₁.1 * m + i₁.1) / m = c₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i₁.isLt, zero_add]
  have h2 : (c₂.1 * m + i₂.1) / m = c₂.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i₂.isLt, zero_add]
  exact hne (Fin.ext (by rw [← h1, ← h2, hv]))

/-- Embedding for `Th_{9, 5}` (plus `aMaj` ancillas) into `9 * m + aMaj + 1` qubits:
target `0` maps to the very last qubit `9 * m + aMaj`, controls `1..9` map to qubit `outQ` of
copies `0..8`, and ancillas `10..10+aMaj-1` map to `9 * m .. 9 * m + aMaj - 1`. -/
def maj9Emb (m aMaj : ℕ) (outQ : Fin m) : Fin (10 + aMaj) ↪ Fin (9 * m + aMaj + 1) :=
  ⟨fun t =>
      if h0 : t.1 = 0 then ⟨9 * m + aMaj, by omega⟩
      else if h10 : t.1 < 10 then copyBlockEmb m (9 * m + aMaj + 1) (by omega)
        ⟨t.1 - 1, by omega⟩ outQ
      else ⟨9 * m + (t.1 - 10), by omega⟩,
    fun t₁ t₂ h => by
      dsimp only at h
      have hm : 0 < m := Nat.zero_lt_of_lt outQ.isLt
      by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h10, dite_eq_right h20] at h
        split_ifs at h with h2b
        · have hv := congrArg Fin.val h; simp only [copyBlockEmb_val] at hv
          have h2lt : t₂.1 - 1 < 9 := by omega
          have := outQ.isLt; nlinarith
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
      · rw [dite_eq_right h10, dite_eq_left h20] at h
        split_ifs at h with h1b
        · have hv := congrArg Fin.val h; simp only [copyBlockEmb_val] at hv
          have h1lt : t₁.1 - 1 < 9 := by omega
          have := outQ.isLt; nlinarith
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
      · rw [dite_eq_right h10, dite_eq_right h20] at h
        by_cases h1b : t₁.1 < 10 <;> by_cases h2b : t₂.1 < 10
        · rw [dite_eq_left h1b, dite_eq_left h2b] at h
          have hv := congrArg Fin.val h; simp only [copyBlockEmb_val] at hv
          have hd1 : ((t₁.1 - 1) * m + outQ.1) / m = t₁.1 - 1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt outQ.isLt, zero_add]
          have hd2 : ((t₂.1 - 1) * m + outQ.1) / m = t₂.1 - 1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt outQ.isLt, zero_add]
          have hsub : t₁.1 - 1 = t₂.1 - 1 := by rw [← hd1, ← hd2, hv]
          exact Fin.ext (by omega)
        · rw [dite_eq_left h1b, dite_eq_right h2b] at h
          have hv := congrArg Fin.val h; simp only [copyBlockEmb_val] at hv
          have h1lt : t₁.1 - 1 < 9 := by omega
          have := outQ.isLt; nlinarith
        · rw [dite_eq_right h1b, dite_eq_left h2b] at h
          have hv := congrArg Fin.val h; simp only [copyBlockEmb_val] at hv
          have h2lt : t₂.1 - 1 < 9 := by omega
          have := outQ.isLt; nlinarith
        · rw [dite_eq_right h1b, dite_eq_right h2b] at h
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem maj9Emb_apply (m aMaj : ℕ) (outQ : Fin m) (t : Fin (10 + aMaj)) :
    maj9Emb m aMaj outQ t =
      if h0 : t.1 = 0 then ⟨9 * m + aMaj, by omega⟩
      else if h10 : t.1 < 10 then copyBlockEmb m (9 * m + aMaj + 1) (by omega)
        ⟨t.1 - 1, by omega⟩ outQ
      else ⟨9 * m + (t.1 - 10), by omega⟩ := rfl

/-- Amplify a circuit `C` on `m = n + a` qubits (reading designated output qubit `outQ : Fin m`)
by running 9 independent copies in parallel and taking their majority `Th_{9, 5}` onto the last
qubit `Fin.last (9 * m + aMaj)`. -/
def amplifyNineCopies {n a aMaj : ℕ} (Ccnot : LayeredCircuit 2) (Cmaj : LayeredCircuit (10 + aMaj))
    (C : LayeredCircuit (n + a)) (outQ : Fin (n + a)) :
    LayeredCircuit (9 * (n + a) + aMaj + 1) :=
  let m := n + a
  let N := 9 * m + aMaj + 1
  let copyC := copyInput9 (m := m) (N := N) (by omega) Ccnot n (Nat.le_add_right n a)
  let parC := LayeredCircuit.parallelCopies C
    ((List.finRange 9).map (copyBlockEmb m N (by omega)))
    (copyBlockEmb_pairwise m N (by omega))
  let majC := Cmaj.mapWires (maj9Emb m aMaj outQ)
  LayeredCircuit.seq [copyC, parC, majC]

theorem depth_amplifyNineCopies_le {n a aMaj : ℕ} (Ccnot : LayeredCircuit 2)
    (Cmaj : LayeredCircuit (10 + aMaj)) (C : LayeredCircuit (n + a)) (outQ : Fin (n + a)) :
    (amplifyNineCopies Ccnot Cmaj C outQ).depth ≤ 4 * Ccnot.depth + C.depth + Cmaj.depth := by
  simp only [amplifyNineCopies, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires _ Cmaj]
  have h1 := depth_copyInput9_le (m := n + a) (N := 9 * (n + a) + aMaj + 1) (by omega)
    Ccnot n (Nat.le_add_right n a)
  have h2 := LayeredCircuit.depth_parallelCopies_le C
    ((List.finRange 9).map (copyBlockEmb (n + a) (9 * (n + a) + aMaj + 1) (by omega)))
    (copyBlockEmb_pairwise _ _ _)
  omega

theorem size_amplifyNineCopies {n a aMaj : ℕ} (Ccnot : LayeredCircuit 2)
    (Cmaj : LayeredCircuit (10 + aMaj)) (C : LayeredCircuit (n + a)) (outQ : Fin (n + a)) :
    (amplifyNineCopies Ccnot Cmaj C outQ).size =
      n * (8 * Ccnot.size) + 9 * C.size + Cmaj.size := by
  simp only [amplifyNineCopies, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_mapWires _ Cmaj,
    size_copyInput9 _ Ccnot, LayeredCircuit.size_parallelCopies C, List.length_map,
    List.length_finRange]
  ring

theorem isOver_amplifyNineCopies {n a aMaj : ℕ} {B : Set (Σ k, Gate k)}
    {Ccnot : LayeredCircuit 2} {Cmaj : LayeredCircuit (10 + aMaj)} {C : LayeredCircuit (n + a)}
    (h1 : Ccnot.IsOver B) (h2 : Cmaj.IsOver B) (h3 : C.IsOver B) (outQ : Fin (n + a)) :
    (amplifyNineCopies Ccnot Cmaj C outQ).IsOver B := by
  refine LayeredCircuit.isOver_seq fun D hD => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact isOver_copyInput9 _ h1 _ _
  · exact LayeredCircuit.isOver_parallelCopies h3 _ _
  · exact LayeredCircuit.isOver_mapWires _ h2

/-- Algebraic identity: summing `∏ i : Fin 9, (if i ∈ A then p else 1 - p)` over all subsets
`A ⊆ Fin 9` of size at least `5` equals `maj9Poly p`. -/
private theorem sum_powerset_ge5_eq_maj9Poly (p : ℝ) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 9) => 5 ≤ A.card),
        ∏ i : Fin 9, (if i ∈ A then p else 1 - p)) = maj9Poly p := by
  have hterm (A : Finset (Fin 9)) :
      (∏ i : Fin 9, (if i ∈ A then p else 1 - p)) = p ^ A.card * (1 - p) ^ (9 - A.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 9 => i ∈ A)]
    have hf1 : Finset.univ.filter (fun i : Fin 9 => i ∈ A) = A := by ext i; simp
    have hf2 : Finset.univ.filter (fun i : Fin 9 => i ∉ A) = Aᶜ := by ext i; simp
    rw [hf1, hf2]
    have hp1 : (∏ i ∈ A, (if i ∈ A then p else 1 - p)) = p ^ A.card := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left hi, Finset.prod_const]
    have hp2 : (∏ i ∈ Aᶜ, (if i ∈ A then p else 1 - p)) = (1 - p) ^ (9 - A.card) := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi),
        Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [hp1, hp2]
  rw [Finset.sum_congr rfl fun A _ => hterm A]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 5 9) (fun A hA => by
    rw [Finset.mem_Icc]
    exact ⟨(Finset.mem_filter.mp hA).2, by simpa using Finset.card_le_univ A⟩)]
  rw [maj9Poly]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfib : (Finset.univ.filter (fun A : Finset (Fin 9) => 5 ≤ A.card)).filter
      (fun A => A.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin 9)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨hc ▸ (Finset.mem_Icc.mp hk).1, hc⟩⟩
  rw [hfib, Finset.sum_congr rfl fun A hA => by
    rw [(Finset.mem_powersetCard.mp hA).2], Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Exact acceptance probability of `amplifyNineCopies` measured on the last qubit equals
`maj9Poly p`, where `p` is the probability that `C` outputs `|1⟩` on `outQ`. -/
theorem acceptProb_amplifyNineCopies {n a aMaj : ℕ} {Ccnot : LayeredCircuit 2}
    (hCNOT : Ccnot.matrix = Gate.cnot) {Cmaj : LayeredCircuit (10 + aMaj)}
    (hMaj : ExactImplements (thresholdGate 9 5) Cmaj)
    (C : LayeredCircuit (n + a)) (outQ : Fin (n + a)) (x : Fin n → Bool) :
    measureProb ((amplifyNineCopies Ccnot Cmaj C outQ).eval
          (ket (fun q : Fin (9 * (n + a) + aMaj + 1) =>
            if hq : q.1 < n then x ⟨q.1, hq⟩ else false)))
        (Finset.univ.filter fun y : Fin (9 * (n + a) + aMaj + 1) → Bool =>
          y ⟨9 * (n + a) + aMaj, by omega⟩ = true) =
      maj9Poly (measureProb (C.eval (ket (inputPad n a x)))
        (Finset.univ.filter fun w : Fin (n + a) → Bool => w outQ = true)) := by
  let m := n + a
  let N := 9 * m + aMaj + 1
  have hmpos : 0 < m := Nat.zero_lt_of_lt outQ.isLt
  have h9le : 9 * m ≤ N := by omega
  let φ : Qubits m := C.eval (ket (inputPad n a x))
  let p : ℝ := measureProb φ (Finset.univ.filter fun w : Fin m → Bool => w outQ = true)
  -- Step 1: evaluate copyC and parC
  let parC := LayeredCircuit.parallelCopies C
    ((List.finRange 9).map (copyBlockEmb m N h9le))
    (copyBlockEmb_pairwise m N h9le)
  let Φ : Qubits N := parC.eval (ket (copiedInput9 h9le x))
  have hΦ_apply (y : Fin N → Bool) :
      Φ.ofLp y = if ∀ q : Fin N, 9 * m ≤ q.1 → y q = false then
        ∏ c : Fin 9, φ.ofLp (y ∘ copyBlockEmb m N h9le c) else 0 := by
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_parallelCopies]
    have hcov : (∀ q : Fin N,
          (∀ e ∈ (List.finRange 9).map (copyBlockEmb m N h9le), ∀ i, e i ≠ q) →
            y q = copiedInput9 h9le x q) ↔
        ∀ q : Fin N, 9 * m ≤ q.1 → y q = false := by
      constructor
      · intro h q hq
        have hnot : ∀ e ∈ (List.finRange 9).map (copyBlockEmb m N h9le), ∀ i, e i ≠ q := by
          intro e he i hi
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
          have hv := congrArg Fin.val hi
          simp only [copyBlockEmb_val] at hv
          have := c.isLt; have := i.isLt; nlinarith
        have hres := h q hnot
        dsimp only [copiedInput9] at hres
        rwa [ite_eq_right (not_lt.mpr hq)] at hres
      · intro h q hnot
        have hqge : 9 * m ≤ q.1 := by
          by_contra hlt
          push Not at hlt
          have hdivlt : q.1 / m < 9 := by
            have := Nat.div_lt_of_lt_mul (by omega : q.1 < m * 9); omega
          refine hnot (copyBlockEmb m N h9le ⟨q.1 / m, hdivlt⟩)
            (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩) ⟨q.1 % m, Nat.mod_lt _ hmpos⟩ ?_
          apply Fin.ext; simp only [copyBlockEmb_val]
          have := Nat.div_add_mod q.1 m; nlinarith
        rw [h q hqge]; dsimp only [copiedInput9]; rw [ite_eq_right (not_lt.mpr hqge)]
    rw [if_congr hcov rfl rfl]
    split_ifs
    · rw [List.map_map, ← List.prod_toFinset _ (List.nodup_finRange 9)]
      have htf : (List.finRange 9).toFinset = Finset.univ := by ext c; simp
      rw [htf]
      refine Finset.prod_congr rfl fun c _ => ?_
      dsimp only [Function.comp_apply]
      have hcomp : copiedInput9 h9le x ∘ copyBlockEmb m N h9le c = inputPad n a x := by
        funext i
        dsimp only [Function.comp_apply, copiedInput9]
        rw [copyBlockEmb_val, inputPad_apply]
        have hc := Nat.mul_le_mul_right (n + a) c.isLt
        rw [Nat.succ_mul] at hc
        have hlt : c.1 * m + i.1 < 9 * (n + a) := by
          change c.1 * (n + a) + i.1 < 9 * (n + a); have := i.isLt; omega
        have hmod : (c.1 * m + i.1) % (n + a) = i.1 := by
          change (c.1 * (n + a) + i.1) % (n + a) = i.1
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        rw [ite_eq_left hlt]
        by_cases hi : i.1 < n
        · rw [dite_eq_left (by omega : (c.1 * m + i.1) % (n + a) < n), dite_eq_left hi]
          exact congrArg x (Fin.ext hmod)
        · rw [dite_eq_right (by omega : ¬(c.1 * m + i.1) % (n + a) < n), dite_eq_right hi]
      rw [hcomp, ← LayeredCircuit.eval_ket_apply]
    · rfl
  -- Step 2: evaluate majC via exactImplements_mapWires
  have hΦ_zero : ∀ y : Fin N → Bool,
      (∃ j : Fin aMaj, y (maj9Emb m aMaj outQ (Fin.natAdd 10 j)) = true) → Φ.ofLp y = 0 := by
    intro y ⟨j, hj⟩
    rw [hΦ_apply]
    refine ite_eq_right fun hall => ?_
    have hqge : 9 * m ≤ (maj9Emb m aMaj outQ (Fin.natAdd 10 j)).1 := by
      rw [maj9Emb_apply]
      have h1 : (Fin.natAdd 10 j).1 ≠ 0 := by simp
      have h2 : ¬(Fin.natAdd 10 j).1 < 10 := by simp
      rw [dite_eq_right h1, dite_eq_right h2]; dsimp only; omega
    have := hall _ hqge
    rw [hj] at this; exact Bool.noConfusion this
  have hseq_eval : (amplifyNineCopies Ccnot Cmaj C outQ).eval
        (ket (fun q : Fin N => if hq : q.1 < n then x ⟨q.1, hq⟩ else false)) =
      (⟨10, thresholdGate 9 5, (firstEmb 10 aMaj).trans (maj9Emb m aMaj outQ)⟩ : PlacedGate N).eval
        Φ := by
    simp only [amplifyNineCopies, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    rw [eval_copyInput9_ket h9le hCNOT x]
    exact exactImplements_mapWires hMaj (maj9Emb m aMaj outQ) hΦ_zero
  rw [hseq_eval]
  -- Step 3: compute the amplitudes after thresholdGate 9 5
  let e10 : Fin 10 ↪ Fin N := (firstEmb 10 aMaj).trans (maj9Emb m aMaj outQ)
  let qLast : Fin N := ⟨9 * m + aMaj, by omega⟩
  have hqLast_val : qLast.1 = 9 * m + aMaj := rfl
  have he10_zero : e10 0 = qLast := by
    ext
    rw [show e10 0 = maj9Emb m aMaj outQ (firstEmb 10 aMaj 0) from rfl, firstEmb_apply,
      maj9Emb_apply]
    simp [qLast]
  have he10_succ (c : Fin 9) : e10 c.succ = copyBlockEmb m N h9le c outQ := by
    ext
    rw [show e10 c.succ = maj9Emb m aMaj outQ (firstEmb 10 aMaj c.succ) from rfl, firstEmb_apply,
      maj9Emb_apply]
    have h1 : (Fin.castAdd aMaj c.succ).1 ≠ 0 := by simp
    have h2 : (Fin.castAdd aMaj c.succ).1 < 10 := by simp; omega
    rw [dite_eq_right h1, dite_eq_left h2]
    simp [copyBlockEmb_val]
  let majPred (y : Fin N → Bool) : Bool :=
    decide (5 ≤ hammingWeight (fun c : Fin 9 => y (copyBlockEmb m N h9le c outQ)))
  have hgate_apply (y : Fin N → Bool) (hyLast : y qLast = true) :
      ((⟨10, thresholdGate 9 5, e10⟩ : PlacedGate N).eval Φ).ofLp y =
        if (∀ q : Fin N, 9 * m ≤ q.1 → q ≠ qLast → y q = false) ∧ majPred y = true then
          ∏ c : Fin 9, φ.ofLp (y ∘ copyBlockEmb m N h9le c)
        else 0 := by
    let z₀ : Fin N → Bool := Function.update y qLast false
    rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
    have hterm_eq (z : Fin N → Bool) :
        ((⟨10, thresholdGate 9 5, e10⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) y z * Φ.ofLp z =
          if z = z₀ ∧ majPred y = true then Φ.ofLp z₀ else 0 := by
      rw [PlacedGate.matrix_apply, thresholdGate_apply]
      by_cases hcond : (∀ q, (¬∃ i, e10 i = q) → y q = z q) ∧
          y ∘ e10 = Function.update (z ∘ e10) 0
            ((z ∘ e10) 0 ^^ decide (5 ≤ hammingWeight (tailBits (z ∘ e10))))
      · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, one_mul]
        have htail_eq : tailBits (z ∘ e10) = fun c : Fin 9 => y (copyBlockEmb m N h9le c outQ) := by
          funext c
          have h1 := congrFun hcond.2 c.succ
          simp only [Function.comp_apply, Function.update_apply, Fin.succ_ne_zero, ↓reduceIte,
            he10_succ] at h1
          simpa [tailBits_apply, he10_succ] using h1.symm
        have hmaj_eq : decide (5 ≤ hammingWeight (tailBits (z ∘ e10))) = majPred y := by
          rw [htail_eq]
        have hz_agree : ∀ q : Fin N, q ≠ qLast → z q = y q := by
          intro q hq
          by_cases he : ∃ i : Fin 10, e10 i = q
          · obtain ⟨i, rfl⟩ := he
            revert hq
            refine Fin.cases ?_ ?_ i
            · intro hq; exact absurd he10_zero hq
            · intro c _
              have h1 := congrFun hcond.2 c.succ
              simp only [Function.comp_apply, Function.update_apply, Fin.succ_ne_zero,
                ↓reduceIte] at h1
              exact h1.symm
          · exact (hcond.1 q he).symm
        by_cases hzLast : z qLast = false
        · have hzz0 : z = z₀ := by
            funext q
            by_cases hq : q = qLast
            · subst hq; simp [z₀, hzLast]
            · simp [z₀, hq, hz_agree q hq]
          have h0 := congrFun hcond.2 0
          simp only [Function.comp_apply, Function.update_self, he10_zero, hyLast, hzLast,
            Bool.false_xor, hmaj_eq] at h0
          rw [hzz0, ite_eq_left ⟨rfl, h0.symm⟩]
        · have hztrue : z qLast = true := Bool.eq_true_of_not_eq_false hzLast
          have hnot : ¬(z = z₀ ∧ majPred y = true) := fun hc => by
            have := congrFun hc.1 qLast; simp [z₀, hztrue] at this
          rw [ite_eq_right hnot, hΦ_apply]
          refine ite_eq_right fun hall => ?_
          have := hall qLast (by dsimp [qLast]; omega)
          rw [hztrue] at this; exact Bool.noConfusion this
      · have hzeroL : (if ∀ q, (¬∃ i, e10 i = q) → y q = z q then
            if y ∘ e10 = Function.update (z ∘ e10) 0
              ((z ∘ e10) 0 ^^ decide (5 ≤ hammingWeight (tailBits (z ∘ e10))))
            then (1 : ℂ) else 0 else 0) * Φ.ofLp z = 0 := by
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hcond
          · simp
          · simp
        rw [hzeroL]
        refine (ite_eq_right fun ⟨hzz0, hmp⟩ => hcond ⟨?_, ?_⟩).symm
        · intro q hq
          have hqne : q ≠ qLast := fun h => hq ⟨0, he10_zero.trans h.symm⟩
          rw [hzz0]; simp [z₀, hqne]
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp only [Function.comp_apply, Function.update_self, he10_zero, hzz0, z₀,
              Function.update_self, Bool.false_xor, hyLast]
            have htail : tailBits (Function.update y qLast false ∘ e10) =
                fun c : Fin 9 => y (copyBlockEmb m N h9le c outQ) := by
              funext c
              have hne : copyBlockEmb m N h9le c outQ ≠ qLast := fun h => by
                have hv := congrArg Fin.val h
                rw [copyBlockEmb_val, hqLast_val] at hv
                have hc := Nat.mul_le_mul_right m c.isLt
                rw [Nat.succ_mul] at hc
                have := outQ.isLt; omega
              simp [tailBits_apply, he10_succ, hne]
            rw [htail]; exact hmp.symm
          · intro c
            have hne : copyBlockEmb m N h9le c outQ ≠ qLast := fun h => by
              have hv := congrArg Fin.val h
              rw [copyBlockEmb_val, hqLast_val] at hv
              have hc := Nat.mul_le_mul_right m c.isLt
              rw [Nat.succ_mul] at hc
              have := outQ.isLt; omega
            simp [Function.update_apply, Fin.succ_ne_zero, hzz0, z₀, he10_succ, hne]
    rw [Finset.sum_congr rfl fun z _ => hterm_eq z, Finset.sum_eq_single z₀]
    · by_cases hmp : majPred y = true
      · rw [ite_eq_left ⟨rfl, hmp⟩, hΦ_apply]
        have hcond_iff : (∀ q : Fin N, 9 * m ≤ q.1 → z₀ q = false) ↔
            (∀ q : Fin N, 9 * m ≤ q.1 → q ≠ qLast → y q = false) ∧ majPred y = true := by
          constructor
          · intro h
            refine ⟨fun q hq hne => ?_, hmp⟩
            have := h q hq; simpa [z₀, hne] using this
          · rintro ⟨h, _⟩ q hq
            by_cases hql : q = qLast
            · subst hql; simp [z₀]
            · simp [z₀, hql, h q hq hql]
        rw [if_congr hcond_iff rfl rfl]
        split_ifs
        · refine Finset.prod_congr rfl fun c _ => ?_
          exact congrArg φ.ofLp (funext fun j => by
            have hne : copyBlockEmb m N h9le c j ≠ qLast := fun h => by
              have hv := congrArg Fin.val h; rw [copyBlockEmb_val, hqLast_val] at hv
              have := c.isLt; have := j.isLt; nlinarith
            simp [z₀, hne])
        · rfl
      · rw [ite_eq_right (fun hc => hmp hc.2), ite_eq_right (fun hc => hmp hc.2)]
    · intro z _ hz; rw [ite_eq_right (fun hc => hz hc.1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 4: factor the measureProb sum over the 9 independent blocks
  simp only [measureProb]
  have hsum1 : (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y qLast = true),
      ‖((⟨10, thresholdGate 9 5, e10⟩ : PlacedGate N).eval Φ).ofLp y‖ ^ 2) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool =>
          y qLast = true ∧ (∀ q : Fin N, 9 * m ≤ q.1 → q ≠ qLast → y q = false) ∧
            majPred y = true),
        ∏ c : Fin 9, ‖φ.ofLp (y ∘ copyBlockEmb m N h9le c)‖ ^ 2 := by
    have hstep : ∀ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y qLast = true),
        ‖((⟨10, thresholdGate 9 5, e10⟩ : PlacedGate N).eval Φ).ofLp y‖ ^ 2 =
          if (∀ q : Fin N, 9 * m ≤ q.1 → q ≠ qLast → y q = false) ∧ majPred y = true then
            ∏ c : Fin 9, ‖φ.ofLp (y ∘ copyBlockEmb m N h9le c)‖ ^ 2
          else 0 := by
      intro y hy
      rw [hgate_apply y (Finset.mem_filter.mp hy).2]
      split_ifs
      · rw [norm_prod, Finset.prod_pow]
      · simp
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_filter]
  rw [hsum1]
  -- Biject surviving `y : Fin N → Bool` with `z : Fin 9 → (Fin m → Bool)` having `≥ 5` outputs
  let pack : (Fin 9 → (Fin m → Bool)) → (Fin N → Bool) := fun z q =>
    if hq : q.1 < 9 * m then
      z ⟨q.1 / m, by have := Nat.div_lt_of_lt_mul (by omega : q.1 < m * 9); omega⟩
        ⟨q.1 % m, Nat.mod_lt _ hmpos⟩
    else if q = qLast then true else false
  let unpack : (Fin N → Bool) → (Fin 9 → (Fin m → Bool)) :=
    fun y c => y ∘ copyBlockEmb m N h9le c
  have hsum2 : (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool =>
        y qLast = true ∧ (∀ q : Fin N, 9 * m ≤ q.1 → q ≠ qLast → y q = false) ∧
          majPred y = true),
        ∏ c : Fin 9, ‖φ.ofLp (y ∘ copyBlockEmb m N h9le c)‖ ^ 2) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin 9 → (Fin m → Bool) =>
          5 ≤ (Finset.univ.filter fun c : Fin 9 => z c outQ = true).card),
        ∏ c : Fin 9, ‖φ.ofLp (z c)‖ ^ 2 := by
    refine Finset.sum_bij (fun y _ => unpack y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hm := of_decide_eq_true hy.2.2
      simpa only [hammingWeight_eq, unpack, Function.comp_apply] using hm
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext q
      by_cases hq : q.1 < 9 * m
      · have hdivlt : q.1 / m < 9 := by
          have := Nat.div_lt_of_lt_mul (by omega : q.1 < m * 9); omega
        have hqeq : q = copyBlockEmb m N h9le ⟨q.1 / m, hdivlt⟩ ⟨q.1 % m, Nat.mod_lt _ hmpos⟩ := by
          apply Fin.ext; simp only [copyBlockEmb_val]
          have := Nat.div_add_mod q.1 m; nlinarith
        conv_lhs => rw [hqeq]
        conv_rhs => rw [hqeq]
        exact congrFun (congrFun heq ⟨q.1 / m, hdivlt⟩) ⟨q.1 % m, Nat.mod_lt _ hmpos⟩
      · by_cases hql : q = qLast
        · subst hql; rw [hy₁.1, hy₂.1]
        · rw [hy₁.2.1 q (not_lt.mp hq) hql, hy₂.2.1 q (not_lt.mp hq) hql]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hup : unpack (pack z) = z := by
        funext c j
        dsimp only [unpack, Function.comp_apply, pack]
        have hlt : (copyBlockEmb m N h9le c j).1 < 9 * m := by
          rw [copyBlockEmb_val]
          have hc := Nat.mul_le_mul_right m c.isLt
          rw [Nat.succ_mul] at hc
          have := j.isLt; omega
        rw [dite_eq_left hlt]
        have hdiv : (copyBlockEmb m N h9le c j).1 / m = c.1 := by
          rw [copyBlockEmb_val, Nat.add_comm, Nat.add_mul_div_right _ _ hmpos,
            Nat.div_eq_of_lt j.isLt, zero_add]
        have hmod : (copyBlockEmb m N h9le c j).1 % m = j.1 := by
          rw [copyBlockEmb_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hc : (⟨(copyBlockEmb m N h9le c j).1 / m, by
            have := Nat.div_lt_of_lt_mul (by omega : (copyBlockEmb m N h9le c j).1 < m * 9);
            omega⟩ : Fin 9) = c := Fin.ext hdiv
        have hj : (⟨(copyBlockEmb m N h9le c j).1 % m, Nat.mod_lt _ hmpos⟩ : Fin m) = j :=
          Fin.ext hmod
        rw [hc, hj]
      refine ⟨pack z, ?_, hup⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [pack, qLast]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      · intro q hq hne; dsimp only [pack]; rw [dite_eq_right (not_lt.mpr hq), ite_eq_right hne]
      · dsimp only [majPred]
        refine decide_eq_true ?_
        have hsame : (fun c : Fin 9 => pack z (copyBlockEmb m N h9le c outQ)) =
            fun c : Fin 9 => z c outQ := funext fun c => congrFun (congrFun hup c) outQ
        rw [hsame, hammingWeight_eq]
        exact hz
    · intro y _; rfl
  rw [hsum2]
  -- Group `z` by the subset `A = {c : Fin 9 | z c outQ = true}`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun z : Fin 9 → (Fin m → Bool) => Finset.univ.filter fun c : Fin 9 => z c outQ = true)
    (t := Finset.univ.filter fun A : Finset (Fin 9) => 5 ≤ A.card)
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)]
  change _ = maj9Poly p
  rw [← sum_powerset_ge5_eq_maj9Poly p]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h1mp : measureProb φ (Finset.univ.filter fun w : Fin m → Bool => w outQ ≠ true) = 1 - p := by
    have hcompl : (Finset.univ.filter fun w : Fin m → Bool => w outQ ≠ true) =
        (Finset.univ.filter fun w : Fin m → Bool => w outQ = true)ᶜ := by
      ext w; simp
    rw [hcompl, measureProb_compl]
    have hnorm : ‖φ‖ = 1 := by dsimp only [φ]; rw [C.norm_eval, norm_ket]
    rw [hnorm, one_pow]
  have hfib_eq : (Finset.univ.filter (fun z : Fin 9 → (Fin m → Bool) =>
      5 ≤ (Finset.univ.filter fun c : Fin 9 => z c outQ = true).card)).filter
      (fun z => (Finset.univ.filter fun c : Fin 9 => z c outQ = true) = A) =
      Fintype.piFinset fun c : Fin 9 =>
        if c ∈ A then Finset.univ.filter (fun w : Fin m → Bool => w outQ = true)
        else Finset.univ.filter (fun w : Fin m → Bool => w outQ ≠ true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, rfl⟩ c
      by_cases hc : z c outQ = true
      · simp [hc]
      · simp [hc]
    · intro hz
      have heqA : (Finset.univ.filter fun c : Fin 9 => z c outQ = true) = A := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hzc := hz c
        by_cases hc : c ∈ A
        · rw [ite_eq_left hc] at hzc
          exact ⟨fun _ => hc, fun _ => (Finset.mem_filter.mp hzc).2⟩
        · rw [ite_eq_right hc] at hzc
          exact ⟨fun h => absurd h (Finset.mem_filter.mp hzc).2, fun h => absurd h hc⟩
      exact ⟨heqA ▸ (Finset.mem_filter.mp hA).2, heqA⟩
  rw [hfib_eq, ← Finset.prod_univ_sum (f := fun (_ : Fin 9) (w : Fin m → Bool) => ‖φ.ofLp w‖ ^ 2)]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact h1mp

/-! ### Bounded-Error Class Inclusion via Approximate Gate Simulation -/

/-- If `B₂` supports zero-ancilla `CNOT` and exact `Th_{9, 5}`, and every gate `(k, U) ∈ B₁` can
be `(1 / (prec + 1))`-approximately simulated over `B₂` in constant depth `dMax` with size and
ancillas polynomially bounded in `k` and `prec`,
  then `BoundedErrorClass B₁ i ⊆ BoundedErrorClass B₂ i`. -/
theorem boundedErrorClass_subset_of_approx_gate_sim {B₁ B₂ : Set (Σ k, Gate k)}
    (hCNOT : HasCNOT B₂) (hMaj9 : HasMaj9 B₂) (dMax : ℕ)
    (Cs ks1 ks2 Ca ka1 ka2 : ℕ)
    (hsim : ∀ {k : ℕ} (U : Gate k), (⟨k, U⟩ : Σ k, Gate k) ∈ B₁ → ∀ prec : ℕ,
      ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
        a ≤ Ca * (k + 1) ^ ka1 * (prec + 1) ^ ka2 ∧
        C.depth ≤ dMax ∧
        C.size ≤ Cs * (k + 1) ^ ks1 * (prec + 1) ^ ks2 ∧
        C.IsOver B₂ ∧
        ApproxImplements U C (1 / ((prec : ℝ) + 1)))
    (i : ℕ) :
    BoundedErrorClass B₁ i ⊆ BoundedErrorClass B₂ i := by
  classical
  obtain ⟨Ccnot, hCcnotB, hCcnotM⟩ := hasCNOT_iff.mp hCNOT
  obtain ⟨aMaj, Cmaj, hCmajB, hCmajEx⟩ := hasMaj9_iff.mp hMaj9
  intro L hL
  obtain ⟨F, hRes, hComp⟩ := mem_boundedErrorClass_iff.mp hL
  obtain ⟨hOver, hAnc, hSize, dF, hdF⟩ := inResourceBound_iff.mp hRes
  let width : ℕ → ℕ := fun n => n + F.ancilla n
  let prec : ℕ → ℕ := fun n => 30 * ((F.circuit n).size + 1) - 1
  have hprec_succ (n : ℕ) : prec n + 1 = 30 * ((F.circuit n).size + 1) := by
    dsimp only [prec]; omega
  let aMax : ℕ → ℕ := fun n => Ca * (width n + 1) ^ ka1 * (prec n + 1) ^ ka2
  let sMax : ℕ → ℕ := fun n => Cs * (width n + 1) ^ ks1 * (prec n + 1) ^ ks2
  let simAt (n : ℕ) : GateSimSpec {g ∈ B₁ | g.1 ≤ width n} B₂ dMax (sMax n) (aMax n)
      (1 / ((prec n : ℝ) + 1)) :=
    { anc := fun {k} U h => (hsim U h.1 (prec n)).choose
      circ := fun {k} U h => (hsim U h.1 (prec n)).choose_spec.choose
      anc_le := fun {k} U h =>
        (hsim U h.1 (prec n)).choose_spec.choose_spec.1.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) _)))
      depth_le := fun {k} U h => (hsim U h.1 (prec n)).choose_spec.choose_spec.2.1
      size_le := fun {k} U h =>
        (hsim U h.1 (prec n)).choose_spec.choose_spec.2.2.1.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) _)))
      isOver := fun {k} U h => (hsim U h.1 (prec n)).choose_spec.choose_spec.2.2.2.1
      approx := fun {k} U h => (hsim U h.1 (prec n)).choose_spec.choose_spec.2.2.2.2 }
  have hOverW (n : ℕ) : (F.circuit n).IsOver {g ∈ B₁ | g.1 ≤ width n} := by
    rw [LayeredCircuit.isOver_iff]
    intro L' hL' g hg
    refine ⟨(LayeredCircuit.isOver_iff.mp (hOver n)) L' hL' g hg, ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g.wires g.wires.injective
  let extra (n : ℕ) : ℕ := (F.circuit n).size * aMax n
  let aSub (n : ℕ) : ℕ := F.ancilla n + extra n
  let mSub (n : ℕ) : ℕ := n + aSub n
  let totalAnc (n : ℕ) : ℕ := 8 * n + 9 * aSub n + aMaj + 1
  have hwidth_eq (n : ℕ) : 9 * mSub n + aMaj + 1 = n + totalAnc n := by
    dsimp only [mSub, totalAnc]; ring
  let simCirc (n : ℕ) : LayeredCircuit (mSub n) :=
    (substituteLayered (simAt n) (F.circuit n) (hOverW n)).mapWires
      (finCongr (add_assoc n (F.ancilla n) (extra n))).toEmbedding
  let buildCirc (n : ℕ) : LayeredCircuit (n + totalAnc n) :=
    if hn : 1 ≤ n then
      let outQ : Fin (mSub n) := ⟨width n - 1, by dsimp only [mSub, aSub, width]; omega⟩
      (amplifyNineCopies Ccnot Cmaj (simCirc n) outQ).mapWires
        (finCongr (hwidth_eq n)).toEmbedding
    else LayeredCircuit.empty _
  let F' : QuantumCircuitFamily := ⟨totalAnc, buildCirc⟩
  have hWidthP : IsPolyBounded width := isPolyBounded_add isPolyBounded_id hAnc
  have hPrecP : IsPolyBounded (fun n => prec n + 1) := by
    refine isPolyBounded_mono (fun n => by rw [hprec_succ n]) ?_
    exact isPolyBounded_mul (isPolyBounded_const 30)
      (isPolyBounded_add hSize (isPolyBounded_const 1))
  have haMaxP : IsPolyBounded aMax :=
    isPolyBounded_mul
      (isPolyBounded_comp (f := fun m => Ca * (m + 1) ^ ka1)
        (isPolyBounded_iff.mpr ⟨Ca, ka1, fun _ => le_rfl⟩) hWidthP)
      (isPolyBounded_mono (fun n => Nat.pow_le_pow_left (Nat.le_succ _) ka2)
        (isPolyBounded_comp (f := fun m => (m + 1) ^ ka2)
          (isPolyBounded_iff.mpr ⟨1, ka2, fun _ => by simp⟩) hPrecP))
  have hsMaxP : IsPolyBounded sMax :=
    isPolyBounded_mul
      (isPolyBounded_comp (f := fun m => Cs * (m + 1) ^ ks1)
        (isPolyBounded_iff.mpr ⟨Cs, ks1, fun _ => le_rfl⟩) hWidthP)
      (isPolyBounded_mono (fun n => Nat.pow_le_pow_left (Nat.le_succ _) ks2)
        (isPolyBounded_comp (f := fun m => (m + 1) ^ ks2)
          (isPolyBounded_iff.mpr ⟨1, ks2, fun _ => by simp⟩) hPrecP))
  have haSubP : IsPolyBounded aSub := isPolyBounded_add hAnc (isPolyBounded_mul hSize haMaxP)
  refine mem_boundedErrorClass_iff.mpr ⟨F', inResourceBound_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    dsimp only [F', buildCirc]
    split_ifs
    · exact LayeredCircuit.isOver_mapWires _
        (isOver_amplifyNineCopies hCcnotB hCmajB
          (LayeredCircuit.isOver_mapWires _ (isOver_substituteLayered _ _ _)) _)
    · exact LayeredCircuit.isOver_empty B₂ _
  · exact isPolyBounded_add
      (isPolyBounded_add
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 8) isPolyBounded_id)
          (isPolyBounded_mul (isPolyBounded_const 9) haSubP))
        (isPolyBounded_const aMaj))
      (isPolyBounded_const 1)
  · refine isPolyBounded_mono (fun n => ?_)
      (isPolyBounded_add
        (isPolyBounded_add
          (isPolyBounded_mul isPolyBounded_id (isPolyBounded_const (8 * Ccnot.size)))
          (isPolyBounded_mul (isPolyBounded_const 9) (isPolyBounded_mul hSize hsMaxP)))
        (isPolyBounded_const Cmaj.size))
    change (buildCirc n).size ≤ _
    dsimp only [buildCirc]
    split_ifs
    · rw [LayeredCircuit.size_mapWires, size_amplifyNineCopies, LayeredCircuit.size_mapWires]
      have hle := size_substituteLayered_le (simAt n) (F.circuit n) (hOverW n)
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hle) _) _
    · simp
  · refine ⟨4 * Ccnot.depth + dF * dMax + Cmaj.depth, fun n => ?_⟩
    change (buildCirc n).depth ≤ _
    dsimp only [buildCirc]
    have hpow : 1 ≤ (Nat.log 2 (n + 1) + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
    split_ifs
    · rw [LayeredCircuit.depth_mapWires]
      have h1 := depth_amplifyNineCopies_le Ccnot Cmaj (simCirc n)
        ⟨width n - 1, by dsimp only [mSub, aSub, width]; omega⟩
      have h2 : (simCirc n).depth ≤ dF * (Nat.log 2 (n + 1) + 1) ^ i * dMax := by
        rw [LayeredCircuit.depth_mapWires]
        exact (depth_substituteLayered_le _ _ _).trans (Nat.mul_le_mul_right dMax (hdF n))
      nlinarith
    · simp
  · rw [boundedErrorComputes_iff]
    intro n hn x
    have hposF : 0 < n + F.ancilla n := by omega
    let outQ : Fin (mSub n) := ⟨width n - 1, by dsimp only [mSub, aSub, width]; omega⟩
    let castW : Fin (9 * mSub n + aMaj + 1) ≃ Fin (n + totalAnc n) :=
      finCongr (hwidth_eq n)
    have hcastW_val (j : Fin (9 * mSub n + aMaj + 1)) : (castW j).1 = j.1 := rfl
    let castS : Fin (width n + extra n) ≃ Fin (mSub n) :=
      finCongr (add_assoc n (F.ancilla n) (extra n))
    have hcastS_val (j : Fin (width n + extra n)) : (castS j).1 = j.1 := rfl
    -- Relate lastQubitAcceptProb of F'.circuit n to maj9Poly of simCirc n on outQ
    have hprob_amp : lastQubitAcceptProb (by omega : 0 < n + F'.ancilla n) (F'.circuit n) x =
        maj9Poly (measureProb ((simCirc n).eval (ket (inputPad n (aSub n) x)))
          (Finset.univ.filter fun w : Fin (mSub n) → Bool => w outQ = true)) := by
      rw [lastQubitAcceptProb_eq]
      change measureProb ((buildCirc n).eval (ket (inputPad n (totalAnc n) x))) _ = _
      dsimp only [buildCirc]
      rw [dite_eq_left hn]
      have hinp : ket (inputPad n (totalAnc n) x) =
          embedState castW.toEmbedding (fun _ => false)
            (ket (fun q : Fin (9 * mSub n + aMaj + 1) =>
              if hq : q.1 < n then x ⟨q.1, hq⟩ else false)) := by
        rw [embedState_ket]; congr 1; funext q
        have hqe : q = castW.toEmbedding (castW.symm q) := (castW.apply_symm_apply q).symm
        conv_rhs => rw [hqe, glue_apply_emb]
        have hval : (castW.symm q).1 = q.1 := by
          have := hcastW_val (castW.symm q); rw [castW.apply_symm_apply] at this; exact this.symm
        simp only [inputPad_apply, hval]
      rw [hinp, LayeredCircuit.eval_mapWires_embedState,
        ← acceptProb_amplifyNineCopies hCcnotM hCmajEx]
      simp only [measureProb]
      refine Finset.sum_bij (fun y _ => y ∘ castW.toEmbedding) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hw := hwidth_eq n
        have heq : castW.toEmbedding ⟨9 * mSub n + aMaj, by omega⟩ =
            ⟨n + totalAnc n - 1, Nat.sub_lt (by omega) one_pos⟩ :=
          Fin.ext (by rw [show castW.toEmbedding _ =
            castW _ from rfl, hcastW_val]; dsimp only; omega)
        rw [Function.comp_apply, heq]; exact hy
      · intro y₁ _ y₂ _ hc; funext q; simpa using congrFun hc (castW.symm q)
      · intro z hz
        refine ⟨z ∘ castW.symm, ?_, funext fun q => by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hw := hwidth_eq n
        have heq : castW.symm ⟨n + totalAnc n - 1, Nat.sub_lt (by omega) one_pos⟩ =
            ⟨9 * mSub n + aMaj, by omega⟩ := by
          apply castW.injective; rw [castW.apply_symm_apply]
          exact Fin.ext (by rw [hcastW_val]; dsimp only; omega)
        rw [Function.comp_apply, heq]; exact hz
      · intro y _
        rw [embedState_apply]
        have hA : AgreeOff castW.toEmbedding y (fun _ => false) :=
          fun q hq => absurd (hq (castW.symm q)) (by simp)
        rw [ite_eq_left hA]
    -- Relate simCirc n on outQ to F.circuit n via measureProb_sub_le_two_mul_norm_sub
    set pSim : ℝ := measureProb ((simCirc n).eval (ket (inputPad n (aSub n) x)))
      (Finset.univ.filter fun w : Fin (mSub n) → Bool => w outQ = true)
    set pIdeal : ℝ := lastQubitAcceptProb hposF (F.circuit n) x
    have hdiff_le : |pSim - pIdeal| ≤ 1 / 15 := by
      let subC := substituteLayered (simAt n) (F.circuit n) (hOverW n)
      have hinpS : ket (inputPad n (aSub n) x) =
          embedState castS.toEmbedding (fun _ => false)
            (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))) := by
        rw [embedZero_ket, embedState_ket]; congr 1; funext q
        have hqe : q = castS.toEmbedding (castS.symm q) := (castS.apply_symm_apply q).symm
        conv_rhs => rw [hqe, glue_apply_emb]
        have hval : (castS.symm q).1 = q.1 := by
          have := hcastS_val (castS.symm q); rw [castS.apply_symm_apply] at this; exact this.symm
        simp only [inputPad_apply, hval]
        by_cases hqn : q.1 < n
        · rw [dite_eq_left hqn, dite_eq_left (by dsimp [width]; omega), dite_eq_left hqn]
        · rw [dite_eq_right hqn]
          by_cases hqw : q.1 < width n
          · rw [dite_eq_left hqw, dite_eq_right hqn]
          · rw [dite_eq_right hqw]
      have hpSim_eq : pSim = measureProb
          (subC.eval (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))))
          (Finset.univ.filter fun w : Fin (width n + extra n) → Bool =>
            w (firstEmb (width n) (extra n) ⟨width n - 1, Nat.sub_lt hposF one_pos⟩) = true) := by
        dsimp only [pSim, simCirc]
        rw [hinpS, LayeredCircuit.eval_mapWires_embedState]
        simp only [measureProb]
        refine Finset.sum_bij (fun y _ => y ∘ castS.toEmbedding) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have heq : castS.toEmbedding (firstEmb (width n) (extra n)
              ⟨width n - 1, Nat.sub_lt hposF one_pos⟩) = outQ :=
            Fin.ext (by rw [show castS.toEmbedding _ = castS _ from rfl, hcastS_val,
              firstEmb_apply]; rfl)
          simpa only [Function.comp_apply, heq] using hy
        · intro y₁ _ y₂ _ hc; funext q; simpa using congrFun hc (castS.symm q)
        · intro z hz
          refine ⟨z ∘ castS.symm, ?_, funext fun q => by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have heq : castS.symm outQ =
              firstEmb (width n) (extra n) ⟨width n - 1, Nat.sub_lt hposF one_pos⟩ := by
            apply castS.injective; rw [castS.apply_symm_apply]
            exact Fin.ext (by rw [hcastS_val, firstEmb_apply]; rfl)
          simpa only [Function.comp_apply, heq] using hz
        · intro y _
          rw [embedState_apply]
          have hA : AgreeOff castS.toEmbedding y (fun _ => false) :=
            fun q hq => absurd (hq (castS.symm q)) (by simp)
          rw [ite_eq_left hA]
      have hpIdeal_eq : pIdeal = measureProb
          (embedZero (a := extra n) ((F.circuit n).eval (ket (inputPad n (F.ancilla n) x))))
          (Finset.univ.filter fun w : Fin (width n + extra n) → Bool =>
            w (firstEmb (width n) (extra n) ⟨width n - 1, Nat.sub_lt hposF one_pos⟩) = true) := by
        dsimp only [pIdeal]
        rw [measureProb_embedZero_bit hposF, lastQubitAcceptProb_eq]
      rw [hpSim_eq, hpIdeal_eq]
      have hnorm1 : ‖subC.eval (embedZero (a :=
        extra n) (ket (inputPad n (F.ancilla n) x)))‖ = 1 := by
        rw [subC.norm_eval, norm_embedZero, norm_ket]
      have hnorm2 : ‖embedZero (a := extra n)
          ((F.circuit n).eval (ket (inputPad n (F.ancilla n) x)))‖ = 1 := by
        rw [norm_embedZero, (F.circuit n).norm_eval, norm_ket]
      have happrox := (approxImplements_iff.mp
        (approxImplements_substituteLayered (by positivity) (simAt n) (F.circuit n) (hOverW n)))
        (ket (inputPad n (F.ancilla n) x))
      rw [← LayeredCircuit.eval_eq_unitaryEquiv, norm_ket, mul_one] at happrox
      have hprec_real : ((prec n : ℝ) + 1) = 30 * (((F.circuit n).size : ℝ) + 1) := by
        exact_mod_cast hprec_succ n
      have herr : ((F.circuit n).size : ℝ) * (1 / ((prec n : ℝ) + 1)) ≤ 1 / 30 := by
        rw [hprec_real]
        have hposS : (0 : ℝ) < ((F.circuit n).size : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc
        |measureProb _ _ - measureProb _ _|
            ≤ 2 * ‖subC.eval (embedZero (ket (inputPad n (F.ancilla n) x))) -
                embedZero ((F.circuit n).eval (ket (inputPad n (F.ancilla n) x)))‖ :=
              measureProb_sub_le_two_mul_norm_sub hnorm1 hnorm2 _
        _ ≤ 2 * (((F.circuit n).size : ℝ) * (1 / ((prec n : ℝ) + 1))) := by linarith
        _ ≤ 2 * (1 / 30) := by linarith
        _ = 1 / 15 := by norm_num
    obtain ⟨hacc, hrej⟩ := (boundedErrorComputes_iff.mp hComp) n hn x
    rw [hprob_amp]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hp : (3 : ℝ) / 5 ≤ pSim := by
        have h1 : (2 : ℝ) / 3 ≤ pIdeal := hacc hx
        have h2 := (abs_sub_le_iff.mp hdiff_le).2
        linarith
      exact maj9Poly_three_fifths.trans (maj9Poly_mono hp)
    · have hp : pSim ≤ (2 : ℝ) / 5 := by
        have h1 : pIdeal ≤ (1 : ℝ) / 3 := hrej hx
        have h2 := (abs_sub_le_iff.mp hdiff_le).1
        linarith
      exact (maj9Poly_mono hp).trans maj9Poly_two_fifths

end Papers.arxiv_2411_04953
