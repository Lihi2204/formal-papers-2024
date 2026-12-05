module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_00876.Defs
public import Papers.arxiv_2408_00876.PrimeRank

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_00876.Factorization

/-!
# Exponential Succinctness of Monotone over Squared PCs (Theorem 2)

This module formalizes the compact monotone circuit construction (`main.tex:482-486`) and
Theorem 2 (`thm:monotone_succinct`, `main.tex:191-193`) of Wang & Van den Broeck, *"On the
Relationship Between Monotone and Squared Probabilistic Circuits"* (`arXiv:2408.00876`), combining
the balanced factorization (`Factorization.lean`) with the prime-pair submatrix rank lower bound
(`PrimeRank.lean`).

## Main definitions

- `monotoneBinaryCircuit`: linear-size (`≤ 14 * d`) smooth, structured-decomposable, alternating,
  univariate monotone PC computing `binarySuccFunc d` (`main.tex:482-486`).

## Main results

- `monotoneBinaryCircuit_eval`, `monotoneBinaryCircuit_isMonotone`,
  `monotoneBinaryCircuit_isStructuredDecomposable`, `monotoneBinaryCircuit_isAlternating`,
  `monotoneBinaryCircuit_size_le`.
- `monotone_exponentially_more_succinct_than_squared`: Theorem 2 (`thm:monotone_succinct`,
  `main.tex:191-193`).
-/

public section

namespace Papers.arxiv_2408_00876

section UpperBound

/-- Suffix scope `{i : Fin (m + 1) | m - t ≤ i.1}` of cardinality `t + 1`. -/
private def suffixScope (m t : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i : Fin (m + 1) => m - t ≤ i.1)

private theorem suffixScope_zero (m : ℕ) : suffixScope m 0 = {Fin.last m} := by
  ext i
  simp only [suffixScope, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
    Finset.mem_singleton]
  constructor
  · intro h; ext; simp; omega
  · intro h; subst h; simp

private theorem suffixScope_succ (m s : ℕ) (hs : s < m) :
    suffixScope m (s + 1) =
      insert (⟨m - 1 - s, by omega⟩ : Fin (m + 1)) (suffixScope m s) := by
  ext i
  simp only [suffixScope, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hi
    by_cases heq : i.1 = m - 1 - s
    · left; ext; exact heq
    · right; omega
  · rintro (rfl | hi)
    · simp; omega
    · omega

private theorem notMem_suffixScope (m s : ℕ) (hs : s < m) :
    (⟨m - 1 - s, by omega⟩ : Fin (m + 1)) ∉ suffixScope m s := by
  simp only [suffixScope, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem suffixScope_card (m t : ℕ) (ht : t ≤ m) :
    (suffixScope m t).card = t + 1 := by
  induction t with
  | zero => rw [suffixScope_zero, Finset.card_singleton]
  | succ s ih =>
    rw [suffixScope_succ m s (by omega),
      Finset.card_insert_of_notMem (notMem_suffixScope m s (by omega)), ih (by omega)]

private theorem suffixScope_top (m : ℕ) : suffixScope m m = Finset.univ := by
  ext i
  simp [suffixScope]

/-- Node index of the constant-`1` subcircuit on `suffixScope m t`. -/
private def onesIdx (t : ℕ) : ℕ :=
  if t = 0 then 0 else 7 * t

/-- Node index of the suffix-sum subcircuit on `suffixScope m t`. -/
private def sumIdx (t : ℕ) : ℕ :=
  1 + 7 * t

private theorem onesIdx_lt_step (s : ℕ) : onesIdx s < 2 + 7 * s + 2 := by
  unfold onesIdx
  split_ifs <;> omega

private theorem sumIdx_lt_step (s : ℕ) : sumIdx s < 2 + 7 * s + 4 := by
  unfold sumIdx; omega

/-- Node specification at index `i` of `monotoneBinaryCircuit m`. -/
private def monoBinNode (m : ℕ) (i : Fin (2 + 7 * m)) :
    NodeKind ℝ (fun _ : Fin (m + 1) => Bool) i.1 :=
  if h0 : i.1 = 0 then
    .input {Fin.last m} (fun _ => 1)
  else if h1 : i.1 = 1 then
    .input {Fin.last m} (fun a =>
      if a ⟨Fin.last m, Finset.mem_singleton_self _⟩ then (2 : ℝ) ^ m + 1 else 1)
  else
    let s := (i.1 - 2) / 7
    let r := (i.1 - 2) % 7
    let vIdx : Fin (m + 1) := ⟨m - 1 - s, by omega⟩
    if hr0 : r = 0 then
      .input {vIdx} (fun _ => 1)
    else if hr1 : r = 1 then
      .input {vIdx} (fun a =>
        if a ⟨vIdx, Finset.mem_singleton_self _⟩ then 1 else 0)
    else if hr2 : r = 2 then
      .prod [⟨2 + 7 * s, by omega⟩, ⟨onesIdx s, by
        have := onesIdx_lt_step s; omega⟩]
    else if hr3 : r = 3 then
      .prod [⟨2 + 7 * s + 1, by omega⟩, ⟨onesIdx s, by
        have := onesIdx_lt_step s; omega⟩]
    else if hr4 : r = 4 then
      .prod [⟨2 + 7 * s, by omega⟩, ⟨sumIdx s, by
        have := sumIdx_lt_step s; omega⟩]
    else if hr5 : r = 5 then
      .sum [(1, ⟨2 + 7 * s + 2, by omega⟩)]
    else
      .sum [((2 : ℝ) ^ (m - 1 - s), ⟨2 + 7 * s + 3, by omega⟩),
            (1, ⟨2 + 7 * s + 4, by omega⟩)]

/-- Explicit linear-size (`≤ 14 * d`) smooth, structured-decomposable, alternating, univariate
monotone probabilistic circuit computing `binarySuccFunc (m + 1)` (`main.tex:482-486`). -/
def monotoneBinaryCircuit (m : ℕ) :
    ProbabilisticCircuit ℝ (fun _ : Fin (m + 1) => Bool) where
  numNodes := 2 + 7 * m
  nodes := monoBinNode m
  root := ⟨1 + 7 * m, by omega⟩

private theorem monoBin_numNodes (m : ℕ) : (monotoneBinaryCircuit m).numNodes = 2 + 7 * m := rfl

private theorem onesIdx_lt (m t : ℕ) (ht : t ≤ m) :
    onesIdx t < (monotoneBinaryCircuit m).numNodes := by
  rw [monoBin_numNodes]; unfold onesIdx; split_ifs <;> omega

private theorem sumIdx_lt (m t : ℕ) (ht : t ≤ m) :
    sumIdx t < (monotoneBinaryCircuit m).numNodes := by
  rw [monoBin_numNodes]; unfold sumIdx; omega

private theorem monoBinNode_zero (m : ℕ) :
    (monotoneBinaryCircuit m).nodes ⟨0, by rw [monoBin_numNodes]; omega⟩ =
      .input {Fin.last m} (fun _ => 1) := by
  change monoBinNode m ⟨0, by omega⟩ = _
  simp [monoBinNode]

private theorem monoBinNode_one (m : ℕ) :
    (monotoneBinaryCircuit m).nodes ⟨1, by rw [monoBin_numNodes]; omega⟩ =
      .input {Fin.last m} (fun a =>
        if a ⟨Fin.last m, Finset.mem_singleton_self _⟩ then (2 : ℝ) ^ m + 1 else 1) := by
  change monoBinNode m ⟨1, by omega⟩ = _
  simp [monoBinNode]

private theorem monoBinNode_r0 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s, by rw [monoBin_numNodes]; omega⟩ =
      .input {⟨m - 1 - s, by omega⟩} (fun _ => 1) := by
  change monoBinNode m ⟨2 + 7 * s, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s ≠ 0 := by omega
  have hne1 : 2 + 7 * s ≠ 1 := by omega
  have hmod : (2 + 7 * s - 2) % 7 = 0 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod]
  exact congrArg
    (fun v : Fin (m + 1) =>
      (NodeKind.input {v} (fun _ => (1 : ℝ)) : NodeKind ℝ (fun _ => Bool) (2 + 7 * s)))
    (Fin.ext (by dsimp; omega))

private theorem monoBinNode_r1 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 1, by rw [monoBin_numNodes]; omega⟩ =
      .input {⟨m - 1 - s, by omega⟩} (fun a =>
        if a ⟨⟨m - 1 - s, by omega⟩, Finset.mem_singleton_self _⟩ then 1 else 0) := by
  change monoBinNode m ⟨2 + 7 * s + 1, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 1 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 1 ≠ 1 := by omega
  have hmod : (2 + 7 * s + 1 - 2) % 7 = 1 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, Nat.one_ne_zero]
  exact congrArg
    (fun v : Fin (m + 1) =>
      (NodeKind.input {v} (fun a => if a ⟨v, Finset.mem_singleton_self _⟩ then (1 : ℝ) else 0) :
        NodeKind ℝ (fun _ => Bool) (2 + 7 * s + 1)))
    (Fin.ext (by dsimp; omega))

private theorem monoBinNode_r2 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 2, by rw [monoBin_numNodes]; omega⟩ =
      .prod [⟨2 + 7 * s, by dsimp; omega⟩,
        ⟨onesIdx s, by dsimp; have := onesIdx_lt_step s; omega⟩] := by
  change monoBinNode m ⟨2 + 7 * s + 2, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 2 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 2 ≠ 1 := by omega
  have hdiv : (2 + 7 * s + 2 - 2) / 7 = s := by omega
  have hmod : (2 + 7 * s + 2 - 2) % 7 = 2 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv]

private theorem monoBinNode_r3 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 3, by rw [monoBin_numNodes]; omega⟩ =
      .prod [⟨2 + 7 * s + 1, by dsimp; omega⟩,
        ⟨onesIdx s, by dsimp; have := onesIdx_lt_step s; omega⟩] := by
  change monoBinNode m ⟨2 + 7 * s + 3, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 3 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 3 ≠ 1 := by omega
  have hdiv : (2 + 7 * s + 3 - 2) / 7 = s := by omega
  have hmod : (2 + 7 * s + 3 - 2) % 7 = 3 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv]

private theorem monoBinNode_r4 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 4, by rw [monoBin_numNodes]; omega⟩ =
      .prod [⟨2 + 7 * s, by dsimp; omega⟩,
        ⟨sumIdx s, by dsimp; have := sumIdx_lt_step s; omega⟩] := by
  change monoBinNode m ⟨2 + 7 * s + 4, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 4 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 4 ≠ 1 := by omega
  have hdiv : (2 + 7 * s + 4 - 2) / 7 = s := by omega
  have hmod : (2 + 7 * s + 4 - 2) % 7 = 4 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv]

private theorem monoBinNode_r5 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 5, by rw [monoBin_numNodes]; omega⟩ =
      .sum [(1, ⟨2 + 7 * s + 2, by dsimp; omega⟩)] := by
  change monoBinNode m ⟨2 + 7 * s + 5, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 5 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 5 ≠ 1 := by omega
  have hdiv : (2 + 7 * s + 5 - 2) / 7 = s := by omega
  have hmod : (2 + 7 * s + 5 - 2) % 7 = 5 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv]

private theorem monoBinNode_r6 (m s : ℕ) (hsm : s < m) :
    (monotoneBinaryCircuit m).nodes ⟨2 + 7 * s + 6, by rw [monoBin_numNodes]; omega⟩ =
      .sum [((2 : ℝ) ^ (m - 1 - s), ⟨2 + 7 * s + 3, by dsimp; omega⟩),
            (1, ⟨2 + 7 * s + 4, by dsimp; omega⟩)] := by
  change monoBinNode m ⟨2 + 7 * s + 6, by omega⟩ = _
  unfold monoBinNode
  have hne0 : 2 + 7 * s + 6 ≠ 0 := by omega
  have hne1 : 2 + 7 * s + 6 ≠ 1 := by omega
  have hdiv : (2 + 7 * s + 6 - 2) / 7 = s := by omega
  have hmod : (2 + 7 * s + 6 - 2) % 7 = 6 := by omega
  simp only [hne0, hne1, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv]

private theorem monoBin_scope_step (m : ℕ) :
    ∀ t (ht : t ≤ m),
      (monotoneBinaryCircuit m).scopeNode ⟨onesIdx t, onesIdx_lt m t ht⟩ =
        suffixScope m t ∧
      (monotoneBinaryCircuit m).scopeNode ⟨sumIdx t, sumIdx_lt m t ht⟩ =
        suffixScope m t := by
  intro t
  induction t with
  | zero =>
    intro _
    constructor
    · simpa [onesIdx, suffixScope_zero] using
        (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_zero m)
    · simpa [sumIdx, suffixScope_zero] using
        (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_one m)
  | succ s ih =>
    intro hsm
    obtain ⟨h_ones, h_sum⟩ := ih (by omega)
    let vIdx : Fin (m + 1) := ⟨m - 1 - s, by omega⟩
    have h_l0 : (monotoneBinaryCircuit m).scopeNode ⟨2 + 7 * s, by rw [monoBin_numNodes]; omega⟩ =
        {vIdx} := (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_r0 m s hsm)
    have h_l1 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s + 1, by rw [monoBin_numNodes]; omega⟩ = {vIdx} :=
      (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_r1 m s hsm)
    have h_p2 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s + 2, by rw [monoBin_numNodes]; omega⟩ = suffixScope m (s + 1) := by
      rw [(monotoneBinaryCircuit m).scopeNode_prod _ _ (monoBinNode_r2 m s hsm)]
      simp [h_l0, h_ones, suffixScope_succ m s hsm, vIdx]
    have h_p3 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s + 3, by rw [monoBin_numNodes]; omega⟩ = suffixScope m (s + 1) := by
      rw [(monotoneBinaryCircuit m).scopeNode_prod _ _ (monoBinNode_r3 m s hsm)]
      simp [h_l1, h_ones, suffixScope_succ m s hsm, vIdx]
    have h_p4 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s + 4, by rw [monoBin_numNodes]; omega⟩ = suffixScope m (s + 1) := by
      rw [(monotoneBinaryCircuit m).scopeNode_prod _ _ (monoBinNode_r4 m s hsm)]
      simp [h_l0, h_sum, suffixScope_succ m s hsm, vIdx]
    constructor
    · have hidx : (⟨onesIdx (s + 1), onesIdx_lt m (s + 1) hsm⟩ :
          Fin (monotoneBinaryCircuit m).numNodes) =
          ⟨2 + 7 * s + 5, by rw [monoBin_numNodes]; omega⟩ := by
        ext; unfold onesIdx; simp; omega
      rw [hidx, (monotoneBinaryCircuit m).scopeNode_sum _ _ (monoBinNode_r5 m s hsm)]
      simpa using h_p2
    · have hidx : (⟨sumIdx (s + 1), sumIdx_lt m (s + 1) hsm⟩ :
          Fin (monotoneBinaryCircuit m).numNodes) =
          ⟨2 + 7 * s + 6, by rw [monoBin_numNodes]; omega⟩ := by
        ext; dsimp [sumIdx]; omega
      rw [hidx, (monotoneBinaryCircuit m).scopeNode_sum _ _ (monoBinNode_r6 m s hsm)]
      simp [h_p3, h_p4]

/-- The root scope of `monotoneBinaryCircuit m` is all of `Fin (m + 1)`. -/
theorem monotoneBinaryCircuit_scope (m : ℕ) :
    (monotoneBinaryCircuit m).scope = Finset.univ := by
  rw [ProbabilisticCircuit.scope_eq_scopeNode_root]
  have h := (monoBin_scope_step m m le_rfl).2
  simpa [monotoneBinaryCircuit, sumIdx, suffixScope_top] using h

/-- `monotoneBinaryCircuit m` computes `binarySuccFunc (m + 1)`. -/
theorem monotoneBinaryCircuit_eval (m : ℕ) (v : Fin (m + 1) → Bool) :
    (monotoneBinaryCircuit m).eval v = binarySuccFunc (m + 1) v := by
  have hstep : ∀ t (ht : t ≤ m),
      (monotoneBinaryCircuit m).evalNode v ⟨onesIdx t, onesIdx_lt m t ht⟩ = 1 ∧
      (monotoneBinaryCircuit m).evalNode v ⟨sumIdx t, sumIdx_lt m t ht⟩ =
        (∑ i ∈ suffixScope m t, if v i then (2 : ℝ) ^ i.1 else 0) + 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · simpa [onesIdx] using
          (monotoneBinaryCircuit m).evalNode_input v _ _ _ (monoBinNode_zero m)
      · rw [show (⟨sumIdx 0, sumIdx_lt m 0 (Nat.zero_le m)⟩ :
            Fin (monotoneBinaryCircuit m).numNodes) =
            ⟨1, by rw [monoBin_numNodes]; omega⟩ by ext; simp [sumIdx]]
        rw [(monotoneBinaryCircuit m).evalNode_input v _ _ _ (monoBinNode_one m),
          suffixScope_zero, Finset.sum_singleton]
        cases hv : v (Fin.last m) <;> simp [hv]
    | succ s ih =>
      intro hsm
      obtain ⟨h_ones, h_sum⟩ := ih (by omega)
      let vIdx : Fin (m + 1) := ⟨m - 1 - s, by omega⟩
      have h_l0 : (monotoneBinaryCircuit m).evalNode v
          ⟨2 + 7 * s, by rw [monoBin_numNodes]; omega⟩ = 1 :=
        (monotoneBinaryCircuit m).evalNode_input v _ _ _ (monoBinNode_r0 m s hsm)
      have h_l1 : (monotoneBinaryCircuit m).evalNode v
          ⟨2 + 7 * s + 1, by rw [monoBin_numNodes]; omega⟩ = if v vIdx then 1 else 0 :=
        (monotoneBinaryCircuit m).evalNode_input v _ _ _ (monoBinNode_r1 m s hsm)
      have h_p2 : (monotoneBinaryCircuit m).evalNode v
          ⟨2 + 7 * s + 2, by rw [monoBin_numNodes]; omega⟩ = 1 := by
        rw [(monotoneBinaryCircuit m).evalNode_prod v _ _ (monoBinNode_r2 m s hsm)]
        simp [h_l0, h_ones]
      have h_p3 : (monotoneBinaryCircuit m).evalNode v
          ⟨2 + 7 * s + 3, by rw [monoBin_numNodes]; omega⟩ = if v vIdx then 1 else 0 := by
        rw [(monotoneBinaryCircuit m).evalNode_prod v _ _ (monoBinNode_r3 m s hsm)]
        simp [h_l1, h_ones]
      have h_p4 : (monotoneBinaryCircuit m).evalNode v
          ⟨2 + 7 * s + 4, by rw [monoBin_numNodes]; omega⟩ =
          (∑ i ∈ suffixScope m s, if v i then (2 : ℝ) ^ i.1 else 0) + 1 := by
        rw [(monotoneBinaryCircuit m).evalNode_prod v _ _ (monoBinNode_r4 m s hsm)]
        simp [h_l0, h_sum]
      constructor
      · have hidx : (⟨onesIdx (s + 1), onesIdx_lt m (s + 1) hsm⟩ :
            Fin (monotoneBinaryCircuit m).numNodes) =
            ⟨2 + 7 * s + 5, by rw [monoBin_numNodes]; omega⟩ := by
          ext; unfold onesIdx; simp; omega
        rw [hidx, (monotoneBinaryCircuit m).evalNode_sum v _ _ (monoBinNode_r5 m s hsm)]
        simp [h_p2]
      · have hidx : (⟨sumIdx (s + 1), sumIdx_lt m (s + 1) hsm⟩ :
            Fin (monotoneBinaryCircuit m).numNodes) =
            ⟨2 + 7 * s + 6, by rw [monoBin_numNodes]; omega⟩ := by
          ext; dsimp [sumIdx]; omega
        rw [hidx, (monotoneBinaryCircuit m).evalNode_sum v _ _ (monoBinNode_r6 m s hsm)]
        rw [suffixScope_succ m s hsm,
          Finset.sum_insert (notMem_suffixScope m s hsm)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
          h_p3, h_p4]
        cases v vIdx
        · simp
        · simp; ring
  rw [ProbabilisticCircuit.eval_eq_evalNode_root, binarySuccFunc_eq, binaryNat_eq_sum]
  have h := (hstep m le_rfl).2
  rw [suffixScope_top] at h
  have hroot : (monotoneBinaryCircuit m).root = ⟨sumIdx m, sumIdx_lt m m le_rfl⟩ := by
    ext; simp [monotoneBinaryCircuit, sumIdx]
  rw [hroot, h]
  push_cast
  rfl

/-- `monotoneBinaryCircuit m` is monotone. -/
theorem monotoneBinaryCircuit_isMonotone (m : ℕ) :
    (monotoneBinaryCircuit m).IsMonotone := by
  rw [ProbabilisticCircuit.isMonotone_iff]
  constructor
  · intro i sc fn hn a
    change monoBinNode m i = .input sc fn at hn
    unfold monoBinNode at hn
    dsimp only at hn
    split_ifs at hn
    all_goals cases hn
    · norm_num
    · dsimp only; split_ifs <;> positivity
    · norm_num
    · dsimp only; split_ifs <;> norm_num
  · intro i cs hn c hc
    change monoBinNode m i = .sum cs at hn
    unfold monoBinNode at hn
    dsimp only at hn
    split_ifs at hn
    all_goals cases hn
    · simp only [List.mem_singleton] at hc; subst hc; norm_num
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> positivity

/-- `monotoneBinaryCircuit m` has univariate input nodes. -/
theorem monotoneBinaryCircuit_hasUnivariateInputs (m : ℕ) :
    (monotoneBinaryCircuit m).HasUnivariateInputs := by
  rw [ProbabilisticCircuit.hasUnivariateInputs_iff]
  intro i sc fn hn
  change monoBinNode m i = .input sc fn at hn
  unfold monoBinNode at hn
  dsimp only at hn
  split_ifs at hn
  all_goals cases hn
  all_goals exact Finset.card_singleton _

/-- `monotoneBinaryCircuit m` has proper internal nodes (nonempty sums, binary products). -/
theorem monotoneBinaryCircuit_hasProperInternalNodes (m : ℕ) :
    (monotoneBinaryCircuit m).HasProperInternalNodes := by
  rw [ProbabilisticCircuit.hasProperInternalNodes_iff]
  constructor
  · intro i cs hn
    change monoBinNode m i = .sum cs at hn
    unfold monoBinNode at hn
    dsimp only at hn
    split_ifs at hn
    all_goals cases hn
    all_goals simp
  · intro i cs hn
    change monoBinNode m i = .prod cs at hn
    unfold monoBinNode at hn
    dsimp only at hn
    split_ifs at hn
    all_goals cases hn
    all_goals simp

/-- `monotoneBinaryCircuit m` is smooth, decomposable, and structured-decomposable. -/
theorem monotoneBinaryCircuit_isStructuredDecomposable (m : ℕ) :
    (monotoneBinaryCircuit m).IsStructuredDecomposable := by
  have hprod_info : ∀ (i : Fin (monotoneBinaryCircuit m).numNodes) (cs : List (Fin i.1)),
      (monotoneBinaryCircuit m).nodes i = .prod cs →
      let s := (i.1 - 2) / 7
      s < m ∧
      (monotoneBinaryCircuit m).scopeNode i = suffixScope m (s + 1) ∧
      (monotoneBinaryCircuit m).prodChildScopes cs =
        {{⟨m - 1 - s, by omega⟩}, suffixScope m s} ∧
      cs.Pairwise (fun c₁ c₂ =>
        Disjoint ((monotoneBinaryCircuit m).scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
          ((monotoneBinaryCircuit m).scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩)) := by
    intro i cs hn
    have hi_lt : i.1 < 2 + 7 * m := i.2
    have hnd : monoBinNode m i = .prod cs := hn
    unfold monoBinNode at hnd
    have hgt1 : 2 ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0] at hnd
      · simp [h1] at hnd
    set s := (i.1 - 2) / 7 with hs_def
    set r := (i.1 - 2) % 7
    have hsm : s < m := by omega
    let vIdx : Fin (m + 1) := ⟨m - 1 - s, by omega⟩
    have hsc_ones := (monoBin_scope_step m s (by omega)).1
    have hsc_sum := (monoBin_scope_step m s (by omega)).2
    have h_l0 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s, by rw [monoBin_numNodes]; omega⟩ = {vIdx} :=
      (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_r0 m s hsm)
    have h_l1 : (monotoneBinaryCircuit m).scopeNode
        ⟨2 + 7 * s + 1, by rw [monoBin_numNodes]; omega⟩ = {vIdx} :=
      (monotoneBinaryCircuit m).scopeNode_input _ _ _ (monoBinNode_r1 m s hsm)
    have hne0 : i.1 ≠ 0 := by omega
    have hne1 : i.1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceDIte] at hnd
    have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by
      by_contra hnot
      have hr : r = 0 ∨ r = 1 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr with hr0 | hr1 | hr5 | hr6
      · simp [r, hr0] at hnd
      · simp [r, hr1] at hnd
      · simp [r, hr5] at hnd
      · simp [r, hr6] at hnd
    rcases hcases with hr2 | hr3 | hr4
    · simp only [show (i.1 - 2) % 7 = 2 from hr2, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff] at hnd
      cases hnd
      refine ⟨hsm, ?_, ?_, ?_⟩
      · rw [(monotoneBinaryCircuit m).scopeNode_prod i _ hn]
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
          Finset.biUnion_empty, Finset.union_empty, ← hs_def, h_l0, hsc_ones,
          Finset.singleton_union]
        exact (suffixScope_succ m s hsm).symm
      · ext S
        rw [(monotoneBinaryCircuit m).mem_prodChildScopes_iff]
        simp [← hs_def, h_l0, hsc_ones, vIdx, eq_comm]
      · simp [← hs_def, h_l0, hsc_ones, vIdx, notMem_suffixScope m s hsm]
    · simp only [show (i.1 - 2) % 7 = 3 from hr3, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff] at hnd
      cases hnd
      refine ⟨hsm, ?_, ?_, ?_⟩
      · rw [(monotoneBinaryCircuit m).scopeNode_prod i _ hn]
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
          Finset.biUnion_empty, Finset.union_empty, ← hs_def, h_l1, hsc_ones,
          Finset.singleton_union]
        exact (suffixScope_succ m s hsm).symm
      · ext S
        rw [(monotoneBinaryCircuit m).mem_prodChildScopes_iff]
        simp [← hs_def, h_l1, hsc_ones, vIdx, eq_comm]
      · simp [← hs_def, h_l1, hsc_ones, vIdx, notMem_suffixScope m s hsm]
    · simp only [show (i.1 - 2) % 7 = 4 from hr4, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff] at hnd
      cases hnd
      refine ⟨hsm, ?_, ?_, ?_⟩
      · rw [(monotoneBinaryCircuit m).scopeNode_prod i _ hn]
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
          Finset.biUnion_empty, Finset.union_empty, ← hs_def, h_l0, hsc_sum,
          Finset.singleton_union]
        exact (suffixScope_succ m s hsm).symm
      · ext S
        rw [(monotoneBinaryCircuit m).mem_prodChildScopes_iff]
        simp [← hs_def, h_l0, hsc_sum, vIdx, eq_comm]
      · simp [← hs_def, h_l0, hsc_sum, vIdx, notMem_suffixScope m s hsm]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro i cs hn c hc
    have hi_lt : i.1 < 2 + 7 * m := i.2
    have hnd : monoBinNode m i = .sum cs := hn
    unfold monoBinNode at hnd
    have hgt1 : 2 ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0] at hnd
      · simp [h1] at hnd
    set s := (i.1 - 2) / 7
    set r := (i.1 - 2) % 7
    have hsm : s < m := by omega
    have hne0 : i.1 ≠ 0 := by omega
    have hne1 : i.1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceDIte] at hnd
    have hcases : r = 5 ∨ r = 6 := by
      by_contra hnot
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
      · simp [r, hr0] at hnd
      · simp [r, hr1] at hnd
      · simp [r, hr2] at hnd
      · simp [r, hr3] at hnd
      · simp [r, hr4] at hnd
    have hp_sc : ∀ k (hk : k < 2 + 7 * m) (r' : ℕ),
        (r' = 2 ∨ r' = 3 ∨ r' = 4) → k = 2 + 7 * s + r' →
        (monotoneBinaryCircuit m).scopeNode ⟨k, hk⟩ = suffixScope m (s + 1) := by
      intro k hk r' hr' hkeq
      subst hkeq
      rcases hr' with rfl | rfl | rfl
      · have h := (hprod_info ⟨2 + 7 * s + 2, hk⟩ _ (monoBinNode_r2 m s hsm)).2.1
        have hdiv : (2 + 7 * s + 2 - 2) / 7 = s := by omega
        rw [show ((⟨2 + 7 * s + 2, hk⟩ : Fin (monotoneBinaryCircuit m).numNodes).1 - 2) / 7 = s
          from hdiv] at h
        exact h
      · have h := (hprod_info ⟨2 + 7 * s + 3, hk⟩ _ (monoBinNode_r3 m s hsm)).2.1
        have hdiv : (2 + 7 * s + 3 - 2) / 7 = s := by omega
        rw [show ((⟨2 + 7 * s + 3, hk⟩ : Fin (monotoneBinaryCircuit m).numNodes).1 - 2) / 7 = s
          from hdiv] at h
        exact h
      · have h := (hprod_info ⟨2 + 7 * s + 4, hk⟩ _ (monoBinNode_r4 m s hsm)).2.1
        have hdiv : (2 + 7 * s + 4 - 2) / 7 = s := by omega
        rw [show ((⟨2 + 7 * s + 4, hk⟩ : Fin (monotoneBinaryCircuit m).numNodes).1 - 2) / 7 = s
          from hdiv] at h
        exact h
    rcases hcases with hr5 | hr6
    · have hi_eq : i = ⟨onesIdx (s + 1), onesIdx_lt m (s + 1) hsm⟩ := by
        ext; dsimp [onesIdx]; omega
      have hsc_i : (monotoneBinaryCircuit m).scopeNode i = suffixScope m (s + 1) := by
        rw [hi_eq]; exact (monoBin_scope_step m (s + 1) hsm).1
      simp only [show (i.1 - 2) % 7 = 5 from hr5, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff] at hnd
      cases hnd
      simp only [List.mem_singleton] at hc
      subst hc
      rw [hsc_i]
      exact hp_sc (2 + 7 * s + 2) (by omega) 2 (Or.inl rfl) rfl
    · have hi_eq : i = ⟨sumIdx (s + 1), sumIdx_lt m (s + 1) hsm⟩ := by
        ext; dsimp [sumIdx]; omega
      have hsc_i : (monotoneBinaryCircuit m).scopeNode i = suffixScope m (s + 1) := by
        rw [hi_eq]; exact (monoBin_scope_step m (s + 1) hsm).2
      simp only [show (i.1 - 2) % 7 = 6 from hr6, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff] at hnd
      cases hnd
      rw [hsc_i]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp_sc (2 + 7 * s + 3) (by omega) 3 (Or.inr (Or.inl rfl)) rfl
      · exact hp_sc (2 + 7 * s + 4) (by omega) 4 (Or.inr (Or.inr rfl)) rfl
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro i cs hn
    exact (hprod_info i cs hn).2.2.2
  · intro i j cs₁ cs₂ hn₁ hn₂ hsc
    obtain ⟨hs₁, hsc₁, hcs₁, _⟩ := hprod_info i cs₁ hn₁
    obtain ⟨hs₂, hsc₂, hcs₂, _⟩ := hprod_info j cs₂ hn₂
    rw [hsc₁, hsc₂] at hsc
    have hcard := congrArg Finset.card hsc
    rw [suffixScope_card m _ (by omega), suffixScope_card m _ (by omega)] at hcard
    have hs_eq : (i.1 - 2) / 7 = (j.1 - 2) / 7 := by omega
    rw [hcs₁, hcs₂]
    simp only [hs_eq]

/-- `monotoneBinaryCircuit m` alternates between sum and product nodes. -/
theorem monotoneBinaryCircuit_isAlternating (m : ℕ) :
    (monotoneBinaryCircuit m).IsAlternating := by
  rw [ProbabilisticCircuit.isAlternating_iff]
  constructor
  · intro i cs hn c hc cs' hsum
    have hnd : monoBinNode m i = .sum cs := hn
    unfold monoBinNode at hnd
    have hgt1 : 2 ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0] at hnd
      · simp [h1] at hnd
    have hne0 : i.1 ≠ 0 := by omega
    have hne1 : i.1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceDIte] at hnd
    set s := (i.1 - 2) / 7
    set r := (i.1 - 2) % 7
    have hcases : r = 5 ∨ r = 6 := by
      by_contra hnot
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
      · simp [r, hr0] at hnd
      · simp [r, hr1] at hnd
      · simp [r, hr2] at hnd
      · simp [r, hr3] at hnd
      · simp [r, hr4] at hnd
    have hchild_rem : (c.2.1 - 2) % 7 = 2 ∨ (c.2.1 - 2) % 7 = 3 ∨ (c.2.1 - 2) % 7 = 4 := by
      rcases hcases with hr5 | hr6
      · simp only [show (i.1 - 2) % 7 = 5 from hr5, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_singleton] at hc; subst hc; left; dsimp; omega
      · simp only [show (i.1 - 2) % 7 = 6 from hr6, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · right; left; dsimp; omega
        · right; right; dsimp; omega
    have hchild_ge2 : 2 ≤ c.2.1 := by
      rcases hcases with hr5 | hr6
      · simp only [show (i.1 - 2) % 7 = 5 from hr5, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_singleton] at hc; subst hc; dsimp; omega
      · simp only [show (i.1 - 2) % 7 = 6 from hr6, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> (dsimp; omega)
    change monoBinNode m ⟨c.2.1, lt_trans c.2.2 i.2⟩ = .sum cs' at hsum
    unfold monoBinNode at hsum
    simp only [show c.2.1 ≠ 0 by omega, show c.2.1 ≠ 1 by omega, ↓reduceDIte] at hsum
    rcases hchild_rem with h2 | h3 | h4
    · simp [h2] at hsum
    · simp [h3] at hsum
    · simp [h4] at hsum
  · intro i cs hn c hc cs' hprod
    have hnd : monoBinNode m i = .prod cs := hn
    unfold monoBinNode at hnd
    have hgt1 : 2 ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0] at hnd
      · simp [h1] at hnd
    have hne0 : i.1 ≠ 0 := by omega
    have hne1 : i.1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceDIte] at hnd
    set s := (i.1 - 2) / 7
    set r := (i.1 - 2) % 7
    have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by
      by_contra hnot
      have hr : r = 0 ∨ r = 1 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr with hr0 | hr1 | hr5 | hr6
      · simp [r, hr0] at hnd
      · simp [r, hr1] at hnd
      · simp [r, hr5] at hnd
      · simp [r, hr6] at hnd
    have hchild_not_prod :
        c.1 = 0 ∨ c.1 = 1 ∨
        (2 ≤ c.1 ∧ ((c.1 - 2) % 7 = 0 ∨ (c.1 - 2) % 7 = 1 ∨
          (c.1 - 2) % 7 = 5 ∨ (c.1 - 2) % 7 = 6)) := by
      rcases hcases with hr2 | hr3 | hr4
      · simp only [show (i.1 - 2) % 7 = 2 from hr2, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · right; right; exact ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩
        · unfold onesIdx; split_ifs
          · left; rfl
          · right; right; exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
      · simp only [show (i.1 - 2) % 7 = 3 from hr3, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · right; right; exact ⟨by dsimp; omega, Or.inr (Or.inl (by dsimp; omega))⟩
        · unfold onesIdx; split_ifs
          · left; rfl
          · right; right; exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
      · simp only [show (i.1 - 2) % 7 = 4 from hr4, OfNat.ofNat_ne_zero, ↓reduceDIte,
          Nat.reduceEqDiff] at hnd
        cases hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · right; right; exact ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩
        · unfold sumIdx
          by_cases hs0 : s = 0
          · right; left; dsimp; omega
          · right; right; exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (by dsimp; omega)))⟩
    change monoBinNode m ⟨c.1, lt_trans c.2 i.2⟩ = .prod cs' at hprod
    unfold monoBinNode at hprod
    rcases hchild_not_prod with h0 | h1 | ⟨hge2, hr'⟩
    · simp [h0] at hprod
    · simp [h1] at hprod
    · simp only [show c.1 ≠ 0 by omega, show c.1 ≠ 1 by omega, ↓reduceDIte] at hprod
      rcases hr' with h0 | h1 | h5 | h6
      · simp [h0] at hprod
      · simp [h1] at hprod
      · simp [h5] at hprod
      · simp [h6] at hprod

/-- `monotoneBinaryCircuit m` has linear size `≤ 14 * (m + 1)`. -/
theorem monotoneBinaryCircuit_size_le (m : ℕ) :
    (monotoneBinaryCircuit m).size ≤ 14 * (m + 1) := by
  rw [ProbabilisticCircuit.size_eq_sum_outDegree]
  have hout : ∀ i : Fin (2 + 7 * m), (monoBinNode m i).outDegree ≤ 2 := by
    intro i
    unfold monoBinNode
    dsimp only
    split_ifs <;> simp
  calc ∑ i : Fin (2 + 7 * m), (monoBinNode m i).outDegree
      ≤ ∑ _i : Fin (2 + 7 * m), 2 := Finset.sum_le_sum (fun i _ => hout i)
    _ = 2 * (2 + 7 * m) := by simp [mul_comm]
    _ ≤ 14 * (m + 1) := by omega

end UpperBound

section TheoremTwo

/-- Theorem 2 (`thm:monotone_succinct`, `main.tex:191-193`): There exists a family of non-negative
functions `p_d(v) = binarySuccFunc d v` over `d` Boolean variables such that:
1. For every `d ≥ 1`, there exists a monotone, smooth, structured-decomposable, alternating,
   univariate PC `C` with `f_C = p_d` and linear size `|C| ≤ 14 * d`;
2. For every `ε > 0` and sufficiently large `d`, every smooth, structured-decomposable PC `C'`
   (with small `≤ 1` input scopes) such that `p_d(v) = f_{C'}(v)^2` has size
   `|C'| > 2^{(1/4 - ε) d}` (hence `2^{Ω(d)}`). -/
theorem monotone_exponentially_more_succinct_than_squared :
    (∀ (d : ℕ) (v : Fin d → Bool), 0 ≤ binarySuccFunc d v) ∧
    (∀ d : ℕ, 1 ≤ d →
      ∃ C : ProbabilisticCircuit ℝ (fun _ : Fin d => Bool),
        C.IsMonotone ∧ C.IsStructuredDecomposable ∧ C.IsAlternating ∧
        C.HasUnivariateInputs ∧ C.HasProperInternalNodes ∧
        C.scope = Finset.univ ∧ C.size ≤ 14 * d ∧
        ∀ v, C.eval v = binarySuccFunc d v) ∧
    (∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
      ∀ C' : ProbabilisticCircuit ℝ (fun _ : Fin d => Bool),
        C'.IsStructuredDecomposable →
        C'.HasSmallInputScopes 1 →
        C'.scope = Finset.univ →
        (∀ v, (C'.eval v) ^ 2 = binarySuccFunc d v) →
        (2 : ℝ) ^ ((1 / 4 - ε) * (d : ℝ)) < (C'.size : ℝ)) := by
  refine ⟨fun d v => le_of_lt (binarySuccFunc_pos d v), ?_, ?_⟩
  · intro d hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact ⟨monotoneBinaryCircuit m,
      monotoneBinaryCircuit_isMonotone m,
      monotoneBinaryCircuit_isStructuredDecomposable m,
      monotoneBinaryCircuit_isAlternating m,
      monotoneBinaryCircuit_hasUnivariateInputs m,
      monotoneBinaryCircuit_hasProperInternalNodes m,
      monotoneBinaryCircuit_scope m,
      monotoneBinaryCircuit_size_le m,
      monotoneBinaryCircuit_eval m⟩
  · intro ε hε
    obtain ⟨D₀, hD₀⟩ := exists_prime_pair_submatrix hε
    refine ⟨max 2 D₀, fun d hd C' hstruct hsmall hscope hsq => ?_⟩
    have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hd
    have hdD : D₀ ≤ d := le_trans (le_max_right _ _) hd
    obtain ⟨X, Y, hunion, hdisj, hX1, hX2, hY1, hY2, N, hN_lt, G, H, hfac⟩ :=
      exists_balanced_factorization C' hstruct hsmall hscope (by simpa using hd2) (fun _ => false)
    have hrank_le : (valueMatrix C'.eval hunion).rank ≤ N :=
      rank_valueMatrix_le_of_factorization C'.eval hunion G H hfac
    have hlower_of_le : ∀ (X' Y' : Finset (Fin d)) (hdisj' : Disjoint X' Y')
        (hunion' : X' ∪ Y' = Finset.univ),
        d ≤ 3 * X'.card → X'.card ≤ Y'.card →
        (2 : ℝ) ^ ((1 / 4 - ε) * (d : ℝ)) ≤ ((valueMatrix C'.eval hunion').rank : ℝ) := by
      intro X' Y' hdisj' hunion' hX'_lo hX'_le
      obtain ⟨M, hM_ge, xEmb, yEmb, hp_prime, hp_dist, havoid⟩ :=
        hD₀ d hdD X' Y' hdisj' hunion' hX'_lo hX'_le
      let pval : Fin M → ℕ := fun i => subsetBinaryNat (xEmb i) + subsetBinaryNat (yEmb i) + 1
      have hpval_inj : Function.Injective pval := by
        intro i j hij
        by_contra hne
        exact hp_dist i j hne hij
      let Pset : Finset ℕ := Finset.univ.image pval
      have hPcard : Pset.card = M := by
        rw [Finset.card_image_of_injective _ hpval_inj, Finset.card_fin]
      let eOrd : Fin M ≃o Pset := Pset.orderIsoOfFin hPcard
      have hpre : ∀ i : Fin M, ∃ j : Fin M, pval j = (eOrd i).1 := fun i => by
        rcases Finset.mem_image.mp (eOrd i).2 with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      let perm : Fin M → Fin M := fun i => Classical.choose (hpre i)
      have hperm_val : ∀ i : Fin M, pval (perm i) = (eOrd i).1 := fun i =>
        Classical.choose_spec (hpre i)
      have hperm_inj : Function.Injective perm := by
        intro i j hij
        have heq : (eOrd i).1 = (eOrd j).1 := by
          rw [← hperm_val i, ← hperm_val j, hij]
        exact eOrd.injective (Subtype.ext heq)
      let xSorted : Fin M → (X' → Bool) := fun i => xEmb (perm i)
      let ySorted : Fin M → (Y' → Bool) := fun i => yEmb (perm i)
      have hp_sorted_mono : StrictMono (fun i : Fin M =>
          subsetBinaryNat (xSorted i) + subsetBinaryNat (ySorted i) + 1) := by
        intro i j hij
        change pval (perm i) < pval (perm j)
        rw [hperm_val i, hperm_val j]
        exact eOrd.strictMono hij
      have hsub_rank : (Matrix.of (fun i j : Fin M =>
          C'.eval (mergePartition hunion' (xSorted i) (ySorted j)))).rank = M := by
        apply rank_prime_sqrt_submatrix_eq hdisj' hunion' xSorted ySorted
          (fun i => hp_prime (perm i)) hp_sorted_mono
          (fun i j k heq => by
            have := havoid (perm i) (perm j) (perm k) heq
            exact ⟨hperm_inj this.1, hperm_inj this.2⟩)
          C'.eval hsq
      have hsub_le : (Matrix.of (fun i j : Fin M =>
          C'.eval (mergePartition hunion' (xSorted i) (ySorted j)))).rank ≤
          (valueMatrix C'.eval hunion').rank := by
        have hmat_eq : Matrix.of (fun i j : Fin M =>
            C'.eval (mergePartition hunion' (xSorted i) (ySorted j))) =
            (valueMatrix C'.eval hunion').submatrix xSorted ySorted := by
          ext i j; rw [Matrix.submatrix_apply, valueMatrix_apply]; rfl
        rw [hmat_eq]
        exact Matrix.rank_submatrix_le _ _ _
      rw [hsub_rank] at hsub_le
      calc (2 : ℝ) ^ ((1 / 4 - ε) * (d : ℝ))
          ≤ (M : ℝ) := hM_ge
        _ ≤ ((valueMatrix C'.eval hunion').rank : ℝ) := by exact_mod_cast hsub_le
    have hrank_lb :
        (2 : ℝ) ^ ((1 / 4 - ε) * (d : ℝ)) ≤ ((valueMatrix C'.eval hunion).rank : ℝ) := by
      by_cases hle : X.card ≤ Y.card
      · exact hlower_of_le X Y hdisj hunion (by simpa using hX1) hle
      · have hle' : Y.card ≤ X.card := by omega
        have hunion' : Y ∪ X = Finset.univ := by rw [Finset.union_comm]; exact hunion
        have hlb' := hlower_of_le Y X hdisj.symm hunion' (by simpa using hY1) hle'
        have htrans : (valueMatrix C'.eval hunion') = (valueMatrix C'.eval hunion).transpose := by
          ext y x
          rw [Matrix.transpose_apply, valueMatrix_apply, valueMatrix_apply]
          congr 1
          funext v
          by_cases hv : v ∈ X
          · rw [mergePartition_of_mem (Dom := fun _ => Bool) hunion x y hv,
              mergePartition_of_mem_right (Dom := fun _ => Bool) hdisj.symm hunion' y x hv]
          · have hvY : v ∈ Y :=
              (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ v)).resolve_left hv
            rw [mergePartition_of_mem_right (Dom := fun _ => Bool) hdisj hunion x y hvY,
              mergePartition_of_mem (Dom := fun _ => Bool) hunion' y x hvY]
        rw [htrans, Matrix.rank_transpose] at hlb'
        exact hlb'
    have hN_real : ((valueMatrix C'.eval hunion).rank : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrank_le
    have hC_real : (N : ℝ) < (C'.size : ℝ) := by exact_mod_cast hN_lt
    linarith

end TheoremTwo

end Papers.arxiv_2408_00876

end
