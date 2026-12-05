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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_00876.ExpanderRank
import Papers.arxiv_2408_00876.Factorization

/-!
# Exponential Succinctness of Squared over Monotone PCs (Theorem 1)

This module proves Theorem 1 (`thm:sq_succinct`, `main.tex:185-187`, Loconte et al. ICLR 2024)
unconditionally under standard Lean axioms, combining the right-comb `monomialSumCircuit`
construction with the balanced non-negative factorization (`Factorization.lean`), Kaibel–Weltge
non-negative rank lower bound, and 4-permutation expanding graph (`ExpanderRank.lean`).

## Main definitions

- `monomialSumCircuit`: right-comb smooth, structured-decomposable, alternating, univariate PC
  computing an arbitrary linear combination of factorized functions.

## Main results

- `monomialSumCircuit_scope`, `monomialSumCircuit_eval`,
  `monomialSumCircuit_isStructuredDecomposable`, `monomialSumCircuit_isAlternating`,
  `monomialSumCircuit_size_le`.
- `squared_exponentially_more_succinct_than_monotone`: Theorem 1 (`thm:sq_succinct`,
  `main.tex:185-187`).
-/

public section

namespace Papers.arxiv_2408_00876

section MonomialSumCircuit

/-- Suffix scope `{i : Fin (m + 1) | m - t ≤ i.1}` of cardinality `t + 1`. -/
private def sqSuffixScope (m t : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i : Fin (m + 1) => m - t ≤ i.1)

private theorem sqSuffixScope_zero (m : ℕ) : sqSuffixScope m 0 = {Fin.last m} := by
  ext i
  simp only [sqSuffixScope, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
    Finset.mem_singleton]
  constructor
  · intro h; ext; simp only [Fin.val_last]; omega
  · intro h; rw [h]; simp

private theorem sqSuffixScope_succ (m s : ℕ) (hs : s < m) :
    sqSuffixScope m (s + 1) = insert ⟨m - 1 - s, by omega⟩ (sqSuffixScope m s) := by
  ext i
  simp only [sqSuffixScope, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases heq : i.1 = m - 1 - s
    · left; exact Fin.ext heq
    · right; omega
  · rintro (rfl | h)
    · simp; omega
    · omega

private theorem notMem_sqSuffixScope (m s : ℕ) (hs : s < m) :
    (⟨m - 1 - s, by omega⟩ : Fin (m + 1)) ∉ sqSuffixScope m s := by
  simp only [sqSuffixScope, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem sqSuffixScope_card (m t : ℕ) (ht : t ≤ m) :
    (sqSuffixScope m t).card = t + 1 := by
  induction t with
  | zero => rw [sqSuffixScope_zero, Finset.card_singleton]
  | succ s ih =>
    rw [sqSuffixScope_succ m s (by omega),
      Finset.card_insert_of_notMem (notMem_sqSuffixScope m s (by omega)), ih (by omega)]

private theorem sqSuffixScope_top (m : ℕ) : sqSuffixScope m m = Finset.univ := by
  ext i
  simp [sqSuffixScope]

private theorem monSum_block_lt {m L : ℕ} (k : Fin L) {off : ℕ} (hoff : off < 3 * m) :
    k.1 * (3 * m) + off < L * (3 * m) := by
  have hk : k.1 + 1 ≤ L := k.2
  have h1 : (k.1 + 1) * (3 * m) ≤ L * (3 * m) := Nat.mul_le_mul_right _ hk
  linarith

/-- Node specification for `monomialSumCircuit` over `m + 1` Boolean variables (`m ≥ 1`) and
`L` factorized terms. -/
private def monSumNode (m : ℕ) (hm : 1 ≤ m) (L : ℕ)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ)
    (i : Fin (L * (3 * m) + 1)) :
    NodeKind ℝ (fun _ : Fin (m + 1) => Bool) i.1 :=
  if htop : i.1 = L * (3 * m) then
    .sum (List.ofFn (fun k : Fin L =>
      (coeff k, ⟨k.1 * (3 * m) + (3 * m - 1), by
        rw [htop]
        exact monSum_block_lt k (by omega)⟩)))
  else
    let k := i.1 / (3 * m)
    let u := i.1 % (3 * m)
    have hk : k < L := by
      have hi : i.1 < L * (3 * m) := by omega
      exact Nat.div_lt_of_lt_mul (mul_comm L (3 * m) ▸ hi)
    if hu0 : u = 0 then
      .input {Fin.last m} (fun a =>
        factor ⟨k, hk⟩ (Fin.last m) (a ⟨Fin.last m, Finset.mem_singleton_self _⟩))
    else
      let r := (u - 1) / 3
      let q := (u - 1) % 3
      let vIdx : Fin (m + 1) := ⟨m - 1 - r, by omega⟩
      if hq0 : q = 0 then
        .input {vIdx} (fun a =>
          factor ⟨k, hk⟩ vIdx (a ⟨vIdx, Finset.mem_singleton_self _⟩))
      else if hq1 : q = 1 then
        .prod [⟨k * (3 * m) + 3 * r + 1, by
            have hdiv : 3 * m * k + u = i.1 := Nat.div_add_mod i.1 (3 * m)
            have hmul : k * (3 * m) = 3 * m * k := mul_comm _ _
            have hdiv' : 3 * r + q = u - 1 := Nat.div_add_mod (u - 1) 3
            omega⟩,
          ⟨k * (3 * m) + 3 * r, by
            have hdiv : 3 * m * k + u = i.1 := Nat.div_add_mod i.1 (3 * m)
            have hmul : k * (3 * m) = 3 * m * k := mul_comm _ _
            have hdiv' : 3 * r + q = u - 1 := Nat.div_add_mod (u - 1) 3
            omega⟩]
      else
        .sum [(1, ⟨k * (3 * m) + 3 * r + 2, by
            have hdiv : 3 * m * k + u = i.1 := Nat.div_add_mod i.1 (3 * m)
            have hmul : k * (3 * m) = 3 * m * k := mul_comm _ _
            have hdiv' : 3 * r + q = u - 1 := Nat.div_add_mod (u - 1) 3
            omega⟩)]

/-- Right-comb smooth, structured-decomposable, alternating, univariate PC computing
`∑ k : Fin L, coeff k * ∏ i : Fin (m + 1), factor k i (v i)`. -/
def monomialSumCircuit (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (_hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    ProbabilisticCircuit ℝ (fun _ : Fin (m + 1) => Bool) where
  numNodes := L * (3 * m) + 1
  nodes := monSumNode m hm L coeff factor
  root := ⟨L * (3 * m), by omega⟩

private theorem monSum_numNodes (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).numNodes = L * (3 * m) + 1 := rfl

private theorem monSumNode_base (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) (k : Fin L) :
    (monomialSumCircuit m hm L hL coeff factor).nodes
      ⟨k.1 * (3 * m), by
        rw [monSum_numNodes]; have := monSum_block_lt k (show 0 < 3 * m by omega); omega⟩ =
      .input {Fin.last m} (fun a =>
        factor k (Fin.last m) (a ⟨Fin.last m, Finset.mem_singleton_self _⟩)) := by
  change monSumNode m hm L coeff factor ⟨k.1 * (3 * m), _⟩ = _
  unfold monSumNode
  have hlt := monSum_block_lt k (show 0 < 3 * m by omega)
  have hne : k.1 * (3 * m) ≠ L * (3 * m) := by omega
  have hmod : (k.1 * (3 * m)) % (3 * m) = 0 := Nat.mul_mod_left k.1 (3 * m)
  have hdiv : (k.1 * (3 * m)) / (3 * m) = k.1 := Nat.mul_div_cancel k.1 (by omega)
  simp only [hne, ↓reduceDIte, hmod]
  exact congrArg
    (fun k' : Fin L =>
      (NodeKind.input {Fin.last m}
        (fun a => factor k' (Fin.last m) (a ⟨Fin.last m, Finset.mem_singleton_self _⟩)) :
        NodeKind ℝ (fun _ => Bool) (k.1 * (3 * m))))
    (Fin.ext hdiv)

private theorem monSumNode_leaf (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ)
    (k : Fin L) (r : ℕ) (hr : r < m) :
    (monomialSumCircuit m hm L hL coeff factor).nodes
      ⟨k.1 * (3 * m) + 3 * r + 1, by
        rw [monSum_numNodes]
        have := monSum_block_lt k (show 3 * r + 1 < 3 * m by omega); omega⟩ =
      .input {⟨m - 1 - r, by omega⟩} (fun a =>
        factor k ⟨m - 1 - r, by omega⟩
          (a ⟨⟨m - 1 - r, by omega⟩, Finset.mem_singleton_self _⟩)) := by
  have hlt := monSum_block_lt k (show 3 * r + 1 < 3 * m by omega)
  have hlt_n : k.1 * (3 * m) + 3 * r + 1 < L * (3 * m) + 1 := by omega
  change monSumNode m hm L coeff factor ⟨k.1 * (3 * m) + 3 * r + 1, hlt_n⟩ = _
  unfold monSumNode
  have hne : k.1 * (3 * m) + 3 * r + 1 ≠ L * (3 * m) := by omega
  have hmod : (k.1 * (3 * m) + 3 * r + 1) % (3 * m) = 3 * r + 1 := by
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (k.1 * (3 * m) + 3 * r + 1) / (3 * m) = k.1 := by
    rw [add_assoc, mul_comm k.1 (3 * m), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have hu0 : (k.1 * (3 * m) + 3 * r + 1) % (3 * m) ≠ 0 := by omega
  have hq0 : ((k.1 * (3 * m) + 3 * r + 1) % (3 * m) - 1) % 3 = 0 := by rw [hmod]; omega
  simp only [hne, ↓reduceDIte, hu0, hq0]
  let f : Fin L × Fin (m + 1) → NodeKind ℝ (fun _ => Bool) (k.1 * (3 * m) + 3 * r + 1) :=
    fun p => .input {p.2} (fun a => factor p.1 p.2 (a ⟨p.2, Finset.mem_singleton_self _⟩))
  have hp_eq :
      ((⟨(k.1 * (3 * m) + 3 * r + 1) / (3 * m),
          Nat.div_lt_of_lt_mul (mul_comm L (3 * m) ▸ (by omega))⟩ : Fin L),
       (⟨m - 1 - ((k.1 * (3 * m) + 3 * r + 1) % (3 * m) - 1) / 3, by omega⟩ : Fin (m + 1))) =
      (k, ⟨m - 1 - r, by omega⟩) :=
    Prod.ext (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]; omega))
  exact congrArg f hp_eq

private theorem monSumNode_prod (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ)
    (k : Fin L) (r : ℕ) (hr : r < m) :
    (monomialSumCircuit m hm L hL coeff factor).nodes
      ⟨k.1 * (3 * m) + 3 * r + 2, by
        rw [monSum_numNodes]
        have := monSum_block_lt k (show 3 * r + 2 < 3 * m by omega); omega⟩ =
      .prod [⟨k.1 * (3 * m) + 3 * r + 1, by dsimp; omega⟩,
        ⟨k.1 * (3 * m) + 3 * r, by dsimp; omega⟩] := by
  change monSumNode m hm L coeff factor ⟨k.1 * (3 * m) + 3 * r + 2, _⟩ = _
  unfold monSumNode
  have hlt := monSum_block_lt k (show 3 * r + 2 < 3 * m by omega)
  have hne : k.1 * (3 * m) + 3 * r + 2 ≠ L * (3 * m) := by omega
  have hmod : (k.1 * (3 * m) + 3 * r + 2) % (3 * m) = 3 * r + 2 := by
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (k.1 * (3 * m) + 3 * r + 2) / (3 * m) = k.1 := by
    rw [add_assoc, mul_comm k.1 (3 * m), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have hne0 : 3 * r + 2 ≠ 0 := by omega
  have hq1 : (3 * r + 2 - 1) % 3 = 1 := by omega
  have hr' : (3 * r + 2 - 1) / 3 = r := by omega
  simp only [hne, ↓reduceDIte, hmod, hne0, hq1, Nat.one_ne_zero, hdiv, hr']

private theorem monSumNode_sum (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ)
    (k : Fin L) (r : ℕ) (hr : r + 1 < m) :
    (monomialSumCircuit m hm L hL coeff factor).nodes
      ⟨k.1 * (3 * m) + 3 * (r + 1), by
        rw [monSum_numNodes]
        have := monSum_block_lt k (show 3 * (r + 1) < 3 * m by omega); omega⟩ =
      .sum [(1, ⟨k.1 * (3 * m) + 3 * r + 2, by dsimp; omega⟩)] := by
  change monSumNode m hm L coeff factor ⟨k.1 * (3 * m) + 3 * (r + 1), _⟩ = _
  unfold monSumNode
  have hlt := monSum_block_lt k (show 3 * (r + 1) < 3 * m by omega)
  have hne : k.1 * (3 * m) + 3 * (r + 1) ≠ L * (3 * m) := by omega
  have hmod : (k.1 * (3 * m) + 3 * (r + 1)) % (3 * m) = 3 * (r + 1) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (k.1 * (3 * m) + 3 * (r + 1)) / (3 * m) = k.1 := by
    rw [mul_comm k.1 (3 * m), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hne0 : 3 * (r + 1) ≠ 0 := by omega
  have hq2 : (3 * (r + 1) - 1) % 3 = 2 := by omega
  have hr' : (3 * (r + 1) - 1) / 3 = r := by omega
  simp only [hne, ↓reduceDIte, hmod, hne0, hq2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hdiv, hr']

private theorem monSumNode_root (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).nodes
      (monomialSumCircuit m hm L hL coeff factor).root =
      .sum (List.ofFn (fun k : Fin L =>
        (coeff k, ⟨k.1 * (3 * m) + (3 * m - 1), by
          dsimp [monomialSumCircuit]
          exact monSum_block_lt k (by omega)⟩))) := by
  change monSumNode m hm L coeff factor ⟨L * (3 * m), by omega⟩ = _
  unfold monSumNode
  simp only [↓reduceDIte]
  rfl

private theorem monSum_scope_step (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) (k : Fin L) :
    ∀ t (ht : t < m),
      (monomialSumCircuit m hm L hL coeff factor).scopeNode
        ⟨k.1 * (3 * m) + 3 * t, by
          rw [monSum_numNodes]
          have := monSum_block_lt k (show 3 * t < 3 * m by omega); omega⟩ =
        sqSuffixScope m t ∧
      (monomialSumCircuit m hm L hL coeff factor).scopeNode
        ⟨k.1 * (3 * m) + 3 * t + 2, by
          rw [monSum_numNodes]
          have := monSum_block_lt k (show 3 * t + 2 < 3 * m by omega); omega⟩ =
        sqSuffixScope m (t + 1) := by
  let C := monomialSumCircuit m hm L hL coeff factor
  intro t
  induction t with
  | zero =>
    intro ht
    have h0 : C.scopeNode ⟨k.1 * (3 * m), by
        rw [monSum_numNodes]; have := monSum_block_lt k (by omega : 0 < 3 * m); omega⟩ =
        sqSuffixScope m 0 := by
      rw [C.scopeNode_input _ _ _ (monSumNode_base m hm L hL coeff factor k), sqSuffixScope_zero]
    have hleaf : C.scopeNode ⟨k.1 * (3 * m) + 3 * 0 + 1, by
        rw [monSum_numNodes]; have := monSum_block_lt k (by omega : 3 * 0 + 1 < 3 * m); omega⟩ =
        {⟨m - 1 - 0, by omega⟩} :=
      C.scopeNode_input _ _ _ (monSumNode_leaf m hm L hL coeff factor k 0 ht)
    refine ⟨by simpa using h0, ?_⟩
    rw [C.scopeNode_prod _ _ (monSumNode_prod m hm L hL coeff factor k 0 ht)]
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert, Finset.biUnion_empty,
      Finset.union_empty, hleaf, show C.scopeNode ⟨k.1 * (3 * m) + 3 * 0, _⟩ = sqSuffixScope m 0
        from by simpa using h0, Finset.singleton_union]
    exact (sqSuffixScope_succ m 0 ht).symm
  | succ s ih =>
    intro hsm
    obtain ⟨_, hprev⟩ := ih (by omega)
    have hsum : C.scopeNode ⟨k.1 * (3 * m) + 3 * (s + 1), by
        rw [monSum_numNodes]
        have := monSum_block_lt k (by omega : 3 * (s + 1) < 3 * m); omega⟩ =
        sqSuffixScope m (s + 1) := by
      rw [C.scopeNode_sum _ _ (monSumNode_sum m hm L hL coeff factor k s hsm)]
      simpa using hprev
    have hleaf : C.scopeNode ⟨k.1 * (3 * m) + 3 * (s + 1) + 1, by
        rw [monSum_numNodes]
        have := monSum_block_lt k (by omega : 3 * (s + 1) + 1 < 3 * m); omega⟩ =
        {⟨m - 1 - (s + 1), by omega⟩} :=
      C.scopeNode_input _ _ _ (monSumNode_leaf m hm L hL coeff factor k (s + 1) hsm)
    refine ⟨hsum, ?_⟩
    rw [C.scopeNode_prod _ _ (monSumNode_prod m hm L hL coeff factor k (s + 1) hsm)]
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert, Finset.biUnion_empty,
      Finset.union_empty, hleaf, hsum, Finset.singleton_union]
    exact (sqSuffixScope_succ m (s + 1) hsm).symm

/-- Root scope of `monomialSumCircuit` is `Finset.univ`. -/
theorem monomialSumCircuit_scope (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).scope = Finset.univ := by
  let C := monomialSumCircuit m hm L hL coeff factor
  let k0 : Fin L := ⟨0, hL⟩
  have hlt0 : k0.1 * (3 * m) + (3 * m - 1) < L * (3 * m) := monSum_block_lt k0 (by omega)
  rw [ProbabilisticCircuit.scope_eq_scopeNode_root,
    C.scopeNode_sum _ _ (monSumNode_root m hm L hL coeff factor)]
  ext v
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_ofFn, Finset.mem_univ,
    iff_true]
  refine ⟨⟨k0.1 * (3 * m) + (3 * m - 1), hlt0⟩, ⟨(coeff k0, _), ⟨k0, rfl⟩, rfl⟩, ?_⟩
  have htop := (monSum_scope_step m hm L hL coeff factor k0 (m - 1) (by omega)).2
  have hidx : (⟨k0.1 * (3 * m) + (3 * m - 1), by rw [monSum_numNodes]; omega⟩ : Fin C.numNodes) =
      ⟨k0.1 * (3 * m) + 3 * (m - 1) + 2, by rw [monSum_numNodes]; omega⟩ := by
    ext; dsimp; omega
  have htop' : C.scopeNode ⟨k0.1 * (3 * m) + (3 * m - 1), by rw [monSum_numNodes]; omega⟩ =
      Finset.univ := by
    rw [hidx, htop, show m - 1 + 1 = m by omega, sqSuffixScope_top]
  rw [htop']
  exact Finset.mem_univ v

/-- `monomialSumCircuit` computes `∑ k, coeff k * ∏ i, factor k i (v i)`. -/
theorem monomialSumCircuit_eval (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) (v : Fin (m + 1) → Bool) :
    (monomialSumCircuit m hm L hL coeff factor).eval v =
      ∑ k : Fin L, coeff k * ∏ i : Fin (m + 1), factor k i (v i) := by
  let C := monomialSumCircuit m hm L hL coeff factor
  have hstep : ∀ (k : Fin L) (t : ℕ) (ht : t < m),
      C.evalNode v ⟨k.1 * (3 * m) + 3 * t, by
          rw [monSum_numNodes]
          have := monSum_block_lt k (show 3 * t < 3 * m by omega); omega⟩ =
        ∏ i ∈ sqSuffixScope m t, factor k i (v i) ∧
      C.evalNode v ⟨k.1 * (3 * m) + 3 * t + 2, by
          rw [monSum_numNodes]
          have := monSum_block_lt k (show 3 * t + 2 < 3 * m by omega); omega⟩ =
        ∏ i ∈ sqSuffixScope m (t + 1), factor k i (v i) := by
    intro k t
    induction t with
    | zero =>
      intro ht
      have h0 : C.evalNode v ⟨k.1 * (3 * m), by
          rw [monSum_numNodes]; have := monSum_block_lt k (by omega : 0 < 3 * m); omega⟩ =
          ∏ i ∈ sqSuffixScope m 0, factor k i (v i) := by
        rw [C.evalNode_input v _ _ _ (monSumNode_base m hm L hL coeff factor k),
          sqSuffixScope_zero, Finset.prod_singleton]
      have hleaf : C.evalNode v ⟨k.1 * (3 * m) + 3 * 0 + 1, by
          rw [monSum_numNodes]; have := monSum_block_lt k (by omega : 3 * 0 + 1 < 3 * m); omega⟩ =
          factor k ⟨m - 1 - 0, by omega⟩ (v ⟨m - 1 - 0, by omega⟩) :=
        C.evalNode_input v _ _ _ (monSumNode_leaf m hm L hL coeff factor k 0 ht)
      refine ⟨by simpa using h0, ?_⟩
      rw [C.evalNode_prod v _ _ (monSumNode_prod m hm L hL coeff factor k 0 ht),
        sqSuffixScope_succ m 0 ht, Finset.prod_insert (notMem_sqSuffixScope m 0 ht)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hleaf,
        show C.evalNode v ⟨k.1 * (3 * m) + 3 * 0, _⟩ =
          ∏ i ∈ sqSuffixScope m 0, factor k i (v i) from by simpa using h0]
    | succ s ih =>
      intro hsm
      obtain ⟨_, hprev⟩ := ih (by omega)
      have hsum : C.evalNode v ⟨k.1 * (3 * m) + 3 * (s + 1), by
          rw [monSum_numNodes]
          have := monSum_block_lt k (by omega : 3 * (s + 1) < 3 * m); omega⟩ =
          ∏ i ∈ sqSuffixScope m (s + 1), factor k i (v i) := by
        rw [C.evalNode_sum v _ _ (monSumNode_sum m hm L hL coeff factor k s hsm)]
        simpa using hprev
      have hleaf : C.evalNode v ⟨k.1 * (3 * m) + 3 * (s + 1) + 1, by
          rw [monSum_numNodes]
          have := monSum_block_lt k (by omega : 3 * (s + 1) + 1 < 3 * m); omega⟩ =
          factor k ⟨m - 1 - (s + 1), by omega⟩ (v ⟨m - 1 - (s + 1), by omega⟩) :=
        C.evalNode_input v _ _ _ (monSumNode_leaf m hm L hL coeff factor k (s + 1) hsm)
      refine ⟨hsum, ?_⟩
      rw [C.evalNode_prod v _ _ (monSumNode_prod m hm L hL coeff factor k (s + 1) hsm),
        sqSuffixScope_succ m (s + 1) hsm,
        Finset.prod_insert (notMem_sqSuffixScope m (s + 1) hsm)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hleaf, hsum]
  rw [ProbabilisticCircuit.eval_eq_evalNode_root,
    C.evalNode_sum v _ _ (monSumNode_root m hm L hL coeff factor)]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [Function.comp_apply]
  congr 1
  have htop := (hstep k (m - 1) (by omega)).2
  have hidx : (⟨k.1 * (3 * m) + (3 * m - 1), by
      rw [monSum_numNodes]; have := monSum_block_lt k (by omega : 3 * m - 1 < 3 * m); omega⟩ :
      Fin C.numNodes) =
      ⟨k.1 * (3 * m) + 3 * (m - 1) + 2, by
      rw [monSum_numNodes]
      have := monSum_block_lt k (by omega : 3 * (m - 1) + 2 < 3 * m); omega⟩ := by
    ext; dsimp; omega
  rw [hidx, htop, show m - 1 + 1 = m by omega, sqSuffixScope_top]

/-- `monomialSumCircuit` has univariate inputs. -/
theorem monomialSumCircuit_hasUnivariateInputs (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).HasUnivariateInputs := by
  rw [ProbabilisticCircuit.hasUnivariateInputs_iff]
  intro i sc fn hn
  change monSumNode m hm L coeff factor i = .input sc fn at hn
  unfold monSumNode at hn
  dsimp only at hn
  split_ifs at hn
  all_goals cases hn
  all_goals exact Finset.card_singleton _

/-- `monomialSumCircuit` has proper internal nodes. -/
theorem monomialSumCircuit_hasProperInternalNodes (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).HasProperInternalNodes := by
  rw [ProbabilisticCircuit.hasProperInternalNodes_iff]
  constructor
  · intro i cs hn
    change monSumNode m hm L coeff factor i = .sum cs at hn
    unfold monSumNode at hn
    dsimp only at hn
    split_ifs at hn
    all_goals cases hn
    · simp; omega
    · simp
  · intro i cs hn
    change monSumNode m hm L coeff factor i = .prod cs at hn
    unfold monSumNode at hn
    dsimp only at hn
    split_ifs at hn
    cases hn
    simp

/-- `monomialSumCircuit` is smooth, decomposable, and structured-decomposable. -/
theorem monomialSumCircuit_isStructuredDecomposable (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).IsStructuredDecomposable := by
  let C := monomialSumCircuit m hm L hL coeff factor
  have hprod_info : ∀ (i : Fin C.numNodes) (cs : List (Fin i.1)),
      C.nodes i = .prod cs →
      let r := (i.1 % (3 * m) - 1) / 3
      r < m ∧
      C.scopeNode i = sqSuffixScope m (r + 1) ∧
      C.prodChildScopes cs = {{⟨m - 1 - r, by omega⟩}, sqSuffixScope m r} ∧
      cs.Pairwise (fun c₁ c₂ =>
        Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
          (C.scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩)) := by
    intro i cs hn
    have hi_lt : i.1 < L * (3 * m) + 1 := i.2
    have hnd : monSumNode m hm L coeff factor i = .prod cs := hn
    unfold monSumNode at hnd
    have hne : i.1 ≠ L * (3 * m) := by intro h; simp [h] at hnd
    simp only [hne, ↓reduceDIte] at hnd
    set k := i.1 / (3 * m) with hk_def
    set u := i.1 % (3 * m) with hu_def
    have hk_lt : k < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hu_lt : u < 3 * m := Nat.mod_lt _ (by omega)
    have hu0 : u ≠ 0 := by intro h; simp [← hu_def, h] at hnd
    simp only [← hu_def, hu0, ↓reduceDIte] at hnd
    set r := (u - 1) / 3 with hr_def
    set q := (u - 1) % 3
    have hr_lt : r < m := by omega
    have hq1 : q = 1 := by
      by_contra hnot
      have : q = 0 ∨ q = 2 := by omega
      rcases this with h0 | h2
      · simp [q, h0] at hnd
      · simp [q, h2] at hnd
    simp only [show (u - 1) % 3 = 1 from hq1, Nat.one_ne_zero, ↓reduceDIte] at hnd
    cases hnd
    let kFin : Fin L := ⟨k, hk_lt⟩
    have hlt1 : k * (3 * m) + 3 * r + 1 < L * (3 * m) :=
      monSum_block_lt kFin (show 3 * r + 1 < 3 * m by omega)
    have hlt0 : k * (3 * m) + 3 * r < L * (3 * m) :=
      monSum_block_lt kFin (show 3 * r < 3 * m by omega)
    have hleaf : C.scopeNode ⟨k * (3 * m) + 3 * r + 1, by rw [monSum_numNodes]; omega⟩ =
        {⟨m - 1 - r, by omega⟩} :=
      C.scopeNode_input _ _ _ (monSumNode_leaf m hm L hL coeff factor kFin r hr_lt)
    have hprev : C.scopeNode ⟨k * (3 * m) + 3 * r, by rw [monSum_numNodes]; omega⟩ =
        sqSuffixScope m r :=
      (monSum_scope_step m hm L hL coeff factor kFin r hr_lt).1
    refine ⟨hr_lt, ?_, ?_, ?_⟩
    · rw [C.scopeNode_prod i _ hn]
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
        Finset.biUnion_empty, Finset.union_empty, ← hk_def, ← hu_def, ← hr_def, hleaf, hprev,
        Finset.singleton_union]
      exact (sqSuffixScope_succ m r hr_lt).symm
    · ext S
      rw [C.mem_prodChildScopes_iff]
      simp [← hk_def, ← hu_def, ← hr_def, hleaf, hprev, eq_comm]
    · simp [← hk_def, ← hr_def, hleaf, hprev, notMem_sqSuffixScope m r hr_lt]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro i cs hn c hc
    have hi_lt : i.1 < L * (3 * m) + 1 := i.2
    have hnd : monSumNode m hm L coeff factor i = .sum cs := hn
    unfold monSumNode at hnd
    by_cases htop : i.1 = L * (3 * m)
    · have hi_root : i = C.root := Fin.ext htop
      have hsc_i : C.scopeNode i = Finset.univ := by
        rw [hi_root, ← ProbabilisticCircuit.scope_eq_scopeNode_root]
        exact monomialSumCircuit_scope m hm L hL coeff factor
      simp only [htop, ↓reduceDIte] at hnd
      cases hnd
      rw [hsc_i]
      rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
      have htop_k := (monSum_scope_step m hm L hL coeff factor k (m - 1) (by omega)).2
      have hlt_k : k.1 * (3 * m) + (3 * m - 1) < L * (3 * m) :=
        monSum_block_lt k (by omega)
      have hlt_k2 : k.1 * (3 * m) + (3 * (m - 1) + 2) < L * (3 * m) :=
        monSum_block_lt k (by omega)
      have hidx : (⟨k.1 * (3 * m) + (3 * m - 1), by rw [monSum_numNodes]; omega⟩ :
          Fin C.numNodes) =
          ⟨k.1 * (3 * m) + 3 * (m - 1) + 2, by rw [monSum_numNodes]; omega⟩ := by
        ext; dsimp; omega
      change C.scopeNode ⟨k.1 * (3 * m) + (3 * m - 1), by rw [monSum_numNodes]; omega⟩ =
        Finset.univ
      rw [hidx, htop_k, show m - 1 + 1 = m by omega, sqSuffixScope_top]
    · simp only [htop, ↓reduceDIte] at hnd
      set k := i.1 / (3 * m) with hk_def
      set u := i.1 % (3 * m) with hu_def
      have hk_lt : k < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hu_lt : u < 3 * m := Nat.mod_lt _ (by omega)
      have hu0 : u ≠ 0 := by intro h; simp [← hu_def, h] at hnd
      simp only [← hu_def, hu0, ↓reduceDIte] at hnd
      set r := (u - 1) / 3
      set q := (u - 1) % 3
      have hq2 : q = 2 := by
        by_contra hnot
        have : q = 0 ∨ q = 1 := by omega
        rcases this with h0 | h1
        · simp [q, h0] at hnd
        · simp [q, h1] at hnd
      have hr1 : r + 1 < m := by omega
      simp only [show (u - 1) % 3 = 2 from hq2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
        ↓reduceDIte] at hnd
      cases hnd
      simp only [List.mem_singleton] at hc
      subst hc
      let kFin : Fin L := ⟨k, hk_lt⟩
      have hlt_s : k * (3 * m) + 3 * (r + 1) < L * (3 * m) :=
        monSum_block_lt kFin (show 3 * (r + 1) < 3 * m by omega)
      have hi_eq : i = ⟨k * (3 * m) + 3 * (r + 1), by rw [monSum_numNodes]; omega⟩ := by
        ext
        have hdiv : 3 * m * k + u = i.1 := Nat.div_add_mod i.1 (3 * m)
        have hmul : k * (3 * m) = 3 * m * k := mul_comm _ _
        have hdiv' : 3 * r + q = u - 1 := Nat.div_add_mod (u - 1) 3
        dsimp; omega
      have hsc_i : C.scopeNode i = sqSuffixScope m (r + 1) := by
        rw [hi_eq]; exact (monSum_scope_step m hm L hL coeff factor kFin (r + 1) hr1).1
      rw [hsc_i]
      exact (monSum_scope_step m hm L hL coeff factor kFin r (by omega)).2
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro i cs hn
    exact (hprod_info i cs hn).2.2.2
  · intro i j cs₁ cs₂ hn₁ hn₂ hsc
    obtain ⟨hr₁, hsc₁, hcs₁, _⟩ := hprod_info i cs₁ hn₁
    obtain ⟨hr₂, hsc₂, hcs₂, _⟩ := hprod_info j cs₂ hn₂
    rw [hsc₁, hsc₂] at hsc
    have hcard := congrArg Finset.card hsc
    rw [sqSuffixScope_card m _ (by omega), sqSuffixScope_card m _ (by omega)] at hcard
    have hr_eq : (i.1 % (3 * m) - 1) / 3 = (j.1 % (3 * m) - 1) / 3 := by omega
    rw [hcs₁, hcs₂]
    simp only [hr_eq]

/-- `monomialSumCircuit` alternates between sum and product nodes. -/
theorem monomialSumCircuit_isAlternating (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).IsAlternating := by
  rw [ProbabilisticCircuit.isAlternating_iff]
  constructor
  · intro i cs hn c hc cs' hsum
    have hi_lt : i.1 < L * (3 * m) + 1 := i.2
    have hnd : monSumNode m hm L coeff factor i = .sum cs := hn
    unfold monSumNode at hnd
    have hch_prod : c.2.1 ≠ L * (3 * m) ∧ c.2.1 % (3 * m) ≠ 0 ∧
        (c.2.1 % (3 * m) - 1) % 3 = 1 := by
      by_cases htop : i.1 = L * (3 * m)
      · simp only [htop, ↓reduceDIte] at hnd
        cases hnd
        rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
        have hlt := monSum_block_lt k (show 3 * m - 1 < 3 * m by omega)
        have hmod : (k.1 * (3 * m) + (3 * m - 1)) % (3 * m) = 3 * m - 1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only
        refine ⟨by omega, by rw [hmod]; omega, by rw [hmod]; omega⟩
      · simp only [htop, ↓reduceDIte] at hnd
        set k := i.1 / (3 * m)
        set u := i.1 % (3 * m) with hu_def
        have hu_lt : u < 3 * m := Nat.mod_lt _ (by omega)
        have hu0 : u ≠ 0 := by intro h; simp [← hu_def, h] at hnd
        simp only [← hu_def, hu0, ↓reduceDIte] at hnd
        set r := (u - 1) / 3
        set q := (u - 1) % 3
        have hq2 : q = 2 := by
          by_contra hnot
          have : q = 0 ∨ q = 1 := by omega
          rcases this with h0 | h1
          · simp [q, h0] at hnd
          · simp [q, h1] at hnd
        simp only [show (u - 1) % 3 = 2 from hq2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          ↓reduceDIte] at hnd
        cases hnd
        simp only [List.mem_singleton] at hc
        subst hc
        have hmod : (k * (3 * m) + 3 * r + 2) % (3 * m) = 3 * r + 2 := by
          rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hk_lt : k < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        have hlt := monSum_block_lt (⟨k, hk_lt⟩ : Fin L) (show 3 * r + 2 < 3 * m by omega)
        dsimp only [k] at hlt ⊢
        refine ⟨by omega, by rw [hmod]; omega, by rw [hmod]; omega⟩
    change monSumNode m hm L coeff factor ⟨c.2.1, lt_trans c.2.2 i.2⟩ = .sum cs' at hsum
    unfold monSumNode at hsum
    simp only [hch_prod.1, hch_prod.2.1, hch_prod.2.2, Nat.one_ne_zero, ↓reduceDIte] at hsum
    cases hsum
  · intro i cs hn c hc cs' hprod
    have hi_lt : i.1 < L * (3 * m) + 1 := i.2
    have hnd : monSumNode m hm L coeff factor i = .prod cs := hn
    unfold monSumNode at hnd
    have hne : i.1 ≠ L * (3 * m) := by intro h; simp [h] at hnd
    simp only [hne, ↓reduceDIte] at hnd
    set k := i.1 / (3 * m)
    set u := i.1 % (3 * m) with hu_def
    have hu_lt : u < 3 * m := Nat.mod_lt _ (by omega)
    have hu0 : u ≠ 0 := by intro h; simp [← hu_def, h] at hnd
    simp only [← hu_def, hu0, ↓reduceDIte] at hnd
    set r := (u - 1) / 3
    set q := (u - 1) % 3
    have hq1 : q = 1 := by
      by_contra hnot
      have : q = 0 ∨ q = 2 := by omega
      rcases this with h0 | h2
      · simp [q, h0] at hnd
      · simp [q, h2] at hnd
    simp only [show (u - 1) % 3 = 1 from hq1, Nat.one_ne_zero, ↓reduceDIte] at hnd
    cases hnd
    have hch_ne : c.1 ≠ L * (3 * m) ∧
        (c.1 % (3 * m) = 0 ∨ (c.1 % (3 * m) - 1) % 3 = 0 ∨ (c.1 % (3 * m) - 1) % 3 = 2) := by
      have hk_lt : k < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have hlt := monSum_block_lt (⟨k, hk_lt⟩ : Fin L) (show 3 * r + 1 < 3 * m by omega)
        have hmod : (k * (3 * m) + 3 * r + 1) % (3 * m) = 3 * r + 1 := by
          rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [k] at hlt ⊢
        exact ⟨by omega, Or.inr (Or.inl (by rw [hmod]; omega))⟩
      · have hlt := monSum_block_lt (⟨k, hk_lt⟩ : Fin L) (show 3 * r < 3 * m by omega)
        have hmod : (k * (3 * m) + 3 * r) % (3 * m) = 3 * r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [k] at hlt ⊢
        by_cases hr0 : r = 0
        · exact ⟨by omega, Or.inl (by rw [hmod, hr0])⟩
        · exact ⟨by omega, Or.inr (Or.inr (by rw [hmod]; omega))⟩
    change monSumNode m hm L coeff factor ⟨c.1, lt_trans c.2 i.2⟩ = .prod cs' at hprod
    unfold monSumNode at hprod
    simp only [hch_ne.1, ↓reduceDIte] at hprod
    rcases hch_ne.2 with h0 | hq0 | hq2
    · simp only [h0, ↓reduceDIte] at hprod; cases hprod
    · by_cases hu' : c.1 % (3 * m) = 0
      · simp only [hu', ↓reduceDIte] at hprod; cases hprod
      · simp only [hu', hq0, ↓reduceDIte] at hprod; cases hprod
    · by_cases hu' : c.1 % (3 * m) = 0
      · simp only [hu', ↓reduceDIte] at hprod; cases hprod
      · simp only [hu', hq2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte] at hprod
        cases hprod

/-- `monomialSumCircuit` has size at most `7 * L * (m + 1)`. -/
theorem monomialSumCircuit_size_le (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (hL : 1 ≤ L)
    (coeff : Fin L → ℝ) (factor : Fin L → Fin (m + 1) → Bool → ℝ) :
    (monomialSumCircuit m hm L hL coeff factor).size ≤ 7 * L * (m + 1) := by
  rw [ProbabilisticCircuit.size_eq_sum_outDegree]
  change ∑ i : Fin (L * (3 * m) + 1), (monSumNode m hm L coeff factor i).outDegree ≤ _
  rw [Fin.sum_univ_castSucc]
  have hlast : (monSumNode m hm L coeff factor (Fin.last (L * (3 * m)))).outDegree = L := by
    unfold monSumNode
    simp
  have hlt : ∀ i : Fin (L * (3 * m)),
      (monSumNode m hm L coeff factor i.castSucc).outDegree ≤ 2 := by
    intro i
    unfold monSumNode
    have hne : i.castSucc.1 ≠ L * (3 * m) := ne_of_lt i.2
    simp only [hne, ↓reduceDIte]
    split_ifs <;> simp
  have hsum : ∑ i : Fin (L * (3 * m)), (monSumNode m hm L coeff factor i.castSucc).outDegree ≤
      2 * (L * (3 * m)) := by
    calc ∑ i : Fin (L * (3 * m)), (monSumNode m hm L coeff factor i.castSucc).outDegree
        ≤ ∑ _i : Fin (L * (3 * m)), 2 := Finset.sum_le_sum (fun i _ => hlt i)
      _ = 2 * (L * (3 * m)) := by simp [mul_comm]
  rw [hlast]
  nlinarith

end MonomialSumCircuit

section TheoremOne

/-- The graph edge-disjointness function `f_π(v) = 1 - ∑_{(u, w) ∈ E(π)} v_u v_w` whose square
exhibits the exponential succinctness of squared PCs over monotone PCs. -/
private def permGraphFunc {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) (v : Fin d → Bool) : ℝ :=
  1 - ∑ e ∈ permEdges π, if v e.1 && v e.2 then (1 : ℝ) else 0

/-- Theorem 1 (`thm:sq_succinct`, `main.tex:185-187`, Loconte et al. ICLR 2024): There exists a
family of non-negative functions `p_d : (Fin d → Bool) → ℝ` and an explicit constant `c > 0` such
that:
1. For every `d`, `p_d(v) ≥ 0`;
2. For every `d ≥ 2`, there exists a smooth, structured-decomposable, alternating, univariate real
   PC `C` with `p_d(v) = f_C(v)^2` and quadratic size `|C| ≤ 35 * d^2`;
3. For all sufficiently large `d` (`d ≥ 8640`), every monotone, smooth, structured-decomposable PC
   `C'` (with small `≤ 1` input scopes) computing `p_d` has exponential size `|C'| > 2^{c d}`. -/
theorem squared_exponentially_more_succinct_than_monotone :
    ∃ (p : ∀ d : ℕ, (Fin d → Bool) → ℝ) (c : ℝ) (D₀ : ℕ),
      0 < c ∧
      (∀ d v, 0 ≤ p d v) ∧
      (∀ d : ℕ, 2 ≤ d →
        ∃ C : ProbabilisticCircuit ℝ (fun _ : Fin d => Bool),
          C.IsStructuredDecomposable ∧ C.IsAlternating ∧
          C.HasUnivariateInputs ∧ C.HasProperInternalNodes ∧
          C.scope = Finset.univ ∧ C.size ≤ 35 * d ^ 2 ∧
          ∀ v, (C.eval v) ^ 2 = p d v) ∧
      (∀ d : ℕ, D₀ ≤ d →
        ∀ C' : ProbabilisticCircuit ℝ (fun _ : Fin d => Bool),
          C'.IsMonotone →
          C'.IsStructuredDecomposable →
          C'.HasSmallInputScopes 1 →
          C'.scope = Finset.univ →
          (∀ v, C'.eval v = p d v) →
          (2 : ℝ) ^ (c * (d : ℝ)) < (C'.size : ℝ)) := by
  let πFam (d : ℕ) : Fin 4 → Equiv.Perm (Fin d) :=
    if h : 300 ≤ d then Classical.choose (exists_four_perm_expander d h) else fun _ => 1
  have hπFam : ∀ (d : ℕ) (hd : 300 ≤ d) (A : Finset (Fin d)),
      d ≤ 3 * A.card → 3 * A.card ≤ 2 * d → ∃ m : Fin 4, d / 30 < crossCount A (πFam d m) := by
    intro d hd
    simp only [πFam, hd, ↓reduceDIte]
    exact Classical.choose_spec (exists_four_perm_expander d hd)
  let p (d : ℕ) (v : Fin d → Bool) : ℝ := (permGraphFunc (πFam d) v) ^ 2
  let c : ℝ := Real.log (3 / 2) / (8640 * Real.log 2)
  have hc_pos : 0 < c := by
    have h1 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    exact div_pos h1 (by positivity)
  refine ⟨p, c, 8640, hc_pos, fun d v => sq_nonneg _, ?_, ?_⟩
  · intro d hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hm : 1 ≤ m := by omega
    let E := permEdges (πFam (m + 1))
    let L := E.card + 1
    have hL : 1 ≤ L := by omega
    let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
    let coeff : Fin L → ℝ := fun k => if k.1 = 0 then 1 else -1
    let factor : Fin L → Fin (m + 1) → Bool → ℝ := fun k i b =>
      if hk : k.1 = 0 then 1
      else
        let e := (eE ⟨k.1 - 1, by omega⟩).1
        if i = e.1 ∨ i = e.2 then (if b then 1 else 0) else 1
    let C := monomialSumCircuit m hm L hL coeff factor
    refine ⟨C,
      monomialSumCircuit_isStructuredDecomposable m hm L hL coeff factor,
      monomialSumCircuit_isAlternating m hm L hL coeff factor,
      monomialSumCircuit_hasUnivariateInputs m hm L hL coeff factor,
      monomialSumCircuit_hasProperInternalNodes m hm L hL coeff factor,
      monomialSumCircuit_scope m hm L hL coeff factor, ?_, ?_⟩
    · have hEcard : E.card ≤ 4 * (m + 1) := card_permEdges_le (πFam (m + 1))
      have hL_le : L ≤ 5 * (m + 1) := by dsimp only [L]; omega
      have hsz := monomialSumCircuit_size_le m hm L hL coeff factor
      change C.size ≤ 35 * (m + 1) ^ 2
      nlinarith
    · intro v
      change (C.eval v) ^ 2 = (permGraphFunc (πFam (m + 1)) v) ^ 2
      congr 1
      rw [monomialSumCircuit_eval, Fin.sum_univ_succ]
      have h0 : coeff 0 * ∏ i : Fin (m + 1), factor 0 i (v i) = 1 := by
        simp [coeff, factor]
      rw [h0]
      unfold permGraphFunc
      rw [sub_eq_add_neg]
      congr 1
      have hsum_e : (∑ k : Fin E.card, coeff k.succ * ∏ i : Fin (m + 1), factor k.succ i (v i)) =
          -∑ e : E, if v e.1.1 && v e.1.2 then (1 : ℝ) else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv eE _ _ (fun k => ?_)
        have hk0 : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
        have hidx : (⟨k.succ.1 - 1, by omega⟩ : Fin E.card) = k := Fin.ext rfl
        have he_lt : (eE k).1.1 < (eE k).1.2 := (mem_permEdges_iff _).mp (eE k).2 |>.1
        have he_ne : (eE k).1.1 ≠ (eE k).1.2 := ne_of_lt he_lt
        simp only [coeff, factor, hk0, ↓reduceIte, ↓reduceDIte, hidx, neg_one_mul]
        congr 1
        have hprod : (∏ i : Fin (m + 1),
            if i = (eE k).1.1 ∨ i = (eE k).1.2 then (if v i then (1 : ℝ) else 0) else 1) =
            (if v (eE k).1.1 then (1 : ℝ) else 0) * (if v (eE k).1.2 then (1 : ℝ) else 0) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          have hfilt :
              Finset.univ.filter (fun i : Fin (m + 1) => i = (eE k).1.1 ∨ i = (eE k).1.2) =
                {(eE k).1.1, (eE k).1.2} := by
            ext i; simp
          rw [hfilt, Finset.prod_pair he_ne]
        rw [hprod]
        cases v (eE k).1.1 <;> cases v (eE k).1.2 <;> simp
      rw [hsum_e, ← Finset.sum_coe_sort E (fun e => if v e.1 && v e.2 then (1 : ℝ) else 0)]
  · intro d hd C' hmono hstruct hsmall hscope heval
    have hd2 : 2 ≤ d := by omega
    have hd300 : 300 ≤ d := by omega
    obtain ⟨X, Y, hunion, hdisj, hX1, hX2, _, _, N, hN_lt, G, H, hG, hH, hfac⟩ :=
      exists_balanced_nonneg_factorization C' hstruct hmono hsmall hscope (by simpa using hd2)
        (fun _ => false)
    have hX1' : d ≤ 3 * X.card := by simpa using hX1
    have hX2' : 3 * X.card ≤ 2 * d := by simpa using hX2
    obtain ⟨m₀, hm₀⟩ := hπFam d hd300 X hX1' hX2'
    let S : Finset (Fin d × Fin d) :=
      (X ×ˢ Y).filter (fun e => permAdj (πFam d) e.1 e.2)
    have hS_card : d / 30 < S.card := by
      have hle : crossCount X (πFam d m₀) ≤ S.card := by
        rw [crossCount_eq]
        refine Finset.card_le_card_of_injOn (fun i => (i, πFam d m₀ i)) ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiX, hniX⟩
          have hiY : πFam d m₀ i ∈ Y :=
            (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ _)).resolve_left hniX
          have hne : i ≠ πFam d m₀ i := fun heq => hniX (heq ▸ hiX)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiX, hiY⟩, hne, m₀, Or.inl rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.fst h
      omega
    let r : ℕ := d / 4320
    have h144r : 144 * r ≤ S.card := by omega
    obtain ⟨u, w, huw_mem, huw_ind⟩ := exists_induced_matching (πFam d) hdisj r S
      (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heXY, hadj⟩
        rcases Finset.mem_product.mp heXY with ⟨heX, heY⟩
        exact ⟨heX, heY, hadj⟩)
      h144r
    let embedX (x : Fin r → Bool) (a : X) : Bool :=
      decide (∃ k : Fin r, u k = a.1 ∧ x k = true)
    let embedY (y : Fin r → Bool) (b : Y) : Bool :=
      decide (∃ k : Fin r, w k = b.1 ∧ y k = true)
    have hu_memX : ∀ k : Fin r, u k ∈ X := fun k =>
      (Finset.mem_product.mp (Finset.mem_filter.mp (huw_mem k)).1).1
    have hw_memY : ∀ k : Fin r, w k ∈ Y := fun k =>
      (Finset.mem_product.mp (Finset.mem_filter.mp (huw_mem k)).1).2
    have huw_adj : ∀ k : Fin r, permAdj (πFam d) (u k) (w k) := fun k =>
      (Finset.mem_filter.mp (huw_mem k)).2
    have hu_inj : Function.Injective u := by
      intro i j hij; by_contra hne; exact (huw_ind i j hne).1 hij
    have hw_inj : Function.Injective w := by
      intro i j hij; by_contra hne; exact (huw_ind i j hne).2.1 hij
    have hrestrict : ∀ (x y : Fin r → Bool),
        p d (mergePartition hunion (embedX x) (embedY y)) = uDisjSq r x y := by
      intro x y
      let v := mergePartition (Dom := fun _ => Bool) hunion (embedX x) (embedY y)
      change (permGraphFunc (πFam d) v) ^ 2 = uDisjSq r x y
      rw [uDisjSq_eq]
      unfold permGraphFunc
      congr 1; congr 1
      have hv_true : ∀ z : Fin d, v z = true ↔
          (∃ k : Fin r, u k = z ∧ x k = true) ∨ (∃ k : Fin r, w k = z ∧ y k = true) := by
        intro z
        by_cases hzX : z ∈ X
        · have hz_notY : z ∉ Y := Finset.disjoint_left.mp hdisj hzX
          have h1 : v z = embedX x ⟨z, hzX⟩ :=
            mergePartition_of_mem (Dom := fun _ => Bool) hunion (embedX x) (embedY y) hzX
          rw [h1]
          simp only [embedX, decide_eq_true_eq]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨k, rfl, _⟩)
            · exact h
            · exact (hz_notY (hw_memY k)).elim
        · have hzY : z ∈ Y :=
            (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ z)).resolve_left hzX
          have h1 : v z = embedY y ⟨z, hzY⟩ :=
            mergePartition_of_mem_right (Dom := fun _ => Bool) hdisj hunion
              (embedX x) (embedY y) hzY
          rw [h1]
          simp only [embedY, decide_eq_true_eq]
          constructor
          · intro h; exact Or.inr h
          · rintro (⟨k, rfl, _⟩ | h)
            · exact (hzX (hu_memX k)).elim
            · exact h
      have hv_uk : ∀ k : Fin r, v (u k) = x k := by
        intro k
        have h1 : v (u k) = embedX x ⟨u k, hu_memX k⟩ :=
          mergePartition_of_mem (Dom := fun _ => Bool) hunion (embedX x) (embedY y) (hu_memX k)
        rw [h1]
        cases hxk : x k
        · simp only [embedX, decide_eq_false_iff_not, not_exists, not_and]
          intro j huj hxj
          have : j = k := hu_inj huj
          subst this; rw [hxk] at hxj; cases hxj
        · simp only [embedX, decide_eq_true_eq]
          exact ⟨k, rfl, hxk⟩
      have hv_wk : ∀ k : Fin r, v (w k) = y k := by
        intro k
        have h1 : v (w k) = embedY y ⟨w k, hw_memY k⟩ :=
          mergePartition_of_mem_right (Dom := fun _ => Bool) hdisj hunion
            (embedX x) (embedY y) (hw_memY k)
        rw [h1]
        cases hyk : y k
        · simp only [embedY, decide_eq_false_iff_not, not_exists, not_and]
          intro j hwj hyj
          have : j = k := hw_inj hwj
          subst this; rw [hyk] at hyj; cases hyj
        · simp only [embedY, decide_eq_true_eq]
          exact ⟨k, rfl, hyk⟩
      let edgeOf (k : Fin r) : Fin d × Fin d :=
        if u k < w k then (u k, w k) else (w k, u k)
      have hedgeOf_mem : ∀ k : Fin r, edgeOf k ∈ permEdges (πFam d) := by
        intro k
        have hadj := huw_adj k
        have hne : u k ≠ w k := hadj.1
        dsimp only [edgeOf]
        split_ifs with hlt
        · exact (mem_permEdges_iff _).mpr ⟨hlt, hadj⟩
        · exact (mem_permEdges_iff _).mpr
            ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, permAdj_symm _ hadj⟩
      have hedgeOf_inj : Function.Injective edgeOf := by
        intro i j heq
        by_contra hne
        have hdi := huw_ind i j hne
        dsimp only [edgeOf] at heq
        split_ifs at heq with h1 h2
        · exact hdi.1 (congrArg Prod.fst heq)
        · have hfst : u i = w j := congrArg Prod.fst heq
          exact Finset.disjoint_left.mp hdisj (hu_memX i) (hfst ▸ hw_memY j)
        · have hfst : w i = u j := congrArg Prod.fst heq
          exact Finset.disjoint_left.mp hdisj (hu_memX j) (hfst ▸ hw_memY i)
        · exact hdi.2.1 (congrArg Prod.fst heq)
      have hedgeOf_val : ∀ k : Fin r,
          (if v (edgeOf k).1 && v (edgeOf k).2 then (1 : ℝ) else 0) =
            (if x k && y k then (1 : ℝ) else 0) := by
        intro k
        dsimp only [edgeOf]
        by_cases hlt : u k < w k
        · simp only [hlt, ↓reduceIte, hv_uk, hv_wk]
        · simp only [hlt, ↓reduceIte, hv_uk, hv_wk, Bool.and_comm]
      have honly : ∀ e ∈ permEdges (πFam d), v e.1 = true → v e.2 = true →
          ∃ k : Fin r, edgeOf k = e := by
        intro e he hv1 hv2
        rcases (mem_permEdges_iff _).mp he with ⟨hlt, hadj⟩
        rcases (hv_true e.1).mp hv1 with ⟨i, hi, _⟩ | ⟨i, hi, _⟩ <;>
          rcases (hv_true e.2).mp hv2 with ⟨j, hj, _⟩ | ⟨j, hj, _⟩
        · exfalso
          by_cases hij : i = j
          · subst hij; rw [← hi, ← hj] at hlt; exact lt_irrefl _ hlt
          · exact (huw_ind i j hij).2.2.1 (hi ▸ hj ▸ hadj)
        · have hij : i = j := by
            by_contra hne
            exact (huw_ind i j hne).2.2.2.2 (hi ▸ hj ▸ hadj)
          subst hij
          refine ⟨i, ?_⟩
          dsimp only [edgeOf]
          simp only [hi, hj, hlt, ↓reduceIte]
        · have hij : i = j := by
            by_contra hne
            exact (huw_ind j i (Ne.symm hne)).2.2.2.2 (hi ▸ hj ▸ permAdj_symm _ hadj)
          subst hij
          refine ⟨i, ?_⟩
          dsimp only [edgeOf]
          simp only [hi, hj, not_lt.mpr (le_of_lt hlt), ↓reduceIte]
        · exfalso
          by_cases hij : i = j
          · subst hij; rw [← hi, ← hj] at hlt; exact lt_irrefl _ hlt
          · exact (huw_ind i j hij).2.2.2.1 (hi ▸ hj ▸ hadj)
      rw [← Finset.sum_subset (show Finset.univ.image edgeOf ⊆ permEdges (πFam d) by
        intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩; exact hedgeOf_mem k)]
      · rw [Finset.sum_image (fun i _ j _ h => hedgeOf_inj h)]
        exact Finset.sum_congr rfl (fun k _ => hedgeOf_val k)
      · intro e he hnot
        cases h1 : v e.1 <;> cases h2 : v e.2
        · simp
        · simp
        · simp
        · exfalso
          obtain ⟨k, rfl⟩ := honly e he h1 h2
          exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hfac_uDisj : ∀ x y : Fin r → Bool,
        uDisjSq r x y = ∑ i : Fin N, G i (embedX x) * H i (embedY y) := by
      intro x y
      rw [← hrestrict x y, ← heval, hfac]
    have hkw := nonneg_factorization_uDisjSq_lb
      (fun i x => G i (embedX x)) (fun i y => H i (embedY y))
      (fun i x => hG i (embedX x)) (fun i y => hH i (embedY y)) hfac_uDisj
    have hkw_real : (3 / 2 : ℝ) ^ r ≤ (N : ℝ) := by
      have h1 : (3 : ℝ) ^ r ≤ (N : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hkw
      rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
      exact h1
    have hr_real : (d : ℝ) / 8640 ≤ (r : ℝ) := by
      have h1 : d ≤ 8640 * r := by omega
      have h2 : (d : ℝ) ≤ 8640 * (r : ℝ) := by exact_mod_cast h1
      linarith
    have hexp_le : (2 : ℝ) ^ (c * (d : ℝ)) ≤ (3 / 2 : ℝ) ^ r := by
      rw [← Real.rpow_natCast (3 / 2 : ℝ) r,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      apply Real.exp_le_exp.mpr
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32 : (0 : ℝ) < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      have hcd : Real.log 2 * (c * (d : ℝ)) = Real.log (3 / 2 : ℝ) * ((d : ℝ) / 8640) := by
        dsimp only [c]
        field_simp [ne_of_gt hlog2]
      rw [hcd]
      exact mul_le_mul_of_nonneg_left hr_real (le_of_lt hlog32)
    have hN_real : (N : ℝ) < (C'.size : ℝ) := by exact_mod_cast hN_lt
    linarith

end TheoremOne

end Papers.arxiv_2408_00876

end
