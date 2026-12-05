module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19351.Defs
public import PaperLib.Computability.Complexity.ThreeSAT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chain Graph Reduction Machinery (`§3`, Theorem 1 part 2)

Constructs the chain graph `Z_0..Z_{n-1}, Y_0..Y_{m-1}` (`chainGraph`), edge weights
`chainEdgeWeight`, and `ImproperWeightInstance` builder `chainReductionInstance` used in both
the literal-TeX counterexample (`Case-1 Erratum #1`) and the repaired 3-SAT Karp reduction
(`§3`, Theorem 1 part 2), together with the cut-vertex, cycle-elimination, endpoint-forcing, and
alternating-sum coordinate formulas.

## Main declarations

- `chainAdjBool`, `chainGraph`, `slotMatchesR`, `clauseLitAt`, `chainEdgeWeight`,
  `chainReductionInstance`
- `blockCut`, `cycle_not_altZero`, `path_endpoints_forced`, `path_block_structure`,
  `path_struct_strictMono`, `chainEdgeWeight_vertex_coord_zero`, `chainEdgeWeight_clause_coord_sum`

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§3`, Theorem 1,
lines 642--755; Figures 4--6 `graph_b.eps.png`, `graph_d.eps.png`, `graph_problem_new.eps.png`).
-/

public section

namespace Papers.arxiv_2411_19351

open Computability SimpleGraph

/-! ### 1. Chain Graph `Z_0..Z_{n-1}, Y_0..Y_{m-1}` and Shared Reduction Instance -/

section ChainGraph

/-- Boolean adjacency predicate for the 3-SAT reduction chain graph `Z_0..Z_{n-1}, Y_0..Y_{m-1}`
on vertices `{0, ..., 3*n + 8*m}`: each `Z_i` (`0 ≤ i < n`) is a `C₄` on `{3i, 3i+1, 3i+2, 3i+3}`
with `C_i = A_{i+1}`, and each `Y_j` (`0 ≤ j < m`) is a `K_{2,7}` on `{3n+8j, ..., 3n+8j+8}`
with `Q_j = P_{j+1}` and `C_{n-1} = P_0`. -/
@[expose] def chainAdjBool (n u v : ℕ) : Bool :=
  let lo := min u v
  let hi := max u v
  if lo = hi then false
  else if lo < 3 * n then
    if lo % 3 = 0 then decide (hi = lo + 1 ∨ hi = lo + 2)
    else if lo % 3 = 1 then decide (hi = lo + 2)
    else decide (hi = lo + 1)
  else
    let rem := (lo - 3 * n) % 8
    if rem = 0 then decide (lo + 1 ≤ hi ∧ hi ≤ lo + 7)
    else decide (hi = lo + (8 - rem))

lemma chainAdjBool_def (n u v : ℕ) :
    chainAdjBool n u v =
      let lo := min u v
      let hi := max u v
      if lo = hi then false
      else if lo < 3 * n then
        if lo % 3 = 0 then decide (hi = lo + 1 ∨ hi = lo + 2)
        else if lo % 3 = 1 then decide (hi = lo + 2)
        else decide (hi = lo + 1)
      else
        let rem := (lo - 3 * n) % 8
        if rem = 0 then decide (lo + 1 ≤ hi ∧ hi ≤ lo + 7)
        else decide (hi = lo + (8 - rem)) := rfl

lemma chainAdjBool_symm (n u v : ℕ) : chainAdjBool n u v = chainAdjBool n v u := by
  simp only [chainAdjBool, min_comm u v, max_comm u v]

lemma chainAdjBool_self (n u : ℕ) : chainAdjBool n u u = false := by
  simp [chainAdjBool]

/-- Simple graph on `Fin (3 * n + 8 * m + 1)` defined by `chainAdjBool n`. -/
@[expose] def chainGraph (n m : ℕ) : SimpleGraph (Fin (3 * n + 8 * m + 1)) where
  Adj u v := chainAdjBool n u.1 v.1 = true
  symm := ⟨fun u v h ↦ by rwa [chainAdjBool_symm]⟩
  loopless := ⟨fun u h ↦ by simp [chainAdjBool_self] at h⟩

instance (n m : ℕ) : DecidableRel (chainGraph n m).Adj := fun u v ↦
  inferInstanceAs (Decidable (chainAdjBool n u.1 v.1 = true))

lemma chainGraph_adj_iff (n m : ℕ) (u v : Fin (3 * n + 8 * m + 1)) :
    (chainGraph n m).Adj u v ↔ chainAdjBool n u.1 v.1 = true := by
  rfl

lemma chainGraph_no_isolated (n m : ℕ) (hnm : 0 < n ∨ 0 < m)
    (v : Fin (3 * n + 8 * m + 1)) : ∃ w, (chainGraph n m).Adj v w := by
  by_cases hv1 : v.1 < 3 * n
  · by_cases h1 : v.1 % 3 = 1
    · exact ⟨⟨v.1 + 2, by omega⟩, by simp [chainGraph_adj_iff, chainAdjBool, hv1, h1]⟩
    · refine ⟨⟨v.1 + 1, by omega⟩, ?_⟩
      by_cases h0 : v.1 % 3 = 0 <;> simp [chainGraph_adj_iff, chainAdjBool, hv1, h0, h1]
  · by_cases hv_end : v.1 = 3 * n + 8 * m
    · refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
      rw [chainGraph_adj_iff, chainAdjBool]
      by_cases hm : 0 < m
      · simp [show ¬ v.1 - 1 < 3 * n by omega, show (v.1 - 1 - 3 * n) % 8 = 7 by omega]; omega
      · have := hnm.resolve_right hm
        simp [show v.1 - 1 < 3 * n by omega, show (v.1 - 1) % 3 = 2 by omega]; omega
    · by_cases hrem : (v.1 - 3 * n) % 8 = 0
      · exact ⟨⟨v.1 + 1, by omega⟩, by simp [chainGraph_adj_iff, chainAdjBool, hv1, hrem]⟩
      · refine ⟨⟨v.1 + (8 - (v.1 - 3 * n) % 8), by omega⟩, ?_⟩
        simp [chainGraph_adj_iff, chainAdjBool, hv1, hrem]; omega

/-- Clause-literal indicator on `R_{j, r}` (`r ∈ {0, ..., 6}`): `slot 0` selects `{0, 1, 2, 3}`,
`slot 1` selects `{0, 1, 4, 5}`, and `slot 2` selects `{0, 2, 4, 6}`
(`bolotnikov_irmatov.tex:707-725`). -/
@[expose] def slotMatchesR (slot r : ℕ) : Bool :=
  if slot = 0 then decide (r < 4)
  else if slot = 1 then decide ((r / 2) % 2 = 0)
  else decide (r % 2 = 0)

lemma slotMatchesR_def (slot r : ℕ) :
    slotMatchesR slot r =
      (if slot = 0 then decide (r < 4)
       else if slot = 1 then decide ((r / 2) % 2 = 0)
       else decide (r % 2 = 0)) := rfl

lemma slotMatchesR_injective (r₁ r₂ : Fin 7)
    (h0 : slotMatchesR 0 r₁.1 = slotMatchesR 0 r₂.1)
    (h1 : slotMatchesR 1 r₁.1 = slotMatchesR 1 r₂.1)
    (h2 : slotMatchesR 2 r₁.1 = slotMatchesR 2 r₂.1) : r₁ = r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [slotMatchesR] at h0 h1 h2 <;> rfl

lemma exists_slotMatchesR (r : Fin 7) : ∃ slot : Fin 3, slotMatchesR slot.1 r.1 = true := by
  fin_cases r <;> first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- Extracts `(varIdx, pol)` for `slot ∈ {0, 1, 2}` of clause `j` in `clauses` as `ℕ × Bool`. -/
@[expose] def clauseLitAt {n : ℕ} (clauses : List (ThreeSATClause n)) (j slot : ℕ) : ℕ × Bool :=
  (clauses[j]?.map fun cl ↦
    if slot = 0 then (cl.1.1.1, cl.1.2)
    else if slot = 1 then (cl.2.1.1.1, cl.2.1.2)
    else (cl.2.2.1.1, cl.2.2.2)).getD (0, true)

lemma clauseLitAt_def {n : ℕ} (clauses : List (ThreeSATClause n)) (j slot : ℕ) :
    clauseLitAt clauses j slot =
      (clauses[j]?.map fun cl ↦
        if slot = 0 then (cl.1.1.1, cl.1.2)
        else if slot = 1 then (cl.2.1.1.1, cl.2.1.2)
        else (cl.2.2.1.1, cl.2.2.2)).getD (0, true) := rfl

lemma clauseLitAt_of_lt {n : ℕ} (clauses : List (ThreeSATClause n)) {j : ℕ}
    (hj : j < clauses.length) (slot : ℕ) :
    clauseLitAt clauses j slot =
      if slot = 0 then ((clauses[j]'hj).1.1.1, (clauses[j]'hj).1.2)
      else if slot = 1 then ((clauses[j]'hj).2.1.1.1, (clauses[j]'hj).2.1.2)
      else ((clauses[j]'hj).2.2.1.1, (clauses[j]'hj).2.2.2) := by
  simp [clauseLitAt, List.getElem?_eq_getElem hj]

lemma clauseLitAt_fst_lt {n : ℕ} (clauses : List (ThreeSATClause n)) {j : ℕ}
    (hj : j < clauses.length) (slot : ℕ) : (clauseLitAt clauses j slot).1 < n := by
  rw [clauseLitAt_of_lt clauses hj slot]
  split_ifs <;> [exact (clauses[j]'hj).1.1.2;
    exact (clauses[j]'hj).2.1.1.2; exact (clauses[j]'hj).2.2.1.2]

/-- Weight `W(u, v)_c ∈ ZMod p` for the reduction instance on `chainGraph n clauses.length`,
parameterized by `useQ : Bool` (`useQ = true` places `-1` on `(R_{j,r}, Q_j)`, matching literal
TeX lines 707--725; `useQ = false` places `-1` on `(P_j, R_{j,r})`, repairing the reduction). -/
@[expose] def chainEdgeWeight {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool) (p : ℕ)
    (u v : Fin (3 * n + 8 * clauses.length + 1)) (c : Fin (3 * n + 11 * clauses.length - 1)) :
    ZMod p :=
  let m := clauses.length
  if !chainAdjBool n u.1 v.1 then 0
  else if c.1 < 3 * n + 8 * m - 1 then
    if u.1 = c.1 + 1 ∨ v.1 = c.1 + 1 then 1 else 0
  else
    let k := c.1 - (3 * n + 8 * m - 1)
    let j := k / 3
    let slot := k % 3
    let lit := clauseLitAt clauses j slot
    let lo := min u.1 v.1
    let hi := max u.1 v.1
    let isPos := decide (lo = 3 * lit.1) && decide (hi = 3 * lit.1 + if lit.2 then 1 else 2)
    let isNeg :=
      if useQ then
        decide (hi = 3 * n + 8 * j + 8) && decide (3 * n + 8 * j + 1 ≤ lo) &&
          decide (lo ≤ 3 * n + 8 * j + 7) && slotMatchesR slot (lo - (3 * n + 8 * j + 1))
      else
        decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
          decide (hi ≤ lo + 7) && slotMatchesR slot (hi - (lo + 1))
    if isPos then 1 else if isNeg then -1 else 0

lemma chainEdgeWeight_def {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool) (p : ℕ)
    (u v : Fin (3 * n + 8 * clauses.length + 1)) (c : Fin (3 * n + 11 * clauses.length - 1)) :
    chainEdgeWeight clauses useQ p u v c =
      (let m := clauses.length
       if !chainAdjBool n u.1 v.1 then 0
       else if c.1 < 3 * n + 8 * m - 1 then
         if u.1 = c.1 + 1 ∨ v.1 = c.1 + 1 then 1 else 0
       else
         let k := c.1 - (3 * n + 8 * m - 1)
         let j := k / 3
         let slot := k % 3
         let lit := clauseLitAt clauses j slot
         let lo := min u.1 v.1
         let hi := max u.1 v.1
         let isPos := decide (lo = 3 * lit.1) && decide (hi = 3 * lit.1 + if lit.2 then 1 else 2)
         let isNeg :=
           if useQ then
             decide (hi = 3 * n + 8 * j + 8) && decide (3 * n + 8 * j + 1 ≤ lo) &&
               decide (lo ≤ 3 * n + 8 * j + 7) && slotMatchesR slot (lo - (3 * n + 8 * j + 1))
           else
             decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
               decide (hi ≤ lo + 7) && slotMatchesR slot (hi - (lo + 1))
         if isPos then 1 else if isNeg then -1 else 0) := rfl

lemma chainEdgeWeight_symm {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool) (p : ℕ)
    (u v : Fin (3 * n + 8 * clauses.length + 1)) (c : Fin (3 * n + 11 * clauses.length - 1)) :
    chainEdgeWeight clauses useQ p u v c = chainEdgeWeight clauses useQ p v u c := by
  simp only [chainEdgeWeight, chainAdjBool_symm n u.1 v.1, or_comm,
    min_comm u.1 v.1, max_comm u.1 v.1]

lemma chainEdgeWeight_zero_of_not_adj {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) {u v : Fin (3 * n + 8 * clauses.length + 1)}
    (h : ¬ (chainGraph n clauses.length).Adj u v)
    (c : Fin (3 * n + 11 * clauses.length - 1)) :
    chainEdgeWeight clauses useQ p u v c = 0 := by
  rw [chainGraph_adj_iff] at h; simp [chainEdgeWeight, Bool.eq_false_iff.mpr h]

/-- Canonical `ImproperWeightInstance` built from `chainGraph n clauses.length` and
`chainEdgeWeight clauses useQ p`. -/
@[expose] def chainReductionInstance {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length) : ImproperWeightInstance :=
  ⟨⟨⟨3 * n + 8 * clauses.length + 1, chainGraph n clauses.length⟩,
      p, 3 * n + 11 * clauses.length - 1, chainEdgeWeight clauses useQ p⟩,
    improperWeightValid_iff.mpr
      ⟨hp, chainGraph_no_isolated n clauses.length hnm,
       chainEdgeWeight_symm clauses useQ p,
       fun _ _ c h ↦ chainEdgeWeight_zero_of_not_adj clauses useQ p h c⟩⟩

@[simp] lemma chainReductionInstance_finGraph {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length) :
    (chainReductionInstance clauses useQ p hp hnm).1.finGraph =
      ⟨3 * n + 8 * clauses.length + 1, chainGraph n clauses.length⟩ := rfl

@[simp] lemma chainReductionInstance_prime {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length) :
    (chainReductionInstance clauses useQ p hp hnm).1.prime = p := rfl

@[simp] lemma chainReductionInstance_dim {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length) :
    (chainReductionInstance clauses useQ p hp hnm).1.dim =
      3 * n + 11 * clauses.length - 1 := rfl

lemma chainReductionInstance_weights_val {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    (u v : Fin (chainReductionInstance clauses useQ p hp hnm).1.finGraph.1)
    (c : Fin (chainReductionInstance clauses useQ p hp hnm).1.dim) :
    ((chainReductionInstance clauses useQ p hp hnm).1.weights u v c).val =
      (chainEdgeWeight clauses useQ p ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ ⟨c.1, c.2⟩).val := rfl

end ChainGraph

/-! ### 2. Alternating Edge Sum, Cut-Vertex Structure, and Cycle Elimination -/

section WalkAndAltSum

private lemma altEdgeSum_eq_sum_fin {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (W : G.edgeSet → A) (es : List G.edgeSet) :
    altEdgeSum W es = ∑ s : Fin es.length, ((-1 : ℤ) ^ s.1) • W (es[s.1]'s.2) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [altEdgeSum_cons, ih]; simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ, mul_smul, neg_one_smul, smul_neg]

private lemma altEdgeSum_zmod_coord {V : Type*} {G : SimpleGraph V} {p d : ℕ}
    (W : G.edgeSet → (Fin d → ZMod p)) (es : List G.edgeSet) (c : Fin d) :
    altEdgeSum W es c = ∑ s : Fin es.length, (-1 : ZMod p) ^ s.1 * W (es[s.1]'s.2) c := by
  have hc : altEdgeSum W es c = altEdgeSum (fun e ↦ W e c) es := by
    induction es with | nil => simp | cons _ _ ih => simp [ih]
  rw [hc, altEdgeSum_eq_sum_fin]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Cut-vertex index `blockCut n k` separating gadget `k - 1` and gadget `k` along `chainGraph`:
`3 * k` for `k ≤ n`, and `3 * n + 8 * (k - n)` for `k > n`. -/
def blockCut (n k : ℕ) : ℕ := if k ≤ n then 3 * k else 3 * n + 8 * (k - n)

lemma blockCut_of_le {n k : ℕ} (hk : k ≤ n) : blockCut n k = 3 * k := by simp [blockCut, hk]

lemma blockCut_of_ge {n k : ℕ} (hk : n ≤ k) : blockCut n k = 3 * n + 8 * (k - n) := by
  dsimp only [blockCut]; split_ifs <;> omega

lemma blockCut_strictMono {n k₁ k₂ : ℕ} (h : k₁ < k₂) : blockCut n k₁ < blockCut n k₂ := by
  dsimp only [blockCut]; split_ifs <;> omega

lemma blockCut_top (n m : ℕ) : blockCut n (n + m) = 3 * n + 8 * m := by
  dsimp only [blockCut]; split_ifs <;> omega

private lemma not_chainAdj_blockCut {n m k : ℕ} (_hk : k < n + m)
    {u v : Fin (3 * n + 8 * m + 1)} (hu : u.1 = blockCut n k) (hv : v.1 = blockCut n (k + 1)) :
    ¬ (chainGraph n m).Adj u v := by
  have hlt := blockCut_strictMono (n := n) (Nat.lt_succ_self k)
  rw [chainGraph_adj_iff, chainAdjBool, hu, hv, min_eq_left hlt.le, max_eq_right hlt.le]
  by_cases hkn : k < n
  · rw [blockCut_of_le hkn.le, blockCut_of_le (by omega : k + 1 ≤ n)]
    split_ifs <;> simp_all [decide_eq_true_eq]; omega
  · rw [blockCut_of_ge (Nat.le_of_not_lt hkn), blockCut_of_ge (by omega : n ≤ k + 1)]
    split_ifs <;> simp_all [decide_eq_true_eq]; omega

private lemma chainGraph_adj_cut_bound (n m : ℕ) {u v : Fin (3 * n + 8 * m + 1)}
    (hadj : (chainGraph n m).Adj u v) (k : ℕ) :
    (u.1 < blockCut n k → v.1 ≤ blockCut n k) ∧ (blockCut n k < u.1 → blockCut n k ≤ v.1) := by
  have hlt : ∀ {a b : Fin (3 * n + 8 * m + 1)}, (chainGraph n m).Adj a b →
      a.1 < blockCut n k → b.1 ≤ blockCut n k := fun {a b} hab ha ↦ by
    rw [chainGraph_adj_iff] at hab; dsimp only [chainAdjBool] at hab
    have hif : ¬ min a.1 b.1 = max a.1 b.1 := fun heq ↦ by simp [heq] at hab
    simp only [hif, ↓reduceIte] at hab; dsimp only [blockCut] at ha ⊢
    have := min_le_left a.1 b.1; have := le_max_right a.1 b.1
    split_ifs at hab <;> simp only [decide_eq_true_eq] at hab <;> split_ifs at ha ⊢ <;> omega
  exact ⟨hlt hadj, fun hu ↦ by_contra fun hv ↦ absurd (hlt hadj.symm (by omega)) (by omega)⟩

private lemma walk_getVert_hit_cut_of_lt {n m : ℕ} {u₀ v₀ : Fin (3 * n + 8 * m + 1)}
    (w : (chainGraph n m).Walk u₀ v₀) (k : ℕ) :
    ∀ d a b, a ≤ b → b - a = d → b ≤ w.length →
      (((w.getVert a).1 < blockCut n k ∧ blockCut n k ≤ (w.getVert b).1) ∨
       (blockCut n k < (w.getVert a).1 ∧ (w.getVert b).1 ≤ blockCut n k)) →
      ∃ s, a < s ∧ s ≤ b ∧ (w.getVert s).1 = blockCut n k
  | 0, a, b, _, _, _, hc => by
    obtain rfl : a = b := by omega
    rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  | d + 1, a, b, hab, _, hb, hc => by
    have hbd := chainGraph_adj_cut_bound n m (w.adj_getVert_succ (i := a) (by omega)) k
    by_cases heq : (w.getVert (a + 1)).1 = blockCut n k
    · exact ⟨a + 1, by omega, by omega, heq⟩
    · obtain ⟨s, _, hs2, hs⟩ := walk_getVert_hit_cut_of_lt w k d (a + 1) b (by omega) (by omega) hb
        (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨lt_of_le_of_ne (hbd.1 h1) heq, h2⟩)
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨lt_of_le_of_ne (hbd.2 h1) (Ne.symm heq), h2⟩)
      exact ⟨s, by omega, hs2, hs⟩

private lemma walk_edgeSeq_getElem_val {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (s : ℕ) (hs : s < w.edgeSeq.length),
      (w.edgeSeq[s]'hs).1 = s(w.getVert s, w.getVert (s + 1))
  | _, _, .nil, _, hs => by simp at hs
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, s + 1, hs => by
    simpa [Walk.edgeSeq_cons, Walk.getVert_cons_succ] using
      walk_edgeSeq_getElem_val q s (by simpa using hs)

private lemma altEdgeSum_chain_coord {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {u v : Fin (3 * n + 8 * clauses.length + 1)} (w : (chainGraph n clauses.length).Walk u v)
    (c : Fin (3 * n + 11 * clauses.length - 1)) :
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight w.edgeSeq c =
      ∑ s : Fin w.edgeSeq.length, (-1 : ZMod p) ^ s.1 *
        chainEdgeWeight clauses useQ p (w.getVert s.1) (w.getVert (s.1 + 1)) c := by
  refine (altEdgeSum_zmod_coord
    (W := (chainReductionInstance clauses useQ p hp hnm).edgeWeight) w.edgeSeq c).trans
    (Finset.sum_congr rfl fun s _ ↦ congrArg (fun x : ZMod p ↦ (-1 : ZMod p) ^ s.1 * x) ?_)
  have he := w.adj_getVert_succ (Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq w))
  have h1 : w.edgeSeq[s.1]'s.2 = ⟨s(w.getVert s.1, w.getVert (s.1 + 1)), he⟩ :=
    Subtype.ext (walk_edgeSeq_getElem_val w s.1 s.2)
  exact (congrArg (fun e ↦ (chainReductionInstance clauses useQ p hp hnm).edgeWeight e c) h1).trans
    ((chainReductionInstance clauses useQ p hp hnm).edgeWeight_mk he c)

private lemma cycle_getVert_succ_wrap {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (s : ℕ) :
    C.getVert (s + 1) = C.getVert (if s + 1 = C.length then 0 else s + 1) := by
  split_ifs with hL <;> simp [hL, C.getVert_length, C.getVert_zero]

private lemma cycle_no_strict_split {n m : ℕ} {u : Fin (3 * n + 8 * m + 1)}
    (C : (chainGraph n m).Walk u u) (hC : C.IsCycle) (k : ℕ) :
    (∀ t < C.length, (C.getVert t).1 ≤ blockCut n k) ∨
      (∀ t < C.length, blockCut n k ≤ (C.getVert t).1) := by
  by_contra hnot; push Not at hnot; obtain ⟨⟨t₁, ht₁, hlt⟩, ⟨t₂, ht₂, hgt⟩⟩ := hnot
  have hcontra (a b : ℕ) (hab : a < b) (hb : b < C.length)
      (hcr : ((C.getVert a).1 < blockCut n k ∧ blockCut n k < (C.getVert b).1) ∨
        (blockCut n k < (C.getVert a).1 ∧ (C.getVert b).1 < blockCut n k)) : False := by
    obtain ⟨s₁, hs1a, hs1b, hseq1⟩ := walk_getVert_hit_cut_of_lt C k (b - a) a b hab.le rfl hb.le
      (hcr.elim (fun h ↦ Or.inl ⟨h.1, h.2.le⟩) fun h ↦ Or.inr ⟨h.1, h.2.le⟩)
    have h0L : (C.getVert C.length).1 = (C.getVert 0).1 := by rw [C.getVert_length, C.getVert_zero]
    obtain ⟨s₂, hs2L, hs2out, hseq2⟩ :
        ∃ s₂ < C.length, (s₂ < a ∨ b < s₂) ∧ (C.getVert s₂).1 = blockCut n k := by
      by_cases h0eq : (C.getVert 0).1 = blockCut n k
      · exact ⟨0, by omega, Or.inl (Nat.pos_of_ne_zero fun h ↦ by
          subst h; rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), h0eq⟩
      · have hitR (hcond : ((C.getVert b).1 < blockCut n k ∧ blockCut n k ≤ (C.getVert C.length).1)
            ∨ (blockCut n k < (C.getVert b).1 ∧ (C.getVert C.length).1 ≤ blockCut n k)) :
            ∃ s₂ < C.length, (s₂ < a ∨ b < s₂) ∧ (C.getVert s₂).1 = blockCut n k := by
          obtain ⟨s₂, hs2b, hs2L, hseq⟩ := walk_getVert_hit_cut_of_lt C k (C.length - b) b
            C.length hb.le rfl le_rfl hcond
          exact ⟨s₂, lt_of_le_of_ne hs2L fun h ↦ h0eq (by rw [← h0L, ← h, hseq]), Or.inr hs2b, hseq⟩
        have hitL (hcond : ((C.getVert 0).1 < blockCut n k ∧ blockCut n k ≤ (C.getVert a).1) ∨
            (blockCut n k < (C.getVert 0).1 ∧ (C.getVert a).1 ≤ blockCut n k)) :
            ∃ s₂ < C.length, (s₂ < a ∨ b < s₂) ∧ (C.getVert s₂).1 = blockCut n k := by
          obtain ⟨s₂, _, hs2a, hseq⟩ := walk_getVert_hit_cut_of_lt C k (a - 0) 0 a
            (Nat.zero_le a) rfl (by omega) hcond
          exact ⟨s₂, by omega, Or.inl (lt_of_le_of_ne hs2a fun h ↦ by
            rw [h] at hseq; rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), hseq⟩
        rcases lt_or_gt_of_ne h0eq with h0 | h0 <;> rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hitR (Or.inr ⟨h2, h0L ▸ h0.le⟩)
        · exact hitL (Or.inl ⟨h0, h1.le⟩)
        · exact hitL (Or.inr ⟨h0, h1.le⟩)
        · exact hitR (Or.inl ⟨h2, h0L ▸ h0.le⟩)
    have := hC.getVert_injOn' (by simp; omega) (by simp; omega) (Fin.ext (hseq1.trans hseq2.symm))
    omega
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · exact hcontra t₁ t₂ h12 ht₂ (Or.inr ⟨hlt, hgt⟩)
  · omega
  · exact hcontra t₂ t₁ h21 ht₁ (Or.inl ⟨hgt, hlt⟩)

private lemma cycle_within_single_block {n m : ℕ} {u : Fin (3 * n + 8 * m + 1)}
    (C : (chainGraph n m).Walk u u) (hC : C.IsCycle) :
    ∃ k < n + m, ∀ t < C.length,
      blockCut n k ≤ (C.getVert t).1 ∧ (C.getVert t).1 ≤ blockCut n (k + 1) := by
  have h3 := hC.three_le_length
  let S : Finset ℕ := (Finset.range (n + m + 1)).filter
    fun k ↦ ∀ t < C.length, blockCut n k ≤ (C.getVert t).1
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), fun _ _ ↦ by simp [blockCut]⟩⟩
  have hk_mem := Finset.mem_filter.mp (S.max'_mem hS)
  have hk_lt : S.max' hS < n + m := by_contra fun h ↦ by
    have hkeq : S.max' hS = n + m := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1); omega
    have h0 := hk_mem.2 0 (by omega); have h1 := hk_mem.2 (0 + 1) (by omega)
    rw [hkeq, blockCut_top] at h0 h1; have := (C.getVert 0).2; have := (C.getVert (0 + 1)).2
    exact (C.adj_getVert_succ (by omega : 0 < C.length)).ne (Fin.ext (by omega))
  have hk1 : ¬ ∀ t < C.length, blockCut n (S.max' hS + 1) ≤ (C.getVert t).1 := fun h ↦
    absurd (Finset.le_max' S (S.max' hS + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)) (by omega)
  exact ⟨S.max' hS, hk_lt, fun t ht ↦ ⟨hk_mem.2 t ht,
    (cycle_no_strict_split C hC (S.max' hS + 1)).elim (fun h ↦ h t ht) (fun h ↦ (hk1 h).elim)⟩⟩

private lemma chainGraph_nbr_Z_mid (n m i : ℕ) (hi : i < n)
    {v w : Fin (3 * n + 8 * m + 1)} (hv : v.1 = 3 * i + 1 ∨ v.1 = 3 * i + 2)
    (hadj : (chainGraph n m).Adj v w) : w.1 = 3 * i ∨ w.1 = 3 * i + 3 := by
  have h1 := (chainGraph_adj_cut_bound n m hadj i).2
    (by rw [blockCut_of_le hi.le]; rcases hv with h | h <;> omega)
  have h2 := (chainGraph_adj_cut_bound n m hadj (i + 1)).1
    (by rw [blockCut_of_le (by omega : i + 1 ≤ n)]; rcases hv with h | h <;> omega)
  rw [blockCut_of_le hi.le] at h1; rw [blockCut_of_le (by omega : i + 1 ≤ n)] at h2
  have : v.1 ≠ w.1 := fun h ↦ hadj.ne (Fin.ext h)
  rw [chainGraph_adj_iff, chainAdjBool] at hadj; dsimp only at hadj
  rcases le_total v.1 w.1 with hle | hle <;>
    [rw [min_eq_left hle, max_eq_right hle] at hadj;
     rw [min_eq_right hle, max_eq_left hle] at hadj] <;>
    (rcases hv with _ | _ <;> split_ifs at hadj <;> simp_all [decide_eq_true_eq] <;> omega)

private lemma chainGraph_adj_Y_bipartite (n m j : ℕ)
    {u v : Fin (3 * n + 8 * m + 1)} (hadj : (chainGraph n m).Adj u v)
    (hu : 3 * n + 8 * j ≤ u.1 ∧ u.1 ≤ 3 * n + 8 * j + 8)
    (hv : 3 * n + 8 * j ≤ v.1 ∧ v.1 ≤ 3 * n + 8 * j + 8) :
    ((u.1 = 3 * n + 8 * j ∨ u.1 = 3 * n + 8 * j + 8) ∧
      3 * n + 8 * j + 1 ≤ v.1 ∧ v.1 ≤ 3 * n + 8 * j + 7) ∨
    ((v.1 = 3 * n + 8 * j ∨ v.1 = 3 * n + 8 * j + 8) ∧
      3 * n + 8 * j + 1 ≤ u.1 ∧ u.1 ≤ 3 * n + 8 * j + 7) := by
  have hrem (x : ℕ) (hx1 : 3 * n + 8 * j ≤ x) (hx2 : x ≤ 3 * n + 8 * j + 8) :
      (x - 3 * n) % 8 = if x = 3 * n + 8 * j + 8 then 0 else x - (3 * n + 8 * j) := by
    rw [show x - 3 * n = 8 * j + (x - (3 * n + 8 * j)) by omega, Nat.mul_add_mod]
    split_ifs <;> omega
  have hne : u.1 ≠ v.1 := fun h ↦ hadj.ne (Fin.ext h)
  rw [chainGraph_adj_iff, chainAdjBool] at hadj; dsimp only at hadj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hadj
    simp only [hne, show ¬ u.1 < 3 * n by omega, ↓reduceIte, hrem u.1 hu.1 hu.2] at hadj
    split_ifs at hadj <;> simp only [decide_eq_true_eq] at hadj <;> omega
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hadj
    simp only [hne.symm, show ¬ v.1 < 3 * n by omega, ↓reduceIte, hrem v.1 hv.1 hv.2] at hadj
    split_ifs at hadj <;> simp only [decide_eq_true_eq] at hadj <;> omega

private lemma chainEdgeWeight_clause_eq {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) {j : ℕ} (slot : Fin 3) {coord : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : coord.1 = 3 * n + 8 * clauses.length - 1 + (3 * j + slot.1))
    {a b : Fin (3 * n + 8 * clauses.length + 1)}
    (hadj : (chainGraph n clauses.length).Adj a b) :
    chainEdgeWeight clauses useQ p a b coord =
      let lit := clauseLitAt clauses j slot.1; let lo := min a.1 b.1; let hi := max a.1 b.1
      if decide (lo = 3 * lit.1) && decide (hi = 3 * lit.1 + if lit.2 then 1 else 2)
      then (1 : ZMod p)
      else if (if useQ then
          decide (hi = 3 * n + 8 * j + 8) && decide (3 * n + 8 * j + 1 ≤ lo) &&
            decide (lo ≤ 3 * n + 8 * j + 7) && slotMatchesR slot.1 (lo - (3 * n + 8 * j + 1))
        else decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
          decide (hi ≤ lo + 7) && slotMatchesR slot.1 (hi - (lo + 1))) then -1 else 0 := by
  have hadj_b := (chainGraph_adj_iff n clauses.length a b).mp hadj
  dsimp only [chainEdgeWeight]
  simp only [hadj_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ¬ coord.1 < 3 * n + 8 * clauses.length - 1 by omega,
    show (coord.1 - (3 * n + 8 * clauses.length - 1)) / 3 = j by omega,
    show (coord.1 - (3 * n + 8 * clauses.length - 1)) % 3 = slot.1 by omega]

private lemma chainEdgeWeight_clause_Z {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) {j : ℕ} (_hj : j < clauses.length) (slot : Fin 3)
    {coord : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : coord.1 = 3 * n + 8 * clauses.length - 1 + (3 * j + slot.1))
    {a b : Fin (3 * n + 8 * clauses.length + 1)}
    (hadj : (chainGraph n clauses.length).Adj a b) (hmax : max a.1 b.1 ≤ 3 * n) :
    chainEdgeWeight clauses useQ p a b coord =
      let lit := clauseLitAt clauses j slot.1
      if min a.1 b.1 = 3 * lit.1 ∧ max a.1 b.1 = 3 * lit.1 + if lit.2 then 1 else 2
      then 1 else 0 := by
  rw [chainEdgeWeight_clause_eq clauses useQ p slot hc hadj]
  have hmin_lt : min a.1 b.1 < 3 * n := by
    have hne : a.1 ≠ b.1 := fun h ↦ hadj.ne (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h <;> simp only [min_eq_left, min_eq_right, h.le] <;> omega
  have hisNeg : (if useQ = true then
      decide (max a.1 b.1 = 3 * n + 8 * j + 8) && decide (3 * n + 8 * j + 1 ≤ min a.1 b.1) &&
        decide (min a.1 b.1 ≤ 3 * n + 8 * j + 7) &&
        slotMatchesR slot.1 (min a.1 b.1 - (3 * n + 8 * j + 1))
      else decide (min a.1 b.1 = 3 * n + 8 * j) && decide (min a.1 b.1 + 1 ≤ max a.1 b.1) &&
        decide (max a.1 b.1 ≤ min a.1 b.1 + 7) &&
        slotMatchesR slot.1 (max a.1 b.1 - (min a.1 b.1 + 1))) = false := by
    cases useQ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] <;> exact Or.inl (Or.inl (Or.inl (by omega)))
  simp only [hisNeg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]

private lemma chainEdgeWeight_clause_Y_star {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) {j : ℕ} (hj : j < clauses.length) (slot : Fin 3)
    {coord : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : coord.1 = 3 * n + 8 * clauses.length - 1 + (3 * j + slot.1))
    {a b : Fin (3 * n + 8 * clauses.length + 1)}
    (hadj : (chainGraph n clauses.length).Adj a b) {r : Fin 7}
    (hmin : min a.1 b.1 = if useQ then 3 * n + 8 * j + 1 + r.1 else 3 * n + 8 * j)
    (hmax : max a.1 b.1 = if useQ then 3 * n + 8 * j + 8 else 3 * n + 8 * j + 1 + r.1) :
    chainEdgeWeight clauses useQ p a b coord = if slotMatchesR slot.1 r.1 then -1 else 0 := by
  have := clauseLitAt_fst_lt clauses hj slot.1
  rw [chainEdgeWeight_clause_eq clauses useQ p slot hc hadj]; dsimp only; rw [hmin, hmax]
  cases useQ <;> simp [show 3 * n + 8 * j ≠ 3 * (clauseLitAt clauses j slot.1).1 by omega,
    show 3 * n + 8 * j + 1 + r.1 ≠ 3 * (clauseLitAt clauses j slot.1).1 by omega,
    show 3 * n + 8 * j + 1 ≤ 3 * n + 8 * j + 1 + r.1 by omega,
    show 3 * n + 8 * j + 1 + r.1 ≤ 3 * n + 8 * j + 7 by omega,
    show 3 * n + 8 * j + 1 + r.1 - (3 * n + 8 * j + 1) = r.1 by omega]

private lemma chainEdgeWeight_clause_Y_zero_of_ne_star {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) {j : ℕ} (hj : j < clauses.length) (slot : Fin 3)
    {coord : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : coord.1 = 3 * n + 8 * clauses.length - 1 + (3 * j + slot.1))
    {a b : Fin (3 * n + 8 * clauses.length + 1)} (hmin : 3 * n ≤ min a.1 b.1)
    (hne : if useQ then max a.1 b.1 ≠ 3 * n + 8 * j + 8 else min a.1 b.1 ≠ 3 * n + 8 * j) :
    chainEdgeWeight clauses useQ p a b coord = 0 := by
  have := clauseLitAt_fst_lt clauses hj slot.1
  by_cases hadj : (chainGraph n clauses.length).Adj a b
  · rw [chainEdgeWeight_clause_eq clauses useQ p slot hc hadj]; dsimp only
    rw [decide_eq_false (by omega : min a.1 b.1 ≠ 3 * (clauseLitAt clauses j slot.1).1)]
    cases useQ <;> simp_all
  · exact chainEdgeWeight_zero_of_not_adj clauses useQ p hadj coord

private lemma sym2_map_val_inj {m : ℕ} {e₁ e₂ : Sym2 (Fin m)}
    (h : Sym2.map Fin.val e₁ = Sym2.map Fin.val e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [Fin.ext h1, Fin.ext h2];
    rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]]

private lemma sym2_eq_of_min_max {a b c d : ℕ} (h1 : min a b = c) (h2 : max a b = d) :
    s(a, b) = s(c, d) := by
  rcases le_total a b with h | h <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at h1 h2 <;>
    [rw [h1, h2]; exact (h1 ▸ h2 ▸ Sym2.eq_swap)]

private lemma min_max_of_sym2_eq {a b c d : ℕ} (hle : c ≤ d) (h : s(a, b) = s(c, d)) :
    min a b = c ∧ max a b = d := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact ⟨min_eq_left hle, max_eq_right hle⟩; exact ⟨min_eq_right hle, max_eq_left hle⟩]

private lemma cycle_prev_data {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hC : C.IsCycle) (t : ℕ) (ht : t < C.length) :
    (if t = 0 then C.length - 1 else t - 1) < C.length ∧
      G.Adj (C.getVert (if t = 0 then C.length - 1 else t - 1)) (C.getVert t) ∧
      C.getVert ((if t = 0 then C.length - 1 else t - 1) + 1) = C.getVert t ∧
      C.getVert (if t = 0 then C.length - 1 else t - 1) ≠ C.getVert (t + 1) := by
  have h3 := hC.three_le_length
  have hwrap : C.getVert C.length = C.getVert 0 := by rw [C.getVert_length, C.getVert_zero]
  refine ⟨by split_ifs <;> omega, ?_, ?_, fun heq ↦ ?_⟩
  · split_ifs with h0
    · simpa [show C.length - 1 + 1 = C.length by omega, hwrap, h0] using
        C.adj_getVert_succ (by omega : C.length - 1 < C.length)
    · simpa [show t - 1 + 1 = t by omega] using C.adj_getVert_succ (by omega : t - 1 < C.length)
  · split_ifs with h0 <;> [rw [show C.length - 1 + 1 = C.length by omega, hwrap, h0];
      rw [show t - 1 + 1 = t by omega]]
  · rw [cycle_getVert_succ_wrap] at heq
    have := hC.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; split_ifs <;> omega)
      (by simp only [Set.mem_ofPred_eq]; split_ifs <;> omega) heq
    by_cases h0 : t = 0 <;> by_cases hL : t + 1 = C.length <;> simp_all <;> omega

private lemma cycle_not_altZero_Z {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    (hcover : ∀ i : Fin n, ∃ (j : ℕ) (_hj : j < clauses.length) (slot : Fin 3),
      clauseLitAt clauses j slot.1 = (i.1, true) ∨ clauseLitAt clauses j slot.1 = (i.1, false))
    {u : Fin (3 * n + 8 * clauses.length + 1)}
    (C : (chainGraph n clauses.length).Walk u u) (hC : C.IsCycle) (hEven : Even C.length)
    {k : ℕ} (hkn : k < n)
    (hblk : ∀ t < C.length, blockCut n k ≤ (C.getVert t).1 ∧ (C.getVert t).1 ≤ blockCut n (k + 1)) :
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight C.edgeSeq ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4le : 4 ≤ C.length := by have := hC.three_le_length; rcases hEven with ⟨r, hr⟩; omega
  have hcutk : blockCut n k = 3 * k := blockCut_of_le hkn.le
  have hcutk1 : blockCut n (k + 1) = 3 * k + 3 := by
    rw [blockCut_of_le (by omega : k + 1 ≤ n)]; ring
  let f : Fin C.length → Fin 4 := fun t ↦
    ⟨(C.getVert t.1).1 - 3 * k, by have hb := hblk t.1 t.2; rw [hcutk, hcutk1] at hb; omega⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
    have hb1 := hblk t₁.1 t₁.2; have hb2 := hblk t₂.1 t₂.2; rw [hcutk, hcutk1] at hb1 hb2
    exact Fin.ext (hC.getVert_injOn' (by simp; omega) (by simp; omega)
      (Fin.ext (by have := congrArg Fin.val heq; dsimp only [f] at this; omega)))
  have hC4 : C.length = 4 := by
    have := Fintype.card_le_of_injective f hf_inj; simp only [Fintype.card_fin] at this; omega
  obtain ⟨j, hj, slot, hlit⟩ := hcover ⟨k, hkn⟩
  let coord : Fin (3 * n + 11 * clauses.length - 1) :=
    ⟨3 * n + 8 * clauses.length - 1 + (3 * j + slot.1), by omega⟩
  have hlit_var : (clauseLitAt clauses j slot.1).1 = k := by rcases hlit with h | h <;> rw [h]
  let target : ℕ := if (clauseLitAt clauses j slot.1).2 then 3 * k + 1 else 3 * k + 2
  obtain ⟨t0, ht0⟩ : ∃ t0 : Fin C.edgeSeq.length,
      s(3 * k, target) = Sym2.map Fin.val (C.edgeSeq[t0.1]'t0.2).1 := by
    obtain ⟨t, ht⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hC4]⟩).2
      ⟨target - 3 * k, by dsimp only [target]; split_ifs <;> omega⟩
    have ht_val : (C.getVert t.1).1 = target := by
      have hb := hblk t.1 t.2; rw [hcutk, hcutk1] at hb
      have hv := congrArg Fin.val ht; dsimp only [f, target] at hv ⊢; split_ifs at hv ⊢ <;> omega
    obtain ⟨hprev_lt, hadj_prev, hprev_succ, hne_pn⟩ := cycle_prev_data C hC t.1 t.2
    have hmid : (C.getVert t.1).1 = 3 * k + 1 ∨ (C.getVert t.1).1 = 3 * k + 2 := by
      rw [ht_val]; dsimp only [target]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases chainGraph_nbr_Z_mid n clauses.length k hkn hmid hadj_prev.symm with hp0 | hp3 <;>
        rcases chainGraph_nbr_Z_mid n clauses.length k hkn hmid (C.adj_getVert_succ t.2) with
          hn0 | hn3
    · exact (hne_pn (Fin.ext (hp0.trans hn0.symm))).elim
    · exact ⟨⟨if t.1 = 0 then C.length - 1 else t.1 - 1, by simp [hprev_lt]⟩, by
        rw [walk_edgeSeq_getElem_val C _ (by simp [hprev_lt]),
          Sym2.map_mk, hp0, hprev_succ, ht_val]⟩
    · exact ⟨⟨t.1, by simp [t.2]⟩, by
        rw [walk_edgeSeq_getElem_val C t.1 (by simp [t.2]), Sym2.map_mk, hn0, ht_val, Sym2.eq_swap]⟩
    · exact (hne_pn (Fin.ext (hp3.trans hn3.symm))).elim
  intro halt0
  have h0 : (∑ s : Fin C.edgeSeq.length, (-1 : ZMod p) ^ s.1 *
      chainEdgeWeight clauses useQ p (C.getVert s.1) (C.getVert (s.1 + 1)) coord) = 0 := by
    rw [← altEdgeSum_chain_coord (hp := hp) (hnm := hnm), halt0]; rfl
  have hblk_e (s : Fin C.edgeSeq.length) : s.1 < C.length ∧
      max (C.getVert s.1).1 (C.getVert (s.1 + 1)).1 ≤ 3 * k + 3 := by
    have hsL : s.1 < C.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq C)
    have hb2 := hblk (if s.1 + 1 = C.length then 0 else s.1 + 1) (by split_ifs <;> omega)
    rw [← cycle_getVert_succ_wrap C s.1] at hb2
    exact ⟨hsL, max_le (hcutk1 ▸ (hblk s.1 hsL).2) (hcutk1 ▸ hb2.2)⟩
  rw [Finset.sum_eq_single t0 (fun s _ hs ↦ by
    obtain ⟨hsL, hmax⟩ := hblk_e s
    have hne_sym : s((C.getVert s.1).1, (C.getVert (s.1 + 1)).1) ≠ s(3 * k, target) := by
      rw [← Sym2.map_mk, ← walk_edgeSeq_getElem_val C s.1 s.2]
      exact fun heq ↦ hs (Fin.ext (hC.isTrail.edgeSeq_nodup.getElem_inj_iff.mp
        (Subtype.ext (sym2_map_val_inj (heq.trans ht0)))))
    rw [chainEdgeWeight_clause_Z clauses useQ p hj slot (coord := coord) rfl
      (C.adj_getVert_succ hsL) (hmax.trans (by omega))]
    dsimp only; rw [hlit_var, ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      (hne_sym (sym2_eq_of_min_max h1 (by simpa [target, apply_ite (3 * k + ·)] using h2))).elim,
      mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
  have hsym : s((C.getVert t0.1).1, (C.getVert (t0.1 + 1)).1) = s(3 * k, target) := by
    rw [walk_edgeSeq_getElem_val C t0.1 t0.2, Sym2.map_mk] at ht0; exact ht0.symm
  have hpair' := min_max_of_sym2_eq (by dsimp only [target]; split_ifs <;> omega) hsym
  rw [chainEdgeWeight_clause_Z clauses useQ p hj slot (coord := coord) rfl
    (C.adj_getVert_succ (hblk_e t0).1) ((hblk_e t0).2.trans (by omega))] at h0
  dsimp only at h0; rw [hlit_var, ite_eq_left_iff.mpr fun h ↦
    absurd (by simpa [target, apply_ite (3 * k + ·)] using hpair') h, mul_one] at h0
  have hsq : (-1 : ZMod p) ^ t0.1 * (-1 : ZMod p) ^ t0.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  exact one_ne_zero (by rw [← hsq, h0, zero_mul] : (1 : ZMod p) = 0)

private lemma cycle_not_altZero_Y {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {u : Fin (3 * n + 8 * clauses.length + 1)}
    (C : (chainGraph n clauses.length).Walk u u) (hC : C.IsCycle) (hEven : Even C.length)
    {k : ℕ} (hk_lt : k < n + clauses.length) (hkn : ¬ k < n)
    (hblk : ∀ t < C.length, blockCut n k ≤ (C.getVert t).1 ∧ (C.getVert t).1 ≤ blockCut n (k + 1)) :
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight C.edgeSeq ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4le : 4 ≤ C.length := by have := hC.three_le_length; rcases hEven with ⟨r, hr⟩; omega
  let j := k - n; have hj_lt : j < clauses.length := by dsimp only [j]; omega
  have hblkY : ∀ t < C.length,
      3 * n + 8 * j ≤ (C.getVert t).1 ∧ (C.getVert t).1 ≤ 3 * n + 8 * j + 8 := fun t ht ↦ by
    have hb := hblk t ht
    rw [blockCut_of_ge (Nat.le_of_not_lt hkn), blockCut_of_ge (by omega : n ≤ k + 1)] at hb
    dsimp only [j] at *; omega
  let starVal : ℕ := if useQ then 3 * n + 8 * j + 8 else 3 * n + 8 * j
  obtain ⟨tS, htS⟩ : ∃ tS : Fin C.length, (C.getVert tS.1).1 = starVal := by
    by_contra hnone; push Not at hnone
    let oth : ℕ := if useQ then 3 * n + 8 * j else 3 * n + 8 * j + 8
    have hstep (t : ℕ) (ht : t < 3) : (C.getVert t).1 = oth ↔ (C.getVert (t + 1)).1 ≠ oth := by
      have hn1 := hnone ⟨t, by omega⟩; have hn2 := hnone ⟨t + 1, by omega⟩
      rcases chainGraph_adj_Y_bipartite n clauses.length j (C.adj_getVert_succ (by omega))
          (hblkY t (by omega)) (hblkY (t + 1) (by omega)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        cases useQ <;> simp only [starVal, oth, ↓reduceIte, Bool.false_eq_true] at hn1 hn2 ⊢ <;>
        constructor <;> omega
    have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
    by_cases hz : (C.getVert 0).1 = oth
    · have h2eq : (C.getVert 2).1 = oth := by tauto
      exact absurd (hC.getVert_injOn' (x₁ := 0) (x₂ := 2) (by simp) (by simp; omega)
        (Fin.ext (hz.trans h2eq.symm))) (by decide)
    · have h1eq : (C.getVert 1).1 = oth := by tauto
      have h3eq : (C.getVert 3).1 = oth := by tauto
      exact absurd (hC.getVert_injOn' (x₁ := 1) (x₂ := 3) (by simp; omega) (by simp; omega)
        (Fin.ext (h1eq.trans h3eq.symm))) (by decide)
  let prevIdx : ℕ := if tS.1 = 0 then C.length - 1 else tS.1 - 1
  obtain ⟨hprev_lt, hadj_prev, hprev_next_eq, hne_pn⟩ := cycle_prev_data C hC tS.1 tS.2
  have hadj_next := C.adj_getVert_succ tS.2
  have hmid_nbr {x y : Fin (3 * n + 8 * clauses.length + 1)} (hx : x.1 = starVal)
      (hy : 3 * n + 8 * j ≤ y.1 ∧ y.1 ≤ 3 * n + 8 * j + 8)
      (hadj : (chainGraph n clauses.length).Adj x y) :
      3 * n + 8 * j + 1 ≤ y.1 ∧ y.1 ≤ 3 * n + 8 * j + 7 := by
    have hxbd : 3 * n + 8 * j ≤ x.1 ∧ x.1 ≤ 3 * n + 8 * j + 8 := by
      rw [hx]; cases useQ <;> simp [starVal]
    rcases chainGraph_adj_Y_bipartite n clauses.length j hadj hxbd hy with ⟨_, h⟩ | ⟨_, _⟩
    · exact h
    · cases useQ <;> simp only [starVal, Bool.false_eq_true, ↓reduceIte] at hx <;> omega
  have hr1 := hmid_nbr htS (hblkY prevIdx hprev_lt) hadj_prev.symm
  have hr2 := hmid_nbr htS (by
    have h2 := hblkY (if tS.1 + 1 = C.length then 0 else tS.1 + 1) (by split_ifs <;> omega)
    rwa [← cycle_getVert_succ_wrap C tS.1] at h2) hadj_next
  let r₁ : Fin 7 := ⟨(C.getVert prevIdx).1 - (3 * n + 8 * j + 1), by omega⟩
  let r₂ : Fin 7 := ⟨(C.getVert (tS.1 + 1)).1 - (3 * n + 8 * j + 1), by omega⟩
  have h1_eq : (C.getVert prevIdx).1 = 3 * n + 8 * j + 1 + r₁.1 := by dsimp only [r₁]; omega
  have h2_eq : (C.getVert (tS.1 + 1)).1 = 3 * n + 8 * j + 1 + r₂.1 := by dsimp only [r₂]; omega
  obtain ⟨slot, hslot⟩ : ∃ slot : Fin 3, slotMatchesR slot.1 r₁.1 ≠ slotMatchesR slot.1 r₂.1 := by
    by_contra hsame; push Not at hsame
    exact hne_pn (Fin.ext (by
      rw [h1_eq, h2_eq, slotMatchesR_injective r₁ r₂ (hsame 0) (hsame 1) (hsame 2)]))
  let coord : Fin (3 * n + 11 * clauses.length - 1) :=
    ⟨3 * n + 8 * clauses.length - 1 + (3 * j + slot.1), by omega⟩
  have hYstar (idx : ℕ) (hadj : (chainGraph n clauses.length).Adj
      (C.getVert idx) (C.getVert (idx + 1))) (r : Fin 7)
      (hpair : ((C.getVert idx).1 = starVal ∧ (C.getVert (idx + 1)).1 = 3 * n + 8 * j + 1 + r.1) ∨
        ((C.getVert (idx + 1)).1 = starVal ∧ (C.getVert idx).1 = 3 * n + 8 * j + 1 + r.1)) :
      chainEdgeWeight clauses useQ p (C.getVert idx) (C.getVert (idx + 1)) coord =
        if slotMatchesR slot.1 r.1 then -1 else 0 :=
    chainEdgeWeight_clause_Y_star clauses useQ p hj_lt slot rfl hadj (r := r)
      (by dsimp only [starVal] at hpair; cases useQ <;> rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;> omega)
      (by dsimp only [starVal] at hpair; cases useQ <;> rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;> omega)
  obtain ⟨t0, ht0_spec⟩ : ∃ t0 : Fin C.edgeSeq.length,
      (t0.1 = prevIdx ∧ slotMatchesR slot.1 r₁.1 = true ∧ slotMatchesR slot.1 r₂.1 = false) ∨
      (t0.1 = tS.1 ∧ slotMatchesR slot.1 r₂.1 = true ∧ slotMatchesR slot.1 r₁.1 = false) := by
    cases h1 : slotMatchesR slot.1 r₁.1 <;> cases h2 : slotMatchesR slot.1 r₂.1
    · exact (hslot (h1.trans h2.symm)).elim
    · exact ⟨⟨tS.1, by rw [Walk.length_edgeSeq]; exact tS.2⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨prevIdx, by rw [Walk.length_edgeSeq]; exact hprev_lt⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact (hslot (h1.trans h2.symm)).elim
  intro halt0
  have h0 : (∑ s : Fin C.edgeSeq.length, (-1 : ZMod p) ^ s.1 *
      chainEdgeWeight clauses useQ p (C.getVert s.1) (C.getVert (s.1 + 1)) coord) = 0 := by
    rw [← altEdgeSum_chain_coord (hp := hp) (hnm := hnm), halt0]; rfl
  have hp1 : (C.getVert (prevIdx + 1)).1 = starVal ∧
      (C.getVert prevIdx).1 = 3 * n + 8 * j + 1 + r₁.1 := ⟨by rw [hprev_next_eq, htS], h1_eq⟩
  have hp2 : (C.getVert tS.1).1 = starVal ∧
      (C.getVert (tS.1 + 1)).1 = 3 * n + 8 * j + 1 + r₂.1 := ⟨htS, h2_eq⟩
  rw [Finset.sum_eq_single t0 (fun s _ hs ↦ by
    have hsL : s.1 < C.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq C)
    have hb2 := hblkY (if s.1 + 1 = C.length then 0 else s.1 + 1) (by split_ifs <;> omega)
    rw [← cycle_getVert_succ_wrap C s.1] at hb2
    by_cases hsp : s.1 = prevIdx
    · have hf := ht0_spec.elim (fun h ↦ (hs (Fin.ext (hsp.trans h.1.symm))).elim) (·.2.2)
      rw [hsp, hYstar prevIdx (hprev_next_eq ▸ hadj_prev) r₁ (Or.inr hp1), hf]; simp
    · by_cases hst' : s.1 = tS.1
      · have hf := ht0_spec.elim (·.2.2) fun h ↦ (hs (Fin.ext (hst'.trans h.1.symm))).elim
        rw [hst', hYstar tS.1 hadj_next r₂ (Or.inl hp2), hf]; simp
      · have hn1 : (C.getVert s.1).1 ≠ starVal := fun h ↦ hst' (hC.getVert_injOn'
          (by simp; omega) (by simp; omega) (Fin.ext (h.trans htS.symm)))
        have hn2 : (C.getVert (s.1 + 1)).1 ≠ starVal := fun h ↦ hsp <| by
          rw [cycle_getVert_succ_wrap C s.1] at h
          have hnxt := hC.getVert_injOn' (by simp; split_ifs <;> omega)
            (by simp; omega) (Fin.ext (h.trans htS.symm))
          dsimp only [prevIdx]; split_ifs at hnxt ⊢ <;> omega
        have := hblkY s.1 hsL
        rw [chainEdgeWeight_clause_Y_zero_of_ne_star clauses useQ p hj_lt slot rfl (by omega)
          (by dsimp only [starVal] at hn1 hn2
              cases useQ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn1 hn2 ⊢ <;> omega),
          mul_zero]) (fun hm ↦ (hm (Finset.mem_univ t0)).elim)] at h0
  have hw_t0 :
      chainEdgeWeight clauses useQ p (C.getVert t0.1) (C.getVert (t0.1 + 1)) coord = -1 := by
    rcases ht0_spec with ⟨h1, hm1, _⟩ | ⟨h1, hm2, _⟩ <;>
      [rw [h1, hYstar prevIdx (hprev_next_eq ▸ hadj_prev) r₁ (Or.inr hp1), hm1];
       rw [h1, hYstar tS.1 hadj_next r₂ (Or.inl hp2), hm2]] <;> rfl
  rw [hw_t0, mul_neg_one, neg_eq_zero] at h0
  have hsq : (-1 : ZMod p) ^ t0.1 * (-1 : ZMod p) ^ t0.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  exact one_ne_zero (by rw [← hsq, h0, zero_mul] : (1 : ZMod p) = 0)

/-- No even simple cycle in `chainGraph n clauses.length` has alternating edge sum `0` when
every variable appears in `clauses`. -/
theorem cycle_not_altZero {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    (hcover : ∀ i : Fin n, ∃ (j : ℕ) (_hj : j < clauses.length) (slot : Fin 3),
      clauseLitAt clauses j slot.1 = (i.1, true) ∨ clauseLitAt clauses j slot.1 = (i.1, false))
    {u : Fin (3 * n + 8 * clauses.length + 1)}
    (C : (chainGraph n clauses.length).Walk u u) (hC : C.IsCycle) (hEven : Even C.length) :
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight C.edgeSeq ≠ 0 := by
  obtain ⟨k, hk_lt, hblk⟩ := cycle_within_single_block C hC
  by_cases hkn : k < n
  · exact cycle_not_altZero_Z clauses useQ p hp hnm hcover C hC hEven hkn hblk
  · exact cycle_not_altZero_Y clauses useQ p hp hnm C hC hEven hk_lt hkn hblk

private lemma walk_edgeSeq_reverse {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.reverse.edgeSeq = w.edgeSeq.reverse :=
  List.map_injective_iff.mpr Subtype.val_injective (by
    rw [Walk.map_val_edgeSeq, Walk.edges_reverse, ← Walk.map_val_edgeSeq, List.map_reverse])

private lemma path_start_endpoint_forced {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {u v : Fin (3 * n + 8 * clauses.length + 1)} (P : (chainGraph n clauses.length).Walk u v)
    (hP : P.IsPath) (hnil : ¬ P.Nil)
    (halt : altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight P.edgeSeq = 0) :
    u.1 = 0 ∨ u.1 = 3 * n + 8 * clauses.length := by
  let _ : Fact p.Prime := ⟨hp⟩; by_contra hnot
  have : 0 < u.1 := by omega
  have : u.1 < 3 * n + 8 * clauses.length := by have := u.2; omega
  let c : Fin (3 * n + 11 * clauses.length - 1) := ⟨u.1 - 1, by omega⟩
  have h0 : (∑ s : Fin P.edgeSeq.length, (-1 : ZMod p) ^ s.1 *
      chainEdgeWeight clauses useQ p (P.getVert s.1) (P.getVert (s.1 + 1)) c) = 0 := by
    rw [← altEdgeSum_chain_coord (hp := hp) (hnm := hnm), halt]; rfl
  have hposL : 0 < P.edgeSeq.length := by
    rw [Walk.length_edgeSeq]; cases P with | nil => exact (hnil .nil).elim | cons _ _ => simp
  have hne : ∀ t, 0 < t → t ≤ P.length → (P.getVert t).1 ≠ c.1 + 1 := fun t ht0 htL h ↦ absurd
    (hP.getVert_injOn htL (Nat.zero_le _)
      (Fin.ext (by dsimp only [c] at h; omega) |>.trans P.getVert_zero.symm))
    (by omega)
  let s0 : Fin P.edgeSeq.length := ⟨0, hposL⟩
  rw [Finset.sum_eq_single s0 (fun s _ hs ↦ by
    have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs (Fin.ext h)
    have hsL : s.1 < P.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq P)
    have hadj_b := (chainGraph_adj_iff n clauses.length _ _).mp (P.adj_getVert_succ hsL)
    dsimp only [chainEdgeWeight]; simp only [hadj_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show c.1 < 3 * n + 8 * clauses.length - 1 by dsimp only [c]; omega,
      hne s.1 hs_pos hsL.le, hne (s.1 + 1) (by omega) hsL, or_self, mul_zero])
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
  have hadj0 := (chainGraph_adj_iff n clauses.length _ _).mp
    (P.adj_getVert_succ (Nat.lt_of_lt_of_eq hposL (Walk.length_edgeSeq P)))
  rw [P.getVert_zero] at hadj0
  have hw0 : chainEdgeWeight clauses useQ p (P.getVert 0) (P.getVert 1) c = 1 := by
    dsimp only [chainEdgeWeight]; rw [P.getVert_zero]
    simp [hadj0, show c.1 < 3 * n + 8 * clauses.length - 1 by dsimp only [c]; omega,
      show c.1 + 1 = u.1 by dsimp only [c]; omega]
  change (-1 : ZMod p) ^ 0 * chainEdgeWeight clauses useQ p (P.getVert 0) (P.getVert 1) c = 0 at h0
  rw [pow_zero, one_mul, hw0] at h0; exact one_ne_zero h0

/-- Any simple nonempty path in `chainGraph n clauses.length` with zero alternating edge sum must
connect `0` (`A_0`) to `3 * n + 8 * clauses.length` (`Q_{m-1}`), up to orientation. -/
theorem path_endpoints_forced {n : ℕ} (clauses : List (ThreeSATClause n)) (useQ : Bool)
    (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {u v : Fin (3 * n + 8 * clauses.length + 1)} (P : (chainGraph n clauses.length).Walk u v)
    (hP : P.IsPath) (hnil : ¬ P.Nil)
    (halt : altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight P.edgeSeq = 0) :
    ∃ P₀ : (chainGraph n clauses.length).Walk ⟨0, Nat.zero_lt_succ _⟩
        ⟨3 * n + 8 * clauses.length, Nat.lt_succ_self _⟩,
      P₀.IsPath ∧ ¬ P₀.Nil ∧
        altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight P₀.edgeSeq = 0 := by
  have hu := path_start_endpoint_forced clauses useQ p hp hnm P hP hnil halt
  have hrev_nil : ¬ P.reverse.Nil := by simpa [Walk.nil_reverse] using hnil
  let W := (chainReductionInstance clauses useQ p hp hnm).edgeWeight
  have hrev_alt : altEdgeSum W P.reverse.edgeSeq = 0 := by
    rw [walk_edgeSeq_reverse]
    exact (altEdgeSum_reverse W P.edgeSeq).trans (by rw [halt, smul_zero])
  have hv := path_start_endpoint_forced clauses useQ p hp hnm P.reverse hP.reverse hrev_nil hrev_alt
  have huv : u ≠ v := fun heq ↦ by
    have : 0 < P.length := by cases P with | nil => exact (hnil .nil).elim | cons _ _ => simp
    have := hP.getVert_injOn (Nat.zero_le P.length) (le_refl P.length)
      (P.getVert_zero.trans (heq.trans P.getVert_length.symm)); omega
  rcases hu with hu0 | huE <;> rcases hv with hv0 | hvE
  · exact (huv (Fin.ext (hu0.trans hv0.symm))).elim
  · obtain rfl : u = ⟨0, Nat.zero_lt_succ (3 * n + 8 * clauses.length)⟩ := Fin.ext hu0
    obtain rfl : v = ⟨3 * n + 8 * clauses.length, Nat.lt_succ_self _⟩ := Fin.ext hvE
    exact ⟨P, hP, hnil, halt⟩
  · obtain rfl : v = ⟨0, Nat.zero_lt_succ (3 * n + 8 * clauses.length)⟩ := Fin.ext hv0
    obtain rfl : u = ⟨3 * n + 8 * clauses.length, Nat.lt_succ_self _⟩ := Fin.ext huE
    exact ⟨P.reverse, hP.reverse, hrev_nil, hrev_alt⟩
  · exact (huv (Fin.ext (huE.trans hvE.symm))).elim

/-- Every simple path in `chainGraph n m` from `0` to `3 * n + 8 * m` has length `2 * (n + m)`,
hits cut vertices `blockCut n k` at even indices `2 * k`, and visits interior vertices of gadget
`k` at odd indices `2 * k + 1`. -/
theorem path_block_structure {n m : ℕ}
    (P : (chainGraph n m).Walk ⟨0, Nat.zero_lt_succ _⟩ ⟨3 * n + 8 * m, Nat.lt_succ_self _⟩)
    (hP : P.IsPath) :
    P.length = 2 * (n + m) ∧ (∀ k ≤ n + m, (P.getVert (2 * k)).1 = blockCut n k) ∧
      (∀ k < n + m, blockCut n k < (P.getVert (2 * k + 1)).1 ∧
        (P.getVert (2 * k + 1)).1 < blockCut n (k + 1)) := by
  have hTL : (P.getVert P.length).1 = 3 * n + 8 * m := congrArg Fin.val P.getVert_length
  have hgt_after (k : ℕ) (hk : k ≤ n + m) (idx : ℕ) (hidx : idx ≤ P.length)
      (hval : (P.getVert idx).1 = blockCut n k) (t : ℕ) (ht : idx < t) (htL : t ≤ P.length) :
      blockCut n k < (P.getVert t).1 := by
    by_contra hle
    have : (P.getVert t).1 ≠ blockCut n k := fun h ↦ absurd
      (hP.getVert_injOn hidx htL (Fin.ext (hval.trans h.symm))) (by omega)
    have hT : blockCut n k ≤ (P.getVert P.length).1 := by
      rw [hTL, ← blockCut_top n m]
      exact hk.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (blockCut_strictMono (n := n) h).le
    obtain ⟨s, _, hsL, hseq⟩ := walk_getVert_hit_cut_of_lt P k (P.length - t) t P.length
      htL rfl le_rfl (Or.inl ⟨by omega, hT⟩)
    exact absurd (hP.getVert_injOn hidx hsL (Fin.ext (hval.trans hseq.symm))) (by omega)
  have hstep (k : ℕ) (hk : k < n + m) (hkP : 2 * k ≤ P.length)
      (heq : (P.getVert (2 * k)).1 = blockCut n k) :
      2 * k + 1 < P.length ∧
        (blockCut n k < (P.getVert (2 * k + 1)).1 ∧
          (P.getVert (2 * k + 1)).1 < blockCut n (k + 1)) ∧
        (P.getVert (2 * (k + 1))).1 = blockCut n (k + 1) := by
    have hk_lt_P : 2 * k < P.length := lt_of_le_of_ne hkP fun h ↦
      (blockCut_strictMono (n := n) hk).ne (heq.symm.trans
        ((congrArg (fun t ↦ (P.getVert t).1) h).trans (hTL.trans (blockCut_top n m).symm)))
    have h1_gt := hgt_after k hk.le (2 * k) hkP heq (2 * k + 1) (Nat.lt_succ_self _) hk_lt_P
    have h1_lt := lt_of_le_of_ne ((chainGraph_adj_cut_bound n m (P.adj_getVert_succ hk_lt_P)
      (k + 1)).1 (heq ▸ blockCut_strictMono (n := n) (Nat.lt_succ_self k))) fun h1 ↦
      not_chainAdj_blockCut hk heq h1 (P.adj_getVert_succ hk_lt_P)
    have h1_lt_P : 2 * k + 1 < P.length := lt_of_le_of_ne hk_lt_P fun h ↦ by
      have htop : (P.getVert (2 * k + 1)).1 = blockCut n (n + m) :=
        (congrArg (fun t ↦ (P.getVert t).1) h).trans (hTL.trans (blockCut_top n m).symm)
      rcases eq_or_lt_of_le (by omega : k + 1 ≤ n + m) with he | hlt
      · rw [he] at h1_lt; omega
      · have := (blockCut_strictMono (n := n) hlt).le; omega
    have h2_gt := hgt_after k hk.le (2 * k) hkP heq (2 * k + 2) (by omega) h1_lt_P
    have h2_le := (chainGraph_adj_cut_bound n m (P.adj_getVert_succ h1_lt_P) (k + 1)).1 h1_lt
    have hadj2 := P.adj_getVert_succ h1_lt_P; rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hadj2
    refine ⟨h1_lt_P, ⟨h1_gt, h1_lt⟩, ?_⟩; rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    by_cases hkn : k < n
    · rw [blockCut_of_le hkn.le] at h1_gt h2_gt
      rw [blockCut_of_le (by omega : k + 1 ≤ n)] at h1_lt h2_le ⊢
      rcases chainGraph_nbr_Z_mid n m k hkn (by omega) hadj2 with _ | _ <;> omega
    · let j := k - n
      have hc1 : blockCut n k = 3 * n + 8 * j := blockCut_of_ge (Nat.le_of_not_lt hkn)
      have hc2 : blockCut n (k + 1) = 3 * n + 8 * j + 8 := by
        rw [blockCut_of_ge (by omega : n ≤ k + 1)]; dsimp only [j]; omega
      rw [hc1] at h1_gt h2_gt; rw [hc2] at h1_lt h2_le
      rcases chainGraph_adj_Y_bipartite n m j hadj2 ⟨h1_gt.le, h1_lt.le⟩ ⟨h2_gt.le, h2_le⟩ with
        ⟨_, _⟩ | ⟨_ | hhi, _⟩ <;> [omega; omega; exact hhi.trans hc2.symm]
  have hind : ∀ k ≤ n + m, 2 * k ≤ P.length ∧ (P.getVert (2 * k)).1 = blockCut n k := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨Nat.zero_le _, by
        rw [Nat.mul_zero, congrArg Fin.val P.getVert_zero, blockCut_of_le (Nat.zero_le _)]⟩
    | succ k ih =>
      intro hk; obtain ⟨hkP, heq⟩ := ih (Nat.le_of_succ_le hk)
      have hs := hstep k hk hkP heq; exact ⟨by omega, hs.2.2⟩
  refine ⟨(hP.getVert_injOn (hind (n + m) le_rfl).1 (le_refl P.length)
      (Fin.ext ((hind (n + m) le_rfl).2.trans ((blockCut_top n m).trans hTL.symm)))).symm,
    fun k hk ↦ (hind k hk).2, fun k hk ↦ (hstep k hk (hind k hk.le).1 (hind k hk.le).2).2.1⟩

lemma path_struct_strictMono {n m : ℕ}
    {P : (chainGraph n m).Walk ⟨0, Nat.zero_lt_succ _⟩ ⟨3 * n + 8 * m, Nat.lt_succ_self _⟩}
    (hLen : P.length = 2 * (n + m))
    (hEven : ∀ k ≤ n + m, (P.getVert (2 * k)).1 = blockCut n k)
    (hOdd : ∀ k < n + m, blockCut n k < (P.getVert (2 * k + 1)).1 ∧
      (P.getVert (2 * k + 1)).1 < blockCut n (k + 1)) :
    ∀ {a b : ℕ}, a < b → b ≤ P.length → (P.getVert a).1 < (P.getVert b).1 := by
  have hstep : ∀ t < P.length, (P.getVert t).1 < (P.getVert (t + 1)).1 := fun t ht ↦ by
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩ <;> have hk : k < n + m := by omega
    · rw [hEven k hk.le]; exact (hOdd k hk).1
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hEven (k + 1) hk]; exact (hOdd k hk).2
  intro a b hab hb; induction b with
  | zero => cases hab
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact hstep a (by omega)
    · exact (ih hlt (by omega)).trans (hstep b (by omega))

private lemma chainEdgeWeight_vertex_coord {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) {c : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : c.1 < 3 * n + 8 * clauses.length - 1)
    {a b : Fin (3 * n + 8 * clauses.length + 1)} (hadj : (chainGraph n clauses.length).Adj a b) :
    chainEdgeWeight clauses useQ p a b c = if a.1 = c.1 + 1 ∨ b.1 = c.1 + 1 then 1 else 0 := by
  have hb := (chainGraph_adj_iff n clauses.length a b).mp hadj
  dsimp only [chainEdgeWeight]; rw [hb]; simp [hc]

/-- Along any block-structured path from `0` to `3 * n + 8 * m`, every interior vertex coordinate
`c < 3 * n + 8 * m - 1` has alternating edge sum `0`. -/
theorem chainEdgeWeight_vertex_coord_zero {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {P : (chainGraph n clauses.length).Walk ⟨0, Nat.zero_lt_succ _⟩
      ⟨3 * n + 8 * clauses.length, Nat.lt_succ_self _⟩}
    (hLen : P.length = 2 * (n + clauses.length))
    (hEven : ∀ k ≤ n + clauses.length, (P.getVert (2 * k)).1 = blockCut n k)
    (hOdd : ∀ k < n + clauses.length, blockCut n k < (P.getVert (2 * k + 1)).1 ∧
      (P.getVert (2 * k + 1)).1 < blockCut n (k + 1))
    (c : Fin (3 * n + 11 * clauses.length - 1)) (hc : c.1 < 3 * n + 8 * clauses.length - 1) :
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight P.edgeSeq c = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩; rw [altEdgeSum_chain_coord (hp := hp) (hnm := hnm)]
  have hmono := @path_struct_strictMono n clauses.length P hLen hEven hOdd
  have hTL : (P.getVert P.length).1 = 3 * n + 8 * clauses.length :=
    congrArg Fin.val P.getVert_length
  by_cases hex : ∃ t0 ≤ P.length, (P.getVert t0).1 = c.1 + 1
  · obtain ⟨t0, ht0L, ht0v⟩ := hex
    have ht0_pos : 0 < t0 := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; have := congrArg Fin.val P.getVert_zero; simp only at this; omega
    have ht0_lt : t0 < P.length := lt_of_le_of_ne ht0L fun h ↦ by rw [h, hTL] at ht0v; omega
    let s1 : Fin P.edgeSeq.length := ⟨t0 - 1, by rw [Walk.length_edgeSeq]; omega⟩
    let s2 : Fin P.edgeSeq.length := ⟨t0, by rw [Walk.length_edgeSeq]; exact ht0_lt⟩
    have hs12 : s1 ≠ s2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [s1, s2] at this; omega
    have hne : ∀ u ≤ P.length, u ≠ t0 → (P.getVert u).1 ≠ c.1 + 1 := fun u hu hne h ↦
      hne.lt_or_gt.elim (fun hlt ↦ (hmono hlt ht0L).ne (h.trans ht0v.symm))
        (fun hgt ↦ (hmono hgt hu).ne' (h.trans ht0v.symm))
    rw [Finset.sum_eq_add s1 s2 hs12 (fun s _ ⟨hs1, hs2⟩ ↦ by
      have hsL : s.1 < P.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq P)
      rw [chainEdgeWeight_vertex_coord clauses useQ p hc (P.adj_getVert_succ hsL),
        ite_eq_right_iff.mpr fun h ↦ (h.elim (hne s.1 hsL.le fun e ↦ hs2 (Fin.ext e))
          (hne (s.1 + 1) hsL fun e ↦ hs1 (Fin.ext (by dsimp only [s1]; omega)))).elim, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [chainEdgeWeight_vertex_coord clauses useQ p hc
        (P.adj_getVert_succ (Nat.lt_of_lt_of_eq s1.2 (Walk.length_edgeSeq P))),
      chainEdgeWeight_vertex_coord clauses useQ p hc
        (P.adj_getVert_succ (Nat.lt_of_lt_of_eq s2.2 (Walk.length_edgeSeq P))),
      show s1.1 + 1 = t0 by dsimp only [s1]; omega, show s2.1 = t0 from rfl, ht0v]
    simp only [↓reduceIte, true_or, or_true, mul_one]
    rw [show t0 = s1.1 + 1 by dsimp only [s1]; omega, pow_succ]
    simp only [mul_neg_one, add_neg_cancel]; rfl
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hsL : s.1 < P.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq P)
    rw [chainEdgeWeight_vertex_coord clauses useQ p hc (P.adj_getVert_succ hsL),
      ite_eq_right_iff.mpr fun h ↦
        (h.elim (fun h1 ↦ hex ⟨s.1, hsL.le, h1⟩) (fun h2 ↦ hex ⟨s.1 + 1, hsL, h2⟩)).elim,
      mul_zero]; rfl

/-- Exact evaluation of the alternating edge sum along a block-structured `0`-to-`(3n+8m)` path
at clause-literal coordinate `coord = 3n + 8m - 1 + (3j + slot)` for both `useQ = true` and
`useQ = false`. -/
theorem chainEdgeWeight_clause_coord_sum {n : ℕ} (clauses : List (ThreeSATClause n))
    (useQ : Bool) (p : ℕ) (hp : p.Prime) (hnm : 0 < n ∨ 0 < clauses.length)
    {P : (chainGraph n clauses.length).Walk ⟨0, Nat.zero_lt_succ _⟩
      ⟨3 * n + 8 * clauses.length, Nat.lt_succ_self _⟩}
    (hLen : P.length = 2 * (n + clauses.length))
    (hEven : ∀ k ≤ n + clauses.length, (P.getVert (2 * k)).1 = blockCut n k)
    (hOdd : ∀ k < n + clauses.length, blockCut n k < (P.getVert (2 * k + 1)).1 ∧
      (P.getVert (2 * k + 1)).1 < blockCut n (k + 1))
    {j : ℕ} (hj : j < clauses.length) (slot : Fin 3)
    {coord : Fin (3 * n + 11 * clauses.length - 1)}
    (hc : coord.1 = 3 * n + 8 * clauses.length - 1 + (3 * j + slot.1)) :
    let lit := clauseLitAt clauses j slot.1
    let r := (P.getVert (2 * n + 2 * j + 1)).1 - (3 * n + 8 * j + 1)
    altEdgeSum (chainReductionInstance clauses useQ p hp hnm).edgeWeight P.edgeSeq coord =
      (if (P.getVert (2 * lit.1 + 1)).1 = 3 * lit.1 + (if lit.2 then 1 else 2)
        then (1 : ZMod p) else 0) +
      (if slotMatchesR slot.1 r then (if useQ then (1 : ZMod p) else -1) else 0) := by
  let _ : Fact p.Prime := ⟨hp⟩; intro lit r
  have hlit_lt : lit.1 < n := clauseLitAt_fst_lt clauses hj slot.1
  let s1 : Fin P.edgeSeq.length := ⟨2 * lit.1, by rw [Walk.length_edgeSeq, hLen]; omega⟩
  let s2 : Fin P.edgeSeq.length :=
    ⟨2 * n + 2 * j + if useQ then 1 else 0, by rw [Walk.length_edgeSeq, hLen]; split_ifs <;> omega⟩
  have hs12 : s1 ≠ s2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [s1, s2] at this; split_ifs at this <;> omega
  rw [altEdgeSum_chain_coord (hp := hp) (hnm := hnm)]
  have hmono := @path_struct_strictMono n clauses.length P hLen hEven hOdd
  have hmono_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) : (P.getVert a).1 ≤ (P.getVert b).1 :=
    hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmono h hb).le
  have hmono_ne {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length) (hne : a ≠ b) :
      (P.getVert a).1 ≠ (P.getVert b).1 :=
    hne.lt_or_gt.elim (fun h ↦ (hmono h hb).ne) (fun h ↦ (hmono h ha).ne')
  have h3n : (P.getVert (2 * n)).1 = 3 * n := by
    rw [hEven n (Nat.le_add_right n _), blockCut_of_le le_rfl]
  rw [Finset.sum_eq_add s1 s2 hs12 (fun s _ ⟨hs1, hs2⟩ ↦ by
    have hsL : s.1 < P.length := Nat.lt_of_lt_of_eq s.2 (Walk.length_edgeSeq P)
    have hlt_edge := hmono (show s.1 < s.1 + 1 by omega) hsL
    by_cases hsZ : s.1 < 2 * n
    · have hmax : max (P.getVert s.1).1 (P.getVert (s.1 + 1)).1 ≤ 3 * n := by
        rw [max_eq_right hlt_edge.le]; exact (hmono_le hsZ (by rw [hLen]; omega)).trans h3n.le
      rw [chainEdgeWeight_clause_Z clauses useQ p hj slot hc (P.adj_getVert_succ hsL) hmax]
      have h0lit : (P.getVert (2 * lit.1)).1 = 3 * lit.1 := by
        rw [hEven lit.1 (by omega), blockCut_of_le hlit_lt.le]
      have hne_min : min (P.getVert s.1).1 (P.getVert (s.1 + 1)).1 ≠ 3 * lit.1 := by
        rw [min_eq_left hlt_edge.le, ← h0lit]
        exact hmono_ne hsL.le (by rw [hLen]; omega) fun h ↦ hs1 (Fin.ext h)
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hne_min h.1).elim, mul_zero]
    · have hmin : 3 * n ≤ min (P.getVert s.1).1 (P.getVert (s.1 + 1)).1 := by
        rw [min_eq_left hlt_edge.le]
        exact h3n.symm.le.trans (hmono_le (Nat.le_of_not_lt hsZ) hsL.le)
      have hne_star :
          if useQ then max (P.getVert s.1).1 (P.getVert (s.1 + 1)).1 ≠ 3 * n + 8 * j + 8
          else min (P.getVert s.1).1 (P.getVert (s.1 + 1)).1 ≠ 3 * n + 8 * j := by
        rw [min_eq_left hlt_edge.le, max_eq_right hlt_edge.le]
        cases useQ <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have h0j : (P.getVert (2 * (n + j))).1 = 3 * n + 8 * j := by
            rw [hEven (n + j) (by omega), blockCut_of_ge (Nat.le_add_right n j)]; omega
          rw [← h0j]
          exact hmono_ne hsL.le (by rw [hLen]; omega) fun h ↦ hs2 (Fin.ext (by simp [s2]; omega))
        · have h1j : (P.getVert (2 * (n + j + 1))).1 = 3 * n + 8 * j + 8 := by
            rw [hEven (n + j + 1) (by omega), blockCut_of_ge (by omega : n ≤ n + j + 1)]; omega
          rw [← h1j]
          exact hmono_ne hsL (by rw [hLen]; omega) fun h ↦ hs2 (Fin.ext (by simp [s2]; omega))
      rw [chainEdgeWeight_clause_Y_zero_of_ne_star clauses useQ p hj slot hc hmin hne_star,
        mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hw1 : (-1 : ZMod p) ^ s1.1 *
      chainEdgeWeight clauses useQ p (P.getVert s1.1) (P.getVert (s1.1 + 1)) coord =
      if (P.getVert (2 * lit.1 + 1)).1 = 3 * lit.1 + (if lit.2 then 1 else 2) then 1 else 0 := by
    have hadj := P.adj_getVert_succ (Nat.lt_of_lt_of_eq s1.2 (Walk.length_edgeSeq P))
    have h0 := hEven lit.1 (by omega); obtain ⟨h1a, h1b⟩ := hOdd lit.1 (by omega)
    rw [blockCut_of_le hlit_lt.le] at h0 h1a; rw [blockCut_of_le (by omega : lit.1 + 1 ≤ n)] at h1b
    rw [chainEdgeWeight_clause_Z clauses useQ p hj slot hc hadj
        (by dsimp only [s1]; rw [h0, max_eq_right (by omega)]; omega),
      show (-1 : ZMod p) ^ s1.1 = 1 by dsimp only [s1]; rw [pow_mul]; simp, one_mul]
    dsimp only [s1, lit] at h0 h1a h1b ⊢
    rw [min_eq_left (by omega), max_eq_right (by omega), h0]; simp only [true_and]
  have hw2 : (-1 : ZMod p) ^ s2.1 *
      chainEdgeWeight clauses useQ p (P.getVert s2.1) (P.getVert (s2.1 + 1)) coord =
      if slotMatchesR slot.1 r then (if useQ then (1 : ZMod p) else -1) else 0 := by
    have hadj := P.adj_getVert_succ (Nat.lt_of_lt_of_eq s2.2 (Walk.length_edgeSeq P))
    have h0 := hEven (n + j) (by omega); obtain ⟨h1a, h1b⟩ := hOdd (n + j) (by omega)
    have h2 := hEven (n + j + 1) (by omega)
    rw [blockCut_of_ge (Nat.le_add_right n j), show n + j - n = j by omega] at h0 h1a
    rw [blockCut_of_ge (by omega : n ≤ n + j + 1), show n + j + 1 - n = j + 1 by omega] at h1b h2
    rw [show 2 * (n + j) = 2 * n + 2 * j by ring] at h0 h1a h1b
    rw [show 2 * (n + j + 1) = 2 * n + 2 * j + 2 by ring] at h2
    let rFin : Fin 7 := ⟨r, by dsimp only [r]; omega⟩
    have hr_eq : (P.getVert (2 * n + 2 * j + 1)).1 = 3 * n + 8 * j + 1 + rFin.1 := by
      dsimp only [rFin, r]; omega
    have hs2p : min (P.getVert s2.1).1 (P.getVert (s2.1 + 1)).1 =
        (if useQ then 3 * n + 8 * j + 1 + rFin.1 else 3 * n + 8 * j) ∧
        max (P.getVert s2.1).1 (P.getVert (s2.1 + 1)).1 =
        (if useQ then 3 * n + 8 * j + 8 else 3 * n + 8 * j + 1 + rFin.1) := by
      dsimp only [s2]; cases useQ <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
        [rw [h0, hr_eq]; rw [hr_eq, show 2 * n + 2 * j + 1 + 1 = 2 * n + 2 * j + 2 by ring, h2]] <;>
        exact ⟨by omega, by omega⟩
    rw [chainEdgeWeight_clause_Y_star clauses useQ p hj slot hc hadj (r := rFin) hs2p.1 hs2p.2]
    dsimp only [s2, rFin]; cases useQ <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    · rw [show (-1 : ZMod p) ^ (2 * n + 2 * j) = 1 by
        rw [show 2 * n + 2 * j = 2 * (n + j) by ring, pow_mul]; simp, one_mul]
    · rw [show (-1 : ZMod p) ^ (2 * n + 2 * j + 1) = -1 by
        rw [pow_succ, show 2 * n + 2 * j = 2 * (n + j) by ring, pow_mul]; simp]
      cases slotMatchesR slot.1 r <;> simp
  rw [hw1, hw2]

end WalkAndAltSum

end Papers.arxiv_2411_19351
