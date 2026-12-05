module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Papers.arxiv_2408_04564.SparsePoly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse Addition Complexity, Non-Associativity of Cost, Geobuckets, and Decreasing-Order Input

This module formalizes the algorithmic cost analysis and geobucket data structure from
Sections 2.2, 2.3, and 4.1 of James Harold Davenport, *First steps towards Computational
Polynomials in Lean* (`arXiv:2408.04564`, `main.tex`).

## Main definitions

- `addCoreWithCost`: comparison-instrumented version of Davenport's `addCore`.
- `Geobucket`: Yan's geometric-bucket sparse polynomial representation (`k`-th bucket holds
  at most `c ^ k` terms for base `c ≥ 2`, §2.2, `main.tex:94`).
- `Geobucket.addPolyWithCost`, `Geobucket.toSparsePolyWithCost`: cascading geobucket addition
  and small-to-large list conversion.
- `readNaiveWithCost`, `readGeobucketWithCost`, `readDecreasingWithCost`: the three
  decreasing-order term-reading algorithms contrasted in §4.1 (`main.tex:205`).

## Main results

- `addCoreWithCost_cost_le` and `addCore_cost_nonassociative_formula`: worst-case merge cost
  `m + n - 1` and non-associativity `l + 2 (m + n) - 2` vs `2 (l + m) + n - 2` (§2.2,
  `main.tex:92`), together with `addCore_cost_nonassociative_witness` achieving both exact
  counts on concrete disjoint `MvSparsePoly` triples of arbitrary positive lengths `l, m, n`.
- `Geobucket.addPolyWithCost_toMvPoly` and `Geobucket.leadTerm_of_strict_max_bucket`:
  semantic preservation and §2.3 leading-coefficient characterization (`main.tex:95-96`).
- `Geobucket.toSparsePolyWithCost_linear_cost`: linear conversion bound for non-underflowing
  geobuckets (§4.4 Route 1, `main.tex:227`).
- `readNaiveWithCost_decreasing_exact`, `readGeobucketWithCost_bound`, and
  `readDecreasingWithCost_exact`: exact `n (n - 1) / 2` (`O(n^2)`), amortized
  `(c + 1) n (Nat.log c n + 3)` (`O(n log n)`), and exact `n - 1` (`O(n)`) comparison bounds
  for reading `n` terms in decreasing order (§4.1, `main.tex:205`).
-/

public section

namespace Papers.arxiv_2408_04564

section AdditionCost

variable {σ R : Type*}

/-- Comparison-instrumented merge-addition counting exact three-way monomial comparisons
performed by `addCore` (§2.2, `main.tex:92`). -/
def addCoreWithCost (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R] :
    List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R) × ℕ
  | [], yy => (yy, 0)
  | xx, [] => (xx, 0)
  | xx@((i, a) :: x), yy@((j, b) :: y) =>
      if m.toSyn i < m.toSyn j then
        let res := addCoreWithCost m xx y
        ((j, b) :: res.1, res.2 + 1)
      else if m.toSyn j < m.toSyn i then
        let res := addCoreWithCost m x yy
        ((i, a) :: res.1, res.2 + 1)
      else
        let res := addCoreWithCost m x y
        let c := a + b
        if c = 0 then (res.1, res.2 + 1) else ((i, c) :: res.1, res.2 + 1)
termination_by xx yy => xx.length + yy.length

/-- The polynomial list computed by `addCoreWithCost` equals `addCore`. -/
@[simp]
theorem addCoreWithCost_fst (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    (addCoreWithCost m xx yy).1 = addCore m xx yy := by
  fun_induction addCoreWithCost m xx yy with
  | case1 yy => simp
  | case2 xx => simp
  | case3 i a x j b y hlt _ ih =>
      rw [addCore_cons_lt m i j a b x y hlt, ih]
  | case4 i a x j b y hnlt hgt _ ih =>
      rw [addCore_cons_gt m i j a b x y hgt, ih]
  | case5 i a x j b y hnlt hngt _ c hc ih =>
      have heq : m.toSyn i = m.toSyn j := le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt)
      rw [addCore_cons_eq_zero m i j a b x y heq hc, ih]
  | case6 i a x j b y hnlt hngt _ c hc ih =>
      have heq : m.toSyn i = m.toSyn j := le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt)
      rw [addCore_cons_eq_ne m i j a b x y heq hc, ih]

/-- Worst-case comparison bound for merging sparse polynomials with `m` and `n` terms:
at most `m + n - 1` comparisons (§2.2, `main.tex:92`). -/
theorem addCoreWithCost_cost_le (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    (addCoreWithCost m xx yy).2 ≤ xx.length + yy.length - 1 := by
  fun_induction addCoreWithCost m xx yy with
  | case1 yy => simp
  | case2 xx => simp
  | case3 i a x j b y hlt res ih =>
      dsimp only [res]
      simp only [List.length_cons] at ih ⊢; omega
  | case4 i a x j b y hnlt hgt res ih =>
      dsimp only [res]
      simp only [List.length_cons] at ih ⊢; omega
  | case5 i a x j b y hnlt hngt res _ _ ih =>
      dsimp only [res]
      simp only [List.length_cons] at ih ⊢; omega
  | case6 i a x j b y hnlt hngt res _ _ ih =>
      dsimp only [res]
      simp only [List.length_cons] at ih ⊢; omega

/-- Exact worst-case comparison count `u.length + v.length + 1 = |xx| + |yy| - 1` when
`xx = u ++ [(e₀, a₀)]` and `yy = v ++ [(e₁, b₁)]` are disjoint with `e₀ ≺ e₁` strictly below
all preceding terms in `u` and `v`. -/
theorem addCoreWithCost_eq_of_interleaved_last (m : MonomialOrder σ) [AddZeroClass R]
    [DecidableEq R] (e₀ e₁ : σ →₀ ℕ) (a₀ b₁ : R) (he : m.toSyn e₀ < m.toSyn e₁) :
    ∀ (u v : List ((σ →₀ ℕ) × R)),
      (∀ t ∈ u, m.toSyn e₁ < m.toSyn t.1) →
      (∀ t ∈ v, m.toSyn e₁ < m.toSyn t.1) →
      (∀ t₁ ∈ u, ∀ t₂ ∈ v, t₁.1 ≠ t₂.1) →
      (addCoreWithCost m (u ++ [(e₀, a₀)]) (v ++ [(e₁, b₁)])).2 = u.length + v.length + 1 := by
  intro u v
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
      intro hu hv hdisj
      cases u with
      | nil =>
          cases v with
          | nil =>
              simp only [List.length_nil, add_zero] at hn
              subst hn
              simp [addCoreWithCost, he]
          | cons y ys =>
              rcases y with ⟨j, b⟩
              have hj : m.toSyn e₁ < m.toSyn j := hv (j, b) (by simp)
              have hlt : m.toSyn e₀ < m.toSyn j := lt_trans he hj
              simp only [List.nil_append, List.cons_append, addCoreWithCost, hlt, ↓reduceIte]
              have hrec := ih ys.length (by simp at hn; omega) [] ys (by simp)
                (fun _ h ↦ nomatch h)
                (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht))
                (fun _ h ↦ nomatch h)
              simp only [List.nil_append] at hrec
              simp only [List.length_nil, List.length_cons, zero_add] at hn
              omega
      | cons x xs =>
          rcases x with ⟨i, a⟩
          cases v with
          | nil =>
              have hi : m.toSyn e₁ < m.toSyn i := hu (i, a) (by simp)
              have hnlt : ¬ m.toSyn i < m.toSyn e₁ := not_lt_of_gt hi
              simp only [List.nil_append, List.cons_append, addCoreWithCost, hnlt, hi, ↓reduceIte]
              have hrec := ih xs.length (by simp at hn; omega) xs [] (by simp)
                (fun t ht ↦ hu t (List.mem_cons_of_mem _ ht))
                (fun _ h ↦ nomatch h)
                (fun _ _ _ h ↦ nomatch h)
              simp only [List.nil_append] at hrec
              simp only [List.length_cons, List.length_nil, add_zero] at hn
              omega
          | cons y ys =>
              rcases y with ⟨j, b⟩
              have hij_ne : i ≠ j := hdisj (i, a) (by simp) (j, b) (by simp)
              have hsyn_ne : m.toSyn i ≠ m.toSyn j := fun h ↦ hij_ne (m.toSyn.injective h)
              simp only [List.cons_append, addCoreWithCost]
              simp only [List.length_cons] at hn
              rcases lt_or_gt_of_ne hsyn_ne with hlt | hgt
              · simp only [hlt, ↓reduceIte]
                have hrec := ih (xs.length + 1 + ys.length) (by omega)
                  ((i, a) :: xs) ys (by simp) hu
                  (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht))
                  (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ ht₁ t₂ (List.mem_cons_of_mem _ ht₂))
                simp only [List.cons_append] at hrec ⊢
                omega
              · have hnlt : ¬ m.toSyn i < m.toSyn j := not_lt_of_gt hgt
                simp only [hnlt, hgt, ↓reduceIte]
                have hrec := ih (xs.length + (ys.length + 1)) (by omega)
                  xs ((j, b) :: ys) (by simp)
                  (fun t ht ↦ hu t (List.mem_cons_of_mem _ ht)) hv
                  (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ (List.mem_cons_of_mem _ ht₁) t₂ ht₂)
                simp only [List.cons_append] at hrec ⊢
                omega

/-- Algebraic non-associativity of worst-case sparse addition cost: adding polynomials with
`l, m, n ≥ 1` terms without term combination takes `l + 2 (m + n) - 2` comparisons as
`p + (q + r)` versus `2 (l + m) + n - 2` comparisons as `(p + q) + r`, so `p + (q + r)` is
strictly cheaper whenever `n < l` (§2.2, `main.tex:92`). -/
theorem addCore_cost_nonassociative_formula (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let mergeCost : ℕ → ℕ → ℕ := fun a b ↦ a + b - 1
    let rightAssoc := mergeCost m n + mergeCost l (m + n)
    let leftAssoc := mergeCost l m + mergeCost (l + m) n
    rightAssoc = l + 2 * (m + n) - 2 ∧
    leftAssoc = 2 * (l + m) + n - 2 ∧
    (rightAssoc < leftAssoc ↔ n < l) := by
  dsimp only
  refine ⟨by omega, by omega, by omega⟩

private noncomputable def makeStridedPrefix (R : Type*) [One R] (offset : ℕ) :
    ℕ → List ((Fin 1 →₀ ℕ) × R)
  | 0 => []
  | k + 1 => (Finsupp.single 0 (3 * k + offset), 1) :: makeStridedPrefix R offset k

private theorem makeStridedPrefix_length (R : Type*) [One R] (offset k : ℕ) :
    (makeStridedPrefix R offset k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [makeStridedPrefix, ih]

private theorem mem_makeStridedPrefix {R : Type*} [One R] {offset k : ℕ}
    {t : (Fin 1 →₀ ℕ) × R} (ht : t ∈ makeStridedPrefix R offset k) :
    ∃ j < k, t = (Finsupp.single 0 (3 * j + offset), 1) := by
  induction k with
  | zero => simp [makeStridedPrefix] at ht
  | succ k ih =>
      simp only [makeStridedPrefix, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rcases ih ht with ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private theorem makeStridedPrefix_strictDesc (R : Type*) [One R] (offset k : ℕ) :
    StrictDesc (MonomialOrder.lex (σ := Fin 1)) (makeStridedPrefix R offset k) := by
  induction k with
  | zero => exact strictDesc_nil _
  | succ k ih =>
      rw [makeStridedPrefix, strictDesc_cons_iff]
      refine ⟨?_, ih⟩
      intro t ht
      rcases mem_makeStridedPrefix ht with ⟨j, hj, rfl⟩
      exact (MonomialOrder.lex_lt_iff_of_unique).mpr
        (by simp only [Fin.default_eq_zero, Finsupp.single_eq_same]; omega)

private theorem strictDesc_append_singleton {m : MonomialOrder σ} {u : List ((σ →₀ ℕ) × R)}
    {t₀ : (σ →₀ ℕ) × R} (hu : StrictDesc m u) (hlt : ∀ t ∈ u, m.toSyn t₀.1 < m.toSyn t.1) :
    StrictDesc m (u ++ [t₀]) := by
  rw [strictDesc_iff, List.pairwise_append]
  refine ⟨(strictDesc_iff m u).mp hu, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  rw [List.mem_singleton] at hy
  subst hy
  exact hlt x hx

private theorem addCore_append_min (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (e₀ : σ →₀ ℕ) (a₀ : R) (u v : List ((σ →₀ ℕ) × R))
    (hu : ∀ t ∈ u, m.toSyn e₀ < m.toSyn t.1)
    (hv : ∀ t ∈ v, m.toSyn e₀ < m.toSyn t.1) :
    addCore m (u ++ [(e₀, a₀)]) v = addCore m u v ++ [(e₀, a₀)] := by
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
      cases u with
      | nil =>
          cases v with
          | nil => simp
          | cons y ys =>
              rcases y with ⟨j, b⟩
              have hj : m.toSyn e₀ < m.toSyn j := hv (j, b) (by simp)
              rw [List.nil_append, addCore_cons_lt m e₀ j a₀ b [] ys hj, addCore_nil_left]
              have hrec := ih ys.length (by simp at hn; omega) [] ys
                (fun _ h ↦ nomatch h) (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht)) (by simp)
              simp only [List.nil_append, addCore_nil_left] at hrec
              rw [hrec, List.cons_append]
      | cons x xs =>
          rcases x with ⟨i, a⟩
          cases v with
          | nil => simp
          | cons y ys =>
              rcases y with ⟨j, b⟩
              rw [List.cons_append]
              rcases lt_trichotomy (m.toSyn i) (m.toSyn j) with hlt | heq | hgt
              · rw [addCore_cons_lt m i j a b _ ys hlt, addCore_cons_lt m i j a b xs ys hlt]
                have hrec := ih (xs.length + 1 + ys.length) (by simp at hn; omega)
                  ((i, a) :: xs) ys hu (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht)) (by simp)
                rw [List.cons_append] at hrec
                rw [hrec, List.cons_append]
              · have hrec := ih (xs.length + ys.length) (by simp at hn; omega)
                  xs ys (fun t ht ↦ hu t (List.mem_cons_of_mem _ ht))
                  (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht)) (by simp)
                by_cases hc : a + b = 0
                · rw [addCore_cons_eq_zero m i j a b _ ys heq hc,
                    addCore_cons_eq_zero m i j a b xs ys heq hc, hrec]
                · rw [addCore_cons_eq_ne m i j a b _ ys heq hc,
                    addCore_cons_eq_ne m i j a b xs ys heq hc, hrec, List.cons_append]
              · rw [addCore_cons_gt m i j a b _ ys hgt, addCore_cons_gt m i j a b xs ys hgt]
                have hrec := ih (xs.length + (ys.length + 1)) (by simp at hn; omega)
                  xs ((j, b) :: ys) (fun t ht ↦ hu t (List.mem_cons_of_mem _ ht)) hv (by simp)
                rw [hrec, List.cons_append]

private theorem addCore_comm_disjoint (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) (hdisj : ∀ t₁ ∈ xx, ∀ t₂ ∈ yy, t₁.1 ≠ t₂.1) :
    addCore m xx yy = addCore m yy xx := by
  induction hn : xx.length + yy.length using Nat.strong_induction_on generalizing xx yy with
  | ind n ih =>
      cases xx with
      | nil => simp
      | cons x xs =>
          cases yy with
          | nil => simp
          | cons y ys =>
              rcases x with ⟨i, a⟩
              rcases y with ⟨j, b⟩
              have hij : i ≠ j := hdisj (i, a) (by simp) (j, b) (by simp)
              have hne : m.toSyn i ≠ m.toSyn j := fun h ↦ hij (m.toSyn.injective h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · rw [addCore_cons_lt m i j a b xs ys hlt, addCore_cons_gt m j i b a ys xs hlt]
                have hrec := ih (xs.length + 1 + ys.length) (by simp at hn; omega)
                  ((i, a) :: xs) ys
                  (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ ht₁ t₂ (List.mem_cons_of_mem _ ht₂)) (by simp)
                rw [hrec]
              · rw [addCore_cons_gt m i j a b xs ys hgt, addCore_cons_lt m j i b a ys xs hgt]
                have hrec := ih (xs.length + (ys.length + 1)) (by simp at hn; omega)
                  xs ((j, b) :: ys)
                  (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ (List.mem_cons_of_mem _ ht₁) t₂ ht₂) (by simp)
                rw [hrec]

/-- Concrete witness of addition-cost non-associativity (§2.2, `main.tex:92`): for ANY
positive term counts `l, m, n ≥ 1` and any nontrivial commutative ring `R`, there exist
disjoint canonical sparse polynomials `p, q, r` with `#p = l`, `#q = m`, `#r = n` such that
evaluating `p + (q + r)` performs **exactly** `l + 2 (m + n) - 2` monomial comparisons while
evaluating `(p + q) + r` performs **exactly** `2 (l + m) + n - 2` monomial comparisons. -/
theorem addCore_cost_nonassociative_witness {R : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq R] (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let mo := MonomialOrder.lex (σ := Fin 1)
    ∃ p q r : MvSparsePoly mo R,
      p.numTerms = l ∧ q.numTerms = m ∧ r.numTerms = n ∧
      (let qr := addCoreWithCost mo q.terms r.terms
       let p_qr := addCoreWithCost mo p.terms qr.1
       qr.2 + p_qr.2 = l + 2 * (m + n) - 2) ∧
      (let pq := addCoreWithCost mo p.terms q.terms
       let pq_r := addCoreWithCost mo pq.1 r.terms
       pq.2 + pq_r.2 = 2 * (l + m) + n - 2) := by
  intro mo
  let up := makeStridedPrefix R 3 (l - 1)
  let uq := makeStridedPrefix R 5 (m - 1)
  let ur := makeStridedPrefix R 4 (n - 1)
  have hlt_single : ∀ a b : ℕ, a < b →
      mo.toSyn (Finsupp.single (0 : Fin 1) a) < mo.toSyn (Finsupp.single 0 b) := by
    intro a b hab
    exact (MonomialOrder.lex_lt_iff_of_unique).mpr
      (by simp only [Fin.default_eq_zero, Finsupp.single_eq_same]; exact hab)
  have hup_gt2 : ∀ t ∈ up, mo.toSyn (Finsupp.single 0 2) < mo.toSyn t.1 := by
    intro t ht; rcases mem_makeStridedPrefix ht with ⟨j, _, rfl⟩
    exact hlt_single 2 (3 * j + 3) (by omega)
  have huq_gt2 : ∀ t ∈ uq, mo.toSyn (Finsupp.single 0 2) < mo.toSyn t.1 := by
    intro t ht; rcases mem_makeStridedPrefix ht with ⟨j, _, rfl⟩
    exact hlt_single 2 (3 * j + 5) (by omega)
  have hur_gt2 : ∀ t ∈ ur, mo.toSyn (Finsupp.single 0 2) < mo.toSyn t.1 := by
    intro t ht; rcases mem_makeStridedPrefix ht with ⟨j, _, rfl⟩
    exact hlt_single 2 (3 * j + 4) (by omega)
  have h01 : mo.toSyn (Finsupp.single 0 0) < mo.toSyn (Finsupp.single 0 1) :=
    hlt_single 0 1 (by omega)
  have h12 : mo.toSyn (Finsupp.single 0 1) < mo.toSyn (Finsupp.single 0 2) :=
    hlt_single 1 2 (by omega)
  have h02 : mo.toSyn (Finsupp.single 0 0) < mo.toSyn (Finsupp.single 0 2) := lt_trans h01 h12
  have h_all_nz : ∀ off k, AllNonzero (makeStridedPrefix R off k) := by
    intro off k
    rw [allNonzero_iff]
    intro t ht
    rcases mem_makeStridedPrefix ht with ⟨_, _, rfl⟩
    exact one_ne_zero
  let p : MvSparsePoly mo R :=
    { terms := up ++ [(Finsupp.single 0 0, 1)]
      sorted := strictDesc_append_singleton (makeStridedPrefix_strictDesc R 3 (l - 1))
        (fun t ht ↦ lt_trans h02 (hup_gt2 t ht))
      nonzero := by
        rw [allNonzero_iff]
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact (allNonzero_iff _).mp (h_all_nz 3 (l - 1)) t ht
        · exact one_ne_zero }
  let q : MvSparsePoly mo R :=
    { terms := uq ++ [(Finsupp.single 0 2, 1)]
      sorted := strictDesc_append_singleton (makeStridedPrefix_strictDesc R 5 (m - 1)) huq_gt2
      nonzero := by
        rw [allNonzero_iff]
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact (allNonzero_iff _).mp (h_all_nz 5 (m - 1)) t ht
        · exact one_ne_zero }
  let r : MvSparsePoly mo R :=
    { terms := ur ++ [(Finsupp.single 0 1, 1)]
      sorted := strictDesc_append_singleton (makeStridedPrefix_strictDesc R 4 (n - 1))
        (fun t ht ↦ lt_trans h12 (hur_gt2 t ht))
      nonzero := by
        rw [allNonzero_iff]
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact (allNonzero_iff _).mp (h_all_nz 4 (n - 1)) t ht
        · exact one_ne_zero }
  have hdisj_mod : ∀ a b : ℕ, a % 3 ≠ b % 3 →
      (Finsupp.single (0 : Fin 1) a) ≠ Finsupp.single 0 b := by
    intro a b hab heq
    have h0 := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq
    simp only [Finsupp.single_eq_same] at h0
    omega
  have hdisj_pq_pre : ∀ t₁ ∈ up, ∀ t₂ ∈ uq, t₁.1 ≠ t₂.1 := by
    intro t₁ ht₁ t₂ ht₂
    rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩
    rcases mem_makeStridedPrefix ht₂ with ⟨j₂, _, rfl⟩
    exact hdisj_mod _ _ (by omega)
  have hdisj_qr_pre : ∀ t₁ ∈ ur, ∀ t₂ ∈ uq, t₁.1 ≠ t₂.1 := by
    intro t₁ ht₁ t₂ ht₂
    rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩
    rcases mem_makeStridedPrefix ht₂ with ⟨j₂, _, rfl⟩
    exact hdisj_mod _ _ (by omega)
  have hdisj_qr_full : ∀ t₁ ∈ q.terms, ∀ t₂ ∈ r.terms, t₁.1 ≠ t₂.1 := by
    intro t₁ ht₁ t₂ ht₂
    simp only [q, r, List.mem_append, List.mem_singleton] at ht₁ ht₂
    rcases ht₁ with ht₁ | rfl <;> rcases ht₂ with ht₂ | rfl
    · exact (hdisj_qr_pre t₂ ht₂ t₁ ht₁).symm
    · rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    · rcases mem_makeStridedPrefix ht₂ with ⟨j₂, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    · exact hdisj_mod _ _ (by omega)
  have hdisj_pr_pre : ∀ t₁ ∈ up, ∀ t₂ ∈ ur, t₁.1 ≠ t₂.1 := by
    intro t₁ ht₁ t₂ ht₂
    rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩
    rcases mem_makeStridedPrefix ht₂ with ⟨j₂, _, rfl⟩
    exact hdisj_mod _ _ (by omega)
  have hlen_up : up.length = l - 1 := makeStridedPrefix_length R 3 (l - 1)
  have hlen_uq : uq.length = m - 1 := makeStridedPrefix_length R 5 (m - 1)
  have hlen_ur : ur.length = n - 1 := makeStridedPrefix_length R 4 (n - 1)
  refine ⟨p, q, r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MvSparsePoly.numTerms_eq_length]; simp [p, hlen_up]; omega
  · rw [MvSparsePoly.numTerms_eq_length]; simp [q, hlen_uq]; omega
  · rw [MvSparsePoly.numTerms_eq_length]; simp [r, hlen_ur]; omega
  · -- Right-associated: p + (q + r)
    have hcost_rq := addCoreWithCost_eq_of_interleaved_last mo
      (Finsupp.single 0 1) (Finsupp.single 0 2) (1 : R) 1 h12 ur uq hur_gt2 huq_gt2 hdisj_qr_pre
    have hcost_qr : (addCoreWithCost mo q.terms r.terms).2 = m + n - 1 := by
      have hcomm : ∀ xx yy : List ((Fin 1 →₀ ℕ) × R),
          (∀ t₁ ∈ xx, ∀ t₂ ∈ yy, t₁.1 ≠ t₂.1) →
          (addCoreWithCost mo xx yy).2 = (addCoreWithCost mo yy xx).2 := by
        intro xx yy hdj
        fun_induction addCoreWithCost mo xx yy with
        | case1 yy => cases yy <;> simp [addCoreWithCost]
        | case2 xx => cases xx <;> simp [addCoreWithCost]
        | case3 i a x j b y hlt res ih =>
            have hnlt : ¬ mo.toSyn j < mo.toSyn i := not_lt_of_gt hlt
            dsimp only [res]
            simp only [addCoreWithCost, hnlt, hlt, ↓reduceIte]
            have hrec := ih (fun t₁ ht₁ t₂ ht₂ ↦ hdj t₁ ht₁ t₂ (List.mem_cons_of_mem _ ht₂))
            omega
        | case4 i a x j b y hnlt hgt res ih =>
            dsimp only [res]
            simp only [addCoreWithCost, hgt, ↓reduceIte]
            have hrec := ih (fun t₁ ht₁ t₂ ht₂ ↦ hdj t₁ (List.mem_cons_of_mem _ ht₁) t₂ ht₂)
            omega
        | case5 i a x j b y hnlt hngt _ _ _ _ =>
            have hij : i = j :=
              mo.toSyn.injective (le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt))
            exact absurd hij (hdj (i, a) (by simp) (j, b) (by simp))
        | case6 i a x j b y hnlt hngt _ _ _ _ =>
            have hij : i = j :=
              mo.toSyn.injective (le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt))
            exact absurd hij (hdj (i, a) (by simp) (j, b) (by simp))
      rw [hcomm q.terms r.terms hdisj_qr_full]
      change (addCoreWithCost mo (ur ++ [(Finsupp.single 0 1, 1)])
        (uq ++ [(Finsupp.single 0 2, 1)])).2 = m + n - 1
      rw [hcost_rq, hlen_ur, hlen_uq]
      omega
    have hqr_eq : (addCoreWithCost mo q.terms r.terms).1 =
        addCore mo ur q.terms ++ [(Finsupp.single 0 1, 1)] := by
      rw [addCoreWithCost_fst, addCore_comm_disjoint mo q.terms r.terms hdisj_qr_full]
      apply addCore_append_min mo (Finsupp.single 0 1) 1 ur q.terms
      · intro t ht; exact lt_trans h12 (hur_gt2 t ht)
      · intro t ht
        simp only [q, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact lt_trans h12 (huq_gt2 t ht)
        · exact h12
    have hqr_gt1 : ∀ t ∈ addCore mo ur q.terms,
        mo.toSyn (Finsupp.single 0 1) < mo.toSyn t.1 := by
      intro t ht
      rcases mem_addCore_fst mo ur q.terms t ht with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, heq⟩
        rw [← heq]; exact lt_trans h12 (hur_gt2 u hu)
      · rcases List.mem_map.mp h2 with ⟨u, hu, heq⟩
        rw [← heq]
        simp only [q, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact lt_trans h12 (huq_gt2 u hu)
        · exact h12
    have hdisj_p_qr : ∀ t₁ ∈ up, ∀ t₂ ∈ addCore mo ur q.terms, t₁.1 ≠ t₂.1 := by
      intro t₁ ht₁ t₂ ht₂
      rcases mem_addCore_fst mo ur q.terms t₂ ht₂ with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, heq⟩
        rw [← heq]; exact hdisj_pr_pre t₁ ht₁ u hu
      · rcases List.mem_map.mp h2 with ⟨u, hu, heq⟩
        rw [← heq]
        simp only [q, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hdisj_pq_pre t₁ ht₁ u hu
        · rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    have hlen_urq : (addCore mo ur q.terms).length = m + n - 1 := by
      rw [addCore_length_eq_of_disjoint mo ur q.terms]
      · simp [q, hlen_ur, hlen_uq]; omega
      · intro t₁ ht₁ t₂ ht₂
        simp only [q, List.mem_append, List.mem_singleton] at ht₂
        rcases ht₂ with ht₂ | rfl
        · exact hdisj_qr_pre t₁ ht₁ t₂ ht₂
        · rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    have hcost_p_qr : (addCoreWithCost mo p.terms (addCoreWithCost mo q.terms r.terms).1).2 =
        l + (m + n) - 1 := by
      rw [hqr_eq]
      have h1 := addCoreWithCost_eq_of_interleaved_last mo
        (Finsupp.single 0 0) (Finsupp.single 0 1) (1 : R) 1 h01 up (addCore mo ur q.terms)
        (fun t ht ↦ lt_trans h12 (hup_gt2 t ht)) hqr_gt1 hdisj_p_qr
      change (addCoreWithCost mo (up ++ [(Finsupp.single 0 0, 1)])
        (addCore mo ur q.terms ++ [(Finsupp.single 0 1, 1)])).2 = l + (m + n) - 1
      rw [h1, hlen_up, hlen_urq]
      omega
    dsimp only
    rw [hcost_qr, hcost_p_qr]
    omega
  · -- Left-associated: (p + q) + r
    have hcost_pq : (addCoreWithCost mo p.terms q.terms).2 = l + m - 1 := by
      have h1 := addCoreWithCost_eq_of_interleaved_last mo
        (Finsupp.single 0 0) (Finsupp.single 0 2) (1 : R) 1 h02 up uq hup_gt2 huq_gt2 hdisj_pq_pre
      change (addCoreWithCost mo (up ++ [(Finsupp.single 0 0, 1)])
        (uq ++ [(Finsupp.single 0 2, 1)])).2 = l + m - 1
      rw [h1, hlen_up, hlen_uq]
      omega
    have hpq_eq : (addCoreWithCost mo p.terms q.terms).1 =
        addCore mo up q.terms ++ [(Finsupp.single 0 0, 1)] := by
      rw [addCoreWithCost_fst]
      apply addCore_append_min mo (Finsupp.single 0 0) 1 up q.terms
      · intro t ht; exact lt_trans h02 (hup_gt2 t ht)
      · intro t ht
        simp only [q, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact lt_trans h02 (huq_gt2 t ht)
        · exact h02
    have hpq_gt1 : ∀ t ∈ addCore mo up q.terms,
        mo.toSyn (Finsupp.single 0 1) < mo.toSyn t.1 := by
      intro t ht
      rcases mem_addCore_fst mo up q.terms t ht with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, heq⟩
        rw [← heq]; exact lt_trans h12 (hup_gt2 u hu)
      · rcases List.mem_map.mp h2 with ⟨u, hu, heq⟩
        rw [← heq]
        simp only [q, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact lt_trans h12 (huq_gt2 u hu)
        · exact h12
    have hdisj_pq_r : ∀ t₁ ∈ addCore mo up q.terms, ∀ t₂ ∈ ur, t₁.1 ≠ t₂.1 := by
      intro t₁ ht₁ t₂ ht₂
      rcases mem_addCore_fst mo up q.terms t₁ ht₁ with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, heq⟩
        rw [← heq]; exact hdisj_pr_pre u hu t₂ ht₂
      · rcases List.mem_map.mp h2 with ⟨u, hu, heq⟩
        rw [← heq]
        simp only [q, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact (hdisj_qr_pre t₂ ht₂ u hu).symm
        · rcases mem_makeStridedPrefix ht₂ with ⟨j₂, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    have hlen_upq : (addCore mo up q.terms).length = l + m - 1 := by
      rw [addCore_length_eq_of_disjoint mo up q.terms]
      · simp [q, hlen_up, hlen_uq]; omega
      · intro t₁ ht₁ t₂ ht₂
        simp only [q, List.mem_append, List.mem_singleton] at ht₂
        rcases ht₂ with ht₂ | rfl
        · exact hdisj_pq_pre t₁ ht₁ t₂ ht₂
        · rcases mem_makeStridedPrefix ht₁ with ⟨j₁, _, rfl⟩; exact hdisj_mod _ _ (by omega)
    have hcost_pq_r : (addCoreWithCost mo (addCoreWithCost mo p.terms q.terms).1 r.terms).2 =
        l + m + n - 1 := by
      rw [hpq_eq]
      have h1 := addCoreWithCost_eq_of_interleaved_last mo
        (Finsupp.single 0 0) (Finsupp.single 0 1) (1 : R) 1 h01 (addCore mo up q.terms) ur
        hpq_gt1 (fun t ht ↦ lt_trans h12 (hur_gt2 t ht)) hdisj_pq_r
      change (addCoreWithCost mo (addCore mo up q.terms ++ [(Finsupp.single 0 0, 1)])
        (ur ++ [(Finsupp.single 0 1, 1)])).2 = l + m + n - 1
      rw [h1, hlen_upq, hlen_ur]
      omega
    dsimp only
    rw [hcost_pq, hcost_pq_r]
    omega

end AdditionCost

section Geobuckets

variable {σ R : Type*}

/-- Yan's geobucket data structure (`main.tex:94`, `sec;Geo`): an unevaluated sum of sparse
polynomial buckets whose `k`-th bucket has at most `c ^ k` terms (typically `c = 4`, requiring
`2 ≤ c`). -/
@[ext]
structure Geobucket (m : MonomialOrder σ) (R : Type*) [Zero R] (c : ℕ) where
  /-- List of geometric buckets indexed from `k = 0`. -/
  buckets : List (MvSparsePoly m R)
  /-- Geometric growth factor `c ≥ 2` (typically `c = 4`). -/
  base_ge : 2 ≤ c
  /-- Bucket capacity invariant: bucket `k` holds at most `c ^ k` terms. -/
  cap_inv : ∀ (k : ℕ) (hk : k < buckets.length), buckets[k].numTerms ≤ c ^ k

/-- Empty geobucket with geometric base `c ≥ 2`. -/
def Geobucket.empty (m : MonomialOrder σ) (R : Type*) [Zero R] (c : ℕ) (hc : 2 ≤ c) :
    Geobucket m R c where
  buckets := []
  base_ge := hc
  cap_inv := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Semantic denotation of a geobucket as the sum of its buckets in `MvPolynomial σ R`. -/
noncomputable def Geobucket.toMvPoly {m : MonomialOrder σ} [CommSemiring R] {c : ℕ}
    (gb : Geobucket m R c) : MvPolynomial σ R :=
  (gb.buckets.map MvSparsePoly.toMvPoly).sum

/-- Characterization of `Geobucket.toMvPoly` as the sum of its bucket polynomials. -/
theorem Geobucket.toMvPoly_eq {m : MonomialOrder σ} [CommSemiring R] {c : ℕ}
    (gb : Geobucket m R c) :
    gb.toMvPoly = (gb.buckets.map MvSparsePoly.toMvPoly).sum := by simp [Geobucket.toMvPoly]

/-- The empty geobucket denotes the zero polynomial. -/
@[simp]
theorem Geobucket.toMvPoly_empty (m : MonomialOrder σ) (R : Type*) [CommSemiring R] (c : ℕ)
    (hc : 2 ≤ c) : (Geobucket.empty m R c hc).toMvPoly = 0 := by
  simp [Geobucket.empty, Geobucket.toMvPoly]

/-- Total number of stored terms across all buckets of a geobucket. -/
def Geobucket.totalTerms {m : MonomialOrder σ} [Zero R] {c : ℕ} (gb : Geobucket m R c) : ℕ :=
  (gb.buckets.map MvSparsePoly.numTerms).sum

/-- Characterization of `Geobucket.totalTerms` as the sum of bucket term counts. -/
theorem Geobucket.totalTerms_eq {m : MonomialOrder σ} [Zero R] {c : ℕ} (gb : Geobucket m R c) :
    gb.totalTerms = (gb.buckets.map MvSparsePoly.numTerms).sum := by simp [Geobucket.totalTerms]

/-- Bucket index `k` selected for a polynomial with `ℓ` terms (`0` if `ℓ ≤ 1`, else the unique
`k ≥ 1` with `c ^ (k - 1) < ℓ ≤ c ^ k`, §2.2, `main.tex:94`). -/
def targetBucket (c ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 0 else Nat.log c (ℓ - 1) + 1

/-- `targetBucket c ℓ` satisfies `ℓ ≤ c ^ (targetBucket c ℓ)` and, whenever `1 < ℓ`,
`c ^ (targetBucket c ℓ - 1) < ℓ` (§2.2, `main.tex:94`). -/
theorem targetBucket_spec {c ℓ : ℕ} (hc : 2 ≤ c) :
    ℓ ≤ c ^ targetBucket c ℓ ∧
    (1 < ℓ → c ^ (targetBucket c ℓ - 1) < ℓ) := by
  unfold targetBucket
  by_cases h1 : ℓ ≤ 1
  · simp only [h1, ↓reduceIte, pow_zero]
    exact ⟨trivial, fun h ↦ by omega⟩
  · simp only [h1, ↓reduceIte]
    have hlt : ℓ - 1 < c ^ (Nat.log c (ℓ - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (ℓ - 1)
    have hle : c ^ Nat.log c (ℓ - 1) ≤ ℓ - 1 :=
      Nat.pow_log_le_self c (by omega)
    refine ⟨by omega, fun _ ↦ ?_⟩
    simp only [Nat.add_sub_cancel]
    omega

private def mkMergedPoly {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R]
    (b p : MvSparsePoly m R) : MvSparsePoly m R :=
  { terms := (addCoreWithCost m b.terms p.terms).1
    sorted := by rw [addCoreWithCost_fst]; exact addCore_strictDesc m _ _ b.sorted p.sorted
    nonzero := by rw [addCoreWithCost_fst]; exact addCore_allNonzero m _ _ b.nonzero p.nonzero }

private theorem mkMergedPoly_numTerms {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R]
    (b p : MvSparsePoly m R) :
    (mkMergedPoly b p).numTerms = (addCoreWithCost m b.terms p.terms).1.length :=
  MvSparsePoly.numTerms_eq_length _

private theorem mkMergedPoly_toMvPoly {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R]
    (b p : MvSparsePoly m R) :
    (mkMergedPoly b p).toMvPoly = b.toMvPoly + p.toMvPoly := by
  rw [MvSparsePoly.toMvPoly_eq_listToMvPoly, MvSparsePoly.toMvPoly_eq_listToMvPoly,
    MvSparsePoly.toMvPoly_eq_listToMvPoly]
  change listToMvPoly (addCoreWithCost m b.terms p.terms).1 = _
  rw [addCoreWithCost_fst, addCore_toMvPoly]

private theorem mkMergedPoly_length_le {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R]
    (b p : MvSparsePoly m R) :
    (mkMergedPoly b p).numTerms ≤ b.numTerms + p.numTerms := by
  rw [mkMergedPoly_numTerms, MvSparsePoly.numTerms_eq_length, MvSparsePoly.numTerms_eq_length,
    addCoreWithCost_fst]
  exact addCore_length_le m b.terms p.terms

/-- Auxiliary cascading insertion of `p` at bucket level `k` into a suffix of buckets, returning
`(updatedSuffix, comparisons)`. -/
def insertAtLevelWithCost {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R] (c : ℕ) :
    ℕ → List (MvSparsePoly m R) → MvSparsePoly m R → List (MvSparsePoly m R) × ℕ
  | _, [], p => ([p], 0)
  | k, b :: rest, p =>
      let res := addCoreWithCost m b.terms p.terms
      let r := mkMergedPoly b p
      if res.1.length ≤ c ^ k then
        (r :: rest, res.2)
      else
        let recRes := insertAtLevelWithCost c (k + 1) rest r
        (MvSparsePoly.zero m R :: recRes.1, res.2 + recRes.2)

/-- Potential function `Φ_K(k, buckets) = ∑_j (c + 1) (K + 1 - (k + j)) |b_j|` used to prove
the `O(n log n)` amortized insertion bound for geobuckets (§4.1, `main.tex:205`). -/
def geobucketPotential {m : MonomialOrder σ} [Zero R] (K c : ℕ) :
    ℕ → List (MvSparsePoly m R) → ℕ
  | _, [] => 0
  | k, b :: rest => (c + 1) * (K + 1 - k) * b.numTerms + geobucketPotential K c (k + 1) rest

private theorem cap_inv_tail {m : MonomialOrder σ} [Zero R] {c k : ℕ} {b : MvSparsePoly m R}
    {rest : List (MvSparsePoly m R)}
    (hcap : ∀ (j : ℕ) (hj : j < (b :: rest).length), (b :: rest)[j].numTerms ≤ c ^ (k + j)) :
    b.numTerms ≤ c ^ k ∧ ∀ (j : ℕ) (hj : j < rest.length), rest[j].numTerms ≤ c ^ (k + 1 + j) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h0 := hcap 0 (Nat.zero_lt_succ _); rw [List.getElem_cons_zero, add_zero] at h0; exact h0
  · have h := hcap (j + 1) (by simpa using hj)
    rw [List.getElem_cons_succ, show k + (j + 1) = k + 1 + j by omega] at h; exact h

private theorem insertAtLevelWithCost_spec {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R]
    {c : ℕ} (hc : 2 ≤ c) :
    ∀ (buckets : List (MvSparsePoly m R)) (k : ℕ) (p : MvSparsePoly m R),
      (∀ (j : ℕ) (hj : j < buckets.length), buckets[j].numTerms ≤ c ^ (k + j)) →
      p.numTerms ≤ c ^ k →
      let out := insertAtLevelWithCost c k buckets p
      (∀ (j : ℕ) (hj : j < out.1.length), out.1[j].numTerms ≤ c ^ (k + j)) ∧
      (out.1.map MvSparsePoly.toMvPoly).sum =
        (buckets.map MvSparsePoly.toMvPoly).sum + p.toMvPoly ∧
      (out.1.map MvSparsePoly.numTerms).sum ≤
        (buckets.map MvSparsePoly.numTerms).sum + p.numTerms := by
  intro buckets
  induction buckets with
  | nil =>
      intro k p _ hp
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simp [insertAtLevelWithCost] at hj; omega
        subst hj0
        simpa [insertAtLevelWithCost] using hp
      · simp [insertAtLevelWithCost]
      · simp [insertAtLevelWithCost]
  | cons b rest ih =>
      intro k p hcap hp
      obtain ⟨hb_cap, hrest_cap⟩ := cap_inv_tail hcap
      dsimp only [insertAtLevelWithCost]
      have hr_num := mkMergedPoly_numTerms b p
      have hr_to := mkMergedPoly_toMvPoly b p
      have hr_len := mkMergedPoly_length_le b p
      by_cases hfit : (addCoreWithCost m b.terms p.terms).1.length ≤ c ^ k
      · simp only [hfit, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => simpa [hr_num] using hfit
          | succ j' =>
              have h := hcap (j' + 1) (by simpa using hj)
              simpa using h
        · simp only [List.map_cons, List.sum_cons, hr_to]
          ring
        · simp only [List.map_cons, List.sum_cons]
          omega
      · simp only [hfit, ↓reduceIte]
        have hr_next : (mkMergedPoly b p).numTerms ≤ c ^ (k + 1) := by
          have h1 : 2 * c ^ k ≤ c ^ (k + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right (c ^ k) hc
          omega
        obtain ⟨hcap', hsum', hterms'⟩ := ih (k + 1) (mkMergedPoly b p) hrest_cap hr_next
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => simp
          | succ j' =>
              have h := hcap' j' (by simpa using hj)
              have hidx : k + (j' + 1) = k + 1 + j' := by omega
              simpa [hidx] using h
        · simp only [List.map_cons, List.sum_cons, MvSparsePoly.toMvPoly_zero, zero_add,
            hsum', hr_to]
          ring
        · simp only [List.map_cons, List.sum_cons, MvSparsePoly.numTerms_zero, zero_add]
          omega

private theorem insertAtLevelWithCost_amortized {m : MonomialOrder σ} [CommSemiring R]
    [DecidableEq R] {c K : ℕ} (hc : 2 ≤ c) :
    ∀ (buckets : List (MvSparsePoly m R)) (k : ℕ) (p : MvSparsePoly m R),
      k ≤ K →
      (∀ (j : ℕ) (hj : j < buckets.length), buckets[j].numTerms ≤ c ^ (k + j)) →
      p.numTerms ≤ c ^ k →
      (k = 0 ∨ c ^ (k - 1) < p.numTerms) →
      (buckets.map MvSparsePoly.numTerms).sum + p.numTerms ≤ c ^ K →
      let out := insertAtLevelWithCost c k buckets p
      out.2 + geobucketPotential K c k out.1 ≤
        geobucketPotential K c k buckets + (c + 1) * (K + 2 - k) * p.numTerms := by
  intro buckets
  induction buckets with
  | nil =>
      intro k p hk _ _ _ _
      simp only [insertAtLevelWithCost, geobucketPotential, zero_add, add_zero]
      have h1 : K + 1 - k ≤ K + 2 - k := by omega
      exact Nat.mul_le_mul_right p.numTerms (Nat.mul_le_mul_left (c + 1) h1)
  | cons b rest ih =>
      intro k p hk hcap hp hlow htot
      obtain ⟨hb_cap, hrest_cap⟩ := cap_inv_tail hcap
      dsimp only [insertAtLevelWithCost]
      have hr_num := mkMergedPoly_numTerms b p
      have hr_len := mkMergedPoly_length_le b p
      have hcost_step : (addCoreWithCost m b.terms p.terms).2 ≤ (c + 1) * p.numTerms := by
        have hle := addCoreWithCost_cost_le m b.terms p.terms
        have hb_len := MvSparsePoly.numTerms_eq_length b
        have hp_len := MvSparsePoly.numTerms_eq_length p
        by_cases hp0 : p.numTerms = 0
        · have hnil : p.terms = [] := List.eq_nil_of_length_eq_zero (by omega)
          have h0 : (addCoreWithCost m b.terms p.terms).2 = 0 := by
            rw [hnil]
            cases b.terms <;> simp [addCoreWithCost]
          omega
        · rcases hlow with rfl | hgt
          · simp only [pow_zero] at hb_cap hp
            have hp1 : p.numTerms = 1 := by omega
            rw [hp1, mul_one]
            omega
          · have hk1 : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              subst hk0
              simp only [Nat.zero_sub, pow_zero] at hgt hp
              omega
            have hbc : b.numTerms ≤ c * p.numTerms := by
              have hpow : c ^ k = c * c ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
              have : c * c ^ (k - 1) ≤ c * p.numTerms := Nat.mul_le_mul_left c (le_of_lt hgt)
              omega
            have hmul : (c + 1) * p.numTerms = c * p.numTerms + p.numTerms := by ring
            omega
      have hsub_add : K + 2 - k = (K + 1 - k) + 1 := by omega
      by_cases hfit : (addCoreWithCost m b.terms p.terms).1.length ≤ c ^ k
      · simp only [hfit, ↓reduceIte, geobucketPotential]
        have hmul : (c + 1) * (K + 1 - k) * (mkMergedPoly b p).numTerms ≤
            (c + 1) * (K + 1 - k) * b.numTerms + (c + 1) * (K + 1 - k) * p.numTerms := by
          calc (c + 1) * (K + 1 - k) * (mkMergedPoly b p).numTerms
              ≤ (c + 1) * (K + 1 - k) * (b.numTerms + p.numTerms) :=
                Nat.mul_le_mul_left _ hr_len
            _ = (c + 1) * (K + 1 - k) * b.numTerms + (c + 1) * (K + 1 - k) * p.numTerms :=
                Nat.mul_add _ _ _
        have hcred : (c + 1) * (K + 2 - k) * p.numTerms =
            (c + 1) * (K + 1 - k) * p.numTerms + (c + 1) * p.numTerms := by
          rw [hsub_add]; ring
        linarith
      · simp only [hfit, ↓reduceIte]
        have hr_gt : c ^ k < (mkMergedPoly b p).numTerms := by omega
        have hr_next : (mkMergedPoly b p).numTerms ≤ c ^ (k + 1) := by
          have h1 : 2 * c ^ k ≤ c ^ (k + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right (c ^ k) hc
          omega
        have htot_rest : (rest.map MvSparsePoly.numTerms).sum + (mkMergedPoly b p).numTerms ≤
            c ^ K := by
          simp only [List.map_cons, List.sum_cons] at htot
          omega
        have hk_lt_K : k + 1 ≤ K := by
          by_contra hge
          have hkK : k = K := by omega
          subst hkK
          omega
        have hrec := ih (k + 1) (mkMergedPoly b p) hk_lt_K hrest_cap hr_next (Or.inr hr_gt)
          htot_rest
        have hsub2 : K + 2 - (k + 1) = K + 1 - k := by omega
        rw [hsub2] at hrec
        simp only [geobucketPotential, MvSparsePoly.numTerms_zero, mul_zero, zero_add]
        have hmul : (c + 1) * (K + 1 - k) * (mkMergedPoly b p).numTerms ≤
            (c + 1) * (K + 1 - k) * b.numTerms + (c + 1) * (K + 1 - k) * p.numTerms := by
          calc (c + 1) * (K + 1 - k) * (mkMergedPoly b p).numTerms
              ≤ (c + 1) * (K + 1 - k) * (b.numTerms + p.numTerms) :=
                Nat.mul_le_mul_left _ hr_len
            _ = (c + 1) * (K + 1 - k) * b.numTerms + (c + 1) * (K + 1 - k) * p.numTerms :=
                Nat.mul_add _ _ _
        have hcred : (c + 1) * (K + 2 - k) * p.numTerms =
            (c + 1) * (K + 1 - k) * p.numTerms + (c + 1) * p.numTerms := by
          rw [hsub_add]; ring
        linarith

/-- Insert a sparse polynomial `p` into bucket `0` (used for single-term insertion with
`p.numTerms ≤ 1`). -/
def Geobucket.addAtZeroWithCost {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R] {c : ℕ}
    (gb : Geobucket m R c) (p : MvSparsePoly m R) (hp : p.numTerms ≤ 1) :
    Geobucket m R c × ℕ :=
  let out := insertAtLevelWithCost c 0 gb.buckets p
  have hspec := insertAtLevelWithCost_spec gb.base_ge gb.buckets 0 p
    (fun j hj ↦ by simpa using gb.cap_inv j hj) (by simpa using hp)
  (⟨out.1, gb.base_ge, fun k hk ↦ by simpa using hspec.1 k hk⟩, out.2)

/-- Pad a list of sparse polynomials with trailing zeros to length at least `k`. -/
def padBuckets (m : MonomialOrder σ) (R : Type*) [Zero R] (k : ℕ)
    (buckets : List (MvSparsePoly m R)) : List (MvSparsePoly m R) :=
  buckets ++ List.replicate (k - buckets.length) (MvSparsePoly.zero m R)

private theorem padBuckets_length (m : MonomialOrder σ) (R : Type*) [Zero R] (k : ℕ)
    (buckets : List (MvSparsePoly m R)) :
    k ≤ (padBuckets m R k buckets).length := by
  simp [padBuckets]; omega

private theorem padBuckets_toMvPoly (m : MonomialOrder σ) [CommSemiring R] (k : ℕ)
    (buckets : List (MvSparsePoly m R)) :
    ((padBuckets m R k buckets).map MvSparsePoly.toMvPoly).sum =
      (buckets.map MvSparsePoly.toMvPoly).sum := by
  simp only [padBuckets, List.map_append, List.sum_append, List.map_replicate,
    MvSparsePoly.toMvPoly_zero, List.sum_replicate, smul_zero, add_zero]

private theorem padBuckets_cap {m : MonomialOrder σ} [Zero R] {c : ℕ} (k : ℕ)
    (buckets : List (MvSparsePoly m R))
    (hcap : ∀ (j : ℕ) (hj : j < buckets.length), buckets[j].numTerms ≤ c ^ j) :
    ∀ (j : ℕ) (hj : j < (padBuckets m R k buckets).length),
      (padBuckets m R k buckets)[j].numTerms ≤ c ^ j := by
  intro j hj
  by_cases hlt : j < buckets.length
  · have hget : (padBuckets m R k buckets)[j]'hj = buckets[j]'hlt := by
      simp [padBuckets, List.getElem_append_left hlt]
    rw [hget]
    exact hcap j hlt
  · have hget : (padBuckets m R k buckets)[j]'hj = MvSparsePoly.zero m R := by
      simp [padBuckets, List.getElem_append_right (Nat.le_of_not_lt hlt)]
    rw [hget, MvSparsePoly.numTerms_zero]
    exact Nat.zero_le _

/-- General geobucket addition: inserts `p` into bucket `k = targetBucket c p.numTerms`
satisfying `c ^ (k - 1) < #p ≤ c ^ k`, cascading overflows upward (§2.2, `main.tex:94`). -/
def Geobucket.addPolyWithCost {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R] {c : ℕ}
    (gb : Geobucket m R c) (p : MvSparsePoly m R) : Geobucket m R c × ℕ :=
  let k := targetBucket c p.numTerms
  let padded := padBuckets m R k gb.buckets
  let pref := padded.take k
  let suff := padded.drop k
  have hlen : k ≤ padded.length := padBuckets_length m R k gb.buckets
  have hp : p.numTerms ≤ c ^ k := (targetBucket_spec gb.base_ge).1
  have hpad_cap := padBuckets_cap k gb.buckets gb.cap_inv
  have hsuff_cap : ∀ (j : ℕ) (hj : j < suff.length), suff[j].numTerms ≤ c ^ (k + j) := by
    intro j hj
    have hj' : k + j < padded.length := by simp [suff] at hj; omega
    have hget : suff[j]'hj = padded[k + j]'hj' := by simp [suff]
    rw [hget]
    exact hpad_cap (k + j) hj'
  let out := insertAtLevelWithCost c k suff p
  have hspec := insertAtLevelWithCost_spec gb.base_ge suff k p hsuff_cap hp
  have hcap_new : ∀ (j : ℕ) (hj : j < (pref ++ out.1).length),
      (pref ++ out.1)[j].numTerms ≤ c ^ j := by
    intro j hj
    have hpref_len : pref.length = k := by simp [pref]; omega
    by_cases hjk : j < pref.length
    · rw [List.getElem_append_left hjk]
      have hj' : j < padded.length := by omega
      have hget : pref[j]'hjk = padded[j]'hj' := by simp [pref]
      rw [hget]
      exact hpad_cap j hj'
    · rw [List.getElem_append_right (Nat.le_of_not_lt hjk)]
      have hj2 : j - pref.length < out.1.length := by
        simp only [List.length_append] at hj; omega
      have h := hspec.1 (j - pref.length) hj2
      have hidx : k + (j - pref.length) = j := by omega
      simpa [hidx] using h
  (⟨pref ++ out.1, gb.base_ge, hcap_new⟩, out.2)

/-- Semantic correctness of general geobucket addition: adding `p` to `gb` preserves the
denoted multivariate polynomial (§2.2, `main.tex:94`). -/
theorem Geobucket.addPolyWithCost_toMvPoly {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R]
    {c : ℕ} (gb : Geobucket m R c) (p : MvSparsePoly m R) :
    (gb.addPolyWithCost p).1.toMvPoly = gb.toMvPoly + p.toMvPoly := by
  dsimp only [Geobucket.addPolyWithCost, Geobucket.toMvPoly]
  let k := targetBucket c p.numTerms
  let padded := padBuckets m R k gb.buckets
  let pref := padded.take k
  let suff := padded.drop k
  have hp : p.numTerms ≤ c ^ k := (targetBucket_spec gb.base_ge).1
  have hpad_cap := padBuckets_cap k gb.buckets gb.cap_inv
  have hsuff_cap : ∀ (j : ℕ) (hj : j < suff.length), suff[j].numTerms ≤ c ^ (k + j) := by
    intro j hj
    have hj' : k + j < padded.length := by simp [suff] at hj; omega
    have hget : suff[j]'hj = padded[k + j]'hj' := by simp [suff]
    rw [hget]
    exact hpad_cap (k + j) hj'
  have hspec := insertAtLevelWithCost_spec gb.base_ge suff k p hsuff_cap hp
  rw [List.map_append, List.sum_append, hspec.2.1, ← add_assoc, ← List.sum_append,
    ← List.map_append, List.take_append_drop, padBuckets_toMvPoly]

private theorem listToMvPoly_coeff_zero_of_all_lt {m : MonomialOrder σ} [CommSemiring R]
    (l : List ((σ →₀ ℕ) × R)) (d : σ →₀ ℕ) (hlt : ∀ u ∈ l, m.toSyn u.1 < m.toSyn d) :
    (listToMvPoly l).coeff d = 0 := by
  classical
  induction l with
  | nil => simp [AddMonoidAlgebra.coeff_zero]
  | cons x xs ih =>
      rw [listToMvPoly_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial]
      have hne : x.1 ≠ d := fun h ↦ lt_irrefl _ (h ▸ hlt x (by simp))
      simp only [hne, ↓reduceIte, zero_add]
      exact ih (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))

/-- Section 2.3 leading-coefficient property (`main.tex:95-96`): if one bucket `b_max` in a
geobucket has a leading term `(d_max, c_max)` whose monomial strictly dominates the leading
monomial of every other nonempty bucket (in particular, when the largest bucket holds the
unique maximum leading monomial), then `d_max` and `c_max` are the exact leading monomial
and leading coefficient of `gb.toMvPoly`. -/
theorem Geobucket.leadTerm_of_strict_max_bucket {m : MonomialOrder σ} [CommSemiring R] {c : ℕ}
    (gb : Geobucket m R c) (k : ℕ) (hk : k < gb.buckets.length)
    (d_max : σ →₀ ℕ) (c_max : R) (rest : List ((σ →₀ ℕ) × R))
    (hhead : gb.buckets[k].terms = (d_max, c_max) :: rest)
    (hdom : ∀ (j : ℕ) (hj : j < gb.buckets.length), j ≠ k →
      ∀ t ∈ gb.buckets[j].terms, m.toSyn t.1 < m.toSyn d_max) :
    m.degree gb.toMvPoly = d_max ∧ m.leadingCoeff gb.toMvPoly = c_max := by
  classical
  have hc_ne : c_max ≠ 0 := by
    have hnz := (allNonzero_iff _).mp gb.buckets[k].nonzero
    rw [hhead] at hnz
    exact hnz (d_max, c_max) (by simp)
  have hsum_coeff : ∀ (l : List (MvSparsePoly m R)) (d : σ →₀ ℕ),
      (l.map MvSparsePoly.toMvPoly).sum.coeff d =
        (l.map fun b ↦ b.toMvPoly.coeff d).sum := by
    intro l d
    induction l with
    | nil => simp [AddMonoidAlgebra.coeff_zero]
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hcoeff_sum_fin : ∀ d : σ →₀ ℕ,
      gb.toMvPoly.coeff d = ∑ j : Fin gb.buckets.length, gb.buckets[j.val].toMvPoly.coeff d := by
    intro d
    rw [Geobucket.toMvPoly, hsum_coeff, ← Fin.sum_univ_getElem]
    exact Finset.sum_equiv (finCongr (List.length_map _)) (fun _ ↦ by simp) (fun i _ ↦ by simp)
  have hcoeff_dmax : gb.toMvPoly.coeff d_max = c_max := by
    rw [hcoeff_sum_fin, Finset.sum_eq_single ⟨k, hk⟩]
    · have hs := gb.buckets[k].sorted
      rw [hhead, strictDesc_cons_iff] at hs
      rw [MvSparsePoly.toMvPoly_eq_listToMvPoly, hhead, listToMvPoly_cons,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      rw [listToMvPoly_coeff_zero_of_all_lt rest d_max hs.1, add_zero]
    · intro j _ hjne
      have hjne' : j.val ≠ k := fun h ↦ hjne (Fin.ext h)
      rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
      exact listToMvPoly_coeff_zero_of_all_lt _ d_max (hdom j.val j.isLt hjne')
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcoeff_gt : ∀ d : σ →₀ ℕ, m.toSyn d_max < m.toSyn d → gb.toMvPoly.coeff d = 0 := by
    intro d hd
    rw [hcoeff_sum_fin]
    apply Finset.sum_eq_zero
    intro j _
    rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
    by_cases hjk : j.val = k
    · have hs := gb.buckets[k].sorted
      rw [hhead, strictDesc_cons_iff] at hs
      have hall : ∀ u ∈ gb.buckets[j.val].terms, m.toSyn u.1 < m.toSyn d := by
        intro u hu
        have hu' : u ∈ (d_max, c_max) :: rest := by simpa [hjk, hhead] using hu
        simp only [List.mem_cons] at hu'
        rcases hu' with rfl | hu'
        · exact hd
        · exact lt_trans (hs.1 u hu') hd
      exact listToMvPoly_coeff_zero_of_all_lt _ d hall
    · exact listToMvPoly_coeff_zero_of_all_lt _ d
        (fun t ht ↦ lt_trans (hdom j.val j.isLt hjk t ht) hd)
  have hdeg_le : m.toSyn (m.degree gb.toMvPoly) ≤ m.toSyn d_max := by
    by_contra hgt
    have hlt : m.toSyn d_max < m.toSyn (m.degree gb.toMvPoly) := not_le.mp hgt
    have hne : gb.toMvPoly ≠ 0 := by
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_dmax
      exact hc_ne hcoeff_dmax.symm
    have hmem : m.degree gb.toMvPoly ∈ gb.toMvPoly.support :=
      MonomialOrder.degree_mem_support hne
    exact MvPolynomial.mem_support_iff.mp hmem (hcoeff_gt _ hlt)
  have hdeg_ge : m.toSyn d_max ≤ m.toSyn (m.degree gb.toMvPoly) :=
    MonomialOrder.le_degree (MvPolynomial.mem_support_iff.mpr (by rwa [hcoeff_dmax]))
  have hdeg : m.degree gb.toMvPoly = d_max := m.toSyn.injective (le_antisymm hdeg_le hdeg_ge)
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hcoeff_dmax]

/-- Convert a list of buckets to a single canonical sparse polynomial by folding `addCore`
from smallest bucket to largest (§4.4 Route 1, `main.tex:227`), tracking comparisons. -/
def foldBucketsSmallToLarge {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R] :
    List (MvSparsePoly m R) → MvSparsePoly m R → MvSparsePoly m R × ℕ
  | [], acc => (acc, 0)
  | b :: rest, acc =>
      let res := addCoreWithCost m acc.terms b.terms
      let acc' := mkMergedPoly acc b
      let tailRes := foldBucketsSmallToLarge rest acc'
      (tailRes.1, res.2 + tailRes.2)

/-- Small-to-large geobucket conversion returning `(sparsePoly, comparisons)` (§4.4 Route 1,
`main.tex:227`). -/
def Geobucket.toSparsePolyWithCost {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R] {c : ℕ}
    (gb : Geobucket m R c) : MvSparsePoly m R × ℕ :=
  foldBucketsSmallToLarge gb.buckets (MvSparsePoly.zero m R)

/-- Folding a list of buckets small-to-large preserves polynomial semantics. -/
theorem foldBucketsSmallToLarge_toMvPoly {m : MonomialOrder σ} [CommSemiring R]
    [DecidableEq R] (bs : List (MvSparsePoly m R)) (acc : MvSparsePoly m R) :
    (foldBucketsSmallToLarge bs acc).1.toMvPoly =
      acc.toMvPoly + (bs.map MvSparsePoly.toMvPoly).sum := by
  induction bs generalizing acc with
  | nil => simp [foldBucketsSmallToLarge]
  | cons b rest ih =>
      dsimp only [foldBucketsSmallToLarge]
      rw [ih, mkMergedPoly_toMvPoly]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Small-to-large geobucket conversion preserves polynomial semantics (§4.4 Route 1,
`main.tex:227`). -/
theorem Geobucket.toSparsePolyWithCost_toMvPoly {m : MonomialOrder σ} [CommSemiring R]
    [DecidableEq R] {c : ℕ} (gb : Geobucket m R c) :
    gb.toSparsePolyWithCost.1.toMvPoly = gb.toMvPoly := by
  rw [Geobucket.toSparsePolyWithCost, foldBucketsSmallToLarge_toMvPoly,
    MvSparsePoly.toMvPoly_zero, zero_add]
  rfl

private theorem foldBucketsSmallToLarge_cost_nonunderflow {m : MonomialOrder σ} [AddZeroClass R]
    [DecidableEq R] {c : ℕ} (hc : 2 ≤ c) :
    ∀ (bs : List (MvSparsePoly m R)) (k : ℕ) (acc : MvSparsePoly m R),
      (c - 1) * acc.numTerms ≤ c ^ k - 1 →
      (∀ (j : ℕ) (hj : j < bs.length), bs[j].numTerms ≤ c ^ (k + j)) →
      (∀ (j : ℕ) (hj : j < bs.length), 0 < k + j → bs[j].numTerms ≠ 0 →
        c ^ (k + j - 1) < bs[j].numTerms) →
      (c - 1) * (foldBucketsSmallToLarge bs acc).2 ≤
        (2 * c - 1) * (bs.map MvSparsePoly.numTerms).sum := by
  intro bs
  induction bs with
  | nil => intro k acc _ _ _; simp [foldBucketsSmallToLarge]
  | cons b rest ih =>
      intro k acc hacc hcap hnonu
      dsimp only [foldBucketsSmallToLarge]
      obtain ⟨hb_cap, hrest_cap⟩ := cap_inv_tail hcap
      have hacc'_len := mkMergedPoly_length_le acc b
      have hacc'_bound : (c - 1) * (mkMergedPoly acc b).numTerms ≤ c ^ (k + 1) - 1 := by
        have h1 : (c - 1) * b.numTerms ≤ (c - 1) * c ^ k := Nat.mul_le_mul_left (c - 1) hb_cap
        have hpow : (c ^ k - 1) + (c - 1) * c ^ k = c ^ (k + 1) - 1 := by
          have hpos : 1 ≤ c ^ k := Nat.one_le_pow k c (by omega)
          zify [hpos, show 1 ≤ c from by omega,
            show 1 ≤ c ^ (k + 1) from Nat.one_le_pow (k + 1) c (by omega)]
          rw [pow_succ']; ring
        have h3 : (c - 1) * (mkMergedPoly acc b).numTerms ≤
            (c - 1) * acc.numTerms + (c - 1) * b.numTerms := by nlinarith
        omega
      have hrest_nonu : ∀ (j : ℕ) (hj : j < rest.length), 0 < k + 1 + j →
          rest[j].numTerms ≠ 0 → c ^ (k + 1 + j - 1) < rest[j].numTerms := by
        intro j hj hpos hne
        have h := hnonu (j + 1) (by simpa using hj) (by omega) hne
        have hidx : k + (j + 1) - 1 = k + 1 + j - 1 := by omega
        simpa [hidx] using h
      have htail := ih (k + 1) (mkMergedPoly acc b) hacc'_bound hrest_cap hrest_nonu
      have hstep : (c - 1) * (addCoreWithCost m acc.terms b.terms).2 ≤
          (2 * c - 1) * b.numTerms := by
        have hacc_len := MvSparsePoly.numTerms_eq_length acc
        have hb_len := MvSparsePoly.numTerms_eq_length b
        by_cases hb0 : b.numTerms = 0
        · have hnil : b.terms = [] := List.eq_nil_of_length_eq_zero (by omega)
          have h0 : (addCoreWithCost m acc.terms b.terms).2 = 0 := by
            rw [hnil]; cases acc.terms <;> simp [addCoreWithCost]
          simp [h0, hb0]
        · have hcost_le := addCoreWithCost_cost_le m acc.terms b.terms
          cases k with
          | zero =>
              simp only [pow_zero, Nat.sub_self] at hacc
              have hacc0 : acc.numTerms = 0 := by
                have : 1 ≤ c - 1 := by omega
                nlinarith
              have hnil : acc.terms = [] := List.eq_nil_of_length_eq_zero (by omega)
              have h0 : (addCoreWithCost m acc.terms b.terms).2 = 0 := by
                rw [hnil]; simp [addCoreWithCost]
              simp [h0]
          | succ k' =>
              have hlow : c ^ k' < b.numTerms := by
                have h0 := hnonu 0 (Nat.zero_lt_succ _) (by omega) hb0
                rw [List.getElem_cons_zero, add_zero, Nat.add_sub_cancel] at h0
                exact h0
              have hpow : c ^ (k' + 1) = c * c ^ k' := pow_succ' c k'
              have hacc_le : (c - 1) * acc.numTerms ≤ c * b.numTerms := by
                have hcb : c * c ^ k' ≤ c * b.numTerms := Nat.mul_le_mul_left c (le_of_lt hlow)
                omega
              have hres_le :
                  (addCoreWithCost m acc.terms b.terms).2 ≤ acc.numTerms + b.numTerms := by
                omega
              have hmul : (c - 1) * (addCoreWithCost m acc.terms b.terms).2 ≤
                  (c - 1) * acc.numTerms + (c - 1) * b.numTerms := by nlinarith
              have hcomb : c * b.numTerms + (c - 1) * b.numTerms = (2 * c - 1) * b.numTerms := by
                zify [show 1 ≤ c from by omega, show 1 ≤ 2 * c from by omega]; ring
              omega
      simp only [List.map_cons, List.sum_cons]
      have hdist1 : (c - 1) * ((addCoreWithCost m acc.terms b.terms).2 +
          (foldBucketsSmallToLarge rest (mkMergedPoly acc b)).2) =
          (c - 1) * (addCoreWithCost m acc.terms b.terms).2 +
          (c - 1) * (foldBucketsSmallToLarge rest (mkMergedPoly acc b)).2 := Nat.mul_add _ _ _
      have hdist2 : (2 * c - 1) * (b.numTerms + (rest.map MvSparsePoly.numTerms).sum) =
          (2 * c - 1) * b.numTerms + (2 * c - 1) * (rest.map MvSparsePoly.numTerms).sum :=
        Nat.mul_add _ _ _
      omega

/-- Linear small-to-large conversion bound for non-underflowing geobuckets (`c ≥ 2`): if every
nonempty bucket `k ≥ 1` satisfies `c ^ (k - 1) < #g^{(k)}`, then converting `gb` to a sparse
list costs at most `((2 c - 1) / (c - 1)) * gb.totalTerms` comparisons (`O(#g)`, §4.4 Route 1,
`main.tex:227`). -/
theorem Geobucket.toSparsePolyWithCost_linear_cost {m : MonomialOrder σ} [AddZeroClass R]
    [DecidableEq R] {c : ℕ} (gb : Geobucket m R c)
    (hnonu : ∀ (k : ℕ) (hk : k < gb.buckets.length), 0 < k → gb.buckets[k].numTerms ≠ 0 →
      c ^ (k - 1) < gb.buckets[k].numTerms) :
    (c - 1) * gb.toSparsePolyWithCost.2 ≤ (2 * c - 1) * gb.totalTerms := by
  apply foldBucketsSmallToLarge_cost_nonunderflow gb.base_ge gb.buckets 0 (MvSparsePoly.zero m R)
  · simp
  · intro j hj; simpa using gb.cap_inv j hj
  · intro j hj hpos hne; simpa using hnonu j hj (by omega) hne

end Geobuckets

section DecreasingOrderReading

variable {σ R : Type*}

/-- Naive term-by-term reading: starting from `0`, adds each incoming term `(d, c)` into the
accumulator using `addCoreWithCost` (§4.1, `main.tex:205`). -/
def readNaiveAux (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R] :
    List ((σ →₀ ℕ) × R) → MvSparsePoly m R → MvSparsePoly m R × ℕ
  | [], acc => (acc, 0)
  | (d, c) :: ts, acc =>
      let singlePoly := MvSparsePoly.single m d c
      let res := addCoreWithCost m acc.terms singlePoly.terms
      let acc' := mkMergedPoly acc singlePoly
      let tailRes := readNaiveAux m ts acc'
      (tailRes.1, res.2 + tailRes.2)

/-- Naive term-by-term reader (`read a term; add it to the polynomial`, §4.1, `main.tex:205`). -/
def readNaiveWithCost (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (ts : List ((σ →₀ ℕ) × R)) : MvSparsePoly m R × ℕ :=
  readNaiveAux m ts (MvSparsePoly.zero m R)

private theorem addCoreWithCost_append_smaller (m : MonomialOrder σ) [AddZeroClass R]
    [DecidableEq R] (d : σ →₀ ℕ) (c : R) :
    ∀ (acc : List ((σ →₀ ℕ) × R)),
      (∀ t ∈ acc, m.toSyn d < m.toSyn t.1) →
      addCoreWithCost m acc [(d, c)] = (acc ++ [(d, c)], acc.length) := by
  intro acc
  induction acc with
  | nil => intro _; simp [addCoreWithCost]
  | cons x xs ih =>
      intro hlt
      rcases x with ⟨i, a⟩
      have hi : m.toSyn d < m.toSyn i := hlt (i, a) (by simp)
      have hnlt : ¬ m.toSyn i < m.toSyn d := not_lt_of_gt hi
      simp only [addCoreWithCost, hnlt, hi, ↓reduceIte,
        ih (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)), List.cons_append, List.length_cons]

private theorem readNaiveAux_toMvPoly (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (ts : List ((σ →₀ ℕ) × R)) (acc : MvSparsePoly m R) :
    (readNaiveAux m ts acc).1.toMvPoly = acc.toMvPoly + listToMvPoly ts := by
  induction ts generalizing acc with
  | nil => simp [readNaiveAux]
  | cons t ts ih =>
      rcases t with ⟨d, c⟩
      dsimp only [readNaiveAux]
      rw [ih, mkMergedPoly_toMvPoly, MvSparsePoly.toMvPoly_single, listToMvPoly_cons]
      ring

private theorem readNaiveAux_decreasing_exact (m : MonomialOrder σ) [AddZeroClass R]
    [DecidableEq R] :
    ∀ (ts : List ((σ →₀ ℕ) × R)) (acc : MvSparsePoly m R),
      StrictDesc m ts → AllNonzero ts →
      (∀ t ∈ ts, ∀ u ∈ acc.terms, m.toSyn t.1 < m.toSyn u.1) →
      (readNaiveAux m ts acc).1.terms = acc.terms ++ ts ∧
      2 * (readNaiveAux m ts acc).2 =
        ts.length * (2 * acc.terms.length + ts.length - 1) := by
  intro ts
  induction ts with
  | nil => intro acc _ _ _; simp [readNaiveAux]
  | cons t ts ih =>
      intro acc hsd hnz hdom
      rcases t with ⟨d, c⟩
      have hc : c ≠ 0 := (allNonzero_iff _).mp hnz (d, c) (by simp)
      rw [strictDesc_cons_iff] at hsd
      have hsingle : (MvSparsePoly.single m d c).terms = [(d, c)] :=
        MvSparsePoly.terms_single_of_ne m d hc
      have hstep := addCoreWithCost_append_smaller m d c acc.terms
        (fun u hu ↦ hdom (d, c) (by simp) u hu)
      dsimp only [readNaiveAux]
      have hacc'_terms : (mkMergedPoly acc (MvSparsePoly.single m d c)).terms =
          acc.terms ++ [(d, c)] := by
        change (addCoreWithCost m acc.terms (MvSparsePoly.single m d c).terms).1 = _
        rw [hsingle, hstep]
      have hstep_cost : (addCoreWithCost m acc.terms (MvSparsePoly.single m d c).terms).2 =
          acc.terms.length := by
        rw [hsingle, hstep]
      have hdom' : ∀ t' ∈ ts, ∀ u ∈ (mkMergedPoly acc (MvSparsePoly.single m d c)).terms,
          m.toSyn t'.1 < m.toSyn u.1 := by
        intro t' ht' u hu
        rw [hacc'_terms] at hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hdom t' (List.mem_cons_of_mem _ ht') u hu
        · exact hsd.1 t' ht'
      have hnz' : AllNonzero ts := (allNonzero_cons_iff (d, c) ts).mp hnz |>.2
      obtain ⟨hterms_tail, hcost_tail⟩ :=
        ih (mkMergedPoly acc (MvSparsePoly.single m d c)) hsd.2 hnz' hdom'
      refine ⟨?_, ?_⟩
      · rw [hterms_tail, hacc'_terms, List.append_assoc]
        rfl
      · have hlen' : (mkMergedPoly acc (MvSparsePoly.single m d c)).terms.length =
            acc.terms.length + 1 := by
          rw [hacc'_terms, List.length_append, List.length_singleton]
        rw [hlen'] at hcost_tail
        rw [hstep_cost, Nat.mul_add, hcost_tail, List.length_cons]
        cases hlen : ts.length with
        | zero => simp
        | succ k =>
            have h1 : 2 * (acc.terms.length + 1) + (k + 1) - 1 =
                2 * acc.terms.length + k + 2 := by omega
            have h2 : 2 * acc.terms.length + (k + 1 + 1) - 1 =
                2 * acc.terms.length + k + 1 := by omega
            rw [h1, h2]
            ring

/-- **Section 4.1 Quadratic Naive Reading Bound (`main.tex:205`)**: reading `n` nonzero terms
in strictly decreasing monomial order one-by-one via `addCore` produces the exact polynomial
and performs **exactly** `n (n - 1) / 2` monomial comparisons (`Θ(n^2)`). -/
theorem readNaiveWithCost_decreasing_exact (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (ts : List ((σ →₀ ℕ) × R)) (hsd : StrictDesc m ts) (hnz : AllNonzero ts) :
    (readNaiveWithCost m ts).1.toMvPoly = listToMvPoly ts ∧
    (readNaiveWithCost m ts).2 = ts.length * (ts.length - 1) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [readNaiveWithCost, readNaiveAux_toMvPoly, MvSparsePoly.toMvPoly_zero, zero_add]
  · have h := (readNaiveAux_decreasing_exact m ts (MvSparsePoly.zero m R) hsd hnz
      (fun _ _ _ hu ↦ by rw [MvSparsePoly.terms_zero] at hu; exact nomatch hu)).2
    rw [MvSparsePoly.terms_zero, List.length_nil, mul_zero, zero_add] at h
    change (readNaiveAux m ts (MvSparsePoly.zero m R)).2 = _
    omega

/-- Geobucket term-by-term reading: inserts each term `(d, c)` into bucket `0` of a geobucket
with base `c ≥ 2` (§4.1, `main.tex:205`). -/
def readGeobucketAux (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R] {c : ℕ} :
    List ((σ →₀ ℕ) × R) → Geobucket m R c → Geobucket m R c × ℕ
  | [], gb => (gb, 0)
  | (d, a) :: ts, gb =>
      let sp := MvSparsePoly.single m d a
      let step := gb.addAtZeroWithCost sp (MvSparsePoly.numTerms_single_le m d a)
      let tail := readGeobucketAux m ts step.1
      (tail.1, step.2 + tail.2)

/-- Geobucket term-by-term reader (`main.tex:205`). -/
def readGeobucketWithCost (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (c : ℕ) (hc : 2 ≤ c) (ts : List ((σ →₀ ℕ) × R)) : Geobucket m R c × ℕ :=
  readGeobucketAux m ts (Geobucket.empty m R c hc)

private theorem readGeobucketAux_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {c K : ℕ} :
    ∀ (ts : List ((σ →₀ ℕ) × R)) (gb : Geobucket m R c),
      gb.totalTerms + ts.length ≤ c ^ K →
      let out := readGeobucketAux m ts gb
      out.1.toMvPoly = gb.toMvPoly + listToMvPoly ts ∧
      out.2 + geobucketPotential K c 0 out.1.buckets ≤
        geobucketPotential K c 0 gb.buckets + (c + 1) * (K + 2) * ts.length := by
  intro ts
  induction ts with
  | nil =>
      intro gb _
      simp [readGeobucketAux]
  | cons t ts ih =>
      intro gb htot
      rcases t with ⟨d, a⟩
      let sp := MvSparsePoly.single m d a
      have hsp : sp.numTerms ≤ 1 := MvSparsePoly.numTerms_single_le m d a
      have hspec1 := insertAtLevelWithCost_spec gb.base_ge gb.buckets 0 sp
        (fun j hj ↦ by simpa using gb.cap_inv j hj) (by simpa using hsp)
      have hamort1 := insertAtLevelWithCost_amortized gb.base_ge gb.buckets 0 sp
        (Nat.zero_le K)
        (fun j hj ↦ by simpa using gb.cap_inv j hj)
        (by simpa using hsp) (Or.inl rfl)
        (by
          simp only [List.length_cons] at htot
          change gb.totalTerms + sp.numTerms ≤ c ^ K
          omega)
      let step := gb.addAtZeroWithCost sp hsp
      have htot' : step.1.totalTerms + ts.length ≤ c ^ K := by
        have hlen1 : step.1.totalTerms ≤ gb.totalTerms + sp.numTerms := hspec1.2.2
        simp only [List.length_cons] at htot
        omega
      obtain ⟨hto_tail, hcost_tail⟩ := ih step.1 htot'
      dsimp only [readGeobucketAux]
      refine ⟨?_, ?_⟩
      · rw [hto_tail]
        have hto1 : step.1.toMvPoly = gb.toMvPoly + MvPolynomial.monomial d a := by
          change ((insertAtLevelWithCost c 0 gb.buckets sp).1.map MvSparsePoly.toMvPoly).sum = _
          rw [hspec1.2.1]
          simp [Geobucket.toMvPoly, sp]
        rw [hto1, listToMvPoly_cons]
        ring
      · have hcred1 : (c + 1) * (K + 2 - 0) * sp.numTerms ≤ (c + 1) * (K + 2) := by
          simp only [Nat.sub_zero]
          simpa [mul_one] using Nat.mul_le_mul_left ((c + 1) * (K + 2)) hsp
        have hstep_amort : step.2 + geobucketPotential K c 0 step.1.buckets ≤
            geobucketPotential K c 0 gb.buckets + (c + 1) * (K + 2) := by
          change (insertAtLevelWithCost c 0 gb.buckets sp).2 +
            geobucketPotential K c 0 (insertAtLevelWithCost c 0 gb.buckets sp).1 ≤ _
          omega
        simp only [List.length_cons]
        have hmul : (c + 1) * (K + 2) * (ts.length + 1) =
            (c + 1) * (K + 2) * ts.length + (c + 1) * (K + 2) := by ring
        change step.2 + (readGeobucketAux m ts step.1).2 +
            geobucketPotential K c 0 (readGeobucketAux m ts step.1).1.buckets ≤ _
        omega

/-- **Section 4.1 `O(n log n)` Geobucket Reading Bound (`main.tex:205`)**: reading any `n`
terms (even in decreasing order) one-by-one into a geobucket with base `c ≥ 2` preserves
semantics and performs at most `(c + 1) * n * (Nat.log c n + 3)` monomial comparisons. -/
theorem readGeobucketWithCost_bound (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (c : ℕ) (hc : 2 ≤ c) (ts : List ((σ →₀ ℕ) × R)) :
    (readGeobucketWithCost m c hc ts).1.toMvPoly = listToMvPoly ts ∧
    (readGeobucketWithCost m c hc ts).2 ≤ (c + 1) * ts.length * (Nat.log c ts.length + 3) := by
  let K := Nat.log c ts.length + 1
  have htot : (Geobucket.empty m R c hc).totalTerms + ts.length ≤ c ^ K := by
    have hz : (Geobucket.empty m R c hc).totalTerms = 0 := rfl
    rw [hz, zero_add]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) ts.length)
  obtain ⟨hto, hamort⟩ := readGeobucketAux_spec m (K := K) ts (Geobucket.empty m R c hc) htot
  refine ⟨?_, ?_⟩
  · rw [readGeobucketWithCost, hto]
    simp [Geobucket.empty, Geobucket.toMvPoly]
  · have hpot0 : geobucketPotential K c 0 (Geobucket.empty m R c hc).buckets = 0 := rfl
    rw [hpot0, zero_add] at hamort
    have hmul : (c + 1) * (K + 2) * ts.length =
        (c + 1) * ts.length * (Nat.log c ts.length + 3) := by
      dsimp only [K]; ring
    change (readGeobucketAux m ts (Geobucket.empty m R c hc)).2 ≤ _
    omega

/-- Order-aware ("intelligent") reader for a term list expected in strictly decreasing
monomial order: checks adjacent pairs directly in a single pass, counting exact monomial
comparisons (§4.1, `main.tex:205`). -/
def checkStrictDescWithCost (m : MonomialOrder σ) :
    List ((σ →₀ ℕ) × R) → Bool × ℕ
  | [] => (true, 0)
  | [_] => (true, 0)
  | (d₁, _) :: t₂ :: rest =>
      let tailRes := checkStrictDescWithCost m (t₂ :: rest)
      (decide (m.toSyn t₂.1 < m.toSyn d₁) && tailRes.1, tailRes.2 + 1)

private theorem checkStrictDescWithCost_spec (m : MonomialOrder σ) :
    ∀ (ts : List ((σ →₀ ℕ) × R)),
      (checkStrictDescWithCost m ts).2 = ts.length - 1 ∧
      ((checkStrictDescWithCost m ts).1 = true ↔ StrictDesc m ts) := by
  intro ts
  induction ts with
  | nil => simp [checkStrictDescWithCost]
  | cons t₁ rest ih =>
      cases rest with
      | nil => simp [checkStrictDescWithCost]
      | cons t₂ rest' =>
          obtain ⟨hlen, hiff⟩ := ih
          dsimp only [checkStrictDescWithCost]
          refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, hiff, strictDesc_cons_iff m t₁ (t₂ :: rest')]
          constructor
          · rintro ⟨hlt, hpw⟩
            refine ⟨?_, hpw⟩
            intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact hlt
            · rw [strictDesc_cons_iff] at hpw
              exact lt_trans (hpw.1 u hu) hlt
          · rintro ⟨hall, hpw⟩
            exact ⟨hall t₂ (by simp), hpw⟩

/-- Order-aware decreasing-order reader constructing `MvSparsePoly m R` directly when the
input stream is strictly decreasing and nonzero, with exact comparison count
(§4.1, `main.tex:205`). -/
def readDecreasingWithCost (m : MonomialOrder σ) [Zero R] [DecidableEq R]
    (ts : List ((σ →₀ ℕ) × R)) : Option (MvSparsePoly m R) × ℕ :=
  let chk := checkStrictDescWithCost m ts
  if hsd : chk.1 = true then
    if hnz : ∀ t ∈ ts, t.2 ≠ 0 then
      (some ⟨ts, (checkStrictDescWithCost_spec m ts).2.mp hsd, (allNonzero_iff ts).mpr hnz⟩, chk.2)
    else
      (none, chk.2)
  else
    (none, chk.2)

/-- **Section 4.1 Linear Order-Aware Reading Bound (`main.tex:205`)**: on any strictly
decreasing nonzero stream of `n` terms, `readDecreasingWithCost` constructs the exact
canonical `MvSparsePoly m R` (agreeing with `readNaiveWithCost`) in **exactly** `n - 1`
monomial comparisons (`O(n)`). -/
theorem readDecreasingWithCost_exact (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (ts : List ((σ →₀ ℕ) × R)) (hsd : StrictDesc m ts) (hnz : AllNonzero ts) :
    ∃ p : MvSparsePoly m R,
      readDecreasingWithCost m ts = (some p, ts.length - 1) ∧
      p.toMvPoly = listToMvPoly ts ∧
      p = (readNaiveWithCost m ts).1 := by
  have hspec := checkStrictDescWithCost_spec m ts
  have htrue : (checkStrictDescWithCost m ts).1 = true := hspec.2.mpr hsd
  have hnz' : ∀ t ∈ ts, t.2 ≠ 0 := (allNonzero_iff ts).mp hnz
  refine ⟨⟨ts, hsd, hnz⟩, ?_, MvSparsePoly.toMvPoly_eq_listToMvPoly _, ?_⟩
  · simp only [readDecreasingWithCost, htrue, ↓reduceDIte, hspec.1]
    split_ifs
    rfl
  · apply MvSparsePoly.toMvPoly_injective
    rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
    exact (readNaiveWithCost_decreasing_exact m ts hsd hnz).1.symm

end DecreasingOrderReading

end Papers.arxiv_2408_04564
