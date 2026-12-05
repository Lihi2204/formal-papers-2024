module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Bates, Zhanar Berikkyzy, Nick Chiem,
   Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou, "Bounds for
   Rainbow-uncommon Graphs", arXiv:2403.04055v1, https://arxiv.org/abs/2403.04055v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04055.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Edge-Colorings of Complete Graphs (arXiv:2403.04055)

This file formalizes the parallel $r$-coloring construction and non-rainbow clique bounds from
Section 2 of Bates et al., *Bounds for Rainbow-uncommon Graphs* (`arXiv:2403.04055`), proved
under standard Lean axioms:

* The predicate `IsParallelColoring` requiring a surjective proper $r$-edge-coloring of $K_r$,
  together with the matching bound `IsParallelColoring.card_colorClass_le` ($\le \lfloor r/2
  \rfloor$ edges per color class).
* The explicit odd/even construction `parallelColoring` for all $r \ge 3$, together with its
  endpoint-sum characterization `parallelColoring_get_eq_iff`, the exact odd/even formulas
  `parallelColoring_odd_formula`, `parallelColoring_even_formula_low`, and
  `parallelColoring_even_formula_high`, and `parallelColoring_isParallelColoring`.
* Exact triangle rainbow count `parallelColoring_rainbowCopyCount_completeThree` ($\binom{r}{3}$).
* Upper bounds on non-rainbow $K_4$ and $K_t$ copies (`lemma_num_K4s`, `lemma_num_Kts`) and the
  resulting real-valued lower bound on rainbow $K_t$ copies
  (`parallel_rainbowCopyCount_lower_bound`).
* The parity counterexample `rainbowCopyCount_completeFive_parallelTen_eq_zero`, showing that the
  parallel $10$-coloring of $K_{10}$ contains no rainbow $K_5$.
-/

namespace Papers.arxiv_2403_04055

open SimpleGraph Finset

public section

/-! ### Parallel `r`-Coloring Predicate and Matching Bound -/

/-- A parallel `r`-coloring of `K_r` is a surjective proper `r`-edge-coloring: every color in
`Fin r` is used and each color class forms a matching (no two incident edges share a color). -/
def IsParallelColoring (r : ℕ) (c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)) : Prop :=
  Function.Surjective (fun e => c e) ∧
    ∀ x y z : Fin r, (hxy : x ≠ y) → (hxz : x ≠ z) → c.get x y hxy = c.get x z hxz → y = z

lemma isParallelColoring_def (r : ℕ) (c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)) :
    IsParallelColoring r c =
      (Function.Surjective (fun e => c e) ∧
        ∀ x y z : Fin r, (hxy : x ≠ y) → (hxz : x ≠ z) →
          c.get x y hxy = c.get x z hxz → y = z) := by
  unfold IsParallelColoring; rfl

@[simp]
lemma isParallelColoring_iff (r : ℕ) (c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)) :
    IsParallelColoring r c ↔
      Function.Surjective (fun e => c e) ∧
        ∀ x y z : Fin r, (hxy : x ≠ y) → (hxz : x ≠ z) →
          c.get x y hxy = c.get x z hxz → y = z := by
  unfold IsParallelColoring; rfl

private lemma IsParallelColoring.disjoint_endpoints {r : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)} (hc : IsParallelColoring r c)
    {e₁ e₂ : (⊤ : SimpleGraph (Fin r)).edgeSet} (hne : e₁ ≠ e₂) (heq : c e₁ = c e₂) :
    Disjoint e₁.1.toFinset e₂.1.toFinset := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Sym2.mem_toFinset] at hv₁ hv₂
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hv₁
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hv₂
  have hvy : v ≠ y := by
    have hmem : s(v, y) ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := hy ▸ e₁.2
    simpa [SimpleGraph.mem_edgeSet] using hmem
  have hvz : v ≠ z := by
    have hmem : s(v, z) ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := hz ▸ e₂.2
    simpa [SimpleGraph.mem_edgeSet] using hmem
  have hget : c.get v y hvy = c.get v z hvz := by
    rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
    have h1 : (⟨s(v, y), hvy⟩ : (⊤ : SimpleGraph (Fin r)).edgeSet) = e₁ := Subtype.ext hy.symm
    have h2 : (⟨s(v, z), hvz⟩ : (⊤ : SimpleGraph (Fin r)).edgeSet) = e₂ := Subtype.ext hz.symm
    rw [h1, h2, heq]
  have hyz : y = z := (isParallelColoring_iff r c).1 hc |>.2 v y z hvy hvz hget
  apply hne
  exact Subtype.ext (by rw [hy, hz, hyz])

private lemma card_edge_toFinset {r : ℕ} (e : (⊤ : SimpleGraph (Fin r)).edgeSet) :
    e.1.toFinset.card = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using hs
    simpa [Sym2.toFinset_mk_eq] using Finset.card_pair huv

/-- In a parallel `r`-coloring of `K_r`, each color class is a matching and therefore contains at
most `r / 2` edges. -/
lemma IsParallelColoring.card_colorClass_le {r : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)} (hc : IsParallelColoring r c) (k : Fin r)
    [DecidablePred fun e : (⊤ : SimpleGraph (Fin r)).edgeSet => c e = k] :
    (Finset.univ.filter (fun e : (⊤ : SimpleGraph (Fin r)).edgeSet => c e = k)).card ≤ r / 2 := by
  let E : Finset (⊤ : SimpleGraph (Fin r)).edgeSet :=
    Finset.univ.filter (fun e : (⊤ : SimpleGraph (Fin r)).edgeSet => c e = k)
  have hdisj : Set.PairwiseDisjoint (E : Set (⊤ : SimpleGraph (Fin r)).edgeSet)
      (fun e => e.1.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact hc.disjoint_endpoints hne (he₁.trans he₂.symm)
  have hcard : (E.biUnion (fun e => e.1.toFinset)).card = 2 * E.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ e ∈ E, e.1.toFinset.card
        = ∑ _e ∈ E, 2 := Finset.sum_congr rfl fun e _ => card_edge_toFinset e
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (E.biUnion (fun e => e.1.toFinset)).card ≤ r := by
    calc (E.biUnion (fun e => e.1.toFinset)).card
        ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by rw [Finset.card_univ, Fintype.card_fin]
  change E.card ≤ r / 2
  omega

/-! ### Explicit Parallel `r`-Coloring Construction -/

/-- Inverse color-to-sum map on `Fin r`: maps a 0-based color index `j` (representing color
`k = j + 1`) to the common endpoint sum `(u + v) % r` of edges in color class `k`. -/
private def parallelColorSum (r : ℕ) (hr : 3 ≤ r) (j : Fin r) : Fin r :=
  if r % 2 = 1 then
    ⟨(2 * (j.val + 1)) % r, Nat.mod_lt _ (by omega)⟩
  else if j.val < r / 2 then
    ⟨(2 * (j.val + 1)) % r, Nat.mod_lt _ (by omega)⟩
  else
    ⟨(2 * (j.val + 1) + 1) % r, Nat.mod_lt _ (by omega)⟩

/-- Forward sum-to-color map on `Fin r`: maps an endpoint sum `s = (u + v) % r` to its 0-based
color index `k - 1` matching the odd/even parallel `r`-coloring formulas. -/
private def parallelSumColor (r : ℕ) (hr : 3 ≤ r) (s : Fin r) : Fin r :=
  if r % 2 = 1 then
    if s.val = 0 then ⟨r - 1, by omega⟩
    else if s.val % 2 = 0 then ⟨s.val / 2 - 1, by omega⟩
    else ⟨(s.val + r) / 2 - 1, by omega⟩
  else
    if s.val % 2 = 0 then
      if s.val = 0 then ⟨r / 2 - 1, by omega⟩
      else ⟨s.val / 2 - 1, by omega⟩
    else
      if s.val = 1 then ⟨r - 1, by omega⟩
      else ⟨r / 2 + (s.val - 1) / 2 - 1, by omega⟩

private lemma parallelColorSum_parallelSumColor (r : ℕ) (hr : 3 ≤ r) (s : Fin r) :
    parallelColorSum r hr (parallelSumColor r hr s) = s := by
  ext
  unfold parallelColorSum parallelSumColor
  have hs : s.val < r := s.isLt
  by_cases hodd : r % 2 = 1
  · simp only [hodd, ↓reduceIte]
    by_cases hs0 : s.val = 0
    · simp only [hs0, ↓reduceIte]
      have h1 : 2 * (r - 1 + 1) = 2 * r := by omega
      rw [h1]
      exact Nat.mul_mod_left 2 r
    · by_cases hse : s.val % 2 = 0
      · simp only [hs0, hse, ↓reduceIte]
        have h1 : 2 * (s.val / 2 - 1 + 1) = s.val := by omega
        rw [h1]
        exact Nat.mod_eq_of_lt hs
      · simp only [hs0, hse, ↓reduceIte]
        have h1 : 2 * ((s.val + r) / 2 - 1 + 1) = s.val + r := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hs
  · have heven : r % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte]
    by_cases hse : s.val % 2 = 0
    · simp only [hse, ↓reduceIte]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
        have hlt : r / 2 - 1 < r / 2 := by omega
        simp only [hlt, ↓reduceIte]
        have h1 : 2 * (r / 2 - 1 + 1) = r := by omega
        rw [h1, Nat.mod_self]
      · simp only [hs0, ↓reduceIte]
        have hlt : s.val / 2 - 1 < r / 2 := by omega
        simp only [hlt, ↓reduceIte]
        have h1 : 2 * (s.val / 2 - 1 + 1) = s.val := by omega
        rw [h1]
        exact Nat.mod_eq_of_lt hs
    · simp only [hse, ↓reduceIte]
      by_cases hs1 : s.val = 1
      · simp only [hs1, ↓reduceIte]
        have hge : ¬ (r - 1 < r / 2) := by omega
        simp only [hge, ↓reduceIte]
        have h1 : 2 * (r - 1 + 1) + 1 = 1 + 2 * r := by omega
        rw [h1, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [hs1, ↓reduceIte]
        have hge : ¬ (r / 2 + (s.val - 1) / 2 - 1 < r / 2) := by omega
        simp only [hge, ↓reduceIte]
        have h1 : 2 * (r / 2 + (s.val - 1) / 2 - 1 + 1) + 1 = s.val + r := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hs

private lemma parallelSumColor_parallelColorSum (r : ℕ) (hr : 3 ≤ r) (j : Fin r) :
    parallelSumColor r hr (parallelColorSum r hr j) = j := by
  have hinj : Function.Injective (parallelSumColor r hr) :=
    Function.LeftInverse.injective (parallelColorSum_parallelSumColor r hr)
  have hbij : Function.Bijective (parallelSumColor r hr) :=
    (Finite.injective_iff_bijective).1 hinj
  obtain ⟨s, hs⟩ := hbij.2 j
  rw [← hs, parallelColorSum_parallelSumColor]

/-- Explicit parallel `r`-coloring of `K_r` for every `r ≥ 3`, assigning each edge `{u, v}` a
color determined bijectively by `(u + v) % r` in accordance with the odd and even residue-class
formulas. -/
def parallelColoring (r : ℕ) (hr : 3 ≤ r) : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ => parallelSumColor r hr ⟨(u.val + v.val) % r, Nat.mod_lt _ (by omega)⟩)
    (fun u v _ => by simp only [add_comm])

private lemma parallelColoring_get (r : ℕ) (hr : 3 ≤ r) (u v : Fin r) (huv : u ≠ v) :
    (parallelColoring r hr).get u v huv =
      parallelSumColor r hr ⟨(u.val + v.val) % r, Nat.mod_lt _ (by omega)⟩ := by
  unfold parallelColoring
  exact SimpleGraph.EdgeLabeling.get_mk _ _ u v huv

/-- Two edges in `parallelColoring r hr` receive the same color if and only if their endpoint sums
are congruent modulo `r`. -/
lemma parallelColoring_get_eq_iff (r : ℕ) (hr : 3 ≤ r) (u v u' v' : Fin r)
    (huv : u ≠ v) (huv' : u' ≠ v') :
    (parallelColoring r hr).get u v huv = (parallelColoring r hr).get u' v' huv' ↔
      (u.val + v.val) % r = (u'.val + v'.val) % r := by
  rw [parallelColoring_get, parallelColoring_get]
  constructor
  · intro h
    have hinj : Function.Injective (parallelSumColor r hr) :=
      Function.LeftInverse.injective (parallelColorSum_parallelSumColor r hr)
    exact congrArg Fin.val (hinj h)
  · intro h
    congr 1
    exact Fin.ext h

private lemma eq_of_add_mod_eq {r a b c : ℕ} (hb : b < r) (hc : c < r)
    (h : (a + b) % r = (a + c) % r) : b = c := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have ha : a % r < r := Nat.mod_lt a hr
  have h' : (a % r + b) % r = (a % r + c) % r := by
    calc (a % r + b) % r
        = (a % r + b % r) % r := by rw [Nat.mod_eq_of_lt hb]
      _ = (a + b) % r := (Nat.add_mod a b r).symm
      _ = (a + c) % r := h
      _ = (a % r + c % r) % r := Nat.add_mod a c r
      _ = (a % r + c) % r := by rw [Nat.mod_eq_of_lt hc]
  have hred : ∀ x : ℕ, x < r →
      (a % r + x) % r = if a % r + x < r then a % r + x else a % r + x - r := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hred b hb, hred c hc] at h'
  split_ifs at h' <;> omega

/-- Exact formula for `parallelColoring` when `r` is odd: for `1 ≤ k ≤ r` and
`1 ≤ i ≤ (r - 1) / 2`, the vertices `(k + i) mod r` and `(k - i) mod r` are distinct and the edge
between them receives color `k` (0-based index `k - 1`). -/
lemma parallelColoring_odd_formula {r : ℕ} (hr : 3 ≤ r) (hodd : r % 2 = 1)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ (r - 1) / 2) :
    let u : Fin r := ⟨(k + i) % r, Nat.mod_lt _ (by omega)⟩
    let v : Fin r := ⟨(k + r - i) % r, Nat.mod_lt _ (by omega)⟩
    ∃ huv : u ≠ v, (parallelColoring r hr).get u v huv = ⟨k - 1, by omega⟩ := by
  intro u v
  have huv : u ≠ v := by
    intro hEq
    have hval : (k + i) % r = (k + r - i) % r := congrArg Fin.val hEq
    have hadd : (k + 2 * i) % r = (k + 0) % r := by
      have h1 : (k + i + i) % r = (k + r - i + i) % r := by
        rw [Nat.add_mod, hval, ← Nat.add_mod]
      have h2 : k + i + i = k + 2 * i := by omega
      have h3 : k + r - i + i = k + r := by omega
      rw [h2, h3, Nat.add_mod_right] at h1
      simpa using h1
    have h2i : 2 * i = 0 := eq_of_add_mod_eq (by omega) (by omega) hadd
    omega
  refine ⟨huv, ?_⟩
  rw [parallelColoring_get]
  have hsum : (u.val + v.val) % r = (2 * k) % r := by
    dsimp only [u, v]
    rw [← Nat.add_mod]
    have h1 : k + i + (k + r - i) = 2 * k + r := by omega
    rw [h1, Nat.add_mod_right]
  have hj : parallelColorSum r hr ⟨k - 1, by omega⟩ =
      ⟨(u.val + v.val) % r, Nat.mod_lt _ (by omega)⟩ := by
    ext
    unfold parallelColorSum
    simp only [hodd, ↓reduceIte]
    have hk : k - 1 + 1 = k := by omega
    rw [hk, hsum]
  rw [← hj, parallelSumColor_parallelColorSum]

/-- Exact formula for the first half of color classes in `parallelColoring` when `r` is even: for
`1 ≤ k ≤ r / 2` and `1 ≤ i ≤ r / 2 - 1`, the vertices `(k + i) mod r` and `(k - i) mod r` are
distinct and the edge between them receives color `k` (0-based index `k - 1`). -/
lemma parallelColoring_even_formula_low {r : ℕ} (hr : 3 ≤ r) (heven : r % 2 = 0)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r / 2) (hi1 : 1 ≤ i) (hir : i ≤ r / 2 - 1) :
    let u : Fin r := ⟨(k + i) % r, Nat.mod_lt _ (by omega)⟩
    let v : Fin r := ⟨(k + r - i) % r, Nat.mod_lt _ (by omega)⟩
    ∃ huv : u ≠ v, (parallelColoring r hr).get u v huv = ⟨k - 1, by omega⟩ := by
  intro u v
  have huv : u ≠ v := by
    intro hEq
    have hval : (k + i) % r = (k + r - i) % r := congrArg Fin.val hEq
    have hadd : (k + 2 * i) % r = (k + 0) % r := by
      have h1 : (k + i + i) % r = (k + r - i + i) % r := by
        rw [Nat.add_mod, hval, ← Nat.add_mod]
      have h2 : k + i + i = k + 2 * i := by omega
      have h3 : k + r - i + i = k + r := by omega
      rw [h2, h3, Nat.add_mod_right] at h1
      simpa using h1
    have h2i : 2 * i = 0 := eq_of_add_mod_eq (by omega) (by omega) hadd
    omega
  refine ⟨huv, ?_⟩
  rw [parallelColoring_get]
  have hsum : (u.val + v.val) % r = (2 * k) % r := by
    dsimp only [u, v]
    rw [← Nat.add_mod]
    have h1 : k + i + (k + r - i) = 2 * k + r := by omega
    rw [h1, Nat.add_mod_right]
  have hj : parallelColorSum r hr ⟨k - 1, by omega⟩ =
      ⟨(u.val + v.val) % r, Nat.mod_lt _ (by omega)⟩ := by
    ext
    unfold parallelColorSum
    have hnotodd : r % 2 ≠ 1 := by omega
    have hlt : k - 1 < r / 2 := by omega
    simp only [hnotodd, hlt, ↓reduceIte]
    have hk : k - 1 + 1 = k := by omega
    rw [hk, hsum]
  rw [← hj, parallelSumColor_parallelColorSum]

/-- Exact formula for the second half of color classes in `parallelColoring` when `r` is even: for
`r / 2 + 1 ≤ k ≤ r` and `1 ≤ i ≤ r / 2`, the vertices `(k + i) mod r` and `(k - i + 1) mod r` are
distinct and the edge between them receives color `k` (0-based index `k - 1`). -/
lemma parallelColoring_even_formula_high {r : ℕ} (hr : 3 ≤ r) (heven : r % 2 = 0)
    {k i : ℕ} (hk1 : r / 2 + 1 ≤ k) (hkr : k ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r / 2) :
    let u : Fin r := ⟨(k + i) % r, Nat.mod_lt _ (by omega)⟩
    let v : Fin r := ⟨(k + r + 1 - i) % r, Nat.mod_lt _ (by omega)⟩
    ∃ huv : u ≠ v, (parallelColoring r hr).get u v huv = ⟨k - 1, by omega⟩ := by
  intro u v
  have huv : u ≠ v := by
    intro hEq
    have hval : (k + i) % r = (k + r + 1 - i) % r := congrArg Fin.val hEq
    have hmod2 : (k + i) % 2 = (k + r + 1 - i) % 2 := by
      have h1 : ((k + i) % r) % 2 = (k + i) % 2 := Nat.mod_mod_of_dvd _ (by omega)
      have h2 : ((k + r + 1 - i) % r) % 2 = (k + r + 1 - i) % 2 :=
        Nat.mod_mod_of_dvd _ (by omega)
      rw [← h1, hval, h2]
    omega
  refine ⟨huv, ?_⟩
  rw [parallelColoring_get]
  have hsum : (u.val + v.val) % r = (2 * k + 1) % r := by
    dsimp only [u, v]
    rw [← Nat.add_mod]
    have h1 : k + i + (k + r + 1 - i) = 2 * k + 1 + r := by omega
    rw [h1, Nat.add_mod_right]
  have hj : parallelColorSum r hr ⟨k - 1, by omega⟩ =
      ⟨(u.val + v.val) % r, Nat.mod_lt _ (by omega)⟩ := by
    ext
    unfold parallelColorSum
    have hnotodd : r % 2 ≠ 1 := by omega
    have hge : ¬ (k - 1 < r / 2) := by omega
    simp only [hnotodd, hge, ↓reduceIte]
    have hk : k - 1 + 1 = k := by omega
    rw [hk, hsum]
  rw [← hj, parallelSumColor_parallelColorSum]

/-- For every `r ≥ 3`, `parallelColoring r hr` is a parallel `r`-coloring of `K_r`. -/
theorem parallelColoring_isParallelColoring (r : ℕ) (hr : 3 ≤ r) :
    IsParallelColoring r (parallelColoring r hr) := by
  rw [isParallelColoring_iff]
  constructor
  · intro c₀
    by_cases hodd : r % 2 = 1
    · obtain ⟨huv, hget⟩ := parallelColoring_odd_formula hr hodd
        (k := c₀.val + 1) (i := 1) (by omega) (by omega) (by omega) (by omega)
      let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      let v : Fin r := ⟨(c₀.val + 1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      refine ⟨⟨s(u, v), huv⟩, ?_⟩
      dsimp only
      have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
        (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
      rw [hEq, hget]
      exact Fin.ext (by simp)
    · have heven : r % 2 = 0 := by omega
      by_cases hlow : c₀.val + 1 ≤ r / 2
      · obtain ⟨huv, hget⟩ := parallelColoring_even_formula_low hr heven
          (k := c₀.val + 1) (i := 1) (by omega) hlow (by omega) (by omega)
        let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
        let v : Fin r := ⟨(c₀.val + 1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨s(u, v), huv⟩, ?_⟩
        dsimp only
        have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
          (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
        rw [hEq, hget]
        exact Fin.ext (by simp)
      · obtain ⟨huv, hget⟩ := parallelColoring_even_formula_high hr heven
          (k := c₀.val + 1) (i := 1) (by omega) (by omega) (by omega) (by omega)
        let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
        let v : Fin r := ⟨(c₀.val + 1 + r + 1 - 1) % r, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨s(u, v), huv⟩, ?_⟩
        dsimp only
        have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
          (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
        rw [hEq, hget]
        exact Fin.ext (by simp)
  · intro x y z hxy hxz hget
    rw [parallelColoring_get_eq_iff] at hget
    exact Fin.ext (eq_of_add_mod_eq y.isLt z.isLt hget)

/-! ### Complete Subgraphs of `K_r` -/

/-- The complete subgraph of `K_r` induced on a vertex subset `S : Finset (Fin r)`. -/
private def completeSubgraph {r : ℕ} (S : Finset (Fin r)) : (⊤ : SimpleGraph (Fin r)).Subgraph where
  verts := (S : Set (Fin r))
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private lemma completeSubgraph_verts_toFinset {r : ℕ} (S : Finset (Fin r))
    [Fintype (completeSubgraph S).verts] :
    (completeSubgraph S).verts.toFinset = S := by
  ext v
  rw [Set.mem_toFinset]
  rfl

private lemma mem_completeSubgraph_edgeSet_iff {r : ℕ} (S : Finset (Fin r))
    (e : (⊤ : SimpleGraph (Fin r)).edgeSet) :
    e.1 ∈ (completeSubgraph S).edgeSet ↔ e.1.toFinset ⊆ S := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using hs
    simp only [Subgraph.mem_edgeSet, completeSubgraph, Sym2.toFinset_mk_eq,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, huv⟩⟩

private lemma subgraph_eq_completeSubgraph_of_iso_top {r t : ℕ}
    {G' : (⊤ : SimpleGraph (Fin r)).Subgraph} [Fintype G'.verts]
    (hiso : Nonempty ((⊤ : SimpleGraph (Fin t)) ≃g G'.coe)) :
    G' = completeSubgraph G'.verts.toFinset ∧ G'.verts.toFinset.card = t := by
  rcases hiso with ⟨φ⟩
  constructor
  · ext u v
    · simp [completeSubgraph]
    · constructor
      · intro huv
        exact ⟨Set.mem_toFinset.2 (G'.edge_vert huv),
          Set.mem_toFinset.2 (G'.edge_vert huv.symm), G'.adj_sub huv⟩
      · rintro ⟨hu, hv, huv⟩
        rw [Set.mem_toFinset] at hu hv
        have hne : φ.symm ⟨u, hu⟩ ≠ φ.symm ⟨v, hv⟩ := fun h =>
          huv (congrArg Subtype.val (φ.symm.injective h))
        have hadj : (⊤ : SimpleGraph (Fin t)).Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) := hne
        have hcoe : G'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
          simpa using (φ.map_rel_iff).2 hadj
        exact hcoe
  · rw [Set.toFinset_card, ← Fintype.card_congr φ.toEquiv, Fintype.card_fin]

private lemma nonempty_iso_top_completeSubgraph {r t : ℕ} {S : Finset (Fin r)}
    (hcard : S.card = t) :
    Nonempty ((⊤ : SimpleGraph (Fin t)) ≃g (completeSubgraph S).coe) := by
  classical
  have hcardV : Fintype.card (completeSubgraph S).verts = Fintype.card (Fin t) := by
    rw [← Set.toFinset_card, completeSubgraph_verts_toFinset, hcard, Fintype.card_fin]
  obtain ⟨e⟩ := Fintype.card_eq.1 hcardV.symm
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  have ha : (e a).1 ∈ S := (e a).2
  have hb : (e b).1 ∈ S := (e b).2
  constructor
  · intro hab
    exact fun h => hab.2.2 (congrArg Subtype.val (congrArg e h))
  · intro hab
    exact ⟨ha, hb, fun h => hab (e.injective (Subtype.ext h))⟩

private lemma edge_toFinset_subset_verts {r : ℕ} {G' : (⊤ : SimpleGraph (Fin r)).Subgraph}
    [Fintype G'.verts] {e : (⊤ : SimpleGraph (Fin r)).edgeSet} (he : e.1 ∈ G'.edgeSet) :
    e.1.toFinset ⊆ G'.verts.toFinset := by
  rcases e with ⟨s, _⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : G'.Adj u v := he
    intro w hw
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hw
    rw [Set.mem_toFinset]
    rcases hw with rfl | rfl
    · exact G'.edge_vert huv
    · exact G'.edge_vert huv.symm

/-! ### Rainbow Triangles Under Parallel Colorings -/

/-- Under any parallel `r`-coloring of `K_r`, every triangle is rainbow, so the number of rainbow
triangles is `r.choose 3`. -/
theorem parallelColoring_rainbowCopyCount_completeThree (r : ℕ)
    (c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)) (hc : IsParallelColoring r c) :
    rainbowCopyCount (⊤ : SimpleGraph (Fin 3)) c = r.choose 3 := by
  classical
  have hnon : nonRainbowCopyCount (⊤ : SimpleGraph (Fin 3)) c = 0 := by
    rw [nonRainbowCopyCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro G' _ ⟨hiso, hnr⟩
    apply hnr
    rw [isRainbow_iff]
    intro e₁ e₂ he₁ he₂ heq
    by_contra hne
    have hdisj := hc.disjoint_endpoints hne heq
    have hsub : e₁.1.toFinset ∪ e₂.1.toFinset ⊆ G'.verts.toFinset :=
      Finset.union_subset (edge_toFinset_subset_verts he₁) (edge_toFinset_subset_verts he₂)
    have hcard4 : (e₁.1.toFinset ∪ e₂.1.toFinset).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, card_edge_toFinset e₁, card_edge_toFinset e₂]
    have hcard3 : G'.verts.toFinset.card = 3 := (subgraph_eq_completeSubgraph_of_iso_top hiso).2
    have hle := Finset.card_le_card hsub
    omega
  have hsum := rainbowCopyCount_add_nonRainbowCopyCount (⊤ : SimpleGraph (Fin 3)) c
  rw [hnon, add_zero, copyCount_top_completeGraph] at hsum
  exact hsum

/-! ### Non-Rainbow `K_4` and `K_t` Upper Bounds -/

/-- In any parallel `r`-coloring of `K_r`, there are at most `r * (r / 2).choose 2`
non-rainbow copies of `K_4` (Lemma 2, `num_K4s`, generalizing `r ≥ 6` to all `r`). -/
theorem lemma_num_K4s {r : ℕ} {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)}
    (hc : IsParallelColoring r c) :
    nonRainbowCopyCount (⊤ : SimpleGraph (Fin 4)) c ≤ r * (r / 2).choose 2 := by
  classical
  rw [nonRainbowCopyCount_eq_card_filter]
  let NR₄ : Finset (⊤ : SimpleGraph (Fin r)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G'.coe) ∧ ¬ IsRainbow c G')
  let colorClass : Fin r → Finset (⊤ : SimpleGraph (Fin r)).edgeSet :=
    fun k => Finset.univ.filter (fun e => c e = k)
  let Pairs : Finset (Σ _k : Fin r, Finset (⊤ : SimpleGraph (Fin r)).edgeSet) :=
    (Finset.univ : Finset (Fin r)).sigma (fun k => (colorClass k).powersetCard 2)
  let mkSub : (Σ _k : Fin r, Finset (⊤ : SimpleGraph (Fin r)).edgeSet) →
      (⊤ : SimpleGraph (Fin r)).Subgraph :=
    fun p => completeSubgraph (p.2.biUnion (fun e => e.1.toFinset))
  have hsub : NR₄ ⊆ Pairs.image mkSub := by
    intro G' hG'
    simp only [NR₄, Finset.mem_filter, Finset.mem_univ, true_and] at hG'
    rcases hG' with ⟨hiso, hnr⟩
    obtain ⟨hG'eq, hcard4⟩ := subgraph_eq_completeSubgraph_of_iso_top hiso
    rw [isRainbow_iff] at hnr
    push Not at hnr
    obtain ⟨e₁, e₂, he₁, he₂, heq, hne⟩ := hnr
    refine Finset.mem_image.2 ⟨⟨c e₁, {e₁, e₂}⟩, ?_, ?_⟩
    · simp only [Pairs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [colorClass]
      · simp [colorClass, heq]
    · dsimp only [mkSub]
      have hunion : ({e₁, e₂} : Finset _).biUnion (fun e => e.1.toFinset) =
          e₁.1.toFinset ∪ e₂.1.toFinset := by
        simp [Finset.biUnion_insert]
      rw [hunion]
      have hdisj := hc.disjoint_endpoints hne heq
      have hsubV : e₁.1.toFinset ∪ e₂.1.toFinset ⊆ G'.verts.toFinset :=
        Finset.union_subset (edge_toFinset_subset_verts he₁) (edge_toFinset_subset_verts he₂)
      have hcardU : (e₁.1.toFinset ∪ e₂.1.toFinset).card = 4 := by
        rw [Finset.card_union_of_disjoint hdisj, card_edge_toFinset e₁, card_edge_toFinset e₂]
      have heqV : e₁.1.toFinset ∪ e₂.1.toFinset = G'.verts.toFinset :=
        Finset.eq_of_subset_of_card_le hsubV (by omega)
      rw [heqV, ← hG'eq]
  calc NR₄.card
      ≤ (Pairs.image mkSub).card := Finset.card_le_card hsub
    _ ≤ Pairs.card := Finset.card_image_le
    _ = ∑ k : Fin r, ((colorClass k).powersetCard 2).card := by
          rw [Finset.card_sigma]
    _ = ∑ k : Fin r, (colorClass k).card.choose 2 := by
          refine Finset.sum_congr rfl fun k _ => Finset.card_powersetCard 2 _
    _ ≤ ∑ _k : Fin r, (r / 2).choose 2 := by
          refine Finset.sum_le_sum fun k _ => Nat.choose_le_choose 2 (hc.card_colorClass_le k)
    _ = r * (r / 2).choose 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- In any parallel `r`-coloring of `K_r`, there are at most
`r * (r / 2).choose 2 * (r - 4).choose (t - 4)` non-rainbow copies of `K_t`
(Lemma 3, `num_Kts`, generalizing `t ≥ 4, r ≥ t.choose 2` to all `t, r`). -/
theorem lemma_num_Kts {t r : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)} (hc : IsParallelColoring r c) :
    nonRainbowCopyCount (⊤ : SimpleGraph (Fin t)) c ≤
      r * (r / 2).choose 2 * (r - 4).choose (t - 4) := by
  classical
  rw [nonRainbowCopyCount_eq_card_filter]
  let NR₄ : Finset (⊤ : SimpleGraph (Fin r)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G'.coe) ∧ ¬ IsRainbow c G')
  let NRt : Finset (⊤ : SimpleGraph (Fin r)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty ((⊤ : SimpleGraph (Fin t)) ≃g G'.coe) ∧ ¬ IsRainbow c G')
  let Ext : Finset (Σ _G₄ : (⊤ : SimpleGraph (Fin r)).Subgraph, Finset (Fin r)) :=
    NR₄.sigma (fun G₄ => (Finset.univ \ G₄.verts.toFinset).powersetCard (t - 4))
  let mkSub : (Σ _G₄ : (⊤ : SimpleGraph (Fin r)).Subgraph, Finset (Fin r)) →
      (⊤ : SimpleGraph (Fin r)).Subgraph :=
    fun p => completeSubgraph (p.1.verts.toFinset ∪ p.2)
  have hsub : NRt ⊆ Ext.image mkSub := by
    intro G' hG'
    simp only [NRt, Finset.mem_filter, Finset.mem_univ, true_and] at hG'
    rcases hG' with ⟨hiso, hnr⟩
    obtain ⟨hG'eq, hcardt⟩ := subgraph_eq_completeSubgraph_of_iso_top hiso
    rw [isRainbow_iff] at hnr
    push Not at hnr
    obtain ⟨e₁, e₂, he₁, he₂, heq, hne⟩ := hnr
    let S₄ : Finset (Fin r) := e₁.1.toFinset ∪ e₂.1.toFinset
    let G₄ : (⊤ : SimpleGraph (Fin r)).Subgraph := completeSubgraph S₄
    let T : Finset (Fin r) := G'.verts.toFinset \ S₄
    have hdisj := hc.disjoint_endpoints hne heq
    have hS₄card : S₄.card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, card_edge_toFinset e₁, card_edge_toFinset e₂]
    have hS₄sub : S₄ ⊆ G'.verts.toFinset :=
      Finset.union_subset (edge_toFinset_subset_verts he₁) (edge_toFinset_subset_verts he₂)
    have hG₄verts : G₄.verts.toFinset = S₄ := completeSubgraph_verts_toFinset S₄
    have hG₄mem : G₄ ∈ NR₄ := by
      simp only [NR₄, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨nonempty_iso_top_completeSubgraph hS₄card, ?_⟩
      rw [isRainbow_iff]
      push Not
      refine ⟨e₁, e₂, ?_, ?_, heq, hne⟩
      · rw [mem_completeSubgraph_edgeSet_iff]; exact Finset.subset_union_left
      · rw [mem_completeSubgraph_edgeSet_iff]; exact Finset.subset_union_right
    refine Finset.mem_image.2 ⟨⟨G₄, T⟩, ?_, ?_⟩
    · simp only [Ext, Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨hG₄mem, ?_, ?_⟩
      · intro v hv
        simp only [T, Finset.mem_sdiff] at hv
        simp [Finset.mem_sdiff, hG₄verts, hv.2]
      · rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS₄sub, hcardt, hS₄card]
    · dsimp only [mkSub]
      rw [hG₄verts, Finset.union_sdiff_of_subset hS₄sub, ← hG'eq]
  have hNR₄card : NR₄.card ≤ r * (r / 2).choose 2 := by
    rw [← nonRainbowCopyCount_eq_card_filter]
    exact lemma_num_K4s hc
  calc NRt.card
      ≤ (Ext.image mkSub).card := Finset.card_le_card hsub
    _ ≤ Ext.card := Finset.card_image_le
    _ = ∑ G₄ ∈ NR₄, ((Finset.univ \ G₄.verts.toFinset).powersetCard (t - 4)).card := by
          rw [Finset.card_sigma]
    _ = ∑ _G₄ ∈ NR₄, (r - 4).choose (t - 4) := by
          refine Finset.sum_congr rfl fun G₄ hG₄ => ?_
          simp only [NR₄, Finset.mem_filter, Finset.mem_univ, true_and] at hG₄
          have hcard4 : G₄.verts.toFinset.card = 4 :=
            (subgraph_eq_completeSubgraph_of_iso_top hG₄.1).2
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hcard4]
    _ = NR₄.card * (r - 4).choose (t - 4) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ r * (r / 2).choose 2 * (r - 4).choose (t - 4) :=
          Nat.mul_le_mul_right _ hNR₄card

/-! ### Real-Valued Lower Bound on Rainbow `K_t` Copies -/

private lemma eight_mul_choose_two_half_le (r : ℕ) :
    8 * (r / 2).choose 2 ≤ r * (r - 2) := by
  have h2 : 2 * (r / 2).choose 2 = (r / 2) * (r / 2 - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self (r / 2) |>.two_dvd
  have h1 : 2 * (r / 2) ≤ r := by omega
  have h3 : 2 * (r / 2 - 1) ≤ r - 2 := by omega
  calc 8 * (r / 2).choose 2
      = 4 * (2 * (r / 2).choose 2) := by ring
    _ = (2 * (r / 2)) * (2 * (r / 2 - 1)) := by rw [h2]; ring
    _ ≤ r * (r - 2) := Nat.mul_le_mul h1 h3

private lemma choose_mul_factorial_eq_four_step {t r : ℕ} (ht : 4 ≤ t) (htr : t ≤ r) :
    r.choose t * t.factorial =
      r * (r - 1) * (r - 2) * (r - 3) * ((r - 4).choose (t - 4) * (t - 4).factorial) := by
  have hpos : 0 < (r - t).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : r.choose t * t.factorial * (r - t).factorial = r.factorial :=
    Nat.choose_mul_factorial_mul_factorial htr
  have hsub : (r - 4) - (t - 4) = r - t := by omega
  have h2 : (r - 4).choose (t - 4) * (t - 4).factorial * (r - t).factorial = (r - 4).factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (show t - 4 ≤ r - 4 by omega)
  have hfac : r.factorial = r * (r - 1) * (r - 2) * (r - 3) * (r - 4).factorial := by
    have hr4 : r = (r - 4) + 1 + 1 + 1 + 1 := by omega
    have hr3 : r - 1 = (r - 4) + 1 + 1 + 1 := by omega
    have hr2 : r - 2 = (r - 4) + 1 + 1 := by omega
    have hr1 : r - 3 = (r - 4) + 1 := by omega
    conv_lhs => rw [hr4]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    rw [← hr4, ← hr3, ← hr2, ← hr1]
    ring
  rw [h1, mul_assoc, h2, hfac]

/-- Lower bound on the number of rainbow copies of `K_t` in `K_r` under a parallel `r`-coloring
for `t ≥ 4` and `r ≥ t.choose 2`. -/
theorem parallel_rainbowCopyCount_lower_bound {t r : ℕ} (ht : 4 ≤ t) (hr : t.choose 2 ≤ r)
    {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)} (hc : IsParallelColoring r c) :
    (r.choose t : ℝ) *
      (1 - ((r : ℝ) * (t.factorial : ℝ)) /
        (8 * ((t - 4).factorial : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3))) ≤
      (rainbowCopyCount (⊤ : SimpleGraph (Fin t)) c : ℝ) := by
  have htr : t ≤ r := by
    have ht2 : t ≤ t.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 * t ≤ t * (t - 1) := by
        have hmul := Nat.mul_le_mul_left t (show 2 ≤ t - 1 by omega)
        linarith
      omega
    omega
  have hr6 : 6 ≤ r := by
    have h42 : (4 : ℕ).choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 ht
    have hval : (4 : ℕ).choose 2 = 6 := by decide
    omega
  have hsum : (rainbowCopyCount (⊤ : SimpleGraph (Fin t)) c : ℝ) +
      (nonRainbowCopyCount (⊤ : SimpleGraph (Fin t)) c : ℝ) = (r.choose t : ℝ) := by
    exact_mod_cast (by
      rw [rainbowCopyCount_add_nonRainbowCopyCount, copyCount_top_completeGraph] :
        rainbowCopyCount (⊤ : SimpleGraph (Fin t)) c +
          nonRainbowCopyCount (⊤ : SimpleGraph (Fin t)) c = r.choose t)
  have hnon : (nonRainbowCopyCount (⊤ : SimpleGraph (Fin t)) c : ℝ) ≤
      (r : ℝ) * (((r / 2).choose 2 : ℕ) : ℝ) * (((r - 4).choose (t - 4) : ℕ) : ℝ) := by
    exact_mod_cast lemma_num_Kts (t := t) hc
  have hhalf : (((r / 2).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 2) / 8 := by
    have hnat : (8 : ℝ) * (((r / 2).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) * (((r - 2 : ℕ) : ℝ)) := by
      exact_mod_cast eight_mul_choose_two_half_le r
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hnat
    linarith
  have hrel : (r.choose t : ℝ) * (t.factorial : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) *
        (((r - 4).choose (t - 4) : ℕ) : ℝ) * (((t - 4).factorial : ℕ) : ℝ) := by
    have hnat : (r.choose t : ℝ) * (t.factorial : ℝ) =
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - 2 : ℕ) : ℝ) * ((r - 3 : ℕ) : ℝ) *
          ((((r - 4).choose (t - 4) : ℕ) : ℝ) * (((t - 4).factorial : ℕ) : ℝ)) := by
      exact_mod_cast choose_mul_factorial_eq_four_step ht htr
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hnat
    push_cast at hnat
    linarith
  have hden : (0 : ℝ) < 8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3) := by
    have hfac : (0 : ℝ) < (((t - 4).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (t - 4)
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      linarith
    have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      linarith
    positivity
  have hterm :
      (r.choose t : ℝ) * ((r : ℝ) * (t.factorial : ℝ)) /
        (8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3)) =
      (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 2) / 8) * (((r - 4).choose (t - 4) : ℕ) : ℝ) := by
    have hden_ne : 8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3) ≠ 0 :=
      ne_of_gt hden
    rw [div_eq_iff hden_ne]
    calc (r.choose t : ℝ) * ((r : ℝ) * (t.factorial : ℝ))
        = (r : ℝ) * ((r.choose t : ℝ) * (t.factorial : ℝ)) := by ring
      _ = (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) *
            (((r - 4).choose (t - 4) : ℕ) : ℝ) * (((t - 4).factorial : ℕ) : ℝ)) := by rw [hrel]
      _ = (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 2) / 8) * (((r - 4).choose (t - 4) : ℕ) : ℝ) *
            (8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3)) := by ring
  have hbound : (nonRainbowCopyCount (⊤ : SimpleGraph (Fin t)) c : ℝ) ≤
      (r.choose t : ℝ) * ((r : ℝ) * (t.factorial : ℝ)) /
        (8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3)) := by
    rw [hterm]
    refine hnon.trans ?_
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have hc0 : (0 : ℝ) ≤ (((r - 4).choose (t - 4) : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hr0) hc0
  have hgoal : (r.choose t : ℝ) *
      (1 - ((r : ℝ) * (t.factorial : ℝ)) /
        (8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3))) =
      (r.choose t : ℝ) -
        (r.choose t : ℝ) * ((r : ℝ) * (t.factorial : ℝ)) /
          (8 * (((t - 4).factorial : ℕ) : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3)) := by
    ring
  rw [hgoal]
  linarith

/-! ### Parity Counterexample: No Rainbow `K_5` in Parallel `10`-Coloring -/

/-- The explicit parallel `10`-coloring of `K_{10}` contains no rainbow copy of `K_5`. -/
theorem rainbowCopyCount_completeFive_parallelTen_eq_zero :
    rainbowCopyCount (⊤ : SimpleGraph (Fin 5)) (parallelColoring 10 (by omega)) = 0 := by
  classical
  rw [rainbowCopyCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro G' _ ⟨hiso, hrb⟩
  obtain ⟨hG'eq, hcard5⟩ := subgraph_eq_completeSubgraph_of_iso_top hiso
  let S : Finset (Fin 10) := G'.verts.toFinset
  let P₂ : Finset (Finset (Fin 10)) := S.powersetCard 2
  let g : Finset (Fin 10) → Fin 10 :=
    fun A => ⟨(∑ x ∈ A, x.val) % 10, Nat.mod_lt _ (by omega)⟩
  have hP₂card : P₂.card = 10 := by
    rw [Finset.card_powersetCard, hcard5]
    decide
  have hinj : Set.InjOn g (P₂ : Set (Finset (Fin 10))) := by
    intro A hA B hB hEq
    simp only [Finset.mem_coe, P₂, Finset.mem_powersetCard] at hA hB
    obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.1 hA.2
    obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.1 hB.2
    have ha₁ : a₁ ∈ S := hA.1 (by simp)
    have ha₂ : a₂ ∈ S := hA.1 (by simp)
    have hb₁ : b₁ ∈ S := hB.1 (by simp)
    have hb₂ : b₂ ∈ S := hB.1 (by simp)
    have hsumEq : (a₁.val + a₂.val) % 10 = (b₁.val + b₂.val) % 10 := by
      have hval := congrArg Fin.val hEq
      simpa [g, Finset.sum_pair ha, Finset.sum_pair hb] using hval
    have hget : (parallelColoring 10 (by omega)).get a₁ a₂ ha =
        (parallelColoring 10 (by omega)).get b₁ b₂ hb :=
      (parallelColoring_get_eq_iff 10 (by omega) a₁ a₂ b₁ b₂ ha hb).2 hsumEq
    rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at hget
    have heA : s(a₁, a₂) ∈ G'.edgeSet := by
      rw [hG'eq]
      exact ⟨ha₁, ha₂, ha⟩
    have heB : s(b₁, b₂) ∈ G'.edgeSet := by
      rw [hG'eq]
      exact ⟨hb₁, hb₂, hb⟩
    have hEdgeEq : (⟨s(a₁, a₂), ha⟩ : (⊤ : SimpleGraph (Fin 10)).edgeSet) = ⟨s(b₁, b₂), hb⟩ :=
      (isRainbow_iff _ _).1 hrb heA heB hget
    have hsEq : s(a₁, a₂) = s(b₁, b₂) := congrArg Subtype.val hEdgeEq
    rcases Sym2.eq_iff.1 hsEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm a₁ a₂
  have him : P₂.image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hP₂card, Fintype.card_fin]
  have hsum45 : ∑ A ∈ P₂, (g A).val = 45 := by
    rw [← Finset.sum_image (f := fun k : Fin 10 => k.val) (fun x hx y hy hxy => hinj hx hy hxy),
      him, Fin.sum_univ_eq_sum_range (fun k : ℕ => k)]
    decide
  have hmod2 : (∑ A ∈ P₂, (g A).val) % 2 = (∑ A ∈ P₂, ∑ x ∈ A, x.val) % 2 := by
    calc (∑ A ∈ P₂, (g A).val) % 2
        = (∑ A ∈ P₂, (g A).val % 2) % 2 := Finset.sum_nat_mod P₂ 2 (fun A => (g A).val)
      _ = (∑ A ∈ P₂, (∑ x ∈ A, x.val) % 2) % 2 := by
            refine congrArg (· % 2) (Finset.sum_congr rfl fun A _ => ?_)
            exact Nat.mod_mod_of_dvd (∑ x ∈ A, x.val) (by decide : 2 ∣ 10)
      _ = (∑ A ∈ P₂, ∑ x ∈ A, x.val) % 2 :=
            (Finset.sum_nat_mod P₂ 2 (fun A => ∑ x ∈ A, x.val)).symm
  have hdouble : ∑ A ∈ P₂, ∑ x ∈ A, x.val = 4 * ∑ x ∈ S, x.val := by
    calc ∑ A ∈ P₂, ∑ x ∈ A, x.val
        = ∑ A ∈ P₂, ∑ x ∈ S, if x ∈ A then x.val else 0 := by
            refine Finset.sum_congr rfl fun A hA => ?_
            have hAS : A ⊆ S := (Finset.mem_powersetCard.1 hA).1
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hAS]
      _ = ∑ x ∈ S, ∑ A ∈ P₂, if x ∈ A then x.val else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, (P₂.filter (fun A => x ∈ A)).card * x.val := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ S, 4 * x.val := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hfilt : P₂.filter (fun A => x ∈ A) = (S.erase x).image (fun y => {x, y}) := by
              ext A
              simp only [Finset.mem_filter, P₂, Finset.mem_powersetCard, Finset.mem_image,
                Finset.mem_erase]
              constructor
              · rintro ⟨⟨hAS, hA2⟩, hxA⟩
                obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
                rcases hxA with rfl | rfl
                · exact ⟨b, ⟨hab.symm, hAS (by simp)⟩, rfl⟩
                · exact ⟨a, ⟨hab, hAS (by simp)⟩, Finset.pair_comm x a⟩
              · rintro ⟨y, ⟨hyx, hyS⟩, rfl⟩
                refine ⟨⟨?_, Finset.card_pair hyx.symm⟩, by simp⟩
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hx
                · exact hyS
            have hpairInj : Set.InjOn (fun y : Fin 10 => ({x, y} : Finset (Fin 10)))
                ((S.erase x : Finset (Fin 10)) : Set (Fin 10)) := by
              intro y₁ hy₁ y₂ hy₂ hpair
              have hy₁x : y₁ ≠ x := (Finset.mem_erase.1 hy₁).1
              have hpair' : ({x, y₁} : Finset (Fin 10)) = {x, y₂} := hpair
              have hmem : y₁ ∈ ({x, y₂} : Finset (Fin 10)) := by
                rw [← hpair']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact absurd rfl hy₁x
              · rfl
            rw [hfilt, Finset.card_image_of_injOn hpairInj, Finset.card_erase_of_mem hx, hcard5]
      _ = 4 * ∑ x ∈ S, x.val := by rw [← Finset.mul_sum]
  rw [hsum45, hdouble] at hmod2
  omega

end

end Papers.arxiv_2403_04055
