module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Papers.arxiv_2405_10763.Defs

/-!
# Zero-Temperature Conditional Belief Propagation and Yeung–Saad Equivalence

Formalization of the zero-temperature (`β → ∞`) min-sum Conditional Belief Propagation (CBP)
equations, directed-edge marginals, gauge/shift invariances, and exact equivalence with the
Yeung–Saad undirected CBP formulation from Section 2.2 and Appendix B.1 of Harfouche, Piccioli, and
Zdeborová (`arXiv:2405.10763v1`).

## Main declarations

- Zero-temperature CBP messages and directed marginals:
  `Papers.arxiv_2405_10763.cbpUpdateA`, `Papers.arxiv_2405_10763.cbpUpdateB`,
  `Papers.arxiv_2405_10763.cbpDirectedThreshold`, `Papers.arxiv_2405_10763.cbpDirectedCost`, and
  `Papers.arxiv_2405_10763.cbpDirectedMarginal`.
- Yeung–Saad CBP formulation and update comparison:
  `Papers.arxiv_2405_10763.yeungCbpUndirectedThreshold`,
  `Papers.arxiv_2405_10763.yeungCbpUndirectedCost`,
  `Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal`,
  `Papers.arxiv_2405_10763.yeungCbpTraffic`, `Papers.arxiv_2405_10763.yeungCbpUpdateA`,
  `Papers.arxiv_2405_10763.yeungCbpUpdateB`, `Papers.arxiv_2405_10763.cbpUpdateA_eq_yeung`,
  `Papers.arxiv_2405_10763.cbpUpdateB_target_eq_yeung_sub`, and
  `Papers.arxiv_2405_10763.cbpUpdateB_nonTarget_eq_yeung`.
- Shift invariance and marginal equivalence:
  `Papers.arxiv_2405_10763.cbpDirectedMarginal_source_shift_invariant_b`,
  `Papers.arxiv_2405_10763.cbpDirectedMarginal_shift_invariant_b`,
  `Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal_shift_invariant`, and
  `Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal_eq_cbpDirectedMarginal`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`): Section 2.2 & Appendix B.1,
`\eqref{eq:BP_a}`–`\eqref{eq:marginal_directed}` and `\eqref{eq1CBP}`–`\eqref{eq4CBP}`
(`cbpUpdateA_eq_yeung`, `cbpUpdateB_target_eq_yeung_sub`, `cbpUpdateB_nonTarget_eq_yeung`,
`yeungCbpUndirectedMarginal_eq_cbpDirectedMarginal`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Papers.arxiv_2405_10763

/-- Zero-temperature min-sum CBP message update for `a_{i → j}` on `WithTop ℝ` (`⊤` = `∞`). -/
noncomputable def Papers.arxiv_2405_10763.cbpUpdateA
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = t then ⊤
    else if i = s then (H s(s, j) : WithTop ℝ) - N.inf (fun k ↦ b k s)
    else N.inf (fun k ↦ a k i) + (H s(i, j) : WithTop ℝ) -
      (0 ⊓ N.inf (fun k ↦ (N.erase k).inf (fun l ↦ a k i + b l i)))

/-- Zero-temperature min-sum CBP message update for `b_{i → j}` on `WithTop ℝ` (`⊤` = `∞`). -/
noncomputable def Papers.arxiv_2405_10763.cbpUpdateB
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then ⊤
    else if i = t then (H s(j, t) : WithTop ℝ) - N.inf (fun k ↦ a k t)
    else N.inf (fun k ↦ b k i) + (H s(j, i) : WithTop ℝ) -
      (0 ⊓ N.inf (fun k ↦ (N.erase k).inf (fun l ↦ a k i + b l i)))

/-- Threshold term in the zero-temperature CBP directed marginal. -/
noncomputable def Papers.arxiv_2405_10763.cbpDirectedThreshold
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset j).erase i
    if i = s then N.inf (fun l ↦ b l j)
    else 0 ⊓ N.inf (fun l ↦ a l j + ((G.neighborFinset j).erase l).inf (fun k ↦ b k j))

/-- Path-cost term in the zero-temperature CBP directed marginal. -/
noncomputable def Papers.arxiv_2405_10763.cbpDirectedCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset j).erase i
    if i = s then b s j else a i j + N.inf (fun k ↦ b k j)

/-- Zero-temperature CBP directed marginal `σ_{i → j}` on `WithTop ℝ`, equal to `1` when the
directed-edge path cost is strictly below the competing threshold and `0` otherwise. -/
noncomputable def Papers.arxiv_2405_10763.cbpDirectedMarginal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (a b : V → V → WithTop ℝ) (i j : V) : ℝ :=
  if cbpDirectedCost G s a b i j < cbpDirectedThreshold G s a b i j then 1 else 0

/-- Threshold term in the Yeung–Saad undirected marginal. -/
noncomputable def Papers.arxiv_2405_10763.yeungCbpUndirectedThreshold
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (a b : V → V → WithTop ℝ) (j i : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset j).erase i
    if i = s then N.inf (fun l ↦ b l j)
    else if i = t then N.inf (fun l ↦ a l j)
    else 0 ⊓ N.inf (fun l ↦ (N.erase l).inf (fun r ↦ a l j + b r j))

/-- Path-cost term in the Yeung–Saad undirected marginal. -/
noncomputable def Papers.arxiv_2405_10763.yeungCbpUndirectedCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (a b : V → V → WithTop ℝ) (j i : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset j).erase i
    if i = s then b s j
    else if i = t then a t j
    else (a i j + N.inf (fun l ↦ b l j)) ⊓ (b i j + N.inf (fun l ↦ a l j))

/-- Yeung–Saad zero-temperature undirected edge marginal `σ_{ji}`. -/
noncomputable def Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (a b : V → V → WithTop ℝ) (j i : V) : ℝ :=
  if yeungCbpUndirectedCost G s t a b j i < yeungCbpUndirectedThreshold G s t a b j i
  then 1 else 0

/-- Yeung–Saad leave-one-out edge traffic `1 + ∑_{μ ≠ ν} σ_{ji}^μ`. -/
def Papers.arxiv_2405_10763.yeungCbpTraffic
    {V : Type*} {M : ℕ} (σ : Fin M → V → V → ℝ) (ν : Fin M) (j i : V) : ℝ :=
  1 + ∑ μ ∈ Finset.univ.erase ν, σ μ j i

theorem Papers.arxiv_2405_10763.yeungCbpTraffic_def
    {V : Type*} {M : ℕ} (σ : Fin M → V → V → ℝ) (ν : Fin M) (j i : V) :
    yeungCbpTraffic σ ν j i = 1 + ∑ μ ∈ Finset.univ.erase ν, σ μ j i := rfl

/-- Yeung–Saad zero-temperature message update for `a_{i → j}`. -/
noncomputable def Papers.arxiv_2405_10763.yeungCbpUpdateA
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = t then ⊤
    else if i = s then -N.inf (fun l ↦ b l s) + (w s(s, j) : WithTop ℝ)
    else N.inf (fun l ↦ a l i) + (w s(i, j) : WithTop ℝ) -
      (0 ⊓ N.inf (fun l ↦ (N.erase l).inf (fun r ↦ a l i + b r i)))

/-- Yeung–Saad zero-temperature message update for `b_{i → j}`. -/
noncomputable def Papers.arxiv_2405_10763.yeungCbpUpdateB
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then ⊤
    else if i = t then (w s(j, t) : WithTop ℝ)
    else N.inf (fun l ↦ b l i) + (w s(j, i) : WithTop ℝ) -
      (0 ⊓ N.inf (fun l ↦ (N.erase l).inf (fun r ↦ a l i + b r i)))

/-- The `a`-message update `cbpUpdateA` agrees identically with the Yeung–Saad update
`yeungCbpUpdateA`. -/
theorem Papers.arxiv_2405_10763.cbpUpdateA_eq_yeung
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) (i j : V) :
    cbpUpdateA G w s t a b i j = yeungCbpUpdateA G w s t a b i j := by
  classical rw [cbpUpdateA, yeungCbpUpdateA]; split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- At the target node `t` (with `s ≠ t`), `cbpUpdateB` differs from `yeungCbpUpdateB` by the
exact additive offset `- min_{k ∈ N(t) \ {j}} a_{k → t}`. -/
theorem Papers.arxiv_2405_10763.cbpUpdateB_target_eq_yeung_sub
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {s t : V} (hst : s ≠ t) (a b : V → V → WithTop ℝ) (j : V) :
    cbpUpdateB G w s t a b t j =
      yeungCbpUpdateB G w s t a b t j -
        (by classical exact ((G.neighborFinset t).erase j).inf (fun k ↦ a k t)) := by
  classical simp [cbpUpdateB, yeungCbpUpdateB, hst.symm]

/-- At all non-target nodes `i ≠ t`, `cbpUpdateB` agrees identically with `yeungCbpUpdateB`. -/
theorem Papers.arxiv_2405_10763.cbpUpdateB_nonTarget_eq_yeung
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (s t : V) (a b : V → V → WithTop ℝ) {i : V} (hit : i ≠ t) (j : V) :
    cbpUpdateB G w s t a b i j = yeungCbpUpdateB G w s t a b i j := by
  classical simp [cbpUpdateB, yeungCbpUpdateB, hit]

private lemma Papers.arxiv_2405_10763.inf_add_const
    {ι : Type*} (S : Finset ι) (f : ι → WithTop ℝ) (c : WithTop ℝ) :
    S.inf (fun k ↦ f k + c) = S.inf f + c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ih]
    cases c with | top => simp | coe r =>
      cases hx : f x <;> cases hs : s.inf f <;> first
        | simp
        | rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_min, ← WithTop.coe_min,
            ← WithTop.coe_add, min_add_add_right]

private lemma Papers.arxiv_2405_10763.inf_sub_coe
    {ι : Type*} (S : Finset ι) (f : ι → WithTop ℝ) (c : ℝ) :
    S.inf (fun k ↦ f k - (c : WithTop ℝ)) = S.inf f - (c : WithTop ℝ) := by
  simpa [sub_eq_add_neg] using inf_add_const S f (-(c : WithTop ℝ))

private lemma Papers.arxiv_2405_10763.sub_coe_add_add_coe (x y : WithTop ℝ) (c : ℝ) :
    (x - (c : WithTop ℝ)) + (y + (c : WithTop ℝ)) = x + y := by
  cases x with | top => simp | coe a =>
    cases y with | top => simp | coe b => exact mod_cast (by ring : (a - c) + (b + c) = a + b)

private lemma Papers.arxiv_2405_10763.add_coe_sub_coe (x y : WithTop ℝ) (c : ℝ) :
    (x + (c : WithTop ℝ)) + (y - (c : WithTop ℝ)) = x + y := by
  cases x with | top => simp | coe a =>
    cases y with | top => simp | coe b => exact mod_cast (by ring : (a + c) + (b - c) = a + b)

/-- Source-edge shift invariance of `cbpDirectedMarginal`: shifting all incoming `b`-messages
into `j` by any additive constant `c : ℝ` leaves `cbpDirectedMarginal G s a b s j` unchanged. -/
theorem Papers.arxiv_2405_10763.cbpDirectedMarginal_source_shift_invariant_b
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (a b : V → V → WithTop ℝ) (j : V) (c : ℝ) :
    cbpDirectedMarginal G s a
      (fun u v ↦ by classical exact if v = j then b u j + (c : WithTop ℝ) else b u v) s j =
      cbpDirectedMarginal G s a b s j := by
  classical
  set b' : V → V → WithTop ℝ :=
    fun u v ↦ by classical exact if v = j then b u j + (c : WithTop ℝ) else b u v
  have hb' : ∀ u, b' u j = b u j + (c : WithTop ℝ) := fun u ↦ by simp [b']
  have hthresh : cbpDirectedThreshold G s a b' s j =
      cbpDirectedThreshold G s a b s j + (c : WithTop ℝ) := by
    simp only [cbpDirectedThreshold, ite_true]
    rw [Finset.inf_congr rfl (fun l _ ↦ hb' l), inf_add_const]
  rw [cbpDirectedMarginal, cbpDirectedMarginal, hthresh,
    (by simp [cbpDirectedCost, hb'] :
      cbpDirectedCost G s a b' s j = cbpDirectedCost G s a b s j + (c : WithTop ℝ))]
  simp only [WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := c))]

/-- Node-level shift invariance of `cbpDirectedMarginal`: shifting incoming `b`-messages into `j`
by `+c` and incoming `a`-messages into `j` by `-c` leaves `cbpDirectedMarginal G s a b i j`
invariant for every `i j : V`. -/
theorem Papers.arxiv_2405_10763.cbpDirectedMarginal_shift_invariant_b
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (a b : V → V → WithTop ℝ) (j : V) (c : ℝ) (i : V) :
    cbpDirectedMarginal G s
      (fun u v ↦ by classical exact if v = j then a u j - (c : WithTop ℝ) else a u v)
      (fun u v ↦ by classical exact if v = j then b u j + (c : WithTop ℝ) else b u v) i j =
      cbpDirectedMarginal G s a b i j := by
  classical
  set a' : V → V → WithTop ℝ :=
    fun u v ↦ by classical exact if v = j then a u j - (c : WithTop ℝ) else a u v
  set b' : V → V → WithTop ℝ :=
    fun u v ↦ by classical exact if v = j then b u j + (c : WithTop ℝ) else b u v
  have ha' : ∀ u, a' u j = a u j - (c : WithTop ℝ) := fun u ↦ by simp [a']
  have hb' : ∀ u, b' u j = b u j + (c : WithTop ℝ) := fun u ↦ by simp [b']
  by_cases his : i = s
  · subst his
    rw [cbpDirectedMarginal, cbpDirectedMarginal,
      (by simp [cbpDirectedThreshold] : cbpDirectedThreshold G i a' b' i j =
        cbpDirectedThreshold G i a b' i j),
      (by simp [cbpDirectedCost] : cbpDirectedCost G i a' b' i j = cbpDirectedCost G i a b' i j)]
    exact cbpDirectedMarginal_source_shift_invariant_b G i a b j c
  · have hthresh : cbpDirectedThreshold G s a' b' i j = cbpDirectedThreshold G s a b i j := by
      simp only [cbpDirectedThreshold, his, ite_false]
      congr 1; refine Finset.inf_congr rfl fun l _ ↦ ?_
      rw [Finset.inf_congr rfl (fun k _ ↦ hb' k), inf_add_const, ha' l]
      exact sub_coe_add_add_coe (a l j) (((G.neighborFinset j).erase l).inf fun k ↦ b k j) c
    rw [cbpDirectedMarginal, cbpDirectedMarginal, hthresh,
      (by simp only [cbpDirectedCost, his, ite_false]
          rw [Finset.inf_congr rfl (fun k _ ↦ hb' k), inf_add_const, ha' i]
          exact sub_coe_add_add_coe (a i j) (((G.neighborFinset j).erase i).inf fun k ↦ b k j) c :
        cbpDirectedCost G s a' b' i j = cbpDirectedCost G s a b i j)]

/-- Node-level shift invariance of `yeungCbpUndirectedMarginal`: shifting incoming `a`-messages
into `j` by `+c` and incoming `b`-messages into `j` by `-c` leaves
`yeungCbpUndirectedMarginal G s t a b j i` invariant for every `i j : V`. -/
theorem Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal_shift_invariant
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (a b : V → V → WithTop ℝ) (j : V) (c : ℝ) (i : V) :
    yeungCbpUndirectedMarginal G s t
      (fun u v ↦ by classical exact if v = j then a u j + (c : WithTop ℝ) else a u v)
      (fun u v ↦ by classical exact if v = j then b u j - (c : WithTop ℝ) else b u v) j i =
      yeungCbpUndirectedMarginal G s t a b j i := by
  classical
  set a' : V → V → WithTop ℝ :=
    fun u v ↦ by classical exact if v = j then a u j + (c : WithTop ℝ) else a u v
  set b' : V → V → WithTop ℝ :=
    fun u v ↦ by classical exact if v = j then b u j - (c : WithTop ℝ) else b u v
  have ha' : ∀ u, a' u j = a u j + (c : WithTop ℝ) := fun u ↦ by simp [a']
  have hb' : ∀ u, b' u j = b u j - (c : WithTop ℝ) := fun u ↦ by simp [b']
  by_cases his : i = s
  · subst his
    have hthresh : yeungCbpUndirectedThreshold G i t a' b' j i =
        yeungCbpUndirectedThreshold G i t a b j i - (c : WithTop ℝ) := by
      simp only [yeungCbpUndirectedThreshold, ite_true]
      rw [Finset.inf_congr rfl (fun l _ ↦ hb' l), inf_sub_coe]
    rw [yeungCbpUndirectedMarginal, yeungCbpUndirectedMarginal, hthresh,
      (by simp [yeungCbpUndirectedCost, hb'] : yeungCbpUndirectedCost G i t a' b' j i =
        yeungCbpUndirectedCost G i t a b j i - (c : WithTop ℝ))]
    simp only [sub_eq_add_neg, WithTop.add_lt_add_iff_right (by simp : -(c : WithTop ℝ) ≠ ⊤)]
  · by_cases hit : i = t
    · subst hit
      have hthresh : yeungCbpUndirectedThreshold G s i a' b' j i =
          yeungCbpUndirectedThreshold G s i a b j i + (c : WithTop ℝ) := by
        simp only [yeungCbpUndirectedThreshold, his, ite_false, ite_true]
        rw [Finset.inf_congr rfl (fun l _ ↦ ha' l), inf_add_const]
      rw [yeungCbpUndirectedMarginal, yeungCbpUndirectedMarginal, hthresh,
        (by simp [yeungCbpUndirectedCost, his, ha'] : yeungCbpUndirectedCost G s i a' b' j i =
          yeungCbpUndirectedCost G s i a b j i + (c : WithTop ℝ))]
      simp only [WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := c))]
    · have hthresh :
          yeungCbpUndirectedThreshold G s t a' b' j i =
            yeungCbpUndirectedThreshold G s t a b j i := by
        simp only [yeungCbpUndirectedThreshold, his, hit, ite_false]
        congr 1; refine Finset.inf_congr rfl fun l _ ↦ Finset.inf_congr rfl fun r _ ↦ ?_
        rw [ha' l, hb' r]; exact add_coe_sub_coe (a l j) (b r j) c
      have hcost :
          yeungCbpUndirectedCost G s t a' b' j i = yeungCbpUndirectedCost G s t a b j i := by
        simp only [yeungCbpUndirectedCost, his, hit, ite_false]
        rw [Finset.inf_congr rfl (fun l _ ↦ hb' l), Finset.inf_congr rfl (fun l _ ↦ ha' l),
          inf_sub_coe, inf_add_const, ha' i, hb' i,
          add_coe_sub_coe (a i j) (((G.neighborFinset j).erase i).inf fun l ↦ b l j) c,
          sub_coe_add_add_coe (b i j) (((G.neighborFinset j).erase i).inf fun l ↦ a l j) c]
      rw [yeungCbpUndirectedMarginal, yeungCbpUndirectedMarginal, hthresh, hcost]

private lemma Papers.arxiv_2405_10763.add_inf_withTop
    (x y z : WithTop ℝ) : x + (y ⊓ z) = (x + y) ⊓ (x + z) := by
  cases x with | top => simp | coe a => cases y with | top => simp | coe b =>
    cases z with | top => simp | coe c =>
      rw [← WithTop.coe_min, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        ← WithTop.coe_min, add_min]

private lemma Papers.arxiv_2405_10763.inf_erase_eq_min_inf_erase_erase
    {V : Type*} [DecidableEq V] (S : Finset V) (f : V → WithTop ℝ) {i l : V}
    (hi : i ∈ S) (hil : i ≠ l) :
    (S.erase l).inf f = f i ⊓ ((S.erase i).erase l).inf f := by
  rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hil, hi⟩), Finset.inf_insert]
  congr 2; ext x; simp only [Finset.mem_erase]; tauto

private lemma Papers.arxiv_2405_10763.inf_min_withTop
    {ι : Type*} (S : Finset ι) (u v : ι → WithTop ℝ) :
    S.inf (fun l ↦ min (u l) (v l)) = min (S.inf u) (S.inf v) := by
  refine le_antisymm
    (le_min (Finset.le_inf fun l hl ↦ (Finset.inf_le hl).trans (min_le_left _ _))
      (Finset.le_inf fun l hl ↦ (Finset.inf_le hl).trans (min_le_right _ _)))
    (Finset.le_inf fun l hl ↦ le_min ((min_le_left _ _).trans (Finset.inf_le hl))
      ((min_le_right _ _).trans (Finset.inf_le hl)))

private lemma Papers.arxiv_2405_10763.cbp_threshold_decomp
    {V : Type*} [DecidableEq V] (nbr : Finset V) (f g : V → WithTop ℝ) {i : V} (hij : i ∈ nbr) :
    let N := nbr.erase i
    N.inf (fun l ↦ f l + (nbr.erase l).inf g) =
      N.inf (fun l ↦ (N.erase l).inf (fun r ↦ f l + g r)) ⊓ (g i + N.inf f) := by
  intro N
  have h1 : N.inf (fun l ↦ f l + (nbr.erase l).inf g) =
      N.inf (fun l ↦ min (f l + g i) ((N.erase l).inf (fun r ↦ f l + g r))) := by
    refine Finset.inf_congr rfl fun l hl ↦ ?_
    rw [inf_erase_eq_min_inf_erase_erase nbr g hij (Finset.mem_erase.mp hl).1.symm, add_inf_withTop]
    congr 1; rw [add_comm (f l), ← inf_add_const (N.erase l) g (f l)]
    exact Finset.inf_congr rfl fun r _ ↦ add_comm _ _
  rw [h1, inf_min_withTop, (by rw [inf_add_const, add_comm] :
    N.inf (fun l ↦ f l + g i) = g i + N.inf f)]
  exact min_comm _ _

/-- Exact equivalence between the Yeung–Saad undirected marginal `yeungCbpUndirectedMarginal` and
the sum of opposite directed CBP marginals `cbpDirectedMarginal` at internal nodes `i ∉ {s, t}`
under non-degeneracy of the competing edge costs. -/
theorem Papers.arxiv_2405_10763.yeungCbpUndirectedMarginal_eq_cbpDirectedMarginal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (a b : V → V → WithTop ℝ) {j i : V}
    (hij : i ∈ G.neighborFinset j) (his : i ≠ s) (hit : i ≠ t)
    (hne : cbpDirectedCost G s a b i j ≠ cbpDirectedCost G t b a i j) :
    yeungCbpUndirectedMarginal G s t a b j i =
      cbpDirectedMarginal G s a b i j + cbpDirectedMarginal G t b a i j := by
  classical
  let N := (G.neighborFinset j).erase i
  let A := cbpDirectedCost G s a b i j
  let B := cbpDirectedCost G t b a i j
  let T := yeungCbpUndirectedThreshold G s t a b j i
  have hthresh1 : cbpDirectedThreshold G s a b i j = T ⊓ B := by
    simp only [cbpDirectedThreshold, his, ite_false, T, yeungCbpUndirectedThreshold, hit]
    rw [cbp_threshold_decomp (G.neighborFinset j) (fun l ↦ a l j) (fun k ↦ b k j) hij,
      ← (by simp [B, cbpDirectedCost, hit, N] : B = b i j + N.inf (fun l ↦ a l j)), inf_assoc]
  have hthresh2 : cbpDirectedThreshold G t b a i j = T ⊓ A := by
    simp only [cbpDirectedThreshold, hit, ite_false, T, yeungCbpUndirectedThreshold, his]
    have hle : ∀ f : V → V → WithTop ℝ, N.inf (fun l ↦ (N.erase l).inf (fun r ↦ f l r)) ≤
        N.inf (fun l ↦ (N.erase l).inf (fun r ↦ f r l)) := fun f ↦
      Finset.le_inf fun l hl ↦ Finset.le_inf fun r hr ↦
        (Finset.inf_le (Finset.mem_of_mem_erase hr)).trans
          (Finset.inf_le (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1.symm, hl⟩))
    rw [cbp_threshold_decomp (G.neighborFinset j) (fun l ↦ b l j) (fun k ↦ a k j) hij,
      (le_antisymm
        (by convert hle (fun l r ↦ b l j + a r j) using 2
            ext l; congr 1; ext r; exact add_comm _ _)
        (by convert hle (fun l r ↦ a l j + b r j) using 2
            ext l; congr 1; ext r; exact add_comm _ _) :
        N.inf (fun l ↦ (N.erase l).inf (fun r ↦ b l j + a r j)) =
          N.inf (fun l ↦ (N.erase l).inf (fun r ↦ a l j + b r j))),
      ← (by simp [A, cbpDirectedCost, his, N] : A = a i j + N.inf (fun k ↦ b k j)), inf_assoc]
  rw [yeungCbpUndirectedMarginal, cbpDirectedMarginal, cbpDirectedMarginal]
  change (if yeungCbpUndirectedCost G s t a b j i < T then 1 else 0) =
    (if A < cbpDirectedThreshold G s a b i j then 1 else 0) +
      (if B < cbpDirectedThreshold G t b a i j then 1 else 0)
  rw [(by simp [yeungCbpUndirectedCost, his, hit, A, B, cbpDirectedCost] :
      yeungCbpUndirectedCost G s t a b j i = A ⊓ B), hthresh1, hthresh2]
  rcases lt_trichotomy A B with hAB | hEq | hBA
  · rw [inf_eq_left.mpr hAB.le]; simp only [show ¬ (B < T ⊓ A) from
      fun h ↦ lt_asymm hAB (lt_inf_iff.mp h).2, ite_false, add_zero, show (A < T ⊓ B) ↔ (A < T)
      by simp [hAB]]
  · exact False.elim (hne hEq)
  · rw [inf_eq_right.mpr hBA.le]; simp only [show ¬ (A < T ⊓ B) from
      fun h ↦ lt_asymm hBA (lt_inf_iff.mp h).2, ite_false, zero_add, show (B < T ⊓ A) ↔ (B < T)
      by simp [hBA]]

end
