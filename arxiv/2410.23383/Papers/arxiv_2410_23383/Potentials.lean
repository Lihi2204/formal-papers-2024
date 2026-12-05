module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Elmasry, "Breaking the Bellman-Ford
   Shortest-Path Bound", arXiv:2410.23383, https://arxiv.org/abs/2410.23383. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2410_23383.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Shortest-Walk Potentials, Artificial Source `G'`, and Lemma 1 (`potentials`)

Finite Bellman-Ford shortest-walk potential engine and Lemma 1 (`\label{potentials}`,
`main.tex:271–296`) for Amr Elmasry, *"Breaking the Bellman-Ford Shortest-Path Bound"*
(`arXiv:2410.23383`, `main.tex`).

## Main definitions

- `Papers.arxiv_2410_23383.relaxStep`, `Papers.arxiv_2410_23383.shortestDistStep`, and
  `Papers.arxiv_2410_23383.shortestDist`: finite-graph shortest-walk potentials over any
  subdigraph `H ≤ G.digraph`.
- `Papers.arxiv_2410_23383.addTop`, `Papers.arxiv_2410_23383.capZero`, and
  `Papers.arxiv_2410_23383.deltaDist`: extended shortest-path distances `δ[x]` from the
  artificial source `s'` in `G'` (`main.tex:271–278`) and `min{δ[x], 0}`.

## Main results

- `shortestDist_triangle`, `le_shortestDist_of_feasible`, and
  `shortestDist_eq_of_feasible_attained`: triangle inequality, universality, and uniqueness of
  shortest-walk potentials.
- `lemma1_potentials` (`\label{potentials}`, `main.tex:275–296`): setting `d[x] = min{δ[x], 0}`
  yields nonnegative reduced weights on all arcs when `G` has no negative cycles.
- `capZero_deltaDist_eq_shortestDist`: equivalence of `min{δ[x], 0}` with zero-initialized
  shortest walks in `G`.
-/

public section

namespace Papers.arxiv_2410_23383

section ShortestDistEngine

variable {V : Type*} [Fintype V]

/-- One synchronous relaxation round over all arcs of subdigraph `H` on vertex potentials `f`. -/
noncomputable def relaxStep (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) (v : V) : ℝ := by
  classical
  exact Finset.univ.inf' ⟨v, Finset.mem_univ v⟩ fun u ↦
    if H.Adj u v then min (f v) (f u + G.weight u v) else f v

/-- `k` rounds of Bellman-Ford relaxation over `H` starting from initial potentials `f`. -/
noncomputable def shortestDistStep (G : WeightedDigraph V) (H : Digraph V)
    (f : V → ℝ) (k : ℕ) : V → ℝ :=
  (relaxStep G H)^[k] f

/-- Shortest-walk potential over `H` initialized with `f`, obtained after `Fintype.card V` rounds
of Bellman-Ford relaxation. -/
noncomputable def shortestDist (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) : V → ℝ :=
  shortestDistStep G H f (Fintype.card V)

/-- One relaxation step never increases a vertex potential. -/
theorem relaxStep_le_self (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) (v : V) :
    relaxStep G H f v ≤ f v := by
  classical
  have h := Finset.inf'_le
    (fun u ↦ if H.Adj u v then min (f v) (f u + G.weight u v) else f v)
    (Finset.mem_univ v)
  change relaxStep G H f v ≤ _ at h
  split_ifs at h
  · exact h.trans (min_le_left _ _)
  · exact h

/-- One relaxation step enforces `relaxStep G H f v ≤ f u + G.weight u v` along every arc of `H`. -/
theorem relaxStep_le_adj (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) {u v : V}
    (huv : H.Adj u v) : relaxStep G H f v ≤ f u + G.weight u v := by
  classical
  have h := Finset.inf'_le
    (fun x ↦ if H.Adj x v then min (f v) (f x + G.weight x v) else f v)
    (Finset.mem_univ u)
  change relaxStep G H f v ≤ _ at h
  simp only [huv, ↓reduceIte] at h
  exact h.trans (min_le_right _ _)

/-- Lower-bound characterization of `relaxStep`. -/
theorem le_relaxStep (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) {v : V} {c : ℝ}
    (hfv : c ≤ f v) (hstep : ∀ u : V, H.Adj u v → c ≤ f u + G.weight u v) :
    c ≤ relaxStep G H f v := by
  classical
  refine (Finset.le_inf'_iff ⟨v, Finset.mem_univ v⟩ _).mpr fun u _ ↦ ?_
  split_ifs with huv
  · exact le_min hfv (hstep u huv)
  · exact hfv

/-- `relaxStep G H f v` is attained either by `f v` or by `f u + G.weight u v` for some arc
`H.Adj u v`. -/
theorem relaxStep_eq_self_or_exists_adj (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ)
    (v : V) :
    relaxStep G H f v = f v ∨ ∃ u : V, H.Adj u v ∧ relaxStep G H f v = f u + G.weight u v := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' ⟨v, Finset.mem_univ v⟩
    (fun u ↦ if H.Adj u v then min (f v) (f u + G.weight u v) else f v)
  change relaxStep G H f v = _ at hu
  by_cases huv : H.Adj u v
  · simp only [huv, ↓reduceIte] at hu
    rcases le_total (f v) (f u + G.weight u v) with hle | hle
    · rw [min_eq_left hle] at hu
      exact Or.inl hu
    · rw [min_eq_right hle] at hu
      exact Or.inr ⟨u, huv, hu⟩
  · simp only [huv, ↓reduceIte] at hu
    exact Or.inl hu

/-- `shortestDistStep` is antitone in the number of relaxation rounds. -/
theorem shortestDistStep_le_of_le (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : V) :
    shortestDistStep G H f k₂ v ≤ shortestDistStep G H f k₁ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hstep : shortestDistStep G H f (k₁ + d + 1) v ≤ shortestDistStep G H f (k₁ + d) v := by
      simp only [shortestDistStep, Function.iterate_succ_apply']
      exact relaxStep_le_self G H _ v
    exact hstep.trans ih

/-- `shortestDistStep` never exceeds the initial potential `f`. -/
theorem shortestDistStep_le_init (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ)
    (k : ℕ) (v : V) : shortestDistStep G H f k v ≤ f v :=
  shortestDistStep_le_of_le G H f (Nat.zero_le k) v

/-- `shortestDist` never exceeds the initial potential `f`. -/
theorem shortestDist_le_init (G : WeightedDigraph V) (H : Digraph V) (f : V → ℝ) (v : V) :
    shortestDist G H f v ≤ f v :=
  shortestDistStep_le_init G H f (Fintype.card V) v

/-- After `k` relaxation rounds, `shortestDistStep G H f k v` is bounded above by the cost of
every `H`-walk of length at most `k` ending at `v`. -/
theorem shortestDistStep_le_walk (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y) (f : V → ℝ) :
    ∀ (k : ℕ) {u v : V} (p : DirectedWalk H u v), p.length ≤ k →
      shortestDistStep G H f k v ≤ f u + G.walkWeight (p.map hH)
  | 0, _, _, p, hlen => by
    cases p with
    | nil => simp [shortestDistStep]
    | cons _ _ => simp only [DirectedWalk.length_cons] at hlen; omega
  | k + 1, u, v, p, hlen => by
    by_cases hp0 : p.length = 0
    · cases p with
      | nil => simpa using shortestDistStep_le_init G H f (k + 1) u
      | cons _ _ => simp only [DirectedWalk.length_cons] at hp0; omega
    · obtain ⟨x, p', hxv, hp'len, hw⟩ := p.exists_snoc_of_pos (Nat.pos_of_ne_zero hp0)
      have hih := shortestDistStep_le_walk G H hH f k p' (by omega)
      have hrel : shortestDistStep G H f (k + 1) v ≤
          shortestDistStep G H f k x + G.weight x v := by
        simp only [shortestDistStep, Function.iterate_succ_apply']
        exact relaxStep_le_adj G H _ hxv
      have hwp : G.walkWeight (p.map hH) = G.walkWeight (p'.map hH) + G.weight x v := by
        rw [G.walkWeight_map_eq_weightAux hH p, G.walkWeight_map_eq_weightAux hH p']
        exact hw G.weight
      linarith

/-- Every value `shortestDistStep G H f k v` is attained by an `H`-walk of length at most `k`. -/
theorem shortestDistStep_exists_walk (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y) (f : V → ℝ) :
    ∀ (k : ℕ) (v : V),
      ∃ (u : V) (p : DirectedWalk H u v),
        p.length ≤ k ∧ shortestDistStep G H f k v = f u + G.walkWeight (p.map hH)
  | 0, v =>
    ⟨v, .nil, by simp only [DirectedWalk.length_nil, le_refl],
      by simp only [shortestDistStep, Function.iterate_zero_apply, DirectedWalk.map_nil,
        WeightedDigraph.walkWeight_nil, add_zero]⟩
  | k + 1, v => by
    have hstep : shortestDistStep G H f (k + 1) v =
        relaxStep G H (shortestDistStep G H f k) v := by
      simp only [shortestDistStep, Function.iterate_succ_apply']
    rcases relaxStep_eq_self_or_exists_adj G H (shortestDistStep G H f k) v with heq | ⟨x, hxv, heq⟩
    · obtain ⟨u, p, hplen, hpw⟩ := shortestDistStep_exists_walk G H hH f k v
      exact ⟨u, p, hplen.trans (Nat.le_succ k), by linarith⟩
    · obtain ⟨u, p, hplen, hpw⟩ := shortestDistStep_exists_walk G H hH f k x
      refine ⟨u, p.append (.single hxv), ?_, ?_⟩
      · simp only [DirectedWalk.length_append, DirectedWalk.length_single]
        omega
      · rw [DirectedWalk.map_append, G.walkWeight_append, DirectedWalk.map_single,
          G.walkWeight_single]
        linarith

/-- When `H` has no negative cycles in `G`, `shortestDist G H f` bounds every `H`-walk of
arbitrary length. -/
theorem shortestDist_le_walk (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y)
    (hcyc : ∀ (z : V) (c : DirectedWalk H z z), 0 < c.length → 0 ≤ G.walkWeight (c.map hH))
    (f : V → ℝ) {u v : V} (p : DirectedWalk H u v) :
    shortestDist G H f v ≤ f u + G.walkWeight (p.map hH) := by
  obtain ⟨q, _, hqlt, hqw⟩ := G.exists_nodup_walk_le_of_noNegativeCycle H hH hcyc p
  have hle : shortestDist G H f v ≤ f u + G.walkWeight (q.map hH) :=
    shortestDistStep_le_walk G H hH f (Fintype.card V) q (le_of_lt hqlt)
  linarith

/-- Every value `shortestDist G H f v` is attained by an `H`-walk of length at most
`Fintype.card V` ending at `v`. -/
theorem shortestDist_exists_walk_le_card (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y) (f : V → ℝ) (v : V) :
    ∃ (u : V) (p : DirectedWalk H u v),
      p.length ≤ Fintype.card V ∧ shortestDist G H f v = f u + G.walkWeight (p.map hH) :=
  shortestDistStep_exists_walk G H hH f (Fintype.card V) v

/-- Every value `shortestDist G H f v` is attained by an `H`-walk ending at `v`. -/
theorem shortestDist_exists_walk (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y) (f : V → ℝ) (v : V) :
    ∃ (u : V) (p : DirectedWalk H u v),
      shortestDist G H f v = f u + G.walkWeight (p.map hH) := by
  obtain ⟨u, p, _, hw⟩ := shortestDist_exists_walk_le_card G H hH f v
  exact ⟨u, p, hw⟩

/-- Triangle inequality for `shortestDist` when `H` has no negative cycles in `G`. -/
theorem shortestDist_triangle (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y)
    (hcyc : ∀ (z : V) (c : DirectedWalk H z z), 0 < c.length → 0 ≤ G.walkWeight (c.map hH))
    (f : V → ℝ) {u v : V} (huv : H.Adj u v) :
    shortestDist G H f v ≤ shortestDist G H f u + G.weight u v := by
  obtain ⟨w, p, hpw⟩ := shortestDist_exists_walk G H hH f u
  have hle := shortestDist_le_walk G H hH hcyc f (p.append (.single huv))
  rw [DirectedWalk.map_append, G.walkWeight_append, DirectedWalk.map_single,
    G.walkWeight_single] at hle
  linarith

/-- Universality: any potential `g ≤ f` satisfying the triangle inequality on `H` is bounded
above by `shortestDist G H f`. -/
theorem le_shortestDist_of_feasible (G : WeightedDigraph V) (H : Digraph V)
    (f g : V → ℝ) (hinit : ∀ v : V, g v ≤ f v)
    (htri : ∀ u v : V, H.Adj u v → g v ≤ g u + G.weight u v) :
    ∀ v : V, g v ≤ shortestDist G H f v := by
  suffices h : ∀ (k : ℕ) (v : V), g v ≤ shortestDistStep G H f k v from
    h (Fintype.card V)
  intro k
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro v
    have hstep : shortestDistStep G H f (k + 1) v =
        relaxStep G H (shortestDistStep G H f k) v := by
      simp only [shortestDistStep, Function.iterate_succ_apply']
    rw [hstep]
    refine le_relaxStep G H _ (ih v) fun u huv ↦ ?_
    linarith [htri u v huv, ih u]

/-- Uniqueness characterization of `shortestDist`: any potential `g` that is feasible (`g ≤ f`
and triangle inequality on `H`) and attained by `H`-walks equals `shortestDist G H f`. -/
theorem shortestDist_eq_of_feasible_attained (G : WeightedDigraph V) (H : Digraph V)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y)
    (hcyc : ∀ (z : V) (c : DirectedWalk H z z), 0 < c.length → 0 ≤ G.walkWeight (c.map hH))
    (f g : V → ℝ) (hinit : ∀ v : V, g v ≤ f v)
    (htri : ∀ u v : V, H.Adj u v → g v ≤ g u + G.weight u v)
    (hatt : ∀ v : V, ∃ (u : V) (p : DirectedWalk H u v),
      g v = f u + G.walkWeight (p.map hH)) :
    g = shortestDist G H f := by
  funext v
  apply le_antisymm
  · exact le_shortestDist_of_feasible G H f g hinit htri v
  · obtain ⟨u, p, hgv⟩ := hatt v
    rw [hgv]
    exact shortestDist_le_walk G H hH hcyc f p

end ShortestDistEngine

/-! ### Artificial Source `G'` and Lemma 1 (`\label{potentials}`, `main.tex:271–296`) -/

section Lemma1Potentials

variable {V : Type*} [Fintype V]

/-- Adding a finite real arc weight `w` to an extended tentative distance `x : WithTop ℝ`. -/
@[expose] def addTop (x : WithTop ℝ) (w : ℝ) : WithTop ℝ :=
  x.map (· + w)

/-- Adding to `⊤` gives `⊤`. -/
@[simp]
theorem addTop_top (w : ℝ) : addTop ⊤ w = ⊤ :=
  rfl

/-- Adding to a finite real `(r : ℝ)` gives `((r + w : ℝ) : WithTop ℝ)`. -/
@[simp]
theorem addTop_coe (r w : ℝ) : addTop (r : WithTop ℝ) w = ((r + w : ℝ) : WithTop ℝ) :=
  rfl

/-- `addTop` is monotone in its first argument. -/
theorem addTop_mono {a b : WithTop ℝ} (hab : a ≤ b) (w : ℝ) : addTop a w ≤ addTop b w := by
  cases a using WithTop.recTopCoe with
  | top =>
    cases b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe _ => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top _))
  | coe ra =>
    cases b using WithTop.recTopCoe with
    | top => exact le_top
    | coe rb =>
      rw [addTop_coe, addTop_coe, WithTop.coe_le_coe]
      linarith [WithTop.coe_le_coe.mp hab]

/-- Truncating an extended distance `δ[x] : WithTop ℝ` at `0`: `min{δ[x], 0}`
(`main.tex:272, 277`). -/
@[expose] def capZero : WithTop ℝ → ℝ
  | ⊤ => 0
  | (r : ℝ) => min r 0

/-- `capZero ⊤ = 0`. -/
@[simp]
theorem capZero_top : capZero ⊤ = 0 :=
  rfl

/-- `capZero (r : WithTop ℝ) = min r 0`. -/
@[simp]
theorem capZero_coe (r : ℝ) : capZero (r : WithTop ℝ) = min r 0 :=
  rfl

/-- `capZero x ≤ 0` for all `x : WithTop ℝ`. -/
theorem capZero_nonpos (x : WithTop ℝ) : capZero x ≤ 0 := by
  cases x using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe r => exact min_le_right r 0

/-- One relaxation step in `G'` over `WithTop ℝ`. -/
noncomputable def relaxStepTop (G : WeightedDigraph V) (f : V → WithTop ℝ) (v : V) :
    WithTop ℝ := by
  classical
  exact Finset.univ.inf' ⟨v, Finset.mem_univ v⟩ fun u ↦
    if G.digraph.Adj u v then min (f v) (addTop (f u) (G.weight u v)) else f v

/-- Initial distances from artificial source `s'` in `G'`: `0` at origins of negative arcs, `⊤`
elsewhere (`main.tex:271`). -/
noncomputable def deltaInit (G : WeightedDigraph V) (u : V) : WithTop ℝ := by
  classical
  exact if G.IsNegOrigin u then ((0 : ℝ) : WithTop ℝ) else ⊤

/-- Shortest-path distance `δ[x]` from the artificial source `s'` to `x` in `G'`
(`main.tex:271`). -/
noncomputable def deltaDist (G : WeightedDigraph V) : V → WithTop ℝ :=
  (relaxStepTop G)^[Fintype.card V] (deltaInit G)

private theorem relaxStepTop_le_self (G : WeightedDigraph V) (f : V → WithTop ℝ) (v : V) :
    relaxStepTop G f v ≤ f v := by
  classical
  have h := Finset.inf'_le
    (fun u ↦ if G.digraph.Adj u v then min (f v) (addTop (f u) (G.weight u v)) else f v)
    (Finset.mem_univ v)
  change relaxStepTop G f v ≤ _ at h
  split_ifs at h
  · exact h.trans (min_le_left _ _)
  · exact h

private theorem relaxStepTop_le_adj (G : WeightedDigraph V) (f : V → WithTop ℝ) {u v : V}
    (huv : G.digraph.Adj u v) : relaxStepTop G f v ≤ addTop (f u) (G.weight u v) := by
  classical
  have h := Finset.inf'_le
    (fun x ↦ if G.digraph.Adj x v then min (f v) (addTop (f x) (G.weight x v)) else f v)
    (Finset.mem_univ u)
  change relaxStepTop G f v ≤ _ at h
  simp only [huv, ↓reduceIte] at h
  exact h.trans (min_le_right _ _)

private theorem relaxStepTop_eq_self_or_exists_adj (G : WeightedDigraph V) (f : V → WithTop ℝ)
    (v : V) :
    relaxStepTop G f v = f v ∨
      ∃ u : V, G.digraph.Adj u v ∧ relaxStepTop G f v = addTop (f u) (G.weight u v) := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' ⟨v, Finset.mem_univ v⟩
    (fun u ↦ if G.digraph.Adj u v then min (f v) (addTop (f u) (G.weight u v)) else f v)
  change relaxStepTop G f v = _ at hu
  by_cases huv : G.digraph.Adj u v
  · simp only [huv, ↓reduceIte] at hu
    rcases le_total (f v) (addTop (f u) (G.weight u v)) with hle | hle
    · rw [min_eq_left hle] at hu
      exact Or.inl hu
    · rw [min_eq_right hle] at hu
      exact Or.inr ⟨u, huv, hu⟩
  · simp only [huv, ↓reduceIte] at hu
    exact Or.inl hu

private theorem deltaStep_le_init (G : WeightedDigraph V) :
    ∀ (k : ℕ) (v : V), (relaxStepTop G)^[k] (deltaInit G) v ≤ deltaInit G v
  | 0, _ => le_rfl
  | k + 1, v => by
    rw [Function.iterate_succ_apply']
    exact (relaxStepTop_le_self G _ v).trans (deltaStep_le_init G k v)

private theorem deltaStep_le_walk (G : WeightedDigraph V) :
    ∀ (k : ℕ) {u v : V} (p : DirectedWalk G.digraph u v),
      G.IsNegOrigin u → p.length ≤ k →
      (relaxStepTop G)^[k] (deltaInit G) v ≤ ((G.walkWeight p : ℝ) : WithTop ℝ)
  | 0, u, _, p, hu, hlen => by
    cases p with
    | nil =>
      classical
      simp only [Function.iterate_zero_apply, WeightedDigraph.walkWeight_nil, deltaInit, hu,
        ↓reduceIte]
      exact le_rfl
    | cons _ _ => simp only [DirectedWalk.length_cons] at hlen; omega
  | k + 1, u, v, p, hu, hlen => by
    by_cases hp0 : p.length = 0
    · cases p with
      | nil =>
        have h1 := deltaStep_le_init G (k + 1) u
        classical
        simp only [deltaInit, hu, ↓reduceIte] at h1
        simpa only [WeightedDigraph.walkWeight_nil] using h1
      | cons _ _ => simp only [DirectedWalk.length_cons] at hp0; omega
    · obtain ⟨x, p', hxv, hp'len, hw⟩ := p.exists_snoc_of_pos (Nat.pos_of_ne_zero hp0)
      have hih := deltaStep_le_walk G k p' hu (by omega)
      rw [Function.iterate_succ_apply']
      have h1 := relaxStepTop_le_adj G ((relaxStepTop G)^[k] (deltaInit G)) hxv
      have h2 := addTop_mono hih (G.weight x v)
      rw [addTop_coe] at h2
      have hwp : G.walkWeight p = G.walkWeight p' + G.weight x v := by
        rw [G.walkWeight_eq_weightAux p, G.walkWeight_eq_weightAux p']
        exact hw G.weight
      rw [hwp]
      exact h1.trans h2

private theorem deltaStep_exists_walk (G : WeightedDigraph V) :
    ∀ (k : ℕ) (v : V) (r : ℝ),
      (relaxStepTop G)^[k] (deltaInit G) v = (r : WithTop ℝ) →
      ∃ (u : V) (p : DirectedWalk G.digraph u v), G.IsNegOrigin u ∧ G.walkWeight p = r
  | 0, v, r, heq => by
    classical
    simp only [Function.iterate_zero_apply, deltaInit] at heq
    split_ifs at heq with hv
    · exact ⟨v, .nil, hv, by rw [G.walkWeight_nil]; exact WithTop.coe_inj.mp heq⟩
    · exact absurd heq WithTop.top_ne_coe
  | k + 1, v, r, heq => by
    rw [Function.iterate_succ_apply'] at heq
    rcases relaxStepTop_eq_self_or_exists_adj G ((relaxStepTop G)^[k] (deltaInit G)) v with
      hself | ⟨x, hxv, hadj⟩
    · exact deltaStep_exists_walk G k v r (hself.symm.trans heq)
    · rw [hadj] at heq
      cases hx : (relaxStepTop G)^[k] (deltaInit G) x using WithTop.recTopCoe with
      | top =>
        rw [hx, addTop_top] at heq
        exact absurd heq WithTop.top_ne_coe
      | coe rx =>
        rw [hx, addTop_coe] at heq
        obtain ⟨u, p, hu, hpw⟩ := deltaStep_exists_walk G k x rx hx
        refine ⟨u, p.append (.single hxv), hu, ?_⟩
        rw [G.walkWeight_append, G.walkWeight_single, hpw]
        exact WithTop.coe_inj.mp heq

/-- Any origin of a negative arc satisfies `δ[u] ≤ 0` (`main.tex:286`). -/
theorem deltaDist_le_zero_of_isNegOrigin (G : WeightedDigraph V) {u : V} (hu : G.IsNegOrigin u) :
    deltaDist G u ≤ ((0 : ℝ) : WithTop ℝ) := by
  have h := deltaStep_le_init G (Fintype.card V) u
  classical
  simpa only [deltaDist, deltaInit, hu, ↓reduceIte] using h

/-- When `G` has no negative cycles, `δ[v]` bounds the weight of every walk from any negative
origin `u` to `v`. -/
theorem deltaDist_le_walk (G : WeightedDigraph V) (hG : G.NoNegativeCycle) {u v : V}
    (hu : G.IsNegOrigin u) (p : DirectedWalk G.digraph u v) :
    deltaDist G v ≤ ((G.walkWeight p : ℝ) : WithTop ℝ) := by
  have hcyc : ∀ (z : V) (c : DirectedWalk G.digraph z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h)) := by
    intro z c hc
    rw [DirectedWalk.map_id]
    exact (G.noNegativeCycle_iff.mp hG) z c hc
  obtain ⟨q, _, hqlt, hqw⟩ := G.exists_nodup_walk_le_of_noNegativeCycle G.digraph (fun h ↦ h) hcyc p
  have hle := deltaStep_le_walk G (Fintype.card V) q hu (le_of_lt hqlt)
  rw [DirectedWalk.map_id, DirectedWalk.map_id] at hqw
  exact hle.trans (WithTop.coe_le_coe.mpr hqw)

/-- Every finite value `δ[v] = r` is realized by a walk in `G` from a negative origin to `v`. -/
theorem deltaDist_exists_walk_of_coe (G : WeightedDigraph V) {v : V} {r : ℝ}
    (h : deltaDist G v = (r : WithTop ℝ)) :
    ∃ (u : V) (p : DirectedWalk G.digraph u v), G.IsNegOrigin u ∧ G.walkWeight p = r :=
  deltaStep_exists_walk G (Fintype.card V) v r h

/-- Triangle inequality for `δ` in `G'` when `G` has no negative cycles (`main.tex:281`). -/
theorem deltaDist_triangle (G : WeightedDigraph V) (hG : G.NoNegativeCycle) {u v : V}
    (huv : G.digraph.Adj u v) : deltaDist G v ≤ addTop (deltaDist G u) (G.weight u v) := by
  cases hu : deltaDist G u using WithTop.recTopCoe with
  | top =>
    rw [addTop_top]
    exact le_top
  | coe ru =>
    obtain ⟨s, p, hs, hpw⟩ := deltaDist_exists_walk_of_coe G hu
    rw [addTop_coe]
    have hle := deltaDist_le_walk G hG hs (p.append (.single huv))
    rw [G.walkWeight_append, G.walkWeight_single, hpw] at hle
    exact hle

/-- **Lemma 1 (`\label{potentials}`, `main.tex:275–296`)**: on any finite weighted digraph `G`
with no negative cycles, setting `d[x] = min{δ[x], 0}` (where `δ[x]` is the shortest-path
distance in `G'` from the artificial source `s'`) makes all reduced arc weights nonnegative. -/
theorem lemma1_potentials (G : WeightedDigraph V) (hG : G.NoNegativeCycle) :
    (G.reweight (fun x ↦ capZero (deltaDist G x))).AllNonneg := by
  rw [WeightedDigraph.allNonneg_iff]
  intro u v huv
  simp only [WeightedDigraph.reweight_weight]
  have htri := deltaDist_triangle G hG huv
  cases hu : deltaDist G u using WithTop.recTopCoe with
  | top =>
    have hw : 0 ≤ G.weight u v := by
      by_contra hneg
      push Not at hneg
      have hle := deltaDist_le_zero_of_isNegOrigin G ((G.isNegOrigin_iff u).mpr ⟨v, huv, hneg⟩)
      rw [hu] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top 0))
    have hdv : capZero (deltaDist G v) ≤ 0 := capZero_nonpos _
    rw [capZero_top]
    linarith
  | coe ru =>
    rw [hu, addTop_coe] at htri
    by_cases hru : ru ≤ 0
    · cases hv : deltaDist G v using WithTop.recTopCoe with
      | top =>
        rw [hv] at htri
        exact absurd htri (not_le_of_gt (WithTop.coe_lt_top _))
      | coe rv =>
        rw [hv, WithTop.coe_le_coe] at htri
        rw [capZero_coe, capZero_coe, min_eq_left hru]
        by_cases hrv : rv ≤ 0
        · rw [min_eq_left hrv]; linarith
        · push Not at hrv; rw [min_eq_right hrv.le]; linarith
    · push Not at hru
      have hw : 0 ≤ G.weight u v := by
        by_contra hneg
        push Not at hneg
        have hle := deltaDist_le_zero_of_isNegOrigin G ((G.isNegOrigin_iff u).mpr ⟨v, huv, hneg⟩)
        rw [hu, WithTop.coe_le_coe] at hle
        linarith
      rw [capZero_coe, min_eq_right hru.le]
      have hdv : capZero (deltaDist G v) ≤ 0 := capZero_nonpos _
      linarith

/-- Truncated artificial-source distance `min{δ[x], 0}` coincides with the shortest walk ending
at `x` from any vertex initialized to `0`. -/
theorem capZero_deltaDist_eq_shortestDist (G : WeightedDigraph V) (hG : G.NoNegativeCycle) (x : V) :
    capZero (deltaDist G x) = shortestDist G G.digraph (fun _ ↦ 0) x := by
  have hcyc : ∀ (z : V) (c : DirectedWalk G.digraph z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h)) := by
    intro z c hc
    rw [DirectedWalk.map_id]
    exact (G.noNegativeCycle_iff.mp hG) z c hc
  apply le_antisymm
  · refine le_shortestDist_of_feasible G G.digraph (fun _ ↦ 0)
      (fun y ↦ capZero (deltaDist G y)) (fun y ↦ capZero_nonpos _) ?_ x
    intro u v huv
    have hnn := (WeightedDigraph.allNonneg_iff _).mp (lemma1_potentials G hG) u v huv
    simp only [WeightedDigraph.reweight_weight] at hnn
    linarith
  · cases hx : deltaDist G x using WithTop.recTopCoe with
    | top =>
      rw [capZero_top]
      exact shortestDist_le_init G G.digraph (fun _ ↦ 0) x
    | coe rx =>
      rw [capZero_coe]
      refine le_min ?_ (shortestDist_le_init G G.digraph (fun _ ↦ 0) x)
      obtain ⟨_, p, _, hpw⟩ := deltaDist_exists_walk_of_coe G hx
      have hle := shortestDist_le_walk G G.digraph (fun h ↦ h) hcyc (fun _ ↦ 0) p
      rw [DirectedWalk.map_id, zero_add, hpw] at hle
      exact hle

end Lemma1Potentials

end Papers.arxiv_2410_23383
