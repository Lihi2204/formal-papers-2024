module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Mirabel
   Mendoza-Cadena, "On Mixed Cages of Girth 6", arXiv:2401.14768,
   https://arxiv.org/abs/2401.14768v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14768.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinite Family of Girth-6 Mixed Graphs (`arXiv:2401.14768v3`, Section 3)

This module formalizes Section 3 (`sec:family_girth_6`, `arxiv-OnMixedCages.tex:182-326`) of
Gabriela Araujo-Pardo and Mirabel Mendoza-Cadena, *On Mixed Cages of Girth 6*
(`arXiv:2401.14768v3`), using `MixedGraph.IsMixedRegular`, `MixedGraph.IsMixedRegularOfGirth`,
and `MixedGraph.mixedCageOrder`:

- The bipartite circulant mixed graphs $C_m$ and $C_x$ (`bipartiteJumpMixedGraph`, `lineDigraphC`
  on `LineFiberVertex q m`, `pointDigraphC` on `PointFiberVertex q x`), proving **Lemma 3**
  (`lem:digraph_Cm_is_mixed graph`, `arxiv-OnMixedCages.tex:238-240`): for prime $q \ge 3$ with
  $p = (q - 1)/2$ odd, $C_m$ and $C_x$ are $[(p+1)/2, 0; 6]$-mixed graphs.
- Basic structural properties of the biaffine plane incidence graph $B_q$ (`biaffineGraph`):
  order $2 q^2$, $q$-regularity, absence of $4$-cycles, existence of a $6$-cycle for prime
  $q \ge 3$, and extended girth $6$.
- The infinite family $G_{p, q}$ (`biaffineMixedGraph`, `Gpq`) of order $4 q^2$ obtained from two
  copies of $B_q$ linked by the arcs of $C_m$ and $C_x$, proving **Theorem 4**
  (`thm:family_is_mixed_cage`, `arxiv-OnMixedCages.tex:259-261`, odd $p$), **Corollary 5**
  (`arxiv-OnMixedCages.tex:282-284`, even $p$), and **Corollary 6**
  (`arxiv-OnMixedCages.tex:287-289`, where $n[z, r; g] \le 4 q^2$ is a typographical placeholder
  for $n[(p + 1)/2, q; 6] \le 4 q^2$; together with Corollary 5, this yields
  $n[\lceil p / 2 \rceil, q; 6] \le 4 q^2$, specializing to $q = 3, p = 1$ and $q = 5, p = 2$).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_14768

open Finset Function SimpleGraph TauCeti

/-! ### 1. Bipartite Circulant Mixed Graphs $C_m$ and $C_x$ -/

/-- Arc relation of the bipartite circulant digraph on `Bool × ZMod q` with jump parameter `k`:
- original-to-copy (`false → true`): shifts by `j ∈ {0, ..., k - 1}`;
- copy-to-original (`true → false`): shifts by `j ∈ {1, ..., k}`. -/
def bipartiteJumpArc (q k : ℕ) (u v : Bool × ZMod q) : Prop :=
  match u.1, v.1 with
  | false, true => ∃ j : ℕ, j < k ∧ v.2 = u.2 + (j : ZMod q)
  | true, false => ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ v.2 = u.2 + (j : ZMod q)
  | _, _ => False

/-- Definitional unfolding of `bipartiteJumpArc`. -/
lemma bipartiteJumpArc_def (q k : ℕ) (u v : Bool × ZMod q) :
    bipartiteJumpArc q k u v =
      match u.1, v.1 with
      | false, true => ∃ j : ℕ, j < k ∧ v.2 = u.2 + (j : ZMod q)
      | true, false => ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ v.2 = u.2 + (j : ZMod q)
      | _, _ => False := by rfl

/-- Original-to-copy arc characterization for `bipartiteJumpArc`. -/
@[simp]
theorem bipartiteJumpArc_false_true (q k : ℕ) (a b : ZMod q) :
    bipartiteJumpArc q k (false, a) (true, b) ↔ ∃ j : ℕ, j < k ∧ b = a + (j : ZMod q) := by rfl

/-- Copy-to-original arc characterization for `bipartiteJumpArc`. -/
@[simp]
theorem bipartiteJumpArc_true_false (q k : ℕ) (a b : ZMod q) :
    bipartiteJumpArc q k (true, a) (false, b) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ b = a + (j : ZMod q) := by rfl

/-- No arcs exist between two original vertices in `bipartiteJumpArc`. -/
@[simp]
theorem bipartiteJumpArc_false_false (q k : ℕ) (a b : ZMod q) :
    bipartiteJumpArc q k (false, a) (false, b) ↔ False := by rfl

/-- No arcs exist between two copy vertices in `bipartiteJumpArc`. -/
@[simp]
theorem bipartiteJumpArc_true_true (q k : ℕ) (a b : ZMod q) :
    bipartiteJumpArc q k (true, a) (true, b) ↔ False := by rfl

/-- Decidability of `bipartiteJumpArc`. -/
instance instDecidableRelBipartiteJumpArc (q k : ℕ) : DecidableRel (bipartiteJumpArc q k) :=
  fun u v ↦ by
    cases u with
    | mk c₁ a =>
      cases v with
      | mk c₂ b =>
        cases c₁ <;> cases c₂
        · exact decidable_of_iff False (bipartiteJumpArc_false_false q k a b).symm
        · exact decidable_of_iff (∃ j : ℕ, j < k ∧ b = a + (j : ZMod q))
            (bipartiteJumpArc_false_true q k a b).symm
        · exact decidable_of_iff (∃ j < k + 1, 1 ≤ j ∧ b = a + (j : ZMod q)) <| by
            rw [bipartiteJumpArc_true_false]
            exact ⟨fun ⟨j, hj, hj1, hb⟩ ↦ ⟨j, hj1, Nat.lt_succ_iff.mp hj, hb⟩,
              fun ⟨j, hj1, hjk, hb⟩ ↦ ⟨j, Nat.lt_succ_iff.mpr hjk, hj1, hb⟩⟩
        · exact decidable_of_iff False (bipartiteJumpArc_true_true q k a b).symm

/-- Every arc of `bipartiteJumpArc` connects distinct sides of `Bool`. -/
theorem bipartiteJumpArc_fst_ne {q k : ℕ} {u v : Bool × ZMod q}
    (h : bipartiteJumpArc q k u v) : u.1 ≠ v.1 := by
  rcases u with ⟨c₁, a⟩
  rcases v with ⟨c₂, b⟩
  cases c₁ <;> cases c₂ <;> simp at h ⊢

private lemma natCast_zmod_ne_zero_of_pos_of_lt {q n : ℕ} (hpos : 0 < n) (hlt : n < q) :
    (n : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h0
  have hle : q ≤ n := Nat.le_of_dvd hpos hdvd
  omega

private lemma natCast_zmod_inj_of_lt {q a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have : NeZero q := ⟨by omega⟩
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  exact hval

/-- Asymmetry of `bipartiteJumpArc` whenever `2 * k ≤ q`. -/
theorem bipartiteJumpArc_asymm {q k : ℕ} (hk : 2 * k ≤ q) {u v : Bool × ZMod q}
    (huv : bipartiteJumpArc q k u v) : ¬ bipartiteJumpArc q k v u := by
  intro hvu
  rcases u with ⟨c₁, a⟩
  rcases v with ⟨c₂, b⟩
  cases c₁ <;> cases c₂
  · simp at huv
  · rw [bipartiteJumpArc_false_true] at huv
    rw [bipartiteJumpArc_true_false] at hvu
    obtain ⟨j, hj, hb⟩ := huv
    obtain ⟨l, hl1, hlk, ha⟩ := hvu
    have hsum : ((j + l : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add]
      have : a = a + ((j : ZMod q) + (l : ZMod q)) := by
        rw [← add_assoc, ← hb]; exact ha
      simpa using (eq_sub_iff_add_eq.mpr this.symm).symm
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hsum
  · rw [bipartiteJumpArc_true_false] at huv
    rw [bipartiteJumpArc_false_true] at hvu
    obtain ⟨l, hl1, hlk, hb⟩ := huv
    obtain ⟨j, hj, ha⟩ := hvu
    have hsum : ((l + j : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add]
      have : a = a + ((l : ZMod q) + (j : ZMod q)) := by
        rw [← add_assoc, ← hb]; exact ha
      simpa using (eq_sub_iff_add_eq.mpr this.symm).symm
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hsum
  · simp at huv

/-- The bipartite circulant mixed graph on `Bool × ZMod q` with no digons and arc relation
`bipartiteJumpArc q k`. -/
def bipartiteJumpMixedGraph (q k : ℕ) (hk : 2 * k ≤ q) : MixedGraph (Bool × ZMod q) where
  digon := ⊥
  arc := bipartiteJumpArc q k
  arc_asymm := fun _ _ h ↦ bipartiteJumpArc_asymm hk h
  disjoint_digon_arc := fun _ _ hd ↦ hd.elim

/-- Definitional unfolding of `bipartiteJumpMixedGraph`. -/
lemma bipartiteJumpMixedGraph_def (q k : ℕ) (hk : 2 * k ≤ q) :
    bipartiteJumpMixedGraph q k hk =
      ⟨⊥, bipartiteJumpArc q k, fun _ _ h ↦ bipartiteJumpArc_asymm hk h,
        fun _ _ hd ↦ hd.elim⟩ := by rfl

/-- Digon subgraph of `bipartiteJumpMixedGraph` is empty. -/
@[simp]
theorem bipartiteJumpMixedGraph_digon (q k : ℕ) (hk : 2 * k ≤ q) :
    (bipartiteJumpMixedGraph q k hk).digon = ⊥ := by rfl

/-- Arc relation of `bipartiteJumpMixedGraph`. -/
@[simp]
theorem bipartiteJumpMixedGraph_arc (q k : ℕ) (hk : 2 * k ≤ q) (u v : Bool × ZMod q) :
    (bipartiteJumpMixedGraph q k hk).arc u v ↔ bipartiteJumpArc q k u v := by rfl

/-- Decidability of digon adjacency in `bipartiteJumpMixedGraph`. -/
instance instDecidableRelBipartiteJumpMixedGraphDigonAdj (q k : ℕ) (hk : 2 * k ≤ q) :
    DecidableRel (bipartiteJumpMixedGraph q k hk).digon.Adj :=
  inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Bool × ZMod q)).Adj)

/-- Decidability of arc adjacency in `bipartiteJumpMixedGraph`. -/
instance instDecidableRelBipartiteJumpMixedGraphArc (q k : ℕ) (hk : 2 * k ≤ q) :
    DecidableRel (bipartiteJumpMixedGraph q k hk).arc :=
  inferInstanceAs (DecidableRel (bipartiteJumpArc q k))

/-- Vertex fiber `{[m, b], [m', b']}` over slope `m : ZMod q` in $B_q \cup B'_q$. -/
abbrev LineFiberVertex (q : ℕ) (m : ZMod q) := {v : Bool × (ZMod q × ZMod q) // v.2.1 = m}

/-- Canonical bijection identifying the slope fiber `LineFiberVertex q m` with `Bool × ZMod q`. -/
def lineFiberEquiv (q : ℕ) (m : ZMod q) : LineFiberVertex q m ≃ Bool × ZMod q where
  toFun v := (v.1.1, v.1.2.2)
  invFun w := ⟨(w.1, (m, w.2)), rfl⟩
  left_inv v := by rcases v with ⟨⟨c, m', b⟩, hm⟩; simp only at hm; subst hm; rfl
  right_inv _ := rfl

/-- Evaluation of `lineFiberEquiv`. -/
@[simp] theorem lineFiberEquiv_apply (q : ℕ) (m : ZMod q) (v : LineFiberVertex q m) :
    lineFiberEquiv q m v = (v.1.1, v.1.2.2) := by rfl

/-- Inverse evaluation of `lineFiberEquiv`. -/
@[simp] theorem lineFiberEquiv_symm_apply (q : ℕ) (m : ZMod q) (w : Bool × ZMod q) :
    (lineFiberEquiv q m).symm w = ⟨(w.1, (m, w.2)), rfl⟩ := by rfl

/-- The line-class bipartite circulant mixed graph $C_m$ on the slope fiber `LineFiberVertex q m`,
defined by pulling back `bipartiteJumpMixedGraph q k hk` along `lineFiberEquiv q m`. -/
def lineDigraphC (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) : MixedGraph (LineFiberVertex q m) where
  digon := (bipartiteJumpMixedGraph q k hk).digon.comap (lineFiberEquiv q m)
  arc u v := (bipartiteJumpMixedGraph q k hk).arc (lineFiberEquiv q m u) (lineFiberEquiv q m v)
  arc_asymm _ _ h := (bipartiteJumpMixedGraph q k hk).arc_asymm h
  disjoint_digon_arc _ _ hd ha := (bipartiteJumpMixedGraph q k hk).disjoint_digon_arc hd ha

/-- Definitional unfolding of `lineDigraphC`. -/
lemma lineDigraphC_def (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) :
    lineDigraphC q k hk m =
      ⟨(bipartiteJumpMixedGraph q k hk).digon.comap (lineFiberEquiv q m),
        fun u v ↦
          (bipartiteJumpMixedGraph q k hk).arc (lineFiberEquiv q m u) (lineFiberEquiv q m v),
        fun _ _ h ↦ (bipartiteJumpMixedGraph q k hk).arc_asymm h,
        fun _ _ hd ha ↦ (bipartiteJumpMixedGraph q k hk).disjoint_digon_arc hd ha⟩ := by rfl

/-- Digon subgraph of `lineDigraphC` is empty. -/
@[simp] theorem lineDigraphC_digon (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) :
    (lineDigraphC q k hk m).digon = ⊥ := by ext u v; simp [lineDigraphC_def]

/-- Arc relation of `lineDigraphC`. -/
@[simp] theorem lineDigraphC_arc (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q)
    (u v : LineFiberVertex q m) :
    (lineDigraphC q k hk m).arc u v ↔
      bipartiteJumpArc q k (u.1.1, u.1.2.2) (v.1.1, v.1.2.2) := by rfl

/-- Decidability of digon adjacency in `lineDigraphC`. -/
instance instDecidableRelLineDigraphCDigonAdj (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) :
    DecidableRel (lineDigraphC q k hk m).digon.Adj := fun u v ↦
  inferInstanceAs (Decidable ((bipartiteJumpMixedGraph q k hk).digon.Adj
    (lineFiberEquiv q m u) (lineFiberEquiv q m v)))

/-- Decidability of arc adjacency in `lineDigraphC`. -/
instance instDecidableRelLineDigraphCArc (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) :
    DecidableRel (lineDigraphC q k hk m).arc := fun u v ↦
  inferInstanceAs (Decidable ((bipartiteJumpMixedGraph q k hk).arc
    (lineFiberEquiv q m u) (lineFiberEquiv q m v)))

/-- Mixed-graph isomorphism from `lineDigraphC q k hk m` to `bipartiteJumpMixedGraph q k hk`. -/
def lineDigraphCIso (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q) :
    (lineDigraphC q k hk m).Iso (bipartiteJumpMixedGraph q k hk) where
  toEquiv := lineFiberEquiv q m
  map_digon_iff' := .rfl
  map_arc_iff' := .rfl

/-- Evaluation of `lineDigraphCIso`. -/
@[simp] theorem lineDigraphCIso_apply (q k : ℕ) (hk : 2 * k ≤ q) (m : ZMod q)
    (v : LineFiberVertex q m) : lineDigraphCIso q k hk m v = (v.1.1, v.1.2.2) := by rfl

/-- Vertex fiber `{(x, y), (x', y')}` over abscissa `x : ZMod q` in $B_q \cup B'_q$. -/
abbrev PointFiberVertex (q : ℕ) (x : ZMod q) := {v : Bool × (ZMod q × ZMod q) // v.2.1 = x}

/-- Canonical bijection identifying the abscissa fiber `PointFiberVertex q x` with
`Bool × ZMod q`. -/
def pointFiberEquiv (q : ℕ) (x : ZMod q) : PointFiberVertex q x ≃ Bool × ZMod q where
  toFun v := (v.1.1, v.1.2.2)
  invFun w := ⟨(w.1, (x, w.2)), rfl⟩
  left_inv v := by rcases v with ⟨⟨c, x', y⟩, hx⟩; simp only at hx; subst hx; rfl
  right_inv _ := rfl

/-- Evaluation of `pointFiberEquiv`. -/
@[simp] theorem pointFiberEquiv_apply (q : ℕ) (x : ZMod q) (v : PointFiberVertex q x) :
    pointFiberEquiv q x v = (v.1.1, v.1.2.2) := by rfl

/-- Inverse evaluation of `pointFiberEquiv`. -/
@[simp] theorem pointFiberEquiv_symm_apply (q : ℕ) (x : ZMod q) (w : Bool × ZMod q) :
    (pointFiberEquiv q x).symm w = ⟨(w.1, (x, w.2)), rfl⟩ := by rfl

/-- The point-class bipartite circulant mixed graph $C_x$ on the abscissa fiber
`PointFiberVertex q x`, defined by pulling back `bipartiteJumpMixedGraph q k hk` along
`pointFiberEquiv q x`. -/
def pointDigraphC (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) : MixedGraph (PointFiberVertex q x) where
  digon := (bipartiteJumpMixedGraph q k hk).digon.comap (pointFiberEquiv q x)
  arc u v := (bipartiteJumpMixedGraph q k hk).arc (pointFiberEquiv q x u) (pointFiberEquiv q x v)
  arc_asymm _ _ h := (bipartiteJumpMixedGraph q k hk).arc_asymm h
  disjoint_digon_arc _ _ hd ha := (bipartiteJumpMixedGraph q k hk).disjoint_digon_arc hd ha

/-- Definitional unfolding of `pointDigraphC`. -/
lemma pointDigraphC_def (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) :
    pointDigraphC q k hk x =
      ⟨(bipartiteJumpMixedGraph q k hk).digon.comap (pointFiberEquiv q x),
        fun u v ↦
          (bipartiteJumpMixedGraph q k hk).arc (pointFiberEquiv q x u) (pointFiberEquiv q x v),
        fun _ _ h ↦ (bipartiteJumpMixedGraph q k hk).arc_asymm h,
        fun _ _ hd ha ↦ (bipartiteJumpMixedGraph q k hk).disjoint_digon_arc hd ha⟩ := by rfl

/-- Digon subgraph of `pointDigraphC` is empty. -/
@[simp] theorem pointDigraphC_digon (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) :
    (pointDigraphC q k hk x).digon = ⊥ := by ext u v; simp [pointDigraphC_def]

/-- Arc relation of `pointDigraphC`. -/
@[simp] theorem pointDigraphC_arc (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q)
    (u v : PointFiberVertex q x) :
    (pointDigraphC q k hk x).arc u v ↔
      bipartiteJumpArc q k (u.1.1, u.1.2.2) (v.1.1, v.1.2.2) := by rfl

/-- Decidability of digon adjacency in `pointDigraphC`. -/
instance instDecidableRelPointDigraphCDigonAdj (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) :
    DecidableRel (pointDigraphC q k hk x).digon.Adj := fun u v ↦
  inferInstanceAs (Decidable ((bipartiteJumpMixedGraph q k hk).digon.Adj
    (pointFiberEquiv q x u) (pointFiberEquiv q x v)))

/-- Decidability of arc adjacency in `pointDigraphC`. -/
instance instDecidableRelPointDigraphCArc (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) :
    DecidableRel (pointDigraphC q k hk x).arc := fun u v ↦
  inferInstanceAs (Decidable ((bipartiteJumpMixedGraph q k hk).arc
    (pointFiberEquiv q x u) (pointFiberEquiv q x v)))

/-- Mixed-graph isomorphism from `pointDigraphC q k hk x` to `bipartiteJumpMixedGraph q k hk`. -/
def pointDigraphCIso (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q) :
    (pointDigraphC q k hk x).Iso (bipartiteJumpMixedGraph q k hk) where
  toEquiv := pointFiberEquiv q x
  map_digon_iff' := .rfl
  map_arc_iff' := .rfl

/-- Evaluation of `pointDigraphCIso`. -/
@[simp] theorem pointDigraphCIso_apply (q k : ℕ) (hk : 2 * k ≤ q) (x : ZMod q)
    (v : PointFiberVertex q x) : pointDigraphCIso q k hk x v = (v.1.1, v.1.2.2) := by rfl

private lemma card_filter_bipartiteJumpArc_out (q k : ℕ) [NeZero q] (hk : 2 * k ≤ q)
    [DecidableRel (bipartiteJumpArc q k)] (u : Bool × ZMod q) :
    (Finset.univ.filter fun v ↦ bipartiteJumpArc q k u v).card = k := by
  rcases u with ⟨c, a⟩
  cases c
  · have hcard : (Finset.univ.filter fun v ↦ bipartiteJumpArc q k (false, a) v).card =
        (Finset.range k).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ (true, a + (j : ZMod q))) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipartiteJumpArc_false_true]
        exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < k := Finset.mem_range.mp hj₁
        have h2 : j₂ < k := Finset.mem_range.mp hj₂
        exact natCast_zmod_inj_of_lt (by omega) (by omega) (add_left_cancel (Prod.mk.inj heq).2)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with ⟨c₂, b⟩
        cases c₂
        · simp at hv
        · rw [bipartiteJumpArc_false_true] at hv
          obtain ⟨j, hj, rfl⟩ := hv
          exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    rw [hcard, Finset.card_range]
  · have hcard : (Finset.univ.filter fun v ↦ bipartiteJumpArc q k (true, a) v).card =
        (Finset.Icc 1 k).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ (false, a + (j : ZMod q))) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipartiteJumpArc_true_false]
        have hj' := Finset.mem_Icc.mp hj
        exact ⟨j, hj'.1, hj'.2, rfl⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_Icc.mp hj₁
        have h2 := Finset.mem_Icc.mp hj₂
        exact natCast_zmod_inj_of_lt (by omega) (by omega) (add_left_cancel (Prod.mk.inj heq).2)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with ⟨c₂, b⟩
        cases c₂
        · rw [bipartiteJumpArc_true_false] at hv
          obtain ⟨j, hj1, hjk, rfl⟩ := hv
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, rfl⟩
        · simp at hv
    rw [hcard, Nat.card_Icc]
    omega

private lemma card_filter_bipartiteJumpArc_in (q k : ℕ) [NeZero q] (hk : 2 * k ≤ q)
    [DecidableRel (bipartiteJumpArc q k)] (v : Bool × ZMod q) :
    (Finset.univ.filter fun u ↦ bipartiteJumpArc q k u v).card = k := by
  rcases v with ⟨c, b⟩
  cases c
  · have hcard : (Finset.univ.filter fun u ↦ bipartiteJumpArc q k u (false, b)).card =
        (Finset.Icc 1 k).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ (true, b - (j : ZMod q))) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipartiteJumpArc_true_false]
        have hj' := Finset.mem_Icc.mp hj
        exact ⟨j, hj'.1, hj'.2, by ring⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_Icc.mp hj₁
        have h2 := Finset.mem_Icc.mp hj₂
        exact natCast_zmod_inj_of_lt (by omega) (by omega)
          (sub_right_injective (Prod.mk.inj heq).2)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases u with ⟨c₁, a⟩
        cases c₁
        · simp at hu
        · rw [bipartiteJumpArc_true_false] at hu
          obtain ⟨j, hj1, hjk, hb⟩ := hu
          refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, ?_⟩
          exact Prod.ext rfl (by simp [hb])
    rw [hcard, Nat.card_Icc]
    omega
  · have hcard : (Finset.univ.filter fun u ↦ bipartiteJumpArc q k u (true, b)).card =
        (Finset.range k).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ (false, b - (j : ZMod q))) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipartiteJumpArc_false_true]
        exact ⟨j, Finset.mem_range.mp hj, by ring⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < k := Finset.mem_range.mp hj₁
        have h2 : j₂ < k := Finset.mem_range.mp hj₂
        exact natCast_zmod_inj_of_lt (by omega) (by omega)
          (sub_right_injective (Prod.mk.inj heq).2)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases u with ⟨c₁, a⟩
        cases c₁
        · rw [bipartiteJumpArc_false_true] at hu
          obtain ⟨j, hj, hb⟩ := hu
          refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
          exact Prod.ext rfl (by simp [hb])
        · simp at hu
    rw [hcard, Finset.card_range]

/-- Every vertex of `bipartiteJumpMixedGraph q k hk` has `k` in-arcs, `k` out-arcs, and `0`
digons whenever `q ≠ 0` and `2 * k ≤ q`. -/
theorem isMixedRegular_bipartiteJumpMixedGraph (q k : ℕ) [NeZero q] (hk : 2 * k ≤ q) :
    (bipartiteJumpMixedGraph q k hk).IsMixedRegular k 0 := by
  rw [MixedGraph.isMixedRegular_iff]
  intro v
  refine ⟨?_, ?_, ?_⟩
  · simp only [MixedGraph.inArcDegree_def, bipartiteJumpMixedGraph_arc]
    exact card_filter_bipartiteJumpArc_in q k hk v
  · simp only [MixedGraph.outArcDegree_def, bipartiteJumpMixedGraph_arc]
    exact card_filter_bipartiteJumpArc_out q k hk v
  · simp [MixedGraph.digonDegree_def]

private lemma bipartiteJump_walk_shift_sum {q k : ℕ} {hk : 2 * k ≤ q}
    {u v : Bool × ZMod q}
    (p : ArrowWalk (bipartiteJumpMixedGraph q k hk).toDigraph.AdjHom u v) :
    ∃ nF nT s : ℕ,
      nF + nT = p.length ∧
      (if u.1 then 1 else 0) + nF = (if v.1 then 1 else 0) + nT ∧
      nT ≤ s ∧
      s ≤ nF * (k - 1) + nT * k ∧
      v.2 = u.2 + (s : ZMod q) := by
  induction p with
  | nil =>
    exact ⟨0, 0, 0, rfl, by simp, le_rfl, by simp, by simp⟩
  | @cons w x p' e ih =>
    obtain ⟨nF, nT, s, hlen, hpar, hlo, hhi, hsum⟩ := ih
    have hadj : bipartiteJumpArc q k w x := by
      have h := (MixedGraph.toDigraph_adj (bipartiteJumpMixedGraph q k hk) w x).mp e.down
      rcases h with hd | ha
      · exact hd.elim
      · exact ha
    rcases w with ⟨cw, aw⟩
    rcases x with ⟨cx, ax⟩
    simp only at hsum
    cases cw <;> cases cx
    · simp at hadj
    · rw [bipartiteJumpArc_false_true] at hadj
      obtain ⟨j, hj, hax⟩ := hadj
      refine ⟨nF + 1, nT, s + j, ?_, ?_, ?_, ?_, ?_⟩
      · change nF + 1 + nT = ArrowWalk.length p' + 1; omega
      · simp at hpar ⊢; omega
      · omega
      · have hjle : j ≤ k - 1 := by omega
        calc s + j ≤ nF * (k - 1) + nT * k + (k - 1) := by omega
          _ = (nF + 1) * (k - 1) + nT * k := by ring
      · simp only [Nat.cast_add]
        rw [hax, hsum, add_assoc]
    · rw [bipartiteJumpArc_true_false] at hadj
      obtain ⟨l, hl1, hlk, hax⟩ := hadj
      refine ⟨nF, nT + 1, s + l, ?_, ?_, ?_, ?_, ?_⟩
      · change nF + (nT + 1) = ArrowWalk.length p' + 1; omega
      · simp at hpar ⊢; omega
      · omega
      · calc s + l ≤ nF * (k - 1) + nT * k + k := by omega
          _ = nF * (k - 1) + (nT + 1) * k := by ring
      · simp only [Nat.cast_add]
        rw [hax, hsum, add_assoc]
    · simp at hadj

/-- Every closed walk of positive length in `bipartiteJumpMixedGraph q k hk` has length at least
`6` whenever `4 * k ≤ q + 1`. -/
theorem six_le_length_of_closed_walk_bipartiteJump {q k : ℕ} (hk : 2 * k ≤ q)
    (h4k : 4 * k ≤ q + 1) {v : Bool × ZMod q}
    (c : ArrowWalk (bipartiteJumpMixedGraph q k hk).toDigraph.AdjHom v v)
    (hc : 0 < c.length) : 6 ≤ c.length := by
  obtain ⟨nF, nT, s, hlen, hpar, hlo, hhi, hsum⟩ := bipartiteJump_walk_shift_sum c
  have hFT : nF = nT := by omega
  have hpos : 1 ≤ nT := by omega
  have hs_pos : 0 < s := by omega
  have hs_zero : (s : ZMod q) = 0 := by
    have h0 : v.2 + (s : ZMod q) = v.2 + 0 := by rw [add_zero]; exact hsum.symm
    exact add_left_cancel h0
  have hq_le : q ≤ s := Nat.le_of_dvd hs_pos ((ZMod.natCast_eq_zero_iff s q).mp hs_zero)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    simp at hhi
    omega
  have hnT_ge : 3 ≤ nT := by
    by_contra hlt
    have hnT_le : nT ≤ 2 := by omega
    have hmul : nT * (k - 1) + nT * k ≤ 2 * (k - 1) + 2 * k := by
      have h1 : nT * (k - 1) ≤ 2 * (k - 1) := Nat.mul_le_mul_right _ hnT_le
      have h2 : nT * k ≤ 2 * k := Nat.mul_le_mul_right _ hnT_le
      omega
    rw [hFT] at hhi
    omega
  omega

/-- Lower bound `6 ≤ mixedEgirth` for `bipartiteJumpMixedGraph q k hk` when `4 * k ≤ q + 1`. -/
theorem six_le_mixedEgirth_bipartiteJumpMixedGraph {q k : ℕ} (hk : 2 * k ≤ q)
    (h4k : 4 * k ≤ q + 1) : (6 : ℕ∞) ≤ (bipartiteJumpMixedGraph q k hk).mixedEgirth := by
  rw [MixedGraph.le_mixedEgirth_iff]
  intro v c hc
  exact Nat.cast_le.mpr (six_le_length_of_closed_walk_bipartiteJump hk h4k c hc.pos_length)

private lemma zmod_eq_of_natCast_lt {q a b : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    (a : ZMod q) ≠ (b : ZMod q) :=
  fun h ↦ hne (natCast_zmod_inj_of_lt ha hb h)

/-- Explicit 6-cycle in `bipartiteJumpMixedGraph` when `q = 2 * p + 1` with `p` odd and
`k = (p + 1) / 2`. -/
theorem mixedEgirth_bipartiteJumpMixedGraph_eq_six (q p : ℕ) (hq : q = 2 * p + 1) (hp : Odd p) :
    (bipartiteJumpMixedGraph q ((p + 1) / 2) (by omega)).mixedEgirth = 6 := by
  set k := (p + 1) / 2
  have hk : 2 * k ≤ q := by omega
  have h4k : 4 * k ≤ q + 1 := by omega
  refine le_antisymm ?_ (six_le_mixedEgirth_bipartiteJumpMixedGraph hk h4k)
  obtain ⟨r, rfl⟩ := hp
  set X := bipartiteJumpMixedGraph q k hk
  have hk_eq : k = r + 1 := by omega
  have hq_eq : q = 4 * r + 3 := by omega
  let v0 : Bool × ZMod q := (false, (0 : ZMod q))
  let v1 : Bool × ZMod q := (true, (r : ZMod q))
  let v2 : Bool × ZMod q := (false, ((2 * r + 1 : ℕ) : ZMod q))
  let v3 : Bool × ZMod q := (true, ((3 * r + 1 : ℕ) : ZMod q))
  let v4 : Bool × ZMod q := (false, ((4 * r + 2 : ℕ) : ZMod q))
  let v5 : Bool × ZMod q := (true, ((4 * r + 2 : ℕ) : ZMod q))
  have e01 : X.toDigraph.Adj v0 v1 := Or.inr ⟨r, by omega, by simp [v0, v1]⟩
  have e12 : X.toDigraph.Adj v1 v2 :=
    Or.inr ⟨r + 1, by omega, by omega, by dsimp [v1, v2]; push_cast; ring⟩
  have e23 : X.toDigraph.Adj v2 v3 :=
    Or.inr ⟨r, by omega, by dsimp [v2, v3]; push_cast; ring⟩
  have e34 : X.toDigraph.Adj v3 v4 :=
    Or.inr ⟨r + 1, by omega, by omega, by dsimp [v3, v4]; push_cast; ring⟩
  have e45 : X.toDigraph.Adj v4 v5 := Or.inr ⟨0, by omega, by simp [v4, v5]⟩
  have e50 : X.toDigraph.Adj v5 v0 := by
    refine Or.inr ⟨1, le_rfl, by omega, ?_⟩
    have hq0 : ((4 * r + 3 : ℕ) : ZMod q) = 0 := by rw [← hq_eq, ZMod.natCast_self]
    have hcast : ((4 * r + 2 : ℕ) : ZMod q) + (1 : ℕ) = ((4 * r + 3 : ℕ) : ZMod q) := by
      push_cast; ring
    dsimp [v5, v0]; rw [hcast, hq0]
  let c : ArrowWalk X.toDigraph.AdjHom v0 v0 :=
    (((((ArrowWalk.nil v0).cons ⟨e01⟩).cons ⟨e12⟩).cons ⟨e23⟩).cons ⟨e34⟩).cons ⟨e45⟩ |>.cons ⟨e50⟩
  have hlen : c.length = 6 := rfl
  have hverts : c.vertices = [v0, v1, v2, v3, v4, v5, v0] := by simp [c]
  have hnd : [v1, v2, v3, v4, v5, v0].Nodup := by
    have h20 : ((2 * r + 1 : ℕ) : ZMod q) ≠ ((0 : ℕ) : ZMod q) :=
      zmod_eq_of_natCast_lt (by omega) (by omega) (by omega)
    have h40 : ((4 * r + 2 : ℕ) : ZMod q) ≠ ((0 : ℕ) : ZMod q) :=
      zmod_eq_of_natCast_lt (by omega) (by omega) (by omega)
    simp only [Nat.cast_zero] at h20 h40
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, v0, v1, v2, v3, v4, v5, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, not_false_eq_true, and_self]
    exact ⟨⟨zmod_eq_of_natCast_lt (by omega) (by omega) (by omega),
        zmod_eq_of_natCast_lt (by omega) (by omega) (by omega)⟩,
      ⟨zmod_eq_of_natCast_lt (by omega) (by omega) (by omega), h20⟩,
      zmod_eq_of_natCast_lt (by omega) (by omega) (by omega), h40⟩
  have hcyc : X.IsMixedCycle c := by
    rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hverts]; exact hnd
  simpa [hlen] using hcyc.mixedEgirth_le_length

private lemma odd_prime_eq_two_mul_add_one {q : ℕ} (hq_prime : Nat.Prime q) (hq : 3 ≤ q) :
    q = 2 * ((q - 1) / 2) + 1 := by
  have hodd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    rcases hq_prime.eq_two_or_odd with h2 | h1
    · exact (hne2 h2).elim
    · exact h1
  omega

/-- For prime `q ≥ 3` and `p = (q - 1) / 2` odd, `bipartiteJumpMixedGraph q ((p + 1) / 2)` is a
`[(p + 1) / 2, 0; 6]`-mixed graph. -/
theorem isMixedParamGraph_bipartiteJumpMixedGraph_odd (q p : ℕ) [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) (hp_eq : p = (q - 1) / 2) (hp : Odd p) :
    (bipartiteJumpMixedGraph q ((p + 1) / 2) (by omega)).IsMixedRegularOfGirth
      ((p + 1) / 2) 0 6 := by
  have hq_eq : q = 2 * p + 1 := by
    rw [hp_eq]
    exact odd_prime_eq_two_mul_add_one (Fact.out : Nat.Prime q) hq
  have : NeZero q := ⟨by omega⟩
  rw [MixedGraph.isMixedRegularOfGirth_iff]
  refine ⟨isMixedRegular_bipartiteJumpMixedGraph q ((p + 1) / 2) (by omega), ?_⟩
  exact (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by omega)).mpr
    (mixedEgirth_bipartiteJumpMixedGraph_eq_six q p hq_eq hp)

/-- For prime `q ≥ 3` and `p = (q - 1) / 2` odd, $C_m$ is a `[(p + 1) / 2, 0; 6]`-mixed graph
(`arXiv:2401.14768v3`, Section 3, Lemma 3, `arxiv-OnMixedCages.tex:238-240`). -/
theorem lemma_digraph_Cm_is_mixed_graph (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Odd p) (m : ZMod q) :
    (lineDigraphC q ((p + 1) / 2) (by omega) m).IsMixedRegularOfGirth ((p + 1) / 2) 0 6 :=
  (MixedGraph.Iso.isMixedRegularOfGirth_iff (lineDigraphCIso q ((p + 1) / 2) (by omega) m)).mp
    (isMixedParamGraph_bipartiteJumpMixedGraph_odd q p hq hp_eq hp)

/-- For prime `q ≥ 3` and `p = (q - 1) / 2` odd, $C_x$ is a `[(p + 1) / 2, 0; 6]`-mixed graph
(`arXiv:2401.14768v3`, Section 3, Lemma 3, `arxiv-OnMixedCages.tex:238-240`). -/
theorem lemma_digraph_Cx_is_mixed_graph (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Odd p) (x : ZMod q) :
    (pointDigraphC q ((p + 1) / 2) (by omega) x).IsMixedRegularOfGirth ((p + 1) / 2) 0 6 :=
  (MixedGraph.Iso.isMixedRegularOfGirth_iff (pointDigraphCIso q ((p + 1) / 2) (by omega) x)).mp
    (isMixedParamGraph_bipartiteJumpMixedGraph_odd q p hq hp_eq hp)

/-! ### 2. Structural Properties of the Biaffine Graph $B_q$ -/

/-- The biaffine graph over any finite field `K` has order `2 * (Fintype.card K) ^ 2`. -/
theorem card_biaffineVertex_field (K : Type*) [Fintype K] :
    Fintype.card (BiaffineVertex K) = 2 * Fintype.card K ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- The biaffine graph over `ZMod q` has order `2 * q ^ 2`. -/
theorem card_biaffineVertex (q : ℕ) [NeZero q] :
    Fintype.card (BiaffineVertex (ZMod q)) = 2 * q ^ 2 := by
  rw [card_biaffineVertex_field, ZMod.card]

/-- Every vertex of `biaffineGraph K` over a finite field `K` has degree `Fintype.card K`. -/
theorem biaffineGraph_regular (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (biaffineGraph K).IsRegularOfDegree (Fintype.card K) := by
  intro v
  rw [SimpleGraph.degree]
  rcases v with ⟨x, y⟩ | ⟨m, b⟩
  · have hcard : ((biaffineGraph K).neighborFinset (Sum.inl (x, y))).card =
        (Finset.univ : Finset K).card := by
      symm
      refine Finset.card_bij (fun m _ ↦ Sum.inr (m, y - m * x)) ?_ ?_ ?_
      · intro m _
        rw [SimpleGraph.mem_neighborFinset, biaffineGraph_adj_inl_inr]
        ring
      · intro m₁ _ m₂ _ h
        exact (Prod.mk.inj (Sum.inr.inj h)).1
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases w with ⟨x', y'⟩ | ⟨m, b⟩
        · exact (biaffineGraph_adj_inl_inl _ _).mp hw |>.elim
        · rw [biaffineGraph_adj_inl_inr] at hw
          exact ⟨m, Finset.mem_univ m, congrArg Sum.inr (Prod.ext rfl (by simp [hw]))⟩
    rw [hcard, Finset.card_univ]
  · have hcard : ((biaffineGraph K).neighborFinset (Sum.inr (m, b))).card =
        (Finset.univ : Finset K).card := by
      symm
      refine Finset.card_bij (fun x _ ↦ Sum.inl (x, m * x + b)) ?_ ?_ ?_
      · intro x _
        rw [SimpleGraph.mem_neighborFinset, biaffineGraph_adj_inr_inl]
      · intro x₁ _ x₂ _ h
        exact (Prod.mk.inj (Sum.inl.inj h)).1
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases w with ⟨x, y⟩ | ⟨m', b'⟩
        · rw [biaffineGraph_adj_inr_inl] at hw
          exact ⟨x, Finset.mem_univ x, congrArg Sum.inl (Prod.ext rfl hw.symm)⟩
        · exact (biaffineGraph_adj_inr_inr _ _).mp hw |>.elim
    rw [hcard, Finset.card_univ]

/-- The biaffine graph $B_q$ over `ZMod q` (for prime `q`) is `q`-regular. -/
theorem biaffineGraph_zmod_regular (q : ℕ) [Fact (Nat.Prime q)] :
    (biaffineGraph (ZMod q)).IsRegularOfDegree q := by
  simpa [ZMod.card] using biaffineGraph_regular (ZMod q)

private lemma biaffineGraph_adj_eq_of_same_x {K : Type*} [Field K] {x y₁ y₂ : K}
    {w : BiaffineVertex K}
    (h1 : (biaffineGraph K).Adj (Sum.inl (x, y₁)) w)
    (h2 : (biaffineGraph K).Adj (Sum.inl (x, y₂)) w) : y₁ = y₂ := by
  rcases w with ⟨x', y'⟩ | ⟨m, b⟩
  · exact (biaffineGraph_adj_inl_inl _ _).mp h1 |>.elim
  · rw [biaffineGraph_adj_inl_inr] at h1 h2
    rw [h1, h2]

private lemma biaffineGraph_adj_eq_of_same_m {K : Type*} [Field K] {m b₁ b₂ : K}
    {w : BiaffineVertex K}
    (h1 : (biaffineGraph K).Adj (Sum.inr (m, b₁)) w)
    (h2 : (biaffineGraph K).Adj (Sum.inr (m, b₂)) w) : b₁ = b₂ := by
  rcases w with ⟨x, y⟩ | ⟨m', b'⟩
  · rw [biaffineGraph_adj_inr_inl] at h1 h2
    exact add_left_cancel (h1.symm.trans h2)
  · exact (biaffineGraph_adj_inr_inr _ _).mp h1 |>.elim

private lemma biaffineGraph_no_K22 {K : Type*} [Field K] {x₁ y₁ x₂ y₂ m₁ b₁ m₂ b₂ : K}
    (hp : (x₁, y₁) ≠ (x₂, y₂)) (hl : (m₁, b₁) ≠ (m₂, b₂))
    (h11 : (biaffineGraph K).Adj (Sum.inl (x₁, y₁)) (Sum.inr (m₁, b₁)))
    (h12 : (biaffineGraph K).Adj (Sum.inl (x₁, y₁)) (Sum.inr (m₂, b₂)))
    (h21 : (biaffineGraph K).Adj (Sum.inl (x₂, y₂)) (Sum.inr (m₁, b₁)))
    (h22 : (biaffineGraph K).Adj (Sum.inl (x₂, y₂)) (Sum.inr (m₂, b₂))) : False := by
  rw [biaffineGraph_adj_inl_inr] at h11 h12 h21 h22
  have hmul : (m₁ - m₂) * (x₁ - x₂) = 0 := by
    have heq1 : m₁ * x₁ + b₁ = m₂ * x₁ + b₂ := h11.symm.trans h12
    have heq2 : m₁ * x₂ + b₁ = m₂ * x₂ + b₂ := h21.symm.trans h22
    linear_combination heq1 - heq2
  rcases mul_eq_zero.mp hmul with hm | hx
  · have hm' : m₁ = m₂ := sub_eq_zero.mp hm
    subst hm'
    have hb : b₁ = b₂ := add_left_cancel (h11.symm.trans h12)
    exact hl (Prod.ext rfl hb)
  · have hx' : x₁ = x₂ := sub_eq_zero.mp hx
    subst hx'
    have hy : y₁ = y₂ := h11.trans h21.symm
    exact hp (Prod.ext rfl hy)

private lemma biaffineGraph_walk_isRight_parity {K : Type*} [Field K]
    {u v : BiaffineVertex K} (p : (biaffineGraph K).Walk u v) :
    v.isRight = if p.length % 2 = 0 then u.isRight else !u.isRight := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hflip : b.isRight = !a.isRight := by
      rcases a with ⟨x, y⟩ | ⟨m, b₀⟩ <;> rcases b with ⟨x', y'⟩ | ⟨m', b'⟩ <;> simp at hab ⊢
    rw [ih, hflip, SimpleGraph.Walk.length_cons]
    by_cases h : q.length % 2 = 0
    · have h1 : (q.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (q.length + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma biaffineGraph_no_four_tuple {K : Type*} [Field K]
    {v0 v1 v2 v3 : BiaffineVertex K}
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (h01 : (biaffineGraph K).Adj v0 v1) (h12 : (biaffineGraph K).Adj v1 v2)
    (h23 : (biaffineGraph K).Adj v2 v3) (h30 : (biaffineGraph K).Adj v3 v0) : False := by
  rcases v0 with ⟨x0, y0⟩ | ⟨m0, b0⟩
  · rcases v1 with ⟨_, _⟩ | ⟨m1, b1⟩
    · exact (biaffineGraph_adj_inl_inl _ _).mp h01
    · rcases v2 with ⟨x2, y2⟩ | ⟨_, _⟩
      · rcases v3 with ⟨_, _⟩ | ⟨m3, b3⟩
        · exact (biaffineGraph_adj_inl_inl _ _).mp h23
        · exact biaffineGraph_no_K22
            (fun h ↦ h02 (congrArg Sum.inl h)) (fun h ↦ h13 (congrArg Sum.inr h))
            h01 h30.symm h12.symm h23
      · exact (biaffineGraph_adj_inr_inr _ _).mp h12
  · rcases v1 with ⟨x1, y1⟩ | ⟨_, _⟩
    · rcases v2 with ⟨_, _⟩ | ⟨m2, b2⟩
      · exact (biaffineGraph_adj_inl_inl _ _).mp h12
      · rcases v3 with ⟨x3, y3⟩ | ⟨_, _⟩
        · exact biaffineGraph_no_K22
            (fun h ↦ h13 (congrArg Sum.inl h)) (fun h ↦ h02 (congrArg Sum.inr h))
            h01.symm h12 h30 h23.symm
        · exact (biaffineGraph_adj_inr_inr _ _).mp h23
    · exact (biaffineGraph_adj_inr_inr _ _).mp h01

/-- The biaffine graph over any field `K` contains no 4-cycle. -/
theorem biaffineGraph_no_four_cycle {K : Type*} [Field K] {v : BiaffineVertex K}
    (c : (biaffineGraph K).Walk v v) (hc : c.IsCycle) : c.length ≠ 4 := by
  intro hlen
  match c with
  | .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))) =>
    have hnd := hc.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact biaffineGraph_no_four_tuple (Ne.symm hnd.2.1.2) hnd.1.2.1 h01 h12 h23 h30

/-- The biaffine graph over any field `K` has extended girth at least `6`. -/
theorem six_le_egirth_biaffineGraph (K : Type*) [Field K] :
    (6 : ℕ∞) ≤ (biaffineGraph K).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hne4 : c.length ≠ 4 := biaffineGraph_no_four_cycle c hc
  have heven : c.length % 2 = 0 := by
    have hpar := biaffineGraph_walk_isRight_parity c
    by_contra hodd
    simp [hodd] at hpar
    cases v <;> simp at hpar
  exact_mod_cast (by omega : 6 ≤ c.length)

/-- For prime `q ≥ 3`, the biaffine graph $B_q$ contains an explicit 6-cycle. -/
theorem biaffineGraph_exists_six_cycle (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    ∃ (v : BiaffineVertex (ZMod q)) (c : (biaffineGraph (ZMod q)).Walk v v),
      c.IsCycle ∧ c.length = 6 := by
  have h2ne : (2 : ZMod q) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_pos_of_lt (q := q) (n := 2) (by omega) (by omega)
  have h1ne : (1 : ZMod q) ≠ 0 := one_ne_zero
  have h01 : (0 : ZMod q) ≠ 1 := h1ne.symm
  have h02 : (0 : ZMod q) ≠ 2 := h2ne.symm
  have h12 : (1 : ZMod q) ≠ 2 := fun h ↦ h1ne (by linear_combination h.symm)
  have h2inv_ne : ((2 : ZMod q)⁻¹) ≠ 0 := inv_ne_zero h2ne
  have hm1_ne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr h1ne
  let p0 : BiaffineVertex (ZMod q) := Sum.inl (0, 0)
  let l0 : BiaffineVertex (ZMod q) := Sum.inr (0, 0)
  let p1 : BiaffineVertex (ZMod q) := Sum.inl (1, 0)
  let l1 : BiaffineVertex (ZMod q) := Sum.inr (1, -1)
  let p2 : BiaffineVertex (ZMod q) := Sum.inl (2, 1)
  let l2 : BiaffineVertex (ZMod q) := Sum.inr (2⁻¹, 0)
  have a0 : (biaffineGraph (ZMod q)).Adj p0 l0 := by simp [p0, l0]
  have a1 : (biaffineGraph (ZMod q)).Adj l0 p1 := by simp [l0, p1]
  have a2 : (biaffineGraph (ZMod q)).Adj p1 l1 := by simp [p1, l1]
  have a3 : (biaffineGraph (ZMod q)).Adj l1 p2 := by
    simp only [l1, p2, biaffineGraph_adj_inr_inl]; ring
  have a4 : (biaffineGraph (ZMod q)).Adj p2 l2 := by
    simp only [p2, l2, biaffineGraph_adj_inl_inr, add_zero]
    exact (inv_mul_cancel₀ h2ne).symm
  have a5 : (biaffineGraph (ZMod q)).Adj l2 p0 := by simp [l2, p0]
  let c : (biaffineGraph (ZMod q)).Walk p0 p0 :=
    .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))
  refine ⟨p0, c, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp [c], ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    simp [c, p0, l0, p1, l1, p2, l2,
      h01, h01.symm, h02, h02.symm, h12, h12.symm,
      h2inv_ne.symm, hm1_ne, hm1_ne.symm]
  · simp [c, p0, l0, p1, l1, p2, l2,
      h01, h01.symm, h02.symm, h12, h12.symm,
      h2inv_ne.symm, hm1_ne, hm1_ne.symm]

/-- For prime `q ≥ 3`, the biaffine graph $B_q$ has extended girth `6`. -/
theorem egirth_biaffineGraph (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    (biaffineGraph (ZMod q)).egirth = 6 := by
  refine le_antisymm ?_ (six_le_egirth_biaffineGraph (ZMod q))
  obtain ⟨v, c, hc, hlen⟩ := biaffineGraph_exists_six_cycle q hq
  simpa [hlen] using hc.egirth_le_length

/-! ### 3. The Infinite Mixed Graph Family $G_{p, q}$ -/

/-- Vertex type of the mixed graph family $G_{p, q}$: two copies (`false` for $B_q$ and `true`
for $B'_q$) of `BiaffineVertex (ZMod q)`. -/
abbrev BiaffineFamilyVertex (q : ℕ) := Bool × BiaffineVertex (ZMod q)

/-- Order of $G_{p, q}$ is `4 * q ^ 2`. -/
theorem card_biaffineFamilyVertex (q : ℕ) [NeZero q] :
    Fintype.card (BiaffineFamilyVertex q) = 4 * q ^ 2 := by
  simp only [BiaffineFamilyVertex, Fintype.card_prod, Fintype.card_bool, card_biaffineVertex]
  ring

/-- Order of $G_{1, 3}$ is `36`. -/
theorem card_biaffineFamilyVertex_three : Fintype.card (BiaffineFamilyVertex 3) = 36 := by
  rw [card_biaffineFamilyVertex]
  norm_num

/-- Undirected digon subgraph of $G_{p, q}$: disjoint union of two copies of $B_q$. -/
def biaffineFamilyDigon (q : ℕ) [Fact (Nat.Prime q)] :
    SimpleGraph (BiaffineFamilyVertex q) where
  Adj u v := u.1 = v.1 ∧ (biaffineGraph (ZMod q)).Adj u.2 v.2
  symm := ⟨fun _ _ ⟨hc, ha⟩ ↦ ⟨hc.symm, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨_, ha⟩ ↦ ha.ne rfl⟩

/-- Definitional unfolding of `biaffineFamilyDigon`. -/
lemma biaffineFamilyDigon_def (q : ℕ) [Fact (Nat.Prime q)] :
    biaffineFamilyDigon q =
      { Adj := fun u v ↦ u.1 = v.1 ∧ (biaffineGraph (ZMod q)).Adj u.2 v.2
        symm := ⟨fun _ _ ⟨hc, ha⟩ ↦ ⟨hc.symm, ha.symm⟩⟩
        loopless := ⟨fun _ ⟨_, ha⟩ ↦ ha.ne rfl⟩ } := by rfl

/-- Adjacency characterization for `biaffineFamilyDigon`. -/
@[simp]
theorem biaffineFamilyDigon_adj (q : ℕ) [Fact (Nat.Prime q)]
    (u v : BiaffineFamilyVertex q) :
    (biaffineFamilyDigon q).Adj u v ↔
      u.1 = v.1 ∧ (biaffineGraph (ZMod q)).Adj u.2 v.2 := by rfl

/-- Decidability of adjacency in `biaffineFamilyDigon`. -/
instance instDecidableRelBiaffineFamilyDigonAdj (q : ℕ) [Fact (Nat.Prime q)] :
    DecidableRel (biaffineFamilyDigon q).Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ (biaffineGraph (ZMod q)).Adj u.2 v.2)
    (biaffineFamilyDigon_adj q u v).symm

/-- Arc relation of $G_{p, q}$: connects points sharing `x` via $C_x$ and lines sharing `m` via
$C_m$. -/
def biaffineFamilyArc (q k : ℕ) (u v : BiaffineFamilyVertex q) : Prop :=
  match u.2, v.2 with
  | Sum.inl (x₁, y₁), Sum.inl (x₂, y₂) =>
      x₁ = x₂ ∧ bipartiteJumpArc q k (u.1, y₁) (v.1, y₂)
  | Sum.inr (m₁, b₁), Sum.inr (m₂, b₂) =>
      m₁ = m₂ ∧ bipartiteJumpArc q k (u.1, b₁) (v.1, b₂)
  | _, _ => False

/-- Definitional unfolding of `biaffineFamilyArc`. -/
lemma biaffineFamilyArc_def (q k : ℕ) (u v : BiaffineFamilyVertex q) :
    biaffineFamilyArc q k u v =
      match u.2, v.2 with
      | Sum.inl (x₁, y₁), Sum.inl (x₂, y₂) =>
          x₁ = x₂ ∧ bipartiteJumpArc q k (u.1, y₁) (v.1, y₂)
      | Sum.inr (m₁, b₁), Sum.inr (m₂, b₂) =>
          m₁ = m₂ ∧ bipartiteJumpArc q k (u.1, b₁) (v.1, b₂)
      | _, _ => False := by rfl

/-- Point-to-point arc characterization for `biaffineFamilyArc`. -/
@[simp]
theorem biaffineFamilyArc_inl_inl (q k : ℕ) (c₁ c₂ : Bool) (x₁ y₁ x₂ y₂ : ZMod q) :
    biaffineFamilyArc q k (c₁, Sum.inl (x₁, y₁)) (c₂, Sum.inl (x₂, y₂)) ↔
      x₁ = x₂ ∧ bipartiteJumpArc q k (c₁, y₁) (c₂, y₂) := by rfl

/-- Line-to-line arc characterization for `biaffineFamilyArc`. -/
@[simp]
theorem biaffineFamilyArc_inr_inr (q k : ℕ) (c₁ c₂ : Bool) (m₁ b₁ m₂ b₂ : ZMod q) :
    biaffineFamilyArc q k (c₁, Sum.inr (m₁, b₁)) (c₂, Sum.inr (m₂, b₂)) ↔
      m₁ = m₂ ∧ bipartiteJumpArc q k (c₁, b₁) (c₂, b₂) := by rfl

/-- No arcs exist from a point to a line in `biaffineFamilyArc`. -/
@[simp]
theorem biaffineFamilyArc_inl_inr (q k : ℕ) (c₁ c₂ : Bool) (p l : ZMod q × ZMod q) :
    biaffineFamilyArc q k (c₁, Sum.inl p) (c₂, Sum.inr l) ↔ False := by rfl

/-- No arcs exist from a line to a point in `biaffineFamilyArc`. -/
@[simp]
theorem biaffineFamilyArc_inr_inl (q k : ℕ) (c₁ c₂ : Bool) (l p : ZMod q × ZMod q) :
    biaffineFamilyArc q k (c₁, Sum.inr l) (c₂, Sum.inl p) ↔ False := by rfl

/-- Decidability of `biaffineFamilyArc`. -/
instance instDecidableRelBiaffineFamilyArc (q k : ℕ) :
    DecidableRel (biaffineFamilyArc q k) :=
  fun u v ↦ by
    rcases u with ⟨c₁, ⟨x₁, y₁⟩ | ⟨m₁, b₁⟩⟩ <;> rcases v with ⟨c₂, ⟨x₂, y₂⟩ | ⟨m₂, b₂⟩⟩
    · exact decidable_of_iff (x₁ = x₂ ∧ bipartiteJumpArc q k (c₁, y₁) (c₂, y₂))
        (biaffineFamilyArc_inl_inl q k c₁ c₂ x₁ y₁ x₂ y₂).symm
    · exact decidable_of_iff False (biaffineFamilyArc_inl_inr q k c₁ c₂ (x₁, y₁) (m₂, b₂)).symm
    · exact decidable_of_iff False (biaffineFamilyArc_inr_inl q k c₁ c₂ (m₁, b₁) (x₂, y₂)).symm
    · exact decidable_of_iff (m₁ = m₂ ∧ bipartiteJumpArc q k (c₁, b₁) (c₂, b₂))
        (biaffineFamilyArc_inr_inr q k c₁ c₂ m₁ b₁ m₂ b₂).symm

private lemma biaffineFamilyArc_fst_ne {q k : ℕ} {u v : BiaffineFamilyVertex q}
    (h : biaffineFamilyArc q k u v) : u.1 ≠ v.1 := by
  rcases u with ⟨c₁, ⟨x₁, y₁⟩ | ⟨m₁, b₁⟩⟩ <;> rcases v with ⟨c₂, ⟨x₂, y₂⟩ | ⟨m₂, b₂⟩⟩
  · exact bipartiteJumpArc_fst_ne h.2
  · exact h.elim
  · exact h.elim
  · exact bipartiteJumpArc_fst_ne h.2

/-- Asymmetry of `biaffineFamilyArc` whenever `2 * k ≤ q`. -/
theorem biaffineFamilyArc_asymm {q k : ℕ} (hk : 2 * k ≤ q)
    {u v : BiaffineFamilyVertex q} (huv : biaffineFamilyArc q k u v) :
    ¬ biaffineFamilyArc q k v u := by
  intro hvu
  rcases u with ⟨c₁, ⟨x₁, y₁⟩ | ⟨m₁, b₁⟩⟩ <;> rcases v with ⟨c₂, ⟨x₂, y₂⟩ | ⟨m₂, b₂⟩⟩
  · exact bipartiteJumpArc_asymm hk huv.2 hvu.2
  · exact huv.elim
  · exact huv.elim
  · exact bipartiteJumpArc_asymm hk huv.2 hvu.2

/-- Disjointness of `biaffineFamilyDigon` and `biaffineFamilyArc`. -/
theorem biaffineFamilyDigon_disjoint_arc {q k : ℕ} [Fact (Nat.Prime q)]
    {u v : BiaffineFamilyVertex q}
    (hd : (biaffineFamilyDigon q).Adj u v) (ha : biaffineFamilyArc q k u v) : False :=
  biaffineFamilyArc_fst_ne ha hd.1

/-- The mixed graph $G_{p, q}$ with general jump parameter `k` (`2 * k ≤ q`): two copies of $B_q$
connected by the arcs of $C_m$ and $C_x$. -/
def biaffineMixedGraph (q k : ℕ) [Fact (Nat.Prime q)] (hk : 2 * k ≤ q) :
    MixedGraph (BiaffineFamilyVertex q) where
  digon := biaffineFamilyDigon q
  arc := biaffineFamilyArc q k
  arc_asymm := fun _ _ h ↦ biaffineFamilyArc_asymm hk h
  disjoint_digon_arc := fun _ _ hd ha ↦ biaffineFamilyDigon_disjoint_arc hd ha

/-- Definitional unfolding of `biaffineMixedGraph`. -/
lemma biaffineMixedGraph_def (q k : ℕ) [Fact (Nat.Prime q)] (hk : 2 * k ≤ q) :
    biaffineMixedGraph q k hk =
      ⟨biaffineFamilyDigon q, biaffineFamilyArc q k,
        fun _ _ h ↦ biaffineFamilyArc_asymm hk h,
        fun _ _ hd ha ↦ biaffineFamilyDigon_disjoint_arc hd ha⟩ := by rfl

/-- Digon subgraph of `biaffineMixedGraph`. -/
@[simp]
theorem biaffineMixedGraph_digon (q k : ℕ) [Fact (Nat.Prime q)] (hk : 2 * k ≤ q) :
    (biaffineMixedGraph q k hk).digon = biaffineFamilyDigon q := by rfl

/-- Arc relation of `biaffineMixedGraph`. -/
@[simp]
theorem biaffineMixedGraph_arc (q k : ℕ) [Fact (Nat.Prime q)] (hk : 2 * k ≤ q)
    (u v : BiaffineFamilyVertex q) :
    (biaffineMixedGraph q k hk).arc u v ↔ biaffineFamilyArc q k u v := by rfl

/-- Decidability of digon adjacency in `biaffineMixedGraph`. -/
instance instDecidableRelBiaffineMixedGraphDigonAdj (q k : ℕ) [Fact (Nat.Prime q)]
    (hk : 2 * k ≤ q) :
    DecidableRel (biaffineMixedGraph q k hk).digon.Adj :=
  inferInstanceAs (DecidableRel (biaffineFamilyDigon q).Adj)

/-- Decidability of arc adjacency in `biaffineMixedGraph`. -/
instance instDecidableRelBiaffineMixedGraphArc (q k : ℕ) [Fact (Nat.Prime q)]
    (hk : 2 * k ≤ q) :
    DecidableRel (biaffineMixedGraph q k hk).arc :=
  inferInstanceAs (DecidableRel (biaffineFamilyArc q k))

/-- The canonical mixed graph $G_{p, q}$ for prime `q ≥ 3`, with `p = (q - 1) / 2` and jump
parameter `k = (p + 1) / 2` (equals `(p + 1) / 2` for odd `p` and `p / 2` for even `p`). -/
def Gpq (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) : MixedGraph (BiaffineFamilyVertex q) :=
  biaffineMixedGraph q (((q - 1) / 2 + 1) / 2) (by omega)

/-- Definitional unfolding of `Gpq`. -/
lemma Gpq_def (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    Gpq q hq = biaffineMixedGraph q (((q - 1) / 2 + 1) / 2) (by omega) := by rfl

/-- Decidability of digon adjacency in `Gpq`. -/
instance instDecidableRelGpqDigonAdj (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    DecidableRel (Gpq q hq).digon.Adj :=
  inferInstanceAs (DecidableRel (biaffineFamilyDigon q).Adj)

/-- Decidability of arc adjacency in `Gpq`. -/
instance instDecidableRelGpqArc (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    DecidableRel (Gpq q hq).arc :=
  inferInstanceAs (DecidableRel (biaffineFamilyArc q (((q - 1) / 2 + 1) / 2)))

/-- Proper 2-coloring of $G_{p, q}$ witnessing bipartiteness:
- `(false, point)` and `(true, line)` receive `false`;
- `(false, line)` and `(true, point)` receive `true`. -/
def familyColor {q : ℕ} (v : BiaffineFamilyVertex q) : Bool :=
  xor v.1 v.2.isRight

/-- Definitional unfolding of `familyColor`. -/
lemma familyColor_def {q : ℕ} :
    (familyColor (q := q)) = fun v ↦ xor v.1 v.2.isRight := by rfl

/-- Evaluation of `familyColor`. -/
@[simp]
theorem familyColor_apply {q : ℕ} (v : BiaffineFamilyVertex q) :
    familyColor v = xor v.1 v.2.isRight := by rfl

/-- Regularity of `biaffineMixedGraph q k hk`: every vertex has `k` in-arcs, `k` out-arcs, and
`q` digons. -/
theorem isMixedRegular_biaffineMixedGraph (q k : ℕ) [Fact (Nat.Prime q)] (hk : 2 * k ≤ q) :
    (biaffineMixedGraph q k hk).IsMixedRegular k q := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have : NeZero q := ⟨by omega⟩
  rw [MixedGraph.isMixedRegular_iff]
  intro v
  refine ⟨?_, ?_, ?_⟩
  · simp only [MixedGraph.inArcDegree_def, biaffineMixedGraph_arc]
    rcases v with ⟨c, ⟨x, y⟩ | ⟨m, b⟩⟩
    · have hcard : (Finset.univ.filter fun u ↦
          biaffineFamilyArc q k u (c, Sum.inl (x, y))).card =
          (Finset.univ.filter fun w ↦ bipartiteJumpArc q k w (c, y)).card := by
        symm
        refine Finset.card_bij (fun w _ ↦ (w.1, Sum.inl (x, w.2))) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨rfl, hw⟩
        · intro w₁ _ w₂ _ h
          exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).2)).2
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ⟨c₁, ⟨x₁, y₁⟩ | ⟨m₁, b₁⟩⟩
          · obtain ⟨rfl, hj⟩ := hu
            exact ⟨(c₁, y₁), by simp [hj], rfl⟩
          · exact hu.elim
      rw [hcard]
      exact card_filter_bipartiteJumpArc_in q k hk (c, y)
    · have hcard : (Finset.univ.filter fun u ↦
          biaffineFamilyArc q k u (c, Sum.inr (m, b))).card =
          (Finset.univ.filter fun w ↦ bipartiteJumpArc q k w (c, b)).card := by
        symm
        refine Finset.card_bij (fun w _ ↦ (w.1, Sum.inr (m, w.2))) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨rfl, hw⟩
        · intro w₁ _ w₂ _ h
          exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ⟨c₁, ⟨x₁, y₁⟩ | ⟨m₁, b₁⟩⟩
          · exact hu.elim
          · obtain ⟨rfl, hj⟩ := hu
            exact ⟨(c₁, b₁), by simp [hj], rfl⟩
      rw [hcard]
      exact card_filter_bipartiteJumpArc_in q k hk (c, b)
  · simp only [MixedGraph.outArcDegree_def, biaffineMixedGraph_arc]
    rcases v with ⟨c, ⟨x, y⟩ | ⟨m, b⟩⟩
    · have hcard : (Finset.univ.filter fun w ↦
          biaffineFamilyArc q k (c, Sum.inl (x, y)) w).card =
          (Finset.univ.filter fun w ↦ bipartiteJumpArc q k (c, y) w).card := by
        symm
        refine Finset.card_bij (fun w _ ↦ (w.1, Sum.inl (x, w.2))) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨rfl, hw⟩
        · intro w₁ _ w₂ _ h
          exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).2)).2
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ⟨c₂, ⟨x₂, y₂⟩ | ⟨m₂, b₂⟩⟩
          · obtain ⟨rfl, hj⟩ := hu
            exact ⟨(c₂, y₂), by simp [hj], rfl⟩
          · exact hu.elim
      rw [hcard]
      exact card_filter_bipartiteJumpArc_out q k hk (c, y)
    · have hcard : (Finset.univ.filter fun w ↦
          biaffineFamilyArc q k (c, Sum.inr (m, b)) w).card =
          (Finset.univ.filter fun w ↦ bipartiteJumpArc q k (c, b) w).card := by
        symm
        refine Finset.card_bij (fun w _ ↦ (w.1, Sum.inr (m, w.2))) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨rfl, hw⟩
        · intro w₁ _ w₂ _ h
          exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ⟨c₂, ⟨x₂, y₂⟩ | ⟨m₂, b₂⟩⟩
          · exact hu.elim
          · obtain ⟨rfl, hj⟩ := hu
            exact ⟨(c₂, b₂), by simp [hj], rfl⟩
      rw [hcard]
      exact card_filter_bipartiteJumpArc_out q k hk (c, b)
  · simp only [MixedGraph.digonDegree_def, SimpleGraph.degree]
    rcases v with ⟨c, u⟩
    have hcard : ((biaffineMixedGraph q k hk).digon.neighborFinset (c, u)).card =
        ((biaffineGraph (ZMod q)).neighborFinset u).card := by
      symm
      refine Finset.card_bij (fun w _ ↦ (c, w)) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact ⟨rfl, hw⟩
      · intro w₁ _ w₂ _ h
        exact (Prod.mk.inj h).2
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases w with ⟨c', w'⟩
        obtain ⟨rfl, ha⟩ := hw
        exact ⟨w', (SimpleGraph.mem_neighborFinset _ _ _).mpr ha, rfl⟩
    rw [hcard]
    exact biaffineGraph_zmod_regular q u

private lemma familyColor_flip_of_adj {q k : ℕ} [Fact (Nat.Prime q)] {hk : 2 * k ≤ q}
    {u v : BiaffineFamilyVertex q}
    (h : (biaffineMixedGraph q k hk).toDigraph.Adj u v) :
    familyColor v = !familyColor u := by
  rw [MixedGraph.toDigraph_adj] at h
  rcases h with hd | ha
  · obtain ⟨hc, hab⟩ := hd
    rcases u with ⟨c₁, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rcases v with ⟨c₂, ⟨_, _⟩ | ⟨_, _⟩⟩
    · exact (biaffineGraph_adj_inl_inl _ _).mp hab |>.elim
    · simp only [familyColor_apply, Sum.isRight_inl, Sum.isRight_inr] at hc ⊢
      subst hc; cases c₁ <;> rfl
    · simp only [familyColor_apply, Sum.isRight_inl, Sum.isRight_inr] at hc ⊢
      subst hc; cases c₁ <;> rfl
    · exact (biaffineGraph_adj_inr_inr _ _).mp hab |>.elim
  · rcases u with ⟨c₁, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rcases v with ⟨c₂, ⟨_, _⟩ | ⟨_, _⟩⟩
    · have hne : c₁ ≠ c₂ := bipartiteJumpArc_fst_ne ha.2
      simp only [familyColor_apply, Sum.isRight_inl]
      cases c₁ <;> cases c₂ <;> simp at hne ⊢
    · exact ha.elim
    · exact ha.elim
    · have hne : c₁ ≠ c₂ := bipartiteJumpArc_fst_ne ha.2
      simp only [familyColor_apply, Sum.isRight_inr]
      cases c₁ <;> cases c₂ <;> simp at hne ⊢

private lemma familyColor_walk_parity {q k : ℕ} [Fact (Nat.Prime q)] {hk : 2 * k ≤ q}
    {u v : BiaffineFamilyVertex q}
    (p : ArrowWalk (biaffineMixedGraph q k hk).toDigraph.AdjHom u v) :
    familyColor v = if p.length % 2 = 0 then familyColor u else !familyColor u := by
  induction p with
  | nil => simp
  | @cons w x p' e ih =>
    have hflip := familyColor_flip_of_adj e.down
    rw [hflip, ih]
    set n := ArrowWalk.length p'
    have hlen : ArrowWalk.length (ArrowWalk.cons p' e) = n + 1 := rfl
    rw [hlen]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Every closed walk in `biaffineMixedGraph q k hk` has even length (bipartiteness). -/
theorem even_length_of_closed_walk_biaffineMixedGraph {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 * k ≤ q) {v : BiaffineFamilyVertex q}
    (c : ArrowWalk (biaffineMixedGraph q k hk).toDigraph.AdjHom v v) :
    Even c.length := by
  have hpar := familyColor_walk_parity c
  have hmod : c.length % 2 = 0 := by
    by_contra hodd
    simp [hodd] at hpar
  exact Nat.even_iff.mpr hmod

private lemma no_AADD {q k : ℕ} [Fact (Nat.Prime q)] {a b c d : BiaffineFamilyVertex q}
    (hac : a ≠ c)
    (hab : biaffineFamilyArc q k a b) (hbc : biaffineFamilyArc q k b c)
    (hcd : (biaffineFamilyDigon q).Adj c d) (hda : (biaffineFamilyDigon q).Adj d a) : False := by
  have hc_eq : a.1 = c.1 := (hcd.1.trans hda.1).symm
  rcases a with ⟨ca, ⟨xa, ya⟩ | ⟨ma, ba⟩⟩
  · rcases b with ⟨cb, ⟨xb, yb⟩ | ⟨mb, bb⟩⟩
    · rcases c with ⟨cc, ⟨xc, yc⟩ | ⟨mc, bc⟩⟩
      · have hx : xa = xc := hab.1.trans hbc.1
        subst hx
        have hy : ya = yc := biaffineGraph_adj_eq_of_same_x hda.2.symm hcd.2
        exact hac (Prod.ext hc_eq (congrArg Sum.inl (Prod.ext rfl hy)))
      · exact hbc.elim
    · exact hab.elim
  · rcases b with ⟨cb, ⟨xb, yb⟩ | ⟨mb, bb⟩⟩
    · exact hab.elim
    · rcases c with ⟨cc, ⟨xc, yc⟩ | ⟨mc, bc⟩⟩
      · exact hbc.elim
      · have hm : ma = mc := hab.1.trans hbc.1
        subst hm
        have hb : ba = bc := biaffineGraph_adj_eq_of_same_m hda.2.symm hcd.2
        exact hac (Prod.ext hc_eq (congrArg Sum.inr (Prod.ext rfl hb)))

private lemma no_ADAD_false {q k : ℕ} [Fact (Nat.Prime q)] (hk : 2 * k ≤ q)
    {a b c d : BiaffineFamilyVertex q} (ha0 : a.1 = false)
    (hab : biaffineFamilyArc q k a b) (hbc : (biaffineFamilyDigon q).Adj b c)
    (hcd : biaffineFamilyArc q k c d) (hda : (biaffineFamilyDigon q).Adj d a) : False := by
  have hb1 : b.1 = true := by
    have hne := biaffineFamilyArc_fst_ne hab
    cases hb : b.1 <;> simp [ha0, hb] at hne ⊢
  have hc1 : c.1 = true := hbc.1.symm.trans hb1
  have hd0 : d.1 = false := hda.1.trans ha0
  rcases a with ⟨ca, ⟨xa, ya⟩ | ⟨ma, ba⟩⟩
  · rcases b with ⟨cb, ⟨xb, yb⟩ | ⟨mb, bb⟩⟩
    · rcases c with ⟨cc, ⟨xc, yc⟩ | ⟨mc, bc⟩⟩
      · exact (biaffineGraph_adj_inl_inl _ _).mp hbc.2
      · rcases d with ⟨cd, ⟨xd, yd⟩ | ⟨md, bd⟩⟩
        · exact hcd.elim
        · simp only at ha0 hb1 hc1 hd0
          subst ha0 hb1 hc1 hd0
          obtain ⟨rfl, hj⟩ := hab
          obtain ⟨rfl, hl⟩ := hcd
          rw [bipartiteJumpArc_false_true] at hj
          rw [bipartiteJumpArc_true_false] at hl
          obtain ⟨j, hjlt, hyb⟩ := hj
          obtain ⟨l, hl1, hlk, hbd⟩ := hl
          have h1 : yb = mc * xa + bc := (biaffineGraph_adj_inl_inr _ _ _ _).mp hbc.2
          have h2 : ya = mc * xa + bd := (biaffineGraph_adj_inr_inl _ _ _ _).mp hda.2
          have hsum : ((j + l : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_add]
            linear_combination hyb.symm + h1 - h2 - hbd
          exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hsum
    · exact hab.elim
  · rcases b with ⟨cb, ⟨xb, yb⟩ | ⟨mb, bb⟩⟩
    · exact hab.elim
    · rcases c with ⟨cc, ⟨xc, yc⟩ | ⟨mc, bc⟩⟩
      · rcases d with ⟨cd, ⟨xd, yd⟩ | ⟨md, bd⟩⟩
        · simp only at ha0 hb1 hc1 hd0
          subst ha0 hb1 hc1 hd0
          obtain ⟨rfl, hj⟩ := hab
          obtain ⟨rfl, hl⟩ := hcd
          rw [bipartiteJumpArc_false_true] at hj
          rw [bipartiteJumpArc_true_false] at hl
          obtain ⟨j, hjlt, hbb⟩ := hj
          obtain ⟨l, hl1, hlk, hyd⟩ := hl
          have h1 : yc = ma * xc + bb := (biaffineGraph_adj_inr_inl _ _ _ _).mp hbc.2
          have h2 : yd = ma * xc + ba := (biaffineGraph_adj_inl_inr _ _ _ _).mp hda.2
          have hsum : ((j + l : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_add]
            linear_combination hbb.symm - h1 + h2 - hyd
          exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hsum
        · exact hcd.elim
      · exact (biaffineGraph_adj_inr_inr _ _).mp hbc.2

private lemma no_ADAD {q k : ℕ} [Fact (Nat.Prime q)] (hk : 2 * k ≤ q)
    {a b c d : BiaffineFamilyVertex q}
    (hab : biaffineFamilyArc q k a b) (hbc : (biaffineFamilyDigon q).Adj b c)
    (hcd : biaffineFamilyArc q k c d) (hda : (biaffineFamilyDigon q).Adj d a) : False := by
  cases ha0 : a.1
  · exact no_ADAD_false hk ha0 hab hbc hcd hda
  · have hb0 : b.1 = false := by
      have hne := biaffineFamilyArc_fst_ne hab
      cases hb : b.1 <;> simp [ha0, hb] at hne ⊢
    have hc0 : c.1 = false := hbc.1.symm.trans hb0
    exact no_ADAD_false hk hc0 hcd hda hab hbc

private lemma no_AAAA {q k : ℕ} (hk : 2 * k ≤ q) (h4k : 4 * k ≤ q + 1)
    {v0 v1 v2 v3 : BiaffineFamilyVertex q}
    (a01 : biaffineFamilyArc q k v0 v1) (a12 : biaffineFamilyArc q k v1 v2)
    (a23 : biaffineFamilyArc q k v2 v3) (a30 : biaffineFamilyArc q k v3 v0) : False := by
  set J := bipartiteJumpMixedGraph q k hk
  rcases v0 with ⟨c0, ⟨x0, y0⟩ | ⟨m0, b0⟩⟩
  · rcases v1 with ⟨c1, ⟨x1, y1⟩ | ⟨_, _⟩⟩
    · rcases v2 with ⟨c2, ⟨x2, y2⟩ | ⟨_, _⟩⟩
      · rcases v3 with ⟨c3, ⟨x3, y3⟩ | ⟨_, _⟩⟩
        · let w : ArrowWalk J.toDigraph.AdjHom (c0, y0) (c0, y0) :=
            ((((ArrowWalk.nil (c0, y0)).cons ⟨Or.inr a01.2⟩).cons ⟨Or.inr a12.2⟩).cons
              ⟨Or.inr a23.2⟩).cons ⟨Or.inr a30.2⟩
          have hlen : w.length = 4 := rfl
          have hge := six_le_length_of_closed_walk_bipartiteJump hk h4k w (by omega); omega
        · exact a23.elim
      · exact a12.elim
    · exact a01.elim
  · rcases v1 with ⟨c1, ⟨_, _⟩ | ⟨m1, b1⟩⟩
    · exact a01.elim
    · rcases v2 with ⟨c2, ⟨_, _⟩ | ⟨m2, b2⟩⟩
      · exact a12.elim
      · rcases v3 with ⟨c3, ⟨_, _⟩ | ⟨m3, b3⟩⟩
        · exact a23.elim
        · let w : ArrowWalk J.toDigraph.AdjHom (c0, b0) (c0, b0) :=
            ((((ArrowWalk.nil (c0, b0)).cons ⟨Or.inr a01.2⟩).cons ⟨Or.inr a12.2⟩).cons
              ⟨Or.inr a23.2⟩).cons ⟨Or.inr a30.2⟩
          have hlen : w.length = 4 := rfl
          have hge := six_le_length_of_closed_walk_bipartiteJump hk h4k w (by omega); omega

private lemma bool_three_ne_one_eq_false {a b c d : Bool}
    (h1 : a = b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h1 h2 h3 h4

private lemma no_mixed_four_cycle_tuple {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 * k ≤ q) (h4k : 4 * k ≤ q + 1)
    {v0 v1 v2 v3 : BiaffineFamilyVertex q}
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (h01 : (biaffineMixedGraph q k hk).toDigraph.Adj v0 v1)
    (h12 : (biaffineMixedGraph q k hk).toDigraph.Adj v1 v2)
    (h23 : (biaffineMixedGraph q k hk).toDigraph.Adj v2 v3)
    (h30 : (biaffineMixedGraph q k hk).toDigraph.Adj v3 v0) : False := by
  rw [MixedGraph.toDigraph_adj] at h01 h12 h23 h30
  have hne : ∀ {u v : BiaffineFamilyVertex q}, biaffineFamilyArc q k u v → u.1 ≠ v.1 :=
    fun h ↦ biaffineFamilyArc_fst_ne h
  rcases h01 with d01 | a01 <;> rcases h12 with d12 | a12 <;>
    rcases h23 with d23 | a23 <;> rcases h30 with d30 | a30
  · exact biaffineGraph_no_four_tuple
      (fun h ↦ h02 (Prod.ext (d01.1.trans d12.1) h))
      (fun h ↦ h13 (Prod.ext (d12.1.trans d23.1) h))
      d01.2 d12.2 d23.2 d30.2
  · exact hne a30 (d01.1.trans (d12.1.trans d23.1)).symm
  · exact hne a23 (d30.1.trans (d01.1.trans d12.1)).symm
  · exact no_AADD h02.symm a23 a30 d01 d12
  · exact hne a12 (d23.1.trans (d30.1.trans d01.1)).symm
  · exact no_ADAD hk a12 d23 a30 d01
  · exact no_AADD h13 a12 a23 d30 d01
  · exact bool_three_ne_one_eq_false d01.1 (hne a12) (hne a23) (hne a30)
  · exact hne a01 (d12.1.trans (d23.1.trans d30.1)).symm
  · exact no_AADD h13.symm a30 a01 d12 d23
  · exact no_ADAD hk a01 d12 a23 d30
  · exact bool_three_ne_one_eq_false d12.1 (hne a23) (hne a30) (hne a01)
  · exact no_AADD h02 a01 a12 d23 d30
  · exact bool_three_ne_one_eq_false d23.1 (hne a30) (hne a01) (hne a12)
  · exact bool_three_ne_one_eq_false d30.1 (hne a01) (hne a12) (hne a23)
  · exact no_AAAA hk h4k a01 a12 a23 a30

private lemma biaffineMixedGraph_no_four_cycle {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 * k ≤ q) (h4k : 4 * k ≤ q + 1) {v : BiaffineFamilyVertex q}
    (c : ArrowWalk (biaffineMixedGraph q k hk).toDigraph.AdjHom v v)
    (hc : (biaffineMixedGraph q k hk).IsMixedCycle c) : c.length ≠ 4 := by
  intro hlen
  cases c with
  | nil => simp [ArrowWalk.length] at hlen
  | @cons v3 _ c3 e30 =>
    cases c3 with
    | nil => simp [ArrowWalk.length] at hlen
    | @cons v2 _ c2 e23 =>
      cases c2 with
      | nil => simp [ArrowWalk.length] at hlen
      | @cons v1 _ c1 e12 =>
        cases c1 with
        | nil => simp [ArrowWalk.length] at hlen
        | @cons v0 _ c0 e01 =>
          cases c0 with
          | nil =>
            have hnd := ((ArrowWalk.isCycle_def _).mp hc.isCycle).2
            simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
              List.cons_append, List.nil_append, List.tail_cons, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hnd
            exact no_mixed_four_cycle_tuple hk h4k (Ne.symm hnd.2.1.2) hnd.1.2.1
              e01.down e12.down e23.down e30.down
          | cons _ _ =>
            simp only [ArrowWalk.length, Quiver.Path.length] at hlen
            omega

/-- For prime `q ≥ 3` and `4 * k ≤ q + 1`, the mixed graph `biaffineMixedGraph q k hk` has
extended mixed girth `6`. -/
theorem mixedEgirth_biaffineMixedGraph_eq_six (q k : ℕ) [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) (hk : 2 * k ≤ q) (h4k : 4 * k ≤ q + 1) :
    (biaffineMixedGraph q k hk).mixedEgirth = 6 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, c, hc, hlen⟩ := biaffineGraph_exists_six_cycle q hq
    let emb : biaffineGraph (ZMod q) ↪g (biaffineMixedGraph q k hk).digon :=
      { toFun := fun u ↦ (false, u)
        inj' := fun _ _ h ↦ (Prod.mk.inj h).2
        map_rel_iff' := by
          intro a b
          change (false = false ∧ (biaffineGraph (ZMod q)).Adj a b) ↔ _
          simp }
    let c' := c.map emb.toHom
    have hc' : c'.IsCycle := hc.map emb.injective
    have hmc : (biaffineMixedGraph q k hk).IsMixedCycle
        (MixedGraph.digonWalkToMixedWalk c') :=
      MixedGraph.isMixedCycle_digonWalkToMixedWalk hc'
    have hlen' : (MixedGraph.digonWalkToMixedWalk c').length = 6 := by
      rw [MixedGraph.length_digonWalkToMixedWalk, SimpleGraph.Walk.length_map, hlen]
    simpa [hlen'] using hmc.mixedEgirth_le_length
  · rw [MixedGraph.le_mixedEgirth_iff]
    intro v c hc
    have hge3 : 3 ≤ c.length := hc.three_le_length
    have heven : Even c.length := even_length_of_closed_walk_biaffineMixedGraph hk c
    have hne4 : c.length ≠ 4 := biaffineMixedGraph_no_four_cycle hk h4k c hc
    obtain ⟨m, hm⟩ := heven
    exact_mod_cast (by omega : 6 ≤ c.length)

/-- For prime `q ≥ 3` and `4 * k ≤ q + 1`, `biaffineMixedGraph q k hk` is a `[k, q; 6]`-mixed
graph. -/
theorem isMixedParamGraph_biaffineMixedGraph (q k : ℕ) [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) (hk : 2 * k ≤ q) (h4k : 4 * k ≤ q + 1) :
    (biaffineMixedGraph q k hk).IsMixedRegularOfGirth k q 6 := by
  rw [MixedGraph.isMixedRegularOfGirth_iff]
  exact ⟨isMixedRegular_biaffineMixedGraph q k hk,
    (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by omega)).mpr
      (mixedEgirth_biaffineMixedGraph_eq_six q k hq hk h4k)⟩

/-! ### 4. Main Family Theorems (Theorem 4, Corollaries 5 and 6) -/

/-- For prime `q ≥ 3` and `p = (q - 1) / 2` odd, $G_{p, q}$ is a `[(p + 1) / 2, q; 6]`-mixed
graph. -/
theorem theorem_family_is_mixed_graph_odd (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Odd p) :
    (Gpq q hq).IsMixedRegularOfGirth ((p + 1) / 2) q 6 := by
  obtain ⟨r, rfl⟩ := hp
  have hk_eq : ((q - 1) / 2 + 1) / 2 = (2 * r + 1 + 1) / 2 := by omega
  have hmain : (Gpq q hq).IsMixedRegularOfGirth (((q - 1) / 2 + 1) / 2) q 6 :=
    isMixedParamGraph_biaffineMixedGraph q (((q - 1) / 2 + 1) / 2) hq (by omega) (by omega)
  rwa [← hk_eq]

/-- For prime `q ≥ 3` and `p = (q - 1) / 2` even, $G_{p, q}$ is a `[p / 2, q; 6]`-mixed graph. -/
theorem corollary_family_is_mixed_graph_even (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Even p) :
    (Gpq q hq).IsMixedRegularOfGirth (p / 2) q 6 := by
  obtain ⟨r, rfl⟩ := hp
  have hk_eq : ((q - 1) / 2 + 1) / 2 = (r + r) / 2 := by omega
  have hmain : (Gpq q hq).IsMixedRegularOfGirth (((q - 1) / 2 + 1) / 2) q 6 :=
    isMixedParamGraph_biaffineMixedGraph q (((q - 1) / 2 + 1) / 2) hq (by omega) (by omega)
  rwa [← hk_eq]

/-- Upper bound `MixedGraph.mixedCageOrder ((p + 1) / 2) q 6 ≤ 4 * q ^ 2` for prime `q ≥ 3` and
`p = (q - 1) / 2` odd. -/
theorem corollary_mixedCageOrder_le_four_mul_sq_odd (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Odd p) :
    MixedGraph.mixedCageOrder ((p + 1) / 2) q 6 ≤ 4 * q ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hG := theorem_family_is_mixed_graph_odd q p hq hp_eq hp
  rw [← card_biaffineFamilyVertex q]
  exact MixedGraph.mixedCageOrder_le_card hG

/-- Upper bound `MixedGraph.mixedCageOrder (p / 2) q 6 ≤ 4 * q ^ 2` for prime `q ≥ 3` and
`p = (q - 1) / 2` even. -/
theorem corollary_mixedCageOrder_le_four_mul_sq_even (q p : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (hp_eq : p = (q - 1) / 2) (hp : Even p) :
    MixedGraph.mixedCageOrder (p / 2) q 6 ≤ 4 * q ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hG := corollary_family_is_mixed_graph_even q p hq hp_eq hp
  rw [← card_biaffineFamilyVertex q]
  exact MixedGraph.mixedCageOrder_le_card hG

/-- At `q = 3` and `p = 1`, `Gpq 3` is a `[1, 3; 6]`-mixed graph of order `36`. -/
theorem isMixedParamGraph_Gpq_three :
    (Gpq 3 (by omega)).IsMixedRegularOfGirth 1 3 6 :=
  theorem_family_is_mixed_graph_odd 3 1 (by omega) rfl ⟨0, rfl⟩

/-- At `q = 5` and `p = 2` (even `p`), `Gpq 5` is a `[1, 5; 6]`-mixed graph of order `100`. -/
theorem isMixedParamGraph_Gpq_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (Gpq 5 (by omega)).IsMixedRegularOfGirth 1 5 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact corollary_family_is_mixed_graph_even 5 2 (by omega) rfl ⟨1, rfl⟩

end Papers.arxiv_2401_14768
