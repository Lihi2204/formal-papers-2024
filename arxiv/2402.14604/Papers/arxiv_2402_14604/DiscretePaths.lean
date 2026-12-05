module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.Models
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest Paths in the Discrete Model (`arXiv:2402.14604`, Section 3)

This module formalizes Section 3 (`sec:spdiscrete`) of Park and Vigneron (`arXiv:2402.14604`):
the structural decomposition of $d_1$-shortest paths, the recurrence for same-level $d_1$
distances, the comparison $d_1(p, q) \le d_2(p, q) \le d_1(p, q) + 2$, and the bridge-level
approximation in terms of the horizontal $L^\infty$ distance.

## Main results

* `exists_d1Path_first_upward` (`lem:d1shortest_prel`): a $d_1$-path containing an upward move can
  be rearranged to begin with an upward move.
* `exists_d1Path_up_horiz_down` (`lem:d1shortest`): every pair has a $d_1$-path consisting of
  upward moves, then horizontal moves, then downward moves.
* `horizDist_parent_bounds` (`p:lambda`): $2\lambda(p', q') - 1 \le \lambda(p, q) \le
  2\lambda(p', q') + 1$ for same-level points.
* `d1_eq_of_same_level` (`lem:d1samerow`): same-level recurrence for $d_1$.
* `d2_le_d1_add_two_of_same_level` (`lem:ineqsamerow`): $d_2(p, q) \le d_1(p, q) + 2$ at the same
  level.
* `d1_le_d2_le_d1_add_two` (`th:discmain`, generalized from $\mathbb{B}^2$ to all $\mathbb{B}^D$):
  $d_1(p, q) \le d_2(p, q) \le d_1(p, q) + 2$, with tightness witness `d2_eq_d1_add_two_witness`.
* `lem_bridge_literal_counterexample` and `bridgeLevel_bounds` (`lem:bridge`): counterexample to
  the literal wording "neither a parent nor a descendant" (when $p$ is a strict non-parent ancestor
  of $q$) and sharp repaired theorem for "neither an ancestor nor a descendant".
-/

public section

namespace Papers.arxiv_2402_14604

/-! ### Walk-move predicates -/

/-- A walk contains at least one upward move (`u.parent = v`). -/
def HasUpwardMove {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → Prop
  | _, _, .nil => False
  | p, _, .cons (v := v) _ w => p.parent = v ∨ HasUpwardMove w

/-- The first edge of a walk is an upward move. -/
def StartsUpward {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → Prop
  | _, _, .nil => False
  | p, _, .cons (v := v) _ _ => p.parent = v

/-- A walk contains no upward moves. -/
def NoUpwardMoves {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → Prop
  | _, _, .nil => True
  | p, _, .cons (v := v) _ w => p.parent ≠ v ∧ NoUpwardMoves w

/-- A walk contains no downward moves (`v.parent = u`). -/
def NoDownwardMoves {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → Prop
  | _, _, .nil => True
  | p, _, .cons (v := v) _ w => v.parent ≠ p ∧ NoDownwardMoves w

/-- Every edge of a walk is a horizontal move. -/
def AllHorizMoves {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → Prop
  | _, _, .nil => True
  | p, _, .cons (v := v) _ w => DiscPoint.IsHorizNeighbor p v ∧ AllHorizMoves w

private theorem not_hasUpwardMove_iff_noUpwardMoves {D : ℕ} {p q : DiscPoint D}
    (w : (discGraph D).Walk p q) : ¬ HasUpwardMove w ↔ NoUpwardMoves w := by
  induction w with
  | nil => simp [HasUpwardMove, NoUpwardMoves]
  | cons _ _ ih => simp [HasUpwardMove, NoUpwardMoves, ih]

private theorem noUpwardMoves_copy {D : ℕ} {p q p' q' : DiscPoint D}
    {w : (discGraph D).Walk p q} (hp : p = p') (hq : q = q') (h : NoUpwardMoves w) :
    NoUpwardMoves (w.copy hp hq) := by
  subst hp; subst hq; exact h

private theorem noDownwardMoves_copy {D : ℕ} {p q p' q' : DiscPoint D}
    {w : (discGraph D).Walk p q} (hp : p = p') (hq : q = q') (h : NoDownwardMoves w) :
    NoDownwardMoves (w.copy hp hq) := by
  subst hp; subst hq; exact h

private theorem noDownwardMoves_append {D : ℕ} {p q r : DiscPoint D}
    {w₁ : (discGraph D).Walk p q} {w₂ : (discGraph D).Walk q r}
    (h1 : NoDownwardMoves w₁) (h2 : NoDownwardMoves w₂) :
    NoDownwardMoves (w₁.append w₂) := by
  induction w₁ with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2 h2⟩

private theorem noDownwardMoves_reverse_of_noUpwardMoves {D : ℕ} {p q : DiscPoint D}
    {w : (discGraph D).Walk p q} (h : NoUpwardMoves w) :
    NoDownwardMoves w.reverse := by
  induction w with
  | nil => trivial
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons]
    exact noDownwardMoves_append (ih h.2) ⟨h.1, trivial⟩

private theorem allHorizMoves_reverse {D : ℕ} {p q : DiscPoint D}
    {w : (discGraph D).Walk p q} (h : AllHorizMoves w) :
    AllHorizMoves w.reverse := by
  induction w with
  | nil => trivial
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons]
    have happ : ∀ {a b c : DiscPoint D} {w₁ : (discGraph D).Walk a b}
        {w₂ : (discGraph D).Walk b c},
        AllHorizMoves w₁ → AllHorizMoves w₂ → AllHorizMoves (w₁.append w₂) := by
      intro a b c w₁ w₂ h1 h2
      induction w₁ with
      | nil => exact h2
      | cons _ _ ih' => exact ⟨h1.1, ih' h1.2 h2⟩
    exact happ (ih h.2) ⟨h.1.symm, trivial⟩

private theorem allHorizMoves_of_noUpward_noDownward {D : ℕ} {p q : DiscPoint D}
    {w : (discGraph D).Walk p q} (hu : NoUpwardMoves w) (hd : NoDownwardMoves w) :
    AllHorizMoves w := by
  induction w with
  | nil => trivial
  | cons h _ ih =>
    refine ⟨?_, ih hu.2 hd.2⟩
    rcases h with h1 | h2 | h3
    · exact absurd h1 hu.1
    · exact absurd h2 hd.1
    · exact h3

/-- Any tail of a shortest walk is itself a shortest walk. -/
private theorem tail_shortest_of_cons {D : ℕ} {p v q : DiscPoint D}
    (h : (discGraph D).Adj p v) (w : (discGraph D).Walk v q)
    (hshort : (SimpleGraph.Walk.cons h w).length = d1 p q) :
    w.length = d1 v q := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨w', hw'⟩ := exists_d1_walk v q
    have hle : d1 p q ≤ (SimpleGraph.Walk.cons h w').length := d1_le_of_walk _
    simp only [SimpleGraph.Walk.length_cons, hw'] at hle hshort
    omega
  · exact d1_le_of_walk w

/-- Auxiliary version of Lemma `lem:d1shortest_prel` that also preserves `NoDownwardMoves`. -/
private theorem exists_d1Path_first_upward_aux {D : ℕ} {p q : DiscPoint D}
    (w : (discGraph D).Walk p q) (hshort : w.length = d1 p q) (hup : HasUpwardMove w) :
    ∃ w' : (discGraph D).Walk p q,
      w'.length = d1 p q ∧ StartsUpward w' ∧ (NoDownwardMoves w → NoDownwardMoves w') := by
  induction w with
  | nil => cases hup
  | cons h w₁ ih =>
    rename_i u v r
    by_cases hfirst : u.parent = v
    · exact ⟨.cons h w₁, hshort, hfirst, id⟩
    · have hup₁ : HasUpwardMove w₁ := hup.resolve_left hfirst
      have hlen_w : w₁.length + 1 = d1 u r := by
        simpa [SimpleGraph.Walk.length_cons] using hshort
      have hshort₁ : w₁.length = d1 v r := tail_shortest_of_cons h w₁ hshort
      obtain ⟨w₁', hw₁'len, hw₁'up, hw₁'nd⟩ := ih hshort₁ hup₁
      cases w₁' with
      | nil => cases hw₁'up
      | cons h₂ w₂ =>
        rename_i x
        -- Here `h₂ : Adj v x` and `hw₁'up : v.parent = x`.
        have hx : v.parent = x := hw₁'up
        have hlen_w₂ : w₂.length + 1 = d1 v r := by
          simpa [SimpleGraph.Walk.length_cons] using hw₁'len
        rcases h with h_up | h_dn | h_hz
        · exact absurd h_up hfirst
        · -- `v.parent = u` and `v.parent = x`, so `u = x`, giving a walk shorter by 2!
          exfalso
          have hux : u = x := h_dn.symm.trans hx
          have hle : d1 u r ≤ (w₂.copy hux.symm rfl).length := d1_le_of_walk _
          rw [SimpleGraph.Walk.length_copy] at hle
          omega
        · -- `(u, v)` is horizontal and `(v, x)` is upward (`x = v.parent`).
          rcases DiscPoint.parent_eq_or_horizNeighbor h_hz with hpar_eq | hpar_nbr
          · -- `u.parent = v.parent = x`, giving a walk shorter by 1!
            exfalso
            have hux : u.parent = x := hpar_eq.trans hx
            have hle : d1 u r ≤
                (SimpleGraph.Walk.cons (discGraph_adj_up u) (w₂.copy hux.symm rfl)).length :=
              d1_le_of_walk _
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy] at hle
            omega
          · -- `u.parent` is a horizontal neighbor of `v.parent = x`!
            have hnbr' : DiscPoint.IsHorizNeighbor u.parent x := hx ▸ hpar_nbr
            let w' : (discGraph D).Walk u r :=
              .cons (discGraph_adj_up u) (.cons (discGraph_adj_horiz hnbr') w₂)
            refine ⟨w', ?_, rfl, ?_⟩
            · simp only [w', SimpleGraph.Walk.length_cons]
              omega
            · intro hnd
              have hnd₁ : NoDownwardMoves (.cons h₂ w₂) := hw₁'nd hnd.2
              have h1 : u.parent.parent ≠ u := by
                intro heq
                have := congrArg DiscPoint.level heq
                simp at this
                omega
              have h2 : x.parent ≠ u.parent := by
                intro heq
                have := congrArg DiscPoint.level heq
                have hlev := hnbr'.1
                simp at this hlev
                omega
              exact ⟨h1, h2, hnd₁.2⟩

/-- **Lemma `lem:d1shortest_prel`** (`main.tex:360`):
If there is a $d_1$-path from $p$ to $q$ containing at least one upward move, then there is a
$d_1$-path from $p$ to $q$ whose first move is upward. -/
theorem exists_d1Path_first_upward {D : ℕ} {p q : DiscPoint D}
    (w : (discGraph D).Walk p q) (hshort : w.length = d1 p q) (hup : HasUpwardMove w) :
    ∃ w' : (discGraph D).Walk p q, w'.length = d1 p q ∧ StartsUpward w' := by
  obtain ⟨w', hlen, hst, _⟩ := exists_d1Path_first_upward_aux w hshort hup
  exact ⟨w', hlen, hst⟩

/-- Pull all upward moves to the front of a shortest walk, preserving `NoDownwardMoves`. -/
private theorem exists_upward_prefix_of_shortest {D : ℕ} :
    ∀ (k : ℕ) {p q : DiscPoint D} (w : (discGraph D).Walk p q),
      w.length = d1 p q → w.length = k →
      ∃ (m : ℕ) (β : (discGraph D).Walk (p.ancestor m) q),
        m + β.length = d1 p q ∧ β.length = d1 (p.ancestor m) q ∧
        NoUpwardMoves β ∧ (NoDownwardMoves w → NoDownwardMoves β) := by
  intro k
  induction k with
  | zero =>
    intro p q w hshort hlen
    cases w with
    | nil => exact ⟨0, .nil, hshort, by simp, trivial, fun _ => trivial⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p q w hshort hlen
    by_cases hup : HasUpwardMove w
    · obtain ⟨w', hw'len, hw'st, hw'nd⟩ := exists_d1Path_first_upward_aux w hshort hup
      cases w' with
      | nil => cases hw'st
      | cons h w₁ =>
        have hv : p.parent = _ := hw'st
        subst hv
        have hshort₁ : w₁.length = d1 p.parent q := tail_shortest_of_cons h w₁ hw'len
        have hlen₁ : w₁.length = k := by
          simp only [SimpleGraph.Walk.length_cons] at hw'len
          omega
        obtain ⟨m, β, hsum, hβs, hβnu, hβnd⟩ := ih w₁ hshort₁ hlen₁
        have heq : p.parent.ancestor m = p.ancestor (m + 1) := DiscPoint.parent_ancestor p m
        refine ⟨m + 1, β.copy heq rfl, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_copy]
          simp only [SimpleGraph.Walk.length_cons] at hw'len
          omega
        · rw [SimpleGraph.Walk.length_copy, ← heq]; exact hβs
        · exact noUpwardMoves_copy heq rfl hβnu
        · intro hnd
          have hnd₁ : NoDownwardMoves w₁ := (hw'nd hnd).2
          exact noDownwardMoves_copy heq rfl (hβnd hnd₁)
    · exact ⟨0, w, by simpa using hshort, hshort,
        (not_hasUpwardMove_iff_noUpwardMoves w).mp hup, id⟩

/-- A purely horizontal walk preserves level and has length at least `horizDist`. -/
theorem horizDist_le_length_of_allHorizMoves {D : ℕ} {p q : DiscPoint D}
    {w : (discGraph D).Walk p q} (h : AllHorizMoves w) :
    p.level = q.level ∧ DiscPoint.horizDist p q ≤ w.length := by
  induction w with
  | nil => simp
  | cons _ _ ih =>
    rename_i a b c
    obtain ⟨hlev, hd⟩ := ih h.2
    refine ⟨h.1.1.trans hlev, ?_⟩
    rw [DiscPoint.horizDist_le_iff]
    intro r
    have h1 := abs_le.mp (h.1.2.2 r)
    have h2 := (DiscPoint.horizDist_le_iff.mp hd) r
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- **Lemma `lem:d1shortest`** (`main.tex:390`):
For any `p, q ∈ 𝔹^D`, there is a `d_1`-path from `p` to `q` consisting of `m₁` upward moves,
followed by `m₂` horizontal moves, followed by `m₃` downward moves (`m₁, m₂, m₃ ≥ 0`). -/
theorem exists_d1Path_up_horiz_down {D : ℕ} (p q : DiscPoint D) :
    ∃ (m₁ m₂ m₃ : ℕ) (γ : (discGraph D).Walk (p.ancestor m₁) (q.ancestor m₃)),
      AllHorizMoves γ ∧ γ.length = m₂ ∧
      ((upwardWalk p m₁).append (γ.append (upwardWalk q m₃).reverse)).length = d1 p q ∧
      m₁ + m₂ + m₃ = d1 p q ∧
      (p.ancestor m₁).level = (q.ancestor m₃).level ∧
      DiscPoint.horizDist (p.ancestor m₁) (q.ancestor m₃) = m₂ := by
  obtain ⟨w₀, hw₀⟩ := exists_d1_walk p q
  obtain ⟨m₁, β, hsum₁, hβshort, hβnu, _⟩ :=
    exists_upward_prefix_of_shortest w₀.length w₀ hw₀ rfl
  have hβrev_short : β.reverse.length = d1 q (p.ancestor m₁) := by
    rw [SimpleGraph.Walk.length_reverse, d1_comm, hβshort]
  have hβrev_nd : NoDownwardMoves β.reverse := noDownwardMoves_reverse_of_noUpwardMoves hβnu
  obtain ⟨m₃, γ_rev, hsum₃, _, hγnu, hγnd⟩ :=
    exists_upward_prefix_of_shortest β.reverse.length β.reverse hβrev_short rfl
  have hγ_all_rev : AllHorizMoves γ_rev :=
    allHorizMoves_of_noUpward_noDownward hγnu (hγnd hβrev_nd)
  let γ : (discGraph D).Walk (p.ancestor m₁) (q.ancestor m₃) := γ_rev.reverse
  have hγ_all : AllHorizMoves γ := allHorizMoves_reverse hγ_all_rev
  have ⟨hlev, hd_le⟩ := horizDist_le_length_of_allHorizMoves hγ_all
  have hsum : m₁ + γ.length + m₃ = d1 p q := by
    have hgl : γ.length = γ_rev.length := SimpleGraph.Walk.length_reverse γ_rev
    rw [d1_comm] at hsum₃
    omega
  have hd_eq : DiscPoint.horizDist (p.ancestor m₁) (q.ancestor m₃) = γ.length := by
    apply le_antisymm hd_le
    have hd1_le := d1_le_horizDist hlev
    have htri1 : d1 p q ≤ m₁ + d1 (p.ancestor m₁) (q.ancestor m₃) + m₃ := by
      have h1 : d1 p (p.ancestor m₁) ≤ m₁ := by
        simpa [upwardWalk_length] using d1_le_of_walk (upwardWalk p m₁)
      have h2 : d1 (q.ancestor m₃) q ≤ m₃ := by
        rw [d1_comm]
        simpa [upwardWalk_length] using d1_le_of_walk (upwardWalk q m₃)
      have ht1 : d1 p q ≤ d1 p (p.ancestor m₁) + d1 (p.ancestor m₁) q :=
        d1_triangle p (p.ancestor m₁) q
      have ht2 : d1 (p.ancestor m₁) q ≤ d1 (p.ancestor m₁) (q.ancestor m₃) + d1 (q.ancestor m₃) q :=
        d1_triangle (p.ancestor m₁) (q.ancestor m₃) q
      omega
    omega
  refine ⟨m₁, γ.length, m₃, γ, hγ_all, rfl, ?_, hsum, hlev, hd_eq⟩
  simp [upwardWalk_length, ← hsum]
  omega

/-- If `lev(p) ≤ lev(q)`, then `d_1(p, q) = (lev(q) - lev(p)) + d_1(r, q)` where `r` is the
ancestor-or-equal of `p` at level `lev(q)`. -/
theorem d1_eq_add_d1_ancestor {D : ℕ} {p q : DiscPoint D} (hlev : p.level ≤ q.level) :
    d1 p q = (q.level - p.level).toNat + d1 (p.ancestor (q.level - p.level).toNat) q := by
  set i := (q.level - p.level).toNat
  set r := p.ancestor i
  apply le_antisymm
  · have htri : d1 p q ≤ d1 p r + d1 r q := d1_triangle p r q
    have hpr : d1 p r ≤ i := by
      simpa [upwardWalk_length] using d1_le_of_walk (upwardWalk p i)
    omega
  · obtain ⟨m₁, m₂, m₃, γ, _, hγlen, _, hsum, hanc_lev, _⟩ := exists_d1Path_up_horiz_down p q
    simp only [DiscPoint.ancestor_level] at hanc_lev
    have hi_le : i ≤ m₁ := by omega
    have hr_anc : p.ancestor m₁ = r.ancestor (m₁ - i) := by
      rw [← DiscPoint.ancestor_add]
      congr 1
      omega
    let w : (discGraph D).Walk r q :=
      (upwardWalk r (m₁ - i)).append ((γ.copy hr_anc rfl).append (upwardWalk q m₃).reverse)
    have hle : d1 r q ≤ w.length := d1_le_of_walk w
    have hwl : w.length = (m₁ - i) + m₂ + m₃ := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        upwardWalk_length, SimpleGraph.Walk.length_reverse]
      omega
    omega

/-- **Lemma `p:lambda`** (`main.tex:410`):
For any `p, q ∈ 𝔹^D` (in particular, when `p` and `q` have the same level),
`2 * λ(p', q') - 1 ≤ λ(p, q) ≤ 2 * λ(p', q') + 1`. -/
theorem horizDist_parent_bounds {D : ℕ} (p q : DiscPoint D) :
    2 * (DiscPoint.horizDist p.parent q.parent : ℤ) - 1 ≤ (DiscPoint.horizDist p q : ℤ) ∧
    (DiscPoint.horizDist p q : ℤ) ≤ 2 * (DiscPoint.horizDist p.parent q.parent : ℤ) + 1 := by
  constructor
  · by_cases h0 : DiscPoint.horizDist p.parent q.parent = 0
    · simp [h0]
    · obtain ⟨r, hr_max⟩ := DiscPoint.exists_coord_eq_horizDist (Nat.pos_of_ne_zero h0)
      have hle_r : (p.coord r - q.coord r).natAbs ≤ DiscPoint.horizDist p q :=
        DiscPoint.le_horizDist p q r
      simp only [DiscPoint.parent_coord] at hr_max
      omega
  · have hnat : DiscPoint.horizDist p q ≤ 2 * DiscPoint.horizDist p.parent q.parent + 1 := by
      rw [DiscPoint.horizDist_le_iff]
      intro r
      have hr : (p.coord r / 2 - q.coord r / 2).natAbs ≤ DiscPoint.horizDist p.parent q.parent :=
        DiscPoint.le_horizDist p.parent q.parent r
      omega
    omega

/-- Same-level characterization: `d_1(p, q) = min(λ(p, q), 2 + d_1(p.parent, q.parent))`. -/
theorem d1_same_level_eq_min {D : ℕ} {p q : DiscPoint D} (hlev : p.level = q.level) :
    d1 p q = min (DiscPoint.horizDist p q) (2 + d1 p.parent q.parent) := by
  apply le_antisymm
  · apply le_min (d1_le_horizDist hlev)
    have h1 : d1 p p.parent ≤ 1 := by
      simpa using d1_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_up p) .nil)
    have h2 : d1 q.parent q ≤ 1 := by
      rw [d1_comm]
      simpa using d1_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_up q) .nil)
    have ht1 : d1 p q ≤ d1 p p.parent + d1 p.parent q := d1_triangle p p.parent q
    have ht2 : d1 p.parent q ≤ d1 p.parent q.parent + d1 q.parent q :=
      d1_triangle p.parent q.parent q
    omega
  · obtain ⟨m₁, m₂, m₃, _, _, _, _, hsum, hanc_lev, hd_eq⟩ := exists_d1Path_up_horiz_down p q
    simp only [DiscPoint.ancestor_level, hlev] at hanc_lev
    have hm13 : m₁ = m₃ := by omega
    subst hm13
    cases m₁ with
    | zero =>
      simp only [DiscPoint.ancestor_zero] at hd_eq
      have : d1 p q = DiscPoint.horizDist p q := by omega
      rw [this]
      exact min_le_left _ _
    | succ m =>
      have hp_eq : p.ancestor (m + 1) = p.parent.ancestor m := (DiscPoint.parent_ancestor p m).symm
      have hq_eq : q.ancestor (m + 1) = q.parent.ancestor m := (DiscPoint.parent_ancestor q m).symm
      have htri : d1 p.parent q.parent ≤ m + m₂ + m := by
        have h1 : d1 p.parent (p.ancestor (m + 1)) ≤ m := by
          rw [hp_eq]
          simpa [upwardWalk_length] using d1_le_of_walk (upwardWalk p.parent m)
        have h2 : d1 (p.ancestor (m + 1)) (q.ancestor (m + 1)) ≤ m₂ := by
          rw [← hd_eq]
          exact d1_le_horizDist (by simp [hlev])
        have h3 : d1 (q.ancestor (m + 1)) q.parent ≤ m := by
          rw [hq_eq, d1_comm]
          simpa [upwardWalk_length] using d1_le_of_walk (upwardWalk q.parent m)
        have ht1 : d1 p.parent q.parent ≤
            d1 p.parent (p.ancestor (m + 1)) + d1 (p.ancestor (m + 1)) q.parent :=
          d1_triangle _ _ _
        have ht2 : d1 (p.ancestor (m + 1)) q.parent ≤
            d1 (p.ancestor (m + 1)) (q.ancestor (m + 1)) + d1 (q.ancestor (m + 1)) q.parent :=
          d1_triangle _ _ _
        omega
      exact (min_le_right _ _).trans (by omega)

/-- **Lemma `lem:d1samerow`** (`main.tex:423`):
If `lev(p) = lev(q)` and `λ = λ(p, q)`, then `d_1(p, q) = λ` if `λ ≤ 4`, and
`d_1(p, q) = 2 + d_1(p', q')` if `λ ≥ 5`. -/
theorem d1_eq_of_same_level {D : ℕ} {p q : DiscPoint D} (hlev : p.level = q.level) :
    d1 p q =
      if DiscPoint.horizDist p q ≤ 4 then DiscPoint.horizDist p q
      else 2 + d1 p.parent q.parent := by
  have hmin := d1_same_level_eq_min hlev
  have hpar := horizDist_parent_bounds p q
  have hpar_lev : p.parent.level = q.parent.level := by simp [hlev]
  split_ifs with h4
  · rw [hmin]
    apply min_eq_left
    by_cases h3 : DiscPoint.horizDist p q ≤ 3
    · by_cases h2 : DiscPoint.horizDist p q ≤ 2
      · omega
      · have hlam' : 1 ≤ DiscPoint.horizDist p.parent q.parent := by omega
        have hne : p.parent ≠ q.parent := by
          intro h; rw [h, DiscPoint.horizDist_self] at hlam'; omega
        have hpos : 1 ≤ d1 p.parent q.parent := d1_pos_of_ne hne
        omega
    · -- `λ = 4`, so `λ' ≥ 2`, hence `d_1(p', q') ≥ 2`
      have hlam' : 2 ≤ DiscPoint.horizDist p.parent q.parent := by omega
      have hmin' := d1_same_level_eq_min hpar_lev
      omega
  · rw [hmin]
    apply min_eq_right
    have hd1' : d1 p.parent q.parent ≤ DiscPoint.horizDist p.parent q.parent :=
      d1_le_horizDist hpar_lev
    omega

/-- **Lemma `lem:ineqsamerow`** (`main.tex:449`):
If `p, q ∈ 𝔹^D` have the same level, then `d_2(p, q) ≤ d_1(p, q) + 2`. -/
theorem d2_le_d1_add_two_of_same_level {D : ℕ} {p q : DiscPoint D} (hlev : p.level = q.level) :
    d2 p q ≤ d1 p q + 2 := by
  suffices h : ∀ m : ℕ, ∀ p q : DiscPoint D, p.level = q.level →
      DiscPoint.horizDist p q ≤ m → d2 p q ≤ d1 p q + 2 from h _ p q hlev le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p q hlev hm
    have hd1 := d1_eq_of_same_level hlev
    have hpar := horizDist_parent_bounds p q
    have hpar_lev : p.parent.level = q.parent.level := by simp [hlev]
    set lam := DiscPoint.horizDist p q
    by_cases h0 : lam = 0
    · have heq := (DiscPoint.horizDist_eq_zero_iff hlev).mp h0
      subst heq; simp
    · by_cases h1 : lam = 1
      · have hnbr : DiscPoint.IsHorizNeighbor p q :=
          DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hlev, h1⟩
        have hd2 : d2 p q ≤ 1 :=
          d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr) .nil) (by simp [hnbr])
        omega
      · have hlam2 : 2 ≤ lam := by omega
        have hd2_rec : d2 p q = d2 p.parent q.parent + 2 := d2_eq_d2_parent_add_two hlev hlam2
        by_cases h4 : lam ≤ 4
        · -- `lam ∈ {2, 3, 4}`: `lam' ≤ 2`, so `lam'' ≤ 1` and `d2 p' q' ≤ 3`
          have hlam'_le : DiscPoint.horizDist p.parent q.parent ≤ 2 := by omega
          have hd2' : d2 p.parent q.parent ≤ 3 := by
            by_cases hl'0 : DiscPoint.horizDist p.parent q.parent = 0
            · have heq := (DiscPoint.horizDist_eq_zero_iff hpar_lev).mp hl'0
              rw [heq, d2_self]; omega
            · by_cases hl'1 : DiscPoint.horizDist p.parent q.parent = 1
              · have hnbr' : DiscPoint.IsHorizNeighbor p.parent q.parent :=
                  DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hpar_lev, hl'1⟩
                have hle : d2 p.parent q.parent ≤ 1 :=
                  d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr') .nil)
                    (by simp [hnbr'])
                omega
              · have hl'2 : DiscPoint.horizDist p.parent q.parent = 2 := by omega
                have hpar2 := horizDist_parent_bounds p.parent q.parent
                have hl''1 : DiscPoint.horizDist p.parent.parent q.parent.parent = 1 := by omega
                have hpar2_lev : p.parent.parent.level = q.parent.parent.level := by simp [hlev]
                have hnbr'' : DiscPoint.IsHorizNeighbor p.parent.parent q.parent.parent :=
                  DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hpar2_lev, hl''1⟩
                have hd2'' : d2 p.parent.parent q.parent.parent ≤ 1 :=
                  d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr'') .nil)
                    (by simp [hnbr''])
                rw [d2_eq_d2_parent_add_two hpar_lev (by omega)]
                omega
          have hd1_val : d1 p q = lam := by simp [hd1, h4, lam]
          by_cases h2 : lam = 2
          · have hl'1 : DiscPoint.horizDist p.parent q.parent = 1 := by omega
            have hnbr' : DiscPoint.IsHorizNeighbor p.parent q.parent :=
              DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hpar_lev, hl'1⟩
            have hd2'1 : d2 p.parent q.parent ≤ 1 :=
              d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr') .nil)
                (by simp [hnbr'])
            omega
          · omega
        · -- `lam ≥ 5`: `lam' < lam ≤ m`, apply IH!
          have hlt : DiscPoint.horizDist p.parent q.parent < m := by omega
          have hih :=
            ih (DiscPoint.horizDist p.parent q.parent) hlt p.parent q.parent hpar_lev le_rfl
          have hd1_rec : d1 p q = 2 + d1 p.parent q.parent := by simp [hd1, h4, lam]
          omega

/-- **Theorem `th:discmain`** (`main.tex:486`, generalized from `𝔹^2` to all `𝔹^D`):
For any two points `p, q ∈ 𝔹^D`, `d_1(p, q) ≤ d_2(p, q) ≤ d_1(p, q) + 2`. -/
theorem d1_le_d2_le_d1_add_two {D : ℕ} (p q : DiscPoint D) :
    d1 p q ≤ d2 p q ∧ d2 p q ≤ d1 p q + 2 := by
  refine ⟨d1_le_d2 p q, ?_⟩
  rcases le_total p.level q.level with hlev | hlev
  · rw [d2_eq_add_d2_ancestor hlev, d1_eq_add_d1_ancestor hlev]
    have hsame : (p.ancestor (q.level - p.level).toNat).level = q.level := by simp; omega
    have := d2_le_d1_add_two_of_same_level hsame
    omega
  · rw [d2_comm, d1_comm, d2_eq_add_d2_ancestor hlev, d1_eq_add_d1_ancestor hlev]
    have hsame : (q.ancestor (p.level - q.level).toNat).level = p.level := by simp; omega
    have := d2_le_d1_add_two_of_same_level hsame
    omega

/-- Specialization of Theorem `th:discmain` to `𝔹^2`, matching the literal statement in
`main.tex:486`. -/
theorem d1_le_d2_le_d1_add_two_two (p q : DiscPoint 2) :
    d1 p q ≤ d2 p q ∧ d2 p q ≤ d1 p q + 2 :=
  d1_le_d2_le_d1_add_two p q

/-- Figure 3(b): tightness witness for Theorem `th:discmain` in `𝔹^2`.
For `p = (1, 0)` and `q = (4, 0)`, `d_1(p, q) = 3` and `d_2(p, q) = 5 = d_1(p, q) + 2`. -/
theorem d2_eq_d1_add_two_witness :
    ∃ p q : DiscPoint 2, d1 p q = 3 ∧ d2 p q = 5 := by
  let p : DiscPoint 2 := ⟨fun _ => 1, 0⟩
  let q : DiscPoint 2 := ⟨fun _ => 4, 0⟩
  have hlam : DiscPoint.horizDist p q = 3 := by
    apply le_antisymm
    · rw [DiscPoint.horizDist_le_iff]; intro i; fin_cases i; simp [p, q]
    · exact DiscPoint.le_horizDist p q ⟨0, by decide⟩
  have hd1 : d1 p q = 3 := by
    rw [d1_eq_of_same_level (p := p) (q := q) rfl, hlam]; decide
  have hlam' : DiscPoint.horizDist p.parent q.parent = 2 := by
    apply le_antisymm
    · rw [DiscPoint.horizDist_le_iff]; intro i; fin_cases i; simp [p, q]
    · exact DiscPoint.le_horizDist p.parent q.parent ⟨0, by decide⟩
  have hnbr'' : DiscPoint.IsHorizNeighbor p.parent.parent q.parent.parent :=
    ⟨rfl, fun h => by
        have := congrArg (fun u => u.coord ⟨0, by decide⟩) h
        simp [p, q] at this,
      fun i => by fin_cases i; simp [p, q]⟩
  have hd2'' : d2 p.parent.parent q.parent.parent = 1 := by
    apply le_antisymm
    · exact d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr'') .nil)
        (by simp [hnbr''])
    · exact (d1_pos_of_ne hnbr''.2.1).trans_le (d1_le_d2 p.parent.parent q.parent.parent)
  have hd2 : d2 p q = 5 := by
    rw [d2_eq_d2_parent_add_two (p := p) (q := q) rfl (by omega),
      d2_eq_d2_parent_add_two (p := p.parent) (q := q.parent) rfl (by omega), hd2'']
  exact ⟨p, q, hd1, hd2⟩

/-! ### Lemma `lem:bridge`: horizontal `L^∞` distance and bridge level -/

/-- Horizontal `L^∞` distance `‖x(p) - x(q)‖_∞` between two discrete points `p, q ∈ 𝔹^D`. -/
noncomputable def linfHorizDist {D : ℕ} (p q : DiscPoint D) : ℝ :=
  ‖fun r : Fin (D - 1) => p.toPoincare.horiz r - q.toPoincare.horiz r‖

theorem linfHorizDist_nonneg {D : ℕ} (p q : DiscPoint D) : 0 ≤ linfHorizDist p q :=
  norm_nonneg _

theorem linfHorizDist_comm {D : ℕ} (p q : DiscPoint D) :
    linfHorizDist p q = linfHorizDist q p := by
  unfold linfHorizDist
  have h : (fun r : Fin (D - 1) => p.toPoincare.horiz r - q.toPoincare.horiz r) =
      -(fun r : Fin (D - 1) => q.toPoincare.horiz r - p.toPoincare.horiz r) := by
    ext r; simp
  rw [h, norm_neg]

theorem abs_horiz_sub_le_linfHorizDist {D : ℕ} (p q : DiscPoint D) (r : Fin (D - 1)) :
    |p.toPoincare.horiz r - q.toPoincare.horiz r| ≤ linfHorizDist p q := by
  simpa [linfHorizDist, Real.norm_eq_abs] using
    (norm_le_pi_norm (fun s : Fin (D - 1) => p.toPoincare.horiz s - q.toPoincare.horiz s) r)

theorem linfHorizDist_lt_iff {D : ℕ} {p q : DiscPoint D} {c : ℝ} (hc : 0 < c) :
    linfHorizDist p q < c ↔
      ∀ r : Fin (D - 1), |p.toPoincare.horiz r - q.toPoincare.horiz r| < c := by
  simpa [linfHorizDist, Real.norm_eq_abs] using
    (pi_norm_lt_iff hc (x := fun r : Fin (D - 1) => p.toPoincare.horiz r - q.toPoincare.horiz r))

/-- The horizontal center `x(p)` lies strictly inside every ancestor cell projection `𝒞_x(a)`. -/
theorem horiz_toPoincare_strict_mem_ancestor {D : ℕ} {a p : DiscPoint D}
    (h : DiscPoint.IsAncestorOrEq a p) (r : Fin (D - 1)) :
    (a.coord r : ℝ) * (2 : ℝ) ^ a.level < p.toPoincare.horiz r ∧
    p.toPoincare.horiz r < ((a.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ a.level := by
  have hsub := DiscPoint.cellProj_subset_of_isAncestorOrEq h
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  have hlo_p : (p.coord r : ℝ) * (2 : ℝ) ^ p.level < p.toPoincare.horiz r := by
    rw [DiscPoint.horiz_toPoincare]; nlinarith
  have hhi_p : p.toPoincare.horiz r < ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level := by
    rw [DiscPoint.horiz_toPoincare]; push_cast; nlinarith
  -- Endpoints of `𝒞_x(p)` lie inside `𝒞_x(a)`
  have hleft : (a.coord r : ℝ) * (2 : ℝ) ^ a.level ≤ (p.coord r : ℝ) * (2 : ℝ) ^ p.level := by
    let xL : EuclideanSpace ℝ (Fin (D - 1)) :=
      WithLp.toLp 2 fun s => (p.coord s : ℝ) * (2 : ℝ) ^ p.level
    have hxL : xL ∈ p.cellProj := (DiscPoint.mem_cellProj_iff).mpr fun s => by
      change (p.coord s : ℝ) * (2 : ℝ) ^ p.level ≤ (p.coord s : ℝ) * (2 : ℝ) ^ p.level ∧
        (p.coord s : ℝ) * (2 : ℝ) ^ p.level ≤ ((p.coord s + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level
      push_cast; constructor <;> nlinarith
    exact ((DiscPoint.mem_cellProj_iff.mp (hsub hxL)) r).1
  have hright : ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level ≤
      ((a.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ a.level := by
    let xR : EuclideanSpace ℝ (Fin (D - 1)) :=
      WithLp.toLp 2 fun s => ((p.coord s + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level
    have hxR : xR ∈ p.cellProj := (DiscPoint.mem_cellProj_iff).mpr fun s => by
      change (p.coord s : ℝ) * (2 : ℝ) ^ p.level ≤ ((p.coord s + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level ∧
        ((p.coord s + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level ≤
          ((p.coord s + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level
      push_cast; constructor <;> nlinarith
    exact ((DiscPoint.mem_cellProj_iff.mp (hsub hxR)) r).2
  exact ⟨lt_of_le_of_lt hleft hlo_p, lt_of_lt_of_le hhi_p hright⟩

private theorem logb_two_zpow (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Upper bound `‖x(p) - x(q)‖_∞ < 2^{lev(p, q) + 1}` valid for ALL pairs `p, q ∈ 𝔹^D`. -/
theorem linfHorizDist_lt_two_pow_bridgeLevel_succ {D : ℕ} (p q : DiscPoint D) :
    linfHorizDist p q < (2 : ℝ) ^ (bridgeLevel p q + 1) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (bridgeLevel p q + 1) := by positivity
  rw [linfHorizDist_lt_iff h2]
  intro r
  have hp := horiz_toPoincare_strict_mem_ancestor (bridgeLeft_isAncestorOrEq p q) r
  have hq := horiz_toPoincare_strict_mem_ancestor (bridgeRight_isAncestorOrEq p q) r
  rw [bridgeLeft_level] at hp
  rw [bridgeRight_level] at hq
  have hhd : ((bridgeLeft p q).coord r - (bridgeRight p q).coord r).natAbs ≤ 1 :=
    (DiscPoint.horizDist_le_iff.mp (bridgeLeft_horizDist_bridgeRight_le_one p q)) r
  have hdiff_le : |(bridgeLeft p q).coord r - (bridgeRight p q).coord r| ≤ 1 := by
    rw [abs_le]; omega
  have hdiff_r : |((bridgeLeft p q).coord r : ℝ) - ((bridgeRight p q).coord r : ℝ)| ≤ 1 := by
    exact_mod_cast hdiff_le
  have h2i : (0 : ℝ) < (2 : ℝ) ^ (bridgeLevel p q) := by positivity
  have hnext : (2 : ℝ) ^ (bridgeLevel p q + 1) = 2 * (2 : ℝ) ^ (bridgeLevel p q) := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  rw [hnext, abs_lt]
  have h1 : ((bridgeLeft p q).coord r : ℝ) - ((bridgeRight p q).coord r : ℝ) ≤ 1 :=
    (abs_le.mp hdiff_r).2
  have h2' : -1 ≤ ((bridgeLeft p q).coord r : ℝ) - ((bridgeRight p q).coord r : ℝ) :=
    (abs_le.mp hdiff_r).1
  push_cast at hp hq
  constructor <;> nlinarith

/-- **Formalization note / counterexample to literal Lemma `lem:bridge`** (`main.tex:521-525`):
The statement in `main.tex:522` requires only that "$p$ is neither a parent nor a descendant of
$q$", which permits $p$ to be a strict non-parent ancestor of $q$. For `p = (0, 2)` and
`q = (4, -1)` in `𝔹^2` (where `q` is a great-grandchild of `p`), `p ≠ q`, `q.parent ≠ p`,
`¬ IsDescendant p q`, yet `bridgeLevel p q = 2` while `‖x(p) - x(q)‖_∞ = 1/4`, so
`⌊log₂ ‖x(p) - x(q)‖_∞⌋ = -2 < 1 = bridgeLevel p q - 1`. -/
theorem lem_bridge_literal_counterexample :
    ∃ p q : DiscPoint 2,
      p ≠ q ∧ q.parent ≠ p ∧ ¬ DiscPoint.IsDescendant p q ∧
      ⌊Real.logb 2 (linfHorizDist p q)⌋ < bridgeLevel p q - 1 := by
  let p : DiscPoint 2 := ⟨fun _ => 0, 2⟩
  let q : DiscPoint 2 := ⟨fun _ => 4, -1⟩
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg DiscPoint.level h; simp [p, q] at this
  · intro h; have := congrArg DiscPoint.level h; simp [p, q] at this
  · intro h
    have hlt := (DiscPoint.isAncestor_iff_level_lt.mp (DiscPoint.isDescendant_iff.mp h)).1
    simp [p, q] at hlt
  · have hq3 : q.ancestor 3 = p := by
      ext r
      · fin_cases r; decide
      · decide
    have hanc : DiscPoint.IsAncestorOrEq p q := by
      rw [← hq3]
      exact DiscPoint.isAncestorOrEq_of_ancestor q 3
    have hbl : bridgeLevel p q = 2 := by
      have hoff := (bridgeOffset_eq_zero_of_comparable (Or.inr hanc)).1
      rw [bridgeLevel_eq, hoff]; simp [p, q]
    have hdist : linfHorizDist p q = (1 : ℝ) / 4 := by
      unfold linfHorizDist
      have hfun : (fun r : Fin 1 => p.toPoincare.horiz r - q.toPoincare.horiz r) =
          fun _ => ((1 : ℝ) / 2) * (2 : ℝ) ^ (2 : ℤ) - (4 + 1 / 2) * (2 : ℝ) ^ (-1 : ℤ) := by
        ext r; simp [DiscPoint.horiz_toPoincare, p, q]
      rw [hfun, pi_norm_const, Real.norm_eq_abs]
      norm_num
    rw [hbl, hdist]
    have hlog : Real.logb 2 ((1 : ℝ) / 4) = -2 := by
      have h4 : (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
      rw [h4, logb_two_zpow]
      norm_num
    rw [hlog]
    norm_num

/-- **Repaired Lemma `lem:bridge`** (`main.tex:521-525`):
Let `p, q ∈ 𝔹^D` be distinct points such that `p` is neither an ancestor nor a descendant of `q`
(repairing the literal "parent" slip in `main.tex:522`). Let `ℓ = ⌊log₂ ‖x(p) - x(q)‖_∞⌋`.
Then `lev(p, q) - 1 ≤ ℓ ≤ lev(p, q)` (and `0 < ‖x(p) - x(q)‖_∞`). -/
theorem bridgeLevel_bounds {D : ℕ} {p q : DiscPoint D}
    (hne : p ≠ q) (h1 : ¬ DiscPoint.IsAncestor p q) (h2 : ¬ DiscPoint.IsDescendant p q) :
    0 < linfHorizDist p q ∧
    bridgeLevel p q - 1 ≤ ⌊Real.logb 2 (linfHorizDist p q)⌋ ∧
    ⌊Real.logb 2 (linfHorizDist p q)⌋ ≤ bridgeLevel p q := by
  have hna1 : ¬ DiscPoint.IsAncestorOrEq q p := by
    intro h; rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h with rfl | ha
    · exact hne rfl
    · exact h2 (DiscPoint.isDescendant_iff.mpr ha)
  have hna2 : ¬ DiscPoint.IsAncestorOrEq p q := by
    intro h; rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h with rfl | ha
    · exact hne rfl
    · exact h1 ha
  -- Lower bound `2^{lev(p, q) - 1} ≤ ‖x(p) - x(q)‖_∞`
  have hlower : (2 : ℝ) ^ (bridgeLevel p q - 1) ≤ linfHorizDist p q := by
    -- WLOG `p.level ≤ q.level`
    suffices haux : ∀ a b : DiscPoint D, a.level ≤ b.level →
        ¬ DiscPoint.IsAncestorOrEq b a → ¬ DiscPoint.IsAncestorOrEq a b →
        (2 : ℝ) ^ (bridgeLevel a b - 1) ≤ linfHorizDist a b by
      rcases le_total p.level q.level with hle | hle
      · exact haux p q hle hna1 hna2
      · rw [bridgeLevel_comm, linfHorizDist_comm]
        exact haux q p hle hna2 hna1
    intro a b hab hba_na hab_na
    set i := bridgeLevel a b
    have hbi : b.level ≤ i := le_bridgeLevel_right a b
    have h2i1 : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
    have h2i : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
      have : i = (i - 1) + 1 := by omega
      conv_lhs => rw [this, zpow_add_one₀ two_ne_zero]
      ring
    rcases eq_or_lt_of_le hbi with hbeq | hblt
    · -- Case 1: `b.level = i`, so `bridgeRight a b = b` and `bridgeLeft a b ≠ b`
      have hbr : bridgeRight a b = b := by
        rw [bridgeRight_eq, show bridgeLevel a b = b.level from hbeq.symm]; simp
      have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight hba_na hab_na
      rw [hbr] at hnbr
      have hcoord_ne : ∃ r : Fin (D - 1), (bridgeLeft a b).coord r ≠ b.coord r := by
        by_contra hall
        push Not at hall
        apply hnbr.2.1
        ext r
        · exact hall r
        · exact hnbr.1
      obtain ⟨r, hr⟩ := hcoord_ne
      have ha_mem := horiz_toPoincare_strict_mem_ancestor (bridgeLeft_isAncestorOrEq a b) r
      rw [bridgeLeft_level] at ha_mem
      have hb_eq : b.toPoincare.horiz r = ((b.coord r : ℝ) + 1 / 2) * (2 : ℝ) ^ i := by
        rw [DiscPoint.horiz_toPoincare, hbeq]
      have hle_r := abs_horiz_sub_le_linfHorizDist a b r
      have hgap : (2 : ℝ) ^ (i - 1) ≤ |a.toPoincare.horiz r - b.toPoincare.horiz r| := by
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · have hle1 : ((bridgeLeft a b).coord r + 1 : ℤ) ≤ b.coord r := by omega
          have hle1' : (((bridgeLeft a b).coord r + 1 : ℤ) : ℝ) ≤ (b.coord r : ℝ) := by
            exact_mod_cast hle1
          have hlt_a : a.toPoincare.horiz r < (b.coord r : ℝ) * (2 : ℝ) ^ i :=
            lt_of_lt_of_le ha_mem.2 (by nlinarith)
          rw [abs_of_neg (by linarith [hb_eq, h2i])]
          linarith [hb_eq, h2i]
        · have hge1 : b.coord r + 1 ≤ (bridgeLeft a b).coord r := by omega
          have hge1' : ((b.coord r : ℝ) + 1) ≤ ((bridgeLeft a b).coord r : ℝ) := by
            exact_mod_cast hge1
          have hgt_a : ((b.coord r : ℝ) + 1) * (2 : ℝ) ^ i < a.toPoincare.horiz r :=
            lt_of_le_of_lt (by nlinarith) ha_mem.1
          rw [abs_of_pos (by linarith [hb_eq, h2i])]
          linarith [hb_eq, h2i]
      exact hgap.trans hle_r
    · -- Case 2: `a.level ≤ b.level < i`, so `bridgeOffset a b > 0`
      have hoff_pos : 0 < bridgeOffset a b := by
        have hbeq := bridgeLevel_eq a b
        omega
      have hge2 := horizDist_ge_two_below_bridge hoff_pos
      set a' := a.ancestor (i - 1 - a.level).toNat
      set b' := b.ancestor (i - 1 - b.level).toNat
      have hcoord_ge2 : ∃ r : Fin (D - 1), 2 ≤ (a'.coord r - b'.coord r).natAbs := by
        by_contra hall
        push Not at hall
        have hle1 : DiscPoint.horizDist a' b' ≤ 1 := by
          rw [DiscPoint.horizDist_le_iff]; intro r; have := hall r; omega
        omega
      obtain ⟨r, hr⟩ := hcoord_ge2
      have ha_mem :=
        horiz_toPoincare_strict_mem_ancestor
          (DiscPoint.isAncestorOrEq_of_ancestor a (i - 1 - a.level).toNat) r
      have hb_mem :=
        horiz_toPoincare_strict_mem_ancestor
          (DiscPoint.isAncestorOrEq_of_ancestor b (i - 1 - b.level).toNat) r
      have ha'_lev : a'.level = i - 1 := by simp [a']; omega
      have hb'_lev : b'.level = i - 1 := by simp [b']; omega
      rw [ha'_lev] at ha_mem
      rw [hb'_lev] at hb_mem
      have hle_r := abs_horiz_sub_le_linfHorizDist a b r
      have hgap : (2 : ℝ) ^ (i - 1) ≤ |a.toPoincare.horiz r - b.toPoincare.horiz r| := by
        have hcases : a'.coord r + 2 ≤ b'.coord r ∨ b'.coord r + 2 ≤ a'.coord r := by omega
        rcases hcases with hlt | hgt
        · have hlt_i : ((a'.coord r + 2 : ℤ) : ℝ) ≤ (b'.coord r : ℝ) := by exact_mod_cast hlt
          have hlt' : (((a'.coord r + 1 : ℤ) : ℝ) + 1) ≤ (b'.coord r : ℝ) := by
            push_cast at hlt_i ⊢; linarith
          rw [abs_of_neg (by nlinarith [ha_mem.2, hb_mem.1])]
          nlinarith [ha_mem.2, hb_mem.1]
        · have hgt_i : ((b'.coord r + 2 : ℤ) : ℝ) ≤ (a'.coord r : ℝ) := by exact_mod_cast hgt
          have hgt' : (((b'.coord r + 1 : ℤ) : ℝ) + 1) ≤ (a'.coord r : ℝ) := by
            push_cast at hgt_i ⊢; linarith
          rw [abs_of_pos (by nlinarith [hb_mem.2, ha_mem.1])]
          nlinarith [hb_mem.2, ha_mem.1]
      exact hgap.trans hle_r
  have hpos : 0 < linfHorizDist p q := lt_of_lt_of_le (by positivity) hlower
  have hupper := linfHorizDist_lt_two_pow_bridgeLevel_succ p q
  refine ⟨hpos, ?_, ?_⟩
  · apply Int.le_floor.mpr
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlower
    rw [logb_two_zpow] at hlog
    exact hlog
  · have hlt : Real.logb 2 (linfHorizDist p q) < ((bridgeLevel p q + 1 : ℤ) : ℝ) := by
      have hlog := Real.logb_lt_logb one_lt_two hpos hupper
      rw [logb_two_zpow] at hlog
      exact hlog
    have hfl : ⌊Real.logb 2 (linfHorizDist p q)⌋ < bridgeLevel p q + 1 :=
      Int.floor_lt.mpr hlt
    omega

end Papers.arxiv_2402_14604
