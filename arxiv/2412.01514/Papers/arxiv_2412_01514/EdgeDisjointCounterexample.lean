module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Ends
public import Papers.arxiv_2412_01514.Counterexample

/-!
# Vertex-Splitting Digraph and Counterexample for Arc-Disjoint Rays and Anti-Rays

Formalization of Theorem `\label{thm:ExEdgeDisj}` (Theorem 6.2) from Section 6
(`\label{sec:edge deg}`) of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`).

## Main declarations

- `Papers.«arxiv-2412.01514».splitDigraph`: the vertex-splitting digraph on `V × Bool` replacing
  each vertex `u` by `u⁻ = (u, false)` and `u⁺ = (u, true)` with internal arcs `(u, false) →
  (u, true)` and subdivided arcs `(u, true) → (v, false)` for `D.Adj u v`.
- `Papers.«arxiv-2412.01514».splitDigraph_unique_outNeighbor` and
  `Papers.«arxiv-2412.01514».splitDigraph_unique_inNeighbor`: uniqueness of the out-neighbor of
  `(u, false)` and the in-neighbor of `(v, true)` in `splitDigraph D`.
- `Papers.«arxiv-2412.01514».liftParamRay`, `Papers.«arxiv-2412.01514».projParamRay`,
  `Papers.«arxiv-2412.01514».liftParamAntiRay`, `Papers.«arxiv-2412.01514».flipParamAntiRay`, and
  `Papers.«arxiv-2412.01514».projParamAntiRay`: lifting and projecting parameterized rays and
  anti-rays between `D` and `splitDigraph D`.
- `Papers.«arxiv-2412.01514».splitDigraph_exEdgeDisj_of_infRaysInfAntiRays` and
  `Papers.«arxiv-2412.01514».thm_exEdgeDisj`: applying `splitDigraph` to `counterexampleDigraph`
  produces a digraph with infinitely many pairwise arc-disjoint rays and infinitely many pairwise
  arc-disjoint anti-rays such that every ray and every anti-ray share an arc.

## Source correspondence

- `End-degree_arx_v2.tex`, Section 6 (`\label{sec:edge deg}`,
  lines 1005–1022, `\label{thm:ExEdgeDisj}`): `splitDigraph`,
  `splitDigraph_exEdgeDisj_of_infRaysInfAntiRays`, `thm_exEdgeDisj`.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Set

private lemma paramAntiRay_reverse_toFun {V : Type*} {D : Digraph V} (q : ParamAntiRay D) :
    q.reverse.toFun = q.toFun := rfl

section SplitDigraph

/-- The vertex-splitting digraph of `D : Digraph V` on `V × Bool`, replacing each vertex `u` by
`u⁻ = (u, false)` and `u⁺ = (u, true)` with internal arcs `(u, false) → (u, true)` and
subdivided arcs `(u, true) → (v, false)` whenever `D.Adj u v`. -/
@[expose] def splitDigraph {V : Type*} (D : Digraph V) : Digraph (V × Bool) where
  Adj a b :=
    (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
    (a.2 = true ∧ b.2 = false ∧ D.Adj a.1 b.1)

@[simp] theorem splitDigraph_adj {V : Type*} (D : Digraph V) (a b : V × Bool) :
    (splitDigraph D).Adj a b ↔
      (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
      (a.2 = true ∧ b.2 = false ∧ D.Adj a.1 b.1) := .rfl

/-- In `splitDigraph D`, every `(u, false)` has unique out-neighbor `(u, true)`. -/
theorem splitDigraph_unique_outNeighbor {V : Type*} (D : Digraph V) (u : V) (w : V × Bool) :
    (splitDigraph D).Adj (u, false) w ↔ w = (u, true) := by
  rcases w with ⟨v, b⟩; cases b <;> simp [eq_comm]

/-- In `splitDigraph D`, every `(v, true)` has unique in-neighbor `(v, false)`. -/
theorem splitDigraph_unique_inNeighbor {V : Type*} (D : Digraph V) (v : V) (w : V × Bool) :
    (splitDigraph D).Adj w (v, true) ↔ w = (v, false) := by
  rcases w with ⟨u, b⟩; cases b <;> simp

/-- Lift a parameterized ray `r` in `D` to `splitDigraph D` via `2n ↦ (r n, false)` and
`2n + 1 ↦ (r n, true)`. -/
@[expose] def liftParamRay {V : Type*} {D : Digraph V} (r : ParamRay D) :
    ParamRay (splitDigraph D) where
  toFun k := (r (k / 2), decide (k % 2 = 1))
  injective' m n h := by
    have h1 := r.injective' (congrArg Prod.fst h)
    have h2 : decide (m % 2 = 1) = decide (n % 2 = 1) := congrArg Prod.snd h
    have hm_mod : m % 2 = n % 2 := by
      by_cases hm : m % 2 = 1 <;> by_cases hn : n % 2 = 1 <;> simp [hm, hn] at h2 <;> omega
    omega
  adj' k := by
    by_cases hk : k % 2 = 0
    · simp [show k % 2 ≠ 1 by omega, show (k + 1) % 2 = 1 by omega,
        show (k + 1) / 2 = k / 2 by omega]
    · simp [show k % 2 = 1 by omega, show (k + 1) % 2 ≠ 1 by omega,
        show (k + 1) / 2 = k / 2 + 1 by omega, r.adj' (k / 2)]

@[simp] theorem liftParamRay_even {V : Type*} {D : Digraph V} (r : ParamRay D) (n : ℕ) :
    liftParamRay r (2 * n) = (r n, false) := by simp [liftParamRay]

@[simp] theorem liftParamRay_odd {V : Type*} {D : Digraph V} (r : ParamRay D) (n : ℕ) :
    liftParamRay r (2 * n + 1) = (r n, true) := by
  simp [liftParamRay, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem liftParamRay_verts {V : Type*} {D : Digraph V} (r : ParamRay D) :
    (liftParamRay r).toSubgraph.verts = r.toSubgraph.verts ×ˢ Set.univ := by
  ext ⟨u, b⟩
  simp only [ParamRay.toSubgraph_verts, Set.mem_range, Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k / 2, congrArg Prod.fst hk⟩, ?_⟩
  rintro ⟨n, rfl⟩; cases b
  · exact ⟨2 * n, liftParamRay_even r n⟩
  · exact ⟨2 * n + 1, liftParamRay_odd r n⟩

private lemma paramRay_splitDigraph_step {V : Type*} {D : Digraph V}
    (r' : ParamRay (splitDigraph D)) (n : ℕ) :
    ((r' (2 * n)).2 = (r' 0).2 ∧ (r' (2 * n + 1)).2 = !(r' 0).2) ∧
    (∀ u : V, r' (2 * n) = (u, false) → r' (2 * n + 1) = (u, true)) ∧
    (∀ u : V, r' (2 * n) = (u, true) →
      (r' (2 * n + 1)).2 = false ∧ D.Adj u (r' (2 * n + 1)).1) := by
  have hstep : ∀ k, (r' (2 * k)).2 = (r' 0).2 →
      ((r' (2 * k + 1)).2 = !(r' 0).2) ∧
      (∀ u : V, r' (2 * k) = (u, false) → r' (2 * k + 1) = (u, true)) ∧
      (∀ u : V, r' (2 * k) = (u, true) →
        (r' (2 * k + 1)).2 = false ∧ D.Adj u (r' (2 * k + 1)).1) := fun k hev ↦ by
    have hadj := r'.adj' (2 * k)
    refine ⟨?_, fun u hu ↦ by rwa [hu, splitDigraph_unique_outNeighbor] at hadj,
      fun u hu ↦ by
        rw [hu] at hadj
        simpa [splitDigraph_adj] using hadj⟩
    simp only [splitDigraph_adj] at hadj
    rcases hadj with ⟨h1, h2', _⟩ | ⟨h1, h2', _⟩ <;> rw [hev] at h1 <;> simp [← h1, h2']
  have heven : ∀ k, (r' (2 * k)).2 = (r' 0).2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have hodd := (hstep k ih).1
      have hadj := r'.adj' (2 * k + 1)
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2]; simp only [splitDigraph_adj] at hadj
      rcases hadj with ⟨h1, h2', _⟩ | ⟨h1, h2', _⟩ <;> rw [hodd] at h1 <;>
        cases h0 : (r' 0).2 <;> simp [h0] at h1 <;> simp [h2']
  exact ⟨⟨heven n, (hstep n (heven n)).1⟩, (hstep n (heven n)).2⟩

/-- Project any parameterized ray `r'` in `splitDigraph D` to `n ↦ (r' (2 * n)).1` in `D`. -/
@[expose] def projParamRay {V : Type*} {D : Digraph V} (r' : ParamRay (splitDigraph D)) :
    ParamRay D where
  toFun n := (r' (2 * n)).1
  injective' m n h := by
    have h2 : (r' (2 * m)).2 = (r' (2 * n)).2 :=
      ((paramRay_splitDigraph_step r' m).1.1).trans ((paramRay_splitDigraph_step r' n).1.1).symm
    have hmn := r'.injective' (Prod.ext h h2); omega
  adj' n := by
    have hstep := paramRay_splitDigraph_step r' n
    have hadj_step := r'.adj' (2 * n + 1)
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    cases hb : (r' 0).2
    · have heq : r' (2 * n) = ((r' (2 * n)).1, false) := Prod.ext rfl (hstep.1.1.trans hb)
      have hodd : r' (2 * n + 1) = ((r' (2 * n)).1, true) := hstep.2.1 _ heq
      rw [hodd] at hadj_step
      simp only [splitDigraph_adj, Bool.true_eq_false, false_and, true_and, false_or] at hadj_step
      change D.Adj (r' (2 * n)).1 (r' (2 * (n + 1))).1; rw [h2]; exact hadj_step.2
    · have heq : r' (2 * n) = ((r' (2 * n)).1, true) := Prod.ext rfl (hstep.1.1.trans hb)
      have hodd := hstep.2.2 _ heq
      have hodd_eq : r' (2 * n + 1) = ((r' (2 * n + 1)).1, false) := Prod.ext rfl hodd.1
      rw [hodd_eq, splitDigraph_unique_outNeighbor] at hadj_step
      have hfst : (r' (2 * n + 1 + 1)).1 = (r' (2 * n + 1)).1 := (Prod.mk.inj hadj_step).1
      change D.Adj (r' (2 * n)).1 (r' (2 * (n + 1))).1; rw [h2, hfst]; exact hodd.2

@[simp] theorem projParamRay_liftParamRay {V : Type*} {D : Digraph V} (r : ParamRay D) :
    projParamRay (liftParamRay r) = r := by ext n; simp [projParamRay]

/-- Every vertex of the tail `(projParamRay r').rayTail (projParamRay r' 1)` has its internal arc
`(u, false) → (u, true)` present in `r'.toSubgraph`. -/
theorem splitDigraph_ray_tail_internal_arc {V : Type*} {D : Digraph V}
    (r' : ParamRay (splitDigraph D)) {u : V}
    (hu : u ∈ ((projParamRay r').toSubgraph.rayTail (projParamRay r' 1)).verts) :
    r'.toSubgraph.Adj (u, false) (u, true) := by
  rw [ParamRay.rayTail_eq] at hu; rcases hu with ⟨n, rfl⟩; dsimp [projParamRay]
  have hstep := paramRay_splitDigraph_step r' (n + 1)
  cases hb : (r' 0).2
  · have heq : r' (2 * (n + 1)) = ((r' (2 * (n + 1))).1, false) :=
      Prod.ext rfl (hstep.1.1.trans hb)
    exact ⟨2 * (n + 1), heq, hstep.2.1 _ heq⟩
  · have hprev := paramRay_splitDigraph_step r' n
    have heq_prev : r' (2 * n) = ((r' (2 * n)).1, true) := Prod.ext rfl (hprev.1.1.trans hb)
    have hodd := hprev.2.2 _ heq_prev
    have hodd_eq : r' (2 * n + 1) = ((r' (2 * n + 1)).1, false) := Prod.ext rfl hodd.1
    have hadj := r'.adj' (2 * n + 1)
    rw [hodd_eq, splitDigraph_unique_outNeighbor] at hadj
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have hfst : (r' (2 * (n + 1))).1 = (r' (2 * n + 1)).1 := by
      rw [h2]; exact (Prod.mk.inj hadj).1
    refine ⟨2 * n + 1, ?_, Prod.ext rfl (hstep.1.1.trans hb)⟩
    rw [hodd_eq]; exact Prod.ext hfst.symm rfl

private lemma flipSplit_injective {V : Type*} :
    Function.Injective (fun p : V × Bool ↦ (p.1, !p.2)) := by
  rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h; rcases Prod.mk.inj h with ⟨rfl, h2⟩
  cases b₁ <;> cases b₂ <;> first | rfl | cases h2

private lemma flipSplit_adj_iff {V : Type*} (D : Digraph V) (a b : V × Bool) :
    (splitDigraph D.reverse).Adj a b ↔ (splitDigraph D).Adj (b.1, !b.2) (a.1, !a.2) := by
  rcases a with ⟨u, ba⟩; rcases b with ⟨v, bb⟩; cases ba <;> cases bb <;> simp [eq_comm]

/-- Lift a parameterized anti-ray `q` in `D` to `splitDigraph D`. -/
def liftParamAntiRay {V : Type*} {D : Digraph V} (q : ParamAntiRay D) :
    ParamAntiRay (splitDigraph D) where
  toFun k := ((liftParamRay q.reverse k).1, !(liftParamRay q.reverse k).2)
  injective' := flipSplit_injective.comp (liftParamRay q.reverse).injective'
  adj' k := (flipSplit_adj_iff D (liftParamRay q.reverse k)
    (liftParamRay q.reverse (k + 1))).mp ((liftParamRay q.reverse).adj' k)

theorem liftParamAntiRay_verts {V : Type*} {D : Digraph V} (q : ParamAntiRay D) :
    (liftParamAntiRay q).toSubgraph.verts = q.toSubgraph.verts ×ˢ Set.univ := by
  ext ⟨u, b⟩; simp only [ParamAntiRay.toSubgraph_verts, liftParamAntiRay, Set.mem_range,
    Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hmem : (u, !b) ∈ (liftParamRay q.reverse).toSubgraph.verts :=
      ⟨k, flipSplit_injective (hk.trans (Prod.ext rfl (by cases b <;> rfl)))⟩
    rw [liftParamRay_verts] at hmem; exact hmem.1
  · have hmem : (u, !b) ∈ (liftParamRay q.reverse).toSubgraph.verts := by
      rw [liftParamRay_verts]; exact ⟨hu, trivial⟩
    rcases hmem with ⟨k, hk⟩; exact ⟨k, by rw [hk]; cases b <;> rfl⟩

/-- Converse ray in `splitDigraph D.reverse` obtained from an anti-ray in `splitDigraph D`. -/
def flipParamAntiRay {V : Type*} {D : Digraph V} (q' : ParamAntiRay (splitDigraph D)) :
    ParamRay (splitDigraph D.reverse) where
  toFun k := ((q'.reverse k).1, !(q'.reverse k).2)
  injective' := flipSplit_injective.comp q'.reverse.injective'
  adj' k := by
    rw [flipSplit_adj_iff]
    simpa [Prod.ext_iff] using q'.reverse.adj' k

/-- Project any parameterized anti-ray `q'` in `splitDigraph D` to a parameterized anti-ray in `D`.
-/
def projParamAntiRay {V : Type*} {D : Digraph V} (q' : ParamAntiRay (splitDigraph D)) :
    ParamAntiRay D where
  toFun := (projParamRay (flipParamAntiRay q')).toFun
  injective' := (projParamRay (flipParamAntiRay q')).injective'
  adj' := (projParamRay (flipParamAntiRay q')).adj'

theorem splitDigraph_antiRay_tail_internal_arc {V : Type*} {D : Digraph V}
    (q' : ParamAntiRay (splitDigraph D)) {u : V}
    (hu : u ∈ ((projParamAntiRay q').toSubgraph.antiRayTail (projParamAntiRay q' 1)).verts) :
    q'.toSubgraph.Adj (u, false) (u, true) := by
  rcases splitDigraph_ray_tail_internal_arc (flipParamAntiRay q') hu with ⟨k, hk0, hk1⟩
  dsimp [flipParamAntiRay] at hk0 hk1 ⊢
  rw [paramAntiRay_reverse_toFun] at hk0 hk1
  have h1 := Prod.mk.inj hk1; have h0 := Prod.mk.inj hk0
  refine ⟨k, Prod.ext h0.1 ?_, Prod.ext h1.1 ?_⟩
  · cases hb : (q' k).2 <;> simp [paramAntiRay_reverse_toFun, hb] at h0 ⊢
  · cases hb : (q' (k + 1)).2 <;> simp [paramAntiRay_reverse_toFun, hb] at h1 ⊢

end SplitDigraph

/-! ### Counterexample Digraph with No Arc-Disjoint Ray and Anti-Ray (`\label{thm:ExEdgeDisj}`) -/

section ExEdgeDisj

/-- Any digraph `D'` with infinitely many pairwise vertex-disjoint rays, infinitely many pairwise
vertex-disjoint anti-rays, and no vertex-disjoint ray and anti-ray yields under `splitDigraph`
a digraph with infinitely many pairwise arc-disjoint rays, infinitely many pairwise arc-disjoint
anti-rays, and no arc-disjoint ray and anti-ray. -/
theorem splitDigraph_exEdgeDisj_of_infRaysInfAntiRays {V : Type*} (D' : Digraph V)
    (hR : ∃ R : ℕ → Subgraph D',
      (∀ i, (R i).IsRay) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j))
    (hQ : ∃ Q : ℕ → Subgraph D',
      (∀ i, (Q i).IsAntiRay) ∧ Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j))
    (hno : ∀ R Q : Subgraph D', R.IsRay → Q.IsAntiRay → ¬R.VertexDisjoint Q) :
    (∃ R : ℕ → Subgraph (splitDigraph D'),
      (∀ i, (R i).IsRay) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j)) ∧
    (∃ Q : ℕ → Subgraph (splitDigraph D'),
      (∀ i, (Q i).IsAntiRay) ∧ Pairwise fun i j ↦ (Q i).ArcDisjoint (Q j)) ∧
    ∀ R Q : Subgraph (splitDigraph D'), R.IsRay → Q.IsAntiRay → ¬R.ArcDisjoint Q := by
  classical
  rcases hR with ⟨R, hR_ray, hR_disj⟩; rcases hQ with ⟨Q, hQ_anti, hQ_disj⟩
  refine ⟨?_, ?_, ?_⟩
  · let r (i : ℕ) := (paramRayEquiv D').symm ⟨R i, hR_ray i⟩
    have hr : ∀ i, (r i).toSubgraph = R i :=
      fun i ↦ congrArg Subtype.val ((paramRayEquiv D').apply_symm_apply ⟨R i, hR_ray i⟩)
    refine ⟨fun i ↦ (liftParamRay (r i)).toSubgraph,
      fun i ↦ (liftParamRay (r i)).isRay_toSubgraph,
      fun i j hne ↦ Subgraph.VertexDisjoint.arcDisjoint ?_⟩
    rw [Subgraph.vertexDisjoint_def, liftParamRay_verts, liftParamRay_verts, hr i, hr j,
      Set.disjoint_left]
    exact fun p hp₁ hp₂ ↦ Set.disjoint_left.mp (hR_disj hne) hp₁.1 hp₂.1
  · let q (i : ℕ) := (paramAntiRayEquiv D').symm ⟨Q i, hQ_anti i⟩
    have hq : ∀ i, (q i).toSubgraph = Q i :=
      fun i ↦ congrArg Subtype.val ((paramAntiRayEquiv D').apply_symm_apply ⟨Q i, hQ_anti i⟩)
    refine ⟨fun i ↦ (liftParamAntiRay (q i)).toSubgraph,
      fun i ↦ (paramAntiRayEquiv (splitDigraph D') (liftParamAntiRay (q i))).2,
      fun i j hne ↦ Subgraph.VertexDisjoint.arcDisjoint ?_⟩
    rw [Subgraph.vertexDisjoint_def, liftParamAntiRay_verts, liftParamAntiRay_verts, hq i, hq j,
      Set.disjoint_left]
    exact fun p hp₁ hp₂ ↦ Set.disjoint_left.mp (hQ_disj hne) hp₁.1 hp₂.1
  · intro R' Q' hR' hQ' harc
    let r' := (paramRayEquiv (splitDigraph D')).symm ⟨R', hR'⟩
    let q' := (paramAntiRayEquiv (splitDigraph D')).symm ⟨Q', hQ'⟩
    have hr' : r'.toSubgraph = R' :=
      congrArg Subtype.val ((paramRayEquiv (splitDigraph D')).apply_symm_apply ⟨R', hR'⟩)
    have hq' : q'.toSubgraph = Q' :=
      congrArg Subtype.val ((paramAntiRayEquiv (splitDigraph D')).apply_symm_apply ⟨Q', hQ'⟩)
    let R₀ := (projParamRay r').toSubgraph.rayTail (projParamRay r' 1)
    let Q₀ := (projParamAntiRay q').toSubgraph.antiRayTail (projParamAntiRay q' 1)
    have hR₀_ray : R₀.IsRay :=
      (projParamRay r').toSubgraph.isRay_rayTail (projParamRay r').isRay_toSubgraph ⟨1, rfl⟩
    have hQ₀_anti : Q₀.IsAntiRay :=
      (projParamAntiRay q').toSubgraph.isAntiRay_antiRayTail
        (paramAntiRayEquiv D' (projParamAntiRay q')).2 ⟨1, rfl⟩
    have hdisj_vert : R₀.VertexDisjoint Q₀ := by
      rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]; intro u huR huQ
      have hadjR : R'.Adj (u, false) (u, true) := by
        rw [← hr']; exact splitDigraph_ray_tail_internal_arc r' huR
      have hadjQ : Q'.Adj (u, false) (u, true) := by
        rw [← hq']; exact splitDigraph_antiRay_tail_internal_arc q' huQ
      exact harc (u, false) (u, true) ⟨hadjR, hadjQ⟩
    exact hno R₀ Q₀ hR₀_ray hQ₀_anti hdisj_vert

/-- **Theorem `\label{thm:ExEdgeDisj}`**: Applying `splitDigraph` to `counterexampleDigraph`
yields a digraph `D` containing `(i)` infinitely many pairwise arc-disjoint rays, `(ii)`
infinitely many pairwise arc-disjoint anti-rays, and `(iii)` such that every ray and every
anti-ray of `D` share an arc. -/
theorem thm_exEdgeDisj :
    ∃ (V : Type) (D : Digraph V),
      (∃ R : ℕ → Subgraph D,
        (∀ i, (R i).IsRay) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j)) ∧
      (∃ Q : ℕ → Subgraph D,
        (∀ i, (Q i).IsAntiRay) ∧ Pairwise fun i j ↦ (Q i).ArcDisjoint (Q j)) ∧
      ∀ R Q : Subgraph D, R.IsRay → Q.IsAntiRay → ¬R.ArcDisjoint Q := by
  obtain ⟨V', D', hR, hQ, hno⟩ := thm_infRaysInfAntiRays
  exact ⟨V' × Bool, splitDigraph D', splitDigraph_exEdgeDisj_of_infRaysInfAntiRays D' hR hQ hno⟩

end ExEdgeDisj

end Papers.arxiv_2412_01514
