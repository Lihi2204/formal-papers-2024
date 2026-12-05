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

/-!
# Refutation of the Mixed-Cage Lower Bound (`arXiv:2401.14768v3`)

This module proves, under standard Lean axioms only, that the lower bound claimed in Section 4,
Theorem 7 (`thm:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:429-431`) of Gabriela
Araujo-Pardo and Mirabel Mendoza-Cadena, *On Mixed Cages of Girth 6* (`arXiv:2401.14768v3`),
$$n[z, r; g] \ge n[z, g] + n_{\mathrm{AHM}}[1, r; g] - g,$$
is false on genuine finite mixed graphs, and that the corresponding consequence in Conjecture 8
(`conj:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:438-440`) also fails at parameter triples
where the Behzad–Chartrand–Wall equality $n[z, g] = z(g - 1) + 1$ holds unconditionally.

We establish two concrete counterexamples:

1. At `(z, r, g) = (2, 1, 4)`: the `8`-vertex mixed graph `counterexample214` on `ZMod 4 × Fin 2`
   witnesses `MixedGraph.mixedCageOrder 2 1 4 ≤ 8`, while `digraphCageOrder 2 4 = 7` and
   `ahmBound 1 4 = 6`, giving `8 < 7 + 6 - 4 = 9`.
2. At `(z, r, g) = (4, 2, 4)` (satisfying `2 ≤ z`, `2 ≤ r`, `4 ≤ g`): the `16`-vertex mixed graph
   `counterexample424` on `ZMod 4 × ZMod 4` witnesses `MixedGraph.mixedCageOrder 4 2 4 ≤ 16`,
   while `digraphCageOrder 4 4 = 13` and `ahmBound 2 4 = 8`, giving `16 < 13 + 8 - 4 = 17`.
-/

public section

namespace Papers.arxiv_2401_14768

open Finset TauCeti

/-! ### 1. General Girth and Walk Helpers -/

private lemma not_adj_self_of_four_le_egirth {V : Type*} {D : Digraph V}
    (hg : (4 : ℕ∞) ≤ D.egirth) (u : V) : ¬ D.Adj u u := by
  intro h
  let p : ArrowWalk D.AdjHom u u := (ArrowWalk.nil u).cons ⟨h⟩
  have hle : D.egirth ≤ (p.length : ℕ∞) :=
    Digraph.egirth_le_length_of_closed_walk p (by simp [p])
  have h41 : (4 : ℕ∞) ≤ (1 : ℕ∞) := le_trans hg (by simpa [p] using hle)
  exact absurd (Nat.cast_le.mp h41) (by decide)

private lemma not_adj_symm_of_four_le_egirth {V : Type*} {D : Digraph V}
    (hg : (4 : ℕ∞) ≤ D.egirth) {u v : V} (huv : D.Adj u v) : ¬ D.Adj v u := by
  intro hvu
  let p : ArrowWalk D.AdjHom u u := ((ArrowWalk.nil u).cons ⟨huv⟩).cons ⟨hvu⟩
  have hle : D.egirth ≤ (p.length : ℕ∞) :=
    Digraph.egirth_le_length_of_closed_walk p (by simp [p])
  have h42 : (4 : ℕ∞) ≤ (2 : ℕ∞) := le_trans hg (by simpa [p] using hle)
  exact absurd (Nat.cast_le.mp h42) (by decide)

private lemma not_adj_triangle_of_four_le_egirth {V : Type*} {D : Digraph V}
    (hg : (4 : ℕ∞) ≤ D.egirth) {u v w : V} (huv : D.Adj u v) (hvw : D.Adj v w) :
    ¬ D.Adj w u := by
  intro hwu
  let p : ArrowWalk D.AdjHom u u := (((ArrowWalk.nil u).cons ⟨huv⟩).cons ⟨hvw⟩).cons ⟨hwu⟩
  have hle : D.egirth ≤ (p.length : ℕ∞) :=
    Digraph.egirth_le_length_of_closed_walk p (by simp [p])
  have h43 : (4 : ℕ∞) ≤ (3 : ℕ∞) := le_trans hg (by simpa [p] using hle)
  exact absurd (Nat.cast_le.mp h43) (by decide)

/-- Sum of `ZMod n` step representatives along a walk in `circulantDigraph n S`. -/
private def circulantStepSum {n : ℕ} {S : Finset (ZMod n)} {s : ZMod n} :
    ∀ {t : ZMod n}, ArrowWalk (circulantDigraph n S).AdjHom s t → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x p _ => circulantStepSum p + (x - t).val

private lemma circulantStepSum_target {n : ℕ} [NeZero n] {S : Finset (ZMod n)} {s t : ZMod n}
    (p : ArrowWalk (circulantDigraph n S).AdjHom s t) :
    t = s + (circulantStepSum p : ZMod n) := by
  induction p with
  | nil => simp [circulantStepSum]
  | cons p e ih =>
    simp only [circulantStepSum, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [← add_assoc, ← ih]
    ring

private lemma circulantStepSum_bounds {n k : ℕ} {S : Finset (ZMod n)}
    (hS : ∀ d ∈ S, 1 ≤ d.val ∧ d.val ≤ k) {s t : ZMod n}
    (p : ArrowWalk (circulantDigraph n S).AdjHom s t) :
    p.length ≤ circulantStepSum p ∧ circulantStepSum p ≤ k * p.length := by
  induction p with
  | nil => simp [circulantStepSum]
  | cons p e ih =>
    rename_i a b
    have hab : b - a ∈ S := (circulantDigraph_adj n S a b).mp e.down
    obtain ⟨h1, hk⟩ := hS (b - a) hab
    simp only [circulantStepSum, ArrowWalk.length, Quiver.Path.length_cons] at ih ⊢
    constructor
    · omega
    · rw [Nat.mul_add, Nat.mul_one]
      omega

private lemma four_le_egirth_circulantDigraph {n k : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hS : ∀ d ∈ S, 1 ≤ d.val ∧ d.val ≤ k) (h3k : 3 * k < n) :
    (4 : ℕ∞) ≤ (circulantDigraph n S).egirth := by
  rw [Digraph.le_egirth_iff]
  intro v c hc
  have hpos : 0 < c.length := ((ArrowWalk.isCycle_def c).mp hc).1
  have htarget : v = v + (circulantStepSum c : ZMod n) := circulantStepSum_target c
  have hzero : (circulantStepSum c : ZMod n) = 0 := by
    have := congrArg (fun x ↦ x - v) htarget
    simpa using this.symm
  have hdvd : n ∣ circulantStepSum c := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  obtain ⟨hlb, hub⟩ := circulantStepSum_bounds hS c
  have hstep_pos : 0 < circulantStepSum c := lt_of_lt_of_le hpos hlb
  have hnle : n ≤ circulantStepSum c := Nat.le_of_dvd hstep_pos hdvd
  have hlen : 4 ≤ c.length := by nlinarith
  exact Nat.cast_le.mpr hlen

/-- Number of inter-fiber steps along a mixed walk on `ZMod 4 × α`. -/
private def fiberWinding {α : Type*} {X : MixedGraph (ZMod 4 × α)} {s : ZMod 4 × α} :
    ∀ {t : ZMod 4 × α}, ArrowWalk X.toDigraph.AdjHom s t → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x p _ => fiberWinding p + if x.1 = t.1 then 0 else 1

private lemma fiberWinding_le_length {α : Type*} {X : MixedGraph (ZMod 4 × α)} {s t : ZMod 4 × α}
    (p : ArrowWalk X.toDigraph.AdjHom s t) : fiberWinding p ≤ p.length := by
  induction p with
  | nil => simp [fiberWinding]
  | cons p e ih =>
    simp only [fiberWinding, ArrowWalk.length, Quiver.Path.length_cons] at ih ⊢
    split_ifs <;> omega

private lemma fiberWinding_fst {α : Type*} {X : MixedGraph (ZMod 4 × α)}
    (hdig : ∀ u v, X.digon.Adj u v → v.1 = u.1)
    (harc : ∀ u v, X.arc u v → v.1 = u.1 + 1)
    {s t : ZMod 4 × α} (p : ArrowWalk X.toDigraph.AdjHom s t) :
    t.1 = s.1 + (fiberWinding p : ZMod 4) := by
  induction p with
  | nil => simp [fiberWinding]
  | cons p e ih =>
    rename_i a b
    have he : X.digon.Adj a b ∨ X.arc a b := (MixedGraph.toDigraph_adj X a b).mp e.down
    simp only [fiberWinding, Nat.cast_add]
    rcases he with hd | ha
    · have hEq : b.1 = a.1 := hdig a b hd
      simp [hEq, ih]
    · have hStep : b.1 = a.1 + 1 := harc a b ha
      have hne : b.1 ≠ a.1 := by
        intro hEq
        have h1 : (1 : ZMod 4) = 0 := by
          have := hEq.symm.trans hStep
          simpa using congrArg (fun z : ZMod 4 ↦ z - a.1) this.symm
        exact absurd h1 (by decide)
      split_ifs with hEq
      · exact (hne hEq).elim
      · push_cast
        rw [hStep, ih, add_assoc]

private lemma fiberWinding_eq_zero_mem_fst {α : Type*} {X : MixedGraph (ZMod 4 × α)}
    {s t : ZMod 4 × α} (p : ArrowWalk X.toDigraph.AdjHom s t) (hw : fiberWinding p = 0) :
    ∀ w ∈ p.vertices, w.1 = s.1 := by
  induction p with
  | nil =>
    intro w hw'
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hw'
    rw [hw']
  | cons p e ih =>
    rename_i a b
    simp only [fiberWinding] at hw
    have hwp : fiberWinding p = 0 := by omega
    have hba : b.1 = a.1 := by
      split_ifs at hw with hEq
      exact hEq
    have ha_mem : a ∈ ArrowWalk.vertices p := by
      cases p <;> simp
    have has : a.1 = s.1 := ih hwp a ha_mem
    intro w hw'
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hw'
    rcases hw' with hw' | rfl
    · exact ih hwp w hw'
    · exact hba.trans has

/-! ### 2. Counterexample 1: `(z, r, g) = (2, 1, 4)` -/

/-- The `8`-vertex `[2, 1; 4]`-mixed graph on `ZMod 4 × Fin 2`: digons pair the two vertices
within each fiber `i : ZMod 4`, and arcs run from every vertex in fiber `i` to every vertex in
fiber `i + 1`. -/
def counterexample214 : MixedGraph (ZMod 4 × Fin 2) where
  digon :=
    { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩ }
  arc := fun u v ↦ v.1 = u.1 + 1
  arc_asymm := fun u v huv hvu ↦ by
    have h2 : (2 : ZMod 4) = 0 := by
      have h : u.1 = u.1 + 2 := by
        calc
          u.1 = v.1 + 1 := hvu
          _ = (u.1 + 1) + 1 := by rw [huv]
          _ = u.1 + 2 := by ring
      simpa using congrArg (fun z : ZMod 4 ↦ z - u.1) h.symm
    exact absurd h2 (by decide)
  disjoint_digon_arc := fun u v ⟨h1, _⟩ ha ↦ by
    have h10 : (1 : ZMod 4) = 0 := by
      have h : u.1 = u.1 + 1 := h1.trans ha
      simpa using congrArg (fun z : ZMod 4 ↦ z - u.1) h.symm
    exact absurd h10 (by decide)

/-- Digon adjacency in `counterexample214`. -/
@[simp]
theorem counterexample214_digon_adj (u v : ZMod 4 × Fin 2) :
    counterexample214.digon.Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by rfl

/-- Arc adjacency in `counterexample214`. -/
@[simp]
theorem counterexample214_arc (u v : ZMod 4 × Fin 2) :
    counterexample214.arc u v ↔ v.1 = u.1 + 1 := by rfl

/-- Decidability of digon adjacency in `counterexample214`. -/
instance instDecidableRelCounterexample214DigonAdj :
    DecidableRel counterexample214.digon.Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ u.2 ≠ v.2) (counterexample214_digon_adj u v).symm

/-- Decidability of arc adjacency in `counterexample214`. -/
instance instDecidableRelCounterexample214Arc :
    DecidableRel counterexample214.arc :=
  fun u v ↦ decidable_of_iff (v.1 = u.1 + 1) (counterexample214_arc u v).symm

private lemma isMixedRegular_counterexample214 : counterexample214.IsMixedRegular 2 1 := by
  rw [MixedGraph.isMixedRegular_iff]
  simp only [MixedGraph.inArcDegree_def, MixedGraph.outArcDegree_def,
    MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  decide

private lemma mixedEgirth_counterexample214 : counterexample214.mixedEgirth = 4 := by
  apply le_antisymm
  · let e01 : counterexample214.toDigraph.AdjHom ((0 : ZMod 4), (0 : Fin 2)) (1, 0) :=
      ⟨.inr (by decide)⟩
    let e12 : counterexample214.toDigraph.AdjHom ((1 : ZMod 4), (0 : Fin 2)) (2, 0) :=
      ⟨.inr (by decide)⟩
    let e23 : counterexample214.toDigraph.AdjHom ((2 : ZMod 4), (0 : Fin 2)) (3, 0) :=
      ⟨.inr (by decide)⟩
    let e30 : counterexample214.toDigraph.AdjHom ((3 : ZMod 4), (0 : Fin 2)) (0, 0) :=
      ⟨.inr (by decide)⟩
    let c : ArrowWalk counterexample214.toDigraph.AdjHom ((0 : ZMod 4), (0 : Fin 2)) (0, 0) :=
      ((((ArrowWalk.nil _).cons e01).cons e12).cons e23).cons e30
    have hc : counterexample214.IsMixedCycle c := by
      rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
      refine ⟨⟨by simp [c], ?_⟩, by simp [c]⟩
      have hv : c.vertices.tail =
          [((1 : ZMod 4), (0 : Fin 2)), (2, 0), (3, 0), (0, 0)] := by
        simp [c]
      rw [hv]
      decide
    simpa [c] using hc.mixedEgirth_le_length
  · rw [MixedGraph.le_mixedEgirth_iff]
    intro v c hc
    have hfst : v.1 = v.1 + (fiberWinding c : ZMod 4) :=
      fiberWinding_fst (X := counterexample214)
        (fun u w h ↦ ((counterexample214_digon_adj u w).mp h).1.symm)
        (fun u w h ↦ (counterexample214_arc u w).mp h) c
    have hzero : (fiberWinding c : ZMod 4) = 0 := by
      have := congrArg (fun z : ZMod 4 ↦ z - v.1) hfst
      simpa using this.symm
    have hdvd : 4 ∣ fiberWinding c := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    by_cases hw : fiberWinding c = 0
    · exfalso
      have hlen3 : 3 ≤ c.length := hc.three_le_length
      have hnodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc.isCycle).2
      have htail_len : c.vertices.tail.length = c.length := by
        rw [← ArrowWalk.map_target_arrows, List.length_map, ArrowWalk.length_arrows]
      have hsub : c.vertices.tail.toFinset ⊆ {(v.1, (0 : Fin 2)), (v.1, (1 : Fin 2))} := by
        intro w hw'
        rw [List.mem_toFinset] at hw'
        have hw_mem : w ∈ c.vertices := List.mem_of_mem_tail hw'
        have hw1 : w.1 = v.1 := fiberWinding_eq_zero_mem_fst c hw w hw_mem
        have hw2 : w.2 = 0 ∨ w.2 = 1 := by omega
        rcases hw2 with h0 | h1
        · simp [Prod.ext_iff, hw1, h0]
        · simp [Prod.ext_iff, hw1, h1]
      have hcard : c.vertices.tail.toFinset.card ≤ 2 := by
        calc
          c.vertices.tail.toFinset.card ≤
              ({(v.1, (0 : Fin 2)), (v.1, (1 : Fin 2))} : Finset (ZMod 4 × Fin 2)).card :=
            Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      rw [List.toFinset_card_of_nodup hnodup, htail_len] at hcard
      omega
    · have h4w : 4 ≤ fiberWinding c := Nat.le_of_dvd (Nat.pos_of_ne_zero hw) hdvd
      have hwl : fiberWinding c ≤ c.length := fiberWinding_le_length c
      exact Nat.cast_le.mpr (le_trans h4w hwl)

/-- `counterexample214` is a `[2, 1; 4]`-mixed graph. -/
theorem isMixedRegularOfGirth_counterexample214 :
    counterexample214.IsMixedRegularOfGirth 2 1 4 :=
  MixedGraph.isMixedRegularOfGirth_iff.mpr
    ⟨isMixedRegular_counterexample214,
      (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide)).mpr
        mixedEgirth_counterexample214⟩

/-- Upper bound `n[2, 1; 4] ≤ 8`. -/
theorem mixedCageOrder_two_one_four_le : MixedGraph.mixedCageOrder 2 1 4 ≤ 8 := by
  have h := MixedGraph.mixedCageOrder_le_card isMixedRegularOfGirth_counterexample214
  simpa using h

private lemma isDigraphParam_circulant_seven :
    IsDigraphParam (circulantDigraph 7 {1, 2}) 2 4 := by
  rw [isDigraphParam_def]
  have hreg := isRegularDigraph_circulantDigraph (n := 7) (S := ({1, 2} : Finset (ZMod 7)))
    (by decide)
  have hcard : ({1, 2} : Finset (ZMod 7)).card = 2 := by decide
  rw [hcard] at hreg
  refine ⟨⟨0⟩, hreg.1, hreg.2, ?_⟩
  · apply le_antisymm
    · let e02 : (circulantDigraph 7 {1, 2}).AdjHom (0 : ZMod 7) 2 := ⟨by decide⟩
      let e24 : (circulantDigraph 7 {1, 2}).AdjHom (2 : ZMod 7) 4 := ⟨by decide⟩
      let e46 : (circulantDigraph 7 {1, 2}).AdjHom (4 : ZMod 7) 6 := ⟨by decide⟩
      let e60 : (circulantDigraph 7 {1, 2}).AdjHom (6 : ZMod 7) 0 := ⟨by decide⟩
      let p : ArrowWalk (circulantDigraph 7 {1, 2}).AdjHom (0 : ZMod 7) 0 :=
        ((((ArrowWalk.nil _).cons e02).cons e24).cons e46).cons e60
      simpa [p] using Digraph.egirth_le_length_of_closed_walk p (by simp [p])
    · exact four_le_egirth_circulantDigraph (n := 7) (k := 2) (S := {1, 2})
        (by decide) (by omega)

private lemma seven_le_of_isDigraphParam_two_four {n : ℕ} (D : Digraph (Fin n))
    (hD : IsDigraphParam D 2 4) : 7 ≤ n := by
  classical
  rw [isDigraphParam_def] at hD
  obtain ⟨⟨v⟩, _, hreg, heg⟩ := hD
  have h4 : (4 : ℕ∞) ≤ D.egirth := by simp [heg]
  have hno1 : ∀ u, ¬ D.Adj u u := not_adj_self_of_four_le_egirth h4
  have hno2 : ∀ u w, D.Adj u w → ¬ D.Adj w u := fun _ _ h ↦
    not_adj_symm_of_four_le_egirth h4 h
  have hno3 : ∀ u w z, D.Adj u w → D.Adj w z → ¬ D.Adj z u := fun _ _ _ h1 h2 ↦
    not_adj_triangle_of_four_le_egirth h4 h1 h2
  let outN : Fin n → Finset (Fin n) := fun u ↦ Finset.univ.filter (fun w ↦ D.Adj u w)
  let inN : Fin n → Finset (Fin n) := fun u ↦ Finset.univ.filter (fun w ↦ D.Adj w u)
  have houtCard : ∀ u, (outN u).card = 2 := fun u ↦ by
    have h := hreg.outDegree_eq u
    rw [Digraph.outDegree_eq_card_filter] at h
    simpa [outN] using h
  have hinCard : ∀ u, (inN u).card = 2 := fun u ↦ by
    have h := hreg.inDegree_eq u
    rw [Digraph.inDegree_eq_card_filter] at h
    simpa [inN] using h
  obtain ⟨a, b, hab, hO⟩ := Finset.card_eq_two.mp (houtCard v)
  have hex : ∃ x y : Fin n, x ≠ y ∧ outN v = {x, y} ∧ ¬ D.Adj x y := by
    by_cases h : D.Adj a b
    · exact ⟨b, a, hab.symm, by rw [hO, Finset.pair_comm], hno2 a b h⟩
    · exact ⟨a, b, hab, hO, h⟩
  obtain ⟨x, y, hxy, hOxy, hnot_xy⟩ := hex
  have hvx : D.Adj v x := by
    have hx : x ∈ outN v := by rw [hOxy]; simp
    simpa [outN] using hx
  have hdisj_v_O : Disjoint ({v} : Finset (Fin n)) (outN v) := by
    rw [Finset.disjoint_singleton_left]
    simp [outN, hno1 v]
  have hdisj_vO_I : Disjoint ({v} ∪ outN v) (inN v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, outN, inN] at hw1 hw2
    rcases hw1 with hwv | hvw
    · rw [hwv] at hw2
      exact hno1 v hw2
    · exact hno2 v w hvw hw2
  have hdisj_base_Ox : Disjoint ({v} ∪ outN v ∪ inN v) (outN x) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, outN] at hw2
    simp only [Finset.mem_union, Finset.mem_singleton] at hw1
    rcases hw1 with (hwv | hwO) | hwI
    · rw [hwv] at hw2
      exact hno2 v x hvx hw2
    · rw [hOxy, Finset.mem_insert, Finset.mem_singleton] at hwO
      rcases hwO with hwx | hwy
      · rw [hwx] at hw2
        exact hno1 x hw2
      · rw [hwy] at hw2
        exact hnot_xy hw2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inN] at hwI
      exact hno3 v x w hvx hw2 hwI
  have hcard : ({v} ∪ outN v ∪ inN v ∪ outN x).card = 7 := by
    rw [Finset.card_union_of_disjoint hdisj_base_Ox,
      Finset.card_union_of_disjoint hdisj_vO_I,
      Finset.card_union_of_disjoint hdisj_v_O,
      Finset.card_singleton, houtCard v, hinCard v, houtCard x]
  calc
    7 = ({v} ∪ outN v ∪ inN v ∪ outN x).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

/-- Exact minimum order `n[2, 4] = 7` of a `2`-regular loopless digraph of girth `4`. -/
theorem digraphCageOrder_two_four : digraphCageOrder 2 4 = 7 := by
  apply le_antisymm
  · have h := digraphCageOrder_le_card isDigraphParam_circulant_seven
    simpa using h
  · exact le_digraphCageOrder_of_forall
      ⟨7, hasDigraphParamOfOrder_of_digraph isDigraphParam_circulant_seven⟩
      (fun _ D hD ↦ seven_le_of_isDigraphParam_two_four D hD)

/-! ### 3. Counterexample 2: `(z, r, g) = (4, 2, 4)` -/

/-- The `16`-vertex `[4, 2; 4]`-mixed graph on `ZMod 4 × ZMod 4`: each fiber `i : ZMod 4` carries
an undirected `4`-cycle `C₄` of digons, and arcs run from every vertex in fiber `i` to every
vertex in fiber `i + 1`. -/
def counterexample424 : MixedGraph (ZMod 4 × ZMod 4) where
  digon :=
    { Adj := fun u v ↦ u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)
      symm := ⟨fun u v ⟨h1, h2⟩ ↦ by
        refine ⟨h1.symm, ?_⟩
        rcases h2 with h | h
        · right
          have : u.2 - v.2 = -(v.2 - u.2) := by ring
          rw [this, h]
          decide
        · left
          have : u.2 - v.2 = -(v.2 - u.2) := by ring
          rw [this, h]
          decide⟩
      loopless := ⟨fun u ⟨_, h2⟩ ↦ by
        simp only [sub_self] at h2
        rcases h2 with h | h <;> exact absurd h (by decide)⟩ }
  arc := fun u v ↦ v.1 = u.1 + 1
  arc_asymm := fun u v huv hvu ↦ by
    have h2 : (2 : ZMod 4) = 0 := by
      have h : u.1 = u.1 + 2 := by
        calc
          u.1 = v.1 + 1 := hvu
          _ = (u.1 + 1) + 1 := by rw [huv]
          _ = u.1 + 2 := by ring
      simpa using congrArg (fun z : ZMod 4 ↦ z - u.1) h.symm
    exact absurd h2 (by decide)
  disjoint_digon_arc := fun u v ⟨h1, _⟩ ha ↦ by
    have h10 : (1 : ZMod 4) = 0 := by
      have h : u.1 = u.1 + 1 := h1.trans ha
      simpa using congrArg (fun z : ZMod 4 ↦ z - u.1) h.symm
    exact absurd h10 (by decide)

/-- Digon adjacency in `counterexample424`. -/
@[simp]
theorem counterexample424_digon_adj (u v : ZMod 4 × ZMod 4) :
    counterexample424.digon.Adj u v ↔ u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3) := by rfl

/-- Arc adjacency in `counterexample424`. -/
@[simp]
theorem counterexample424_arc (u v : ZMod 4 × ZMod 4) :
    counterexample424.arc u v ↔ v.1 = u.1 + 1 := by rfl

/-- Decidability of digon adjacency in `counterexample424`. -/
instance instDecidableRelCounterexample424DigonAdj :
    DecidableRel counterexample424.digon.Adj :=
  fun u v ↦
    decidable_of_iff (u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3))
      (counterexample424_digon_adj u v).symm

/-- Decidability of arc adjacency in `counterexample424`. -/
instance instDecidableRelCounterexample424Arc :
    DecidableRel counterexample424.arc :=
  fun u v ↦ decidable_of_iff (v.1 = u.1 + 1) (counterexample424_arc u v).symm

private lemma isMixedRegular_counterexample424 : counterexample424.IsMixedRegular 4 2 := by
  rw [MixedGraph.isMixedRegular_iff]
  simp only [MixedGraph.inArcDegree_def, MixedGraph.outArcDegree_def,
    MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  decide

private lemma counterexample424_parity_of_winding_zero {s t : ZMod 4 × ZMod 4}
    (p : ArrowWalk counterexample424.toDigraph.AdjHom s t) (hw : fiberWinding p = 0) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.2 =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) s.2 + (p.length : ZMod 2) := by
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  change φ t.2 = φ s.2 + (p.length : ZMod 2)
  induction p with
  | nil => simp
  | cons p e ih =>
    rename_i a b
    simp only [fiberWinding] at hw
    have hwp : fiberWinding p = 0 := by omega
    have hba : b.1 = a.1 := by
      split_ifs at hw with hEq
      exact hEq
    have he : counterexample424.digon.Adj a b ∨ counterexample424.arc a b :=
      (MixedGraph.toDigraph_adj counterexample424 a b).mp e.down
    have hdig : counterexample424.digon.Adj a b := by
      rcases he with hd | ha
      · exact hd
      · exfalso
        have ha' : b.1 = a.1 + 1 := (counterexample424_arc a b).mp ha
        have h1 : (1 : ZMod 4) = 0 := by
          have h : a.1 = a.1 + 1 := hba.symm.trans ha'
          simpa using congrArg (fun z : ZMod 4 ↦ z - a.1) h.symm
        exact absurd h1 (by decide)
    have hdiff : φ (b.2 - a.2) = 1 := by
      rcases ((counterexample424_digon_adj a b).mp hdig).2 with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide
    have hstep2 : φ b.2 = φ a.2 + 1 := by
      rw [map_sub] at hdiff
      have := congrArg (fun z : ZMod 2 ↦ z + φ a.2) hdiff
      simpa [add_comm] using this
    simp only [ArrowWalk.length, Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [hstep2, ih hwp, add_assoc]

private lemma mixedEgirth_counterexample424 : counterexample424.mixedEgirth = 4 := by
  apply le_antisymm
  · let e01 : counterexample424.toDigraph.AdjHom ((0 : ZMod 4), (0 : ZMod 4)) (1, 0) :=
      ⟨.inr (by decide)⟩
    let e12 : counterexample424.toDigraph.AdjHom ((1 : ZMod 4), (0 : ZMod 4)) (2, 0) :=
      ⟨.inr (by decide)⟩
    let e23 : counterexample424.toDigraph.AdjHom ((2 : ZMod 4), (0 : ZMod 4)) (3, 0) :=
      ⟨.inr (by decide)⟩
    let e30 : counterexample424.toDigraph.AdjHom ((3 : ZMod 4), (0 : ZMod 4)) (0, 0) :=
      ⟨.inr (by decide)⟩
    let c : ArrowWalk counterexample424.toDigraph.AdjHom ((0 : ZMod 4), (0 : ZMod 4)) (0, 0) :=
      ((((ArrowWalk.nil _).cons e01).cons e12).cons e23).cons e30
    have hc : counterexample424.IsMixedCycle c := by
      rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
      refine ⟨⟨by simp [c], ?_⟩, by simp [c]⟩
      have hv : c.vertices.tail =
          [((1 : ZMod 4), (0 : ZMod 4)), (2, 0), (3, 0), (0, 0)] := by
        simp [c]
      rw [hv]
      decide
    simpa [c] using hc.mixedEgirth_le_length
  · rw [MixedGraph.le_mixedEgirth_iff]
    intro v c hc
    have hfst : v.1 = v.1 + (fiberWinding c : ZMod 4) :=
      fiberWinding_fst (X := counterexample424)
        (fun u w h ↦ ((counterexample424_digon_adj u w).mp h).1.symm)
        (fun u w h ↦ (counterexample424_arc u w).mp h) c
    have hzero : (fiberWinding c : ZMod 4) = 0 := by
      have := congrArg (fun z : ZMod 4 ↦ z - v.1) hfst
      simpa using this.symm
    have hdvd : 4 ∣ fiberWinding c := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    by_cases hw : fiberWinding c = 0
    · have hpar := counterexample424_parity_of_winding_zero c hw
      have h2z : (c.length : ZMod 2) = 0 := by
        have := congrArg (fun z : ZMod 2 ↦ z - ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) v.2) hpar
        simpa using this.symm
      have h2dvd : 2 ∣ c.length := (ZMod.natCast_eq_zero_iff _ _).mp h2z
      have h3 : 3 ≤ c.length := hc.three_le_length
      have h4 : 4 ≤ c.length := by omega
      exact Nat.cast_le.mpr h4
    · have h4w : 4 ≤ fiberWinding c := Nat.le_of_dvd (Nat.pos_of_ne_zero hw) hdvd
      have hwl : fiberWinding c ≤ c.length := fiberWinding_le_length c
      exact Nat.cast_le.mpr (le_trans h4w hwl)

/-- `counterexample424` is a `[4, 2; 4]`-mixed graph. -/
theorem isMixedRegularOfGirth_counterexample424 :
    counterexample424.IsMixedRegularOfGirth 4 2 4 :=
  MixedGraph.isMixedRegularOfGirth_iff.mpr
    ⟨isMixedRegular_counterexample424,
      (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide)).mpr
        mixedEgirth_counterexample424⟩

/-- Upper bound `n[4, 2; 4] ≤ 16`. -/
theorem mixedCageOrder_four_two_four_le : MixedGraph.mixedCageOrder 4 2 4 ≤ 16 := by
  have h := MixedGraph.mixedCageOrder_le_card isMixedRegularOfGirth_counterexample424
  simpa using h

private lemma isDigraphParam_circulant_thirteen :
    IsDigraphParam (circulantDigraph 13 {1, 2, 3, 4}) 4 4 := by
  rw [isDigraphParam_def]
  have hreg := isRegularDigraph_circulantDigraph (n := 13)
    (S := ({1, 2, 3, 4} : Finset (ZMod 13))) (by decide)
  have hcard : ({1, 2, 3, 4} : Finset (ZMod 13)).card = 4 := by decide
  rw [hcard] at hreg
  refine ⟨⟨0⟩, hreg.1, hreg.2, ?_⟩
  · apply le_antisymm
    · let e04 : (circulantDigraph 13 {1, 2, 3, 4}).AdjHom (0 : ZMod 13) 4 := ⟨by decide⟩
      let e48 : (circulantDigraph 13 {1, 2, 3, 4}).AdjHom (4 : ZMod 13) 8 := ⟨by decide⟩
      let e8c : (circulantDigraph 13 {1, 2, 3, 4}).AdjHom (8 : ZMod 13) 12 := ⟨by decide⟩
      let ec0 : (circulantDigraph 13 {1, 2, 3, 4}).AdjHom (12 : ZMod 13) 0 := ⟨by decide⟩
      let p : ArrowWalk (circulantDigraph 13 {1, 2, 3, 4}).AdjHom (0 : ZMod 13) 0 :=
        ((((ArrowWalk.nil _).cons e04).cons e48).cons e8c).cons ec0
      simpa [p] using Digraph.egirth_le_length_of_closed_walk p (by simp [p])
    · exact four_le_egirth_circulantDigraph (n := 13) (k := 4) (S := {1, 2, 3, 4})
        (by decide) (by omega)

private lemma out_inter_cycle_le_one {V : Type*} [DecidableEq V] {D : Digraph V}
    (hno1 : ∀ u, ¬ D.Adj u u)
    (hno2 : ∀ u w, D.Adj u w → ¬ D.Adj w u)
    (hno3 : ∀ u w z, D.Adj u w → D.Adj w z → ¬ D.Adj z u)
    {outN : V → Finset V} (hout : ∀ u w, w ∈ outN u ↔ D.Adj u w)
    {O : Finset V} {x₀ x₁ x₂ x₃ : V}
    (hO : O = {x₀, x₁, x₂, x₃})
    (h23 : D.Adj x₂ x₃) (h30 : D.Adj x₃ x₀) :
    (outN x₀ ∩ O).card ≤ 1 := by
  have hsub : outN x₀ ∩ O ⊆ {x₁} := by
    intro w hw
    rw [Finset.mem_inter, hout, hO] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw.2 with h | h | h | h
    · rw [h] at hw
      exact (hno1 x₀ hw.1).elim
    · exact h
    · rw [h] at hw
      exact (hno3 x₀ x₂ x₃ hw.1 h23 h30).elim
    · rw [h] at hw
      exact (hno2 x₃ x₀ h30 hw.1).elim
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma thirteen_le_of_isDigraphParam_four_four {n : ℕ} (D : Digraph (Fin n))
    (hD : IsDigraphParam D 4 4) : 13 ≤ n := by
  classical
  by_contra hlt
  have hn12 : n ≤ 12 := by omega
  rw [isDigraphParam_def] at hD
  obtain ⟨⟨v⟩, _, hreg, heg⟩ := hD
  have h4 : (4 : ℕ∞) ≤ D.egirth := by simp [heg]
  have hno1 : ∀ u, ¬ D.Adj u u := not_adj_self_of_four_le_egirth h4
  have hno2 : ∀ u w, D.Adj u w → ¬ D.Adj w u := fun _ _ h ↦
    not_adj_symm_of_four_le_egirth h4 h
  have hno3 : ∀ u w z, D.Adj u w → D.Adj w z → ¬ D.Adj z u := fun _ _ _ h1 h2 ↦
    not_adj_triangle_of_four_le_egirth h4 h1 h2
  let outN : Fin n → Finset (Fin n) := fun u ↦ Finset.univ.filter (fun w ↦ D.Adj u w)
  let inN : Fin n → Finset (Fin n) := fun u ↦ Finset.univ.filter (fun w ↦ D.Adj w u)
  have hmem_out : ∀ u w, w ∈ outN u ↔ D.Adj u w := fun u w ↦ by simp [outN]
  have hmem_in : ∀ u w, w ∈ inN u ↔ D.Adj w u := fun u w ↦ by simp [inN]
  have houtCard : ∀ u, (outN u).card = 4 := fun u ↦ by
    have h := hreg.outDegree_eq u
    rw [Digraph.outDegree_eq_card_filter] at h
    simpa [outN] using h
  have hinCard : ∀ u, (inN u).card = 4 := fun u ↦ by
    have h := hreg.inDegree_eq u
    rw [Digraph.inDegree_eq_card_filter] at h
    simpa [inN] using h
  let O : Finset (Fin n) := outN v
  let I : Finset (Fin n) := inN v
  let B : Finset (Fin n) := {v} ∪ O ∪ I
  let R : Finset (Fin n) := Finset.univ \ B
  have hdisj_v_O : Disjoint ({v} : Finset (Fin n)) O := by
    rw [Finset.disjoint_singleton_left, hmem_out]
    exact hno1 v
  have hdisj_vO_I : Disjoint ({v} ∪ O) I := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [hmem_in] at hw2
    simp only [Finset.mem_union, Finset.mem_singleton] at hw1
    rcases hw1 with hwv | hvw
    · rw [hwv] at hw2
      exact hno1 v hw2
    · exact hno2 v w ((hmem_out v w).mp hvw) hw2
  have hBcard : B.card = 9 := by
    simp only [B]
    rw [Finset.card_union_of_disjoint hdisj_vO_I,
      Finset.card_union_of_disjoint hdisj_v_O,
      Finset.card_singleton, houtCard v, hinCard v]
  have hRcard_le : R.card ≤ 3 := by
    have hsum : B.card + R.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      simpa [R, add_comm] using this
    omega
  have hdisj_O_R : Disjoint O R := by
    rw [Finset.disjoint_left]
    intro w hwO hwR
    simp only [R, B, Finset.mem_sdiff, Finset.mem_union] at hwR
    exact hwR.2 (Or.inl (Or.inr hwO))
  have hout_O_sub : ∀ a ∈ O, outN a ⊆ O ∪ R := by
    intro a ha w hw
    have hva : D.Adj v a := (hmem_out v a).mp ha
    have haw : D.Adj a w := (hmem_out a w).mp hw
    by_cases hwB : w ∈ B
    · simp only [B, Finset.mem_union, Finset.mem_singleton] at hwB
      rcases hwB with (hwv | hwO) | hwI
      · rw [hwv] at haw
        exact (hno2 v a hva haw).elim
      · exact Finset.mem_union_left R hwO
      · exact (hno3 v a w hva haw ((hmem_in v w).mp hwI)).elim
    · exact Finset.mem_union_right O (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩)
  have hout_split : ∀ a ∈ O, 4 ≤ (outN a ∩ O).card + (outN a ∩ R).card := by
    intro a ha
    have hunion : outN a = (outN a ∩ O) ∪ (outN a ∩ R) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hout_O_sub a ha hw) with h1 | h2
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, h2⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    calc
      4 = (outN a).card := (houtCard a).symm
      _ = ((outN a ∩ O) ∪ (outN a ∩ R)).card := congrArg Finset.card hunion
      _ ≤ (outN a ∩ O).card + (outN a ∩ R).card := Finset.card_union_le _ _
  have hstep_O : ∀ a ∈ O, ∃ b ∈ O, D.Adj a b := by
    intro a ha
    have hle := hout_split a ha
    have hRle : (outN a ∩ R).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hRcard_le
    have hpos : 0 < (outN a ∩ O).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, hmem_out] at hb
    exact ⟨b, hb.2, hb.1⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [houtCard v]; omega : 0 < O.card)
  obtain ⟨a₁, ha₁, h01⟩ := hstep_O a₀ ha₀
  obtain ⟨a₂, ha₂, h12⟩ := hstep_O a₁ ha₁
  obtain ⟨a₃, ha₃, h23⟩ := hstep_O a₂ ha₂
  obtain ⟨a₄, ha₄, h34⟩ := hstep_O a₃ ha₃
  have h01_ne : a₀ ≠ a₁ := fun h ↦ hno1 a₀ (h ▸ h01)
  have h12_ne : a₁ ≠ a₂ := fun h ↦ hno1 a₁ (h ▸ h12)
  have h02_ne : a₀ ≠ a₂ := fun h ↦ hno2 a₀ a₁ h01 (h ▸ h12)
  have h23_ne : a₂ ≠ a₃ := fun h ↦ hno1 a₂ (h ▸ h23)
  have h13_ne : a₁ ≠ a₃ := fun h ↦ hno2 a₁ a₂ h12 (h ▸ h23)
  have h03_ne : a₀ ≠ a₃ := fun h ↦ hno3 a₀ a₁ a₂ h01 h12 (h ▸ h23)
  have hO_eq : O = {a₀, a₁, a₂, a₃} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · rw [houtCard v]
      have hc4 : ({a₀, a₁, a₂, a₃} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23_ne]
        · simp [h12_ne, h13_ne]
        · simp [h01_ne, h02_ne, h03_ne]
      omega
  have h30 : D.Adj a₃ a₀ := by
    rw [hO_eq] at ha₄
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₄
    rcases ha₄ with h | h | h | h
    · rw [h] at h34; exact h34
    · rw [h] at h34; exact (hno3 a₁ a₂ a₃ h12 h23 h34).elim
    · rw [h] at h34; exact (hno2 a₂ a₃ h23 h34).elim
    · rw [h] at h34; exact (hno1 a₃ h34).elim
  have hout_inter_O_le : ∀ a ∈ O, (outN a ∩ O).card ≤ 1 := by
    intro a ha
    rw [hO_eq] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h
    · rw [h]
      exact out_inter_cycle_le_one hno1 hno2 hno3 hmem_out hO_eq h23 h30
    · rw [h]
      have hO1 : O = {a₁, a₂, a₃, a₀} := by rw [hO_eq]; ext w; simp; tauto
      exact out_inter_cycle_le_one hno1 hno2 hno3 hmem_out hO1 h30 h01
    · rw [h]
      have hO2 : O = {a₂, a₃, a₀, a₁} := by rw [hO_eq]; ext w; simp; tauto
      exact out_inter_cycle_le_one hno1 hno2 hno3 hmem_out hO2 h01 h12
    · rw [h]
      have hO3 : O = {a₃, a₀, a₁, a₂} := by rw [hO_eq]; ext w; simp; tauto
      exact out_inter_cycle_le_one hno1 hno2 hno3 hmem_out hO3 h12 h23
  have hOR : ∀ a ∈ O, ∀ r ∈ R, D.Adj a r := by
    intro a ha
    have hle := hout_split a ha
    have h1 : (outN a ∩ O).card ≤ 1 := hout_inter_O_le a ha
    have h3 : 3 ≤ (outN a ∩ R).card := by omega
    have heq : outN a ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_trans hRcard_le h3)
    intro r hr
    rw [← heq, Finset.mem_inter, hmem_out] at hr
    exact hr.1
  have hRcard : R.card = 3 := by
    have h1 : (outN a₀ ∩ O).card ≤ 1 := hout_inter_O_le a₀ ha₀
    have hle := hout_split a₀ ha₀
    have hRle : (outN a₀ ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hinR_eq : ∀ r ∈ R, inN r = O := by
    intro r hr
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      exact (hmem_in r a).mpr (hOR a ha r hr)
    · rw [houtCard v, hinCard r]
  have hRI : ∀ r ∈ R, ∀ b ∈ I, D.Adj r b := by
    intro r hr
    have hsub : outN r ⊆ I := by
      intro w hw
      have hrw : D.Adj r w := (hmem_out r w).mp hw
      by_cases hwB : w ∈ B
      · simp only [B, Finset.mem_union, Finset.mem_singleton] at hwB
        rcases hwB with (hwv | hwO) | hwI
        · rw [hwv] at hrw
          exact (hno3 v a₀ r ((hmem_out v a₀).mp ha₀) (hOR a₀ ha₀ r hr) hrw).elim
        · exact (hno2 w r (hOR w hwO r hr) hrw).elim
        · exact hwI
      · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩
        have hr_in : r ∈ inN w := (hmem_in w r).mpr hrw
        rw [hinR_eq w hwR] at hr_in
        exact (Finset.disjoint_left.mp hdisj_O_R hr_in hr).elim
    have heq : outN r = I :=
      Finset.eq_of_subset_of_card_le hsub (by rw [houtCard r, hinCard v])
    intro b hb
    rw [← heq, hmem_out] at hb
    exact hb
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hII : ∀ b₁ ∈ I, ∀ b₂ ∈ I, b₁ ≠ b₂ → D.Adj b₁ b₂ := by
    intro b₁ hb₁
    have hsub : outN b₁ ⊆ {v} ∪ (I \ {b₁}) := by
      intro w hw
      have hbw : D.Adj b₁ w := (hmem_out b₁ w).mp hw
      by_cases hwB : w ∈ B
      · simp only [B, Finset.mem_union, Finset.mem_singleton] at hwB
        rcases hwB with (hwv | hwO) | hwI
        · rw [hwv]
          exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        · exact (hno3 b₁ w r₀ hbw (hOR w hwO r₀ hr₀) (hRI r₀ hr₀ b₁ hb₁)).elim
        · have hne : w ≠ b₁ := fun h ↦ hno1 b₁ (h ▸ hbw)
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwI, by simp [hne]⟩)
      · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩
        exact (hno2 w b₁ (hRI w hwR b₁ hb₁) hbw).elim
    have hdisj : Disjoint ({v} : Finset (Fin n)) (I \ {b₁}) := by
      rw [Finset.disjoint_singleton_left]
      intro hvI
      exact hno1 v ((hmem_in v v).mp (Finset.mem_sdiff.mp hvI).1)
    have hcard_rhs : ({v} ∪ (I \ {b₁})).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hb₁),
        Finset.card_singleton, hinCard v]
    have heq : outN b₁ = {v} ∪ (I \ {b₁}) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [houtCard b₁, hcard_rhs])
    intro b₂ hb₂ hne
    have hmem : b₂ ∈ outN b₁ := by
      rw [heq]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb₂, by simp [hne.symm]⟩)
    exact (hmem_out b₁ b₂).mp hmem
  have h1lt : 1 < I.card := by rw [hinCard v]; omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp h1lt
  exact hno2 b₁ b₂ (hII b₁ hb₁ b₂ hb₂ hne) (hII b₂ hb₂ b₁ hb₁ hne.symm)

/-- Exact minimum order `n[4, 4] = 13` of a `4`-regular loopless digraph of girth `4`. -/
theorem digraphCageOrder_four_four : digraphCageOrder 4 4 = 13 := by
  apply le_antisymm
  · have h := digraphCageOrder_le_card isDigraphParam_circulant_thirteen
    simpa using h
  · exact le_digraphCageOrder_of_forall
      ⟨13, hasDigraphParamOfOrder_of_digraph isDigraphParam_circulant_thirteen⟩
      (fun _ D hD ↦ thirteen_le_of_isDigraphParam_four_four D hD)

/-! ### 4. Public Refutation and Non-Vacuity Theorems -/

/-- Non-vacuity of the standing hypotheses: both `(z, r, g) = (2, 1, 4)` and `(4, 2, 4)` admit
genuine finite `[z, r; g]`-mixed graphs and `z`-regular digraphs of girth `g`. -/
theorem nonvacuity_standing_hypotheses_lower_bound :
    (∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder 2 1 4 n) ∧
    (∃ n, HasDigraphParamOfOrder 2 4 n) ∧
    (∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder 4 2 4 n) ∧
    (∃ n, HasDigraphParamOfOrder 4 4 n) :=
  ⟨⟨8, by
      simpa using MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype
        isMixedRegularOfGirth_counterexample214⟩,
   ⟨7, hasDigraphParamOfOrder_of_digraph isDigraphParam_circulant_seven⟩,
   ⟨16, by
      simpa using MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype
        isMixedRegularOfGirth_counterexample424⟩,
   ⟨13, hasDigraphParamOfOrder_of_digraph isDigraphParam_circulant_thirteen⟩⟩

/-- Disproof of the mixed-cage lower bound claimed in Section 4, Theorem 7
(`thm:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:429-431`),
`digraphCageOrder z g + ahmBound r g - g ≤ MixedGraph.mixedCageOrder z r g`, under all standing
hypotheses `1 ≤ z`, `1 ≤ r`, `3 ≤ g`, and existence of both graphs (refuted at
`(z, r, g) = (2, 1, 4)`, where `MixedGraph.mixedCageOrder 2 1 4 ≤ 8 < 9 = 7 + 6 - 4`). -/
theorem disproof_theorem_lower_bound_mixedCages :
    ¬ (∀ z r g : ℕ, 1 ≤ z → 1 ≤ r → 3 ≤ g →
      (∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder z r g n) →
      (∃ n, HasDigraphParamOfOrder z g n) →
      digraphCageOrder z g + ahmBound r g - g ≤ MixedGraph.mixedCageOrder z r g) := by
  intro h
  have h214 := h 2 1 4 (by omega) (by omega) (by omega)
    nonvacuity_standing_hypotheses_lower_bound.1
    nonvacuity_standing_hypotheses_lower_bound.2.1
  rw [digraphCageOrder_two_four, ahmBound_one_four] at h214
  have hle := mixedCageOrder_two_one_four_le
  omega

/-- Stronger disproof of Section 4, Theorem 7 (`thm:lower_bound_mixedCages`,
`arxiv-OnMixedCages.tex:429-431`) showing that the claimed mixed-cage lower bound still fails under
the restricted standing hypotheses `2 ≤ z`, `2 ≤ r`, and `4 ≤ g` (refuted at
`(z, r, g) = (4, 2, 4)`, where `MixedGraph.mixedCageOrder 4 2 4 ≤ 16 < 17 = 13 + 8 - 4`). -/
theorem disproof_theorem_lower_bound_mixedCages_ge_two :
    ¬ (∀ z r g : ℕ, 2 ≤ z → 2 ≤ r → 4 ≤ g →
      (∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder z r g n) →
      (∃ n, HasDigraphParamOfOrder z g n) →
      digraphCageOrder z g + ahmBound r g - g ≤ MixedGraph.mixedCageOrder z r g) := by
  intro h
  have h424 := h 4 2 4 (by omega) (by omega) (by omega)
    nonvacuity_standing_hypotheses_lower_bound.2.2.1
    nonvacuity_standing_hypotheses_lower_bound.2.2.2
  rw [digraphCageOrder_four_four, ahmBound_two_four] at h424
  have hle := mixedCageOrder_four_two_four_le
  omega

/-- Instance-level refutation of Section 4, Conjecture 8 (`conj:lower_bound_mixedCages`,
`arxiv-OnMixedCages.tex:438-440`): at both `(z, r, g) = (2, 1, 4)` and `(4, 2, 4)`, the
Behzad–Chartrand–Wall equality `digraphCageOrder z g = z * (g - 1) + 1` holds unconditionally while
the conjectured lower bound `z * (g - 1) + 1 + ahmBound r g - g ≤ MixedGraph.mixedCageOrder z r g`
fails. -/
theorem disproof_conjecture_lower_bound_mixedCages_instance :
    (digraphCageOrder 2 4 = 2 * (4 - 1) + 1 ∧
      ¬ (2 * (4 - 1) + 1 + ahmBound 1 4 - 4 ≤ MixedGraph.mixedCageOrder 2 1 4)) ∧
    (digraphCageOrder 4 4 = 4 * (4 - 1) + 1 ∧
      ¬ (4 * (4 - 1) + 1 + ahmBound 2 4 - 4 ≤ MixedGraph.mixedCageOrder 4 2 4)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [digraphCageOrder_two_four]
  · rw [ahmBound_one_four]
    have hle := mixedCageOrder_two_one_four_le
    omega
  · rw [digraphCageOrder_four_four]
  · rw [ahmBound_two_four]
    have hle := mixedCageOrder_four_two_four_le
    omega

end Papers.arxiv_2401_14768
