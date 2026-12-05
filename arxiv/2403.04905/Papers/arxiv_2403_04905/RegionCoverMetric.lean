module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Defs
public import PaperLib.Combinatorics.SpectralGraph.BoundaryFlow
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Subregion-Cover Metric on Active Host Graphs for Region Intersection Graphs

Develops the host-graph subregion-cover metric `coverDist` on the active subgraph
`activeHostGraph G₀ R ≤ G₀` for region intersection graphs `G` over `G₀`, proving exact triangle
inequality, symmetry, connectedness of metric balls, ball-padded subset monotonicity, optimal
simple subregion chains, short-leg construction with additive slack `+ Emax`, and two-sided
equivalence with `SimpleGraph.vertexWeightDist`.

## Main definitions

- `activeHostGraph`: active host subgraph `G₀' ≤ G₀` retaining edges contained in some region.
- `IsValidSubRegion`, `coverGraph`, `coverCost`, `coverDist`, `coverBall`: subregion-cover metric
  and balls inside any subset `Z ⊆ V₀`.

## Main results

- `exists_short_leg_cover`: optimal subregion-chain short leg to any inner ball with sharp
  additive slack `+ Emax` in every intermediate subset `Q ⊆ Z' ⊆ Z`.
- `connected_coverBall`, `coverDist_mono_ball`: connectivity and ball-padded restriction of
  `coverDist`.
- `coverDist_le_vertexWeightDist_discretized`, `vertexWeightDist_le_coverDist_discretized`:
  two-sided comparison between `coverDist` and `G.vertexWeightDist s`.

## References

- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Active Host Graph and Subregion-Cover Metric -/

section SubregionCoverMetric

variable {V V₀ : Type*} [DecidableEq V₀]

private lemma walk_adj_getElem_succ {α : Type*} {H : SimpleGraph α} {u v : α}
    (w : H.Walk u v) (i : ℕ) (hi : i + 1 < w.support.length) :
    H.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c hab p ih =>
    cases i with
    | zero =>
      cases p with
      | nil => simpa using hab
      | cons _ _ => simpa using hab
    | succ i =>
      exact ih i (by simpa using hi)

/-- Active host subgraph `G₀' ≤ G₀` retaining only edges with both endpoints inside a single
region `R u`. -/
@[expose] def activeHostGraph (G₀ : SimpleGraph V₀) (R : V → Finset V₀) : SimpleGraph V₀ where
  Adj x y := G₀.Adj x y ∧ ∃ u : V, x ∈ R u ∧ y ∈ R u
  symm := ⟨fun _ _ ⟨h, u, hx, hy⟩ ↦ ⟨h.symm, u, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

omit [DecidableEq V₀] in
/-- `activeHostGraph G₀ R` is a spanning subgraph of `G₀`. -/
theorem activeHostGraph_le (G₀ : SimpleGraph V₀) (R : V → Finset V₀) :
    activeHostGraph G₀ R ≤ G₀ := fun _ _ h ↦ h.1

omit [DecidableEq V₀] in
/-- `activeHostGraph G₀ R` inherits $K_{3,3}$-minor-freeness from `G₀`. -/
theorem activeHostGraph_not_isMinor_k33 {G₀ : SimpleGraph V₀} (R : V → Finset V₀)
    (hNo : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G₀) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (activeHostGraph G₀ R) := by
  intro hm
  have hle : IsMinor (activeHostGraph G₀ R) G₀ :=
    IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ h.1
  exact hNo (hm.trans hle)

/-- A valid subregion pair `(u, K)` inside `Z ⊆ V₀`: `K` is nonempty, contained in `R u ∩ Z`,
and induces a connected subgraph of `G₀'`. -/
@[expose] def IsValidSubRegion (G₀ : SimpleGraph V₀) (R : V → Finset V₀)
    (Z : Finset V₀) (c : V × Finset V₀) : Prop :=
  c.2.Nonempty ∧ c.2 ⊆ R c.1 ∩ Z ∧ ((activeHostGraph G₀ R).induce (c.2 : Set V₀)).Connected

/-- Edges of `activeHostGraph G₀ R` inside `Z` covered by a finite set `S` of subregions. -/
@[expose] def coverGraph (G₀ : SimpleGraph V₀) (R : V → Finset V₀)
    (Z : Finset V₀) (S : Finset (V × Finset V₀)) : SimpleGraph V₀ where
  Adj x y := (activeHostGraph G₀ R).Adj x y ∧ x ∈ Z ∧ y ∈ Z ∧ ∃ c ∈ S, x ∈ c.2 ∧ y ∈ c.2
  symm := ⟨fun _ _ ⟨h, hx, hy, c, hc, hxc, hyc⟩ ↦ ⟨h.symm, hy, hx, c, hc, hyc, hxc⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

/-- Total integer weight of a cover `S`. -/
def coverCost (k : V → ℕ) (S : Finset (V × Finset V₀)) : ℕ :=
  ∑ c ∈ S, k c.1

/-- Subregion-cover shortest-path distance inside `Z ⊆ V₀`. -/
noncomputable def coverDist (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z : Finset V₀) (x y : V₀) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (V × Finset V₀),
    (∀ c ∈ S, IsValidSubRegion G₀ R Z c) ∧ (coverGraph G₀ R Z S).Reachable x y ∧
    coverCost k S = m}

/-- Closed `coverDist`-ball around `r` of radius `rad` inside `Z`. -/
noncomputable def coverBall (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z : Finset V₀) (r : V₀) (rad : ℕ) : Finset V₀ :=
  @Finset.filter V₀ (fun z ↦ coverDist G₀ R k Z r z ≤ rad) (Classical.decPred _) Z

/-- Membership characterization for `coverBall`. -/
@[simp]
theorem mem_coverBall_iff {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {r z : V₀} {rad : ℕ} :
    z ∈ coverBall G₀ R k Z r rad ↔ z ∈ Z ∧ coverDist G₀ R k Z r z ≤ rad := by
  simp [coverBall]

omit [DecidableEq V₀] in
private lemma coverGraph_mono {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {Z : Finset V₀}
    {S₁ S₂ : Finset (V × Finset V₀)} (hS : S₁ ⊆ S₂) :
    coverGraph G₀ R Z S₁ ≤ coverGraph G₀ R Z S₂ :=
  fun _ _ ⟨ha, hx, hy, c, hc, hxc, hyc⟩ ↦ ⟨ha, hx, hy, c, hS hc, hxc, hyc⟩

/-- `coverDist` from a vertex to itself is zero. -/
theorem coverDist_self (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z : Finset V₀) (x : V₀) : coverDist G₀ R k Z x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨∅, by simp, SimpleGraph.Reachable.refl x, by simp [coverCost]⟩

/-- Symmetry of `coverDist`. -/
theorem coverDist_symm (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z : Finset V₀) (x y : V₀) : coverDist G₀ R k Z x y = coverDist G₀ R k Z y x := by
  unfold coverDist
  congr 1; ext m
  exact ⟨fun ⟨S, hv, hr, hc⟩ ↦ ⟨S, hv, hr.symm, hc⟩,
    fun ⟨S, hv, hr, hc⟩ ↦ ⟨S, hv, hr.symm, hc⟩⟩

/-- Any valid cover connecting `x` and `y` upper-bounds `coverDist`. -/
theorem coverDist_le_of_cover {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {x y : V₀} {S : Finset (V × Finset V₀)}
    (hvalid : ∀ c ∈ S, IsValidSubRegion G₀ R Z c)
    (hreach : (coverGraph G₀ R Z S).Reachable x y) :
    coverDist G₀ R k Z x y ≤ coverCost k S :=
  Nat.sInf_le ⟨S, hvalid, hreach, rfl⟩

private lemma isValidSubRegion_pair {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {Z : Finset V₀}
    {x y : V₀} (hx : x ∈ Z) (hy : y ∈ Z) (hadj : G₀.Adj x y)
    {u : V} (hxu : x ∈ R u) (hyu : y ∈ R u) :
    IsValidSubRegion G₀ R Z (u, {x, y}) := by
  refine ⟨⟨x, by simp⟩, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr ⟨hxu, hx⟩
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hyu, hy⟩
  · have hadj' : (activeHostGraph G₀ R).Adj x y := ⟨hadj, u, hxu, hyu⟩
    have hpre : ((activeHostGraph G₀ R).induce (({x, y} : Finset V₀) : Set V₀)).Preconnected := by
      intro a b
      have ha : a.1 = x ∨ a.1 = y := by simpa using a.2
      have hb : b.1 = x ∨ b.1 = y := by simpa using b.2
      have hxy : ((activeHostGraph G₀ R).induce (({x, y} : Finset V₀) : Set V₀)).Adj
          ⟨x, by simp⟩ ⟨y, by simp⟩ := hadj'
      rcases ha with hax | hay <;> rcases hb with hbx | hby
      · rw [show a = b from Subtype.ext (hax.trans hbx.symm)]
      · rw [show a = ⟨x, by simp⟩ from Subtype.ext hax,
          show b = ⟨y, by simp⟩ from Subtype.ext hby]
        exact hxy.reachable
      · rw [show a = ⟨y, by simp⟩ from Subtype.ext hay,
          show b = ⟨x, by simp⟩ from Subtype.ext hbx]
        exact hxy.symm.reachable
      · rw [show a = b from Subtype.ext (hay.trans hby.symm)]
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨x, by simp⟩⟩

private lemma exists_cover_of_reachable_induce {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    {Z : Finset V₀} {x y : V₀} (hx : x ∈ Z) (hy : y ∈ Z)
    (hreach : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ S : Finset (V × Finset V₀),
      (∀ c ∈ S, IsValidSubRegion G₀ R Z c) ∧ (coverGraph G₀ R Z S).Reachable x y := by
  classical
  suffices h : ∀ {a b : (Z : Set V₀)},
      ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable a b →
      ∃ S : Finset (V × Finset V₀),
        (∀ c ∈ S, IsValidSubRegion G₀ R Z c) ∧ (coverGraph G₀ R Z S).Reachable a.1 b.1 from
    h hreach
  intro a b ⟨w⟩
  induction w with
  | nil => exact ⟨∅, by simp, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hadj p ih =>
    obtain ⟨S, hSv, hSr⟩ := ih
    obtain ⟨hadjG₀, u, hau, hbu⟩ := hadj
    let c₀ : V × Finset V₀ := (u, {a.1, b.1})
    refine ⟨insert c₀ S, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdS
      · exact isValidSubRegion_pair a.2 b.2 hadjG₀ hau hbu
      · exact hSv d hdS
    · have hab : (coverGraph G₀ R Z (insert c₀ S)).Adj a.1 b.1 :=
        ⟨⟨hadjG₀, u, hau, hbu⟩, a.2, b.2, c₀, Finset.mem_insert_self _ _, by simp [c₀],
          by simp [c₀]⟩
      have hbc : (coverGraph G₀ R Z (insert c₀ S)).Reachable b.1 c.1 :=
        hSr.mono (coverGraph_mono (Finset.subset_insert c₀ S))
      exact hab.reachable.trans hbc

private lemma exists_opt_cover {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {x y : V₀} (hx : x ∈ Z) (hy : y ∈ Z)
    (hreach : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ S : Finset (V × Finset V₀),
      (∀ c ∈ S, IsValidSubRegion G₀ R Z c) ∧ (coverGraph G₀ R Z S).Reachable x y ∧
      coverCost k S = coverDist G₀ R k Z x y := by
  obtain ⟨S₀, hSv₀, hSr₀⟩ := exists_cover_of_reachable_induce hx hy hreach
  have hne : {m : ℕ | ∃ S : Finset (V × Finset V₀),
      (∀ c ∈ S, IsValidSubRegion G₀ R Z c) ∧ (coverGraph G₀ R Z S).Reachable x y ∧
      coverCost k S = m}.Nonempty := ⟨coverCost k S₀, S₀, hSv₀, hSr₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Triangle inequality for `coverDist` inside `Z`. -/
theorem coverDist_triangle {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {x y z : V₀} (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z)
    (hxy : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (hyz : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨y, hy⟩ ⟨z, hz⟩) :
    coverDist G₀ R k Z x z ≤ coverDist G₀ R k Z x y + coverDist G₀ R k Z y z := by
  classical
  obtain ⟨S₁, hS₁v, hS₁r, hS₁c⟩ := exists_opt_cover (k := k) hx hy hxy
  obtain ⟨S₂, hS₂v, hS₂r, hS₂c⟩ := exists_opt_cover (k := k) hy hz hyz
  have hvalid : ∀ c ∈ S₁ ∪ S₂, IsValidSubRegion G₀ R Z c := fun c hc ↦
    (Finset.mem_union.mp hc).elim (hS₁v c) (hS₂v c)
  have hreach : (coverGraph G₀ R Z (S₁ ∪ S₂)).Reachable x z :=
    (hS₁r.mono (coverGraph_mono Finset.subset_union_left)).trans
      (hS₂r.mono (coverGraph_mono Finset.subset_union_right))
  have hunion_le : coverCost k (S₁ ∪ S₂) ≤ coverCost k S₁ + coverCost k S₂ := by
    unfold coverCost
    have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun c ↦ k c.1)
    omega
  calc coverDist G₀ R k Z x z ≤ coverCost k (S₁ ∪ S₂) := coverDist_le_of_cover hvalid hreach
    _ ≤ coverCost k S₁ + coverCost k S₂ := hunion_le
    _ = coverDist G₀ R k Z x y + coverDist G₀ R k Z y z := by rw [hS₁c, hS₂c]

/-- Every edge of `activeHostGraph G₀ R` inside `Z` has `coverDist ≤ Emax`. -/
theorem coverDist_le_of_adj {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {Emax : ℕ} (hk : ∀ u, k u ≤ Emax)
    {x y : V₀} (hx : x ∈ Z) (hy : y ∈ Z) (hadj : (activeHostGraph G₀ R).Adj x y) :
    coverDist G₀ R k Z x y ≤ Emax := by
  obtain ⟨hadjG₀, u, hxu, hyu⟩ := hadj
  let c₀ : V × Finset V₀ := (u, {x, y})
  have hv : ∀ c ∈ ({c₀} : Finset _), IsValidSubRegion G₀ R Z c := fun c hc ↦ by
    rw [Finset.mem_singleton.mp hc]
    exact isValidSubRegion_pair hx hy hadjG₀ hxu hyu
  have hr : (coverGraph G₀ R Z {c₀}).Reachable x y :=
    SimpleGraph.Adj.reachable
      ⟨⟨hadjG₀, u, hxu, hyu⟩, hx, hy, c₀, Finset.mem_singleton_self _, by simp [c₀], by simp [c₀]⟩
  calc coverDist G₀ R k Z x y ≤ coverCost k {c₀} := coverDist_le_of_cover hv hr
    _ = k u := by simp [coverCost, c₀]
    _ ≤ Emax := hk u

private lemma coverGraph_reachable_in_subregion {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    {Z : Finset V₀} {S : Finset (V × Finset V₀)} {c : V × Finset V₀} (hcS : c ∈ S)
    (hcv : IsValidSubRegion G₀ R Z c) {x y : V₀} (hx : x ∈ c.2) (hy : y ∈ c.2) :
    (coverGraph G₀ R Z S).Reachable x y := by
  obtain ⟨w⟩ := hcv.2.2.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : (activeHostGraph G₀ R).induce (c.2 : Set V₀) →g coverGraph G₀ R Z S :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦
        ⟨hab, (Finset.mem_inter.mp (hcv.2.1 a.2)).2,
          (Finset.mem_inter.mp (hcv.2.1 b.2)).2, c, hcS, a.2, b.2⟩ }
  exact ⟨w.map f⟩

private lemma coverDist_le_of_subregion {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {c : V × Finset V₀} (hcv : IsValidSubRegion G₀ R Z c)
    {x y : V₀} (hx : x ∈ c.2) (hy : y ∈ c.2) :
    coverDist G₀ R k Z x y ≤ k c.1 := by
  have hv : ∀ d ∈ ({c} : Finset _), IsValidSubRegion G₀ R Z d := fun d hd ↦ by
    rwa [Finset.mem_singleton.mp hd]
  have hr := coverGraph_reachable_in_subregion (Finset.mem_singleton_self c) hcv hx hy
  simpa [coverCost] using coverDist_le_of_cover (k := k) hv hr

/-- Simple-chain decomposition of an optimal subregion cover: given reachable `x, y ∈ Z`,
there exists a `Nodup` chain `L` of valid subregions in `Z` with `∑ c ∈ L.toFinset, k c.1 ≤
coverDist Z x y`, consecutive intersections nonempty, `x` in the first and `y` in the last
(when `x ≠ y`), witnessing a walk in `G₀'[Z]` with sharp distance slack `+ Emax`. -/
private lemma exists_opt_subregion_chain {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {x y : V₀} (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y)
    (hreach : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ (L : List (V × Finset V₀)) (hL : L ≠ []),
      L.Nodup ∧
      (∀ c ∈ L, IsValidSubRegion G₀ R Z c) ∧
      (x ∈ (L.head hL).2) ∧
      (y ∈ (L.getLast hL).2) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        ((L[i]'(by omega)).2 ∩ (L[i + 1]'hi).2).Nonempty) ∧
      coverCost k (by classical exact L.toFinset) ≤ coverDist G₀ R k Z x y := by
  classical
  obtain ⟨S, hSv, hSr, hSc⟩ := exists_opt_cover (k := k) hx hy hreach
  obtain ⟨p⟩ := hSr
  let IG : SimpleGraph S :=
    { Adj := fun a b ↦ a ≠ b ∧ (a.1.2 ∩ b.1.2).Nonempty
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
  have hwalk_chain : ∀ {u v : V₀} (q : (coverGraph G₀ R Z S).Walk u v), u ≠ v →
      ∃ (c₁ c₂ : S), u ∈ c₁.1.2 ∧ v ∈ c₂.1.2 ∧ IG.Reachable c₁ c₂ := by
    intro u v q
    induction q with
    | nil => intro h; exact (h rfl).elim
    | @cons a b d hab q ih =>
      intro _
      obtain ⟨_, _, _, c₀, hc₀S, ha₀, hb₀⟩ := hab
      let c₀' : S := ⟨c₀, hc₀S⟩
      by_cases hbd : b = d
      · subst hbd
        exact ⟨c₀', c₀', ha₀, hb₀, SimpleGraph.Reachable.refl c₀'⟩
      · obtain ⟨c₁, c₂, hbc₁, hdc₂, hr₁₂⟩ := ih hbd
        have hr01 : IG.Reachable c₀' c₁ := by
          by_cases heq : c₀' = c₁
          · rw [heq]
          · exact SimpleGraph.Adj.reachable ⟨heq, ⟨b, Finset.mem_inter.mpr ⟨hb₀, hbc₁⟩⟩⟩
        exact ⟨c₀', c₂, ha₀, hdc₂, hr01.trans hr₁₂⟩
  obtain ⟨c₁, c₂, hxc₁, hyc₂, hIG⟩ := hwalk_chain p hne
  obtain ⟨w_ig⟩ := hIG
  let q_ig := w_ig.bypass
  have hq_nodup : q_ig.support.Nodup := w_ig.bypass_isPath.support_nodup
  let L : List (V × Finset V₀) := q_ig.support.map Subtype.val
  have hL_nodup : L.Nodup := hq_nodup.map Subtype.val_injective
  have hL_ne : L ≠ [] := by simp [L, SimpleGraph.Walk.support_ne_nil]
  have hL_sub : L.toFinset ⊆ S := by
    intro c hc
    rw [List.mem_toFinset] at hc
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
    exact c'.2
  refine ⟨L, hL_ne, hL_nodup,
    fun c hc ↦ hSv c (hL_sub (List.mem_toFinset.mpr hc)), ?_, ?_, ?_, ?_⟩
  · simp [L, List.head_map, SimpleGraph.Walk.head_support, hxc₁]
  · simp [L, List.getLast_map, SimpleGraph.Walk.getLast_support, hyc₂]
  · intro i hi
    have hi' : i + 1 < q_ig.support.length := by simpa [L] using hi
    have hadj_ig : IG.Adj (q_ig.support[i]'(by omega)) (q_ig.support[i + 1]'hi') :=
      walk_adj_getElem_succ q_ig i hi'
    simpa [L] using hadj_ig.2
  · unfold coverCost at hSc ⊢
    exact (Finset.sum_le_sum_of_subset hL_sub).trans hSc.le

/-- A walk in `G₀'[Z]` together with its subregion chain `L`, yielding a short leg from `x` to any
ball `coverBall Z r (t - 1)` whose entire subregion cover stays inside `Q ⊆ Z'`. -/
theorem exists_short_leg_cover {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} {Emax : ℕ} (hk : ∀ u, k u ≤ Emax)
    {r x : V₀} (hr : r ∈ Z) (hx : x ∈ Z)
    (hreach : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Reachable ⟨r, hr⟩ ⟨x, hx⟩)
    {t M : ℕ} (ht : 0 < t)
    (hlo : t ≤ coverDist G₀ R k Z r x) (hhi : coverDist G₀ R k Z r x < M) :
    ∃ Q : Finset V₀,
      x ∈ Q ∧ Q ⊆ Z ∧ ((activeHostGraph G₀ R).induce (Q : Set V₀)).Connected ∧
      (∀ z ∈ Q, t ≤ coverDist G₀ R k Z r z ∧ coverDist G₀ R k Z r z ≤ coverDist G₀ R k Z r x) ∧
      (∀ (Z' : Finset V₀), Q ⊆ Z' → Z' ⊆ Z → ∀ z ∈ Q,
        coverDist G₀ R k Z' z x ≤ (M - t) + Emax) ∧
      ∃ u ∈ Z, coverDist G₀ R k Z r u < t ∧ ∃ w ∈ Q, (activeHostGraph G₀ R).Adj u w := by
  classical
  have hne : r ≠ x := by
    rintro rfl
    rw [coverDist_self] at hlo; omega
  obtain ⟨L, hL_ne, hL_nodup, hL_valid, hr_head, hx_last, hL_inter, hL_cost⟩ :=
    exists_opt_subregion_chain (k := k) hr hx hne hreach
  -- Build a walk in `G₀'[Z]` stitching together walks inside each `L[i].2`, remembering for each
  -- vertex the index `i < L.length` of the segment that produced it.
  have hstitch : ∀ (m : ℕ) (hm : m < L.length) (z : V₀), z ∈ (L[m]'hm).2 →
      ∃ (verts : List (V₀ × Fin L.length)) (hvn : verts ≠ []),
        (verts.head hvn).1 = r ∧
        (verts.getLast hvn).1 = z ∧
        (∀ p ∈ verts, p.1 ∈ (L[p.2.1]'p.2.2).2) ∧
        (∀ p ∈ verts, p.2.1 ≤ m) ∧
        (∀ (j : ℕ) (hj : j + 1 < verts.length),
          (verts[j]'(by omega)).2.1 ≤ (verts[j + 1]'hj).2.1 ∧
          ((verts[j]'(by omega)).1 = (verts[j + 1]'hj).1 ∨
            ((verts[j]'(by omega)).2 = (verts[j + 1]'hj).2 ∧
              (activeHostGraph G₀ R).Adj (verts[j]'(by omega)).1 (verts[j + 1]'hj).1))) := by
    intro m
    induction m with
    | zero =>
      intro hm z hz
      have h0 : L[0]'hm = L.head hL_ne := by simp [List.head_eq_getElem_zero]
      have hr0 : r ∈ (L[0]'hm).2 := h0 ▸ hr_head
      have hconn0 := (hL_valid _ (List.getElem_mem hm)).2.2
      obtain ⟨w0⟩ := hconn0.preconnected ⟨r, hr0⟩ ⟨z, hz⟩
      let verts : List (V₀ × Fin L.length) := w0.support.map fun a ↦ (a.1, ⟨0, hm⟩)
      have hvn : verts ≠ [] := mt List.map_eq_nil_iff.mp w0.support_ne_nil
      refine ⟨verts, hvn, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [verts]; rw [List.head_map, SimpleGraph.Walk.head_support]
      · dsimp only [verts]; rw [List.getLast_map, SimpleGraph.Walk.getLast_support]
      · intro p hp
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
        exact a.2
      · intro p hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        exact le_rfl
      · intro j hj
        have hj' : j + 1 < w0.support.length := by simpa [verts] using hj
        refine ⟨by simp [verts], Or.inr ⟨by simp [verts], ?_⟩⟩
        have hadj := walk_adj_getElem_succ w0 j hj'
        simpa [verts] using hadj
    | succ m ih =>
      intro hm z hz
      have hm' : m < L.length := by omega
      obtain ⟨q, hq⟩ := hL_inter m hm
      have hq1 : q ∈ (L[m]'hm').2 := (Finset.mem_inter.mp hq).1
      have hq2 : q ∈ (L[m + 1]'hm).2 := (Finset.mem_inter.mp hq).2
      obtain ⟨v1, hv1_ne, hv1_hd, hv1_lt, hv1_mem, hv1_le, hv1_step⟩ := ih hm' q hq1
      have hconn1 := (hL_valid _ (List.getElem_mem hm)).2.2
      obtain ⟨w1⟩ := hconn1.preconnected ⟨q, hq2⟩ ⟨z, hz⟩
      let v2 : List (V₀ × Fin L.length) := w1.support.map fun a ↦ (a.1, ⟨m + 1, hm⟩)
      have hv2_ne : v2 ≠ [] := mt List.map_eq_nil_iff.mp w1.support_ne_nil
      refine ⟨v1 ++ v2, List.append_ne_nil_of_left_ne_nil hv1_ne v2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hv1_ne]; exact hv1_hd
      · rw [List.getLast_append_of_ne_nil _ hv2_ne]
        dsimp only [v2]; rw [List.getLast_map, SimpleGraph.Walk.getLast_support]
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hv1_mem p hp1
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp2; exact a.2
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact (hv1_le p hp1).trans (Nat.le_succ m)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2; exact le_rfl
      · intro j hj
        by_cases h1 : j + 1 < v1.length
        · have hj1 : j < v1.length := by omega
          rw [List.getElem_append_left hj1, List.getElem_append_left h1]
          exact hv1_step j h1
        · by_cases h2 : j + 1 = v1.length
          · have hj1 : j < v1.length := by omega
            have hv2_pos : 0 < v2.length := List.length_pos_iff.mpr hv2_ne
            rw [List.getElem_append_left hj1, List.getElem_append_right (by omega : v1.length ≤
              j + 1)]
            have hidx : j + 1 - v1.length = 0 := by omega
            have hlast : v1[j]'hj1 = v1.getLast hv1_ne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hfirst : v2[j + 1 - v1.length]'(by omega) = v2.head hv2_ne := by
              simp [hidx, List.head_eq_getElem_zero]
            rw [hlast, hfirst]
            have hle_last : (v1.getLast hv1_ne).2.1 ≤ m := hv1_le _ (List.getLast_mem hv1_ne)
            have hv2_hd_eq : v2.head hv2_ne = (q, ⟨m + 1, hm⟩) := by
              dsimp only [v2]; rw [List.head_map, SimpleGraph.Walk.head_support]
            rw [hv2_hd_eq]
            refine ⟨by dsimp only; omega, Or.inl hv1_lt⟩
          · have hge : v1.length ≤ j := by omega
            have hge1 : v1.length ≤ j + 1 := by omega
            rw [List.getElem_append_right hge, List.getElem_append_right hge1]
            have hj2 : j - v1.length + 1 < w1.support.length := by
              have : j + 1 < v1.length + v2.length := by simpa using hj
              have hv2l : v2.length = w1.support.length := by simp [v2]
              omega
            have hidx_eq : j + 1 - v1.length = j - v1.length + 1 := by omega
            refine ⟨by simp [v2], Or.inr ⟨by simp [v2], ?_⟩⟩
            have hadj := walk_adj_getElem_succ w1 (j - v1.length) hj2
            simpa [v2, hidx_eq] using hadj
  have hlast_idx : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_iff.mpr hL_ne) zero_lt_one
  have hx_last' : x ∈ (L[L.length - 1]'hlast_idx).2 := by
    rwa [← List.getLast_eq_getElem hL_ne]
  obtain ⟨verts, hverts_ne, hverts_hd, hverts_lt, hverts_mem, _, hverts_step⟩ :=
    hstitch (L.length - 1) hlast_idx x hx_last'
  -- Helper: prefix cost bound for every element of `verts`
  have hpref_dist : ∀ p ∈ verts,
      coverDist G₀ R k Z r p.1 ≤ ∑ c ∈ (L.take (p.2.1 + 1)).toFinset, k c.1 := by
    intro p hp
    let S_pre := (L.take (p.2.1 + 1)).toFinset
    have hvalid_pre : ∀ c ∈ S_pre, IsValidSubRegion G₀ R Z c := fun c hc ↦
      hL_valid c (List.mem_of_mem_take (List.mem_toFinset.mp hc))
    have hreach_pre : ∀ (i : ℕ) (hi : i ≤ p.2.1), ∀ w ∈ (L[i]'(by omega)).2,
        (coverGraph G₀ R Z S_pre).Reachable r w := by
      intro i
      induction i with
      | zero =>
        intro hi w hw
        have h0 : (0 : ℕ) < L.length := by omega
        have hc0 : L[0]'h0 ∈ S_pre := by
          rw [List.mem_toFinset]
          exact List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩
        have hr0 : r ∈ (L[0]'h0).2 := by
          have : L[0]'h0 = L.head hL_ne := by simp [List.head_eq_getElem_zero]
          rwa [this]
        exact coverGraph_reachable_in_subregion hc0 (hL_valid _ (List.getElem_mem h0)) hr0 hw
      | succ i ih =>
        intro hi w hw
        have hi' : i + 1 < L.length := by omega
        obtain ⟨q, hq⟩ := hL_inter i hi'
        have hrq := ih (by omega) q (Finset.mem_inter.mp hq).1
        have hci : L[i + 1]'hi' ∈ S_pre := by
          rw [List.mem_toFinset]
          exact List.mem_take_iff_getElem.mpr ⟨i + 1, by omega, rfl⟩
        exact hrq.trans (coverGraph_reachable_in_subregion hci
          (hL_valid _ (List.getElem_mem hi')) (Finset.mem_inter.mp hq).2 hw)
    exact coverDist_le_of_cover hvalid_pre (hreach_pre p.2.1 le_rfl p.1 (hverts_mem p hp))
  have hdist_le_end : ∀ p ∈ verts, coverDist G₀ R k Z r p.1 ≤ coverDist G₀ R k Z r x := by
    intro p hp
    have hsub : (L.take (p.2.1 + 1)).toFinset ⊆ L.toFinset := fun c hc ↦
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hc))
    exact (hpref_dist p hp).trans ((Finset.sum_le_sum_of_subset hsub).trans hL_cost)
  -- Find the LAST index `j₀ < verts.length` where `coverDist Z r verts[j₀].1 < t`.
  have hlow_ex : ∃ j : Fin verts.length, coverDist G₀ R k Z r (verts[j.1]'j.2).1 < t := by
    refine ⟨⟨0, List.length_pos_iff.mpr hverts_ne⟩, ?_⟩
    have h0 : (verts[0]'(List.length_pos_iff.mpr hverts_ne)).1 = r := by
      rw [← List.head_eq_getElem_zero hverts_ne]; exact hverts_hd
    rw [h0, coverDist_self]; exact ht
  let lowSet : Finset (Fin verts.length) :=
    Finset.univ.filter fun j ↦ coverDist G₀ R k Z r (verts[j.1]'j.2).1 < t
  have hlow_ne : lowSet.Nonempty := by
    obtain ⟨j, hj⟩ := hlow_ex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin verts.length := lowSet.max' hlow_ne
  have hj₀_lt_t : coverDist G₀ R k Z r (verts[j₀.1]'j₀.2).1 < t :=
    (Finset.mem_filter.mp (Finset.max'_mem lowSet hlow_ne)).2
  have hj₀_not_last : j₀.1 + 1 < verts.length := by
    by_contra hge
    have heq : j₀.1 = verts.length - 1 := by omega
    have hlast : (verts[j₀.1]'j₀.2).1 = x := by
      have : verts[j₀.1]'j₀.2 = verts.getLast hverts_ne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [this]; exact hverts_lt
    rw [hlast] at hj₀_lt_t; omega
  have hall_ge_t : ∀ (j : ℕ) (hj : j < verts.length), j₀.1 < j →
      t ≤ coverDist G₀ R k Z r (verts[j]'hj).1 := by
    intro j hj hgt
    by_contra hlt; push Not at hlt
    have hmem : (⟨j, hj⟩ : Fin verts.length) ∈ lowSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : (⟨j, hj⟩ : Fin verts.length) ≤ j₀ := Finset.le_max' lowSet _ hmem
    change j ≤ j₀.1 at hle; omega
  -- Take the suffix of `verts` strictly after `j₀`.
  let suf := verts.drop (j₀.1 + 1)
  have hsuf_ne : suf ≠ [] := by
    simp [suf, List.drop_eq_nil_iff]; omega
  let Q : Finset V₀ := (suf.map Prod.fst).toFinset
  have hxQ : x ∈ Q := by
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨verts.getLast hverts_ne, ?_, hverts_lt⟩
    rw [List.getLast_eq_getElem hverts_ne]
    exact List.mem_drop_iff_getElem.mpr ⟨verts.length - 1 - (j₀.1 + 1), by omega, by
      congr 1; omega⟩
  have hQ_sub_Z : Q ⊆ Z := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have hpv : p ∈ verts := List.mem_of_mem_drop hp
    exact (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem p.2.2)).2.1 (hverts_mem p hpv))).2
  -- Monotonicity of indices in `verts`
  have hidx_mono : ∀ (a b : ℕ) (hb : b < verts.length) (hab : a ≤ b),
      (verts[a]'(by omega)).2.1 ≤ (verts[b]'hb).2.1 := by
    intro a b hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hverts_step b hb).1
  -- Connectivity of `G₀'[Q]` along the suffix `suf`
  have hsuf_reach : ∀ (a b : ℕ) (ha : j₀.1 + 1 ≤ a) (hb : b < verts.length) (hab : a ≤ b),
      ((activeHostGraph G₀ R).induce (Q : Set V₀)).Reachable
        ⟨(verts[a]'(by omega)).1, List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨verts[a]'(by omega), List.mem_drop_iff_getElem.mpr
            ⟨a - (j₀.1 + 1), by omega, by congr 1; omega⟩, rfl⟩)⟩
        ⟨(verts[b]'hb).1, List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨verts[b]'hb, List.mem_drop_iff_getElem.mpr
            ⟨b - (j₀.1 + 1), by omega, by congr 1; omega⟩, rfl⟩)⟩ := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact SimpleGraph.Reachable.refl _
      · have hprev := ih (by omega) (by omega)
        have hstep := (hverts_step b hb).2
        rcases hstep with heq_v | ⟨_, hadj_v⟩
        · rwa [show (⟨(verts[b]'(by omega)).1, _⟩ : (Q : Set V₀)) =
              ⟨(verts[b + 1]'hb).1, _⟩ from Subtype.ext heq_v] at hprev
        · exact hprev.trans (SimpleGraph.Adj.reachable hadj_v)
  have hQ_conn : ((activeHostGraph G₀ R).induce (Q : Set V₀)).Connected := by
    have hpre : ((activeHostGraph G₀ R).induce (Q : Set V₀)).Preconnected := by
      intro a b
      have hreach_x : ∀ y : (Q : Set V₀),
          ((activeHostGraph G₀ R).induce (Q : Set V₀)).Reachable y ⟨x, hxQ⟩ := by
        intro y
        obtain ⟨p, hp, hpy⟩ := List.mem_map.mp (List.mem_toFinset.mp y.2)
        obtain ⟨d, hd, hp_eq⟩ := List.mem_drop_iff_getElem.mp hp
        have hr := hsuf_reach (j₀.1 + 1 + d) (verts.length - 1) (by omega)
          (Nat.sub_lt (List.length_pos_iff.mpr hverts_ne) zero_lt_one) (by omega)
        rwa [show (⟨(verts[j₀.1 + 1 + d]'(by omega)).1, _⟩ : (Q : Set V₀)) = y from
            Subtype.ext (by dsimp only; rw [hp_eq, hpy]),
          show (⟨(verts[verts.length - 1]'(by omega)).1, _⟩ : (Q : Set V₀)) = ⟨x, hxQ⟩ from
            Subtype.ext (by dsimp only; rw [← List.getLast_eq_getElem hverts_ne]; exact hverts_lt)]
          at hr
      exact (hreach_x a).trans (hreach_x b).symm
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨x, hxQ⟩⟩
  -- For any `Z'` with `Q ⊆ Z' ⊆ Z`, bound `coverDist Z' z x` by grouping `suf` by its segment
  -- index.
  let i₀ : ℕ := (verts[j₀.1 + 1]'hj₀_not_last).2.1
  have hdist_suf : ∀ (Z' : Finset V₀), Q ⊆ Z' → Z' ⊆ Z → ∀ z ∈ Q,
      coverDist G₀ R k Z' z x ≤ (M - t) + Emax := by
    intro Z' hQZ' hZ'Z z hzQ
    -- For each index `i` with `i₀ ≤ i < L.length`, collect vertices of `suf` with index `i`.
    let segVerts : Fin L.length → Finset V₀ := fun i ↦
      ((suf.filter fun p ↦ p.2 == i).map Prod.fst).toFinset
    -- Actually even cleaner: take the active index set `I_act := (suf.map Prod.snd).toFinset`.
    -- Every consecutive pair in `suf` with the same `i` is connected in `G₀'[segVerts i]`, so
    -- `segVerts i` is connected (because indices are monotone along `suf`, the vertices of `suf`
    -- with index `i` form a contiguous sub-list of `suf`!).
    let I_act : Finset (Fin L.length) := (suf.map Prod.snd).toFinset
    let S_suf : Finset (V × Finset V₀) := I_act.image fun i ↦ ((L[i.1]'i.2).1, segVerts i)
    have hseg_valid : ∀ i ∈ I_act, IsValidSubRegion G₀ R Z' ((L[i.1]'i.2).1, segVerts i) := by
      intro i hi
      obtain ⟨p₀, hp₀_suf, hp₀_i⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      have hne_seg : (segVerts i).Nonempty := by
        refine ⟨p₀.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₀, ?_, rfl⟩)⟩
        exact List.mem_filter.mpr ⟨hp₀_suf, by simp [hp₀_i]⟩
      have hsub_seg : segVerts i ⊆ R (L[i.1]'i.2).1 ∩ Z' := by
        intro v hv
        obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        obtain ⟨hp_suf, hp_eq⟩ := List.mem_filter.mp hp_f
        have hpi : p.2 = i := beq_iff_eq.mp hp_eq
        have hpv : p ∈ verts := List.mem_of_mem_drop hp_suf
        have hmem_L : p.1 ∈ (L[i.1]'i.2).2 := by simpa [hpi] using hverts_mem p hpv
        have hmem_R : p.1 ∈ R (L[i.1]'i.2).1 :=
          (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem i.2)).2.1 hmem_L)).1
        have hmem_Q : p.1 ∈ Q := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp_suf, rfl⟩)
        exact Finset.mem_inter.mpr ⟨hmem_R, hQZ' hmem_Q⟩
      have hconn_seg : ((activeHostGraph G₀ R).induce (segVerts i : Set V₀)).Connected := by
        have hpre : ((activeHostGraph G₀ R).induce (segVerts i : Set V₀)).Preconnected := by
          intro a b
          obtain ⟨pa, hpa_f, hpa_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp a.2)
          obtain ⟨pb, hpb_f, hpb_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp b.2)
          obtain ⟨hpa_suf, hpa_i⟩ := List.mem_filter.mp hpa_f
          obtain ⟨hpb_suf, hpb_i⟩ := List.mem_filter.mp hpb_f
          obtain ⟨da, hda, hpa_get⟩ := List.mem_drop_iff_getElem.mp hpa_suf
          obtain ⟨db, hdb, hpb_get⟩ := List.mem_drop_iff_getElem.mp hpb_suf
          have hstep_seg : ∀ (u1 u2 : ℕ) (hu1 : j₀.1 + 1 ≤ u1) (hu2 : u2 < verts.length)
              (hle : u1 ≤ u2) (hi1 : (verts[u1]'(by omega)).2 = i) (hi2 : (verts[u2]'hu2).2 = i),
              ((activeHostGraph G₀ R).induce (segVerts i : Set V₀)).Reachable
                ⟨(verts[u1]'(by omega)).1, List.mem_toFinset.mpr (List.mem_map.mpr
                  ⟨verts[u1]'(by omega), List.mem_filter.mpr
                    ⟨List.mem_drop_iff_getElem.mpr ⟨u1 - (j₀.1 + 1), by omega, by congr 1; omega⟩,
                      by simp [hi1]⟩, rfl⟩)⟩
                ⟨(verts[u2]'hu2).1, List.mem_toFinset.mpr (List.mem_map.mpr
                  ⟨verts[u2]'hu2, List.mem_filter.mpr
                    ⟨List.mem_drop_iff_getElem.mpr ⟨u2 - (j₀.1 + 1), by omega, by congr 1; omega⟩,
                      by simp [hi2]⟩, rfl⟩)⟩ := by
            intro u1 u2 hu1 hu2 hle hi1 hi2
            induction u2 with
            | zero => omega
            | succ u2 ih2 =>
              by_cases heq : u1 = u2 + 1
              · subst heq; exact SimpleGraph.Reachable.refl _
              · have hu2_i : (verts[u2]'(by omega)).2 = i := by
                  apply Fin.ext
                  have hle1 := hidx_mono u1 u2 (by omega) (by omega)
                  have hle2 := hidx_mono u2 (u2 + 1) hu2 (Nat.le_succ u2)
                  rw [hi1] at hle1; rw [hi2] at hle2; omega
                have hprev := ih2 (by omega) (by omega) hi1 hu2_i
                rcases (hverts_step u2 hu2).2 with heqv | ⟨_, hadjv⟩
                · rwa [show (⟨(verts[u2]'(by omega)).1, _⟩ : (segVerts i : Set V₀)) =
                      ⟨(verts[u2 + 1]'hu2).1, _⟩ from Subtype.ext heqv] at hprev
                · exact hprev.trans (SimpleGraph.Adj.reachable hadjv)
          have hia : (verts[j₀.1 + 1 + da]'(by omega)).2 = i := by
            rw [hpa_get]; exact beq_iff_eq.mp hpa_i
          have hib : (verts[j₀.1 + 1 + db]'(by omega)).2 = i := by
            rw [hpb_get]; exact beq_iff_eq.mp hpb_i
          rcases le_total da db with hle | hle
          · have hr := hstep_seg (j₀.1 + 1 + da) (j₀.1 + 1 + db) (by omega) (by omega)
              (by omega) hia hib
            rwa [show (⟨(verts[j₀.1 + 1 + da]'(by omega)).1, _⟩ : (segVerts i : Set V₀)) = a from
                Subtype.ext (by dsimp only; rw [hpa_get, hpa_eq]),
              show (⟨(verts[j₀.1 + 1 + db]'(by omega)).1, _⟩ : (segVerts i : Set V₀)) = b from
                Subtype.ext (by dsimp only; rw [hpb_get, hpb_eq])] at hr
          · have hr := hstep_seg (j₀.1 + 1 + db) (j₀.1 + 1 + da) (by omega) (by omega)
              (by omega) hib hia
            rw [show (⟨(verts[j₀.1 + 1 + db]'(by omega)).1, _⟩ : (segVerts i : Set V₀)) = b from
                Subtype.ext (by dsimp only; rw [hpb_get, hpb_eq]),
              show (⟨(verts[j₀.1 + 1 + da]'(by omega)).1, _⟩ : (segVerts i : Set V₀)) = a from
                Subtype.ext (by dsimp only; rw [hpa_get, hpa_eq])] at hr
            exact hr.symm
        exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨hne_seg.choose, hne_seg.choose_spec⟩⟩
      exact ⟨hne_seg, hsub_seg, hconn_seg⟩
    have hS_valid : ∀ c ∈ S_suf, IsValidSubRegion G₀ R Z' c := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact hseg_valid i hi
    -- Every vertex of `suf` reaches `x` in `coverGraph G₀ R Z' S_suf`.
    have hreach_suf : ∀ (a : ℕ) (ha1 : j₀.1 + 1 ≤ a) (ha2 : a < verts.length),
        (coverGraph G₀ R Z' S_suf).Reachable (verts[a]'ha2).1 x := by
      intro a ha1 ha2
      have hdesc : ∀ (d : ℕ) (hd : a + d < verts.length),
          (coverGraph G₀ R Z' S_suf).Reachable (verts[a]'ha2).1 (verts[a + d]'hd).1 := by
        intro d
        induction d with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ d ihd =>
          intro hd
          have hprev := ihd (by omega)
          rcases (hverts_step (a + d) hd).2 with heqv | ⟨hi_eq, hadjv⟩
          · have heqv' : (verts[a + d]'(by omega)).1 = (verts[a + (d + 1)]'hd).1 := heqv
            rwa [← heqv']
          · let i := (verts[a + d]'(by omega)).2
            have hi_act : i ∈ I_act := List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨verts[a + d]'(by omega),
                List.mem_drop_iff_getElem.mpr ⟨a + d - (j₀.1 + 1), by omega, by congr 1; omega⟩,
                rfl⟩)
            have h1 : (verts[a + d]'(by omega)).1 ∈ segVerts i :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨verts[a + d]'(by omega),
                List.mem_filter.mpr ⟨List.mem_drop_iff_getElem.mpr
                  ⟨a + d - (j₀.1 + 1), by omega, by congr 1; omega⟩, by simp [i]⟩, rfl⟩)
            have h2 : (verts[a + d + 1]'hd).1 ∈ segVerts i :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨verts[a + d + 1]'hd,
                List.mem_filter.mpr ⟨List.mem_drop_iff_getElem.mpr
                  ⟨a + d + 1 - (j₀.1 + 1), by omega, by congr 1; omega⟩,
                  by simp [i, hi_eq]⟩, rfl⟩)
            exact hprev.trans (coverGraph_reachable_in_subregion
              (Finset.mem_image_of_mem _ hi_act) (hseg_valid i hi_act) h1 h2)
      have hlast_eq : (verts[a + (verts.length - 1 - a)]'(by omega)).1 = x := by
        have : a + (verts.length - 1 - a) = verts.length - 1 := by omega
        simp only [this]
        rw [← List.getLast_eq_getElem hverts_ne]; exact hverts_lt
      simpa only [hlast_eq] using hdesc (verts.length - 1 - a) (by omega)
    obtain ⟨pz, hpz_suf, hpz_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hzQ)
    obtain ⟨dz, hdz, hpz_get⟩ := List.mem_drop_iff_getElem.mp hpz_suf
    have hz_reach : (coverGraph G₀ R Z' S_suf).Reachable z x := by
      rw [← hpz_eq, ← hpz_get]
      exact hreach_suf (j₀.1 + 1 + dz) (by omega) (by omega)
    -- Bound `coverCost k S_suf ≤ (M - t) + Emax`.
    have hcost_S_suf : coverCost k S_suf ≤ ∑ i ∈ I_act, k (L[i.1]'i.2).1 := by
      unfold coverCost
      exact Finset.sum_image_le_of_nonneg (fun _ _ ↦ Nat.zero_le _)
    have hI_act_sub : I_act ⊆ Finset.univ.filter fun i : Fin L.length ↦ i₀ ≤ i.1 := by
      intro i hi
      obtain ⟨p, hp_suf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨d, hd, hp_get⟩ := List.mem_drop_iff_getElem.mp hp_suf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hp_get]
      exact hidx_mono (j₀.1 + 1) (j₀.1 + 1 + d) (by omega) (by omega)
    have hsum_drop : ∑ i ∈ I_act, k (L[i.1]'i.2).1 ≤ ∑ c ∈ (L.drop i₀).toFinset, k c.1 := by
      have hinj : ∀ a ∈ I_act, ∀ b ∈ I_act, L[a.1]'a.2 = L[b.1]'b.2 → a = b := by
        intro a _ b _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
      have hmap : I_act.image (fun i : Fin L.length ↦ L[i.1]'i.2) ⊆ (L.drop i₀).toFinset := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        have hi_ge : i₀ ≤ i.1 := (Finset.mem_filter.mp (hI_act_sub hi)).2
        rw [List.mem_toFinset]
        exact List.mem_drop_iff_getElem.mpr ⟨i.1 - i₀, by omega, by congr 1; omega⟩
      calc ∑ i ∈ I_act, k (L[i.1]'i.2).1
          = ∑ c ∈ I_act.image (fun i : Fin L.length ↦ L[i.1]'i.2), k c.1 :=
            (Finset.sum_image (f := fun c : V × Finset V₀ ↦ k c.1)
              (fun a ha b hb h ↦ hinj a ha b hb h)).symm
        _ ≤ ∑ c ∈ (L.drop i₀).toFinset, k c.1 := Finset.sum_le_sum_of_subset hmap
    -- Combine prefix at `verts[j₀ + 1]` (index `i₀`, distance `≥ t`) and suffix `L.drop i₀`!
    have hpre_i0 : t ≤ ∑ c ∈ (L.take (i₀ + 1)).toFinset, k c.1 := by
      have ht1 := hall_ge_t (j₀.1 + 1) hj₀_not_last (by omega)
      have hp1 := hpref_dist (verts[j₀.1 + 1]'hj₀_not_last) (List.getElem_mem hj₀_not_last)
      exact ht1.trans hp1
    have hsplit_sum :
        (∑ c ∈ (L.take (i₀ + 1)).toFinset, k c.1) + (∑ c ∈ (L.drop i₀).toFinset, k c.1) =
          (∑ c ∈ L.toFinset, k c.1) + k (L[i₀]'(verts[j₀.1 + 1]'hj₀_not_last).2.2).1 := by
      have hi₀_lt : i₀ < L.length := (verts[j₀.1 + 1]'hj₀_not_last).2.2
      have hunion : (L.take (i₀ + 1)).toFinset ∪ (L.drop i₀).toFinset = L.toFinset := by
        ext c
        simp only [Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro (h | h)
          · exact List.mem_of_mem_take h
          · exact List.mem_of_mem_drop h
        · intro hc
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
          by_cases hmi : m < i₀ + 1
          · exact Or.inl (List.mem_take_iff_getElem.mpr ⟨m, by omega, rfl⟩)
          · exact Or.inr (List.mem_drop_iff_getElem.mpr ⟨m - i₀, by omega, by congr 1; omega⟩)
      have hinter : (L.take (i₀ + 1)).toFinset ∩ (L.drop i₀).toFinset = {L[i₀]'hi₀_lt} := by
        ext c
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨m1, hm1, rfl⟩ := List.mem_take_iff_getElem.mp h1
          obtain ⟨m2, hm2, heq⟩ := List.mem_drop_iff_getElem.mp h2
          have hidx : i₀ + m2 = m1 := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
          have : m1 = i₀ := by omega
          subst this; rfl
        · rintro rfl
          exact ⟨List.mem_take_iff_getElem.mpr ⟨i₀, by omega, rfl⟩,
            List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩⟩
      rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_singleton]
    have hEmax : k (L[i₀]'(verts[j₀.1 + 1]'hj₀_not_last).2.2).1 ≤ Emax := hk _
    have hle_tot := (coverDist_le_of_cover hS_valid hz_reach).trans (hcost_S_suf.trans hsum_drop)
    change ∑ c ∈ L.toFinset, k c.1 ≤ coverDist G₀ R k Z r x at hL_cost
    omega
  -- Adjacency across the cut `(j₀, j₀ + 1)`
  have hcut_adj : (activeHostGraph G₀ R).Adj (verts[j₀.1]'j₀.2).1
      (verts[j₀.1 + 1]'hj₀_not_last).1 := by
    rcases (hverts_step j₀.1 hj₀_not_last).2 with heq | ⟨_, hadj⟩
    · exfalso
      have hge := hall_ge_t (j₀.1 + 1) hj₀_not_last (by omega)
      rw [← heq] at hge; omega
    · exact hadj
  have hu_Z : (verts[j₀.1]'j₀.2).1 ∈ Z :=
    (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem (verts[j₀.1]'j₀.2).2.2)).2.1
      (hverts_mem _ (List.getElem_mem j₀.2)))).2
  have hw_Q : (verts[j₀.1 + 1]'hj₀_not_last).1 ∈ Q :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨verts[j₀.1 + 1]'hj₀_not_last,
      List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩, rfl⟩)
  refine ⟨Q, hxQ, hQ_sub_Z, hQ_conn, ?_, hdist_suf,
    (verts[j₀.1]'j₀.2).1, hu_Z, hj₀_lt_t, (verts[j₀.1 + 1]'hj₀_not_last).1, hw_Q, hcut_adj⟩
  intro z hzQ
  obtain ⟨p, hp_suf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzQ)
  obtain ⟨d, hd, hp_get⟩ := List.mem_drop_iff_getElem.mp hp_suf
  rw [← hp_get]
  exact ⟨hall_ge_t (j₀.1 + 1 + d) (by omega) (by omega),
    hdist_le_end _ (List.getElem_mem (by omega))⟩

/-- Every `coverDist`-ball inside a connected subset `Z` induces a connected subgraph of
`activeHostGraph G₀ R`. -/
theorem connected_coverBall {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z : Finset V₀} (hZ : ((activeHostGraph G₀ R).induce (Z : Set V₀)).Connected)
    {r : V₀} (hr : r ∈ Z) (rad : ℕ) :
    ((activeHostGraph G₀ R).induce (coverBall G₀ R k Z r rad : Set V₀)).Connected := by
  have hrB : r ∈ coverBall G₀ R k Z r rad :=
    mem_coverBall_iff.mpr ⟨hr, by rw [coverDist_self]; exact Nat.zero_le _⟩
  have hreach_r : ∀ y : (coverBall G₀ R k Z r rad : Set V₀),
      ((activeHostGraph G₀ R).induce (coverBall G₀ R k Z r rad : Set V₀)).Reachable
        ⟨r, hrB⟩ y := by
    intro ⟨y, hyB⟩
    obtain ⟨hyZ, hy_le⟩ := mem_coverBall_iff.mp hyB
    by_cases hry : r = y
    · subst hry; exact SimpleGraph.Reachable.refl _
    · obtain ⟨S, hSv, hSr, hSc⟩ := exists_opt_cover (k :=
      k) hr hyZ (hZ.preconnected ⟨r, hr⟩ ⟨y, hyZ⟩)
      obtain ⟨w⟩ := hSr
      have hstay : ∀ z ∈ w.support, z ∈ coverBall G₀ R k Z r rad := by
        intro z hz
        have hrz : (coverGraph G₀ R Z S).Reachable r z := ⟨w.takeUntil z hz⟩
        have hzZ : z ∈ Z := by
          cases w with
          | nil => simpa using (List.mem_singleton.mp hz) ▸ hr
          | @cons a b c hab p =>
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hab.2.1
            · -- Every vertex on a nonempty walk in `coverGraph` lies in `Z`.
              have hallZ : ∀ {u v : V₀} (q : (coverGraph G₀ R Z S).Walk u v),
                  u ∈ Z → ∀ x ∈ q.support, x ∈ Z := by
                intro u v q
                induction q with
                | nil =>
                  rename_i u
                  intro hu x hx
                  have hxu : x = u := List.mem_singleton.mp (by simpa using hx)
                  rwa [hxu]
                | @cons u₁ u₂ u₃ hq q' ih =>
                  intro hu₁ x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hu₁
                  · exact ih hq.2.2.1 x hx'
              exact hallZ p hab.2.2.1 z hz'
        exact mem_coverBall_iff.mpr ⟨hzZ, (coverDist_le_of_cover hSv hrz).trans (hSc ▸ hy_le)⟩
      let f : (coverGraph G₀ R Z S).induce (coverBall G₀ R k Z r rad : Set V₀) →g
          (activeHostGraph G₀ R).induce (coverBall G₀ R k Z r rad : Set V₀) :=
        { toFun := id, map_rel' := fun h ↦ h.1 }
      exact ⟨(w.induce (coverBall G₀ R k Z r rad : Set V₀) hstay).map f⟩
  have hpre : ((activeHostGraph G₀ R).induce (coverBall G₀ R k Z r rad : Set V₀)).Preconnected :=
    fun a b ↦ (hreach_r a).symm.trans (hreach_r b)
  exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨r, hrB⟩⟩

/-- Enlarging the ambient subset `Z₁ ⊆ Z₂` can only decrease `coverDist`. -/
theorem coverDist_mono_subset {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₁ Z₂ : Finset V₀} (hZ : Z₁ ⊆ Z₂) {x y : V₀} (hx : x ∈ Z₁) (hy : y ∈ Z₁)
    (hreach : ((activeHostGraph G₀ R).induce (Z₁ : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    coverDist G₀ R k Z₂ x y ≤ coverDist G₀ R k Z₁ x y := by
  obtain ⟨S, hSv, hSr, hSc⟩ := exists_opt_cover (k := k) hx hy hreach
  have hvalid₂ : ∀ c ∈ S, IsValidSubRegion G₀ R Z₂ c := fun c hc ↦
    let ⟨h1, h2, h3⟩ := hSv c hc
    ⟨h1, fun q hq ↦ Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (h2 hq)).1, hZ (Finset.mem_inter.mp (h2 hq)).2⟩, h3⟩
  have hreach₂ : (coverGraph G₀ R Z₂ S).Reachable x y :=
    hSr.mono (show coverGraph G₀ R Z₁ S ≤ coverGraph G₀ R Z₂ S from
      fun _ _ ⟨ha, hx₁, hy₁, c, hc, hxc, hyc⟩ ↦ ⟨ha, hZ hx₁, hZ hy₁, c, hc, hxc, hyc⟩)
  exact (coverDist_le_of_cover hvalid₂ hreach₂).trans hSc.le

/-- Ball-padding restriction: if the `rad`-ball around `x₀` in `Z₂` is contained in `Z₁ ⊆ Z₂`,
then `coverDist` from `x₀` inside `Z₁` agrees with (is `≤`) `rad` on the entire ball. -/
theorem coverDist_le_of_ball_subset {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₁ Z₂ : Finset V₀} (_hZ₁₂ : Z₁ ⊆ Z₂)
    (hZ₂ : ((activeHostGraph G₀ R).induce (Z₂ : Set V₀)).Connected)
    {x₀ y : V₀} (hx₀ : x₀ ∈ Z₂) {rad : ℕ}
    (hball : coverBall G₀ R k Z₂ x₀ rad ⊆ Z₁) (hy : y ∈ coverBall G₀ R k Z₂ x₀ rad) :
    coverDist G₀ R k Z₁ x₀ y ≤ rad := by
  classical
  obtain ⟨hyZ₂, hy_le⟩ := mem_coverBall_iff.mp hy
  by_cases heq : x₀ = y
  · subst heq; rw [coverDist_self]; exact Nat.zero_le _
  · obtain ⟨L, hL_ne, _, hL_valid, hx_hd, hy_lt, hL_inter, hL_cost⟩ :=
      exists_opt_subregion_chain (k := k) hx₀ hyZ₂ heq (hZ₂.preconnected ⟨x₀, hx₀⟩ ⟨y, hyZ₂⟩)
    -- Every vertex in every subregion `L[i].2` is reachable from `x₀` using `L.toFinset`, so lies
    -- in `coverBall Z₂ x₀ rad ⊆ Z₁`!
    have hL_reach : ∀ (i : ℕ) (hi : i < L.length), ∀ q ∈ (L[i]'hi).2,
        (coverGraph G₀ R Z₂ L.toFinset).Reachable x₀ q := by
      intro i
      induction i with
      | zero =>
        intro hi q hq
        have hc0 : L[0]'hi ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
        have hx0 : x₀ ∈ (L[0]'hi).2 := by
          have : L[0]'hi = L.head hL_ne := by simp [List.head_eq_getElem_zero]
          rwa [this]
        exact coverGraph_reachable_in_subregion hc0 (hL_valid _ (List.getElem_mem hi)) hx0 hq
      | succ i ih =>
        intro hi q hq
        obtain ⟨m, hm⟩ := hL_inter i hi
        have hrm := ih (by omega) m (Finset.mem_inter.mp hm).1
        have hci : L[i + 1]'hi ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
        exact hrm.trans (coverGraph_reachable_in_subregion hci
          (hL_valid _ (List.getElem_mem hi)) (Finset.mem_inter.mp hm).2 hq)
    have hL_valid₁ : ∀ c ∈ L.toFinset, IsValidSubRegion G₀ R Z₁ c := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
      have hv2 := hL_valid _ (List.getElem_mem hi)
      refine ⟨hv2.1, fun q hq ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hv2.2.1 hq)).1, ?_⟩,
        hv2.2.2⟩
      apply hball
      refine mem_coverBall_iff.mpr ⟨(Finset.mem_inter.mp (hv2.2.1 hq)).2, ?_⟩
      exact (coverDist_le_of_cover (fun d hd ↦ hL_valid d (List.mem_toFinset.mp hd))
        (hL_reach i hi q hq)).trans (hL_cost.trans hy_le)
    have hreach₁ : (coverGraph G₀ R Z₁ L.toFinset).Reachable x₀ y := by
      have hr2 := hL_reach (L.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr hL_ne) zero_lt_one)
        y (by rwa [← List.getLast_eq_getElem hL_ne])
      exact hr2.mono (show coverGraph G₀ R Z₂ L.toFinset ≤ coverGraph G₀ R Z₁ L.toFinset from
        fun _ _ ⟨ha, _, _, c, hc, hac, hbc⟩ ↦
          ⟨ha, (Finset.mem_inter.mp ((hL_valid₁ c hc).2.1 hac)).2,
            (Finset.mem_inter.mp ((hL_valid₁ c hc).2.1 hbc)).2, c, hc, hac, hbc⟩)
    exact (coverDist_le_of_cover hL_valid₁ hreach₁).trans (hL_cost.trans hy_le)

/-- For a connected region intersection graph `G` on nonempty `V`, the union of all regions
`Z₀ = Finset.univ.biUnion R` induces a connected subgraph of `activeHostGraph G₀ R`. -/
theorem connected_biUnion_univ_activeHostGraph [Fintype V] {G : SimpleGraph V}
    {G₀ : SimpleGraph V₀} {R : V → Finset V₀} (hR : IsRegionIntersectionGraph G G₀ R)
    (hConn : G.Connected) :
    ((activeHostGraph G₀ R).induce
      (((Finset.univ : Finset V).biUnion R : Finset V₀) : Set V₀)).Connected := by
  classical
  let Z₀ : Finset V₀ := Finset.univ.biUnion R
  have hu₀ : Nonempty V := hConn.nonempty
  let u₀ : V := Classical.arbitrary V
  obtain ⟨x₀, hx₀⟩ := hR.1 u₀
  have hx₀Z : x₀ ∈ Z₀ := Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ _, hx₀⟩
  have hR_act : IsRegionIntersectionGraph G (activeHostGraph G₀ R) R := by
    refine ⟨hR.1, fun u ↦ ?_, hR.2.2⟩
    have hpre : ((activeHostGraph G₀ R).induce (R u : Set V₀)).Preconnected := fun a b ↦ by
      obtain ⟨w⟩ := (hR.2.1 u).preconnected a b
      let f : G₀.induce (R u : Set V₀) →g (activeHostGraph G₀ R).induce (R u : Set V₀) :=
        { toFun := id, map_rel' := fun {p q} hpq ↦ ⟨hpq, u, p.2, q.2⟩ }
      exact ⟨w.map f⟩
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨(hR.1 u).choose, (hR.1 u).choose_spec⟩⟩
  have hpre : ((activeHostGraph G₀ R).induce (Z₀ : Set V₀)).Preconnected := by
    intro a b
    obtain ⟨ua, -, hua⟩ := Finset.mem_biUnion.mp a.2
    obtain ⟨ub, -, hub⟩ := Finset.mem_biUnion.mp b.2
    obtain ⟨p⟩ := hConn.preconnected ua ub
    have hp_conn := hR_act.connected_biUnion_support p
    have ha_p : a.1 ∈ p.support.toFinset.biUnion R :=
      Finset.mem_biUnion.mpr ⟨ua, List.mem_toFinset.mpr p.start_mem_support, hua⟩
    have hb_p : b.1 ∈ p.support.toFinset.biUnion R :=
      Finset.mem_biUnion.mpr ⟨ub, List.mem_toFinset.mpr p.end_mem_support, hub⟩
    obtain ⟨w⟩ := hp_conn.preconnected ⟨a.1, ha_p⟩ ⟨b.1, hb_p⟩
    let f : (activeHostGraph G₀ R).induce ((p.support.toFinset.biUnion R : Finset V₀) : Set V₀) →g
        (activeHostGraph G₀ R).induce (Z₀ : Set V₀) :=
      { toFun := fun q ↦ ⟨q.1, by
          obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp q.2
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hqu⟩⟩
        map_rel' := fun h ↦ h }
    exact ⟨w.map f⟩
  exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨x₀, hx₀Z⟩⟩

/-- Upper bound: integer `coverDist` on `Z₀ = univ.biUnion R` is bounded by discretized
`vertexWeightDist` on `G`. -/
theorem coverDist_le_of_vertexWeightDist [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {G₀ : SimpleGraph V₀} {R : V → Finset V₀} (hR : IsRegionIntersectionGraph G G₀ R)
    (hConn : G.Connected) {s : V → ℝ} {k : V → ℕ} {η : ℝ} (hη : 0 < η)
    (hks : ∀ u, (k u : ℝ) * η ≤ s u) {u v : V} {x y : V₀} (hx : x ∈ R u) (hy : y ∈ R v)
    (hne : u ≠ v) :
    (coverDist G₀ R k (Finset.univ.biUnion R) x y : ℝ) * η ≤ G.vertexWeightDist s u v := by
  classical
  let Z₀ : Finset V₀ := Finset.univ.biUnion R
  obtain ⟨p, hp⟩ := G.exists_path_pathWeight_eq_vertexWeightDist s hne (hConn.preconnected u v)
  let S : Finset (V × Finset V₀) := p.1.support.toFinset.image fun w ↦ (w, R w)
  have hSv : ∀ c ∈ S, IsValidSubRegion G₀ R Z₀ c := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hR.1 w, fun z hz ↦ Finset.mem_inter.mpr
      ⟨hz, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hz⟩⟩, ?_⟩
    have hpre : ((activeHostGraph G₀ R).induce (R w : Set V₀)).Preconnected := fun a b ↦ by
      obtain ⟨q⟩ := (hR.2.1 w).preconnected a b
      let f : G₀.induce (R w : Set V₀) →g (activeHostGraph G₀ R).induce (R w : Set V₀) :=
        { toFun := id, map_rel' := fun {a' b'} hab ↦ ⟨hab, w, a'.2, b'.2⟩ }
      exact ⟨q.map f⟩
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨(hR.1 w).choose, (hR.1 w).choose_spec⟩⟩
  have hSr : (coverGraph G₀ R Z₀ S).Reachable x y := by
    have hwalk : ∀ {a b : V} (q : G.Walk a b) (hq : q.support.toFinset ⊆ p.1.support.toFinset)
        {xa xb : V₀} (hxa : xa ∈ R a) (hxb : xb ∈ R b),
        (coverGraph G₀ R Z₀ S).Reachable xa xb := by
      intro a b q
      induction q with
      | nil =>
        rename_i a
        intro hq xa xb hxa hxb
        have hmem : (a, R a) ∈ S := Finset.mem_image_of_mem _ (hq (by simp))
        exact coverGraph_reachable_in_subregion hmem (hSv _ hmem) hxa hxb
      | @cons a b d hadj q ih =>
        intro hq xa xd hxa hxd
        obtain ⟨m, hm⟩ := ((hR.2.2 a b).mp hadj).2
        have hma : m ∈ R a := (Finset.mem_inter.mp hm).1
        have hmb : m ∈ R b := (Finset.mem_inter.mp hm).2
        have hmem : (a, R a) ∈ S := Finset.mem_image_of_mem _ (hq (by simp))
        have h1 := coverGraph_reachable_in_subregion hmem (hSv _ hmem) hxa hma
        have hsub : q.support.toFinset ⊆ p.1.support.toFinset := fun w hw ↦
          hq (by rw [List.mem_toFinset] at hw ⊢; exact List.mem_cons_of_mem a hw)
        exact h1.trans (ih hsub hmb hxd)
    exact hwalk p.1 Subset.rfl hx hy
  have hcost_le : coverCost k S ≤ ∑ w ∈ p.1.support.toFinset, k w := by
    unfold coverCost
    exact Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
  have hnat : coverDist G₀ R k Z₀ x y ≤ ∑ w ∈ p.1.support.toFinset, k w :=
    (coverDist_le_of_cover hSv hSr).trans hcost_le
  calc (coverDist G₀ R k Z₀ x y : ℝ) * η
      ≤ ((∑ w ∈ p.1.support.toFinset, k w : ℕ) : ℝ) * η :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hη.le
    _ = ∑ w ∈ p.1.support.toFinset, (k w : ℝ) * η := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ w ∈ p.1.support.toFinset, s w := Finset.sum_le_sum fun w _ ↦ hks w
    _ = pathWeight s p := (pathWeight_def s p).symm
    _ = G.vertexWeightDist s u v := hp

/-- Lower bound: `G.vertexWeightDist s u v` is bounded by `coverDist * η + |V| * η + s u + s v`. -/
theorem vertexWeightDist_le_of_coverDist [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {G₀ : SimpleGraph V₀} {R : V → Finset V₀} (hR : IsRegionIntersectionGraph G G₀ R)
    (hConn : G.Connected) {s : V → ℝ} (hs : ∀ u, 0 ≤ s u) {k : V → ℕ} {η : ℝ} (hη : 0 < η)
    (hsk : ∀ u, s u ≤ ((k u : ℝ) + 1) * η)
    {u v : V} {x y : V₀} (hx : x ∈ R u) (hy : y ∈ R v) :
    G.vertexWeightDist s u v ≤
      (coverDist G₀ R k (Finset.univ.biUnion R) x y : ℝ) * η +
        (Fintype.card V : ℝ) * η + s u + s v := by
  classical
  let Z₀ : Finset V₀ := Finset.univ.biUnion R
  have hZ₀_conn := connected_biUnion_univ_activeHostGraph hR hConn
  by_cases huv : u = v
  · subst huv; rw [vertexWeightDist_self]
    have h1 : 0 ≤ (coverDist G₀ R k Z₀ x y : ℝ) * η := by positivity
    have h2 : 0 ≤ (Fintype.card V : ℝ) * η := by positivity
    linarith [hs u]
  by_cases hxy : x = y
  · subst hxy
    have hadj : G.Adj u v := (hR.2.2 u v).mpr ⟨huv, ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩⟩
    have hle := G.vertexWeightDist_le_of_adj hs hadj
    have h1 : 0 ≤ (coverDist G₀ R k Z₀ x x : ℝ) * η := by positivity
    have h2 : 0 ≤ (Fintype.card V : ℝ) * η := by positivity
    linarith
  · have hxZ : x ∈ Z₀ := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx⟩
    have hyZ : y ∈ Z₀ := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hy⟩
    obtain ⟨L, hL_ne, hL_nodup, hL_valid, hx_hd, hy_lt, hL_inter, hL_cost⟩ :=
      exists_opt_subregion_chain (k := k) hxZ hyZ hxy (hZ₀_conn.preconnected ⟨x, hxZ⟩ ⟨y, hyZ⟩)
    -- Build a walk in `G` from `u` to `v` visiting only `{u, v} ∪ L.map Prod.fst`!
    have hwalk_chain : ∀ (m : ℕ) (hm : m < L.length),
        ∃ w : G.Walk u (L[m]'hm).1,
          w.support.toFinset ⊆ insert u ((L.take (m + 1)).map Prod.fst).toFinset := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : L[0]'hm = L.head hL_ne := by simp [List.head_eq_getElem_zero]
        have hx0 : x ∈ R (L[0]'hm).1 :=
          (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem hm)).2.1 (h0 ▸ hx_hd))).1
        by_cases heq : u = (L[0]'hm).1
        · subst heq
          exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by simp at hz; simp [hz]⟩
        · have hadj : G.Adj u (L[0]'hm).1 :=
            (hR.2.2 _ _).mpr ⟨heq, ⟨x, Finset.mem_inter.mpr ⟨hx, hx0⟩⟩⟩
          refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_toFinset,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨L[0]'hm, List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩, rfl⟩))
      | succ m ih =>
        intro hm
        obtain ⟨w, hw⟩ := ih (by omega)
        obtain ⟨q, hq⟩ := hL_inter m hm
        have hq1 : q ∈ R (L[m]'(by omega)).1 :=
          (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem (by omega))).2.1
            (Finset.mem_inter.mp hq).1)).1
        have hq2 : q ∈ R (L[m + 1]'hm).1 :=
          (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem hm)).2.1
            (Finset.mem_inter.mp hq).2)).1
        have hsub_take : ((L.take (m + 1)).map Prod.fst).toFinset ⊆
            ((L.take (m + 2)).map Prod.fst).toFinset := by
          intro z hz
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
          obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hc
          exact List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨L[i]'(by omega), List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, rfl⟩)
        by_cases heq : (L[m]'(by omega)).1 = (L[m + 1]'hm).1
        · refine ⟨w.copy rfl heq, fun z hz ↦ ?_⟩
          rw [SimpleGraph.Walk.support_copy] at hz
          have hz' := hw hz
          rcases Finset.mem_insert.mp hz' with rfl | hmem
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hsub_take hmem)
        · have hadj : G.Adj (L[m]'(by omega)).1 (L[m + 1]'hm).1 :=
            (hR.2.2 _ _).mpr ⟨heq, ⟨q, Finset.mem_inter.mpr ⟨hq1, hq2⟩⟩⟩
          refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun z hz ↦ ?_⟩
          rw [List.mem_toFinset, SimpleGraph.Walk.mem_support_append_iff] at hz
          rcases hz with hz1 | hz2
          · rcases Finset.mem_insert.mp (hw (List.mem_toFinset.mpr hz1)) with rfl | hmem
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hsub_take hmem)
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz2
            rcases hz2 with rfl | rfl
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨L[m]'(by omega), List.mem_take_iff_getElem.mpr ⟨m, by omega, rfl⟩, rfl⟩))
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨L[m + 1]'hm, List.mem_take_iff_getElem.mpr ⟨m + 1, by omega, rfl⟩, rfl⟩))
    have hlast_idx : L.length - 1 < L.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hL_ne) zero_lt_one
    obtain ⟨w₁, hw₁⟩ := hwalk_chain (L.length - 1) hlast_idx
    have hy_last : y ∈ R (L[L.length - 1]'hlast_idx).1 :=
      (Finset.mem_inter.mp ((hL_valid _ (List.getElem_mem hlast_idx)).2.1
        (by rwa [← List.getLast_eq_getElem hL_ne]))).1
    have hw_uv : ∃ w : G.Walk u v,
        w.support.toFinset ⊆ insert v (insert u (L.toFinset.image Prod.fst)) := by
      have htake_eq : ((L.take (L.length - 1 + 1)).map Prod.fst).toFinset ⊆
          L.toFinset.image Prod.fst := by
        intro z hz
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.mpr (List.mem_of_mem_take hc))
      by_cases heq : (L[L.length - 1]'hlast_idx).1 = v
      · refine ⟨w₁.copy rfl heq, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hz
        rcases Finset.mem_insert.mp (hw₁ hz) with rfl | hmem
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htake_eq hmem))
      · have hadj : G.Adj (L[L.length - 1]'hlast_idx).1 v :=
          (hR.2.2 _ _).mpr ⟨heq, ⟨y, Finset.mem_inter.mpr ⟨hy_last, hy⟩⟩⟩
        refine ⟨w₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun z hz ↦ ?_⟩
        rw [List.mem_toFinset, SimpleGraph.Walk.mem_support_append_iff] at hz
        rcases hz with hz1 | hz2
        · rcases Finset.mem_insert.mp (hw₁ (List.mem_toFinset.mpr hz1)) with rfl | hmem
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htake_eq hmem))
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem Prod.fst
                (List.mem_toFinset.mpr (List.getElem_mem hlast_idx))))
          · exact Finset.mem_insert_self _ _
    obtain ⟨w, hw_sub⟩ := hw_uv
    let p : G.Path u v := ⟨w.bypass, w.bypass_isPath⟩
    have hp_sub : p.1.support.toFinset ⊆ insert v (insert u (L.toFinset.image Prod.fst)) :=
      fun z hz ↦ hw_sub (List.mem_toFinset.mpr
        (w.support_bypass_subset_support (List.mem_toFinset.mp hz)))
    let U_img : Finset V := L.toFinset.image Prod.fst
    have hsum_img : ∑ a ∈ U_img, s a ≤
        (∑ c ∈ L.toFinset, k c.1 : ℕ) * η + (Fintype.card V : ℝ) * η := by
      have h1 : ∑ a ∈ U_img, s a ≤ ∑ a ∈ U_img, ((k a : ℝ) + 1) * η :=
        Finset.sum_le_sum fun a _ ↦ hsk a
      have h2 : ∑ a ∈ U_img, (k a : ℝ) ≤ ∑ c ∈ L.toFinset, (k c.1 : ℝ) := by
        have hpick : ∀ a ∈ U_img, ∃ c ∈ L.toFinset, c.1 = a := fun a ha ↦ Finset.mem_image.mp ha
        choose f hf_mem hf_eq using hpick
        have hsub_f : U_img.attach.image (fun a ↦ f a.1 a.2) ⊆ L.toFinset := by
          intro c hc
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
          exact hf_mem a.1 a.2
        have hinj_f : ∀ a ∈ U_img.attach, ∀ b ∈ U_img.attach,
            f a.1 a.2 = f b.1 b.2 → a = b := by
          intro a _ b _ heq
          apply Subtype.ext
          rw [← hf_eq a.1 a.2, ← hf_eq b.1 b.2, heq]
        calc ∑ a ∈ U_img, (k a : ℝ)
            = ∑ a ∈ U_img.attach, (k (f a.1 a.2).1 : ℝ) := by
              rw [← Finset.sum_attach U_img (fun a ↦ (k a : ℝ))]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [hf_eq a.1 a.2]
          _ = ∑ c ∈ U_img.attach.image (fun a ↦ f a.1 a.2), (k c.1 : ℝ) :=
              (Finset.sum_image (f := fun c : V × Finset V₀ ↦ (k c.1 : ℝ)) hinj_f).symm
          _ ≤ ∑ c ∈ L.toFinset, (k c.1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_f fun _ _ _ ↦ Nat.cast_nonneg _
      have hcard : (U_img.card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (Finset.card_le_univ U_img).trans_eq Finset.card_univ
      have hexp : ∑ a ∈ U_img, ((k a : ℝ) + 1) * η =
          (∑ a ∈ U_img, (k a : ℝ)) * η + (U_img.card : ℝ) * η := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul]
      rw [Nat.cast_sum]
      nlinarith
    have hsum_ins : ∑ a ∈ insert v (insert u U_img), s a ≤ (∑ a ∈ U_img, s a) + s u + s v := by
      have h1 : ∑ a ∈ insert v (insert u U_img), s a ≤ s v + ∑ a ∈ insert u U_img, s a := by
        by_cases hv : v ∈ insert u U_img
        · rw [Finset.insert_eq_of_mem hv]; linarith [hs v]
        · rw [Finset.sum_insert hv]
      have h2 : ∑ a ∈ insert u U_img, s a ≤ s u + ∑ a ∈ U_img, s a := by
        by_cases hu : u ∈ U_img
        · rw [Finset.insert_eq_of_mem hu]; linarith [hs u]
        · rw [Finset.sum_insert hu]
      linarith
    have hdist_le : G.vertexWeightDist s u v ≤ ∑ a ∈ insert v (insert u U_img), s a := by
      calc G.vertexWeightDist s u v ≤ pathWeight s p := G.vertexWeightDist_le_pathWeight hs p
        _ = ∑ a ∈ p.1.support.toFinset, s a := pathWeight_def s p
        _ ≤ ∑ a ∈ insert v (insert u U_img), s a :=
            Finset.sum_le_sum_of_subset_of_nonneg hp_sub fun _ _ _ ↦ hs _
    have hL_cost' : ∑ c ∈ L.toFinset, k c.1 ≤ coverDist G₀ R k Z₀ x y := by
      unfold coverCost at hL_cost
      convert hL_cost
    have hL_real : ((∑ c ∈ L.toFinset, k c.1 : ℕ) : ℝ) * η ≤
        (coverDist G₀ R k Z₀ x y : ℝ) * η :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL_cost') hη.le
    linarith

end SubregionCoverMetric

end Papers.arxiv_2403_04905

end
