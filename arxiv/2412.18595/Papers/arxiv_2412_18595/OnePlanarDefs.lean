module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.OnePlanarDrawing

/-!
# Crossings, Skeletons, Planar Decompositions, and IC/NIC-Planar Graphs

This module formalizes crossed and uncrossed edges, crossing pairs and points, skeletons `sk(G)`,
planar decompositions, and IC-planar / NIC-planar subclasses for `arXiv:2412.18595v1` (*The basis
number of 1-planar graphs*, Section 4) under standard Lean axioms:

* **Crossings and crossing points**: `crossingPairs`, `Crossing`, `IsCrossedEdge`,
  `IsUncrossedEdge`, `crossingPoint`, `crossingPoint_injective`, `crossingPoint_ne_vertex`,
  `IsOnePlaneDrawing.crossingCount_eq_pairCrossingCount`, `crossingEndpoints`, and
  `ncard_crossingEndpoints_eq_four`.
* **Skeletons and planar decomposition**: `skeleton`, `IsOnePlaneDrawing.isPlanarDrawing_skeleton`,
  `IsOnePlaneDrawing.ncard_edgeSet_eq_skeleton_add_two_mul`, and
  `IsOnePlaneDrawing.exists_planar_decomposition`.
* **IC-planar and NIC-planar graphs**: `IsICPlaneDrawing`, `IsICPlanar`, `IsNICPlaneDrawing`,
  `IsNICPlanar`, and the strict hierarchy `IsTopologicallyPlanar → IsICPlanar → IsNICPlanar →
  IsOnePlanar`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4 L680,
Section 4.1 L703–710, Section 4.3.3 L1619–1620).
-/

@[expose] public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 2. Crossed Edges, Crossing Pairs, Skeleton `sk(G)`, and IC/NIC-Planar Subclasses -/

section CrossingsAndSkeleton

variable {V : Type*}

/-- Set of unordered crossing edge-pairs `{e, f}` in a drawing `(ν, γ)` of `G`. -/
def crossingPairs (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Set (Sym2 (Sym2 V)) :=
  {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p}

/-- Definitional expansion of `crossingPairs`. -/
theorem crossingPairs_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    crossingPairs G ν γ = {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} := rfl

@[simp, grind =]
theorem mem_crossingPairs_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {p : Sym2 (Sym2 V)} :
    p ∈ crossingPairs G ν γ ↔ G.EdgePairCrosses ν γ p := Iff.rfl

/-- Type of crossings (crossing edge-pairs) of `(G, ν, γ)`. -/
abbrev Crossing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type _ :=
  {p : Sym2 (Sym2 V) // G.EdgePairCrosses ν γ p}

/-- An edge `e : Sym2 V` is **crossed** in `(G, ν, γ)` if it belongs to a crossing pair. -/
def IsCrossedEdge (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : Prop :=
  ∃ e' : Sym2 V, G.EdgePairCrosses ν γ s(e, e')

/-- Definitional expansion of `IsCrossedEdge`. -/
theorem isCrossedEdge_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    IsCrossedEdge G ν γ e = ∃ e' : Sym2 V, G.EdgePairCrosses ν γ s(e, e') := rfl

@[simp, grind =]
theorem isCrossedEdge_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {e : Sym2 V} :
    IsCrossedEdge G ν γ e ↔ ∃ e' : Sym2 V, G.EdgePairCrosses ν γ s(e, e') := Iff.rfl

/-- An edge `e : Sym2 V` is **uncrossed** in `(G, ν, γ)` if `e ∈ G.edgeSet` and `e` is not
crossed. -/
def IsUncrossedEdge (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ IsCrossedEdge G ν γ e

/-- Definitional expansion of `IsUncrossedEdge`. -/
theorem isUncrossedEdge_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    IsUncrossedEdge G ν γ e = (e ∈ G.edgeSet ∧ ¬ IsCrossedEdge G ν γ e) := rfl

@[simp, grind =]
theorem isUncrossedEdge_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {e : Sym2 V} :
    IsUncrossedEdge G ν γ e ↔ e ∈ G.edgeSet ∧ ¬ IsCrossedEdge G ν γ e := Iff.rfl

/-- Every crossed edge belongs to `G.edgeSet`. -/
theorem IsCrossedEdge.mem_edgeSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {e : Sym2 V}
    (hc : IsCrossedEdge G ν γ e) : e ∈ G.edgeSet := by
  obtain ⟨e', u, v, u', v', h, h', hp, -, -⟩ := hc
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h'

/-- In a 1-plane drawing, each crossed edge has a unique crossing partner edge and a unique
interior crossing point in `ℂ`. -/
theorem IsOnePlaneDrawing.existsUnique_partner_and_point {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {e : Sym2 V} (hc : IsCrossedEdge G ν γ e) :
    ∃! q : Sym2 V × ℂ, G.EdgePairCrosses ν γ s(e, q.1) ∧
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
        e = s(u, v) → q.1 = s(u', v') →
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) := by
  have he : e ∈ G.edgeSet := hc.mem_edgeSet
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  obtain ⟨e', hc'⟩ := hc
  have hc_orig : G.EdgePairCrosses ν γ s(s(u, v), e') := hc'
  obtain ⟨a, b, c, d, hab, hcd, hp, hne, z, hz⟩ := hc'
  have hz_uv : ∃ (u' v' : V) (h' : G.Adj u' v'),
      e' = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
        z ∈ (γ huv '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) := by
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨c, d, hcd, h2, fun hEq ↦ hne (h1.symm.trans hEq), ?_⟩
      rwa [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv hab h1]
    · refine ⟨a, b, hab, h2, fun hEq ↦ hne (h1.symm.trans hEq).symm, ?_⟩
      rw [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv hcd h1, inter_comm]
      exact hz
  obtain ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩ := hz_uv
  refine ⟨(s(u₁, v₁), z), ⟨hc_orig, fun a₁ b₁ c₁ d₁ h_ab h_cd he₁ he₂ ↦ ?_⟩, ?_⟩
  · change z ∈ (γ h_ab '' Ioo (0 : I) 1) ∩ (γ h_cd '' Ioo (0 : I) 1)
    rwa [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv h_ab he₁,
      ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₁ h_cd he₂]
  · rintro ⟨e₂, z₂⟩ ⟨hc₂, hmem₂⟩
    have he₂_mem : e₂ ∈ G.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(u, v), Sym2.eq_swap ▸ hc₂⟩
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have h₂ : G.Adj u₂ v₂ := he₂_mem
    have hne₂ : s(u, v) ≠ s(u₂, v₂) :=
      ((hD.isGoodDrawing.edgePairCrosses_mk_iff huv h₂).mp hc₂).1
    exact hD.subsingleton_crossingIncidences huv (x := (s(u₂, v₂), z₂)) (y := (s(u₁, v₁), z))
      ⟨u₂, v₂, h₂, rfl, hne₂, hmem₂ huv h₂ rfl rfl⟩
      ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩

/-- In a 1-plane drawing, every crossing pair `p` meets at a unique interior point `z ∈ ℂ`. -/
theorem IsOnePlaneDrawing.existsUnique_crossingPoint {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {p : Sym2 (Sym2 V)} (hp : G.EdgePairCrosses ν γ p) :
    ∃! z : ℂ, ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      p = s(s(u, v), s(u', v')) →
      z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) := by
  obtain ⟨u, v, u', v', h, h', rfl, hne, z₀, hz₀⟩ := hp
  refine ⟨z₀, fun a b c d hab hcd heq ↦ ?_, fun z₁ hz₁ ↦ ?_⟩
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h hab h1,
        ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h' hcd h2]
    · rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h hcd h1,
        ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h' hab h2, inter_comm]
      exact hz₀
  · have hEq := hD.subsingleton_crossingIncidences h (x := (s(u', v'), z₁)) (y := (s(u', v'), z₀))
      ⟨u', v', h', rfl, hne, hz₁ h h' rfl⟩
      ⟨u', v', h', rfl, hne, hz₀⟩
    exact congrArg Prod.snd hEq

/-- The unique interior crossing point in `ℂ` of a crossing `x : Crossing G ν γ`. -/
noncomputable def crossingPoint {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) : ℂ :=
  (hD.existsUnique_crossingPoint x.2).choose

/-- Defining membership property of `crossingPoint`. -/
theorem crossingPoint_mem_inter {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v')
    (hx : x.1 = s(s(u, v), s(u', v'))) :
    crossingPoint hD x ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) :=
  (hD.existsUnique_crossingPoint x.2).choose_spec.1 h h' hx

/-- Distinct crossings in a 1-plane drawing occur at distinct points in `ℂ`. -/
theorem crossingPoint_injective {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    Injective (crossingPoint hD) := by
  intro x₁ x₂ hEq
  obtain ⟨u₁, v₁, u₁', v₁', h₁, h₁', hx₁, hne₁, -⟩ := x₁.2
  obtain ⟨u₂, v₂, u₂', v₂', h₂, h₂', hx₂, hne₂, -⟩ := x₂.2
  have hm₁ := crossingPoint_mem_inter hD x₁ h₁ h₁' hx₁
  have hm₂ := hEq ▸ crossingPoint_mem_inter hD x₂ h₂ h₂' hx₂
  apply Subtype.ext
  rw [hx₁, hx₂]
  by_cases he : s(u₁, v₁) = s(u₂, v₂)
  · have hm₂' : crossingPoint hD x₁ ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂' '' Ioo (0 : I) 1) :=
      ⟨hm₁.1, hm₂.2⟩
    have hp := hD.subsingleton_crossingIncidences h₁
      (x := (s(u₁', v₁'), crossingPoint hD x₁))
      (y := (s(u₂', v₂'), crossingPoint hD x₁))
      ⟨u₁', v₁', h₁', rfl, hne₁, hm₁⟩
      ⟨u₂', v₂', h₂', rfl, he ▸ hne₂, hm₂'⟩
    rw [he, (Prod.mk.inj hp).1]
  · by_cases he' : s(u₁, v₁) = s(u₂', v₂')
    · have hp := hD.subsingleton_crossingIncidences h₁
        (x := (s(u₁', v₁'), crossingPoint hD x₁))
        (y := (s(u₂, v₂), crossingPoint hD x₁))
        ⟨u₁', v₁', h₁', rfl, hne₁, hm₁⟩
        ⟨u₂, v₂, h₂, rfl, he' ▸ hne₂.symm, ⟨hm₁.1, hm₂.1⟩⟩
      rw [he', (Prod.mk.inj hp).1, Sym2.eq_swap]
    · exact (Set.eq_empty_iff_forall_notMem.mp
        (hD.isSimpleDrawing.2.2 h₁ h₂ h₂' he he' hne₂)
        (crossingPoint hD x₁) ⟨⟨hm₁.1, hm₂.1⟩, hm₂.2⟩).elim

/-- No crossing point coincides with any placed vertex `ν w`. -/
theorem crossingPoint_ne_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) (w : V) : crossingPoint hD x ≠ ν w := by
  obtain ⟨u, v, u', v', h, h', hx, -, -⟩ := x.2
  intro hEq
  exact hD.isGoodDrawing.vertex_notMem_image_Ioo h w
    (hEq ▸ (crossingPoint_mem_inter hD x h h' hx).1)

/-- In a 1-plane drawing, `crossingCount` equals `pairCrossingCount` (and
`(crossingPairs G ν γ).ncard`). -/
theorem IsOnePlaneDrawing.crossingCount_eq_pairCrossingCount {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    G.crossingCount ν γ = G.pairCrossingCount ν γ := by
  classical
  let S := {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  let f : Crossing G ν γ → S := fun x ↦
    ⟨(x.1, crossingPoint hD x), by
      obtain ⟨u, v, u', v', h, h', hx, hne, -⟩ := x.2
      exact ⟨u, v, u', v', h, h', hx, hne, crossingPoint_mem_inter hD x h h' hx⟩⟩
  have hf_bij : Bijective f := by
    refine ⟨fun x₁ x₂ hEq ↦ Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) hEq), ?_⟩
    rintro ⟨⟨p, z⟩, u, v, u', v', h, h', hp_eq, hne, hz⟩
    change p = s(s(u, v), s(u', v')) at hp_eq
    change z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) at hz
    let x : Crossing G ν γ := ⟨p, u, v, u', v', h, h', hp_eq, hne, z, hz⟩
    have hz_eq : crossingPoint hD x = z :=
      ((hD.existsUnique_crossingPoint x.2).choose_spec.2 z fun a b c d hab hcd heq ↦ by
        rcases Sym2.eq_iff.mp (hp_eq.symm.trans heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h hab h1,
            ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h' hcd h2]
        · rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h hcd h1,
            ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h' hab h2, inter_comm]
          exact hz).symm
    exact ⟨x, Subtype.ext (Prod.ext rfl hz_eq)⟩
  rw [crossingCount_def, pairCrossingCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

/-- The set of endpoints `{w : V | ∃ e ∈ p, w ∈ e}` of an edge pair `p : Sym2 (Sym2 V)`. -/
def crossingEndpoints (p : Sym2 (Sym2 V)) : Set V :=
  {w : V | ∃ e ∈ p, w ∈ e}

@[simp, grind =]
theorem mem_crossingEndpoints_iff {p : Sym2 (Sym2 V)} {w : V} :
    w ∈ crossingEndpoints p ↔ ∃ e ∈ p, w ∈ e := Iff.rfl

/-- Every crossing in a good drawing has `4` distinct endpoints. -/
theorem ncard_crossingEndpoints_eq_four {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {p : Sym2 (Sym2 V)} (hp : G.EdgePairCrosses ν γ p) :
    (crossingEndpoints p).ncard = 4 := by
  induction p using Sym2.ind with | _ e₁ e₂ =>
  have hset : crossingEndpoints s(e₁, e₂) = {w : V | w ∈ e₁ ∨ w ∈ e₂} := by
    ext w; simp [crossingEndpoints]
  rw [hset]
  exact hD.ncard_endpoints_of_edgePairCrosses hp

/-- The **skeleton** `sk(G)` of `(G, ν, γ)`: the spanning subgraph of `G` consisting of all
uncrossed edges. -/
def skeleton (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ IsCrossedEdge G ν γ s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp, grind =]
theorem skeleton_adj {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u v : V} :
    (skeleton G ν γ).Adj u v ↔ G.Adj u v ∧ ¬ IsCrossedEdge G ν γ s(u, v) := Iff.rfl

/-- `skeleton G ν γ` is a spanning subgraph of `G`. -/
theorem skeleton_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    skeleton G ν γ ≤ G := fun _ _ h ↦ h.1

@[simp]
theorem mem_edgeSet_skeleton_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {e : Sym2 V} :
    e ∈ (skeleton G ν γ).edgeSet ↔ IsUncrossedEdge G ν γ e := by
  induction e using Sym2.ind with | _ u v =>
  rfl

/-- Restricting `(ν, γ)` to `skeleton G ν γ` yields a genuine topological planar drawing. -/
theorem isPlanarDrawing_skeleton_of_isGoodDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    (skeleton G ν γ).IsPlanarDrawing ν (fun _ _ h ↦ γ (skeleton_le h)) := by
  rw [isPlanarDrawing_iff]
  refine ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc h.1,
    fun _ _ h ↦ hD.range_symm h.1, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h.1 w, ?_⟩
  intro u v u' v' h h' hne
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hint
  exact h.2 ⟨s(u', v'), u, v, u', v', h.1, h'.1, rfl, hne, hint⟩

/-- Restricting a 1-plane drawing to `skeleton G ν γ` yields a topological planar drawing. -/
theorem IsOnePlaneDrawing.isPlanarDrawing_skeleton {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (skeleton G ν γ).IsPlanarDrawing ν (fun _ _ h ↦ γ (skeleton_le h)) :=
  isPlanarDrawing_skeleton_of_isGoodDrawing hD.isGoodDrawing

private lemma crossing_edge_unique_pair {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {x y : Crossing G ν γ} {e : Sym2 V} (hex : e ∈ x.1) (hey : e ∈ y.1) : x = y := by
  obtain ⟨e₁, hx_eq⟩ := Sym2.mem_iff_exists.mp hex
  obtain ⟨e₂, hy_eq⟩ := Sym2.mem_iff_exists.mp hey
  have hc : IsCrossedEdge G ν γ e := ⟨e₁, hx_eq ▸ x.2⟩
  obtain ⟨z₁, hz₁, -⟩ := hD.existsUnique_crossingPoint x.2
  obtain ⟨z₂, hz₂, -⟩ := hD.existsUnique_crossingPoint y.2
  have hq₁ := (hD.existsUnique_partner_and_point hc).choose_spec.2 (e₁, z₁)
    ⟨hx_eq ▸ x.2, fun a b c d hab hcd he₁ he₂ ↦ by
      change z₁ ∈ (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
      exact hz₁ hab hcd (by rw [hx_eq, he₁]; exact congrArg (s(s(a, b), ·)) he₂)⟩
  have hq₂ := (hD.existsUnique_partner_and_point hc).choose_spec.2 (e₂, z₂)
    ⟨hy_eq ▸ y.2, fun a b c d hab hcd he₁ he₂ ↦ by
      change z₂ ∈ (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
      exact hz₂ hab hcd (by rw [hy_eq, he₁]; exact congrArg (s(s(a, b), ·)) he₂)⟩
  have he₁₂ : e₁ = e₂ := congrArg Prod.fst (hq₁.trans hq₂.symm)
  exact Subtype.ext (by rw [hx_eq, hy_eq, he₁₂])

/-- Edge-count partition in a finite 1-plane drawing:
`|E(G)| = |E(sk(G))| + 2 * |crossingPairs|`. -/
theorem IsOnePlaneDrawing.ncard_edgeSet_eq_skeleton_add_two_mul [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    G.edgeSet.ncard = (skeleton G ν γ).edgeSet.ncard + 2 * (crossingPairs G ν γ).ncard := by
  classical
  let E_cr : Set (Sym2 V) := {e : Sym2 V | IsCrossedEdge G ν γ e}
  have hunion : (skeleton G ν γ).edgeSet ∪ E_cr = G.edgeSet := by
    ext e
    simp only [E_cr, mem_union, mem_edgeSet_skeleton_iff, isUncrossedEdge_def, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left IsCrossedEdge.mem_edgeSet,
      fun he ↦ (em (IsCrossedEdge G ν γ e)).symm.imp (fun hnc ↦ ⟨he, hnc⟩) id⟩
  have hdisj : Disjoint (skeleton G ν γ).edgeSet E_cr :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_edgeSet_skeleton_iff.mp h1).2 h2
  have hpart : G.edgeSet.ncard = (skeleton G ν γ).edgeSet.ncard + E_cr.ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  suffices hcr : E_cr.ncard = 2 * (crossingPairs G ν γ).ncard by omega
  have hchoose : ∀ x : Crossing G ν γ, ∃ e₁ e₂ : Sym2 V,
      x.1 = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧ IsCrossedEdge G ν γ e₁ ∧ IsCrossedEdge G ν γ e₂ := by
    rintro ⟨p, hp⟩
    have hp₀ := hp
    obtain ⟨u, v, u', v', h, h', rfl, hne, _⟩ := hp
    exact ⟨s(u, v), s(u', v'), rfl, hne, ⟨s(u', v'), hp₀⟩, ⟨s(u, v), Sym2.eq_swap ▸ hp₀⟩⟩
  choose eL eR hpair hne hcL hcR using hchoose
  let Φ : Crossing G ν γ × Bool → E_cr := fun ⟨x, b⟩ ↦
    cond b ⟨eL x, hcL x⟩ ⟨eR x, hcR x⟩
  have hΦ_bij : Bijective Φ := by
    refine ⟨fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ hEq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hmem₁ : (Φ (x₁, b₁)).1 ∈ x₁.1 := by
        cases b₁ <;> simp [Φ, hpair]
      have hmem₂ : (Φ (x₂, b₂)).1 ∈ x₂.1 := by
        cases b₂ <;> simp [Φ, hpair]
      have hx : x₁ = x₂ := crossing_edge_unique_pair hD hmem₁ (hEq ▸ hmem₂)
      subst hx
      cases b₁ <;> cases b₂
      · rfl
      · exact (hne x₁ (congrArg Subtype.val hEq).symm).elim
      · exact (hne x₁ (congrArg Subtype.val hEq)).elim
      · rfl
    · obtain ⟨e', hp⟩ := he
      let x : Crossing G ν γ := ⟨s(e, e'), hp⟩
      rcases Sym2.mem_iff.mp (hpair x ▸ Sym2.mem_mk_left e e' : e ∈ s(eL x, eR x)) with h1 | h2
      · exact ⟨(x, true), Subtype.ext h1.symm⟩
      · exact ⟨(x, false), Subtype.ext h2.symm⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have hcard := (Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)).symm
  have hbool : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, hbool, mul_comm] at hcard
  exact hcard

/-- Decomposition of any 1-plane drawing `(G, ν, γ)` into two planar spanning subgraphs `G₁, G₂`
whose union is `G` and whose intersection is `skeleton G ν γ` (selecting one edge from each
crossing pair for `G₁` and the other for `G₂`). -/
theorem IsOnePlaneDrawing.exists_planar_decomposition {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    ∃ (G₁ G₂ : SimpleGraph V) (hle₁ : G₁ ≤ G) (hle₂ : G₂ ≤ G),
      G₁ ⊔ G₂ = G ∧ G₁ ⊓ G₂ = skeleton G ν γ ∧
      G₁.IsPlanarDrawing ν (fun _ _ h₁ ↦ γ (hle₁ h₁)) ∧
      G₂.IsPlanarDrawing ν (fun _ _ h₂ ↦ γ (hle₂ h₂)) := by
  classical
  have hchoose : ∀ x : Crossing G ν γ, ∃ e₁ e₂ : Sym2 V,
      x.1 = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet := by
    rintro ⟨p, u, v, u', v', h, h', rfl, hne, _⟩
    exact ⟨s(u, v), s(u', v'), rfl, hne, h, h'⟩
  choose eL eR hpair hne heL heR using hchoose
  let S₁ : Set (Sym2 V) := (skeleton G ν γ).edgeSet ∪ range eL
  let S₂ : Set (Sym2 V) := (skeleton G ν γ).edgeSet ∪ range eR
  let G₁ : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet S₁
  let G₂ : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet S₂
  have hle₁ : G₁ ≤ G := inf_le_left
  have hle₂ : G₂ ≤ G := inf_le_left
  have hno_cross : ∀ (S : Set (Sym2 V)),
      (∀ x : Crossing G ν γ, ¬ (eL x ∈ S ∧ eR x ∈ S)) →
      (G ⊓ SimpleGraph.fromEdgeSet S).IsPlanarDrawing ν (fun _ _ h ↦ γ h.1) := by
    intro S hS
    rw [isPlanarDrawing_iff]
    refine ⟨hD.isGoodDrawing.injective_vertex, fun _ _ h ↦ hD.isGoodDrawing.injective_arc h.1,
      fun _ _ h ↦ hD.isGoodDrawing.range_symm h.1,
      fun _ _ h w ↦ hD.isGoodDrawing.vertex_notMem_image_Ioo h.1 w, ?_⟩
    intro u v u' v' h h' hne_e
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hint
    let x : Crossing G ν γ :=
      ⟨s(s(u, v), s(u', v')), u, v, u', v', h.1, h'.1, rfl, hne_e, hint⟩
    have huvS : s(u, v) ∈ S := h.2.1
    have huv'S : s(u', v') ∈ S := h'.2.1
    have hp := hpair x
    change s(s(u, v), s(u', v')) = s(eL x, eR x) at hp
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hS x ⟨h1 ▸ huvS, h2 ▸ huv'S⟩
    · exact hS x ⟨h2 ▸ huv'S, h1 ▸ huvS⟩
  have hpartner_unique : ∀ x y : Crossing G ν γ,
      (eL x ∈ ({eL y, eR y} : Set (Sym2 V)) ∨ eR x ∈ ({eL y, eR y} : Set (Sym2 V))) → x = y := by
    intro x y hmem
    rcases hmem with (h | h) | (h | h)
    · exact crossing_edge_unique_pair hD (hpair x ▸ Sym2.mem_mk_left _ _)
        (hpair y ▸ h ▸ Sym2.mem_mk_left _ _)
    · exact crossing_edge_unique_pair hD (hpair x ▸ Sym2.mem_mk_left _ _)
        (hpair y ▸ h ▸ Sym2.mem_mk_right _ _)
    · exact crossing_edge_unique_pair hD (hpair x ▸ Sym2.mem_mk_right _ _)
        (hpair y ▸ h ▸ Sym2.mem_mk_left _ _)
    · exact crossing_edge_unique_pair hD (hpair x ▸ Sym2.mem_mk_right _ _)
        (hpair y ▸ h ▸ Sym2.mem_mk_right _ _)
  have hnot_sk_L : ∀ x : Crossing G ν γ, eL x ∉ (skeleton G ν γ).edgeSet := fun x hsk ↦
    (mem_edgeSet_skeleton_iff.mp hsk).2 ⟨eR x, hpair x ▸ x.2⟩
  have hnot_sk_R : ∀ x : Crossing G ν γ, eR x ∉ (skeleton G ν γ).edgeSet := fun x hsk ↦
    (mem_edgeSet_skeleton_iff.mp hsk).2 ⟨eL x, Sym2.eq_swap ▸ hpair x ▸ x.2⟩
  have hS₁ : ∀ x : Crossing G ν γ, ¬ (eL x ∈ S₁ ∧ eR x ∈ S₁) := by
    rintro x ⟨_, hR⟩
    rcases hR with hsk | ⟨y, hy⟩
    · exact hnot_sk_R x hsk
    · have hxy : y = x := hpartner_unique y x (Or.inl (Or.inr hy))
      subst hxy
      exact hne y hy
  have hS₂ : ∀ x : Crossing G ν γ, ¬ (eL x ∈ S₂ ∧ eR x ∈ S₂) := by
    rintro x ⟨hL, _⟩
    rcases hL with hsk | ⟨y, hy⟩
    · exact hnot_sk_L x hsk
    · have hxy : y = x := hpartner_unique y x (Or.inr (Or.inl hy))
      subst hxy
      exact hne y hy.symm
  refine ⟨G₁, G₂, hle₁, hle₂, ?_, ?_, hno_cross S₁ hS₁, hno_cross S₂ hS₂⟩
  · ext u v
    simp only [sup_adj, G₁, G₂, inf_adj, fromEdgeSet_adj]
    refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
    by_cases hc : IsCrossedEdge G ν γ s(u, v)
    · obtain ⟨e', hp⟩ := hc
      let x : Crossing G ν γ := ⟨s(s(u, v), e'), hp⟩
      rcases Sym2.mem_iff.mp (hpair x ▸ Sym2.mem_mk_left s(u, v) e' : s(u, v) ∈ s(eL x, eR x))
        with h1 | h2
      · exact Or.inl ⟨huv, Or.inr ⟨x, h1.symm⟩, huv.ne⟩
      · exact Or.inr ⟨huv, Or.inr ⟨x, h2.symm⟩, huv.ne⟩
    · exact Or.inl ⟨huv, Or.inl ⟨huv, hc⟩, huv.ne⟩
  · ext u v
    simp only [inf_adj, G₁, G₂, fromEdgeSet_adj, skeleton_adj]
    refine ⟨fun ⟨⟨huv, h1, _⟩, ⟨_, h2, _⟩⟩ ↦ ⟨huv, fun hc ↦ ?_⟩,
      fun ⟨huv, hnc⟩ ↦ ⟨⟨huv, Or.inl ⟨huv, hnc⟩, huv.ne⟩, ⟨huv, Or.inl ⟨huv, hnc⟩, huv.ne⟩⟩⟩
    rcases h1 with hsk | ⟨x, hx⟩
    · exact (mem_edgeSet_skeleton_iff.mp hsk).2 hc
    · rcases h2 with hsk | ⟨y, hy⟩
      · exact (mem_edgeSet_skeleton_iff.mp hsk).2 hc
      · have hxy : x = y := hpartner_unique x y (Or.inl (Or.inr (hx.trans hy.symm)))
        subst hxy
        exact hne x (hx.trans hy.symm)

/-! #### IC-Planar and NIC-Planar Drawings and Graphs -/

/-- An **IC-plane (independent-crossing 1-plane) drawing** of `G`: a 1-plane drawing in which
distinct crossings share no endpoints (`crossingEndpoints p₁ ∩ crossingEndpoints p₂ = ∅`). -/
def IsICPlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsOnePlaneDrawing G ν γ ∧
    ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
      p₁ ≠ p₂ → Disjoint (crossingEndpoints p₁) (crossingEndpoints p₂)

/-- Definitional expansion of `IsICPlaneDrawing`. -/
theorem isICPlaneDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsICPlaneDrawing G ν γ = (IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
        p₁ ≠ p₂ → Disjoint (crossingEndpoints p₁) (crossingEndpoints p₂)) := rfl

@[simp, grind =]
theorem isICPlaneDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsICPlaneDrawing G ν γ ↔ IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
        p₁ ≠ p₂ → Disjoint (crossingEndpoints p₁) (crossingEndpoints p₂) := Iff.rfl

/-- A graph `G` is **IC-planar** if it admits an IC-plane drawing in `ℂ`. -/
def IsICPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), IsICPlaneDrawing G ν γ

@[simp, grind =]
theorem isICPlanar_iff {G : SimpleGraph V} :
    IsICPlanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsICPlaneDrawing G ν γ := Iff.rfl

/-- A **NIC-plane (near-independent-crossing 1-plane) drawing** of `G`: a 1-plane drawing in which
distinct crossings share at most one endpoint. -/
def IsNICPlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsOnePlaneDrawing G ν γ ∧
    ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
      p₁ ≠ p₂ → (crossingEndpoints p₁ ∩ crossingEndpoints p₂).Subsingleton

/-- Definitional expansion of `IsNICPlaneDrawing`. -/
theorem isNICPlaneDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsNICPlaneDrawing G ν γ = (IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
        p₁ ≠ p₂ → (crossingEndpoints p₁ ∩ crossingEndpoints p₂).Subsingleton) := rfl

@[simp, grind =]
theorem isNICPlaneDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsNICPlaneDrawing G ν γ ↔ IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃p₁ p₂ : Sym2 (Sym2 V)⦄, G.EdgePairCrosses ν γ p₁ → G.EdgePairCrosses ν γ p₂ →
        p₁ ≠ p₂ → (crossingEndpoints p₁ ∩ crossingEndpoints p₂).Subsingleton := Iff.rfl

/-- A graph `G` is **NIC-planar** if it admits a NIC-plane drawing in `ℂ`. -/
def IsNICPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), IsNICPlaneDrawing G ν γ

@[simp, grind =]
theorem isNICPlanar_iff {G : SimpleGraph V} :
    IsNICPlanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsNICPlaneDrawing G ν γ := Iff.rfl

/-- Every planar drawing is an IC-plane drawing. -/
theorem isICPlaneDrawing_of_isPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    IsICPlaneDrawing G ν γ := by
  refine ⟨isOnePlaneDrawing_of_isPlanarDrawing hD, fun p₁ _ hp₁ _ _ ↦ ?_⟩
  obtain ⟨u, v, u', v', h, h', -, hne, z, hz⟩ := hp₁
  exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hz.1 hz.2).elim

/-- Every IC-plane drawing is a NIC-plane drawing. -/
theorem IsICPlaneDrawing.isNICPlaneDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsICPlaneDrawing G ν γ) :
    IsNICPlaneDrawing G ν γ :=
  ⟨hD.1, fun _ _ hp₁ hp₂ hne ↦
    (Set.disjoint_iff_inter_eq_empty.mp (hD.2 hp₁ hp₂ hne)) ▸ Set.subsingleton_empty⟩

/-- Every NIC-plane drawing is a 1-plane drawing. -/
theorem IsNICPlaneDrawing.isOnePlaneDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsNICPlaneDrawing G ν γ) :
    IsOnePlaneDrawing G ν γ := hD.1

/-- Subclass inclusions `IsTopologicallyPlanar → IsICPlanar → IsNICPlanar → IsOnePlanar`. -/
theorem isICPlanar_of_isTopologicallyPlanar {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    IsICPlanar G := by
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  exact ⟨ν, γ, isICPlaneDrawing_of_isPlanarDrawing hD⟩

/-- Every IC-planar graph is NIC-planar. -/
theorem IsICPlanar.isNICPlanar {G : SimpleGraph V} (hG : IsICPlanar G) : IsNICPlanar G := by
  obtain ⟨ν, γ, hD⟩ := hG
  exact ⟨ν, γ, hD.isNICPlaneDrawing⟩

/-- Every NIC-planar graph is 1-planar. -/
theorem IsNICPlanar.isOnePlanar {G : SimpleGraph V} (hG : IsNICPlanar G) : IsOnePlanar G := by
  obtain ⟨ν, γ, hD⟩ := hG
  exact ⟨ν, γ, hD.isOnePlaneDrawing⟩

end CrossingsAndSkeleton

end Papers.arxiv_2412_18595
