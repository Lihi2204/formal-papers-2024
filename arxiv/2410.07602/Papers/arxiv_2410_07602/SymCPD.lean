module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_07602.ADFA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Symmetric Centroid Path Decomposition (SymCPD)

Formalization of SymCPD (Section 2.3, Properties 1 and 2 / `prop:SymCPD_lightedge`), the
heavy-path vertex ordering of Section 3.1, and Lemma 5 (`lem:PADFA:bound_light`) from Shibata,
Ishihata, and Inenaga, *Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`).

## Main definitions

* `Papers.arxiv_2410_07602.ADFA.symLabel`: vertex label
  `λ(v) = (⌊log₂ π(r, v)⌋, ⌊log₂ π(v, W)⌋)`.
* `Papers.arxiv_2410_07602.ADFA.heavyEdges`, `lightEdges`, `lightEdgesFrom`: SymCPD partition
  `E = H ⊔ L` and per-vertex light label set `Σ_v`.
* `Papers.arxiv_2410_07602.ADFA.heavyOut`, `heavyNext`, `heavyPrev`, `heavyOrdering`: explicit
  bijection `V ≃ Fin |V|` sending `r` to `0` and every heavy edge `(u, v, c) ∈ H` to consecutive
  indices `ord v = ord u + 1`.
* `Papers.arxiv_2410_07602.ADFA.lightEdgeCount`: number of light edges along a path.

## Main results

* `Papers.arxiv_2410_07602.ADFA.property1_heavy_disjoint_paths`: Property 1 (`main.tex:480-482`),
  every vertex has at most one outgoing and at most one incoming heavy edge (so `⟨V, H⟩` forms
  vertex-disjoint directed paths).
* `Papers.arxiv_2410_07602.ADFA.heavyOrdering_start`,
  `Papers.arxiv_2410_07602.ADFA.heavyOrdering_heavy_succ`: existence and specification of the
  heavy-path vertex ordering (`main.tex:573-575`).
* `Papers.arxiv_2410_07602.ADFA.property2_SymCPD_lightedge`,
  `Papers.arxiv_2410_07602.ADFA.property2_SymCPD_lightedge_real`: Property 2
  (`prop:SymCPD_lightedge`, `main.tex:484-486`), any path contains at most
  `2 ⌊log₂ π(r, W)⌋ ≤ 2 log₂ π(r, W)` light edges.
* `Papers.arxiv_2410_07602.ADFA.lemma5_bound_light`: Lemma 5 (`lem:PADFA:bound_light`,
  `main.tex:743-751`), `|L| ≤ 4k` for every well-formed `$`-terminated ADFA (hence every minADFA).
-/

public section

namespace Papers.arxiv_2410_07602

namespace ADFA

variable {V : Type*} {α : Type*}
variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- SymCPD vertex label `λ(v) = (⌊log₂ π(r, v)⌋, ⌊log₂ π(v, W)⌋)`. -/
def symLabel (A : ADFA V α) (v : V) : ℕ × ℕ :=
  (Nat.log 2 (A.inPathCount v), Nat.log 2 (A.outPathCount v))

theorem symLabel_fst (A : ADFA V α) (v : V) : (A.symLabel v).1 = Nat.log 2 (A.inPathCount v) := by
  rw [symLabel]

theorem symLabel_snd (A : ADFA V α) (v : V) : (A.symLabel v).2 = Nat.log 2 (A.outPathCount v) := by
  rw [symLabel]

/-- Predicate checking whether `(u, c)` is a heavy edge of `A` under SymCPD. -/
def isHeavyEdge (A : ADFA V α) (u : V) (c : α) : Bool :=
  match A.step u c with
  | none => false
  | some v => decide (A.symLabel u = A.symLabel v)

/-- Predicate checking whether `(u, c)` is a light edge of `A` under SymCPD. -/
def isLightEdge (A : ADFA V α) (u : V) (c : α) : Bool :=
  match A.step u c with
  | none => false
  | some v => decide (A.symLabel u ≠ A.symLabel v)

/-- Set `H` of SymCPD heavy edges. -/
def heavyEdges (A : ADFA V α) : Finset (V × α) :=
  A.edges.filter fun p ↦ A.isHeavyEdge p.1 p.2

/-- Set `L = E \ H` of SymCPD light edges. -/
def lightEdges (A : ADFA V α) : Finset (V × α) :=
  A.edges.filter fun p ↦ A.isLightEdge p.1 p.2

/-- Outgoing light edge labels `Σ_v` from vertex `v`. -/
def lightEdgesFrom (A : ADFA V α) (v : V) : Finset α :=
  (A.outEdges v).filter fun c ↦ A.isLightEdge v c

theorem isHeavyEdge_eq_true_iff (A : ADFA V α) (u : V) (c : α) :
    A.isHeavyEdge u c = true ↔ ∃ v, A.step u c = some v ∧ A.symLabel u = A.symLabel v := by
  rw [isHeavyEdge]
  cases h : A.step u c with
  | none => simp
  | some v => simp

theorem isLightEdge_eq_true_iff (A : ADFA V α) (u : V) (c : α) :
    A.isLightEdge u c = true ↔ ∃ v, A.step u c = some v ∧ A.symLabel u ≠ A.symLabel v := by
  rw [isLightEdge]
  cases h : A.step u c with
  | none => simp
  | some v => simp

theorem mem_heavyEdges_iff (A : ADFA V α) (p : V × α) :
    p ∈ A.heavyEdges ↔ ∃ v, A.step p.1 p.2 = some v ∧ A.symLabel p.1 = A.symLabel v := by
  rw [heavyEdges, Finset.mem_filter, mem_edges_iff, isHeavyEdge_eq_true_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨v, hv, hl⟩
    exact ⟨by simp [hv], v, hv, hl⟩

theorem mem_lightEdges_iff (A : ADFA V α) (p : V × α) :
    p ∈ A.lightEdges ↔ ∃ v, A.step p.1 p.2 = some v ∧ A.symLabel p.1 ≠ A.symLabel v := by
  rw [lightEdges, Finset.mem_filter, mem_edges_iff, isLightEdge_eq_true_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨v, hv, hl⟩
    exact ⟨by simp [hv], v, hv, hl⟩

theorem mem_lightEdgesFrom_iff (A : ADFA V α) (u : V) (c : α) :
    c ∈ A.lightEdgesFrom u ↔ (u, c) ∈ A.lightEdges := by
  rw [lightEdgesFrom, Finset.mem_filter, mem_outEdges_iff, isLightEdge_eq_true_iff,
    mem_lightEdges_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨v, hv, hl⟩
    exact ⟨by simp [hv], v, hv, hl⟩

theorem sum_card_lightEdgesFrom (A : ADFA V α) :
    ∑ u : V, (A.lightEdgesFrom u).card = A.lightEdges.card := by
  have hbi : A.lightEdges = Finset.univ.biUnion fun u : V ↦
      (A.lightEdgesFrom u).image fun c ↦ (u, c) := by
    ext ⟨u, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, mem_lightEdgesFrom_iff]
    constructor
    · intro h; exact ⟨u, c, h, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  · intro u₁ _ u₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj h2).1.symm

/-! ## Property 1: Heavy Edges Form Vertex-Disjoint Directed Paths -/

/-- No vertex has two distinct outgoing heavy edges. -/
theorem heavy_out_unique {A : ADFA V α} (hacyc : A.IsAcyclic) {u v₁ v₂ : V} {c₁ c₂ : α}
    (h1 : A.step u c₁ = some v₁) (hl1 : A.symLabel u = A.symLabel v₁)
    (h2 : A.step u c₂ = some v₂) (hl2 : A.symLabel u = A.symLabel v₂) :
    c₁ = c₂ ∧ v₁ = v₂ := by
  by_contra hne
  have hcne : c₁ ≠ c₂ := by
    intro hceq
    subst hceq
    exact hne ⟨rfl, Option.some.inj (h1.symm.trans h2)⟩
  have hu_nsink : u ∉ A.sinks := by
    rw [mem_sinks_iff]
    push Not
    exact ⟨c₁, by simp [h1]⟩
  have hrec := outPathCount_rec hacyc hu_nsink
  have hpair_le : A.outPathCount v₁ + A.outPathCount v₂ ≤ A.outPathCount u := by
    rw [hrec]
    let f : α → ℕ := fun c ↦ match A.step u c with | none => 0 | some v => A.outPathCount v
    have hsub : ({c₁, c₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ c ∈ ({c₁, c₂} : Finset α), f c ≤ ∑ c : α, f c :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hcne] at hsum
    have hf1 : f c₁ = A.outPathCount v₁ := by simp only [f, h1]
    have hf2 : f c₂ = A.outPathCount v₂ := by simp only [f, h2]
    rw [hf1, hf2] at hsum
    exact hsum
  have hb1 : Nat.log 2 (A.outPathCount u) = Nat.log 2 (A.outPathCount v₁) := by
    rw [← symLabel_snd, ← symLabel_snd, hl1]
  have hb2 : Nat.log 2 (A.outPathCount u) = Nat.log 2 (A.outPathCount v₂) := by
    rw [← symLabel_snd, ← symLabel_snd, hl2]
  set t := Nat.log 2 (A.outPathCount u)
  have hpos1 : A.outPathCount v₁ ≠ 0 := Nat.ne_of_gt (outPathCount_pos hacyc v₁)
  have hpos2 : A.outPathCount v₂ ≠ 0 := Nat.ne_of_gt (outPathCount_pos hacyc v₂)
  have hpow1 : 2 ^ t ≤ A.outPathCount v₁ := by
    rw [hb1]
    exact Nat.pow_log_le_self 2 hpos1
  have hpow2 : 2 ^ t ≤ A.outPathCount v₂ := by
    rw [hb2]
    exact Nat.pow_log_le_self 2 hpos2
  have hlt : A.outPathCount u < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hdouble : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
    rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- No vertex has two distinct incoming heavy edges. -/
theorem heavy_in_unique {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    {u₁ u₂ v : V} {c₁ c₂ : α}
    (h1 : A.step u₁ c₁ = some v) (hl1 : A.symLabel u₁ = A.symLabel v)
    (h2 : A.step u₂ c₂ = some v) (hl2 : A.symLabel u₂ = A.symLabel v) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  by_contra hne
  have hpne : (u₁, c₁) ≠ (u₂, c₂) := fun hp ↦ hne ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
  have hv_ne_start : A.start ≠ v := by
    intro hvs
    subst hvs
    have h0 : A.inDeg A.start = 0 := ((uniqueSource_iff A).mp hsrc A.start).mpr rfl
    have hmem : (u₁, c₁) ∈ A.inEdges A.start := (mem_inEdges_iff A A.start (u₁, c₁)).mpr h1
    have hpos : 0 < A.inDeg A.start := by
      rw [inDeg_eq_card_inEdges]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hrec := pathCount_backward_rec hacyc hv_ne_start
  have hpair_le : A.inPathCount u₁ + A.inPathCount u₂ ≤ A.inPathCount v := by
    rw [inPathCount_eq_pathCount, inPathCount_eq_pathCount, inPathCount_eq_pathCount, hrec]
    have hsub : ({(u₁, c₁), (u₂, c₂)} : Finset (V × α)) ⊆ A.inEdges v := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (mem_inEdges_iff A v _).mpr h1
      · exact (mem_inEdges_iff A v _).mpr h2
    have hsum := Finset.sum_le_sum_of_subset (f := fun p : V × α ↦ A.pathCount A.start p.1) hsub
    rw [Finset.sum_pair hpne] at hsum
    exact hsum
  have ha1 : Nat.log 2 (A.inPathCount u₁) = Nat.log 2 (A.inPathCount v) := by
    rw [← symLabel_fst, ← symLabel_fst, hl1]
  have ha2 : Nat.log 2 (A.inPathCount u₂) = Nat.log 2 (A.inPathCount v) := by
    rw [← symLabel_fst, ← symLabel_fst, hl2]
  set s := Nat.log 2 (A.inPathCount v)
  have hpos1 : A.inPathCount u₁ ≠ 0 := Nat.ne_of_gt (inPathCount_pos hacyc hsrc u₁)
  have hpos2 : A.inPathCount u₂ ≠ 0 := Nat.ne_of_gt (inPathCount_pos hacyc hsrc u₂)
  have hpow1 : 2 ^ s ≤ A.inPathCount u₁ := by
    rw [← ha1]
    exact Nat.pow_log_le_self 2 hpos1
  have hpow2 : 2 ^ s ≤ A.inPathCount u₂ := by
    rw [← ha2]
    exact Nat.pow_log_le_self 2 hpos2
  have hlt : A.inPathCount v < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hdouble : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
    rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- **Property 1 (`main.tex:480-482`)**: Under SymCPD, every vertex has heavy out-degree at most `1`
and heavy in-degree at most `1`, so the edge-induced subgraph `⟨V, H⟩` is a collection of
vertex-disjoint directed paths. -/
theorem property1_heavy_disjoint_paths {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (∀ u : V, (A.heavyEdges.filter fun p ↦ p.1 = u).card ≤ 1) ∧
    (∀ v : V, (A.heavyEdges.filter fun p ↦ A.step p.1 p.2 = some v).card ≤ 1) := by
  constructor
  · intro u
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨h2, hu2⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨v₁, hs₁, hl₁⟩ := (mem_heavyEdges_iff A p₁).mp h1
    obtain ⟨v₂, hs₂, hl₂⟩ := (mem_heavyEdges_iff A p₂).mp h2
    rw [hu2] at hs₂ hl₂
    have ⟨hc, _⟩ := heavy_out_unique hacyc hs₁ hl₁ hs₂ hl₂
    exact Prod.ext hu2.symm hc
  · intro v
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨h1, hs₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨h2, hs₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨v₁, hs₁', hl₁⟩ := (mem_heavyEdges_iff A p₁).mp h1
    obtain ⟨v₂, hs₂', hl₂⟩ := (mem_heavyEdges_iff A p₂).mp h2
    have hv₁ : v₁ = v := Option.some.inj (hs₁'.symm.trans hs₁)
    have hv₂ : v₂ = v := Option.some.inj (hs₂'.symm.trans hs₂)
    subst hv₁; subst hv₂
    have ⟨hu, hc⟩ := heavy_in_unique hacyc hsrc hs₁' hl₁ hs₂' hl₂
    exact Prod.ext hu hc

/-! ## Heavy-Path Vertex Ordering (Section 3.1, `main.tex:573-575`) -/

/-- Outgoing heavy edge `(c, v)` from vertex `u`, if one exists. -/
noncomputable def heavyOut (A : ADFA V α) (u : V) : Option (α × V) :=
  let s := A.heavyEdges.filter fun p ↦ p.1 = u
  if h : s.Nonempty then
    let p := h.choose
    match A.step p.1 p.2 with
    | none => none
    | some v => some (p.2, v)
  else
    none

/-- Heavy-edge successor of vertex `u`, if one exists. -/
noncomputable def heavyNext (A : ADFA V α) (u : V) : Option V :=
  (A.heavyOut u).map Prod.snd

/-- Heavy-edge predecessor of vertex `v`, if one exists. -/
noncomputable def heavyPrev (A : ADFA V α) (v : V) : Option V :=
  let s := A.heavyEdges.filter fun p ↦ A.step p.1 p.2 = some v
  if h : s.Nonempty then some h.choose.1 else none

theorem heavyOut_eq_some_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (u : V) (c : α) (v : V) :
    A.heavyOut u = some (c, v) ↔ A.step u c = some v ∧ A.symLabel u = A.symLabel v := by
  unfold heavyOut
  dsimp only
  constructor
  · intro h
    split_ifs at h with hne
    have hmem := hne.choose_spec
    obtain ⟨hheavy, hu⟩ := Finset.mem_filter.mp hmem
    obtain ⟨v', hs', hl'⟩ := (mem_heavyEdges_iff A _).mp hheavy
    rw [hs'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hu] at hs' hl'
    exact ⟨hs', hl'⟩
  · rintro ⟨hs, hl⟩
    have hmem : (u, c) ∈ A.heavyEdges.filter fun p ↦ p.1 = u :=
      Finset.mem_filter.mpr ⟨(mem_heavyEdges_iff A (u, c)).mpr ⟨v, hs, hl⟩, rfl⟩
    have hne : (A.heavyEdges.filter fun p ↦ p.1 = u).Nonempty := ⟨(u, c), hmem⟩
    split_ifs
    have hch := hne.choose_spec
    obtain ⟨hheavy, hu⟩ := Finset.mem_filter.mp hch
    obtain ⟨v', hs', hl'⟩ := (mem_heavyEdges_iff A _).mp hheavy
    rw [hs']
    rw [hu] at hs' hl'
    have ⟨hc_eq, hv_eq⟩ := heavy_out_unique hacyc hs' hl' hs hl
    rw [hc_eq, hv_eq]

theorem heavyOut_eq_none_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (u : V) :
    A.heavyOut u = none ↔ ∀ (c : α) (v : V), A.step u c = some v → A.symLabel u ≠ A.symLabel v := by
  constructor
  · intro hnone c v hstep hl
    have hsome := (heavyOut_eq_some_iff hacyc u c v).mpr ⟨hstep, hl⟩
    rw [hnone] at hsome
    simp at hsome
  · intro hall
    cases h : A.heavyOut u with
    | none => rfl
    | some cv =>
      obtain ⟨hs, hl⟩ := (heavyOut_eq_some_iff hacyc u cv.1 cv.2).mp h
      exact absurd hl (hall cv.1 cv.2 hs)

theorem heavyNext_eq_some_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (u v : V) :
    A.heavyNext u = some v ↔ ∃ c : α, A.step u c = some v ∧ A.symLabel u = A.symLabel v := by
  unfold heavyNext
  simp only [Option.map_eq_some_iff, Prod.exists, exists_eq_right]
  exact exists_congr fun c ↦ heavyOut_eq_some_iff hacyc u c v

theorem heavyPrev_eq_some_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    (v u : V) :
    A.heavyPrev v = some u ↔ ∃ c : α, A.step u c = some v ∧ A.symLabel u = A.symLabel v := by
  unfold heavyPrev
  dsimp only
  constructor
  · intro h
    split_ifs at h with hne
    simp only [Option.some.injEq] at h
    have hch := hne.choose_spec
    obtain ⟨hheavy, hs⟩ := Finset.mem_filter.mp hch
    obtain ⟨v', hs', hl'⟩ := (mem_heavyEdges_iff A _).mp hheavy
    have hv_eq : v' = v := Option.some.inj (hs'.symm.trans hs)
    subst hv_eq
    rw [h] at hs' hl'
    exact ⟨hne.choose.2, hs', hl'⟩
  · rintro ⟨c, hs, hl⟩
    have hmem : (u, c) ∈ A.heavyEdges.filter fun p ↦ A.step p.1 p.2 = some v :=
      Finset.mem_filter.mpr ⟨(mem_heavyEdges_iff A (u, c)).mpr ⟨v, hs, hl⟩, hs⟩
    have hne : (A.heavyEdges.filter fun p ↦ A.step p.1 p.2 = some v).Nonempty := ⟨(u, c), hmem⟩
    split_ifs
    simp only [Option.some.injEq]
    have hch := hne.choose_spec
    obtain ⟨hheavy, hs'⟩ := Finset.mem_filter.mp hch
    obtain ⟨v', hs'', hl''⟩ := (mem_heavyEdges_iff A _).mp hheavy
    have hv_eq : v' = v := Option.some.inj (hs''.symm.trans hs')
    subst hv_eq
    exact (heavy_in_unique hacyc hsrc hs'' hl'' hs hl).1

theorem heavyNext_iff_heavyPrev {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    (u v : V) : A.heavyNext u = some v ↔ A.heavyPrev v = some u := by
  rw [heavyNext_eq_some_iff hacyc, heavyPrev_eq_some_iff hacyc hsrc]

theorem heavyPrev_start_eq_none {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    A.heavyPrev A.start = none := by
  cases h : A.heavyPrev A.start with
  | none => rfl
  | some u =>
    obtain ⟨c, hs, _⟩ := (heavyPrev_eq_some_iff hacyc hsrc A.start u).mp h
    have h0 : A.inDeg A.start = 0 := ((uniqueSource_iff A).mp hsrc A.start).mpr rfl
    have hpos : 0 < A.inDeg A.start := by
      rw [inDeg_eq_card_inEdges]
      exact Finset.card_pos.mpr ⟨(u, c), (mem_inEdges_iff A A.start _).mpr hs⟩
    omega

/-- Maximal heavy path starting at vertex `u`, computed with bounded fuel `n`. -/
noncomputable def heavyChain (A : ADFA V α) : ℕ → V → List V
  | 0, _ => []
  | n + 1, u =>
    match A.heavyNext u with
    | none => [u]
    | some v => u :: A.heavyChain n v

private theorem heavyChain_head (A : ADFA V α) {n : ℕ} (hn : 0 < n) (u : V) :
    ∃ t : List V, A.heavyChain n u = u :: t := by
  cases n with
  | zero => omega
  | succ k =>
    unfold heavyChain
    cases A.heavyNext u with
    | none => exact ⟨[], rfl⟩
    | some v => exact ⟨A.heavyChain k v, rfl⟩

private theorem mem_heavyChain_imp_reach {A : ADFA V α} :
    ∀ (n : ℕ) (u x : V), x ∈ A.heavyChain n u →
      Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) u x := by
  intro n
  induction n with
  | zero => intro u x hx; simp [heavyChain] at hx
  | succ k ih =>
    intro u x hx
    unfold heavyChain at hx
    cases hn : A.heavyNext u with
    | none =>
      simp only [hn, List.mem_singleton] at hx
      rw [hx]
    | some v =>
      simp only [hn, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hn (ih v x hx')

private theorem heavyNext_transGen_imp_adj {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V}
    (h : Relation.TransGen (fun a b ↦ A.heavyNext a = some b) u v) :
    Relation.TransGen A.adj u v := by
  induction h with
  | single hs =>
    obtain ⟨c, hstep, _⟩ := (heavyNext_eq_some_iff hacyc _ _).mp hs
    exact Relation.TransGen.single ((adj_iff A _ _).mpr ⟨c, hstep⟩)
  | tail _ hs ih =>
    obtain ⟨c, hstep, _⟩ := (heavyNext_eq_some_iff hacyc _ _).mp hs
    exact Relation.TransGen.tail ih ((adj_iff A _ _).mpr ⟨c, hstep⟩)

private theorem heavyChain_nodup {A : ADFA V α} (hacyc : A.IsAcyclic) :
    ∀ (n : ℕ) (u : V), (A.heavyChain n u).Nodup := by
  intro n
  induction n with
  | zero => intro _; simp [heavyChain]
  | succ k ih =>
    intro u
    unfold heavyChain
    cases hn : A.heavyNext u with
    | none => exact List.nodup_singleton u
    | some v =>
      rw [List.nodup_cons]
      refine ⟨fun hu ↦ ?_, ih v⟩
      have hreach := mem_heavyChain_imp_reach k v u hu
      exact (isAcyclic_iff A).mp hacyc u
        (heavyNext_transGen_imp_adj hacyc (Relation.TransGen.head' hn hreach))

private theorem heavyChain_adj_consecutive {A : ADFA V α} :
    ∀ (n : ℕ) (u x y : V),
      (A.heavyChain n u).length < n →
      x ∈ A.heavyChain n u →
      A.heavyNext x = some y →
      ∃ i : ℕ, ∃ (h1 : i < (A.heavyChain n u).length) (h2 : i + 1 < (A.heavyChain n u).length),
        (A.heavyChain n u)[i] = x ∧ (A.heavyChain n u)[i + 1] = y := by
  intro n
  induction n with
  | zero => intro _ _ _ hlen; omega
  | succ k ih =>
    intro u x y hlen hx hxy
    cases hn : A.heavyNext u with
    | none =>
      have hch : A.heavyChain (k + 1) u = [u] := by rw [heavyChain, hn]
      rw [hch] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [hn] at hxy
      simp at hxy
    | some v =>
      have hch : A.heavyChain (k + 1) u = u :: A.heavyChain k v := by rw [heavyChain, hn]
      rw [hch] at hlen hx ⊢
      simp only [List.length_cons, List.mem_cons] at hlen hx ⊢
      rcases hx with rfl | hx'
      · have hv_eq : v = y := Option.some.inj (hn.symm.trans hxy)
        subst hv_eq
        have hkpos : 0 < k := by
          cases k with
          | zero => simp [heavyChain] at hlen
          | succ _ => omega
        obtain ⟨t, ht⟩ := heavyChain_head A hkpos v
        refine ⟨0, by simp, by simp [ht], rfl, by simp [ht]⟩
      · obtain ⟨i, hi1, hi2, hget1, hget2⟩ := ih v x y (by omega) hx' hxy
        exact ⟨i + 1, by omega, by omega, hget1, hget2⟩

/-- Walk backward along `heavyPrev` to locate the unique heavy-path head of `v`. -/
private theorem exists_heavy_head {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    (v : V) :
    ∃ h : V, A.heavyPrev h = none ∧
      Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) h v := by
  classical
  let P : Finset V := Finset.univ.filter fun u ↦
    Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) u v
  have hP : P.Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨h, hhP, hmin⟩ := exists_source_in_subset hacyc hP
  have hreach : Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) h v :=
    (Finset.mem_filter.mp hhP).2
  refine ⟨h, ?_, hreach⟩
  cases hp : A.heavyPrev h with
  | none => rfl
  | some u =>
    have hnext : A.heavyNext u = some h := (heavyNext_iff_heavyPrev hacyc hsrc u h).mpr hp
    obtain ⟨c, hs, _⟩ := (heavyNext_eq_some_iff (A := A) hacyc u h).mp hnext
    have huP : u ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, Relation.ReflTransGen.head hnext hreach⟩
    exact absurd hs (hmin u huP c)

/-- Reachability along heavy edges implies membership in `heavyChain` with sufficient fuel. -/
private theorem heavy_reach_mem_chain {A : ADFA V α} (hacyc : A.IsAcyclic) :
    ∀ {u v : V}, Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) u v →
      ∀ n : ℕ, Fintype.card V ≤ n → v ∈ A.heavyChain n u := by
  intro u v hreach
  have hsteps : ∃ w : List α, A.evalFrom u w = some v ∧
      ∀ m, w.length < m → v ∈ A.heavyChain m u := by
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨[], evalFrom_nil A v, fun m hm ↦ ?_⟩
      obtain ⟨t, ht⟩ := heavyChain_head A hm v
      rw [ht]
      exact List.mem_cons_self
    | head hstep _ ih =>
      obtain ⟨w, hw, hmem⟩ := ih
      obtain ⟨c, hsc, _⟩ := (heavyNext_eq_some_iff (A := A) hacyc _ _).mp hstep
      refine ⟨c :: w, by rw [evalFrom_cons, hsc, Option.bind_some, hw], fun m hm ↦ ?_⟩
      cases m with
      | zero => omega
      | succ m' =>
        unfold heavyChain
        rw [hstep]
        exact List.mem_cons_of_mem _ (hmem m' (by simp only [List.length_cons] at hm; omega))
  obtain ⟨w, hw, hmem⟩ := hsteps
  have hlt := evalFrom_length_lt_card hacyc hw
  intro n hn
  exact hmem n (by omega)

/-- Every vertex belongs to at most one maximal heavy chain. -/
private theorem heavy_head_unique {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    {h₁ h₂ v : V} (hp1 : A.heavyPrev h₁ = none) (hp2 : A.heavyPrev h₂ = none)
    (hr1 : Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) h₁ v)
    (hr2 : Relation.ReflTransGen (fun a b ↦ A.heavyNext a = some b) h₂ v) :
    h₁ = h₂ := by
  induction hr1 with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail hr2 with heq | ⟨_, _, hs⟩
    · exact heq
    · have := (heavyNext_iff_heavyPrev hacyc hsrc _ _).mp hs
      rw [hp1] at this
      simp at this
  | tail _ hs1 ih =>
    rcases Relation.ReflTransGen.cases_tail hr2 with heq | ⟨u₂, hr2', hs2⟩
    · subst heq
      have := (heavyNext_iff_heavyPrev hacyc hsrc _ _).mp hs1
      rw [hp2] at this
      simp at this
    · have h1' := (heavyNext_iff_heavyPrev hacyc hsrc _ _).mp hs1
      have h2' := (heavyNext_iff_heavyPrev hacyc hsrc _ _).mp hs2
      have hu : _ = u₂ := Option.some.inj (h1'.symm.trans h2')
      subst hu
      exact ih hr2'

/-- Set of heavy-path heads (vertices with no incoming heavy edge). -/
noncomputable def heavyHeads (A : ADFA V α) : Finset V :=
  Finset.univ.filter fun v ↦ A.heavyPrev v = none

/-- Complete list of vertices ordered by concatenating maximal heavy paths, with `A.start`'s
heavy path placed first so that `A.start` has index `0`. -/
noncomputable def heavyOrderList (A : ADFA V α) : List V :=
  let heads : List V := A.start :: (A.heavyHeads.erase A.start).toList
  heads.flatMap fun h ↦ A.heavyChain (Fintype.card V + 1) h

private theorem heavyOrderList_nodup {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    A.heavyOrderList.Nodup := by
  unfold heavyOrderList
  dsimp only
  have hheads_nodup : (A.start :: (A.heavyHeads.erase A.start).toList).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, Finset.nodup_toList _⟩
    simp
  have hheads_prev :
      ∀ h ∈ A.start :: (A.heavyHeads.erase A.start).toList, A.heavyPrev h = none := by
    intro h hh
    simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase, heavyHeads,
      Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rcases hh with rfl | ⟨_, hp⟩
    · exact heavyPrev_start_eq_none hacyc hsrc
    · exact hp
  rw [List.nodup_flatMap]
  refine ⟨fun h _ ↦ heavyChain_nodup hacyc _ h, ?_⟩
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ hheads_nodup
  intro h₁ h₂ hh₁ hh₂ hne
  exact List.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    have hr1 := mem_heavyChain_imp_reach _ h₁ v hv₁
    have hr2 := mem_heavyChain_imp_reach _ h₂ v hv₂
    exact hne (heavy_head_unique hacyc hsrc (hheads_prev h₁ hh₁) (hheads_prev h₂ hh₂) hr1 hr2)

private theorem mem_heavyOrderList {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    (v : V) : v ∈ A.heavyOrderList := by
  unfold heavyOrderList
  dsimp only
  obtain ⟨h, hp, hreach⟩ := exists_heavy_head hacyc hsrc v
  rw [List.mem_flatMap]
  refine ⟨h, ?_, heavy_reach_mem_chain hacyc hreach (Fintype.card V + 1) (Nat.le_succ _)⟩
  simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase, heavyHeads, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hs : h = A.start
  · left; exact hs
  · right; exact ⟨hs, hp⟩

private theorem heavyOrderList_length {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    A.heavyOrderList.length = Fintype.card V := by
  have hnd := heavyOrderList_nodup hacyc hsrc
  have htoFinset : A.heavyOrderList.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact mem_heavyOrderList hacyc hsrc v
  rw [← List.toFinset_card_of_nodup hnd, htoFinset, Finset.card_univ]

/-- Explicit heavy-path vertex ordering bijection `V ≃ Fin |V|` (`main.tex:573-575`). -/
noncomputable def heavyOrdering (A : ADFA V α) (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    V ≃ Fin (Fintype.card V) where
  toFun v :=
    ⟨A.heavyOrderList.idxOf v, by
      rw [← heavyOrderList_length hacyc hsrc]
      exact List.idxOf_lt_length_of_mem (mem_heavyOrderList hacyc hsrc v)⟩
  invFun i := A.heavyOrderList[i.val]'(by rw [heavyOrderList_length hacyc hsrc]; exact i.isLt)
  left_inv v := List.getElem_idxOf (by
    exact List.idxOf_lt_length_of_mem (mem_heavyOrderList hacyc hsrc v))
  right_inv i := by
    ext
    have hlt : i.val < A.heavyOrderList.length := by
      rw [heavyOrderList_length hacyc hsrc]; exact i.isLt
    have hnd := heavyOrderList_nodup hacyc hsrc
    have hget : A.heavyOrderList[A.heavyOrderList.idxOf A.heavyOrderList[i.val]]'(
        List.idxOf_lt_length_of_mem (List.getElem_mem hlt)) = A.heavyOrderList[i.val] :=
      List.getElem_idxOf _
    exact (List.Nodup.getElem_inj_iff hnd).mp hget

/-- The heavy-path ordering places the initial state `r = A.start` at index `0` (`1` in 1-based
indexing). -/
theorem heavyOrdering_start {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    (A.heavyOrdering hacyc hsrc A.start).val = 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have h0_eq : (A.heavyOrdering hacyc hsrc).symm ⟨0, hpos⟩ = A.start := by
    change A.heavyOrderList[0]'(by rw [heavyOrderList_length hacyc hsrc]; exact hpos) = A.start
    obtain ⟨t, ht⟩ := heavyChain_head A (Nat.succ_pos (Fintype.card V)) A.start
    simp only [heavyOrderList, List.flatMap_cons, ht, List.cons_append, List.getElem_cons_zero]
  have hinv := congrArg (A.heavyOrdering hacyc hsrc) h0_eq
  rw [Equiv.apply_symm_apply] at hinv
  rw [← hinv]

/-- Helper: if `x` and `y` appear consecutively in one piece of a `flatMap`, they appear
consecutively in the `flatMap`. -/
private theorem flatMap_consecutive {β γ : Type*} {f : β → List γ} {l : List β} {b : β}
    {x y : γ} (hb : b ∈ l) (i : ℕ) (h1 : i < (f b).length) (h2 : i + 1 < (f b).length)
    (hx : (f b)[i] = x) (hy : (f b)[i + 1] = y) :
    ∃ j : ℕ, ∃ (hj1 : j < (l.flatMap f).length) (hj2 : j + 1 < (l.flatMap f).length),
      (l.flatMap f)[j] = x ∧ (l.flatMap f)[j + 1] = y := by
  induction l with
  | nil => simp at hb
  | cons a as ih =>
    rw [List.mem_cons] at hb
    rw [List.flatMap_cons]
    rcases hb with rfl | hb'
    · refine ⟨i, by rw [List.length_append]; omega, by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_left h1]; exact hx
      · rw [List.getElem_append_left h2]; exact hy
    · obtain ⟨j, hj1, hj2, hgx, hgy⟩ := ih hb'
      refine ⟨(f a).length + j,
        by rw [List.length_append]; omega, by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hgx
      · rw [List.getElem_append_right (by omega)]
        simpa [show (f a).length + j + 1 - (f a).length = j + 1 by omega] using hgy

/-- Every heavy edge `(u, v, c) ∈ H` connects consecutive indices `ord(v) = ord(u) + 1` in
`heavyOrdering` (`main.tex:574`). -/
theorem heavyOrdering_heavy_succ {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    {u v : V} {c : α} (hstep : A.step u c = some v) (hl : A.symLabel u = A.symLabel v) :
    (A.heavyOrdering hacyc hsrc v).val = (A.heavyOrdering hacyc hsrc u).val + 1 := by
  have hnext : A.heavyNext u = some v := (heavyNext_eq_some_iff hacyc u v).mpr ⟨c, hstep, hl⟩
  obtain ⟨h, hp, hreach⟩ := exists_heavy_head hacyc hsrc u
  have hh_mem : h ∈ A.start :: (A.heavyHeads.erase A.start).toList := by
    simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase, heavyHeads, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hs : h = A.start
    · left; exact hs
    · right; exact ⟨hs, hp⟩
  have hu_mem : u ∈ A.heavyChain (Fintype.card V + 1) h :=
    heavy_reach_mem_chain hacyc hreach (Fintype.card V + 1) (Nat.le_succ _)
  have hchain_len : (A.heavyChain (Fintype.card V + 1) h).length < Fintype.card V + 1 := by
    have hnd := heavyChain_nodup hacyc (Fintype.card V + 1) h
    have hle : (A.heavyChain (Fintype.card V + 1) h).length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    omega
  obtain ⟨i, hi1, hi2, hgu, hgv⟩ :=
    heavyChain_adj_consecutive (Fintype.card V + 1) h u v hchain_len hu_mem hnext
  obtain ⟨j, hj1, hj2, hfu, hfv⟩ := flatMap_consecutive hh_mem i hi1 hi2 hgu hgv
  change j < A.heavyOrderList.length at hj1
  change j + 1 < A.heavyOrderList.length at hj2
  have hlen := heavyOrderList_length hacyc hsrc
  have h1 : (A.heavyOrdering hacyc hsrc).symm ⟨j, hlen ▸ hj1⟩ = u := hfu
  have h2 : (A.heavyOrdering hacyc hsrc).symm ⟨j + 1, hlen ▸ hj2⟩ = v := hfv
  have heq1 := congrArg (A.heavyOrdering hacyc hsrc) h1
  have heq2 := congrArg (A.heavyOrdering hacyc hsrc) h2
  rw [Equiv.apply_symm_apply] at heq1 heq2
  rw [← heq1, ← heq2]

/-! ## Property 2 (`prop:SymCPD_lightedge`, `main.tex:484-486`) -/

/-- Number of light edges traversed when following word `w` starting at vertex `u`. -/
def lightEdgeCount (A : ADFA V α) : V → List α → ℕ
  | _, [] => 0
  | u, c :: cs =>
    match A.step u c with
    | none => 0
    | some v => (if A.isLightEdge u c then 1 else 0) + A.lightEdgeCount v cs

@[simp]
theorem lightEdgeCount_nil (A : ADFA V α) (u : V) : A.lightEdgeCount u [] = 0 := by
  rw [lightEdgeCount]

@[simp]
theorem lightEdgeCount_cons (A : ADFA V α) (u : V) (c : α) (cs : List α) :
    A.lightEdgeCount u (c :: cs) =
      match A.step u c with
      | none => 0
      | some v => (if A.isLightEdge u c then 1 else 0) + A.lightEdgeCount v cs := by
  rw [lightEdgeCount]
  rfl

theorem lightEdgeCount_append {A : ADFA V α} {u v : V} {x y : List α}
    (hx : A.evalFrom u x = some v) :
    A.lightEdgeCount u (x ++ y) = A.lightEdgeCount u x + A.lightEdgeCount v y := by
  induction x generalizing u with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq] at hx
    subst hx
    simp
  | cons c cs ih =>
    simp only [evalFrom_cons] at hx
    cases hs : A.step u c with
    | none => simp [hs] at hx
    | some u' =>
      simp only [hs, Option.bind_some] at hx
      simp only [List.cons_append, lightEdgeCount_cons, hs, ih hx]
      exact (Nat.add_assoc _ _ _).symm

/-- Potential monotonicity along a single edge: every edge increases
`⌊log₂ π(r, ·)⌋ - ⌊log₂ π(·, W)⌋`, and every light edge increases it by at least `1`. -/
private theorem symLabel_potential_step {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V} {c : α}
    (hstep : A.step u c = some v) :
    (A.symLabel u).1 + (A.symLabel v).2 + (if A.isLightEdge u c then 1 else 0) ≤
      (A.symLabel v).1 + (A.symLabel u).2 := by
  have h1 : (A.symLabel u).1 ≤ (A.symLabel v).1 := by
    rw [symLabel_fst, symLabel_fst]
    exact Nat.log_mono_right (inPathCount_step_le hacyc hstep)
  have h2 : (A.symLabel v).2 ≤ (A.symLabel u).2 := by
    rw [symLabel_snd, symLabel_snd]
    exact Nat.log_mono_right (outPathCount_step_le hacyc hstep)
  unfold isLightEdge
  rw [hstep]
  by_cases hne : A.symLabel u = A.symLabel v
  · simp [hne]
  · simp only [decide_eq_true hne, ↓reduceIte]
    have hneq : (A.symLabel u).1 ≠ (A.symLabel v).1 ∨ (A.symLabel u).2 ≠ (A.symLabel v).2 := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext hall.1 hall.2)
    omega

/-- Potential telescoping along an arbitrary valid path `A.evalFrom u w = some v`. -/
theorem lightEdgeCount_add_potential_le {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V}
    {w : List α} (hw : A.evalFrom u w = some v) :
    A.lightEdgeCount u w + (A.symLabel u).1 + (A.symLabel v).2 ≤
      (A.symLabel v).1 + (A.symLabel u).2 := by
  induction w generalizing u with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq] at hw
    subst hw
    simp
  | cons c cs ih =>
    simp only [evalFrom_cons] at hw
    cases hs : A.step u c with
    | none => simp [hs] at hw
    | some u' =>
      simp only [hs, Option.bind_some] at hw
      have h1 := symLabel_potential_step hacyc hs
      have h2 := ih hw
      simp only [lightEdgeCount_cons, hs]
      split_ifs at h1 ⊢ <;> linarith

/-- **Property 2 (`prop:SymCPD_lightedge`, `main.tex:484-486`, sharp integer form used in
Lemma 1)**: Any directed path in a finite acyclic ADFA with unique source `r` contains at most
`2 ⌊log₂ π(r, W)⌋` light edges. -/
theorem property2_SymCPD_lightedge {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    {u v : V} {w : List α} (hw : A.evalFrom u w = some v) :
    A.lightEdgeCount u w ≤ 2 * Nat.log 2 (A.outPathCount A.start) := by
  have htel := lightEdgeCount_add_potential_le hacyc hw
  have hv1 : (A.symLabel v).1 ≤ Nat.log 2 (A.outPathCount A.start) := by
    rw [symLabel_fst]
    exact Nat.log_mono_right (inPathCount_le_outPathCount_start hacyc v)
  have hu2 : (A.symLabel u).2 ≤ Nat.log 2 (A.outPathCount A.start) := by
    rw [symLabel_snd]
    exact Nat.log_mono_right (outPathCount_le_outPathCount_start hacyc hsrc u)
  omega

/-- Real-valued form of **Property 2 (`prop:SymCPD_lightedge`, `main.tex:485`)**:
`(lightEdgeCount u w : ℝ) ≤ 2 * Real.logb 2 (π(r, W))`. -/
theorem property2_SymCPD_lightedge_real {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {u v : V} {w : List α} (hw : A.evalFrom u w = some v) :
    (A.lightEdgeCount u w : ℝ) ≤ 2 * Real.logb 2 (A.outPathCount A.start : ℝ) := by
  have hnat := property2_SymCPD_lightedge hacyc hsrc hw
  have hpos : 0 < A.outPathCount A.start := outPathCount_pos hacyc A.start
  have hlog : (Nat.log 2 (A.outPathCount A.start) : ℝ) ≤
      Real.logb 2 (A.outPathCount A.start : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (A.outPathCount A.start)) ≤ (A.outPathCount A.start : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos)]
    rwa [Real.rpow_natCast]
  have hcast : (A.lightEdgeCount u w : ℝ) ≤ 2 * (Nat.log 2 (A.outPathCount A.start) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ## Lemma 5 (`lem:PADFA:bound_light`, `main.tex:743-751`) -/

/-- Any edge `(u, c) → v` with `d_o(u) = 1` and `d_i(v) = 1` preserves both `π(r, ·)` and
`π(·, W)`, and is therefore categorized as a heavy edge by SymCPD (`main.tex:747`). -/
theorem isHeavy_of_outDeg_one_inDeg_one {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {u v : V} {c : α} (hstep : A.step u c = some v)
    (hout : A.outDeg u = 1) (hin : A.inDeg v = 1) :
    (u, c) ∈ A.heavyEdges := by
  rw [mem_heavyEdges_iff]
  refine ⟨v, hstep, ?_⟩
  have hne_start : A.start ≠ v := by
    intro hvs
    subst hvs
    have h0 : A.inDeg A.start = 0 := ((uniqueSource_iff A).mp hsrc A.start).mpr rfl
    omega
  have hin_eq : A.inEdges v = {(u, c)} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(mem_inEdges_iff A v _).mpr hstep, fun p hp ↦ ?_⟩
    have hle : (A.inEdges v).card ≤ 1 := by rw [← inDeg_eq_card_inEdges]; omega
    exact Finset.card_le_one.mp hle p hp (u, c) ((mem_inEdges_iff A v _).mpr hstep)
  have hpi_in : A.inPathCount v = A.inPathCount u := by
    rw [inPathCount_eq_pathCount, inPathCount_eq_pathCount, pathCount_backward_rec hacyc hne_start,
      hin_eq, Finset.sum_singleton]
  have hu_nsink : u ∉ A.sinks := by
    rw [mem_sinks_iff]
    push Not
    exact ⟨c, by simp [hstep]⟩
  have hout_eq : A.outEdges u = {c} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(mem_outEdges_iff A u c).mpr (by simp [hstep]), fun c' hc' ↦ ?_⟩
    have hle : (A.outEdges u).card ≤ 1 := by rw [← outDeg_eq_card_outEdges]; omega
    exact Finset.card_le_one.mp hle c' hc' c ((mem_outEdges_iff A u c).mpr (by simp [hstep]))
  have hpi_out : A.outPathCount u = A.outPathCount v := by
    rw [outPathCount_rec hacyc hu_nsink, Finset.sum_eq_single c]
    · rw [hstep]
    · intro c' _ hcne
      cases hs : A.step u c' with
      | none => rfl
      | some w =>
        have hmem : c' ∈ A.outEdges u := (mem_outEdges_iff A u c').mpr (by simp [hs])
        rw [hout_eq, Finset.mem_singleton] at hmem
        exact absurd hmem hcne
    · intro hnot; exact absurd (Finset.mem_univ c) hnot
  unfold symLabel
  rw [hpi_in, hpi_out]

/-- Every light edge either leaves a vertex in `V_{o,2}` or enters a vertex in `V_{i,2}`:
`|L| ≤ d_o(V_{o,2}) + d_i(V_{i,2})` (`main.tex:748-749`). -/
theorem lightEdges_card_le_highDeg {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    A.lightEdges.card ≤
      (∑ v ∈ A.highOutDegVertices, A.outDeg v) + (∑ v ∈ A.highInDegVertices, A.inDeg v) := by
  let E_out : Finset (V × α) := A.highOutDegVertices.biUnion fun u ↦
    (A.outEdges u).image fun c ↦ (u, c)
  let E_in : Finset (V × α) := A.highInDegVertices.biUnion fun v ↦ A.inEdges v
  have hsub : A.lightEdges ⊆ E_out ∪ E_in := by
    intro ⟨u, c⟩ huc
    obtain ⟨v, hstep, hne⟩ := (mem_lightEdges_iff A (u, c)).mp huc
    have hout_pos : 1 ≤ A.outDeg u := by
      rw [outDeg_eq_card_outEdges]
      exact Finset.card_pos.mpr ⟨c, (mem_outEdges_iff A u c).mpr (by simp [hstep])⟩
    have hin_pos : 1 ≤ A.inDeg v := by
      rw [inDeg_eq_card_inEdges]
      exact Finset.card_pos.mpr ⟨(u, c), (mem_inEdges_iff A v _).mpr hstep⟩
    rw [Finset.mem_union]
    by_cases h2out : 2 ≤ A.outDeg u
    · left
      refine Finset.mem_biUnion.mpr ⟨u, (mem_highOutDegVertices_iff A u).mpr h2out, ?_⟩
      exact Finset.mem_image.mpr ⟨c, (mem_outEdges_iff A u c).mpr (by simp [hstep]), rfl⟩
    · by_cases h2in : 2 ≤ A.inDeg v
      · right
        refine Finset.mem_biUnion.mpr ⟨v, (mem_highInDegVertices_iff A v).mpr h2in, ?_⟩
        exact (mem_inEdges_iff A v _).mpr hstep
      · exfalso
        have hout1 : A.outDeg u = 1 := by omega
        have hin1 : A.inDeg v = 1 := by omega
        have hheavy := isHeavy_of_outDeg_one_inDeg_one hacyc hsrc hstep hout1 hin1
        obtain ⟨v', hs', hl'⟩ := (mem_heavyEdges_iff A (u, c)).mp hheavy
        have hv : v' = v := Option.some.inj (hs'.symm.trans hstep)
        exact hne (hv ▸ hl')
  have hcard_out : E_out.card ≤ ∑ u ∈ A.highOutDegVertices, A.outDeg u := by
    calc E_out.card
        ≤ ∑ u ∈ A.highOutDegVertices, ((A.outEdges u).image fun c ↦ (u, c)).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ A.highOutDegVertices, A.outDeg u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
            ← outDeg_eq_card_outEdges]
  have hcard_in : E_in.card ≤ ∑ v ∈ A.highInDegVertices, A.inDeg v := by
    calc E_in.card
        ≤ ∑ v ∈ A.highInDegVertices, (A.inEdges v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ A.highInDegVertices, A.inDeg v := by
          refine Finset.sum_congr rfl fun v _ ↦ (inDeg_eq_card_inEdges A v).symm
  calc A.lightEdges.card
      ≤ (E_out ∪ E_in).card := Finset.card_le_card hsub
    _ ≤ E_out.card + E_in.card := Finset.card_union_le E_out E_in
    _ ≤ (∑ u ∈ A.highOutDegVertices, A.outDeg u) + (∑ v ∈ A.highInDegVertices, A.inDeg v) :=
        Nat.add_le_add hcard_out hcard_in

/-- **Lemma 5 (`lem:PADFA:bound_light`, `main.tex:743-751`)**: For any well-formed `$`-terminated
ADFA (in particular, any minADFA) accepting `k = A.languageCard` strings, the number of SymCPD
light edges satisfies `|L| ≤ 4k` (`|L| ∈ O(k)`). -/
theorem lemma5_bound_light {A : ADFA V α} {endSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) :
    A.lightEdges.card ≤ 4 * A.languageCard := by
  have h1 := lightEdges_card_le_highDeg hwf.acyclic hwf.uniqueSource
  have ⟨h2, h3⟩ := lemma4_bound_deg hwf hend
  omega

end ADFA

end Papers.arxiv_2410_07602
