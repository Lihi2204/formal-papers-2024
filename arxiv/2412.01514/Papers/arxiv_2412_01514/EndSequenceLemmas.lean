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

public import PaperLib.Combinatorics.Digraph.StarComb
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2412_01514.EndDegree

/-!
# End-Exhausting Sequences and Combined End Degree

Foundational definitions, Proposition `\label{prop:exhaust_sequence_exist}`, and end-separation
properties from Section 5 (`\label{sec:endsequence}`) of Matthias Hamann and Karl Heuer,
*"An end degree for digraphs"* (`arXiv:2412.01514v2`). Example `\label{ex:combDegree}` is in
`Papers.«arxiv-2412.01514».ExampleCombDegree`.

## Main declarations

- `Papers.«arxiv-2412.01514».IsExhaustingSequence` and
  `Papers.«arxiv-2412.01514».prop_exhaust_sequence_exist`:
  Definition of `ω`-exhausting sequences and Proposition `\label{prop:exhaust_sequence_exist}`.
- `Papers.«arxiv-2412.01514».SeparatesEnds`,
  `Papers.«arxiv-2412.01514».SeparatesSetFromEnds`,
  `Papers.«arxiv-2412.01514».strictlyDominatedRayEnds`,
  `Papers.«arxiv-2412.01514».dominatingVertices`,
  `Papers.«arxiv-2412.01514».combinedInDegree`, and
  `Papers.«arxiv-2412.01514».exhaustingLimitInf`:
  End-to-end and set-to-end separation, `ω⁻`, `dom(ω)`, `Δ⁻(ω)`, and `K(ω)`.

-/

@[expose] public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section Helpers
variable {V : Type*}

private lemma liminf_enat_const (c : ℕ∞) :
    Filter.liminf (fun _ : ℕ ↦ c) Filter.atTop = c :=
  Filter.liminf_const c

private lemma le_liminf_enat_of_eventually {f : ℕ → ℕ∞} {c : ℕ∞}
    (h : ∀ᶠ i in Filter.atTop, c ≤ f i) :
    c ≤ Filter.liminf f Filter.atTop :=
  Filter.le_liminf_of_le (by isBoundedDefault) h

private lemma liminf_enat_le_of_frequently {f : ℕ → ℕ∞} {c : ℕ∞}
    (h : ∃ᶠ i in Filter.atTop, f i ≤ c) :
    Filter.liminf f Filter.atTop ≤ c :=
  Filter.liminf_le_of_frequently_le h (by isBoundedDefault)

lemma exists_subseq_card_eq_of_liminf_lt_top {U : ℕ → Finset V}
    (hlt : Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop < ⊤) :
    ∃ (k : ℕ) (φ : ℕ → ℕ),
      ((k : ℕ∞) = Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop) ∧
      StrictMono φ ∧ ∀ i : ℕ, (U (φ i)).card = k := by
  let L := Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop
  have hL_lt : L < ⊤ := hlt
  lift L to ℕ using hL_lt.ne with k hk
  have hfreq : ∃ᶠ i in Filter.atTop, ((U i).card : ℕ∞) ≤ k := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ i in Filter.atTop, ((k + 1 : ℕ) : ℕ∞) ≤ ((U i).card : ℕ∞) := by
      refine hnot.mono fun i hi ↦ ?_
      exact Order.add_one_le_of_lt (lt_of_not_ge hi)
    have hle := le_liminf_enat_of_eventually hev
    change ((k + 1 : ℕ) : ℕ∞) ≤ L at hle
    rw [← hk] at hle
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)
  have hfreq2 : ∃ᶠ i in Filter.atTop, (U i).card ≤ k :=
    hfreq.mono fun i hi ↦ Nat.cast_le.mp hi
  obtain ⟨ψ, hψ_mono, hψ_le⟩ := Filter.extraction_of_frequently_atTop hfreq2
  let c : ℕ → ℕ := fun n ↦ (U (ψ n)).card
  have hc_lt : ∀ n, c n < k + 1 := fun n ↦ Nat.lt_succ_of_le (hψ_le n)
  obtain ⟨m, hm_inf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨c n, hc_lt n⟩ : Fin (k + 1)))
  have hm_set_inf : ((fun n ↦ (⟨c n, hc_lt n⟩ : Fin (k + 1))) ⁻¹' {m}).Infinite :=
    Set.infinite_coe_iff.mp hm_inf
  have hfreq_m : ∃ᶠ n in Filter.atTop, c n = m.1 :=
    Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn_mem, hn_gt⟩ := (hm_set_inf.sdiff (Set.finite_le_nat N)).nonempty
      exact ⟨n, le_of_lt (not_le.mp hn_gt), congrArg Fin.val hn_mem⟩
  obtain ⟨θ, hθ_mono, hθ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq_m
  refine ⟨m.1, ψ ∘ θ, ?_, hψ_mono.comp hθ_mono, hθ_eq⟩
  have hle1 : (k : ℕ∞) ≤ (m.1 : ℕ∞) := by
    rw [hk]
    refine liminf_enat_le_of_frequently ?_
    rw [Filter.frequently_atTop]
    intro N
    exact ⟨(ψ ∘ θ) N, (hψ_mono.comp hθ_mono).id_le N, Nat.cast_le.mpr (le_of_eq (hθ_eq N))⟩
  have hm_eq : m.1 = k := le_antisymm (Nat.lt_succ_iff.mp m.2) (Nat.cast_le.mp hle1)
  rw [hm_eq, hk]

lemma isRay_startVertex_iff {D : Digraph V} (r : ParamRay D) (v₀ : V) :
    (v₀ ∈ r.toSubgraph.verts ∧ r.toSubgraph.inNeighborSet v₀ = ∅) ↔ v₀ = r 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, rfl⟩, hin⟩
    cases k with
    | zero => rfl
    | succ m =>
      have hmem : r m ∈ r.toSubgraph.inNeighborSet (r (m + 1)) := ⟨m, rfl, rfl⟩
      rw [hin] at hmem
      exact False.elim hmem
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ?_⟩
    ext u
    simp only [Subgraph.inNeighborSet_def, ParamRay.toSubgraph_adj, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun n _ h ↦ Nat.succ_ne_zero n (r.injective' h)

lemma reachableAvoiding_to_reflTransGen_deleteVertices {D : Digraph V} {S : Set V}
    {a b : V} (h : TauCeti.ReachableAvoiding D.AdjHom S a b) :
    ReflTransGen (Subgraph.deleteVertices D S).Adj a b := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  rcases TauCeti.reachableAvoiding_def.mp h with ⟨w, hwS⟩
  clear h
  induction w with
  | nil => exact .refl
  | @cons a b w' hadj ih =>
    have haS : a ∉ S := fun ha ↦ hwS a (by simp) ha
    have hbS : b ∉ S := fun hb ↦ hwS b (by simp) hb
    have hrest_avoid : ∀ v ∈ w'.vertices, v ∉ S := fun v hv ↦ hwS v (by simp [hv])
    exact (ih hrest_avoid).tail ⟨haS, hbS, hadj.down⟩

lemma exists_paramRay_tail_disjoint_finite {D : Digraph V} (r : ParamRay D)
    {S : Set V} (hS : S.Finite) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ Disjoint (r.toSubgraph.rayTail (r k)).verts S := by
  classical
  have hpre : {t : ℕ | r t ∈ S}.Finite := hS.preimage r.injective'.injOn
  obtain ⟨Sf, hSf⟩ := hpre.exists_finset_coe
  let k := max k₀ (Sf.sup id + 1)
  refine ⟨k, le_max_left _ _, ?_⟩
  rw [ParamRay.rayTail_eq, Set.disjoint_left]
  rintro _ ⟨m, rfl⟩ hmS
  have hm_mem : m + k ∈ Sf := Finset.mem_coe.mp (by rw [hSf]; exact hmS)
  have hm_le : m + k ≤ Sf.sup id := Finset.le_sup (f := id) hm_mem
  have hk_gt : Sf.sup id < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  omega

/-- Prefix subdipath of `p` up to index `k`. -/
def paramDipathTake {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1)) :
    ParamDipath D where
  len := k.1
  toFun i := p.toFun ⟨i.1, by omega⟩
  injective' i j hij := Fin.ext (by
    have := congrArg Fin.val (p.injective' hij); dsimp at this; omega)
  adj' i := p.adj' ⟨i.1, by omega⟩

@[simp] lemma paramDipathTake_len {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1)) :
    (paramDipathTake p k).len = k.1 := rfl

@[simp] lemma paramDipathTake_toFun {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1))
    (i : Fin (k.1 + 1)) :
    (paramDipathTake p k).toFun i = p.toFun ⟨i.1, by omega⟩ := rfl

@[simp] lemma paramDipathTake_startVertex {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathTake p k).startVertex = p.startVertex := rfl

@[simp] lemma paramDipathTake_endVertex {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathTake p k).endVertex = p.toFun k :=
  congrArg p.toFun (Fin.ext rfl)

lemma paramDipathTake_toSubgraph_le {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathTake p k).toSubgraph ≤ p.toSubgraph := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; dsimp [paramDipathTake] at i; exact ⟨⟨i.1, by omega⟩, rfl⟩
  · rintro _ _ ⟨i, rfl, rfl⟩; dsimp [paramDipathTake] at i; exact ⟨⟨i.1, by omega⟩, rfl, rfl⟩

/-- Suffix subdipath of `p` starting at index `k`. -/
def paramDipathDrop {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1)) :
    ParamDipath D where
  len := p.len - k.1
  toFun i := p.toFun ⟨k.1 + i.1, by omega⟩
  injective' i j hij := Fin.ext (by
    have := congrArg Fin.val (p.injective' hij); dsimp at this; omega)
  adj' i := p.adj' ⟨k.1 + i.1, by omega⟩

@[simp] lemma paramDipathDrop_len {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1)) :
    (paramDipathDrop p k).len = p.len - k.1 := rfl

@[simp] lemma paramDipathDrop_toFun {D : Digraph V} (p : ParamDipath D) (k : Fin (p.len + 1))
    (i : Fin (p.len - k.1 + 1)) :
    (paramDipathDrop p k).toFun i = p.toFun ⟨k.1 + i.1, by omega⟩ := rfl

@[simp] lemma paramDipathDrop_startVertex {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathDrop p k).startVertex = p.toFun k :=
  congrArg p.toFun (Fin.ext (Nat.add_zero k.1))

@[simp] lemma paramDipathDrop_endVertex {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathDrop p k).endVertex = p.endVertex :=
  congrArg p.toFun (Fin.ext (by dsimp [Fin.last]; omega))

lemma paramDipathDrop_toSubgraph_le {D : Digraph V} (p : ParamDipath D)
    (k : Fin (p.len + 1)) :
    (paramDipathDrop p k).toSubgraph ≤ p.toSubgraph := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; dsimp [paramDipathDrop] at i; exact ⟨⟨k.1 + i.1, by omega⟩, rfl⟩
  · rintro _ _ ⟨i, rfl, rfl⟩; dsimp [paramDipathDrop] at i; exact ⟨⟨k.1 + i.1, by omega⟩, rfl, rfl⟩

/-- Prepend a finite dipath `p` ending at `r m` to the tail of `r` from `m`. -/
def prependDipathToParamRay {D : Digraph V} (p : ParamDipath D) (r : ParamRay D)
    (m : ℕ) (hpend : p.endVertex = r m)
    (hdisj : p.toSubgraph.verts ∩ (r.toSubgraph.rayTail (r m)).verts = {r m}) :
    ParamRay D where
  toFun n := if h : n ≤ p.len then p.toFun ⟨n, Nat.lt_succ_of_le h⟩ else r (m + (n - p.len))
  injective' := by
    have hmem_tail : ∀ d, r (m + d) ∈ (r.toSubgraph.rayTail (r m)).verts := fun d ↦ by
      rw [ParamRay.rayTail_eq]; exact ⟨d, by ring_nf⟩
    intro a b hab; dsimp at hab
    by_cases ha : a ≤ p.len <;> by_cases hb : b ≤ p.len <;> simp only [ha, hb, ↓reduceDIte] at hab
    · exact congrArg Fin.val (p.injective' hab)
    · have hin : p.toFun ⟨a, Nat.lt_succ_of_le ha⟩ ∈ ({r m} : Set V) := by
        rw [← hdisj]; exact ⟨⟨⟨a, Nat.lt_succ_of_le ha⟩, rfl⟩, hab ▸ hmem_tail _⟩
      rw [mem_singleton_iff, ← hpend] at hin
      have ha_eq := congrArg Fin.val (p.injective' hin); dsimp [Fin.last] at ha_eq
      have hpa : p.toFun ⟨a, Nat.lt_succ_of_le ha⟩ = r m :=
        (congrArg p.toFun (Fin.ext ha_eq)).trans hpend
      have := r.injective' (hpa.symm.trans hab); omega
    · have hin : p.toFun ⟨b, Nat.lt_succ_of_le hb⟩ ∈ ({r m} : Set V) := by
        rw [← hdisj]; exact ⟨⟨⟨b, Nat.lt_succ_of_le hb⟩, rfl⟩, hab.symm ▸ hmem_tail _⟩
      rw [mem_singleton_iff, ← hpend] at hin
      have hb_eq := congrArg Fin.val (p.injective' hin); dsimp [Fin.last] at hb_eq
      have hpb : p.toFun ⟨b, Nat.lt_succ_of_le hb⟩ = r m :=
        (congrArg p.toFun (Fin.ext hb_eq)).trans hpend
      have := r.injective' (hpb.symm.trans hab.symm); omega
    · have := r.injective' hab; omega
  adj' := by
    intro n
    by_cases h1 : n ≤ p.len
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : n + 1 ≤ p.len
      · simp only [h2, ↓reduceDIte]; exact p.adj' ⟨n, by omega⟩
      · have hn : n = p.len := by omega
        simp only [h2, ↓reduceDIte]
        have hleft : p.toFun ⟨n, Nat.lt_succ_of_le h1⟩ = p.endVertex :=
          congrArg p.toFun (Fin.ext (show n = p.len from hn))
        rw [hleft, hpend, show m + (n + 1 - p.len) = m + 1 by omega]
        exact r.adj' m
    · have h2 : ¬(n + 1 ≤ p.len) := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [show m + (n + 1 - p.len) = m + (n - p.len) + 1 by omega]
      exact r.adj' (m + (n - p.len))

@[simp] lemma prependDipathToParamRay_apply {D : Digraph V} (p : ParamDipath D) (r : ParamRay D)
    (m : ℕ) (hpend : p.endVertex = r m)
    (hdisj : p.toSubgraph.verts ∩ (r.toSubgraph.rayTail (r m)).verts = {r m}) (n : ℕ) :
    prependDipathToParamRay p r m hpend hdisj n =
      if h : n ≤ p.len then p.toFun ⟨n, Nat.lt_succ_of_le h⟩ else r (m + (n - p.len)) :=
  rfl

lemma prependDipathToParamRay_verts_sub {D : Digraph V} (p : ParamDipath D)
    (r : ParamRay D) (m : ℕ) (hpend : p.endVertex = r m)
    (hdisj : p.toSubgraph.verts ∩ (r.toSubgraph.rayTail (r m)).verts = {r m}) :
    (prependDipathToParamRay p r m hpend hdisj).toSubgraph.verts ⊆
      p.toSubgraph.verts ∪ (r.toSubgraph.rayTail (r m)).verts := by
  rintro _ ⟨n, rfl⟩
  dsimp [prependDipathToParamRay]
  by_cases hn : n ≤ p.len
  · simp only [hn, ↓reduceDIte]; exact Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩
  · simp only [hn, ↓reduceDIte]; right; rw [ParamRay.rayTail_eq]; exact ⟨n - p.len, by ring_nf⟩

lemma prependDipathToParamRay_mem_end {D : Digraph V} (p : ParamDipath D)
    (r : ParamRay D) (m : ℕ) (hpend : p.endVertex = r m)
    (hdisj : p.toSubgraph.verts ∩ (r.toSubgraph.rayTail (r m)).verts = {r m}) :
    End.mk (prependDipathToParamRay p r m hpend hdisj).toSubgraph
      (.inl (prependDipathToParamRay p r m hpend hdisj).isRay_toSubgraph) =
      End.mk r.toSubgraph (.inl r.isRay_toSubgraph) := by
  let q := prependDipathToParamRay p r m hpend hdisj
  have htail_eq : q.toSubgraph.rayTail (q p.len) = r.toSubgraph.rayTail (r m) := by
    rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]
    congr 1; ext n
    dsimp [q, prependDipathToParamRay]
    by_cases h : n + p.len ≤ p.len
    · simp only [h, ↓reduceDIte]
      have hn0 : n = 0 := by omega
      subst hn0
      have heq1 : p.toFun ⟨0 + p.len, by omega⟩ = p.endVertex :=
        congrArg p.toFun (Fin.ext (by simp))
      have heq2 : r (0 + m) = r m := congrArg r.toFun (Nat.zero_add m)
      exact heq1.trans (hpend.trans heq2.symm)
    · simp only [h, ↓reduceDIte]; exact congrArg r (by omega)
  have h1 := End.rayTail_mk q.isRay_toSubgraph (⟨p.len, rfl⟩ : q p.len ∈ q.toSubgraph.verts)
  have h2 := End.rayTail_mk r.isRay_toSubgraph (⟨m, rfl⟩ : r m ∈ r.toSubgraph.verts)
  rw [← h1, ← h2]
  have hsub : (⟨q.toSubgraph.rayTail (q p.len),
      .inl (q.toSubgraph.isRay_rayTail q.isRay_toSubgraph ⟨p.len, rfl⟩)⟩ :
      {H : Subgraph D // H.IsRay ∨ H.IsAntiRay}) =
    ⟨r.toSubgraph.rayTail (r m),
      .inl (r.toSubgraph.isRay_rayTail r.isRay_toSubgraph ⟨m, rfl⟩)⟩ :=
    Subtype.ext htail_eq
  exact congrArg (Quotient.mk (raySetoid D)) hsub

lemma exists_ray_starting_at_of_walk_to_ray {D : Digraph V} {H : Subgraph D}
    {a b : V} (ha : a ∈ H.verts) (hrt : ReflTransGen H.Adj a b)
    (r : ParamRay D) (hb : b ∈ r.toSubgraph.verts) :
    ∃ (q : ParamRay D) (m : ℕ),
      q 0 = a ∧
      q.toSubgraph.verts ⊆ H.verts ∪ (r.toSubgraph.rayTail (r m)).verts ∧
      End.mk q.toSubgraph (.inl q.isRay_toSubgraph) =
        End.mk r.toSubgraph (.inl r.isRay_toSubgraph) := by
  classical
  obtain ⟨p, hpH, hps, hpe⟩ := Subgraph.exists_paramDipath_of_reflTransGen ha hrt
  let s : Finset (Fin (p.len + 1)) :=
    Finset.univ.filter fun i ↦ p.toFun i ∈ r.toSubgraph.verts
  have hs : s.Nonempty := by
    refine ⟨Fin.last p.len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change p.endVertex ∈ r.toSubgraph.verts; rw [hpe]; exact hb
  let k := s.min' hs
  have hk_mem : p.toFun k ∈ r.toSubgraph.verts :=
    (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  rcases hk_mem with ⟨m, hm⟩
  have hbefore : ∀ i : Fin (p.len + 1), i < k → p.toFun i ∉ r.toSubgraph.verts := fun i hik hiR ↦
    not_lt_of_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩)) hik
  let p' := paramDipathTake p k
  have hp'_end : p'.endVertex = r m := hm.symm
  have hdisj : p'.toSubgraph.verts ∩ (r.toSubgraph.rayTail (r m)).verts = {r m} := by
    ext v
    simp only [ParamDipath.toSubgraph_verts, mem_inter_iff, Set.mem_range, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hv_tail⟩
      have hvR : p'.toFun i ∈ r.toSubgraph.verts := (r.toSubgraph.rayTail_le (r m)).1 hv_tail
      by_cases hik : i.1 < k.1
      · exact (hbefore ⟨i.1, by omega⟩ (Fin.lt_def.mpr hik) hvR).elim
      · have hi_eq : i = Fin.last p'.len := Fin.ext (by dsimp [p', paramDipathTake] at *; omega)
        subst hi_eq; exact hp'_end
    · rintro rfl
      refine ⟨⟨Fin.last p'.len, hp'_end⟩, ?_⟩
      rw [ParamRay.rayTail_eq]; exact ⟨0, by simp⟩
  let q := prependDipathToParamRay p' r m hp'_end hdisj
  refine ⟨q, m, ?_, ?_, prependDipathToParamRay_mem_end p' r m hp'_end hdisj⟩
  · dsimp [q, prependDipathToParamRay]; exact hps
  · exact (prependDipathToParamRay_verts_sub p' r m hp'_end hdisj).trans
      (Set.union_subset_union_left _ ((paramDipathTake_toSubgraph_le p k).1.trans hpH.1))

lemma exists_abDipath_of_walk {D : Digraph V} {H : Subgraph D} {A B : Set V}
    {a b : V} (haA : a ∈ A) (haH : a ∈ H.verts) (hbB : b ∈ B) (hrt : ReflTransGen H.Adj a b) :
    ∃ P : Subgraph D, P.IsABDipath A B ∧ P ≤ H := by
  classical
  obtain ⟨p, hpH, hps, hpe⟩ := Subgraph.exists_paramDipath_of_reflTransGen haH hrt
  let sA : Finset (Fin (p.len + 1)) := Finset.univ.filter fun i ↦ p.toFun i ∈ A
  have hsA : sA.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change p.startVertex ∈ A; rw [hps]; exact haA
  let k₁ := sA.max' hsA
  have hk₁A : p.toFun k₁ ∈ A := (Finset.mem_filter.mp (Finset.max'_mem sA hsA)).2
  let p₁ := paramDipathDrop p k₁
  let sB : Finset (Fin (p₁.len + 1)) := Finset.univ.filter fun i ↦ p₁.toFun i ∈ B
  have hsB : sB.Nonempty := by
    refine ⟨Fin.last p₁.len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : p₁.toFun (Fin.last p₁.len) = p.endVertex := by
      change p.toFun ⟨k₁.1 + (Fin.last p₁.len).1, _⟩ = p.toFun (Fin.last p.len)
      congr 1; ext; dsimp [p₁, paramDipathDrop, Fin.last]; omega
    rw [heq, hpe]; exact hbB
  let k₂ := sB.min' hsB
  have hk₂B : p₁.toFun k₂ ∈ B := (Finset.mem_filter.mp (Finset.min'_mem sB hsB)).2
  let p₂ := paramDipathTake p₁ k₂
  have hp₂s : p₂.startVertex ∈ A := by
    have heq : p₂.startVertex = p.toFun k₁ := by
      change p.toFun ⟨k₁.1 + 0, _⟩ = p.toFun k₁
      congr 1
    rwa [heq]
  have hp₂e : p₂.endVertex ∈ B := by
    have heq : p₂.endVertex = p₁.toFun k₂ := by
      change p₁.toFun ⟨(Fin.last p₂.len).1, _⟩ = p₁.toFun k₂
      congr 1
    rwa [heq]
  refine ⟨p₂.toSubgraph, ⟨p₂, rfl, hp₂s, hp₂e, fun i hi0 hil ↦ ⟨?_, ?_⟩⟩,
    (paramDipathTake_toSubgraph_le p₁ k₂).trans
      ((paramDipathDrop_toSubgraph_le p k₁).trans hpH)⟩
  · intro hiA
    let idx : Fin (p.len + 1) := ⟨k₁.1 + i.1, by
      have := i.2; dsimp [p₂, paramDipathTake, p₁, paramDipathDrop] at this; omega⟩
    have hidxA : idx ∈ sA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩
    have hle := Finset.le_max' sA idx hidxA
    have hi_pos : 0 < i.1 := Fin.pos_of_ne_zero hi0
    have hval := Fin.le_def.mp hle; dsimp [idx] at hval; omega
  · intro hiB
    let idx : Fin (p₁.len + 1) := ⟨i.1, by
      have := i.2; dsimp [p₂, paramDipathTake] at this; omega⟩
    have hidxB : idx ∈ sB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB⟩
    have hle := Finset.min'_le sB idx hidxB
    have hi_lt : i.1 < k₂.1 := by
      have : i.1 ≠ k₂.1 := fun h ↦ hil (Fin.ext h)
      have := i.2; dsimp [p₂, paramDipathTake] at this; omega
    have hval := Fin.le_def.mp hle; dsimp [idx] at hval; omega

end Helpers

/-! ### 1. Exhausting Sequences and Existence Characterization
(`\label{prop:exhaust_sequence_exist}`) -/

section ExhaustingSequences
variable {V : Type*} {D : Digraph V}

/-- A sequence `(U_i)_{i ∈ ℕ}` of finite vertex sets is `ω`-exhausting if every ray in `ω`
meets some `U_i` and, whenever a ray in `ω` meets `U_i`, it also meets `U_{i + 1}`. -/
def IsExhaustingSequence (ω : D.End) (U : ℕ → Finset V) : Prop :=
  (∀ R ∈ ω.rays, ∃ i : ℕ, (R.verts ∩ (U i : Set V)).Nonempty) ∧
    (∀ R ∈ ω.rays, ∀ i : ℕ,
      (R.verts ∩ (U i : Set V)).Nonempty → (R.verts ∩ (U (i + 1) : Set V)).Nonempty)

/-- Definitional unfolding of `IsExhaustingSequence`. -/
lemma isExhaustingSequence_def (ω : D.End) (U : ℕ → Finset V) :
    IsExhaustingSequence ω U ↔
      (∀ R ∈ ω.rays, ∃ i : ℕ, (R.verts ∩ (U i : Set V)).Nonempty) ∧
        (∀ R ∈ ω.rays, ∀ i : ℕ,
          (R.verts ∩ (U i : Set V)).Nonempty → (R.verts ∩ (U (i + 1) : Set V)).Nonempty) :=
  .rfl

/-- If `(U_i)` is `ω`-exhausting and a ray `R ∈ ω.rays` meets `U_i`, then `R` meets `U_j` for
every `j ≥ i`. -/
theorem IsExhaustingSequence.mem_of_le {ω : D.End} {U : ℕ → Finset V}
    (hU : IsExhaustingSequence ω U) {R : Subgraph D} (hR : R ∈ ω.rays) {i j : ℕ}
    (hi : (R.verts ∩ (U i : Set V)).Nonempty) (hij : i ≤ j) :
    (R.verts ∩ (U j : Set V)).Nonempty := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact hi
  | succ d ih => exact hU.2 R hR (i + d) (ih (Nat.le_add_right i d))

/-- Passing to a strictly increasing subsequence preserves the `ω`-exhausting property. -/
theorem IsExhaustingSequence.comp_strictMono {ω : D.End} {U : ℕ → Finset V}
    (hU : IsExhaustingSequence ω U) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsExhaustingSequence ω (U ∘ φ) := by
  refine ⟨fun R hR ↦ ?_, fun R hR i hi ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hU.1 R hR
    exact ⟨i, hU.mem_of_le hR hi (hφ.id_le i)⟩
  · exact hU.mem_of_le hR hi (le_of_lt (hφ (Nat.lt_succ_self i)))

/-- **Proposition 5.1 (`\label{prop:exhaust_sequence_exist}`)**: Let `ω` be an end of a digraph
`D` containing at least one ray. There exists an `ω`-exhausting sequence if and only if `ω`
contains at most countably many pairwise vertex-disjoint rays (`ω.IsInCountable`). -/
theorem prop_exhaust_sequence_exist {ω : D.End} (hω : ω.rays.Nonempty) :
    (∃ U : ℕ → Finset V, IsExhaustingSequence ω U) ↔ ω.IsInCountable := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩ ℱ hℱ_sub hℱ_disj
    choose idx hidx using fun R : ℱ ↦ hU.1 R.1 (hℱ_sub R.2)
    choose v hv using fun R : ℱ ↦ hidx R
    let φ : ℱ → Σ i : ℕ, U i := fun R ↦ ⟨idx R, ⟨v R, Finset.mem_coe.mp (hv R).2⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro R₁ R₂ heq
      by_contra hne
      have hidx_eq : idx R₁ = idx R₂ := congrArg Sigma.fst heq
      have hv_eq : v R₁ = v R₂ := by
        have h1 : (φ R₁).2.1 = v R₁ := rfl
        have h2 : (φ R₂).2.1 = v R₂ := rfl
        rw [← h1, ← h2, heq]
      exact Set.disjoint_left.mp (hℱ_disj R₁.2 R₂.2 (fun h ↦ hne (Subtype.ext h)))
        (hv R₁).1 (hv_eq ▸ (hv R₂).1)
    have hcnt_coe : Countable ℱ := Function.Injective.countable hφ_inj
    exact Set.countable_coe_iff.mp hcnt_coe
  · intro hcount
    let Fam : Set (Set (Subgraph D)) :=
      {ℱ | ℱ ⊆ ω.rays ∧ ℱ.Pairwise Subgraph.VertexDisjoint}
    have hzorn : ∃ ℛ, Maximal (· ∈ Fam) ℛ := by
      refine zorn_subset Fam fun c hc_sub hc_chain ↦ ?_
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun ℱ hℱ ↦ Set.subset_sUnion_of_mem hℱ⟩
      · rintro R ⟨ℱ, hℱc, hRℱ⟩; exact (hc_sub hℱc).1 hRℱ
      · rintro R₁ ⟨ℱ₁, hℱ₁, hR₁⟩ R₂ ⟨ℱ₂, hℱ₂, hR₂⟩ hne
        rcases hc_chain.total hℱ₁ hℱ₂ with hle | hle
        · exact (hc_sub hℱ₂).2 (hle hR₁) hR₂ hne
        · exact (hc_sub hℱ₁).2 hR₁ (hle hR₂) hne
    obtain ⟨ℛ, hℛ_max⟩ := hzorn
    obtain ⟨hℛ_sub, hℛ_disj⟩ := hℛ_max.1
    have hℛ_ne : ℛ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨R₀, hR₀⟩ := hω
      have hmem : {R₀} ∈ Fam :=
        ⟨Set.singleton_subset_iff.mpr hR₀, Set.pairwise_singleton _ _⟩
      have hsub := hℛ_max.2 hmem (by rw [hempty]; exact Set.empty_subset _)
      rw [hempty, Set.subset_empty_iff] at hsub
      exact Set.singleton_ne_empty R₀ hsub
    have hℛ_cnt : ℛ.Countable := hcount ℛ hℛ_sub hℛ_disj
    have : Nonempty ℛ := hℛ_ne.to_subtype
    have : Countable ℛ := Set.countable_coe_iff.mpr hℛ_cnt
    obtain ⟨f, hf_surj⟩ := exists_surjective_nat ℛ
    let r : ℕ → ParamRay D := fun i ↦ (paramRayEquiv D).symm ⟨(f i).1, (hℛ_sub (f i).2).1⟩
    have hr_eq : ∀ i : ℕ, (r i).toSubgraph = (f i).1 := fun i ↦
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨(f i).1, (hℛ_sub (f i).2).1⟩)
    let U : ℕ → Finset V := fun k ↦
      (Finset.range (k + 1)).biUnion fun i ↦ (Finset.range (k + 1)).image fun j ↦ r i j
    refine ⟨U, fun R hR ↦ ?_, fun R _ i ⟨v, hvR, hvU⟩ ↦ ?_⟩
    · have hmeet : ∃ H ∈ ℛ, (R.verts ∩ H.verts).Nonempty := by
        by_contra hno; push Not at hno
        have hnot_mem : R ∉ ℛ := fun hRℛ ↦ by
          obtain ⟨v, hv⟩ := hR.1.1.1
          exact Set.not_nonempty_iff_eq_empty.mpr (hno R hRℛ) ⟨v, hv, hv⟩
        have hins : insert R ℛ ∈ Fam := by
          refine ⟨Set.insert_subset hR hℛ_sub, ?_⟩
          rintro A (rfl | hA) B (rfl | hB) hne
          · exact (hne rfl).elim
          · exact Set.disjoint_iff_inter_eq_empty.mpr (hno B hB)
          · exact (Set.disjoint_iff_inter_eq_empty.mpr (hno A hA)).symm
          · exact hℛ_disj hA hB hne
        have hsub := hℛ_max.2 hins (Set.subset_insert R ℛ)
        exact hnot_mem (hsub (Set.mem_insert R ℛ))
      obtain ⟨H, hHℛ, v, hvR, hvH⟩ := hmeet
      obtain ⟨i, hi⟩ := hf_surj ⟨H, hHℛ⟩
      have hv_ri : v ∈ (r i).toSubgraph.verts := by rw [hr_eq i, hi]; exact hvH
      rcases hv_ri with ⟨j, rfl⟩
      refine ⟨max i j, r i j, hvR, Finset.mem_coe.mpr ?_⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    · refine ⟨v, hvR, Finset.mem_coe.mpr ?_⟩
      have hsub : U i ⊆ U (i + 1) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hz'⟩
        rcases Finset.mem_image.mp hz' with ⟨b, hb, rfl⟩
        rw [Finset.mem_range] at ha hb
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩
      exact hsub (Finset.mem_coe.mp hvU)

end ExhaustingSequences

/-! ### 2. End Separation, Dominating Vertices, and Combined End Degree -/

section CombinedEndDegree
variable {V : Type*}

/-- A vertex set `S : Set V` separates a set of ends `X` from a set of ends `Y` in `D` if for
every `ω ∈ Y` and every ray `R ∈ ω.rays`, there exists a tail `R.rayTail x` of `R` such that
every ray belonging to an end in `X` whose starting vertex lies in `V(R.rayTail x)` meets `S`. -/
def SeparatesEnds (D : Digraph V) (X Y : Set D.End) (S : Set V) : Prop :=
  ∀ ω ∈ Y, ∀ R ∈ ω.rays, ∃ x ∈ R.verts,
    ∀ η ∈ X, ∀ P ∈ η.rays,
      (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
      (P.verts ∩ S).Nonempty

/-- A vertex set `S : Set V` separates a vertex set `W : Set V` from a set of ends `Y` in `D` if
for every `ω ∈ Y` and every ray `R ∈ ω.rays`, there exists a tail `R.rayTail x` of `R` such
that every `V(R.rayTail x)`--`W` dipath meets `S`. -/
def SeparatesSetFromEnds (D : Digraph V) (W : Set V) (Y : Set D.End) (S : Set V) : Prop :=
  ∀ ω ∈ Y, ∀ R ∈ ω.rays, ∃ x ∈ R.verts,
    SeparatesVertices D (R.rayTail x).verts W S

/-- The set `ω⁻ := {η < ω | 1 ≤ d⁻(η)}` of ends strictly dominated by `ω` that contain at
least one ray. -/
noncomputable def strictlyDominatedRayEnds {D : Digraph V} (ω : D.End) : Set D.End :=
  {η | η < ω ∧ 1 ≤ η.inDegree}

/-- The set `dom(ω)` of vertices dominating `ω`: vertices `v` such that `ω` contains a ray and
for every `R ∈ ω.rays` there exist an infinite `v`--`R` fan and an `R`--`{v}` dipath. -/
def dominatingVertices {D : Digraph V} (ω : D.End) : Set V :=
  {v | ω.rays.Nonempty ∧ ∀ R ∈ ω.rays,
    (∃ ℱ, IsInfiniteFan D v R.verts ℱ) ∧ ∃ P : Subgraph D, P.IsABDipath R.verts {v}}

/-- Definitional unfolding of `dominatingVertices`. -/
lemma dominatingVertices_def {D : Digraph V} (ω : D.End) :
    dominatingVertices ω =
      {v | ω.rays.Nonempty ∧ ∀ R ∈ ω.rays,
        (∃ ℱ, IsInfiniteFan D v R.verts ℱ) ∧ ∃ P : Subgraph D, P.IsABDipath R.verts {v}} :=
  rfl

/-- The combined in-degree `Δ⁻(ω)` of an end `ω` in `ℕ∞`, defined as `d⁻(ω)` plus the minimum
extended cardinality of a vertex set separating `ω⁻ ∪ dom(ω)` from `{ω}`. -/
noncomputable def combinedInDegree {D : Digraph V} (ω : D.End) : ℕ∞ :=
  ω.inDegree +
    ⨅ (S : Set V) (_ : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S ∧
      SeparatesSetFromEnds D (dominatingVertices ω) {ω} S), S.encard

/-- Definitional unfolding of `combinedInDegree`. -/
lemma combinedInDegree_def {D : Digraph V} (ω : D.End) :
    combinedInDegree ω =
      ω.inDegree +
        ⨅ (S : Set V) (_ : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S ∧
          SeparatesSetFromEnds D (dominatingVertices ω) {ω} S), S.encard :=
  rfl

/-- The exhausting-sequence infimum `K(ω)` in `ℕ∞`, defined as the infimum of
`liminf_{i → ∞} |U_i|` over all `ω`-exhausting sequences `(U_i)_{i ∈ ℕ}`. -/
noncomputable def exhaustingLimitInf {D : Digraph V} (ω : D.End) : ℕ∞ :=
  ⨅ (U : ℕ → Finset V) (_ : IsExhaustingSequence ω U),
    Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop

/-- Definitional unfolding of `exhaustingLimitInf`. -/
lemma exhaustingLimitInf_def {D : Digraph V} (ω : D.End) :
    exhaustingLimitInf ω =
      ⨅ (U : ℕ → Finset V) (_ : IsExhaustingSequence ω U),
        Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop :=
  rfl

lemma separatesEnds_of_lt {D : Digraph V} {μ η : D.End}
    (hμ : μ.rays.Nonempty) (hlt : μ < η) :
    ∃ F : Set V, F.Finite ∧ SeparatesEnds D {μ} {η} F := by
  classical
  by_cases hη : η.rays.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hμ
    obtain ⟨Q₀, hQ₀⟩ := hη
    have hnot_dom : ¬RayDominates D Q₀ P₀ := fun hdom ↦ not_le_of_gt hlt (by
      rcases hQ₀ with ⟨_, hq, rfl⟩
      rcases hP₀ with ⟨_, hp, rfl⟩
      exact (End.mk_le_mk_iff hq hp).mpr hdom)
    rw [rayDominates_iff_not_finite_separator] at hnot_dom
    push Not at hnot_dom
    obtain ⟨F, hF_fin, hF_sep⟩ := hnot_dom
    refine ⟨F, hF_fin, fun _ hmem R hR ↦ ?_⟩
    rw [mem_singleton_iff] at hmem; subst hmem
    let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
    have hr_eq : r.toSubgraph = R :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
    obtain ⟨k, _, hk_disj⟩ := exists_paramRay_tail_disjoint_finite r hF_fin 0
    have hQ₀R : RayDominates D Q₀ R := by
      rcases hQ₀ with ⟨_, hq₀, hQ₀_eq⟩
      rcases hR with ⟨_, hr_or, hR_eq⟩
      exact (End.mk_le_mk_iff hq₀ hr_or).mp (le_of_eq (hQ₀_eq.trans hR_eq.symm))
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hQ₀R
    let F' : Set V := F ∪ (r '' {t | t < k})
    have hF'_fin : F'.Finite := hF_fin.union ((Set.finite_lt_nat k).image r.toFun)
    obtain ⟨w, hw, u, hu, hwu⟩ := hQ₀R F' hF'_fin
    have hu_r : u ∈ r.toSubgraph.verts := by rw [hr_eq]; exact hu.1
    rcases hu_r with ⟨tu, htu⟩
    have hk_le_tu : k ≤ tu := by
      by_contra hlt_k
      exact hu.2 (Or.inr ⟨tu, not_le.mp hlt_k, htu⟩)
    refine ⟨r tu, by rw [← hr_eq]; exact ⟨tu, rfl⟩, fun _ hμ_mem P hP hstart ↦ ?_⟩
    rw [mem_singleton_iff] at hμ_mem; subst hμ_mem
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    let p := (paramRayEquiv D).symm ⟨P, hP.1⟩
    have hp_eq : p.toSubgraph = P :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P, hP.1⟩)
    obtain ⟨v₀, hv₀P, hv₀in, hv₀tail⟩ := hstart
    have hv₀_p0 : v₀ = p 0 := (isRay_startVertex_iff p v₀).mp (hp_eq ▸ ⟨hv₀P, hv₀in⟩)
    have hPP₀ : RayDominates D P P₀ := by
      rcases hP with ⟨_, hp, hP_eq⟩
      rcases hP₀ with ⟨_, hp₀, hP₀_eq⟩
      exact (End.mk_le_mk_iff hp hp₀).mp (le_of_eq (hP_eq.trans hP₀_eq.symm))
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hPP₀
    obtain ⟨a, ha, b, hb, hab⟩ := hPP₀ F hF_fin
    have ha_p : a ∈ p.toSubgraph.verts := by rw [hp_eq]; exact ha.1
    rcases ha_p with ⟨m, hm_eq⟩
    have hv₀_reach_a : TauCeti.ReachableAvoiding D.AdjHom F (p 0) (p m) := by
      have hall_m : ∀ s : ℕ, TauCeti.ReachableAvoiding D.AdjHom F (p 0) (p s) := by
        intro s; induction s with
        | zero => exact TauCeti.ReachableAvoiding.refl fun hF ↦
            Set.disjoint_left.mp hempty (hp_eq ▸ ⟨0, rfl⟩) hF
        | succ n ih =>
          exact ih.tail ⟨p.adj' n⟩ fun hF ↦
            Set.disjoint_left.mp hempty (hp_eq ▸ ⟨n + 1, rfl⟩) hF
      exact hall_m m
    have hv₀_r : v₀ ∈ (r.toSubgraph.rayTail (r tu)).verts := by rwa [hr_eq]
    rw [ParamRay.rayTail_eq] at hv₀_r
    rcases hv₀_r with ⟨dv, hdv⟩
    have hwalk_u_v₀ : TauCeti.ReachableAvoiding D.AdjHom F (r tu) (r (dv + tu)) := by
      have hall_dv : ∀ s : ℕ,
          TauCeti.ReachableAvoiding D.AdjHom F (r tu) (r (s + tu)) := by
        intro s; induction s with
        | zero =>
          simpa using (TauCeti.ReachableAvoiding.refl fun hF ↦
            Set.disjoint_left.mp hk_disj
              (by rw [ParamRay.rayTail_eq]; exact ⟨tu - k,
                congrArg r.toFun (Nat.sub_add_cancel hk_le_tu)⟩) hF :
            TauCeti.ReachableAvoiding D.AdjHom F (r tu) (r tu))
        | succ n ih =>
          have hstep : D.Adj (r (n + tu)) (r (n + 1 + tu)) := by
            simpa [Nat.succ_add] using r.adj' (n + tu)
          refine ih.tail ⟨hstep⟩ fun hF ↦
            Set.disjoint_left.mp hk_disj
              (by rw [ParamRay.rayTail_eq]; exact ⟨n + 1 + (tu - k),
                congrArg r.toFun (by omega)⟩) hF
      exact hall_dv dv
    rw [htu] at hwalk_u_v₀
    rw [hdv] at hwalk_u_v₀
    rw [← hv₀_p0, hm_eq] at hv₀_reach_a
    have hreach_F : TauCeti.ReachableAvoiding D.AdjHom F w b :=
      ((hwu.mono Set.subset_union_left).trans hwalk_u_v₀).trans (hv₀_reach_a.trans hab)
    exact (separatesVertices_iff_not_reachableAvoiding D Q₀.verts P₀.verts F).mp
      hF_sep w hw.1 b hb.1 hreach_F
  · refine ⟨∅, Set.finite_empty, fun _ hmem R hR ↦ ?_⟩
    rw [mem_singleton_iff] at hmem; subst hmem
    exact (hη ⟨R, hR⟩).elim

lemma separatesEnds_trans_of_not_separatesEnds {D : Digraph V} {μ η ω : D.End}
    {S : Set V} (hS : S.Finite) (h1 : SeparatesEnds D {μ} {ω} S)
    (h2 : ¬SeparatesEnds D {η} {ω} S) :
    SeparatesEnds D {μ} {η} S := by
  classical
  by_contra hnot
  simp only [SeparatesEnds, mem_singleton_iff, forall_eq, not_forall, not_exists,
    not_and, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h2 hnot
  obtain ⟨R, hR, hR_ex⟩ := h2
  obtain ⟨x, hxR, hx_sep⟩ := h1 ω rfl R hR
  obtain ⟨Q, hQ, ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩, hQ_disj⟩ := hR_ex x hxR
  obtain ⟨Q', hQ', hQ'_ex⟩ := hnot
  let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
  have hq_eq : q.toSubgraph = Q :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
  let q' := (paramRayEquiv D).symm ⟨Q', hQ'.1⟩
  have hq'_eq : q'.toSubgraph = Q' :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q', hQ'.1⟩)
  have hQQ' : RayDominates D Q Q' := by
    rcases hQ with ⟨_, hq1, hQ_eq⟩
    rcases hQ' with ⟨_, hq2, hQ'_eq⟩
    exact (End.mk_le_mk_iff hq1 hq2).mp (le_of_eq (hQ_eq.trans hQ'_eq.symm))
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hQQ'
  obtain ⟨k_q', _, hk_q'_disj⟩ := exists_paramRay_tail_disjoint_finite q' hS 0
  let S' : Set V := S ∪ (q' '' {t | t < k_q'})
  have hS'_fin : S'.Finite := hS.union ((Set.finite_lt_nat k_q').image q'.toFun)
  obtain ⟨a, ha, b, hb, hab⟩ := hQQ' S' hS'_fin
  have hb_Q' : b ∈ Q'.verts := hb.1
  obtain ⟨P, hP, ⟨w₀, hw₀P, hw₀in, hw₀tail⟩, hP_disj⟩ := hQ'_ex b hb_Q'
  let p := (paramRayEquiv D).symm ⟨P, hP.1⟩
  have hp_eq : p.toSubgraph = P :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P, hP.1⟩)
  have hw₀_p0 : w₀ = p 0 := (isRay_startVertex_iff p w₀).mp (hp_eq ▸ ⟨hw₀P, hw₀in⟩)
  have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
  have ha_q : a ∈ q.toSubgraph.verts := by rw [hq_eq]; exact ha.1
  rcases ha_q with ⟨ma, hma⟩
  have hw₀_q' : w₀ ∈ (q'.toSubgraph.rayTail b).verts := by rwa [hq'_eq]
  have hb_q' : b ∈ q'.toSubgraph.verts := by rw [hq'_eq]; exact hb_Q'
  rcases hb_q' with ⟨mb, hmb⟩
  have hkq'_le_mb : k_q' ≤ mb := by
    by_contra hlt_k
    exact hb.2 (Or.inr ⟨mb, not_le.mp hlt_k, hmb⟩)
  rw [← hmb, ParamRay.rayTail_eq] at hw₀_q'
  rcases hw₀_q' with ⟨dw, hdw⟩
  have hwalk_S : ReflTransGen (Subgraph.deleteVertices D S).Adj v₀ (p 0) := by
    have h1_all : ∀ s : ℕ, ReflTransGen (Subgraph.deleteVertices D S).Adj (q 0) (q s) := by
      intro s; induction s with
      | zero => exact .refl
      | succ n ih =>
        refine ih.tail ⟨?_, ?_, q.adj' n⟩
        · exact fun hS ↦ Set.disjoint_left.mp hQ_disj (hq_eq ▸ ⟨n, rfl⟩) hS
        · exact fun hS ↦ Set.disjoint_left.mp hQ_disj (hq_eq ▸ ⟨n + 1, rfl⟩) hS
    have h2 : ReflTransGen (Subgraph.deleteVertices D S).Adj (q ma) (q' mb) := by
      rw [hma, hmb]
      exact reachableAvoiding_to_reflTransGen_deleteVertices (hab.mono Set.subset_union_left)
    have h3_all : ∀ s : ℕ, ReflTransGen (Subgraph.deleteVertices D S).Adj
        (q' mb) (q' (s + mb)) := by
      intro s; induction s with
      | zero => simpa using ReflTransGen.refl
      | succ t ih =>
        have hstep : (Subgraph.deleteVertices D S).Adj (q' (t + mb)) (q' (t + 1 + mb)) := by
          refine ⟨?_, ?_, by simpa [Nat.succ_add] using q'.adj' (t + mb)⟩
          · exact fun hS ↦ Set.disjoint_left.mp hk_q'_disj
              (by rw [ParamRay.rayTail_eq]; exact ⟨t + (mb - k_q'),
                congrArg q'.toFun (by omega)⟩) hS
          · exact fun hS ↦ Set.disjoint_left.mp hk_q'_disj
              (by rw [ParamRay.rayTail_eq]; exact ⟨t + 1 + (mb - k_q'),
                congrArg q'.toFun (by omega)⟩) hS
        exact ih.tail hstep
    rw [hv₀_q0, ← hw₀_p0, ← hdw]
    exact ((h1_all ma).trans h2).trans (h3_all dw)
  obtain ⟨pNew, mp, hpNew0, hpNew_sub, hpNew_end⟩ :=
    exists_ray_starting_at_of_walk_to_ray
      (fun hS ↦ Set.disjoint_left.mp hQ_disj hv₀Q hS) hwalk_S p
      (⟨0, rfl⟩ : p 0 ∈ p.toSubgraph.verts)
  have hpNew_mem : pNew.toSubgraph ∈ μ.rays := by
    rcases hP with ⟨_, hp_or, rfl⟩
    refine ⟨pNew.isRay_toSubgraph, .inl pNew.isRay_toSubgraph, ?_⟩
    have hsub : (⟨p.toSubgraph, .inl p.isRay_toSubgraph⟩ :
        {H : Subgraph D // H.IsRay ∨ H.IsAntiRay}) = ⟨P, hp_or⟩ :=
      Subtype.ext hp_eq
    have heq_end : End.mk p.toSubgraph (.inl p.isRay_toSubgraph) = End.mk P hp_or :=
      congrArg (Quotient.mk (raySetoid D)) hsub
    exact hpNew_end.trans heq_end
  have hpNew_disj : Disjoint pNew.toSubgraph.verts S := by
    rw [Set.disjoint_left]
    intro z hz hzS
    rcases hpNew_sub hz with hzdel | hztail
    · exact hzdel hzS
    · have hzP : z ∈ P.verts := by rw [← hp_eq]; exact (p.toSubgraph.rayTail_le (p mp)).1 hztail
      exact Set.disjoint_left.mp hP_disj hzP hzS
  have hstart_new : ∃ w₀ ∈ pNew.toSubgraph.verts,
      pNew.toSubgraph.inNeighborSet w₀ = ∅ ∧ w₀ ∈ (R.rayTail x).verts :=
    ⟨v₀, ⟨0, hpNew0⟩, ((isRay_startVertex_iff pNew v₀).mpr hpNew0.symm).2, hv₀tail⟩
  obtain ⟨z, hz1, hz2⟩ := hx_sep μ rfl pNew.toSubgraph hpNew_mem hstart_new
  exact Set.disjoint_left.mp hpNew_disj hz1 hz2

lemma mem_dominatingVertices_of_le_of_not_separatesEnds {D : Digraph V} {η ω : D.End}
    {S : Set V} (hle : η ≤ ω) (hnot : ¬SeparatesEnds D {η} {ω} S)
    {v : V} (hv : v ∈ dominatingVertices η) :
    v ∈ dominatingVertices ω := by
  classical
  obtain ⟨⟨Q₀, hQ₀⟩, hv_eta⟩ := hv
  have hω_ne : ω.rays.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hnot; intro ω' hω' R hR; rw [mem_singleton_iff] at hω'; subst hω'
    rw [hempty] at hR; exact hR.elim
  refine ⟨hω_ne, fun R' hR' ↦ ⟨?_, ?_⟩⟩
  · rw [exists_infiniteFan_iff]
    intro F hF hvF
    obtain ⟨ℱ, hℱ_fan⟩ := (hv_eta Q₀ hQ₀).1
    let q₀ := (paramRayEquiv D).symm ⟨Q₀, hQ₀.1⟩
    have hq₀_eq : q₀.toSubgraph = Q₀ :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q₀, hQ₀.1⟩)
    have hpre : {t : ℕ | q₀ t ∈ F}.Finite := hF.preimage q₀.injective'.injOn
    obtain ⟨Mf, hMf⟩ := hpre.exists_finset_coe
    let M := Mf.sup id + 1
    let F' : Set V := F ∪ ((q₀ '' {t | t ≤ M}) \ {v})
    have hF'_fin : F'.Finite :=
      hF.union (((Set.finite_le_nat M).image q₀.toFun).sdiff)
    have hvF' : v ∉ F' := by
      rintro (hv1 | ⟨_, hv2⟩)
      · exact hvF hv1
      · exact hv2 (mem_singleton v)
    obtain ⟨y, hyQ, hvy⟩ := (exists_infiniteFan_iff D v Q₀.verts).mp ⟨ℱ, hℱ_fan⟩ F' hF'_fin hvF'
    have hy_q₀ : y ∈ q₀.toSubgraph.verts := by rw [hq₀_eq]; exact hyQ.1
    rcases hy_q₀ with ⟨k, hk_eq⟩
    rw [← hk_eq] at hyQ hvy
    have hk_gt : M < k := by
      by_contra hle_k
      exact hyQ.2 (by
        by_contra hne_v
        have hmem_F' : q₀ k ∈ F' := Or.inr ⟨⟨k, not_lt.mp hle_k, rfl⟩, hne_v⟩
        rcases TauCeti.reachableAvoiding_def.mp hvy with ⟨w, hw⟩
        exact hw (q₀ k) (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ w) hmem_F')
    have hQ₀R' : RayDominates D Q₀ R' := by
      rcases hQ₀ with ⟨_, hq0, rfl⟩
      rcases hR' with ⟨_, hr', rfl⟩
      exact (End.mk_le_mk_iff hq0 hr').mp hle
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hQ₀R'
    let F'' : Set V := F ∪ {v} ∪ (q₀ '' {t | t < k})
    have hF''_fin : F''.Finite :=
      (hF.union (Set.finite_singleton v)).union ((Set.finite_lt_nat k).image q₀.toFun)
    obtain ⟨a, ha, b, hb, hab⟩ := hQ₀R' F'' hF''_fin
    have ha_q₀ : a ∈ q₀.toSubgraph.verts := by rw [hq₀_eq]; exact ha.1
    rcases ha_q₀ with ⟨ta, hta⟩
    have hk_le_ta : k ≤ ta := by
      by_contra hlt_k
      exact ha.2 (Or.inr ⟨ta, not_le.mp hlt_k, hta⟩)
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hk_le_ta
    have hka_avoid : TauCeti.ReachableAvoiding D.AdjHom F (q₀ k) (q₀ (k + d)) := by
      have hall_d : ∀ s : ℕ, TauCeti.ReachableAvoiding D.AdjHom F (q₀ k) (q₀ (k + s)) := by
        intro s; induction s with
        | zero =>
          refine TauCeti.ReachableAvoiding.refl fun hF_mem ↦ ?_
          have hk_Mf : k ∈ Mf := Finset.mem_coe.mp (by rw [hMf]; exact hF_mem)
          have hk_le_M : k ≤ Mf.sup id := Finset.le_sup (f := id) hk_Mf
          omega
        | succ n ih =>
          refine ih.tail ⟨q₀.adj' (k + n)⟩ fun hF_mem ↦ ?_
          have hs_Mf : k + n + 1 ∈ Mf := Finset.mem_coe.mp (by rw [hMf]; exact hF_mem)
          have hs_le_M : k + n + 1 ≤ Mf.sup id := Finset.le_sup (f := id) hs_Mf
          omega
      exact hall_d d
    refine ⟨b, ⟨hb.1, fun hbv ↦ hb.2 (Or.inl (Or.inr hbv))⟩, ?_⟩
    rw [← hta, hd_eq] at hab
    exact ((hvy.mono Set.subset_union_left).trans hka_avoid).trans
      (hab.mono (Set.subset_union_left.trans Set.subset_union_left))
  · simp only [SeparatesEnds, mem_singleton_iff, forall_eq, not_forall, not_exists,
      not_and, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
    obtain ⟨R₀, hR₀, hR₀_ex⟩ := hnot
    have hR'R₀ : RayDominates D R' R₀ := by
      rcases hR' with ⟨_, hr', hR'_eq⟩
      rcases hR₀ with ⟨_, hr0, hR₀_eq⟩
      have heq_end : End.mk R' hr' = End.mk R₀ hr0 := hR'_eq.trans hR₀_eq.symm
      exact (End.mk_le_mk_iff hr' hr0).mp (le_of_eq heq_end)
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hR'R₀
    obtain ⟨a, ha, b, hb, hab⟩ := hR'R₀ ∅ Set.finite_empty
    obtain ⟨P, hP, ⟨v₀, hv₀P, hv₀in, hv₀tail⟩, _⟩ := hR₀_ex b hb.1
    obtain ⟨P_v, hP_v⟩ := (hv_eta P hP).2
    rcases hP_v with ⟨pv, rfl, hpv0, hpve, _⟩
    let p := (paramRayEquiv D).symm ⟨P, hP.1⟩
    have hp_eq : p.toSubgraph = P :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P, hP.1⟩)
    have hv₀_p0 : v₀ = p 0 := (isRay_startVertex_iff p v₀).mp (hp_eq ▸ ⟨hv₀P, hv₀in⟩)
    have hpv0_p : pv.startVertex ∈ p.toSubgraph.verts := by rw [hp_eq]; exact hpv0
    rcases hpv0_p with ⟨mp, hmp⟩
    let r₀ := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
    have hr₀_eq : r₀.toSubgraph = R₀ :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
    have hb_r₀ : b ∈ r₀.toSubgraph.verts := by rw [hr₀_eq]; exact hb.1
    rcases hb_r₀ with ⟨mb, rfl⟩
    have hv₀_r₀ : v₀ ∈ (r₀.toSubgraph.rayTail (r₀ mb)).verts := by rwa [hr₀_eq]
    rw [ParamRay.rayTail_eq] at hv₀_r₀
    rcases hv₀_r₀ with ⟨dv, rfl⟩
    have hwalk_all : ReflTransGen (⊤ : Subgraph D).Adj a v := by
      have hw1 : ReflTransGen (⊤ : Subgraph D).Adj a (r₀ mb) :=
        reflTransGen_mono_rel (fun _ _ h ↦ h.2.2)
          (reachableAvoiding_to_reflTransGen_deleteVertices hab)
      have hw2 : ReflTransGen (⊤ : Subgraph D).Adj (r₀ mb) (r₀ (dv + mb)) :=
        reflTransGen_mono_rel (fun _ _ h ↦ Subgraph.adj_sub _ h)
          ((paramRay_reflTransGen_iff r₀ mb (dv + mb)).mpr (Nat.le_add_left mb dv))
      have hw3 : ReflTransGen (⊤ : Subgraph D).Adj (r₀ (dv + mb)) pv.startVertex := by
        rw [hv₀_p0, ← hmp]
        exact reflTransGen_mono_rel (fun _ _ h ↦ Subgraph.adj_sub _ h)
          ((paramRay_reflTransGen_iff p 0 mp).mpr (Nat.zero_le mp))
      have hw4 : ReflTransGen (⊤ : Subgraph D).Adj pv.startVertex v := by
        have hv_end : pv.endVertex = v := Set.mem_singleton_iff.mp hpve
        rw [← hv_end]
        have hall_pv : ∀ i : Fin (pv.len + 1),
            ReflTransGen (⊤ : Subgraph D).Adj (pv.toFun 0) (pv.toFun i) := by
          intro i; rcases i with ⟨n, hn⟩
          induction n with
          | zero => exact .refl
          | succ s ih =>
            exact (ih (by omega)).tail (pv.adj' ⟨s, by omega⟩)
        exact hall_pv (Fin.last pv.len)
      exact ((hw1.trans hw2).trans hw3).trans hw4
    obtain ⟨P_out, hP_out, _⟩ :=
      exists_abDipath_of_walk ha.1 (mem_univ a) (mem_singleton v) hwalk_all
    exact ⟨P_out, hP_out⟩

end CombinedEndDegree

end Papers.arxiv_2412_01514
