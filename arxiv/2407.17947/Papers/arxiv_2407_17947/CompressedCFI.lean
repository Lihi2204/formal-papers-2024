module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2407_17947.ColoredGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-!
# Compressed CFI Graphs and Precompressed Blocking Pebble Game Transfer

This module formalizes the first half of Section 5 and Appendix C of Christoph Berkholz, Moritz
Lichter, and Harry Vinall-Smeeth, *Supercritical Size-Width Tree-Like Resolution Trade-Offs for
Graph Isomorphism* (`arXiv:2407.17947`), including unconditional proofs of the cited lemmas from
Grohe–Lichter–Neuen–Schweitzer (FOCS 2023):

- Ordered base graphs, neighbor indices `neighborIdx`, CFI gadgets `CFIVertex` represented via
  even-cardinality subsets of `Finset.range (G.degree u)` (avoiding dependent-type casts across
  equal-degree base vertices), and the CFI colored graph `cfiGraph G f`.
- Graph compressions `IsCompression`, compressible edge labellings `IsCompressible`,
  precompressed and compressed CFI graphs `compCFI G f r`, color class sizes, no connected twins
  for base graphs of minimum degree at least `3`, and `compCFI_adj_iff_of_origin_adj`
  (Grohe–Lichter–Neuen–Schweitzer Lemma 11).
- **Lemma `lem:precomp-comp-same-number-of-round`**: round-number transfer between `CFI`,
  `precompCFI`, and `compCFI` in both the standard `k`-pebble game and the `k`-pebble game with
  blocking.

## Main definitions

- `Papers.arxiv_2407_17947.CFIVertex`, `Papers.arxiv_2407_17947.cfiGraph`
- `Papers.arxiv_2407_17947.IsCompression`, `Papers.arxiv_2407_17947.IsCompressible`,
  `Papers.arxiv_2407_17947.CompCFIVertex`, `Papers.arxiv_2407_17947.compCFI`
- `Papers.arxiv_2407_17947.PrecompDuplicatorPebbleWins`,
  `Papers.arxiv_2407_17947.PrecompBlockingEquiv`

## Main results

- `Papers.arxiv_2407_17947.compCFI_adj_iff_of_origin_adj`
- `Papers.arxiv_2407_17947.compCFI_noConnectedTwins`
- `Papers.arxiv_2407_17947.card_compCFI_colorClass`
- `Papers.arxiv_2407_17947.card_compCFIVertex_bounds`
- `Papers.arxiv_2407_17947.spoilerPebbleWins_compCFI_of_cfi`
- `Papers.arxiv_2407_17947.blockingEquiv_cfi_of_precomp`,
  `Papers.arxiv_2407_17947.precompBlockingEquiv_of_comp`,
  `Papers.arxiv_2407_17947.blockingEquiv_compCFI_of_precomp`
  (Lemma `lem:precomp-comp-same-number-of-round`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Ordered base graphs and neighbor indexing -/

section BaseOrder

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Canonical strictly monotone coloring of a finite linearly ordered base vertex set `V`. -/
def baseColor (u : V) : ℕ :=
  (Finset.univ.filter fun w : V ↦ w < u).card

/-- `baseColor` is strictly monotone. -/
theorem baseColor_strictMono : StrictMono (baseColor (V := V)) := by
  intro u v huv
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans huv
  · have hu : u ∈ Finset.univ.filter (fun w : V ↦ w < v) := by simp [huv]
    rw [← heq] at hu
    simp at hu

/-- `baseColor` is injective. -/
theorem baseColor_injective : Function.Injective (baseColor (V := V)) :=
  baseColor_strictMono.injective

/-- The `0`-based rank of vertex `v` among the neighbors of `u` in `G` with respect to the
linear order on `V`. -/
def neighborIdx (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  ((G.neighborFinset u).filter fun w ↦ w < v).card

/-- If `G.Adj u v`, then `neighborIdx G u v < G.degree u`. -/
theorem neighborIdx_lt_degree (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : neighborIdx G u v < G.degree u := by
  rw [neighborIdx, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
  have hv : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).2 h
  rw [← heq] at hv
  simp at hv

/-- `neighborIdx G u` is strictly monotone on the neighbors of `u`. -/
theorem neighborIdx_lt_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] {u v₁ v₂ : V}
    (hv₁ : G.Adj u v₁) (hlt : v₁ < v₂) : neighborIdx G u v₁ < neighborIdx G u v₂ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hlt⟩
  · have hmem : v₁ ∈ (G.neighborFinset u).filter (fun w ↦ w < v₂) :=
      Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G u v₁).2 hv₁, hlt⟩
    rw [← heq] at hmem
    simp at hmem

/-- `neighborIdx G u` is injective on the neighbors of `u`. -/
theorem neighborIdx_inj (G : SimpleGraph V) [DecidableRel G.Adj] {u v₁ v₂ : V}
    (hv₁ : G.Adj u v₁) (hv₂ : G.Adj u v₂) (heq : neighborIdx G u v₁ = neighborIdx G u v₂) :
    v₁ = v₂ := by
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (neighborIdx_lt_of_lt G hv₁ hlt))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (neighborIdx_lt_of_lt G hv₂ hgt))

omit [Fintype V] in
/-- Helper: every rank `i < s.card` in a finite linearly ordered set `s` is realized by some
`v ∈ s`. -/
private theorem exists_mem_filter_lt_card_eq :
    ∀ (n : ℕ) (s : Finset V), s.card = n →
      ∀ i < n, ∃ v ∈ s, (s.filter fun w ↦ w < v).card = i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, s, hcard, i, hi => by
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    let m := s.max' hne
    have hm : m ∈ s := Finset.max'_mem s hne
    by_cases him : i = n
    · refine ⟨m, hm, ?_⟩
      have hfilt : s.filter (fun w ↦ w < m) = s.erase m := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hlt⟩
          exact ⟨ne_of_lt hlt, hw⟩
        · rintro ⟨hne', hw⟩
          exact ⟨hw, lt_of_le_of_ne (Finset.le_max' s w hw) hne'⟩
      rw [hfilt, Finset.card_erase_of_mem hm, hcard, him]
      omega
    · have hcard' : (s.erase m).card = n := by
        rw [Finset.card_erase_of_mem hm, hcard]; omega
      obtain ⟨v, hv, hvcard⟩ := exists_mem_filter_lt_card_eq n (s.erase m) hcard' i (by omega)
      have hvm : v < m :=
        lt_of_le_of_ne (Finset.le_max' s v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)
      have hfilt : s.filter (fun w ↦ w < v) = (s.erase m).filter (fun w ↦ w < v) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hlt⟩
          exact ⟨⟨ne_of_lt (hlt.trans hvm), hw⟩, hlt⟩
        · rintro ⟨⟨_, hw⟩, hlt⟩
          exact ⟨hw, hlt⟩
      exact ⟨v, Finset.mem_of_mem_erase hv, by rw [hfilt, hvcard]⟩

/-- Every index `i < G.degree u` corresponds to a unique neighbor `v` of `u`. -/
theorem exists_unique_adj_neighborIdx_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    {i : ℕ} (hi : i < G.degree u) :
    ∃! v : V, G.Adj u v ∧ neighborIdx G u v = i := by
  obtain ⟨v, hv, hcard⟩ := exists_mem_filter_lt_card_eq (G.degree u) (G.neighborFinset u)
    (SimpleGraph.card_neighborFinset_eq_degree G u) i hi
  have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).1 hv
  exact ⟨v, ⟨hadj, hcard⟩, fun w ⟨hw, hwc⟩ ↦ neighborIdx_inj G hw hadj (hwc.trans hcard.symm)⟩

end BaseOrder

/-! ### Even-cardinality subsets and symmetric difference algebra -/

section EvenSubsets

/-- Symmetric difference of two finite sets of even cardinality has even cardinality. -/
theorem even_card_symmDiff {α : Type*} [DecidableEq α] {a b : Finset α}
    (ha : Even a.card) (hb : Even b.card) : Even (symmDiff a b).card := by
  have h1 : (symmDiff a b).card + (a ∩ b).card = (a ∪ b).card := by
    have hdisj : Disjoint (symmDiff a b) (a ∩ b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_symmDiff] at hx1
      rw [Finset.mem_inter] at hx2
      exact hx1.elim (fun h ↦ h.2 hx2.2) (fun h ↦ h.2 hx2.1)
    have hunion : symmDiff a b ∪ (a ∩ b) = a ∪ b := by
      ext x
      simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2 := Finset.card_union_add_card_inter a b
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨k + m - (a ∩ b).card, ?_⟩
  omega

/-- Symmetric difference preserves inclusion in a set `s`. -/
theorem symmDiff_subset_of_subset {α : Type*} [DecidableEq α] {a b s : Finset α}
    (ha : a ⊆ s) (hb : b ⊆ s) : symmDiff a b ⊆ s := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  exact hx.elim (fun h ↦ ha h.1) (fun h ↦ hb h.1)

/-- Membership in `symmDiff` as boolean `xor`. -/
theorem decide_mem_symmDiff {α : Type*} [DecidableEq α] (a b : Finset α) (x : α) :
    decide (x ∈ symmDiff a b) = xor (decide (x ∈ a)) (decide (x ∈ b)) := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp [Finset.mem_symmDiff, ha, hb]

/-- The number of even-cardinality subsets of `Finset.range d` is `2 ^ (d - 1)` for `d ≥ 1`. -/
theorem card_even_subsets_range :
    ∀ d : ℕ, 1 ≤ d →
      ((Finset.range d).powerset.filter fun s : Finset ℕ ↦ Even s.card).card = 2 ^ (d - 1) := by
  intro d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  let φ : Finset ℕ → Finset ℕ := fun s ↦ if Even s.card then s else insert m s
  have hbij : ((Finset.range (m + 1)).powerset.filter fun s : Finset ℕ ↦ Even s.card) =
      (Finset.range m).powerset.image φ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨htsub, hteven⟩
      refine ⟨t.erase m, ?_, ?_⟩
      · intro x hx
        have hxm : x ≠ m := Finset.ne_of_mem_erase hx
        have hxt : x < m + 1 := Finset.mem_range.1 (htsub (Finset.mem_of_mem_erase hx))
        exact Finset.mem_range.2 (by omega)
      · dsimp [φ]
        by_cases hm : m ∈ t
        · have hodd : ¬ Even (t.erase m).card := by
            have := Finset.card_erase_add_one hm
            obtain ⟨k, hk⟩ := hteven
            intro ⟨j, hj⟩; omega
          simp [hodd, Finset.insert_erase hm]
        · simp [Finset.erase_eq_of_notMem hm, hteven]
    · rintro ⟨s, hssub, rfl⟩
      have hmnot : m ∉ s := fun h ↦ by
        have := Finset.mem_range.1 (hssub h); omega
      dsimp [φ]
      split_ifs with hev
      · refine ⟨fun x hx ↦ Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 (hssub hx))),
          hev⟩
      · refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact Finset.mem_range.2 (Nat.lt_succ_self _)
          · exact Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 (hssub hxs)))
        · rw [Finset.card_insert_of_notMem hmnot]
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hev
          exact ⟨k + 1, by omega⟩
  rw [hbij, Finset.card_image_of_injOn]
  · simp
  · intro s₁ hs₁ s₂ hs₂ heq
    have hm₁ : m ∉ s₁ := fun h ↦ by
      have := Finset.mem_range.1 (Finset.mem_powerset.1 hs₁ h); omega
    have hm₂ : m ∉ s₂ := fun h ↦ by
      have := Finset.mem_range.1 (Finset.mem_powerset.1 hs₂ h); omega
    have herase : ∀ s, m ∉ s → (φ s).erase m = s := by
      intro s hms
      dsimp [φ]
      split_ifs
      · exact Finset.erase_eq_of_notMem hms
      · exact Finset.erase_insert hms
    calc s₁ = (φ s₁).erase m := (herase s₁ hm₁).symm
      _ = (φ s₂).erase m := by rw [heq]
      _ = s₂ := herase s₂ hm₂

end EvenSubsets

/-! ### CFI graphs and compressions -/

section CFI

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A vertex `(u, a)` of the CFI graph over an ordered base graph `G`, where `a ⊆ [deg(u)]`
has even cardinality (representing the parity-`0` vector `1_a ∈ 𝔽₂^{deg(u)}`). -/
@[ext]
structure CFIVertex (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The base vertex `u ∈ V` (the origin of the gadget). -/
  origin : V
  /-- The set of neighbor indices with coordinate `1`. -/
  vec : Finset ℕ
  /-- Every index in `vec` is strictly less than `G.degree origin`. -/
  subset_range : vec ⊆ Finset.range (G.degree origin)
  /-- The parity sum is `0` in `𝔽₂`. -/
  even_card : Even vec.card
  deriving DecidableEq

/-- `CFIVertex G` is finite. -/
noncomputable instance fintypeCFIVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (CFIVertex G) := by
  classical
  let T := Σ u : V, { s : Finset ℕ // s ∈ (Finset.range (G.degree u)).powerset.filter
    fun s ↦ Even s.card }
  refine Fintype.ofEquiv T
    { toFun := fun ⟨u, s, hs⟩ ↦
        ⟨u, s, Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
      invFun := fun x ↦
        ⟨x.origin, x.vec, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 x.subset_range, x.even_card⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- The CFI colored graph `CFI(G, f)` for an edge labelling `f : Sym2 V → Bool`. -/
def cfiGraph (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool) :
    ColoredGraph (CFIVertex G) where
  graph :=
    { Adj := fun x y ↦ G.Adj x.origin y.origin ∧
        xor (decide (neighborIdx G x.origin y.origin ∈ x.vec))
            (decide (neighborIdx G y.origin x.origin ∈ y.vec)) = f s(x.origin, y.origin)
      symm := ⟨fun x y ⟨hadj, hxor⟩ ↦ by
        refine ⟨G.symm.symm _ _ hadj, ?_⟩
        rw [Bool.xor_comm, Sym2.eq_swap]
        exact hxor⟩
      loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x.origin hadj⟩ }
  color x := baseColor x.origin

/-- Adjacency characterization in `cfiGraph G f`. -/
theorem cfiGraph_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool)
    (x y : CFIVertex G) :
    (cfiGraph G f).Adj x y ↔
      G.Adj x.origin y.origin ∧
      xor (decide (neighborIdx G x.origin y.origin ∈ x.vec))
          (decide (neighborIdx G y.origin x.origin ∈ y.vec)) = f s(x.origin, y.origin) := by
  rw [ColoredGraph.adj_iff, cfiGraph]

/-- Color characterization in `cfiGraph G f`. -/
theorem cfiGraph_color (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool)
    (x : CFIVertex G) :
    (cfiGraph G f).color x = baseColor x.origin := by
  rw [cfiGraph]

/-- Two CFI vertices have the same color iff they have the same origin. -/
theorem cfiGraph_color_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (f g : Sym2 V → Bool)
    (x y : CFIVertex G) :
    (cfiGraph G f).color x = (cfiGraph G g).color y ↔ x.origin = y.origin := by
  rw [cfiGraph_color, cfiGraph_color]
  exact baseColor_injective.eq_iff

/-- **Definition of Graph Compression** (`arXiv:2407.17947`, Section 5):
an equivalence relation `r` on `V` such that equivalent vertices are non-adjacent, have equal
degree, and agree on neighbor ordering. -/
structure IsCompression (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop) : Prop where
  /-- `r` is an equivalence relation on `V`. -/
  equiv : Equivalence r
  /-- Equivalent vertices are non-adjacent in `G`. -/
  nonadj : ∀ {u v : V}, r u v → ¬ G.Adj u v
  /-- Equivalent vertices have equal degree in `G`. -/
  deg_eq : ∀ {u v : V}, r u v → G.degree u = G.degree v
  /-- Equivalent edges preserve the neighbor index according to the order on `V`. -/
  neighborIdx_eq : ∀ {u u' v v' : V},
    G.Adj u v → G.Adj u' v' → r u u' → r v v' → neighborIdx G v u = neighborIdx G v' u'

/-- **Definition of Compressible Function** (`arXiv:2407.17947`, Section 5):
`f : Sym2 V → Bool` is `r`-compressible if equivalent edges receive the same label. -/
def IsCompressible (G : SimpleGraph V) (r : V → V → Prop) (f : Sym2 V → Bool) : Prop :=
  ∀ {u v u' v' : V}, G.Adj u v → G.Adj u' v' → r u u' → r v v' → f s(u, v) = f s(u', v')

omit [Fintype V] [LinearOrder V] in
/-- Characterization of `IsCompressible`. -/
theorem isCompressible_iff {G : SimpleGraph V} {r : V → V → Prop} {f : Sym2 V → Bool} :
    IsCompressible G r f ↔
      ∀ {u v u' v' : V}, G.Adj u v → G.Adj u' v' → r u u' → r v v' → f s(u, v) = f s(u', v') :=
  Iff.rfl

/-- Induced equivalence relation on `CFIVertex G`: `(u, a) ≡ (v, b)` iff `r u v ∧ a = b`. -/
def cfiEquiv {G : SimpleGraph V} [DecidableRel G.Adj] (r : V → V → Prop)
    (x y : CFIVertex G) : Prop :=
  r x.origin y.origin ∧ x.vec = y.vec

omit [LinearOrder V] in
/-- Characterization of `cfiEquiv`. -/
theorem cfiEquiv_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    {x y : CFIVertex G} : cfiEquiv r x y ↔ r x.origin y.origin ∧ x.vec = y.vec :=
  Iff.rfl

/-- Setoid on `CFIVertex G` induced by a compression `r`. -/
def cfiSetoid (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) : Setoid (CFIVertex G) where
  r := cfiEquiv r
  iseqv :=
    ⟨fun x ↦ ⟨hr.equiv.refl x.origin, rfl⟩,
     fun ⟨h1, h2⟩ ↦ ⟨hr.equiv.symm h1, h2.symm⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨hr.equiv.trans h1 h3, h2.trans h4⟩⟩

/-- Vertices of the compressed CFI graph `compCFI G f hr`: `≡`-equivalence classes of CFI
vertices. -/
abbrev CompCFIVertex (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) :=
  Quotient (cfiSetoid G hr)

/-- Setoid on base vertices `V` for a compression `r`. -/
def baseSetoid {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) : Setoid V where
  r := r
  iseqv := hr.equiv

/-- Equivalence characterization for `baseSetoid`. -/
theorem baseSetoid_rel_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) {u v : V} :
    @Setoid.r V (baseSetoid hr) u v ↔ r u v :=
  Iff.rfl

/-- Base equivalence classes `V / r`. -/
abbrev BaseClass (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) :=
  Quotient (baseSetoid hr)

/-- Quotient equality characterization for `BaseClass`. -/
theorem baseClass_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) {u v : V} :
    (Quotient.mk (baseSetoid hr) u : BaseClass G hr) = Quotient.mk (baseSetoid hr) v ↔ r u v :=
  Quotient.eq

/-- Canonical color of a base `r`-equivalence class: minimal `baseColor` among its members. -/
noncomputable def classColor {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) (u : V) : ℕ := by
  classical
  have hne : (Finset.univ.filter fun w : V ↦ r u w).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hr.equiv.refl u⟩⟩
  exact baseColor ((Finset.univ.filter fun w : V ↦ r u w).min' hne)

/-- Equivalent base vertices have equal `classColor`. -/
theorem classColor_eq_of_rel {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) {u v : V} (h : r u v) : classColor hr u = classColor hr v := by
  classical
  unfold classColor
  have hset : (Finset.univ.filter fun w : V ↦ r u w) = (Finset.univ.filter fun w : V ↦ r v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw ↦ hr.equiv.trans (hr.equiv.symm h) huw, fun hvw ↦ hr.equiv.trans h hvw⟩
  simp [hset]

/-- Two base vertices have the same `classColor` iff they are `r`-equivalent. -/
theorem classColor_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) (u v : V) : classColor hr u = classColor hr v ↔ r u v := by
  classical
  refine ⟨fun heq ↦ ?_, classColor_eq_of_rel hr⟩
  unfold classColor at heq
  have hmin := baseColor_injective heq
  have hneU : (Finset.univ.filter fun w : V ↦ r u w).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hr.equiv.refl u⟩⟩
  have hneV : (Finset.univ.filter fun w : V ↦ r v w).Nonempty :=
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hr.equiv.refl v⟩⟩
  have h1 : r u ((Finset.univ.filter fun w : V ↦ r u w).min' hneU) :=
    (Finset.mem_filter.1 (Finset.min'_mem _ hneU)).2
  have h2 : r v ((Finset.univ.filter fun w : V ↦ r v w).min' hneV) :=
    (Finset.mem_filter.1 (Finset.min'_mem _ hneV)).2
  rw [← hmin] at h2
  exact hr.equiv.trans h1 (hr.equiv.symm h2)

/-- The compressed CFI colored graph `CFI(G, f) / ≡` (`arXiv:2407.17947`, Section 5). -/
noncomputable def compCFI (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool)
    {r : V → V → Prop} (hr : IsCompression G r) : ColoredGraph (CompCFIVertex G hr) where
  graph :=
    { Adj := fun q₁ q₂ ↦ ∃ x y : CFIVertex G,
        Quotient.mk (cfiSetoid G hr) x = q₁ ∧
        Quotient.mk (cfiSetoid G hr) y = q₂ ∧ (cfiGraph G f).Adj x y
      symm := ⟨fun _ _ ⟨x, y, hx, hy, hadj⟩ ↦ ⟨y, x, hy, hx, (cfiGraph G f).adj_symm hadj⟩⟩
      loopless := ⟨fun q ⟨x, y, hx, hy, hadj⟩ ↦ by
        have hrel : cfiEquiv r x y := Quotient.exact (hx.trans hy.symm)
        exact hr.nonadj hrel.1 hadj.1⟩ }
  color := Quotient.lift (fun x ↦ classColor hr x.origin)
    (fun _ _ h ↦ classColor_eq_of_rel hr h.1)

/-- Quotient projection `u ↦ u / ≡` on CFI vertices. -/
abbrev cfiQuot {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) (x : CFIVertex G) : CompCFIVertex G hr :=
  Quotient.mk (cfiSetoid G hr) x

/-- Equality of quotient CFI vertices is `cfiEquiv`. -/
theorem cfiQuot_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) {x y : CFIVertex G} :
    cfiQuot hr x = cfiQuot hr y ↔ cfiEquiv r x y :=
  Quotient.eq (r := cfiSetoid G hr)

/-- Color of `cfiQuot hr x` in `compCFI G f hr`. -/
theorem compCFI_color_quot {G : SimpleGraph V} [DecidableRel G.Adj] (f : Sym2 V → Bool)
    {r : V → V → Prop} (hr : IsCompression G r) (x : CFIVertex G) :
    (compCFI G f hr).color (cfiQuot hr x) = classColor hr x.origin := by
  rw [compCFI]; rfl

/-- Two compressed CFI vertices have the same color iff their origins are `r`-equivalent. -/
theorem compCFI_color_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] (f g : Sym2 V → Bool)
    {r : V → V → Prop} (hr : IsCompression G r) (x y : CFIVertex G) :
    (compCFI G f hr).color (cfiQuot hr x) = (compCFI G g hr).color (cfiQuot hr y) ↔
      r x.origin y.origin := by
  rw [compCFI_color_quot, compCFI_color_quot]
  exact classColor_eq_iff hr x.origin y.origin

/-- Adjacency characterization in `compCFI G f hr`. -/
theorem compCFI_adj_iff {G : SimpleGraph V} [DecidableRel G.Adj] (f : Sym2 V → Bool)
    {r : V → V → Prop} (hr : IsCompression G r) (q₁ q₂ : CompCFIVertex G hr) :
    (compCFI G f hr).Adj q₁ q₂ ↔
      ∃ x y : CFIVertex G, cfiQuot hr x = q₁ ∧ cfiQuot hr y = q₂ ∧ (cfiGraph G f).Adj x y := by
  rw [ColoredGraph.adj_iff, compCFI]

/-- **Grohe–Lichter–Neuen–Schweitzer (FOCS 2023), Lemma 11**:
for an `r`-compressible function `f` and CFI vertices `x, y` whose origins are adjacent in `G`,
their `r`-classes are adjacent in `compCFI G f hr` iff `x` and `y` are adjacent in
`cfiGraph G f`. -/
theorem compCFI_adj_iff_of_origin_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : Sym2 V → Bool} {r : V → V → Prop} (hr : IsCompression G r)
    (hf : IsCompressible G r f) {x y : CFIVertex G} (hadj : G.Adj x.origin y.origin) :
    (compCFI G f hr).Adj (cfiQuot hr x) (cfiQuot hr y) ↔ (cfiGraph G f).Adj x y := by
  rw [compCFI_adj_iff]
  constructor
  · rintro ⟨x', y', hx', hy', hxy'⟩
    have hrx : cfiEquiv r x' x := (cfiQuot_eq_iff hr).1 hx'
    have hry : cfiEquiv r y' y := (cfiQuot_eq_iff hr).1 hy'
    rw [cfiGraph_adj_iff] at hxy' ⊢
    refine ⟨hadj, ?_⟩
    have hi1 : neighborIdx G x'.origin y'.origin = neighborIdx G x.origin y.origin :=
      hr.neighborIdx_eq (G.symm.symm _ _ hxy'.1) (G.symm.symm _ _ hadj) hry.1 hrx.1
    have hi2 : neighborIdx G y'.origin x'.origin = neighborIdx G y.origin x.origin :=
      hr.neighborIdx_eq hxy'.1 hadj hrx.1 hry.1
    have hf_eq : f s(x'.origin, y'.origin) = f s(x.origin, y.origin) :=
      hf hxy'.1 hadj hrx.1 hry.1
    rw [← hrx.2, ← hry.2, ← hi1, ← hi2, ← hf_eq]
    exact hxy'.2
  · intro hxy
    exact ⟨x, y, rfl, rfl, hxy⟩

/-- Every compressed CFI graph over a base graph of minimum degree at least `3` has no connected
twins. -/
theorem compCFI_noConnectedTwins {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : Sym2 V → Bool} {r : V → V → Prop} (hr : IsCompression G r)
    (hdeg : ∀ u : V, 3 ≤ G.degree u) :
    (compCFI G f hr).NoConnectedTwins := by
  rw [ColoredGraph.noConnectedTwins_iff]
  intro q₁ q₂ ⟨⟨_, htw⟩, hadj⟩
  rw [compCFI_adj_iff] at hadj
  obtain ⟨x, y, rfl, rfl, hxy⟩ := hadj
  rw [cfiGraph_adj_iff] at hxy
  set u := x.origin
  set v := y.origin
  set i₀ := neighborIdx G u v
  have hi₀ : i₀ < G.degree u := neighborIdx_lt_degree G hxy.1
  have hdu : 3 ≤ G.degree u := hdeg u
  have hex : ∃ j₁ j₂ : ℕ, j₁ < G.degree u ∧ j₂ < G.degree u ∧ j₁ ≠ j₂ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ := by
    by_cases h0 : i₀ = 0
    · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h1 : i₀ = 1
      · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨j₁, j₂, hj₁, hj₂, hj₁₂, hj₁0, hj₂0⟩ := hex
  let S : Finset ℕ := {j₁, j₂}
  have hSev : Even S.card := by
    rw [Finset.card_pair hj₁₂]; exact ⟨1, rfl⟩
  have hSsub : S ⊆ Finset.range (G.degree u) := by
    intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
  let x' : CFIVertex G :=
    ⟨u, symmDiff x.vec S, symmDiff_subset_of_subset x.subset_range hSsub,
     even_card_symmDiff x.even_card hSev⟩
  have hneq1 : cfiQuot hr x' ≠ cfiQuot hr x := by
    intro heq
    have hveq : symmDiff x.vec S = x.vec := ((cfiQuot_eq_iff hr).1 heq).2
    have hmem : j₁ ∈ S := Finset.mem_insert_self j₁ {j₂}
    have hiff : j₁ ∈ symmDiff x.vec S ↔ j₁ ∈ x.vec := by rw [hveq]
    rw [Finset.mem_symmDiff] at hiff
    tauto
  have hneq2 : cfiQuot hr x' ≠ cfiQuot hr y := by
    intro heq
    have hrel : r u v := ((cfiQuot_eq_iff hr).1 heq).1
    exact hr.nonadj hrel hxy.1
  have hnotAdj1 : ¬ (compCFI G f hr).Adj (cfiQuot hr x) (cfiQuot hr x') := by
    rw [compCFI_adj_iff]
    rintro ⟨a, b, ha, hb, hab⟩
    have hra : r a.origin u := ((cfiQuot_eq_iff hr).1 ha).1
    have hrb : r b.origin u := ((cfiQuot_eq_iff hr).1 hb).1
    rw [cfiGraph_adj_iff] at hab
    exact hr.nonadj (hr.equiv.trans hra (hr.equiv.symm hrb)) hab.1
  have hadj2 : (compCFI G f hr).Adj (cfiQuot hr y) (cfiQuot hr x') := by
    rw [compCFI_adj_iff]
    refine ⟨y, x', rfl, rfl, (cfiGraph G f).adj_symm ((cfiGraph_adj_iff G f x' y).2 ⟨hxy.1, ?_⟩)⟩
    have hi₀notS : i₀ ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hj₁0.symm, hj₂0.symm⟩
    have hmemEq : (i₀ ∈ x'.vec) ↔ (i₀ ∈ x.vec) := by
      simp [x', Finset.mem_symmDiff, hi₀notS]
    have hdec : decide (i₀ ∈ x'.vec) = decide (i₀ ∈ x.vec) := by
      by_cases h : i₀ ∈ x.vec <;> simp [hmemEq, h]
    simpa [x', i₀, u, v, hdec] using hxy.2
  exact hnotAdj1 ((htw (cfiQuot hr x') hneq1 hneq2).2 hadj2)

/-- Each color class of `compCFI G f hr` containing `cfiQuot hr x` has cardinality `2 ^ (d - 1)`
where `d = G.degree x.origin ≥ 1`. -/
theorem card_compCFI_colorClass {G : SimpleGraph V} [DecidableRel G.Adj] (f : Sym2 V → Bool)
    {r : V → V → Prop} (hr : IsCompression G r) [Fintype (CompCFIVertex G hr)]
    (x : CFIVertex G) (hd : 1 ≤ G.degree x.origin) :
    ((compCFI G f hr).colorClass ((compCFI G f hr).color (cfiQuot hr x))).card =
      2 ^ (G.degree x.origin - 1) := by
  classical
  let evSet := (Finset.range (G.degree x.origin)).powerset.filter fun s : Finset ℕ ↦ Even s.card
  let mkQ : { s : Finset ℕ // s ∈ evSet } → CompCFIVertex G hr := fun ⟨s, hs⟩ ↦
    cfiQuot hr ⟨x.origin, s, Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1,
      (Finset.mem_filter.1 hs).2⟩
  have hbij : (compCFI G f hr).colorClass ((compCFI G f hr).color (cfiQuot hr x)) =
      evSet.attach.image mkQ := by
    ext q
    induction q using Quotient.ind with
    | _ y =>
      rw [ColoredGraph.mem_colorClass, Finset.mem_image]
      constructor
      · intro hcol
        have hrel : r y.origin x.origin := (compCFI_color_eq_iff f f hr y x).1 hcol
        have hdeg : G.degree y.origin = G.degree x.origin := hr.deg_eq hrel
        have hmem : y.vec ∈ evSet :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hdeg ▸ y.subset_range), y.even_card⟩
        refine ⟨⟨y.vec, hmem⟩, Finset.mem_attach _ _, ?_⟩
        exact (cfiQuot_eq_iff hr).2 ⟨hr.equiv.symm hrel, rfl⟩
      · rintro ⟨⟨s, hs⟩, _, heq⟩
        have hrel : r x.origin y.origin := ((cfiQuot_eq_iff hr).1 heq).1
        exact (compCFI_color_eq_iff f f hr y x).2 (hr.equiv.symm hrel)
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_attach]
    exact card_even_subsets_range (G.degree x.origin) hd
  · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
    apply Subtype.ext
    exact ((cfiQuot_eq_iff hr).1 heq).2

/-- Order bounds for `compCFI`: if every base vertex has degree in `[dMin, dMax]` (`1 ≤ dMin`),
then `2 ^ (dMin - 1) * |V / r| ≤ |V(compCFI)| ≤ 2 ^ (dMax - 1) * |V / r|`. -/
theorem card_compCFIVertex_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} (hr : IsCompression G r)
    [Fintype (CompCFIVertex G hr)] [Fintype (BaseClass G hr)]
    {dMin dMax : ℕ} (hd1 : 1 ≤ dMin)
    (hdeg : ∀ u : V, dMin ≤ G.degree u ∧ G.degree u ≤ dMax) :
    2 ^ (dMin - 1) * Fintype.card (BaseClass G hr) ≤ Fintype.card (CompCFIVertex G hr) ∧
    Fintype.card (CompCFIVertex G hr) ≤ 2 ^ (dMax - 1) * Fintype.card (BaseClass G hr) := by
  classical
  let proj : CompCFIVertex G hr → BaseClass G hr :=
    Quotient.lift (fun x ↦ Quotient.mk (baseSetoid hr) x.origin)
      (fun _ _ h ↦ Quotient.sound h.1)
  have hfib : ∀ c : BaseClass G hr,
      2 ^ (dMin - 1) ≤ (Finset.univ.filter fun q ↦ proj q = c).card ∧
      (Finset.univ.filter fun q ↦ proj q = c).card ≤ 2 ^ (dMax - 1) := by
    intro c
    induction c using Quotient.ind with
    | _ u =>
      let x₀ : CFIVertex G := ⟨u, ∅, Finset.empty_subset _, ⟨0, rfl⟩⟩
      have hset : (Finset.univ.filter fun q ↦ proj q = Quotient.mk (baseSetoid hr) u) =
          (compCFI G (fun _ ↦ false) hr).colorClass
            ((compCFI G (fun _ ↦ false) hr).color (cfiQuot hr x₀)) := by
        ext q
        induction q using Quotient.ind with
        | _ y =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ColoredGraph.mem_colorClass,
            proj]
          rw [Quotient.lift_mk, Quotient.eq (r := baseSetoid hr), compCFI_color_eq_iff]
          rfl
      rw [hset, card_compCFI_colorClass (fun _ ↦ false) hr x₀ (le_trans hd1 (hdeg u).1)]
      dsimp only [x₀]
      have hdu := hdeg u
      exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
             Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hsum : Fintype.card (CompCFIVertex G hr) =
      ∑ c : BaseClass G hr, (Finset.univ.filter fun q ↦ proj q = c).card := by
    rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := proj)
      (s := (Finset.univ : Finset (CompCFIVertex G hr)))
      (t := (Finset.univ : Finset (BaseClass G hr))) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum]
  constructor
  · calc 2 ^ (dMin - 1) * Fintype.card (BaseClass G hr)
        = ∑ _c : BaseClass G hr, 2 ^ (dMin - 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ c : BaseClass G hr, (Finset.univ.filter fun q ↦ proj q = c).card :=
        Finset.sum_le_sum fun c _ ↦ (hfib c).1
  · calc ∑ c : BaseClass G hr, (Finset.univ.filter fun q ↦ proj q = c).card
        ≤ ∑ _c : BaseClass G hr, 2 ^ (dMax - 1) :=
        Finset.sum_le_sum fun c _ ↦ (hfib c).2
      _ = 2 ^ (dMax - 1) * Fintype.card (BaseClass G hr) := by simp [Nat.mul_comm]

end CFI

/-! ### Precompressed CFI pebble games and Lemma `lem:precomp-comp-same-number-of-round` -/

section PrecompGames

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Partial isomorphism between precompressed CFI graphs `precompCFI(G, f, r)` and
`precompCFI(G, g, r)`: a partial isomorphism of the underlying CFI graphs that also preserves
and reflects `cfiEquiv r`. -/
def IsPrecompPartialIso {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop) (P : PebblePos k (CFIVertex G) (CFIVertex G)) :
    Prop :=
  IsPartialIso (cfiGraph G f) (cfiGraph G g) P ∧
  ∀ i j x₁ y₁ x₂ y₂, P i = some (x₁, y₁) → P j = some (x₂, y₂) →
    (cfiEquiv r x₁ x₂ ↔ cfiEquiv r y₁ y₂)

/-- Characterization of `IsPrecompPartialIso`. -/
theorem isPrecompPartialIso_iff {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} {P : PebblePos k (CFIVertex G) (CFIVertex G)} :
    IsPrecompPartialIso G f g r P ↔
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P ∧
      ∀ i j x₁ y₁ x₂ y₂, P i = some (x₁, y₁) → P j = some (x₂, y₂) →
        (cfiEquiv r x₁ x₂ ↔ cfiEquiv r y₁ y₂) :=
  Iff.rfl

/-- Duplicator wins `m` rounds of the standard `k`-pebble game on precompressed CFI graphs. -/
def PrecompDuplicatorPebbleWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop) :
    ℕ → PebblePos k (CFIVertex G) (CFIVertex G) → Prop
  | 0, P => IsPrecompPartialIso G f g r P
  | m + 1, P => IsPrecompPartialIso G f g r P ∧
      (∀ (p : Fin k) (u : CFIVertex G),
        ∃ v : CFIVertex G, PrecompDuplicatorPebbleWins G f g r m (P.place p u v)) ∧
      (∀ (p : Fin k) (v : CFIVertex G),
        ∃ u : CFIVertex G, PrecompDuplicatorPebbleWins G f g r m (P.place p u v))

/-- Zero-round characterization of `PrecompDuplicatorPebbleWins`. -/
theorem precompDuplicatorPebbleWins_zero {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} {P : PebblePos k (CFIVertex G) (CFIVertex G)} :
    PrecompDuplicatorPebbleWins G f g r 0 P ↔ IsPrecompPartialIso G f g r P := by
  rw [PrecompDuplicatorPebbleWins]

/-- Successor-round characterization of `PrecompDuplicatorPebbleWins`. -/
theorem precompDuplicatorPebbleWins_succ {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} {m : ℕ}
    {P : PebblePos k (CFIVertex G) (CFIVertex G)} :
    PrecompDuplicatorPebbleWins G f g r (m + 1) P ↔
      IsPrecompPartialIso G f g r P ∧
      (∀ (p : Fin k) (u : CFIVertex G),
        ∃ v : CFIVertex G, PrecompDuplicatorPebbleWins G f g r m (P.place p u v)) ∧
      (∀ (p : Fin k) (v : CFIVertex G),
        ∃ u : CFIVertex G, PrecompDuplicatorPebbleWins G f g r m (P.place p u v)) := by
  rw [PrecompDuplicatorPebbleWins]

/-- Partial isomorphism with blocking on precompressed CFI graphs. -/
def IsPrecompPartialIsoWithBlocking {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop)
    (P : BlockingPos k (CFIVertex G) (CFIVertex G)) : Prop :=
  IsPrecompPartialIso G f g r P.regularPart ∧
  ∀ i j x y, P i = some (x, y, .regular) → P j = some (x, y, .blocking) → False

/-- Characterization of `IsPrecompPartialIsoWithBlocking`. -/
theorem isPrecompPartialIsoWithBlocking_iff {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} {P : BlockingPos k (CFIVertex G) (CFIVertex G)} :
    IsPrecompPartialIsoWithBlocking G f g r P ↔
      IsPrecompPartialIso G f g r P.regularPart ∧
      ∀ i j x y, P i = some (x, y, .regular) → P j = some (x, y, .blocking) → False :=
  Iff.rfl

/-- Spoiler wins `m` rounds of the `k`-pebble game with blocking on precompressed CFI graphs. -/
inductive PrecompSpoilerBlockingWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop) :
    ℕ → BlockingPos k (CFIVertex G) (CFIVertex G) → Prop
  /-- Spoiler wins immediately if the position is not a precompressed partial iso with blocking. -/
  | invalid {m : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)}
      (h : ¬ IsPrecompPartialIsoWithBlocking G f g r P) :
      PrecompSpoilerBlockingWins G f g r m P
  /-- Regular move on the left graph. -/
  | regularLeft {m : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)} (p : Fin k)
      (u : CFIVertex G)
      (h : ∀ v : CFIVertex G, PrecompSpoilerBlockingWins G f g r m (P.place p u v .regular)) :
      PrecompSpoilerBlockingWins G f g r (m + 1) P
  /-- Regular move on the right graph. -/
  | regularRight {m : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)} (p : Fin k)
      (v : CFIVertex G)
      (h : ∀ u : CFIVertex G, PrecompSpoilerBlockingWins G f g r m (P.place p u v .regular)) :
      PrecompSpoilerBlockingWins G f g r (m + 1) P
  /-- Blocking move `(p, u, v)`. -/
  | blocking {m : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)} (p : Fin k)
      (u v : CFIVertex G)
      (hreg : PrecompSpoilerBlockingWins G f g r m (P.place p u v .regular))
      (hblk : PrecompSpoilerBlockingWins G f g r (m + 1) (P.place p u v .blocking)) :
      PrecompSpoilerBlockingWins G f g r (m + 1) P

/-- Duplicator wins `m` rounds of the `k`-pebble game with blocking on precompressed CFI graphs. -/
def PrecompDuplicatorBlockingWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop) (m : ℕ)
    (P : BlockingPos k (CFIVertex G) (CFIVertex G)) : Prop :=
  ¬ PrecompSpoilerBlockingWins G f g r m P

/-- `precompCFI(G, f, r) ≃_B^{k, m} precompCFI(G, g, r)`. -/
def PrecompBlockingEquiv (k m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : Sym2 V → Bool) (r : V → V → Prop) : Prop :=
  PrecompDuplicatorBlockingWins G f g r m (BlockingPos.empty (k := k))

/-- Characterization of `PrecompBlockingEquiv`. -/
theorem precompBlockingEquiv_iff {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} :
    PrecompBlockingEquiv k m G f g r ↔
      PrecompDuplicatorBlockingWins G f g r m (BlockingPos.empty (k := k)) :=
  Iff.rfl

/-- Invariant principle for `PrecompDuplicatorBlockingWins`. -/
theorem precompDuplicatorBlockingWins_of_invariant {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop}
    (I : ℕ → BlockingPos k (CFIVertex G) (CFIVertex G) → Prop)
    (hvalid : ∀ m P, I m P → IsPrecompPartialIsoWithBlocking G f g r P)
    (hregL : ∀ m P, I (m + 1) P → ∀ p u, ∃ v, I m (P.place p u v .regular))
    (hregR : ∀ m P, I (m + 1) P → ∀ p v, ∃ u, I m (P.place p u v .regular))
    (hblk : ∀ m P, I (m + 1) P → ∀ p u v,
      I m (P.place p u v .regular) ∨ I (m + 1) (P.place p u v .blocking))
    {m : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)} (hI : I m P) :
    PrecompDuplicatorBlockingWins G f g r m P := by
  intro hS
  induction hS with
  | invalid hi => exact hi (hvalid _ _ hI)
  | regularLeft p u _ ih =>
    obtain ⟨v, hv⟩ := hregL _ _ hI p u
    exact ih v hv
  | regularRight p v _ ih =>
    obtain ⟨u, hu⟩ := hregR _ _ hI p v
    exact ih u hu
  | blocking p u v _ _ ihReg ihBlk =>
    rcases hblk _ _ hI p u v with h1 | h2
    · exact ihReg h1
    · exact ihBlk h2

/-- Lift a vertex `y` to the unique vertex `y'` with `y'.origin = u` and `cfiEquiv r y' y`
whenever `r u y.origin`. -/
private def liftToOrigin {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    (hr : IsCompression G r) (u : V) (y : CFIVertex G) (hrel : r u y.origin) : CFIVertex G :=
  ⟨u, y.vec, (hr.deg_eq hrel).symm ▸ y.subset_range, y.even_card⟩

/-- Standard pebble game transfer (Parts 1 & 2 of `lem:precomp-comp-same-number-of-round` for the
standard `k`-pebble game, used for the `(k+1)`-pebble upper bound):
`CFI(G, f) ≄^{k, m} CFI(G, g) → compCFI(G, f, r) ≄^{k, m} compCFI(G, g, r)`. -/
theorem spoilerPebbleWins_compCFI_of_cfi {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} (hr : IsCompression G r)
    (hf : IsCompressible G r f) (hg : IsCompressible G r g)
    (hS : SpoilerPebbleWins (cfiGraph G f) (cfiGraph G g) m (PebblePos.empty (k := k))) :
    SpoilerPebbleWins (compCFI G f hr) (compCFI G g hr) m (PebblePos.empty (k := k)) := by
  rw [spoilerPebbleWins_iff] at hS ⊢
  intro hdupComp
  apply hS
  have hlift : ∀ (s : ℕ) (P' : PebblePos k (CFIVertex G) (CFIVertex G)),
      (∀ i x y, P' i = some (x, y) → x.origin = y.origin) →
      DuplicatorPebbleWins (compCFI G f hr) (compCFI G g hr) s
        (fun i ↦ (P' i).map fun xy ↦ (cfiQuot hr xy.1, cfiQuot hr xy.2)) →
      DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) s P' := by
    intro s
    induction s with
    | zero =>
      intro P' horig hcomp
      rw [duplicatorPebbleWins_zero, isPartialIso_iff]
      have hiso := hcomp.partialIso
      refine ⟨fun i x y hi ↦ by rw [cfiGraph_color_eq_iff]; exact horig i x y hi,
        fun i j x₁ y₁ x₂ y₂ hi hj ↦ ?_⟩
      have hpair := hiso.pair_iff
        (i := i) (j := j) (u₁ := cfiQuot hr x₁) (v₁ := cfiQuot hr y₁)
        (u₂ := cfiQuot hr x₂) (v₂ := cfiQuot hr y₂)
        (by simp [hi]) (by simp [hj])
      have h1 : x₁.origin = y₁.origin := horig i x₁ y₁ hi
      have h2 : x₂.origin = y₂.origin := horig j x₂ y₂ hj
      constructor
      · constructor
        · intro heq
          have hq : cfiQuot hr y₁ = cfiQuot hr y₂ := hpair.1.1 (congrArg (cfiQuot hr) heq)
          have hveq : y₁.vec = y₂.vec := ((cfiQuot_eq_iff hr).1 hq).2
          exact CFIVertex.ext (h1.symm.trans ((congrArg CFIVertex.origin heq).trans h2)) hveq
        · intro heq
          have hq : cfiQuot hr x₁ = cfiQuot hr x₂ := hpair.1.2 (congrArg (cfiQuot hr) heq)
          have hveq : x₁.vec = x₂.vec := ((cfiQuot_eq_iff hr).1 hq).2
          exact CFIVertex.ext (h1.trans ((congrArg CFIVertex.origin heq).trans h2.symm)) hveq
      · by_cases hadj : G.Adj x₁.origin x₂.origin
        · have hadjY : G.Adj y₁.origin y₂.origin := h1 ▸ h2 ▸ hadj
          rw [← compCFI_adj_iff_of_origin_adj hr hf hadj,
              ← compCFI_adj_iff_of_origin_adj hr hg hadjY]
          exact hpair.2
        · have hadjY : ¬ G.Adj y₁.origin y₂.origin := h1 ▸ h2 ▸ hadj
          simp [cfiGraph_adj_iff, hadj, hadjY]
    | succ s ih =>
      intro P' horig hcomp
      rw [duplicatorPebbleWins_succ]
      refine ⟨(ih P' horig (hcomp.mono (Nat.le_succ s))).partialIso, fun p x ↦ ?_, fun p y ↦ ?_⟩
      · obtain ⟨q, hq⟩ := hcomp.moveLeft p (cfiQuot hr x)
        induction q using Quotient.ind with
        | _ y₀ =>
          have hcol : (compCFI G f hr).color (cfiQuot hr x) =
              (compCFI G g hr).color (cfiQuot hr y₀) :=
            hq.partialIso.color_eq (i := p) (by simp [PebblePos.place_apply])
          have hrel : r x.origin y₀.origin := (compCFI_color_eq_iff f g hr x y₀).1 hcol
          let y := liftToOrigin hr x.origin y₀ hrel
          have hyq : cfiQuot hr y = cfiQuot hr y₀ := (cfiQuot_eq_iff hr).2 ⟨hrel, rfl⟩
          refine ⟨y, ih (P'.place p x y) ?_ ?_⟩
          · intro i a b hi
            by_cases hip : i = p
            · subst hip
              simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
                Prod.mk.injEq] at hi
              rw [← hi.1, ← hi.2]; rfl
            · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
              exact horig i a b hi
          · convert hq using 1
            ext i
            by_cases hip : i = p
            · subst hip; simp [PebblePos.place_apply, hyq]
            · simp [PebblePos.place_apply, Function.update_of_ne hip]
      · obtain ⟨q, hq⟩ := hcomp.moveRight p (cfiQuot hr y)
        induction q using Quotient.ind with
        | _ x₀ =>
          have hcol : (compCFI G f hr).color (cfiQuot hr x₀) =
              (compCFI G g hr).color (cfiQuot hr y) :=
            hq.partialIso.color_eq (i := p) (by simp [PebblePos.place_apply])
          have hrel : r y.origin x₀.origin :=
            hr.equiv.symm ((compCFI_color_eq_iff f g hr x₀ y).1 hcol)
          let x := liftToOrigin hr y.origin x₀ hrel
          have hxq : cfiQuot hr x = cfiQuot hr x₀ := (cfiQuot_eq_iff hr).2 ⟨hrel, rfl⟩
          refine ⟨x, ih (P'.place p x y) ?_ ?_⟩
          · intro i a b hi
            by_cases hip : i = p
            · subst hip
              simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
                Prod.mk.injEq] at hi
              rw [← hi.1, ← hi.2]; rfl
            · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
              exact horig i a b hi
          · convert hq using 1
            ext i
            by_cases hip : i = p
            · subst hip; simp [PebblePos.place_apply, hxq]
            · simp [PebblePos.place_apply, Function.update_of_ne hip]
  refine hlift m PebblePos.empty (fun _ _ _ h ↦ by simp [PebblePos.empty_apply] at h) ?_
  convert hdupComp using 1
  ext i; simp [PebblePos.empty_apply]

/-- **Lemma `lem:precomp-comp-same-number-of-round` (Part 1)** (`arXiv:2407.17947`, Section 5):
`CFI(G, f) ≄_B^{k, m} CFI(G, g) → precompCFI(G, f, r) ≄_B^{k, m} precompCFI(G, g, r)`
(contrapositively, `PrecompBlockingEquiv k m → BlockingEquiv k m (cfiGraph G f) (cfiGraph G g)`). -/
theorem blockingEquiv_cfi_of_precomp {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop}
    (h : PrecompBlockingEquiv k m G f g r) :
    BlockingEquiv k m (cfiGraph G f) (cfiGraph G g) := by
  have hS : ∀ {s : ℕ} {P : BlockingPos k (CFIVertex G) (CFIVertex G)},
      SpoilerBlockingWins (cfiGraph G f) (cfiGraph G g) s P →
      PrecompSpoilerBlockingWins G f g r s P := by
    intro s P hwin
    induction hwin with
    | invalid hi =>
      exact .invalid fun hp ↦ hi (isPartialIsoWithBlocking_iff.2 ⟨hp.1.1, hp.2⟩)
    | regularLeft p u _ ih => exact .regularLeft p u ih
    | regularRight p v _ ih => exact .regularRight p v ih
    | blocking p u v _ _ ih1 ih2 => exact .blocking p u v ih1 ih2
  rw [blockingEquiv_iff, duplicatorBlockingWins_iff]
  exact fun hwin ↦ h (hS hwin)

/-- **Lemma `lem:precomp-comp-same-number-of-round` (Part 2)** (`arXiv:2407.17947`, Section 5):
`precompCFI(G, f, r) ≄_B^{k, m} precompCFI(G, g, r) → compCFI(G, f, r) ≄_B^{k, m} compCFI(G, g, r)`
(contrapositively, `BlockingEquiv k m (compCFI G f hr) (compCFI G g hr) →
  PrecompBlockingEquiv k m`). -/
theorem precompBlockingEquiv_of_comp {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f g : Sym2 V → Bool} {r : V → V → Prop} (hr : IsCompression G r)
    (hf : IsCompressible G r f) (hg : IsCompressible G r g)
    (h : BlockingEquiv k m (compCFI G f hr) (compCFI G g hr)) :
    PrecompBlockingEquiv k m G f g r := by
  rw [blockingEquiv_iff] at h
  let proj : BlockingPos k (CFIVertex G) (CFIVertex G) →
      BlockingPos k (CompCFIVertex G hr) (CompCFIVertex G hr) :=
    fun P i ↦
      match P i with
      | none => none
      | some (x, y, .regular) => some (cfiQuot hr x, cfiQuot hr y, .regular)
      | some (x, y, .blocking) =>
          if x.origin = y.origin then some (cfiQuot hr x, cfiQuot hr y, .blocking) else none
  let I : ℕ → BlockingPos k (CFIVertex G) (CFIVertex G) → Prop := fun s P ↦
    (∀ i x y, P i = some (x, y, .regular) → x.origin = y.origin) ∧
    DuplicatorBlockingWins (compCFI G f hr) (compCFI G g hr) s (proj P)
  refine precompDuplicatorBlockingWins_of_invariant I ?_ ?_ ?_ ?_ ?_
  · rintro s P ⟨horig, hdup⟩
    have hiso := hdup.partialIso
    have hreg := hiso.regularPart_iso
    refine ⟨⟨isPartialIso_iff.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i x y hi
      rw [BlockingPos.regularPart_eq_some_iff] at hi
      rw [cfiGraph_color_eq_iff]
      exact horig i x y hi
    · intro i j x₁ y₁ x₂ y₂ hi hj
      rw [BlockingPos.regularPart_eq_some_iff] at hi hj
      have hpair := hreg.pair_iff
        (i := i) (j := j) (u₁ := cfiQuot hr x₁) (v₁ := cfiQuot hr y₁)
        (u₂ := cfiQuot hr x₂) (v₂ := cfiQuot hr y₂)
        (BlockingPos.regularPart_eq_some (by simp [proj, hi]))
        (BlockingPos.regularPart_eq_some (by simp [proj, hj]))
      have h1 : x₁.origin = y₁.origin := horig i x₁ y₁ hi
      have h2 : x₂.origin = y₂.origin := horig j x₂ y₂ hj
      constructor
      · constructor
        · intro heq
          have hq := hpair.1.1 (congrArg (cfiQuot hr) heq)
          exact CFIVertex.ext (h1.symm.trans ((congrArg CFIVertex.origin heq).trans h2))
            ((cfiQuot_eq_iff hr).1 hq).2
        · intro heq
          have hq := hpair.1.2 (congrArg (cfiQuot hr) heq)
          exact CFIVertex.ext (h1.trans ((congrArg CFIVertex.origin heq).trans h2.symm))
            ((cfiQuot_eq_iff hr).1 hq).2
      · by_cases hadj : G.Adj x₁.origin x₂.origin
        · have hadjY : G.Adj y₁.origin y₂.origin := h1 ▸ h2 ▸ hadj
          rw [← compCFI_adj_iff_of_origin_adj hr hf hadj,
              ← compCFI_adj_iff_of_origin_adj hr hg hadjY]
          exact hpair.2
        · have hadjY : ¬ G.Adj y₁.origin y₂.origin := h1 ▸ h2 ▸ hadj
          simp [cfiGraph_adj_iff, hadj, hadjY]
    · intro i j x₁ y₁ x₂ y₂ hi hj
      rw [BlockingPos.regularPart_eq_some_iff] at hi hj
      have hpair := hreg.pair_iff
        (i := i) (j := j) (u₁ := cfiQuot hr x₁) (v₁ := cfiQuot hr y₁)
        (u₂ := cfiQuot hr x₂) (v₂ := cfiQuot hr y₂)
        (BlockingPos.regularPart_eq_some (by simp [proj, hi]))
        (BlockingPos.regularPart_eq_some (by simp [proj, hj]))
      rw [← cfiQuot_eq_iff hr, ← cfiQuot_eq_iff hr]
      exact hpair.1
    · intro i j x y hi hj
      have hxy : x.origin = y.origin := horig i x y hi
      exact hiso.not_regular_and_blocking (i := i) (j := j)
        (u := cfiQuot hr x) (v := cfiQuot hr y)
        (by simp [proj, hi]) (by simp [proj, hj, hxy])
  · rintro s P ⟨horig, hdup⟩ p x
    obtain ⟨q, hq⟩ := hdup.regularLeft p (cfiQuot hr x)
    induction q using Quotient.ind with
    | _ y₀ =>
      have hcol : (compCFI G f hr).color (cfiQuot hr x) =
          (compCFI G g hr).color (cfiQuot hr y₀) :=
        hq.partialIso.regularPart_iso.color_eq (i := p)
          (BlockingPos.regularPart_eq_some (by simp [BlockingPos.place_apply]))
      have hrel : r x.origin y₀.origin := (compCFI_color_eq_iff f g hr x y₀).1 hcol
      let y := liftToOrigin hr x.origin y₀ hrel
      have hyq : cfiQuot hr y = cfiQuot hr y₀ := (cfiQuot_eq_iff hr).2 ⟨hrel, rfl⟩
      refine ⟨y, ?_, ?_⟩
      · intro i a b hi
        by_cases hip : i = p
        · subst hip
          simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, _⟩ := hi
          rfl
        · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
          exact horig i a b hi
      · convert hq using 1
        ext i
        by_cases hip : i = p
        · subst hip; simp [proj, BlockingPos.place_apply, hyq]
        · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip]
  · rintro s P ⟨horig, hdup⟩ p y
    obtain ⟨q, hq⟩ := hdup.regularRight p (cfiQuot hr y)
    induction q using Quotient.ind with
    | _ x₀ =>
      have hcol : (compCFI G f hr).color (cfiQuot hr x₀) =
          (compCFI G g hr).color (cfiQuot hr y) :=
        hq.partialIso.regularPart_iso.color_eq (i := p)
          (BlockingPos.regularPart_eq_some (by simp [BlockingPos.place_apply]))
      have hrel : r y.origin x₀.origin :=
        hr.equiv.symm ((compCFI_color_eq_iff f g hr x₀ y).1 hcol)
      let x := liftToOrigin hr y.origin x₀ hrel
      have hxq : cfiQuot hr x = cfiQuot hr x₀ := (cfiQuot_eq_iff hr).2 ⟨hrel, rfl⟩
      refine ⟨x, ?_, ?_⟩
      · intro i a b hi
        by_cases hip : i = p
        · subst hip
          simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, _⟩ := hi
          rfl
        · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
          exact horig i a b hi
      · convert hq using 1
        ext i
        by_cases hip : i = p
        · subst hip; simp [proj, BlockingPos.place_apply, hxq]
        · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip]
  · rintro s P ⟨horig, hdup⟩ p x y
    by_cases hxy : x.origin = y.origin
    · rcases hdup.blocking p (cfiQuot hr x) (cfiQuot hr y) with hreg | hblk
      · left
        refine ⟨?_, ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip
            simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, _⟩ := hi
            exact hxy
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact horig i a b hi
        · convert hreg using 1
          ext i
          by_cases hip : i = p
          · subst hip; simp [proj, BlockingPos.place_apply]
          · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip]
      · right
        refine ⟨?_, ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply] at hi
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact horig i a b hi
        · convert hblk using 1
          ext i
          by_cases hip : i = p
          · subst hip; simp [proj, BlockingPos.place_apply, hxy]
          · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip]
    · right
      refine ⟨?_, hdup.of_subPos ?_⟩
      · intro i a b hi
        by_cases hip : i = p
        · subst hip; simp [BlockingPos.place_apply] at hi
        · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
          exact horig i a b hi
      · rw [BlockingPos.subPos_iff]
        intro i z hi
        by_cases hip : i = p
        · subst hip; simp [proj, BlockingPos.place_apply, hxy] at hi
        · simpa [proj, BlockingPos.place_apply, Function.update_of_ne hip] using hi
  · refine ⟨fun _ _ _ h' ↦ by simp [BlockingPos.empty_apply] at h', ?_⟩
    convert h using 1
    ext i; simp [proj, BlockingPos.empty_apply]

/-- **Lemma `lem:precomp-comp-same-number-of-round` (Part 3)** (`arXiv:2407.17947`, Section 5):
for `k ≥ 3`, `compCFI(G, f, r) ≄_B^{k, m} compCFI(G, g, r)` implies
`precompCFI(G, f, r) ≄_B^{k, m + 2} precompCFI(G, g, r)`
(contrapositively, `PrecompBlockingEquiv k (m + 2) →
  BlockingEquiv k m (compCFI G f hr) (compCFI G g hr)`). -/
theorem blockingEquiv_compCFI_of_precomp {k m : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] {f g : Sym2 V → Bool} {r : V → V → Prop}
    (hr : IsCompression G r)
    (h : PrecompBlockingEquiv k (m + 2) G f g r) :
    BlockingEquiv k m (compCFI G f hr) (compCFI G g hr) := by
  classical
  let proj : BlockingPos k (CFIVertex G) (CFIVertex G) →
      BlockingPos k (CompCFIVertex G hr) (CompCFIVertex G hr) :=
    fun P i ↦ (P i).map fun ⟨x, y, mk⟩ ↦ (cfiQuot hr x, cfiQuot hr y, mk)
  have hS : ∀ {s : ℕ} {Q : BlockingPos k (CompCFIVertex G hr) (CompCFIVertex G hr)},
      SpoilerBlockingWins (compCFI G f hr) (compCFI G g hr) s Q →
      ∀ P : BlockingPos k (CFIVertex G) (CFIVertex G), proj P = Q →
        (∀ i x y, P i = some (x, y, .blocking) → r x.origin y.origin → x.origin = y.origin) →
        PrecompSpoilerBlockingWins G f g r (s + 2) P := by
    intro s Q hwin
    induction hwin with
    | @invalid s Q hnotiso =>
      intro P hproj hblkOrig
      by_cases hpre : IsPrecompPartialIsoWithBlocking G f g r P
      · have hex3 : ∀ i j : Fin k, ∃ l : Fin k, l ≠ i ∧ l ≠ j := by
          intro i j
          have hcard : ({i, j} : Finset (Fin k)).card < k :=
            lt_of_le_of_lt Finset.card_le_two (by omega)
          have hne : (Finset.univ \ ({i, j} : Finset (Fin k))).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            omega
          obtain ⟨l, hl⟩ := hne
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hl
          exact ⟨l, hl.1, hl.2⟩
        have hunpack : ∀ {i q₁ q₂ mk}, Q i = some (q₁, q₂, mk) →
            ∃ x y : CFIVertex G, P i = some (x, y, mk) ∧ cfiQuot hr x = q₁ ∧ cfiQuot hr y = q₂ := by
          intro i q₁ q₂ mk hi
          rw [← hproj] at hi
          cases hPi : P i with
          | none => simp [proj, hPi] at hi
          | some z =>
            rcases z with ⟨x, y, mk'⟩
            simp only [proj, hPi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨h1, h2, h3⟩ := hi
            subst h3
            exact ⟨x, y, rfl, h1, h2⟩
        rw [isPartialIsoWithBlocking_iff, isPartialIso_iff, not_and_or] at hnotiso
        rcases hnotiso with hnotReg | hblkClash
        · rw [not_and_or] at hnotReg
          rcases hnotReg with hcolFail | hpairFail
          · exfalso
            apply hcolFail
            intro i q₁ q₂ hi
            rw [BlockingPos.regularPart_eq_some_iff] at hi
            obtain ⟨x, y, hPi, rfl, rfl⟩ := hunpack hi
            have hcolP := hpre.1.1.color_eq (BlockingPos.regularPart_eq_some hPi)
            have horig : x.origin = y.origin := (cfiGraph_color_eq_iff G f g x y).1 hcolP
            exact (compCFI_color_eq_iff f g hr x y).2 (horig ▸ hr.equiv.refl x.origin)
          · push Not at hpairFail
            obtain ⟨i, j, q₁, q₂, q₃, q₄, hi, hj, hfail⟩ := hpairFail
            rw [BlockingPos.regularPart_eq_some_iff] at hi hj
            obtain ⟨x₁, y₁, hPi, rfl, rfl⟩ := hunpack hi
            obtain ⟨x₂, y₂, hPj, rfl, rfl⟩ := hunpack hj
            have heqIff : cfiQuot hr x₁ = cfiQuot hr x₂ ↔ cfiQuot hr y₁ = cfiQuot hr y₂ := by
              rw [cfiQuot_eq_iff, cfiQuot_eq_iff]
              exact hpre.1.2 i j x₁ y₁ x₂ y₂ (BlockingPos.regularPart_eq_some hPi)
                (BlockingPos.regularPart_eq_some hPj)
            have hadjFail : ¬ ((compCFI G f hr).Adj (cfiQuot hr x₁) (cfiQuot hr x₂) ↔
                (compCFI G g hr).Adj (cfiQuot hr y₁) (cfiQuot hr y₂)) := by
              intro hiff
              rcases hfail heqIff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
            obtain ⟨l, hli, hlj⟩ := hex3 i j
            by_cases hL : (compCFI G f hr).Adj (cfiQuot hr x₁) (cfiQuot hr x₂)
            · have hR : ¬ (compCFI G g hr).Adj (cfiQuot hr y₁) (cfiQuot hr y₂) :=
                fun hR' ↦ hadjFail ⟨fun _ ↦ hR', fun _ ↦ hL⟩
              rw [compCFI_adj_iff] at hL
              obtain ⟨u₁, u₂, hu₁, hu₂, huAdj⟩ := hL
              have hux₁ : cfiEquiv r u₁ x₁ := (cfiQuot_eq_iff hr).1 hu₁
              have hux₂ : cfiEquiv r u₂ x₂ := (cfiQuot_eq_iff hr).1 hu₂
              refine .regularLeft l u₁ fun v₁ ↦ ?_
              by_cases hv₁ : cfiEquiv r v₁ y₁
              · refine .regularLeft i u₂ fun v₂ ↦ .invalid fun hvalid ↦ ?_
                have hP₂l : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) l =
                    some (u₁, v₁, .regular) := by
                  simp [BlockingPos.place_apply, Function.update_of_ne hli]
                have hP₂i : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) i =
                    some (u₂, v₂, .regular) := by
                  simp [BlockingPos.place_apply]
                have hP₂j : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) j =
                    some (x₂, y₂, .regular) := by
                  have hij : j ≠ i := fun h ↦ by
                    subst h
                    have : x₁ = x₂ := by
                      rw [hPi] at hPj
                      simp only [Option.some.injEq, Prod.mk.injEq] at hPj
                      exact hPj.1
                    have : cfiQuot hr x₁ = cfiQuot hr x₂ := congrArg (cfiQuot hr) this
                    rw [this] at hu₁
                    rw [cfiGraph_adj_iff] at huAdj
                    exact hr.nonadj (hr.equiv.trans ((cfiQuot_eq_iff hr).1 hu₁).1
                      (hr.equiv.symm ((cfiQuot_eq_iff hr).1 hu₂).1)) huAdj.1
                  simp [BlockingPos.place_apply, Function.update_of_ne hij,
                    Function.update_of_ne hlj.symm, hPj]
                have hv₂ : cfiEquiv r v₂ y₂ :=
                  (hvalid.1.2 i j u₂ v₂ x₂ y₂ (BlockingPos.regularPart_eq_some hP₂i)
                    (BlockingPos.regularPart_eq_some hP₂j)).1 hux₂
                have hvAdj : (cfiGraph G g).Adj v₁ v₂ :=
                  (hvalid.1.1.pair_iff (BlockingPos.regularPart_eq_some hP₂l)
                    (BlockingPos.regularPart_eq_some hP₂i)).2.1 huAdj
                exact hR ((compCFI_adj_iff g hr _ _).2
                  ⟨v₁, v₂, (cfiQuot_eq_iff hr).2 hv₁, (cfiQuot_eq_iff hr).2 hv₂, hvAdj⟩)
              · refine .invalid fun hvalid ↦ hv₁ ?_
                have hPl : (P.place l u₁ v₁ .regular) l = some (u₁, v₁, .regular) := by
                  simp [BlockingPos.place_apply]
                have hPi' : (P.place l u₁ v₁ .regular) i = some (x₁, y₁, .regular) := by
                  simp [BlockingPos.place_apply, Function.update_of_ne hli.symm, hPi]
                exact (hvalid.1.2 l i u₁ v₁ x₁ y₁ (BlockingPos.regularPart_eq_some hPl)
                  (BlockingPos.regularPart_eq_some hPi')).1 hux₁
            · have hR : (compCFI G g hr).Adj (cfiQuot hr y₁) (cfiQuot hr y₂) := by
                by_contra hR'; exact hadjFail ⟨fun h ↦ absurd h hL, fun h ↦ absurd h hR'⟩
              rw [compCFI_adj_iff] at hR
              obtain ⟨v₁, v₂, hv₁, hv₂, hvAdj⟩ := hR
              have hvy₁ : cfiEquiv r v₁ y₁ := (cfiQuot_eq_iff hr).1 hv₁
              have hvy₂ : cfiEquiv r v₂ y₂ := (cfiQuot_eq_iff hr).1 hv₂
              refine .regularRight l v₁ fun u₁ ↦ ?_
              by_cases hu₁ : cfiEquiv r u₁ x₁
              · refine .regularRight i v₂ fun u₂ ↦ .invalid fun hvalid ↦ ?_
                have hP₂l : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) l =
                    some (u₁, v₁, .regular) := by
                  simp [BlockingPos.place_apply, Function.update_of_ne hli]
                have hP₂i : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) i =
                    some (u₂, v₂, .regular) := by
                  simp [BlockingPos.place_apply]
                have hP₂j : ((P.place l u₁ v₁ .regular).place i u₂ v₂ .regular) j =
                    some (x₂, y₂, .regular) := by
                  have hij : j ≠ i := fun h ↦ by
                    subst h
                    have : y₁ = y₂ := by
                      rw [hPi] at hPj
                      simp only [Option.some.injEq, Prod.mk.injEq] at hPj
                      exact hPj.2.1
                    have : cfiQuot hr y₁ = cfiQuot hr y₂ := congrArg (cfiQuot hr) this
                    rw [this] at hv₁
                    rw [cfiGraph_adj_iff] at hvAdj
                    exact hr.nonadj (hr.equiv.trans ((cfiQuot_eq_iff hr).1 hv₁).1
                      (hr.equiv.symm ((cfiQuot_eq_iff hr).1 hv₂).1)) hvAdj.1
                  simp [BlockingPos.place_apply, Function.update_of_ne hij,
                    Function.update_of_ne hlj.symm, hPj]
                have hu₂ : cfiEquiv r u₂ x₂ :=
                  (hvalid.1.2 i j u₂ v₂ x₂ y₂ (BlockingPos.regularPart_eq_some hP₂i)
                    (BlockingPos.regularPart_eq_some hP₂j)).2 hvy₂
                have huAdj : (cfiGraph G f).Adj u₁ u₂ :=
                  (hvalid.1.1.pair_iff (BlockingPos.regularPart_eq_some hP₂l)
                    (BlockingPos.regularPart_eq_some hP₂i)).2.2 hvAdj
                exact hL ((compCFI_adj_iff f hr _ _).2
                  ⟨u₁, u₂, (cfiQuot_eq_iff hr).2 hu₁, (cfiQuot_eq_iff hr).2 hu₂, huAdj⟩)
              · refine .invalid fun hvalid ↦ hu₁ ?_
                have hPl : (P.place l u₁ v₁ .regular) l = some (u₁, v₁, .regular) := by
                  simp [BlockingPos.place_apply]
                have hPi' : (P.place l u₁ v₁ .regular) i = some (x₁, y₁, .regular) := by
                  simp [BlockingPos.place_apply, Function.update_of_ne hli.symm, hPi]
                exact (hvalid.1.2 l i u₁ v₁ x₁ y₁ (BlockingPos.regularPart_eq_some hPl)
                  (BlockingPos.regularPart_eq_some hPi')).2 hvy₁
        · -- Blocking clash: `Q i = some (q₁, q₂, .regular)` and `Q j = some (q₁, q₂, .blocking)`
          push Not at hblkClash
          obtain ⟨i, j, q₁, q₂, hi, hj, _⟩ := hblkClash
          obtain ⟨x₁, y₁, hPi, rfl, rfl⟩ := hunpack hi
          obtain ⟨x₂, y₂, hPj, hq1, hq2⟩ := hunpack hj
          have hrx : cfiEquiv r x₂ x₁ := (cfiQuot_eq_iff hr).1 hq1
          have hry : cfiEquiv r y₂ y₁ := (cfiQuot_eq_iff hr).1 hq2
          have horig₁ : x₁.origin = y₁.origin :=
            (cfiGraph_color_eq_iff G f g x₁ y₁).1
              (hpre.1.1.color_eq (BlockingPos.regularPart_eq_some hPi))
          have hrel₂ : r x₂.origin y₂.origin :=
            hr.equiv.trans hrx.1 (horig₁ ▸ hr.equiv.symm hry.1)
          have horig₂ : x₂.origin = y₂.origin := hblkOrig j x₂ y₂ hPj hrel₂
          obtain ⟨l, hli, hlj⟩ := hex3 i j
          refine .regularLeft l x₂ fun w ↦ .invalid fun hvalid ↦ ?_
          have hPl : (P.place l x₂ w .regular) l = some (x₂, w, .regular) := by
            simp [BlockingPos.place_apply]
          have hPi' : (P.place l x₂ w .regular) i = some (x₁, y₁, .regular) := by
            simp [BlockingPos.place_apply, Function.update_of_ne hli.symm, hPi]
          have hPj' : (P.place l x₂ w .regular) j = some (x₂, y₂, .blocking) := by
            simp [BlockingPos.place_apply, Function.update_of_ne hlj.symm, hPj]
          have hwOrig : w.origin = y₂.origin :=
            ((cfiGraph_color_eq_iff G f g x₂ w).1
              (hvalid.1.1.color_eq (BlockingPos.regularPart_eq_some hPl))).symm.trans horig₂
          have hwEq : cfiEquiv r w y₁ :=
            (hvalid.1.2 l i x₂ w x₁ y₁ (BlockingPos.regularPart_eq_some hPl)
              (BlockingPos.regularPart_eq_some hPi')).1 hrx
          have hwy₂ : w = y₂ := CFIVertex.ext hwOrig (hwEq.2.trans hry.2.symm)
          exact hvalid.2 l j x₂ y₂ (hwy₂ ▸ hPl) hPj'
      · exact .invalid hpre
    | @regularLeft s Q p q₁ _ ih =>
      intro P hproj hblkOrig
      induction q₁ using Quotient.ind with
      | _ u =>
        refine .regularLeft p u fun v ↦ ih (cfiQuot hr v) (P.place p u v .regular) ?_ ?_
        · ext i
          by_cases hip : i = p
          · subst hip; simp [proj, BlockingPos.place_apply]
          · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip, ← hproj]
        · intro i a b hi
          by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply] at hi
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hblkOrig i a b hi
    | @regularRight s Q p q₂ _ ih =>
      intro P hproj hblkOrig
      induction q₂ using Quotient.ind with
      | _ v =>
        refine .regularRight p v fun u ↦ ih (cfiQuot hr u) (P.place p u v .regular) ?_ ?_
        · ext i
          by_cases hip : i = p
          · subst hip; simp [proj, BlockingPos.place_apply]
          · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip, ← hproj]
        · intro i a b hi
          by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply] at hi
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hblkOrig i a b hi
    | @blocking s Q p q₁ q₂ _ _ ihReg ihBlk =>
      intro P hproj hblkOrig
      induction q₁ using Quotient.ind with
      | _ u =>
        induction q₂ using Quotient.ind with
        | _ v₀ =>
          let v : CFIVertex G :=
            if hrel : r u.origin v₀.origin then liftToOrigin hr u.origin v₀ hrel else v₀
          have hvq : cfiQuot hr v = cfiQuot hr v₀ := by
            dsimp [v]
            split_ifs with hrel
            · exact (cfiQuot_eq_iff hr).2 ⟨hrel, rfl⟩
            · rfl
          refine .blocking p u v
            (ihReg (P.place p u v .regular) ?_ ?_) (ihBlk (P.place p u v .blocking) ?_ ?_)
          · ext i
            by_cases hip : i = p
            · subst hip; simp [proj, BlockingPos.place_apply, hvq]
            · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip, ← hproj]
          · intro i a b hi
            by_cases hip : i = p
            · subst hip; simp [BlockingPos.place_apply] at hi
            · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
              exact hblkOrig i a b hi
          · ext i
            by_cases hip : i = p
            · subst hip; simp [proj, BlockingPos.place_apply, hvq]
            · simp [proj, BlockingPos.place_apply, Function.update_of_ne hip, ← hproj]
          · intro i a b hi hrel
            by_cases hip : i = p
            · subst hip
              simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, _⟩ := hi
              dsimp [v] at hrel ⊢
              split_ifs at hrel ⊢ with hrel'
              · rfl
              · exact absurd hrel hrel'
            · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
              exact hblkOrig i a b hi hrel
  rw [blockingEquiv_iff, duplicatorBlockingWins_iff]
  intro hwin
  exact h (hS hwin BlockingPos.empty (by ext i; simp [proj, BlockingPos.empty_apply])
    (fun _ _ _ hi _ ↦ by simp [BlockingPos.empty_apply] at hi))

end PrecompGames

end Papers.arxiv_2407_17947
