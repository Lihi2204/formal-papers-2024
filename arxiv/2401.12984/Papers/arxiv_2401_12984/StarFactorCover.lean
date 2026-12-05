module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.Hall.Basic

/-!
# Star Factors and the Amahashi–Kano Characterization

This module develops the combinatorial theory of $S(k)$-star factors and star-factor
edge-covering in finite simple graphs for `Papers/arxiv-2401.12984`:

1. **Star components and $S(k)$-factors (`IsStarComponentUpTo`, `IsStarFactor`)**: a spanning
   subgraph $F \le G$ whose connected components are stars $K_{1,m}$ with $1 \le m \le k$,
   equipped with complete-bipartite isomorphism equivalences, center-assignment equivalences,
   tree/degree structure, and the $k = 1$ equivalence with $1$-factors.
2. **Star factors covering every edge in $K_{1,1}$ or $K_{1,2}$
   (`HasStarFactorWithEdgeInK11OrK12`)**: existence of an $S(k)$-factor of $G$ together with,
   for every edge $uv \in E(G)$, an $S(k)$-factor containing $uv$ inside a component of order
   $2$ or $3$ (isomorphic to $K_{1,1}$ or $K_{1,2}$).
3. **Deleted-set isolated vertex count (`isolatedCount`)**: the number $i(G - S)$ of isolated
   vertices of $G - S$, proved equal to the number of singleton connected components of
   $G[(S : \mathrm{Set}\ V)^c]$.
4. **Amahashi–Kano $S(k)$-factor characterization (`exists_isStarFactor_iff`)**: for $k \ge 2$,
   a finite simple graph $G$ has an $S(k)$-factor if and only if $i(G - T) \le k |T|$ for all
   $T \subseteq V(G)$, proved under standard Lean axioms via Hall's Marriage Theorem on
   replicated centers.

## Main declarations

- `Papers.arxiv_2401_12984.IsStarComponentUpTo`
- `Papers.arxiv_2401_12984.IsStarFactor`
- `Papers.arxiv_2401_12984.HasStarFactorWithEdgeInK11OrK12`
- `Papers.arxiv_2401_12984.isolatedCount`
- `Papers.arxiv_2401_12984.exists_isStarFactor_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12984v1`):
- Section 1 (`lines 37–43, 68–79`): $K_{1,m}$, $S(k)$-factors (reading line 41's printed
  $K_{1,1}, \dots, K_{1,n}$ as $K_{1,1}, \dots, K_{1,k}$, matching $S(k) = \{K_{1,1}, \dots,
  K_{1,k}\}$ and the next sentence *"A $\{K_{1,1}\}$-factor is a $1$-factor"*), $1$-factors as
  $\{K_{1,1}\}$-factors, and $S(k)$-factors with a $K_{1,1}$ or $K_{1,2}$ component containing any
  given edge.
- Section 2 (`line 158`): isolated vertex count $i(G)$ and $i(G - S)$.
- Amahashi–Kano characterization (`k ≥ 2`) supporting Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12984

/-! ### 1. Star Components and $S(k)$-Factors -/

section StarDefs

variable {V W : Type*}

/-- A graph `H` on vertex type `W` is a star component of order between `2` and `k + 1`
(i.e. isomorphic to `K_{1, m}` for some `1 ≤ m ≤ k`) if `W` has cardinality between `2` and
`k + 1` and `H = SimpleGraph.starGraph r` for some center vertex `r : W`. -/
def IsStarComponentUpTo (k : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ r : W, 2 ≤ Nat.card W ∧ Nat.card W ≤ k + 1 ∧ H = SimpleGraph.starGraph r

/-- Definitional expansion of `IsStarComponentUpTo`. -/
lemma isStarComponentUpTo_def (k : ℕ) (H : SimpleGraph W) :
    IsStarComponentUpTo k H =
      (∃ r : W, 2 ≤ Nat.card W ∧ Nat.card W ≤ k + 1 ∧ H = SimpleGraph.starGraph r) := by rfl

@[simp, grind =]
lemma isStarComponentUpTo_iff (k : ℕ) (H : SimpleGraph W) :
    IsStarComponentUpTo k H ↔
      ∃ r : W, 2 ≤ Nat.card W ∧ Nat.card W ≤ k + 1 ∧ H = SimpleGraph.starGraph r := by rfl

/-- An `S(k)`-factor of `G` is a spanning subgraph `F ≤ G` each of whose connected components
induces a star `K_{1, m}` with `1 ≤ m ≤ k`. -/
def IsStarFactor (k : ℕ) (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ C : F.ConnectedComponent, IsStarComponentUpTo k (F.induce C.supp)

/-- Definitional expansion of `IsStarFactor`. -/
lemma isStarFactor_def (k : ℕ) (G F : SimpleGraph V) :
    IsStarFactor k G F =
      (F ≤ G ∧ ∀ C : F.ConnectedComponent, IsStarComponentUpTo k (F.induce C.supp)) := by rfl

@[simp, grind =]
lemma isStarFactor_iff (k : ℕ) (G F : SimpleGraph V) :
    IsStarFactor k G F ↔
      F ≤ G ∧ ∀ C : F.ConnectedComponent, IsStarComponentUpTo k (F.induce C.supp) := by rfl

/-- `G` has an `S(k)`-factor in which a component isomorphic to `K_{1,1}` or `K_{1,2}` contains
any given edge if `G` admits an `S(k)`-factor and every edge `uv` of `G` belongs to some
`S(k)`-factor `F` of `G` whose component containing `u` (and `v`) has at most `3` vertices. -/
def HasStarFactorWithEdgeInK11OrK12 (k : ℕ) (G : SimpleGraph V) : Prop :=
  (∃ F : SimpleGraph V, IsStarFactor k G F) ∧
    ∀ ⦃u v : V⦄, G.Adj u v →
      ∃ F : SimpleGraph V, IsStarFactor k G F ∧ F.Adj u v ∧
        (F.connectedComponentMk u).supp.ncard ≤ 3

/-- Definitional expansion of `HasStarFactorWithEdgeInK11OrK12`. -/
lemma hasStarFactorWithEdgeInK11OrK12_def (k : ℕ) (G : SimpleGraph V) :
    HasStarFactorWithEdgeInK11OrK12 k G =
      ((∃ F : SimpleGraph V, IsStarFactor k G F) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ∃ F : SimpleGraph V, IsStarFactor k G F ∧ F.Adj u v ∧
            (F.connectedComponentMk u).supp.ncard ≤ 3) := by rfl

@[simp, grind =]
lemma hasStarFactorWithEdgeInK11OrK12_iff_def (k : ℕ) (G : SimpleGraph V) :
    HasStarFactorWithEdgeInK11OrK12 k G ↔
      (∃ F : SimpleGraph V, IsStarFactor k G F) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ∃ F : SimpleGraph V, IsStarFactor k G F ∧ F.Adj u v ∧
            (F.connectedComponentMk u).supp.ncard ≤ 3 := by rfl

private noncomputable def starGraphIsoCompleteBipartiteUnit (r : W) [Finite W] :
    SimpleGraph.starGraph r ≃g
      completeBipartiteGraph Unit (Fin (Nat.card W - 1)) := by
  classical
  have hcard : Nat.card {x : W // x ≠ r} = Nat.card W - 1 := by
    have hsum : Nat.card ({x : W // x = r} ⊕ {x : W // x ≠ r}) = Nat.card W :=
      Nat.card_congr (Equiv.sumCompl (· = r))
    rw [Nat.card_sum, Nat.card_unique] at hsum; omega
  let eFin : {x : W // x ≠ r} ≃ Fin (Nat.card W - 1) := Finite.equivFinOfCardEq hcard
  let eVert : W ≃ Unit ⊕ Fin (Nat.card W - 1) :=
    { toFun := fun x ↦ if hx : x = r then Sum.inl () else Sum.inr (eFin ⟨x, hx⟩)
      invFun := fun s ↦ match s with | Sum.inl () => r | Sum.inr i => (eFin.symm i).1
      left_inv := fun x ↦ by by_cases hx : x = r <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | i
        · simp
        · simp [(eFin.symm i).2] }
  refine ⟨eVert, ?_⟩
  intro x y
  rw [← SimpleGraph.starGraph_inl_unitMk]
  simp only [SimpleGraph.starGraph_adj, ne_eq, eVert.apply_eq_iff_eq]
  have hiff : ∀ z : W, eVert z = Sum.inl () ↔ z = r := fun z ↦ by
    by_cases hz : z = r <;> simp [eVert, hz]
  rw [hiff x, hiff y]

private def completeBipartiteFin1UnitIso (m : ℕ) :
    completeBipartiteGraph Unit (Fin m) ≃g completeBipartiteGraph (Fin 1) (Fin m) :=
  { toEquiv := Equiv.sumCongr (Equiv.equivPUnit (Fin 1)).symm (Equiv.refl (Fin m))
    map_rel_iff' := fun {a b} ↦ by rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp }

private def completeBipartiteFinCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    completeBipartiteGraph (Fin 1) (Fin m₁) ≃g completeBipartiteGraph (Fin 1) (Fin m₂) :=
  { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 1)) (finCongr h)
    map_rel_iff' := fun {a b} ↦ by rcases a with i | i <;> rcases b with j | j <;> simp }

/-- `IsStarComponentUpTo k H` is equivalent to `H` being isomorphic to
`completeBipartiteGraph Unit (Fin m)` for some `1 ≤ m ≤ k` (when `W` is finite). -/
theorem isStarComponentUpTo_iff_completeBipartite_unit [Finite W] (k : ℕ) (H : SimpleGraph W) :
    IsStarComponentUpTo k H ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ Nonempty (H ≃g completeBipartiteGraph Unit (Fin m)) := by
  constructor
  · rintro ⟨r, h2, hk, rfl⟩
    exact ⟨Nat.card W - 1, by omega, by omega, ⟨starGraphIsoCompleteBipartiteUnit r⟩⟩
  · rintro ⟨m, hm1, hmk, ⟨φ⟩⟩
    have hcard : Nat.card W = m + 1 := by
      rw [Nat.card_congr φ.toEquiv, Nat.card_sum, Nat.card_unique, Nat.card_fin]; omega
    refine ⟨φ.symm (Sum.inl ()), by omega, by omega, ?_⟩
    ext x y
    rw [SimpleGraph.starGraph_adj, ← φ.map_rel_iff]
    have hadj : ∀ a b : Unit ⊕ Fin m,
        (completeBipartiteGraph Unit (Fin m)).Adj a b ↔
          a ≠ b ∧ (a = Sum.inl () ∨ b = Sum.inl ()) := fun a b ↦ by
      rw [← SimpleGraph.starGraph_inl_unitMk, SimpleGraph.starGraph_adj]
    rw [hadj (φ x) (φ y)]
    refine and_congr φ.injective.ne_iff (or_congr ?_ ?_) <;>
      exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩

/-- `IsStarComponentUpTo k H` is equivalent to `H` being isomorphic to `K_{1, m}`
(`completeBipartiteGraph (Fin 1) (Fin m)`) for some `1 ≤ m ≤ k` (when `W` is finite). -/
theorem isStarComponentUpTo_iff_completeBipartite_fin1 [Finite W] (k : ℕ) (H : SimpleGraph W) :
    IsStarComponentUpTo k H ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ Nonempty (H ≃g completeBipartiteGraph (Fin 1) (Fin m)) := by
  rw [isStarComponentUpTo_iff_completeBipartite_unit]
  exact ⟨fun ⟨m, hm1, hmk, ⟨φ⟩⟩ ↦ ⟨m, hm1, hmk, ⟨φ.trans (completeBipartiteFin1UnitIso m)⟩⟩,
    fun ⟨m, hm1, hmk, ⟨ψ⟩⟩ ↦ ⟨m, hm1, hmk, ⟨ψ.trans (completeBipartiteFin1UnitIso m).symm⟩⟩⟩

/-- Every star component `IsStarComponentUpTo k H` is a tree. -/
theorem IsStarComponentUpTo.isTree {k : ℕ} {H : SimpleGraph W} (h : IsStarComponentUpTo k H) :
    H.IsTree := by
  rcases h with ⟨r, _, _, rfl⟩; exact SimpleGraph.isTree_starGraph r

/-- Monotonicity of `IsStarComponentUpTo` in the star-size bound `k`. -/
theorem IsStarComponentUpTo.mono {k k' : ℕ} {H : SimpleGraph W} (hk : k ≤ k')
    (h : IsStarComponentUpTo k H) : IsStarComponentUpTo k' H := by
  rcases h with ⟨r, h2, hle, rfl⟩; exact ⟨r, h2, by omega, rfl⟩

/-- Monotonicity of `IsStarFactor` in the star-size bound `k`. -/
theorem IsStarFactor.mono_k {k k' : ℕ} {G F : SimpleGraph V} (hk : k ≤ k')
    (h : IsStarFactor k G F) : IsStarFactor k' G F :=
  ⟨h.1, fun C ↦ (h.2 C).mono hk⟩

/-- Monotonicity of `IsStarFactor` in the ambient graph `G`. -/
theorem IsStarFactor.mono_graph {k : ℕ} {G G' F : SimpleGraph V} (hGG' : G ≤ G')
    (h : IsStarFactor k G F) : IsStarFactor k G' F :=
  ⟨h.1.trans hGG', h.2⟩

/-- In any `S(k)`-factor `F`, every connected component has between `2` and `k + 1` vertices,
induces a tree, and possesses a center vertex adjacent in `F` to all other vertices of the
component (which are pairwise non-adjacent in `F`). -/
theorem IsStarFactor.component_structure {k : ℕ} {G F : SimpleGraph V}
    (hF : IsStarFactor k G F) (C : F.ConnectedComponent) :
    2 ≤ C.supp.ncard ∧ C.supp.ncard ≤ k + 1 ∧ (F.induce C.supp).IsTree ∧
      ∃ c ∈ C.supp, (∀ x ∈ C.supp, x ≠ c → F.Adj c x) ∧
        (∀ x ∈ C.supp, ∀ y ∈ C.supp, x ≠ c → y ≠ c → ¬ F.Adj x y) := by
  obtain ⟨r, h2, hk, hEq⟩ := hF.2 C
  have hncard : C.supp.ncard = Nat.card C.supp := rfl
  refine ⟨by omega, by omega, hEq ▸ SimpleGraph.isTree_starGraph r, r.1, r.2, ?_, ?_⟩
  · intro x hx hne
    have hadj : (F.induce C.supp).Adj r ⟨x, hx⟩ := by
      rw [hEq, SimpleGraph.starGraph_adj]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, Or.inl rfl⟩
    exact hadj
  · intro x hx y hy hxc hyc hadj
    have hadj' : (F.induce C.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    rw [hEq, SimpleGraph.starGraph_adj] at hadj'
    rcases hadj'.2 with hxr | hyr
    · exact hxc (congrArg Subtype.val hxr)
    · exact hyc (congrArg Subtype.val hyr)

/-- Every vertex in a finite `S(k)`-factor `F` has degree `1 ≤ F.degree v ≤ k`. -/
theorem IsStarFactor.degree_bounds [Fintype V] {k : ℕ} {G F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : IsStarFactor k G F) (v : V) :
    1 ≤ F.degree v ∧ F.degree v ≤ k := by
  classical
  let C := F.connectedComponentMk v
  have hvC : v ∈ C.supp := rfl
  obtain ⟨h2, hk, _, c, hcC, hcadj, hnonadj⟩ := hF.component_structure C
  by_cases hvc : v = c
  · subst hvc
    have hEq : (F.neighborFinset v : Set V) = C.supp \ {v} := by
      ext w
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun hw ↦ ⟨(C.mem_supp_congr_adj hw).mp hvC, hw.ne'⟩,
        fun ⟨hwC, hwne⟩ ↦ hcadj w hwC hwne⟩
    have hncard : (F.neighborFinset v : Set V).ncard = C.supp.ncard - 1 := by
      rw [hEq, Set.ncard_sdiff_singleton_of_mem hvC]
    rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hncard
    omega
  · have hEq : F.neighborFinset v = {c} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hwc ↦ hwc ▸ (hcadj v hvC hvc).symm⟩
      by_contra hwc
      exact hnonadj v hvC w ((C.mem_supp_congr_adj hw).mp hvC) hvc hwc hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hEq, Finset.card_singleton]
    exact ⟨le_rfl, by omega⟩

/-- Graph generated by a center assignment `c : V → V`: two distinct vertices are adjacent iff one
is the assigned center of the other. -/
def centerGraph (c : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (c x = y ∨ c y = x)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `centerGraph`. -/
lemma centerGraph_def (c : V → V) :
    (centerGraph c).Adj = fun x y ↦ x ≠ y ∧ (c x = y ∨ c y = x) := by rfl

@[simp, grind =]
lemma centerGraph_adj (c : V → V) (x y : V) :
    (centerGraph c).Adj x y ↔ x ≠ y ∧ (c x = y ∨ c y = x) := by rfl

/-- An idempotent center assignment `c : V → V` (`c (c v) = c v`) whose fibers of non-center
leaves around each center have cardinality in `[1, k]` and follow edges of `G` produces an
`S(k)`-factor `centerGraph c` of `G` whose component of `v` has support `{x | c x = c v}`. -/
theorem isStarFactor_centerGraph [Finite V] {k : ℕ} {G : SimpleGraph V} (c : V → V)
    (hidem : ∀ v : V, c (c v) = c v)
    (hadj : ∀ v : V, c v ≠ v → G.Adj v (c v))
    (hcard : ∀ r : V, c r = r →
      1 ≤ {x : V | x ≠ r ∧ c x = r}.ncard ∧ {x : V | x ≠ r ∧ c x = r}.ncard ≤ k) :
    IsStarFactor k G (centerGraph c) ∧
      ∀ v : V, ((centerGraph c).connectedComponentMk v).supp = {x : V | c x = c v} := by
  let F := centerGraph c
  have hle : F ≤ G := by
    rintro x y ⟨hne, hcx | hcy⟩
    · subst hcx; exact hadj x hne.symm
    · subst hcy; exact (hadj y hne).symm
  have hreach_center : ∀ v : V, F.Reachable v (c v) := fun v ↦ by
    by_cases hv : v = c v
    · exact hv ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨hv, Or.inl rfl⟩
  have hsame_c : ∀ {x y : V}, F.Reachable x y → c x = c y := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b d hab _ ih =>
      rcases hab.2 with hcab | hcba <;> [rw [← ih, ← hcab, hidem]; rw [← ih, ← hcba, hidem]]
  have hsupp : ∀ v : V, (F.connectedComponentMk v).supp = {x : V | c x = c v} := fun v ↦ by
    ext x; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_ofPred_eq]
    exact ⟨hsame_c, fun hcx ↦ (hreach_center x).trans (hcx ▸ (hreach_center v).symm)⟩
  refine ⟨⟨hle, fun C ↦ ?_⟩, hsupp⟩
  obtain ⟨v, hvC⟩ := C.nonempty_supp
  have hCv : F.connectedComponentMk v = C := hvC; subst hCv
  let r := c v
  have hcr : c r = r := hidem v
  have hrC : r ∈ (F.connectedComponentMk v).supp := by rw [hsupp]; exact hcr
  have hleaf_eq : {x : V | c x = r}.ncard = {x : V | x ≠ r ∧ c x = r}.ncard + 1 := by
    have hins : {x : V | c x = r} = insert r {x : V | x ≠ r ∧ c x = r} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hxr : x = r <;> simp [hxr, hcr]
    rw [hins, Set.ncard_insert_of_notMem]; simp
  have hcard_supp : Nat.card (F.connectedComponentMk v).supp = {x : V | c x = r}.ncard := by
    change (F.connectedComponentMk v).supp.ncard = _; rw [hsupp]
  obtain ⟨h1, hk'⟩ := hcard r hcr
  refine ⟨⟨r, hrC⟩, by omega, by omega, ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : c x = r := by have : x ∈ (F.connectedComponentMk v).supp := hx; rwa [hsupp] at this
  have hy' : c y = r := by have : y ∈ (F.connectedComponentMk v).supp := hy; rwa [hsupp] at this
  rw [SimpleGraph.starGraph_adj]
  change (x ≠ y ∧ (c x = y ∨ c y = x)) ↔
    (⟨x, hx⟩ : (F.connectedComponentMk v).supp) ≠ ⟨y, hy⟩ ∧
      ((⟨x, hx⟩ : (F.connectedComponentMk v).supp) = ⟨r, hrC⟩ ∨
        (⟨y, hy⟩ : (F.connectedComponentMk v).supp) = ⟨r, hrC⟩)
  refine and_congr ⟨fun hne h ↦ hne (congrArg Subtype.val h),
    fun hne h ↦ hne (Subtype.ext h)⟩ ?_
  simp only [← Subtype.coe_inj]
  exact ⟨fun h ↦ h.elim (fun hcy ↦ Or.inr (hcy.symm.trans hx'))
    (fun hcx ↦ Or.inl (hcx.symm.trans hy')),
    fun h ↦ h.elim (fun hxr ↦ Or.inr (hy'.trans hxr.symm))
      (fun hyr ↦ Or.inl (hx'.trans hyr.symm))⟩

/-- Characterization of `IsStarFactor k G F` via an idempotent center assignment `c : V → V`. -/
theorem exists_isStarFactor_iff_exists_centerAssignment [Finite V] {k : ℕ} {G : SimpleGraph V} :
    (∃ F : SimpleGraph V, IsStarFactor k G F) ↔
      ∃ c : V → V,
        (∀ v : V, c (c v) = c v) ∧
        (∀ v : V, c v ≠ v → G.Adj v (c v)) ∧
        (∀ r : V, c r = r →
          1 ≤ {x : V | x ≠ r ∧ c x = r}.ncard ∧ {x : V | x ≠ r ∧ c x = r}.ncard ≤ k) := by
  constructor
  · rintro ⟨F, hF⟩
    choose rC hr2 hrk hrEq using hF.2
    let c : V → V := fun v ↦ (rC (F.connectedComponentMk v)).1
    refine ⟨c, fun v ↦ ?_, fun v hne ↦ ?_, fun r hcr ↦ ?_⟩
    · have hmem : (rC (F.connectedComponentMk v)).1 ∈ (F.connectedComponentMk v).supp :=
        (rC (F.connectedComponentMk v)).2
      change (rC (F.connectedComponentMk (rC (F.connectedComponentMk v)).1)).1 = _
      rw [hmem]
    · let C := F.connectedComponentMk v
      have hadjF : (F.induce C.supp).Adj ⟨v, rfl⟩ (rC C) := by
        rw [hrEq C, SimpleGraph.starGraph_adj]
        exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, Or.inr rfl⟩
      exact hF.1 hadjF
    · let C := F.connectedComponentMk r
      have hr_eq : rC C = ⟨r, rfl⟩ := Subtype.ext hcr
      have h2 : ∀ x : V, c x = r ↔ x ∈ C.supp := fun x ↦ by
        refine ⟨fun hcx ↦ ?_, fun hxC ↦ ?_⟩
        · have hmem := (rC (F.connectedComponentMk x)).2
          rw [show (rC (F.connectedComponentMk x)).1 = r from hcx] at hmem
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hmem.symm
        · have hEqC : F.connectedComponentMk x = C := hxC
          change (rC (F.connectedComponentMk x)).1 = r; rw [hEqC, hr_eq]
      have hset : C.supp = insert r {x : V | x ≠ r ∧ c x = r} := by
        ext x; simp only [← h2 x, Set.mem_insert_iff, Set.mem_ofPred_eq]
        by_cases hxr : x = r <;> simp [hxr, hcr]
      have hcardC : Nat.card C.supp = {x : V | x ≠ r ∧ c x = r}.ncard + 1 := by
        change C.supp.ncard = _; rw [hset, Set.ncard_insert_of_notMem (by simp)]
      have := hr2 C; have := hrk C; omega
  · rintro ⟨c, hidem, hadj, hcard⟩
    exact ⟨centerGraph c, (isStarFactor_centerGraph c hidem hadj hcard).1⟩

/-- At `k = 1`, an `S(1)`-factor (`{K_{1,1}}`-factor) of a finite graph `G` is equivalently a
`1`-factor (`F ≤ G ∧ ∀ v, F.degree v = 1`). -/
theorem isStarFactor_one_iff [Fintype V] {G F : SimpleGraph V} [DecidableRel F.Adj] :
    IsStarFactor 1 G F ↔ F ≤ G ∧ ∀ v : V, F.degree v = 1 := by
  classical
  refine ⟨fun hF ↦ ⟨hF.1, fun v ↦ by have := hF.degree_bounds v; omega⟩, ?_⟩
  rintro ⟨hle, hdeg⟩
  refine ⟨hle, fun C ↦ ?_⟩
  obtain ⟨v, hvC⟩ := C.nonempty_supp
  obtain ⟨w, hvw, hwuniq⟩ :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := F) (v := v)).mp (hdeg v)
  obtain ⟨z, _, hzuniq⟩ :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := F) (v := w)).mp (hdeg w)
  have hzv : v = z := hzuniq v hvw.symm
  have hwC : w ∈ C.supp := (C.mem_supp_congr_adj hvw).mp hvC
  have hclosed : ∀ x y : V, (x = v ∨ x = w) → F.Adj x y → (y = v ∨ y = w) := by
    rintro x y (rfl | rfl) hxy
    · exact Or.inr (hwuniq y hxy)
    · exact Or.inl ((hzuniq y hxy).trans hzv.symm)
  have hwalk : ∀ {a b : V}, F.Walk a b → (a = v ∨ a = w) → (b = v ∨ b = w) := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a d _ had _ ih => exact fun ha ↦ ih (hclosed a d ha had)
  have hsupp : C.supp = {v, w} := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hxC ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hvC) (fun h ↦ h ▸ hwC)⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hvC.trans hxC.symm)
    exact hwalk p (Or.inl rfl)
  have hcard : Nat.card C.supp = 2 := by change C.supp.ncard = 2; rw [hsupp, Set.ncard_pair hvw.ne]
  refine ⟨⟨v, hvC⟩, by omega, by omega, ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : x = v ∨ x = w := by simpa [hsupp] using hx
  have hy' : y = v ∨ y = w := by simpa [hsupp] using hy
  change F.Adj x y ↔ (⟨x, hx⟩ : C.supp) ≠ ⟨y, hy⟩ ∧
    ((⟨x, hx⟩ : C.supp) = ⟨v, hvC⟩ ∨ (⟨y, hy⟩ : C.supp) = ⟨v, hvC⟩)
  simp only [ne_eq, Subtype.mk.injEq]
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    simp [hvw, hvw.symm, hvw.ne, hvw.ne']

/-- In an `S(k)`-factor `F`, the component of `u` has at most `3` vertices if and only if it is
isomorphic to `K_{1,1}` or `K_{1,2}`. -/
theorem IsStarFactor.ncard_supp_le_three_iff [Finite V] {k : ℕ} {G F : SimpleGraph V}
    (hF : IsStarFactor k G F) (u : V) :
    (F.connectedComponentMk u).supp.ncard ≤ 3 ↔
      Nonempty (F.induce (F.connectedComponentMk u).supp ≃g
          completeBipartiteGraph (Fin 1) (Fin 1)) ∨
        Nonempty (F.induce (F.connectedComponentMk u).supp ≃g
          completeBipartiteGraph (Fin 1) (Fin 2)) := by
  obtain ⟨r, h2, _, hEq⟩ := hF.2 (F.connectedComponentMk u)
  have hncard : (F.connectedComponentMk u).supp.ncard =
      Nat.card (F.connectedComponentMk u).supp := by
    rw [SimpleGraph.ConnectedComponent.ncard_supp]; rfl
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hor : Nat.card (F.connectedComponentMk u).supp = 2 ∨
        Nat.card (F.connectedComponentMk u).supp = 3 := by omega
    rcases hor with hc2 | hc3
    · exact Or.inl ⟨hEq ▸ ((starGraphIsoCompleteBipartiteUnit r).trans
        (completeBipartiteFin1UnitIso _)).trans (completeBipartiteFinCongr (by omega))⟩
    · exact Or.inr ⟨hEq ▸ ((starGraphIsoCompleteBipartiteUnit r).trans
        (completeBipartiteFin1UnitIso _)).trans (completeBipartiteFinCongr (by omega))⟩
  · intro hor
    rcases hor with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · have : Nat.card (F.connectedComponentMk u).supp = 2 := by
        rw [Nat.card_congr φ.toEquiv, Nat.card_sum, Nat.card_fin]
      omega
    · have : Nat.card (F.connectedComponentMk u).supp = 3 := by
        rw [Nat.card_congr φ.toEquiv, Nat.card_sum, Nat.card_fin, Nat.card_fin]
      omega

end StarDefs

/-! ### 2. Deleted-Set Isolated Vertex Count -/

section IsolatedCount

variable {V : Type*} [Fintype V]

/-- Number of isolated vertices $i(G - S)$ in the vertex-deleted graph $G - S$. -/
noncomputable def isolatedCount (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w).card

/-- Definitional expansion of `isolatedCount` via `Set.ncard`. -/
lemma isolatedCount_eq_ncard (G : SimpleGraph V) (S : Finset V) :
    isolatedCount G S = {v : V | v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w}.ncard := by
  classical
  unfold isolatedCount
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- Unfolding formula for `isolatedCount` when decidability instances are available. -/
@[simp, grind =]
lemma isolatedCount_eq_card_filter [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    isolatedCount G S =
      (Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w).card := by
  classical
  unfold isolatedCount; congr 1; ext v; simp

@[simp]
lemma isolatedCount_univ (G : SimpleGraph V) :
    isolatedCount G Finset.univ = 0 := by
  classical
  simp [isolatedCount_eq_card_filter]

/-- `isolatedCount G S` equals the number of singleton connected components (`C.supp.ncard = 1`)
of the induced subgraph `G.induce (S : Set V)ᶜ`. -/
theorem isolatedCount_eq_ncard_singleton_components (G : SimpleGraph V) (S : Finset V) :
    isolatedCount G S =
      {C : (G.induce (S : Set V)ᶜ).ConnectedComponent | C.supp.ncard = 1}.ncard := by
  classical
  let H := G.induce (S : Set V)ᶜ
  rw [isolatedCount_eq_ncard]
  have hiso_iff : ∀ (v : V) (hv : v ∈ (S : Set V)ᶜ),
      (∀ w : V, w ∉ S → ¬ G.Adj v w) ↔
        (H.connectedComponentMk ⟨v, hv⟩).supp = {⟨v, hv⟩} := fun v hv ↦ by
    constructor
    · intro hno; ext ⟨w, hw⟩
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
        Subtype.mk.injEq, SimpleGraph.ConnectedComponent.eq]
      refine ⟨fun hr ↦ ?_, fun hEq ↦ hEq ▸ SimpleGraph.Reachable.rfl⟩
      by_contra hne
      obtain ⟨u, hadj⟩ := hr.symm.nonempty_neighborSet_left (Subtype.coe_ne_coe.mp hne).symm
      exact hno u.1 u.2 hadj
    · intro hsupp w hw hadj
      have hmem : (⟨w, hw⟩ : ↥(S : Set V)ᶜ) ∈ (H.connectedComponentMk ⟨v, hv⟩).supp :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm
      rw [hsupp, Set.mem_singleton_iff, Subtype.mk.injEq] at hmem
      exact G.ne_of_adj hadj hmem.symm
  refine Set.ncard_congr (fun v hv ↦ H.connectedComponentMk ⟨v, hv.1⟩)
    (fun v hv ↦ ?_) (fun v₁ v₂ hv₁ hv₂ hEq ↦ ?_) (fun C hC ↦ ?_)
  · change (H.connectedComponentMk ⟨v, hv.1⟩).supp.ncard = 1
    rw [(hiso_iff v hv.1).mp hv.2, Set.ncard_singleton]
  · have hm : (⟨v₁, hv₁.1⟩ : ↥(S : Set V)ᶜ) ∈ (H.connectedComponentMk ⟨v₂, hv₂.1⟩).supp := hEq
    rw [(hiso_iff v₂ hv₂.1).mp hv₂.2, Set.mem_singleton_iff, Subtype.mk.injEq] at hm; exact hm
  · obtain ⟨⟨v, hv⟩, hsupp⟩ := Set.ncard_eq_one.mp hC
    have hCv : H.connectedComponentMk ⟨v, hv⟩ = C := by
      have hm : (⟨v, hv⟩ : ↥(S : Set V)ᶜ) ∈ C.supp := by rw [hsupp]; exact Set.mem_singleton _
      exact hm
    exact ⟨v, ⟨hv, (hiso_iff v hv).mpr (hCv ▸ hsupp)⟩, hCv⟩

end IsolatedCount

/-! ### 3. Amahashi–Kano $S(k)$-Factor Characterization ($k \ge 2$) -/

section AmahashiKano

variable {V : Type*} [Fintype V]

/-- Double-counting necessity bound: if `F` is an `S(k)`-factor of `G`, then for any vertex set
`T : Finset V`, the number of isolated vertices of `G - T` is at most the sum of `F`-degrees of
vertices in `T`. -/
private lemma isolatedCount_le_sum_degree_of_isStarFactor {k : ℕ}
    {G F : SimpleGraph V} [DecidableRel F.Adj] (hF : IsStarFactor k G F) (T : Finset V) :
    isolatedCount G T ≤ ∑ t ∈ T, F.degree t := by
  classical
  let I := Finset.univ.filter fun v : V ↦ v ∉ T ∧ ∀ w : V, w ∉ T → ¬ G.Adj v w
  have hsub : ∀ v ∈ I, F.neighborFinset v ⊆ T := by
    intro v hvI w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_contra hwT
    exact (Finset.mem_filter.mp hvI).2.2 w hwT (hF.1 hw)
  have h1 : I.card ≤ ∑ v ∈ I, (F.neighborFinset v).card := by
    calc
      I.card = ∑ _v ∈ I, 1 := by simp
      _ ≤ ∑ v ∈ I, (F.neighborFinset v).card := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (hF.degree_bounds v).1
  have h2 : ∑ v ∈ I, (F.neighborFinset v).card =
      ∑ v ∈ I, (T.filter fun t ↦ F.Adj v t).card := by
    refine Finset.sum_congr rfl fun v hvI ↦ ?_
    congr 1
    ext t
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun hadj ↦ ⟨hsub v hvI ((SimpleGraph.mem_neighborFinset F v t).mpr hadj), hadj⟩,
      fun ⟨_, hadj⟩ ↦ hadj⟩
  have h3 : ∑ v ∈ I, (T.filter fun t ↦ F.Adj v t).card =
      ∑ t ∈ T, (I.filter fun v ↦ F.Adj v t).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∑ t ∈ T, (I.filter fun v ↦ F.Adj v t).card ≤ ∑ t ∈ T, F.degree t := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun v hv ↦ ?_
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hv).2.symm
  have hiso : isolatedCount G T = I.card := by
    unfold isolatedCount; congr 1
  omega

/-- Necessity of the Amahashi–Kano condition: if `G` has an `S(k)`-factor, then
`isolatedCount G T ≤ k * T.card` for every `T : Finset V`. -/
theorem isolatedCount_le_mul_card_of_isStarFactor {k : ℕ} {G F : SimpleGraph V}
    (hF : IsStarFactor k G F) (T : Finset V) :
    isolatedCount G T ≤ k * T.card := by
  classical
  calc
    isolatedCount G T ≤ ∑ t ∈ T, F.degree t := isolatedCount_le_sum_degree_of_isStarFactor hF T
    _ ≤ ∑ _t ∈ T, k := Finset.sum_le_sum fun t _ ↦ (hF.degree_bounds t).2
    _ = k * T.card := by simp [Nat.mul_comm]

/-- Tight-set Hall reduction: if `G` satisfies the Amahashi–Kano bound (`k ≥ 2`), `T : Finset W`
is nonempty with `isolatedCount G T = k * T.card`, and the induced subgraph on
`{w : W // w ∈ U_rem}` admits an `S(k)`-factor, then `G` admits an `S(k)`-factor. -/
private lemma exists_isStarFactor_of_tight_set {W : Type*} [Fintype W] {k : ℕ}
    (hk : 2 ≤ k) (G : SimpleGraph W)
    (hAK : ∀ S : Finset W, isolatedCount G S ≤ k * S.card)
    {T I_T U_rem : Finset W}
    (hI_T : ∀ v : W, v ∈ I_T ↔ v ∉ T ∧ ∀ z : W, z ∉ T → ¬ G.Adj v z)
    (hU_rem : ∀ w : W, w ∈ U_rem ↔ w ∉ T ∧ w ∉ I_T)
    (hT_eq : isolatedCount G T = k * T.card)
    (hrem : (∀ S' : Finset {w : W // w ∈ U_rem},
      isolatedCount (G.induce {w : W | w ∈ U_rem}) S' ≤ k * S'.card) →
      ∃ F' : SimpleGraph {w : W // w ∈ U_rem},
        IsStarFactor k (G.induce {w : W | w ∈ U_rem}) F') :
    ∃ F : SimpleGraph W, IsStarFactor k G F := by
  classical
  have hcI : I_T.card = k * T.card := by
    have : isolatedCount G T = I_T.card := by
      unfold isolatedCount; congr 1; ext v; simp [hI_T]
    omega
  have hTI_disj : Disjoint T I_T :=
    Finset.disjoint_left.mpr fun x hxT hxI ↦ ((hI_T x).mp hxI).1 hxT
  let hallNeigh : {x : W // x ∈ I_T} → Finset ({t : W // t ∈ T} × Fin k) := fun x ↦
    Finset.univ.filter fun p ↦ G.Adj x.1 p.1.1
  have hHall : ∀ s : Finset {x : W // x ∈ I_T}, s.card ≤ (s.biUnion hallNeigh).card := by
    intro s
    let sW : Finset W := s.image Subtype.val
    let NT : Finset W := T.filter fun t ↦ ∃ x ∈ sW, G.Adj x t
    have hs_iso : sW.card ≤ isolatedCount G NT := by
      rw [isolatedCount_eq_card_filter]
      refine Finset.card_le_card fun v hv ↦ ?_
      obtain ⟨⟨x, hxI⟩, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hxT, hxno⟩ := (hI_T x).mp hxI
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hxNT ↦ hxT (Finset.mem_filter.mp hxNT).1,
        fun w hwNT hadj ↦ ?_⟩
      by_cases hwT : w ∈ T
      · exact hwNT (Finset.mem_filter.mpr ⟨hwT, x, hv, hadj⟩)
      · exact hxno w hwT hadj
    have hbiU : (s.biUnion hallNeigh).card = k * NT.card := by
      let NTsub : Finset {t : W // t ∈ T} := Finset.univ.filter fun t ↦ t.1 ∈ NT
      have hEq : s.biUnion hallNeigh = NTsub ×ˢ (Finset.univ : Finset (Fin k)) := by
        ext ⟨⟨t, htT⟩, j⟩
        simp only [Finset.mem_biUnion, hallNeigh, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, and_true, NTsub, NT, sW, Finset.mem_image]
        exact ⟨fun ⟨x, hxs, hadj⟩ ↦ ⟨htT, x.1, ⟨x, hxs, rfl⟩, hadj⟩,
          fun ⟨_, _, ⟨x, hxs, rfl⟩, hadj⟩ ↦ ⟨x, hxs, hadj⟩⟩
      have hNT_card : NTsub.card = NT.card := by
        apply Finset.card_bij (fun t _ ↦ t.1)
        · exact fun t ht ↦ (Finset.mem_filter.mp ht).2
        · exact fun _ _ _ _ h ↦ Subtype.ext h
        · exact fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      rw [hEq, Finset.card_product, hNT_card, Finset.card_fin, Nat.mul_comm]
    have hs_card : sW.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have := hAK NT
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective hallNeigh).mp hHall
  have hf_card_eq :
      Fintype.card {x : W // x ∈ I_T} = Fintype.card ({t : W // t ∈ T} × Fin k) := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcI, Nat.mul_comm]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hf_card_eq⟩
  let W' := {w : W // w ∈ U_rem}
  let G' : SimpleGraph W' := G.induce {w : W | w ∈ U_rem}
  have hG'_AK : ∀ S' : Finset W', isolatedCount G' S' ≤ k * S'.card := by
    intro S'
    let S_W : Finset W := S'.image Subtype.val
    have hSW_disj : Disjoint S_W (T ∪ I_T) := by
      rw [Finset.disjoint_left]
      intro w hw hTI
      obtain ⟨⟨x, hxU⟩, _, rfl⟩ := Finset.mem_image.mp hw
      rcases Finset.mem_union.mp hTI with hxT | hxI
      · exact ((hU_rem x).mp hxU).1 hxT
      · exact ((hU_rem x).mp hxU).2 hxI
    let iso' : Finset W := (Finset.univ.filter fun x : W' ↦
      x ∉ S' ∧ ∀ y : W', y ∉ S' → ¬ G'.Adj x y).image Subtype.val
    have hc_iso' : isolatedCount G' S' = iso'.card := by
      rw [isolatedCount_eq_card_filter, Finset.card_image_of_injective _ Subtype.val_injective]
    have hiso_disj : Disjoint I_T iso' := by
      rw [Finset.disjoint_left]
      intro w hwI hw_iso
      obtain ⟨⟨x, hxU⟩, _, rfl⟩ := Finset.mem_image.mp hw_iso
      exact ((hU_rem x).mp hxU).2 hwI
    have h_union_sub : I_T ∪ iso' ⊆
        Finset.univ.filter (fun v : W ↦ v ∉ T ∪ S_W ∧ ∀ z : W, z ∉ T ∪ S_W → ¬ G.Adj v z) := by
      intro v hv
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hv with hvI | hviso
      · obtain ⟨hvT, hvno⟩ := (hI_T v).mp hvI
        have hvSW : v ∉ S_W := fun h ↦
          Finset.disjoint_left.mp hSW_disj h (Finset.mem_union_right _ hvI)
        refine ⟨Finset.mem_univ _, by simp [hvT, hvSW], fun z hzTS hadj ↦ ?_⟩
        exact hvno z (fun hzT ↦ hzTS (Finset.mem_union_left _ hzT)) hadj
      · obtain ⟨⟨x, hxU⟩, hx_f, rfl⟩ := Finset.mem_image.mp hviso
        obtain ⟨_, hxS', hxno'⟩ := Finset.mem_filter.mp hx_f
        obtain ⟨hxnotT, _⟩ := (hU_rem x).mp hxU
        have hxSW : x ∉ S_W := by
          intro h
          obtain ⟨y, hyS', hyx⟩ := Finset.mem_image.mp h
          have hy_eq : y = ⟨x, hxU⟩ := Subtype.ext hyx
          exact hxS' (hy_eq ▸ hyS')
        refine ⟨Finset.mem_univ _, by simp [hxnotT, hxSW], fun z hzTS hadj ↦ ?_⟩
        have hzT : z ∉ T := fun h ↦ hzTS (Finset.mem_union_left _ h)
        have hzSW : z ∉ S_W := fun h ↦ hzTS (Finset.mem_union_right _ h)
        by_cases hzI : z ∈ I_T
        · exact ((hI_T z).mp hzI).2 x hxnotT hadj.symm
        · have hzU : z ∈ U_rem := (hU_rem z).mpr ⟨hzT, hzI⟩
          have hzS' : (⟨z, hzU⟩ : W') ∉ S' := fun h ↦
            hzSW (Finset.mem_image.mpr ⟨⟨z, hzU⟩, h, rfl⟩)
          exact hxno' ⟨z, hzU⟩ hzS' hadj
    have hsum_le : (I_T ∪ iso').card ≤ isolatedCount G (T ∪ S_W) := by
      rw [isolatedCount_eq_card_filter]
      exact Finset.card_le_card h_union_sub
    have hcard_u : (I_T ∪ iso').card = I_T.card + iso'.card :=
      Finset.card_union_of_disjoint hiso_disj
    have hTS_disj : Disjoint T S_W :=
      hSW_disj.symm.mono_left Finset.subset_union_left
    have hcard_TS : (T ∪ S_W).card = T.card + S'.card := by
      rw [Finset.card_union_of_disjoint hTS_disj,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have hmul_TS : k * (T ∪ S_W).card = k * T.card + k * S'.card := by
      rw [hcard_TS, Nat.mul_add]
    have := hAK (T ∪ S_W)
    omega
  obtain ⟨F', hF'⟩ := hrem hG'_AK
  obtain ⟨c', hc'_idem, hc'_adj, hc'_card⟩ :=
    exists_isStarFactor_iff_exists_centerAssignment.mp ⟨F', hF'⟩
  let c : W → W := fun w ↦
    if hwI : w ∈ I_T then (f ⟨w, hwI⟩).1.1
    else if hwT : w ∈ T then w
    else (c' ⟨w, (hU_rem w).mpr ⟨hwT, hwI⟩⟩).1
  have hc_U : ∀ (w : W) (hwT : w ∉ T) (hwI : w ∉ I_T),
      c w = (c' ⟨w, (hU_rem w).mpr ⟨hwT, hwI⟩⟩).1 := fun w hwT hwI ↦ by
    simp only [c, hwI, hwT, ↓reduceDIte]
  refine exists_isStarFactor_iff_exists_centerAssignment.mpr ⟨c, ?_, ?_, ?_⟩
  · intro w
    by_cases hwI : w ∈ I_T
    · have htT : (f ⟨w, hwI⟩).1.1 ∈ T := (f ⟨w, hwI⟩).1.2
      have htnotI : (f ⟨w, hwI⟩).1.1 ∉ I_T := Finset.disjoint_left.mp hTI_disj htT
      simp [c, hwI, htT, htnotI]
    · by_cases hwT : w ∈ T
      · simp [c, hwI, hwT]
      · let w' : W' := ⟨w, (hU_rem w).mpr ⟨hwT, hwI⟩⟩
        obtain ⟨hnotT, hnotI⟩ := (hU_rem (c' w').1).mp (c' w').2
        rw [hc_U w hwT hwI, hc_U (c' w').1 hnotT hnotI]
        exact congrArg Subtype.val (hc'_idem w')
  · intro w hne
    by_cases hwI : w ∈ I_T
    · simp only [c, hwI, ↓reduceDIte]
      simpa [hallNeigh] using hfmem ⟨w, hwI⟩
    · by_cases hwT : w ∈ T
      · simp [c, hwI, hwT] at hne
      · let w' : W' := ⟨w, (hU_rem w).mpr ⟨hwT, hwI⟩⟩
        rw [hc_U w hwT hwI] at hne ⊢
        exact hc'_adj w' (fun h ↦ hne (congrArg Subtype.val h))
  · intro r hcr
    have hrnotI : r ∉ I_T := by
      intro hrI
      have htT : (f ⟨r, hrI⟩).1.1 ∈ T := (f ⟨r, hrI⟩).1.2
      have htr : (f ⟨r, hrI⟩).1.1 = r := by simpa [c, hrI] using hcr
      exact Finset.disjoint_left.mp hTI_disj (htr ▸ htT) hrI
    by_cases hrT : r ∈ T
    · have hset : {x : W | x ≠ r ∧ c x = r} =
          {x : W | ∃ hxI : x ∈ I_T, (f ⟨x, hxI⟩).1 = ⟨r, hrT⟩} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hne, hcx⟩
          by_cases hxI : x ∈ I_T
          · simp only [c, hxI, ↓reduceDIte] at hcx
            exact ⟨hxI, Subtype.ext hcx⟩
          · by_cases hxT : x ∈ T
            · simp only [c, hxI, hxT, ↓reduceDIte] at hcx
              exact (hne hcx).elim
            · rw [hc_U x hxT hxI] at hcx
              have hU : r ∈ U_rem := hcx ▸ (c' ⟨x, (hU_rem x).mpr ⟨hxT, hxI⟩⟩).2
              exact (((hU_rem r).mp hU).1 hrT).elim
        · rintro ⟨hxI, hfEq⟩
          have hval : (f ⟨x, hxI⟩).1.1 = r := congrArg Subtype.val hfEq
          exact ⟨fun hxr ↦ hrnotI (hxr ▸ hxI), by simp [c, hxI, hval]⟩
      have hncard_k : {x : W | ∃ hxI : x ∈ I_T, (f ⟨x, hxI⟩).1 = ⟨r, hrT⟩}.ncard = k := by
        have hcongr : (Set.univ : Set (Fin k)).ncard =
            {x : W | ∃ hxI : x ∈ I_T, (f ⟨x, hxI⟩).1 = ⟨r, hrT⟩}.ncard := by
          refine Set.ncard_congr
            (fun (j : Fin k) _ ↦ (hf_bij.surjective (⟨r, hrT⟩, j)).choose.1)
            (fun j _ ↦ ?_) (fun j₁ j₂ _ _ hEq ↦ ?_) (fun x hx ↦ ?_)
          · let y := (hf_bij.surjective (⟨r, hrT⟩, j)).choose
            have hy : f y = (⟨r, hrT⟩, j) := (hf_bij.surjective (⟨r, hrT⟩, j)).choose_spec
            exact ⟨y.2, congrArg Prod.fst hy⟩
          · let y₁ := (hf_bij.surjective (⟨r, hrT⟩, j₁)).choose
            let y₂ := (hf_bij.surjective (⟨r, hrT⟩, j₂)).choose
            have hy₁ : f y₁ = (⟨r, hrT⟩, j₁) := (hf_bij.surjective (⟨r, hrT⟩, j₁)).choose_spec
            have hy₂ : f y₂ = (⟨r, hrT⟩, j₂) := (hf_bij.surjective (⟨r, hrT⟩, j₂)).choose_spec
            have hy12 : y₁ = y₂ := Subtype.ext hEq
            exact (Prod.mk.inj (hy₁.symm.trans (hy12 ▸ hy₂))).2
          · obtain ⟨hxI, hf1⟩ := hx
            refine ⟨(f ⟨x, hxI⟩).2, Set.mem_univ _, ?_⟩
            let j := (f ⟨x, hxI⟩).2
            have hy : f (hf_bij.surjective (⟨r, hrT⟩, j)).choose = (⟨r, hrT⟩, j) :=
              (hf_bij.surjective (⟨r, hrT⟩, j)).choose_spec
            have hfx : f ⟨x, hxI⟩ = (⟨r, hrT⟩, j) := Prod.ext hf1 rfl
            exact congrArg Subtype.val (hfinj (hy.trans hfx.symm))
        rw [← hcongr, Set.ncard_univ, Nat.card_fin]
      rw [hset, hncard_k]
      omega
    · let r' : W' := ⟨r, (hU_rem r).mpr ⟨hrT, hrnotI⟩⟩
      have hcr' : c' r' = r' := Subtype.ext (by rw [← hc_U r hrT hrnotI, hcr])
      have hncard_eq : {x : W | x ≠ r ∧ c x = r}.ncard =
          {x' : W' | x' ≠ r' ∧ c' x' = r'}.ncard := by
        refine Set.ncard_congr
          (fun x hx ↦ ⟨x, ?_⟩)
          (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x' hx' ↦ ?_)
        · obtain ⟨hne, hcx⟩ := hx
          by_cases hxI : x ∈ I_T
          · simp only [c, hxI, ↓reduceDIte] at hcx
            exact (hrT (hcx ▸ (f ⟨x, hxI⟩).1.2)).elim
          · by_cases hxT : x ∈ T
            · simp only [c, hxI, hxT, ↓reduceDIte] at hcx
              exact (hne hcx).elim
            · exact (hU_rem x).mpr ⟨hxT, hxI⟩
        · obtain ⟨hne, hcx⟩ := hx
          have hxU : x ∈ U_rem := by
            by_cases hxI : x ∈ I_T
            · simp only [c, hxI, ↓reduceDIte] at hcx
              exact (hrT (hcx ▸ (f ⟨x, hxI⟩).1.2)).elim
            · by_cases hxT : x ∈ T
              · simp only [c, hxI, hxT, ↓reduceDIte] at hcx
                exact (hne hcx).elim
              · exact (hU_rem x).mpr ⟨hxT, hxI⟩
          obtain ⟨hxT, hxI⟩ := (hU_rem x).mp hxU
          refine ⟨fun h ↦ hne (congrArg Subtype.val h), Subtype.ext ?_⟩
          rw [← hc_U x hxT hxI, hcx]
        · obtain ⟨hne', hcx'⟩ := hx'
          obtain ⟨hxT, hxI⟩ := (hU_rem x'.1).mp x'.2
          refine ⟨x'.1, ⟨fun h ↦ hne' (Subtype.ext h), ?_⟩, rfl⟩
          rw [hc_U x'.1 hxT hxI]
          exact congrArg Subtype.val hcx'
      rw [hncard_eq]
      exact hc'_card r' hcr'

/-- If `H` has no isolated vertices, no nonempty tight set
(`∀ T, T.Nonempty → isolatedCount H T + 1 ≤ k * T.card`), and no edge with both endpoints of
degree `≥ 2` can be deleted while preserving the Amahashi–Kano bound, then `H` itself is already
an `S(k)`-factor. -/
private lemma isStarFactor_self_of_strict_ak_minimal {W : Type*} [Fintype W]
    {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph W) [DecidableRel H.Adj]
    (h0 : isolatedCount H ∅ = 0)
    (hstrict : ∀ T : Finset W, T.Nonempty → isolatedCount H T + 1 ≤ k * T.card)
    (hmin2 : ∀ u v : W, H.Adj u v → 2 ≤ H.degree u → 2 ≤ H.degree v →
      ∃ T : Finset W, k * T.card < isolatedCount (H.deleteEdges {s(u, v)}) T) :
    IsStarFactor k H H := by
  classical
  have hdeg_pos : ∀ v : W, 1 ≤ H.degree v := by
    intro v
    by_contra hlt
    have hv_iso : v ∈ Finset.univ.filter (fun x : W ↦ x ∉ (∅ : Finset W) ∧
        ∀ w : W, w ∉ (∅ : Finset W) → ¬ H.Adj x w) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.notMem_empty v, fun w _ hadj ↦ ?_⟩
      have hpos : 0 < H.degree v :=
        (SimpleGraph.degree_pos_iff_exists_adj H v).mpr ⟨w, hadj⟩
      omega
    have hpos_iso : 1 ≤ isolatedCount H ∅ := by
      rw [isolatedCount_eq_card_filter]
      exact Finset.one_le_card.mpr ⟨v, hv_iso⟩
    omega
  have hblock : ∀ u v : W, H.Adj u v → 2 ≤ H.degree u → 2 ≤ H.degree v →
      ∃ T : Finset W, T.Nonempty ∧ u ∉ T ∧ v ∉ T ∧
        (∀ w : W, H.Adj u w → w ≠ v → w ∈ T) ∧
        (∀ w : W, H.Adj v w → w ≠ u → w ∈ T) ∧
        (Finset.univ.filter fun x : W ↦ x ∉ T ∧ ∀ w : W, w ∉ T → ¬ H.Adj x w).card + 1 =
          k * T.card := by
    intro u v huv hu2 hv2
    obtain ⟨T, hT_viol⟩ := hmin2 u v huv hu2 hv2
    let H' := H.deleteEdges {s(u, v)}
    let I_H := Finset.univ.filter fun x : W ↦ x ∉ T ∧ ∀ w : W, w ∉ T → ¬ H.Adj x w
    let I_H' := Finset.univ.filter fun x : W ↦ x ∉ T ∧ ∀ w : W, w ∉ T → ¬ H'.Adj x w
    have hcH : isolatedCount H T = I_H.card := by
      rw [isolatedCount_eq_card_filter]
    have hcH' : isolatedCount H' T = I_H'.card := by
      rw [isolatedCount_eq_card_filter]
    have hsub_ins : I_H' ⊆ insert u (insert v I_H) := by
      intro x hx
      obtain ⟨_, hxT, hxno⟩ := Finset.mem_filter.mp hx
      by_cases hxu : x = u
      · simp [hxu]
      · by_cases hxv : x = v
        · simp [hxv]
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hxT, fun w hwT hadj ↦ hxno w hwT ?_⟩
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          exact ⟨hadj, by tauto⟩
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      subst hTe
      have hIH0 : I_H = ∅ := Finset.card_eq_zero.mp (hcH ▸ h0)
      have hnot_deg2 : ∀ (a b : W), H.Adj a b → 2 ≤ H.degree a →
          ¬ (∀ w : W, ¬ (H.deleteEdges {s(a, b)}).Adj a w) := by
        intro a b hab ha2 hno
        have hexw : ∃ w ∈ H.neighborFinset a, w ≠ b := by
          by_contra! hallb
          have hsub_b : H.neighborFinset a ⊆ {b} := fun w hw ↦
            Finset.mem_singleton.mpr (hallb w hw)
          have := Finset.card_le_card hsub_b
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at this
          omega
        obtain ⟨w, hwa, hwne⟩ := hexw
        have haw : H.Adj a w := (SimpleGraph.mem_neighborFinset H a w).mp hwa
        refine hno w ?_
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        exact ⟨haw, fun h ↦ by
          rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hwne rfl
          · exact H.ne_of_adj hab rfl⟩
      have hnot_u : u ∉ I_H' := fun hu' ↦
        hnot_deg2 u v huv hu2 fun w hw ↦ (Finset.mem_filter.mp hu').2.2 w (Finset.notMem_empty w) hw
      have hnot_v : v ∉ I_H' := fun hv' ↦
        hnot_deg2 v u huv.symm hv2 fun w hw ↦ by
          have hsymm : H.deleteEdges {s(v, u)} = H' := by simp [H', Sym2.eq_swap]
          exact (Finset.mem_filter.mp hv').2.2 w (Finset.notMem_empty w) (hsymm ▸ hw)
      have hIH'_empty : I_H' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx' := hsub_ins hx
        rw [hIH0] at hx'
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact hnot_u hx
        · exact hnot_v hx
      rw [hcH', hIH'_empty] at hT_viol
      simp at hT_viol
    have hIH_le : I_H.card + 1 ≤ k * T.card := hcH ▸ hstrict T hT_ne
    have hcard_ins : (insert u (insert v I_H)).card ≤ I_H.card + 2 := by
      calc
        (insert u (insert v I_H)).card ≤ (insert v I_H).card + 1 := Finset.card_insert_le _ _
        _ ≤ I_H.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = I_H.card + 2 := by omega
    have hIH'_le : I_H'.card ≤ (insert u (insert v I_H)).card := Finset.card_le_card hsub_ins
    have hT_viol' : k * T.card < I_H'.card := hcH' ▸ hT_viol
    have hIH_eq : I_H.card + 1 = k * T.card := by omega
    have hEq_ins : I_H' = insert u (insert v I_H) :=
      Finset.eq_of_subset_of_card_le hsub_ins (by omega)
    have hu_IH' : u ∈ I_H' := hEq_ins ▸ Finset.mem_insert_self u _
    have hv_IH' : v ∈ I_H' := hEq_ins ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
    obtain ⟨_, huT, huno⟩ := Finset.mem_filter.mp hu_IH'
    obtain ⟨_, hvT, hvno⟩ := Finset.mem_filter.mp hv_IH'
    refine ⟨T, hT_ne, huT, hvT, ?_, ?_, hIH_eq⟩
    · intro w huw hwv
      by_contra hwT
      refine huno w hwT ?_
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨huw, by have := H.ne_of_adj huv; tauto⟩
    · intro w hvw hwu
      by_contra hwT
      refine hvno w hwT ?_
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨hvw, by have := H.ne_of_adj huv; tauto⟩
  have hno_adj_deg2 : ∀ u v : W, H.Adj u v → ¬ (2 ≤ H.degree u ∧ 2 ≤ H.degree v) := by
    intro u₀ v₀ huv₀ ⟨hu₀2, hv₀2⟩
    obtain ⟨T₁, _, hu₀T₁, hv₀T₁, hNu₀, hNv₀, hIT₁⟩ := hblock u₀ v₀ huv₀ hu₀2 hv₀2
    have hex_z : ∃ z ∈ H.neighborFinset v₀, z ≠ u₀ := by
      by_contra! hallu
      have hsub_u : H.neighborFinset v₀ ⊆ {u₀} := fun z hz ↦
        Finset.mem_singleton.mpr (hallu z hz)
      have := Finset.card_le_card hsub_u
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at this
      omega
    obtain ⟨z₀, hzv₀_mem, hzu₀⟩ := hex_z
    have hv₀z₀ : H.Adj v₀ z₀ := (SimpleGraph.mem_neighborFinset H v₀ z₀).mp hzv₀_mem
    have hz₀T₁ : z₀ ∈ T₁ := hNv₀ z₀ hv₀z₀ hzu₀
    have hz₀_deg2 : 2 ≤ H.degree z₀ := by
      by_contra hz1_lt
      have hz1 : H.degree z₀ = 1 := by have := hdeg_pos z₀; omega
      obtain ⟨w₀, _, hw₀_uniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := z₀)).mp hz1
      have hv₀w₀ : v₀ = w₀ := hw₀_uniq v₀ hv₀z₀.symm
      let T₁' := T₁.erase z₀
      let I₁ := Finset.univ.filter fun x : W ↦ x ∉ T₁ ∧ ∀ w : W, w ∉ T₁ → ¬ H.Adj x w
      have hI₁_eq : I₁.card + 1 = k * T₁.card := hIT₁
      have hI₁_sub : I₁ ⊆ Finset.univ.filter
          (fun x : W ↦ x ∉ T₁' ∧ ∀ w : W, w ∉ T₁' → ¬ H.Adj x w) := by
        intro x hx
        obtain ⟨_, hxT₁, hxno⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h ↦ hxT₁ (Finset.mem_of_mem_erase h), fun w hw' hadj ↦ ?_⟩
        by_cases hwz : w = z₀
        · subst hwz
          exact hxno u₀ hu₀T₁ (((hw₀_uniq x hadj.symm).trans hv₀w₀.symm) ▸ huv₀.symm)
        · exact hxno w (fun hwT₁ ↦ hw' (Finset.mem_erase.mpr ⟨hwz, hwT₁⟩)) hadj
      have hle_iso : I₁.card ≤ isolatedCount H T₁' := by
        rw [isolatedCount_eq_card_filter]; exact Finset.card_le_card hI₁_sub
      have hcT₁' : T₁'.card + 1 = T₁.card := Finset.card_erase_add_one hz₀T₁
      have hAK_T₁' : isolatedCount H T₁' ≤ k * T₁'.card := by
        by_cases hne' : T₁'.Nonempty
        · have := hstrict T₁' hne'; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'; rw [hne', h0]; simp
      have hcalc : k * T₁.card = k * T₁'.card + k := by
        rw [← hcT₁', Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨T₂, _, hv₀T₂, hz₀T₂, hNv₀', hNz₀, hIT₂⟩ := hblock v₀ z₀ hv₀z₀ hv₀2 hz₀_deg2
    have hu₀z₀_ne : u₀ ≠ z₀ := fun h ↦ hu₀T₁ (h ▸ hz₀T₁)
    have hu₀T₂ : u₀ ∈ T₂ := hNv₀' u₀ huv₀.symm hu₀z₀_ne
    let I₁ := Finset.univ.filter fun x : W ↦ x ∉ T₁ ∧ ∀ w : W, w ∉ T₁ → ¬ H.Adj x w
    let I₂ := Finset.univ.filter fun x : W ↦ x ∉ T₂ ∧ ∀ w : W, w ∉ T₂ → ¬ H.Adj x w
    have hcI₁ : I₁.card + 1 = k * T₁.card := hIT₁
    have hcI₂ : I₂.card + 1 = k * T₂.card := hIT₂
    have hu₀_not_I₁ : u₀ ∉ I₁ := fun h ↦ (Finset.mem_filter.mp h).2.2 v₀ hv₀T₁ huv₀
    have hz₀_not_I₂ : z₀ ∉ I₂ := fun h ↦ (Finset.mem_filter.mp h).2.2 v₀ hv₀T₂ hv₀z₀.symm
    have hv₀_not_I₁ : v₀ ∉ I₁ := fun h ↦ (Finset.mem_filter.mp h).2.2 u₀ hu₀T₁ huv₀.symm
    have hv₀_not_I₂ : v₀ ∉ I₂ := fun h ↦ (Finset.mem_filter.mp h).2.2 z₀ hz₀T₂ hv₀z₀
    have hasym : ∀ (A B IA IB : Finset W),
        IA = (Finset.univ.filter fun x : W ↦ x ∉ A ∧ ∀ w : W, w ∉ A → ¬ H.Adj x w) →
        IB = (Finset.univ.filter fun x : W ↦ x ∉ B ∧ ∀ w : W, w ∉ B → ¬ H.Adj x w) →
        IA.card + 1 = k * A.card → IB.card + 1 = k * B.card →
        v₀ ∉ A → v₀ ∉ B → v₀ ∉ IA → v₀ ∉ IB →
        (∀ w : W, H.Adj v₀ w → w ∈ A ∪ (B \ IA)) →
        (A ∪ (B \ IA)).Nonempty → (IB ∩ A).card ≤ (IA ∩ B).card →
        (A ∩ B = ∅ ∧ IA ∩ B = ∅ ∧ IB ∩ A = ∅) := by
      intro A B IA IB hIA hIB hcIA hcIB hvA hvB hvnotIA hvnotIB hvN hXne hle_cross
      let X := A ∪ (B \ IA)
      let Y := A ∩ B
      let IX := Finset.univ.filter fun x : W ↦ x ∉ X ∧ ∀ w : W, w ∉ X → ¬ H.Adj x w
      let IY := Finset.univ.filter fun x : W ↦ x ∉ Y ∧ ∀ w : W, w ∉ Y → ¬ H.Adj x w
      have hX_card : X.card + (IA ∩ B).card + Y.card = A.card + B.card := by
        have hX_eq : X = (A ∪ B) \ (IA ∩ B) := by
          ext x
          simp only [X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hxA : x ∈ A
          · have hxnotIA : x ∉ IA := fun hxIA ↦ by
              rw [hIA] at hxIA; exact (Finset.mem_filter.mp hxIA).2.1 hxA
            simp [hxA, hxnotIA]
          · by_cases hxB : x ∈ B <;> simp [hxA, hxB]
        have hsub : IA ∩ B ⊆ A ∪ B := Finset.inter_subset_right.trans Finset.subset_union_right
        have hc1 : X.card + (IA ∩ B).card = (A ∪ B).card := by
          rw [hX_eq, Finset.card_sdiff_add_card_eq_card hsub]
        have hc2 : (A ∪ B).card + Y.card = A.card + B.card :=
          Finset.card_union_add_card_inter A B
        omega
      have hIX_sub : insert v₀ (IA ∪ (IB \ A)) ⊆ IX := by
        intro x hx
        rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine ⟨Finset.mem_univ _, by simp [X, hvA, hvB], fun w hwX hadj ↦ hwX (hvN w hadj)⟩
        · rcases Finset.mem_union.mp hx' with hxIA | hxIBA
          · have hxIA' := hxIA; rw [hIA] at hxIA'
            obtain ⟨_, hxnotA, hxnoA⟩ := Finset.mem_filter.mp hxIA'
            refine ⟨Finset.mem_univ _, by simp [X, hxnotA, hxIA], fun w hwX hadj ↦ ?_⟩
            exact hxnoA w (fun hwA ↦ hwX (Finset.mem_union_left _ hwA)) hadj
          · obtain ⟨hxIB, hxnotA⟩ := Finset.mem_sdiff.mp hxIBA
            rw [hIB] at hxIB
            obtain ⟨_, hxnotB, hxnoB⟩ := Finset.mem_filter.mp hxIB
            refine ⟨Finset.mem_univ _, by simp [X, hxnotA, hxnotB], fun w hwX hadj ↦ ?_⟩
            by_cases hwB : w ∈ B
            · have hwIA : w ∈ IA := by
                by_contra hw_not_IA
                exact hwX (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwB, hw_not_IA⟩))
              rw [hIA] at hwIA
              exact (Finset.mem_filter.mp hwIA).2.2 x hxnotA hadj.symm
            · exact hxnoB w hwB hadj
      have hIY_sub : IA ∩ (IB \ A) ⊆ IY := by
        intro x hx
        obtain ⟨hxIA, hxIBA⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxIB, hxnotA⟩ := Finset.mem_sdiff.mp hxIBA
        rw [hIA] at hxIA; rw [hIB] at hxIB
        obtain ⟨_, _, hxnoA⟩ := Finset.mem_filter.mp hxIA
        obtain ⟨_, _, hxnoB⟩ := Finset.mem_filter.mp hxIB
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp [Y, hxnotA], fun w hwY hadj ↦ ?_⟩
        by_cases hwA : w ∈ A
        · exact hxnoB w (fun hwB ↦ hwY (Finset.mem_inter.mpr ⟨hwA, hwB⟩)) hadj
        · exact hxnoA w hwA hadj
      have hv₀_not_union : v₀ ∉ IA ∪ (IB \ A) := by simp [hvnotIA, hvnotIB]
      have hLHS : IA.card + IB.card + 1 ≤ IX.card + IY.card + (IB ∩ A).card := by
        have hc_ins := Finset.card_insert_of_notMem hv₀_not_union
        have hc_ie := Finset.card_union_add_card_inter IA (IB \ A)
        have hc_sdiff := Finset.card_sdiff_add_card_inter IB A
        have hleX := Finset.card_le_card hIX_sub
        have hleY := Finset.card_le_card hIY_sub
        omega
      have hIX_le : IX.card + 1 ≤ k * X.card := by
        have hst := hstrict X hXne; rwa [isolatedCount_eq_card_filter] at hst
      have hmul : k * X.card + k * (IA ∩ B).card + k * Y.card = k * A.card + k * B.card := by
        calc
          k * X.card + k * (IA ∩ B).card + k * Y.card =
              k * (X.card + (IA ∩ B).card + Y.card) := by simp [Nat.mul_add, Nat.add_assoc]
          _ = k * (A.card + B.card) := by rw [hX_card]
          _ = k * A.card + k * B.card := Nat.mul_add _ _ _
      have hk_cross : 2 * (IA ∩ B).card ≤ k * (IA ∩ B).card := Nat.mul_le_mul_right _ hk
      by_cases hYne : Y.Nonempty
      · have hIY_le : IY.card + 1 ≤ k * Y.card := by
          have hst := hstrict Y hYne; rwa [isolatedCount_eq_card_filter] at hst
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hYne
        have hIY0 : IY.card = 0 := by
          have : IY.card = isolatedCount H Y := by rw [isolatedCount_eq_card_filter]
          rw [this, hYne, h0]
        have hcY0 : Y.card = 0 := by simp [Y, hYne]
        exact ⟨hYne, Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
    have hvN12 : ∀ w : W, H.Adj v₀ w → w ∈ T₁ ∪ (T₂ \ I₁) := fun w hadj ↦ by
      by_cases hwu : w = u₀
      · exact hwu ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu₀T₂, hu₀_not_I₁⟩)
      · exact Finset.mem_union_left _ (hNv₀ w hadj hwu)
    have hvN21 : ∀ w : W, H.Adj v₀ w → w ∈ T₂ ∪ (T₁ \ I₂) := fun w hadj ↦ by
      by_cases hwz : w = z₀
      · exact hwz ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz₀T₁, hz₀_not_I₂⟩)
      · exact Finset.mem_union_left _ (hNv₀' w hadj hwz)
    obtain ⟨hT12_empty, hI1T2_empty, hI2T1_empty⟩ :
        T₁ ∩ T₂ = ∅ ∧ I₁ ∩ T₂ = ∅ ∧ I₂ ∩ T₁ = ∅ := by
      by_cases hcmp : (I₂ ∩ T₁).card ≤ (I₁ ∩ T₂).card
      · exact hasym T₁ T₂ I₁ I₂ rfl rfl hcI₁ hcI₂ hv₀T₁ hv₀T₂ hv₀_not_I₁ hv₀_not_I₂
          hvN12 ⟨z₀, Finset.mem_union_left _ hz₀T₁⟩ hcmp
      · obtain ⟨h1, h2, h3⟩ := hasym T₂ T₁ I₂ I₁ rfl rfl hcI₂ hcI₁ hv₀T₂ hv₀T₁
          hv₀_not_I₂ hv₀_not_I₁ hvN21 ⟨u₀, Finset.mem_union_left _ hu₀T₂⟩ (by omega)
        exact ⟨by rwa [Finset.inter_comm], h3, h2⟩
    let Z := (T₁.erase z₀) ∪ (T₂.erase u₀)
    have hZ_card : Z.card + 2 = T₁.card + T₂.card := by
      have hdisjZ : Disjoint (T₁.erase z₀) (T₂.erase u₀) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hx12 : x ∈ T₁ ∩ T₂ :=
          Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx1, Finset.mem_of_mem_erase hx2⟩
        rw [hT12_empty] at hx12; exact Finset.notMem_empty x hx12
      rw [Finset.card_union_of_disjoint hdisjZ]
      have hc1 := Finset.card_erase_add_one hz₀T₁
      have hc2 := Finset.card_erase_add_one hu₀T₂
      omega
    have hI12_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨w, hxw⟩ :=
        (SimpleGraph.degree_pos_iff_exists_adj H x).mp (by have := hdeg_pos x; omega)
      have hwT₁ : w ∈ T₁ := by by_contra hw1; exact (Finset.mem_filter.mp hx1).2.2 w hw1 hxw
      have hwT₂ : w ∈ T₂ := by by_contra hw2; exact (Finset.mem_filter.mp hx2).2.2 w hw2 hxw
      have hw12 : w ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hwT₁, hwT₂⟩
      rw [hT12_empty] at hw12; exact Finset.notMem_empty w hw12
    have hI12_sub_IZ : I₁ ∪ I₂ ⊆
        Finset.univ.filter (fun x : W ↦ x ∉ Z ∧ ∀ w : W, w ∉ Z → ¬ H.Adj x w) := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨_, hxnotT₁, hxno1⟩ := Finset.mem_filter.mp hx1
        have hxnotT₂ : x ∉ T₂ := fun h ↦ by
          have hm : x ∈ I₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hx1, h⟩
          rw [hI1T2_empty] at hm; exact Finset.notMem_empty x hm
        refine ⟨Finset.mem_univ _, by simp [Z, Finset.mem_erase, hxnotT₁, hxnotT₂],
          fun w hwZ hadj ↦ ?_⟩
        have hwT₁ : w ∈ T₁ := by by_contra hw1; exact hxno1 w hw1 hadj
        have hwz : w = z₀ := by
          by_contra hne
          exact hwZ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hwT₁⟩))
        subst hwz
        exact hxnotT₂ (hNz₀ x hadj.symm (fun h ↦ hv₀_not_I₁ (h ▸ hx1)))
      · obtain ⟨_, hxnotT₂, hxno2⟩ := Finset.mem_filter.mp hx2
        have hxnotT₁ : x ∉ T₁ := fun h ↦ by
          have hm : x ∈ I₂ ∩ T₁ := Finset.mem_inter.mpr ⟨hx2, h⟩
          rw [hI2T1_empty] at hm; exact Finset.notMem_empty x hm
        refine ⟨Finset.mem_univ _, by simp [Z, Finset.mem_erase, hxnotT₁, hxnotT₂],
          fun w hwZ hadj ↦ ?_⟩
        have hwT₂ : w ∈ T₂ := by by_contra hw2; exact hxno2 w hw2 hadj
        have hwu : w = u₀ := by
          by_contra hne
          exact hwZ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hwT₂⟩))
        subst hwu
        exact hxnotT₁ (hNu₀ x hadj.symm (fun h ↦ hv₀_not_I₂ (h ▸ hx2)))
    have hZ_iso : (I₁ ∪ I₂).card ≤ isolatedCount H Z := by
      rw [isolatedCount_eq_card_filter]; exact Finset.card_le_card hI12_sub_IZ
    have hc_u : (I₁ ∪ I₂).card = I₁.card + I₂.card := Finset.card_union_of_disjoint hI12_disj
    have hAK_Z : isolatedCount H Z ≤ k * Z.card := by
      by_cases hZne : Z.Nonempty
      · have := hstrict Z hZne; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hZne; rw [hZne, h0]; simp
    have hmulZ : k * T₁.card + k * T₂.card = k * Z.card + 2 * k := by
      calc
        k * T₁.card + k * T₂.card = k * (T₁.card + T₂.card) := (Nat.mul_add _ _ _).symm
        _ = k * (Z.card + 2) := by rw [← hZ_card]
        _ = k * Z.card + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
    have hk2 : 4 ≤ 2 * k := by omega
    omega
  have hdeg_le_k : ∀ t : W, H.degree t ≤ k := by
    intro t
    by_cases ht1 : H.degree t ≤ 1
    · omega
    · have ht2 : 2 ≤ H.degree t := by omega
      have hall1 : ∀ w : W, H.Adj t w → H.degree w = 1 := fun w htw ↦ by
        have := hno_adj_deg2 t w htw; have := hdeg_pos w; omega
      have hst := hstrict {t} (Finset.singleton_nonempty t)
      rw [Finset.card_singleton, Nat.mul_one, isolatedCount_eq_card_filter] at hst
      have hsub : H.neighborFinset t ⊆
          Finset.univ.filter (fun x : W ↦ x ∉ ({t} : Finset W) ∧
            ∀ w : W, w ∉ ({t} : Finset W) → ¬ H.Adj x w) := by
        intro x hx
        have hxt : H.Adj t x := (SimpleGraph.mem_neighborFinset H t x).mp hx
        obtain ⟨z, _, hzuniq⟩ :=
          (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := x)).mp (hall1 x hxt)
        have htz : t = z := hzuniq t hxt.symm
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp [H.ne_of_adj hxt.symm], fun w hwt hadj ↦ ?_⟩
        exact (Finset.mem_singleton.not.mp hwt) ((hzuniq w hadj).trans htz.symm)
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
      omega
  refine ⟨le_rfl, fun C ↦ ?_⟩
  obtain ⟨v₀, hv₀C⟩ := C.nonempty_supp
  let Cfin : Finset W := Finset.univ.filter (· ∈ C.supp)
  obtain ⟨r, hrCf, hr_max⟩ := Finset.exists_max_image Cfin (fun x ↦ H.degree x)
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀C⟩⟩
  have hrC : r ∈ C.supp := (Finset.mem_filter.mp hrCf).2
  have hr_leaves : ∀ w : W, H.Adj r w → H.degree w = 1 := fun w hrw ↦ by
    by_cases hr2 : 2 ≤ H.degree r
    · have := hno_adj_deg2 r w hrw; have := hdeg_pos w; omega
    · have hwC : w ∈ Cfin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.mem_supp_congr_adj hrw).mp hrC⟩
      have := hr_max w hwC; have := hdeg_pos w; omega
  have hclosed : ∀ a b : W, (a = r ∨ H.Adj r a) → H.Adj a b → (b = r ∨ H.Adj r b) := by
    rintro a b (rfl | hra) hab
    · exact Or.inr hab
    · obtain ⟨z, _, hzuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := a)).mp (hr_leaves a hra)
      exact Or.inl ((hzuniq b hab).trans (hzuniq r hra.symm).symm)
  have hwalk : ∀ {a b : W}, H.Walk a b → (a = r ∨ H.Adj r a) → (b = r ∨ H.Adj r b) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a d b had _ ih => exact fun ha ↦ ih (hclosed a d ha had)
  have hsupp_eq : C.supp = insert r (H.neighborFinset r : Set W) := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Finset.mem_coe,
      SimpleGraph.mem_neighborFinset]
    refine ⟨fun hxC ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hrC.trans hxC.symm)
      exact hwalk p (Or.inl rfl)
    · rintro (rfl | hrx)
      · exact hrC
      · exact (C.mem_supp_congr_adj hrx).mp hrC
  have hcard_supp : Nat.card C.supp = H.degree r + 1 := by
    change C.supp.ncard = H.degree r + 1
    rw [hsupp_eq, Set.ncard_insert_of_notMem, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp
  have hd1 := hdeg_pos r
  have hdk := hdeg_le_k r
  refine ⟨⟨r, hrC⟩, by omega, by omega, ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  rw [SimpleGraph.starGraph_adj]
  change H.Adj x y ↔
    (⟨x, hx⟩ : C.supp) ≠ ⟨y, hy⟩ ∧
      ((⟨x, hx⟩ : C.supp) = ⟨r, hrC⟩ ∨ (⟨y, hy⟩ : C.supp) = ⟨r, hrC⟩)
  have hx' : x = r ∨ H.Adj r x := by simpa [hsupp_eq] using hx
  have hy' : y = r ∨ H.Adj r y := by simpa [hsupp_eq] using hy
  constructor
  · intro hxy
    refine ⟨fun h ↦ H.ne_of_adj hxy (congrArg Subtype.val h), ?_⟩
    rcases hx' with rfl | hrx
    · exact Or.inl rfl
    · obtain ⟨z, _, hzuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := x)).mp (hr_leaves x hrx)
      exact Or.inr (Subtype.ext ((hzuniq y hxy).trans (hzuniq r hrx.symm).symm))
  · rintro ⟨hne, hxr | hyr⟩
    · have hxr' : x = r := congrArg Subtype.val hxr
      subst hxr'; exact hy'.resolve_left fun h ↦ hne (Subtype.ext h.symm)
    · have hyr' : y = r := congrArg Subtype.val hyr
      subst hyr'; exact (hx'.resolve_left fun h ↦ hne (Subtype.ext h)).symm

/-- Auxiliary strong induction on `Fintype.card W` and edge count for Amahashi–Kano (`k ≥ 2`). -/
private lemma exists_isStarFactor_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) {W : Type*} [Fintype W], Fintype.card W ≤ n →
      ∀ G : SimpleGraph W, (∀ T : Finset W, isolatedCount G T ≤ k * T.card) →
        ∃ F : SimpleGraph W, IsStarFactor k G F := by
  intro n
  induction n with
  | zero =>
    intro W _ hcard G _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
    refine ⟨⊥, bot_le, fun C ↦ ?_⟩
    obtain ⟨v, _⟩ := C.nonempty_supp
    exact hempty.elim v
  | succ n ihn =>
    intro W _ hcard G hAK
    classical
    by_cases hlt : Fintype.card W ≤ n
    · exact ihn hlt G hAK
    suffices hedge : ∀ (m : ℕ) (H : SimpleGraph W),
        {e : Sym2 W | e ∈ H.edgeSet}.ncard ≤ m →
        (∀ T : Finset W, isolatedCount H T ≤ k * T.card) →
        ∃ F : SimpleGraph W, IsStarFactor k H F by
      exact hedge {e : Sym2 W | e ∈ G.edgeSet}.ncard G le_rfl hAK
    intro m
    induction m with
    | zero =>
      intro H hm0 hHAK
      obtain ⟨v₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hno_edge : ∀ w : W, ¬ H.Adj v₀ w := fun w hadj ↦ by
        have h1_le : 1 ≤ {e : Sym2 W | e ∈ H.edgeSet}.ncard := by
          have hsub : ({s(v₀, w)} : Set (Sym2 W)) ⊆ {e : Sym2 W | e ∈ H.edgeSet} := by
            intro e he; rw [Set.mem_singleton_iff.mp he]; exact hadj
          simpa using Set.ncard_le_ncard hsub
        omega
      have hv₀_iso : v₀ ∈ Finset.univ.filter (fun v : W ↦ v ∉ (∅ : Finset W) ∧
          ∀ w : W, w ∉ (∅ : Finset W) → ¬ H.Adj v w) := by simp [hno_edge]
      have h1 : 1 ≤ isolatedCount H ∅ := by
        rw [isolatedCount_eq_card_filter]; exact Finset.one_le_card.mpr ⟨v₀, hv₀_iso⟩
      have h0H : isolatedCount H ∅ ≤ 0 := by simpa using hHAK ∅
      omega
    | succ m ihm =>
      intro H hm_le hHAK
      by_cases htight : ∃ T : Finset W, T.Nonempty ∧ isolatedCount H T = k * T.card
      · obtain ⟨T, hT_ne, hT_eq⟩ := htight
        let I_T := Finset.univ.filter fun v : W ↦ v ∉ T ∧ ∀ z : W, z ∉ T → ¬ H.Adj v z
        let U_rem := Finset.univ \ (T ∪ I_T)
        refine exists_isStarFactor_of_tight_set hk H hHAK (I_T := I_T) (U_rem := U_rem)
          (fun v ↦ by simp [I_T]) (fun w ↦ by simp [U_rem, not_or]) hT_eq (fun hremAK ↦ ?_)
        refine ihn ?_ _ hremAK
        have hTI_pos : 0 < (T ∪ I_T).card :=
          Finset.card_pos.mpr (hT_ne.mono Finset.subset_union_left)
        rw [Fintype.card_coe]
        simp only [U_rem]
        rw [Finset.card_sdiff]
        simp only [Finset.inter_univ, Finset.card_univ]
        omega
      · push Not at htight
        have h0H : isolatedCount H ∅ = 0 := by
          have : isolatedCount H ∅ ≤ 0 := by simpa using hHAK ∅
          omega
        have hstrict : ∀ T : Finset W, T.Nonempty → isolatedCount H T + 1 ≤ k * T.card := by
          intro T hTne
          have hle := hHAK T; have hne := htight T hTne; omega
        by_cases hdel : ∃ u v : W, H.Adj u v ∧ 2 ≤ H.degree u ∧ 2 ≤ H.degree v ∧
            ∀ T : Finset W, isolatedCount (H.deleteEdges {s(u, v)}) T ≤ k * T.card
        · obtain ⟨u, v, huv, _, _, hdelAK⟩ := hdel
          let H' := H.deleteEdges {s(u, v)}
          have hlt_e : {e : Sym2 W | e ∈ H'.edgeSet}.ncard ≤ m := by
            have hssub : {e : Sym2 W | e ∈ H'.edgeSet} ⊂ {e : Sym2 W | e ∈ H.edgeSet} := by
              refine Set.ssubset_iff_subset_ne.mpr
                ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _), fun hEq ↦ ?_⟩
              have hin : s(u, v) ∈ {e : Sym2 W | e ∈ H.edgeSet} := huv
              have hout : s(u, v) ∉ {e : Sym2 W | e ∈ H'.edgeSet} := by simp [H']
              exact hout (hEq ▸ hin)
            have hcard_lt := Set.ncard_lt_ncard hssub
            omega
          obtain ⟨F, hF⟩ := ihm H' hlt_e hdelAK
          exact ⟨F, hF.mono_graph (SimpleGraph.deleteEdges_le _)⟩
        · push Not at hdel
          exact ⟨H, isStarFactor_self_of_strict_ak_minimal hk H h0H hstrict hdel⟩

/-- Sufficiency of the Amahashi–Kano condition (`k ≥ 2`). -/
theorem exists_isStarFactor_of_forall_isolatedCount_le {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V)
    (hAK : ∀ T : Finset V, isolatedCount G T ≤ k * T.card) :
    ∃ F : SimpleGraph V, IsStarFactor k G F :=
  exists_isStarFactor_aux hk (Fintype.card V) le_rfl G hAK

/-- **Amahashi–Kano Star-Factor Theorem** ($k \ge 2$): a finite simple graph $G$ has an
$S(k)$-factor if and only if $i(G - T) \le k |T|$ for every subset $T \subseteq V(G)$. -/
theorem exists_isStarFactor_iff {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) :
    (∃ F : SimpleGraph V, IsStarFactor k G F) ↔
      ∀ T : Finset V, isolatedCount G T ≤ k * T.card :=
  ⟨fun ⟨_, hF⟩ ↦ isolatedCount_le_mul_card_of_isStarFactor hF,
    exists_isStarFactor_of_forall_isolatedCount_le hk G⟩

end AmahashiKano

end Papers.arxiv_2401_12984
