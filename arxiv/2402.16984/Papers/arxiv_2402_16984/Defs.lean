module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Griffin Johnston, Vojtěch Rödl,
   Marcelo Sales, "Note on set representation of bounded degree hypergaphs", arXiv:2402.16984,
   https://arxiv.org/abs/2402.16984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.EdgeColoring

/-!
# Set Representation Numbers of Uniform Hypergraphs

This module defines `k`-representations and the representation numbers `θ_k(G)`, `θ(G)`, and
`\tilde{θ}(G)` for `r`-uniform hypergraphs `G : TauCeti.UniformHypergraph r V`.

## Main declarations

- `Papers.arxiv_2402_16984.IsKRepFamily`: a family `(S_v)_{v ∈ V}` of subsets of `S` whose
  `r`-wise intersections have cardinality at least `k` precisely on the edges of `G`.
- `Papers.arxiv_2402_16984.IsKRep`, `Papers.arxiv_2402_16984.IsRep`: existence of a
  `k`-representing (resp. `1`-representing) family inside `S`.
- `Papers.arxiv_2402_16984.kRepNum`, `Papers.arxiv_2402_16984.repNum`,
  `Papers.arxiv_2402_16984.tildeRepNum`: the `k`-representation number `θ_k(G)`, the
  representation number `θ(G) = θ_1(G)`, and the minimum representation number
  `\tilde{θ}(G) = \min_{k > 0} θ_k(G)`.
- `Papers.arxiv_2402_16984.isKRep_congr_card`, `isKRep_iff_univ_fin`,
  `isKRep_univ_fin_of_le`, `exists_isKRep_fin_mul_card_edges`, `isKRep_kRepNum`,
  `kRepNum_le_of_isKRep`, `kRepNum_le_mul_card_edges`, `exists_kRepNum_eq_tildeRepNum`,
  `exists_k_le_of_tildeRepNum_le`, `isKRepFamily_empty_one`: transport, finiteness, realization,
  and parameter-bound lemmas.
- Concrete benchmark and separation checks on `Fin 3` and `Fin 4`.

## Source correspondence

- `NoteonSetRepresentationofBoundedDegreeHypergraphs.tex`:
  - Section 1 (`Introduction`): `IsKRepFamily`, `IsKRep`, `IsRep`, `kRepNum`, `repNum`,
    `tildeRepNum`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2402_16984

section CoreDefs

variable {r : ℕ} {V α : Type*}

/-- A family `F : V → Finset α` of subsets of `S` **`k`-represents** an `r`-uniform hypergraph `G`
if `F v ⊆ S` for all `v : V` and every `r`-element subset `e` of `V` is an edge of `G` if and only
if the common intersection `⋂ v ∈ e, F v` inside `S` has cardinality at least `k`. -/
def IsKRepFamily [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (k : ℕ) (S : Finset α)
    (F : V → Finset α) : Prop :=
  (∀ v : V, F v ⊆ S) ∧
    ∀ e : Finset V, e.card = r → (e ∈ G.edges ↔ k ≤ #(S.filter fun x ↦ ∀ v ∈ e, x ∈ F v))

/-- Definitional unfolding of `IsKRepFamily`. -/
lemma isKRepFamily_def [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (k : ℕ) (S : Finset α)
    (F : V → Finset α) :
    IsKRepFamily G k S F =
      ((∀ v : V, F v ⊆ S) ∧
        ∀ e : Finset V, e.card = r → (e ∈ G.edges ↔ k ≤ #(S.filter fun x ↦ ∀ v ∈ e, x ∈ F v))) :=
  rfl

/-- Characterization of `IsKRepFamily`. -/
@[simp, grind =]
theorem isKRepFamily_iff [DecidableEq α] {G : TauCeti.UniformHypergraph r V} {k : ℕ}
    {S : Finset α} {F : V → Finset α} :
    IsKRepFamily G k S F ↔
      (∀ v : V, F v ⊆ S) ∧
        ∀ e : Finset V, e.card = r → (e ∈ G.edges ↔ k ≤ #(S.filter fun x ↦ ∀ v ∈ e, x ∈ F v)) :=
  Iff.rfl

/-- A finite set `S` **`k`-represents** an `r`-uniform hypergraph `G` if there exists a
`k`-representing family `F : V → Finset α` of subsets of `S`. -/
def IsKRep [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (k : ℕ) (S : Finset α) : Prop :=
  ∃ F : V → Finset α, IsKRepFamily G k S F

/-- Definitional unfolding of `IsKRep`. -/
lemma isKRep_def [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (k : ℕ) (S : Finset α) :
    IsKRep G k S = ∃ F : V → Finset α, IsKRepFamily G k S F :=
  rfl

/-- Characterization of `IsKRep`. -/
@[simp, grind =]
theorem isKRep_iff [DecidableEq α] {G : TauCeti.UniformHypergraph r V} {k : ℕ} {S : Finset α} :
    IsKRep G k S ↔ ∃ F : V → Finset α, IsKRepFamily G k S F :=
  Iff.rfl

/-- A finite set `S` **represents** an `r`-uniform hypergraph `G` if it `1`-represents `G`. -/
def IsRep [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (S : Finset α) : Prop :=
  IsKRep G 1 S

/-- Definitional unfolding of `IsRep`. -/
lemma isRep_def [DecidableEq α] (G : TauCeti.UniformHypergraph r V) (S : Finset α) :
    IsRep G S = IsKRep G 1 S :=
  rfl

/-- Characterization of `IsRep`. -/
@[simp, grind =]
theorem isRep_iff [DecidableEq α] {G : TauCeti.UniformHypergraph r V} {S : Finset α} :
    IsRep G S ↔ IsKRep G 1 S :=
  Iff.rfl

end CoreDefs

section TransportAndConstruction

variable {r : ℕ} {V α β : Type*}

/-- Transporting `IsKRep` across an equivalence `↥S₁ ≃ ↥S₂` between ground sets. -/
theorem isKRep_of_equiv [DecidableEq α] [DecidableEq β]
    {G : TauCeti.UniformHypergraph r V} {k : ℕ} {S₁ : Finset α} {S₂ : Finset β}
    (φ : ↥S₁ ≃ ↥S₂) (h : IsKRep G k S₁) : IsKRep G k S₂ := by
  rcases h with ⟨F, hsub, hmem⟩
  let F' : V → Finset β := fun v ↦
    (S₁.attach.filter fun x ↦ x.1 ∈ F v).image fun x ↦ (φ x).1
  refine ⟨F', fun v y hy ↦ ?_, fun e he ↦ ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
    exact (φ x).2
  · rw [hmem e he]
    have hcard :
        #(S₁.filter fun x ↦ ∀ v ∈ e, x ∈ F v) =
          #(S₂.filter fun y ↦ ∀ v ∈ e, y ∈ F' v) := by
      refine Finset.card_bij (fun x hx ↦ (φ ⟨x, (Finset.mem_filter.mp hx).1⟩).1) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS₁, hxF⟩
        refine Finset.mem_filter.mpr ⟨(φ ⟨x, hxS₁⟩).2, fun v hv ↦ ?_⟩
        exact Finset.mem_image.mpr
          ⟨⟨x, hxS₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxF v hv⟩, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hsub1 : (⟨x₁, (Finset.mem_filter.mp hx₁).1⟩ : ↥S₁) =
            ⟨x₂, (Finset.mem_filter.mp hx₂).1⟩ :=
          φ.injective (Subtype.ext hEq)
        exact congrArg Subtype.val hsub1
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS₂, hyF'⟩
        let x := φ.symm ⟨y, hyS₂⟩
        refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, fun v hv ↦ ?_⟩, ?_⟩
        · rcases Finset.mem_image.mp (hyF' v hv) with ⟨x', hx', hEq⟩
          have hxEq : x' = x := by
            apply φ.injective
            apply Subtype.ext
            simpa [x] using hEq
          rw [← hxEq]
          exact (Finset.mem_filter.mp hx').2
        · simp [x]
    rw [hcard]

/-- `IsKRep` depends on the ground finset `S` only through its cardinality `#S`. -/
theorem isKRep_congr_card [DecidableEq α] [DecidableEq β]
    {G : TauCeti.UniformHypergraph r V} {k : ℕ} {S₁ : Finset α} {S₂ : Finset β}
    (hcard : #S₁ = #S₂) : IsKRep G k S₁ ↔ IsKRep G k S₂ :=
  ⟨isKRep_of_equiv (Finset.equivOfCardEq hcard),
    isKRep_of_equiv (Finset.equivOfCardEq hcard).symm⟩

/-- A finset `S` `k`-represents `G` if and only if `Finset.univ : Finset (Fin #S)` does. -/
theorem isKRep_iff_univ_fin [DecidableEq α]
    {G : TauCeti.UniformHypergraph r V} {k : ℕ} {S : Finset α} :
    IsKRep G k S ↔ IsKRep G k (Finset.univ : Finset (Fin #S)) :=
  isKRep_congr_card (by simp)

/-- For `1 ≤ r`, enlarging the ground set `Fin t` to `Fin t'` (`t ≤ t'`) preserves
`k`-representability. -/
theorem isKRep_univ_fin_of_le {G : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {k t t' : ℕ} (ht : t ≤ t')
    (h : IsKRep G k (Finset.univ : Finset (Fin t))) :
    IsKRep G k (Finset.univ : Finset (Fin t')) := by
  rcases h with ⟨F, _, hmem⟩
  let emb : Fin t ↪ Fin t' := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  let F' : V → Finset (Fin t') := fun v ↦ (F v).map emb
  refine ⟨F', fun _ ↦ Finset.subset_univ _, fun e he ↦ ?_⟩
  rw [hmem e he]
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (he ▸ hr)
  have hcard :
      #((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ v ∈ e, x ∈ F v) =
        #((Finset.univ : Finset (Fin t')).filter fun y ↦ ∀ v ∈ e, y ∈ F' v) := by
    refine Finset.card_bij (fun x _ ↦ emb x) ?_ (fun _ _ _ _ hEq ↦ emb.injective hEq) ?_
    · intro x hx
      have hxF := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      exact Finset.mem_map.mpr ⟨x, hxF v hv, rfl⟩
    · intro y hy
      have hyF' := (Finset.mem_filter.mp hy).2
      rcases Finset.mem_map.mp (hyF' v₀ hv₀) with ⟨x, _, rfl⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩, rfl⟩
      rcases Finset.mem_map.mp (hyF' v hv) with ⟨x', hx', hEq⟩
      rwa [← emb.injective hEq]
  rw [hcard]

/-- Every `r`-uniform hypergraph `G` is `k`-represented by `Fin (k * #G.edges)` whenever `0 < k`,
by assigning each edge a disjoint block of `k` elements. -/
theorem exists_isKRep_fin_mul_card_edges (G : TauCeti.UniformHypergraph r V)
    {k : ℕ} (hk : 0 < k) :
    IsKRep G k (Finset.univ : Finset (Fin (k * #G.edges))) := by
  classical
  let φ : ↥G.edges ≃ Fin #G.edges := G.edges.equivFin
  let ψ : Fin #G.edges × Fin k ≃ Fin (k * #G.edges) :=
    finProdFinEquiv.trans (finCongr (mul_comm #G.edges k))
  let F : V → Finset (Fin (k * #G.edges)) := fun v ↦
    (Finset.univ.filter fun p : Fin #G.edges × Fin k ↦ v ∈ (φ.symm p.1).1).image ψ
  refine ⟨F, fun _ ↦ Finset.subset_univ _, fun e he_card ↦ ?_⟩
  have hmem_iff : ∀ p : Fin #G.edges × Fin k,
      (∀ v ∈ e, ψ p ∈ F v) ↔ e = (φ.symm p.1).1 := by
    intro p
    constructor
    · intro hp
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
      · rcases Finset.mem_image.mp (hp v hv) with ⟨p', hp', hEq⟩
        rw [← ψ.injective hEq]
        exact (Finset.mem_filter.mp hp').2
      · rw [he_card, G.edge_card _ (φ.symm p.1).2]
    · rintro hEq v hv
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rwa [← hEq]
  by_cases he : e ∈ G.edges
  · let i : Fin #G.edges := φ ⟨e, he⟩
    have hcard :
        #((Finset.univ : Finset (Fin (k * #G.edges))).filter fun x ↦ ∀ v ∈ e, x ∈ F v) = k := by
      have hbij :
          #((Finset.univ : Finset (Fin (k * #G.edges))).filter fun x ↦ ∀ v ∈ e, x ∈ F v) =
            #(Finset.univ : Finset (Fin k)) := by
        refine Finset.card_bij (fun x _ ↦ (ψ.symm x).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (hmem_iff (ψ.symm x₁)).mp (by simpa using (Finset.mem_filter.mp hx₁).2)
          have h2 := (hmem_iff (ψ.symm x₂)).mp (by simpa using (Finset.mem_filter.mp hx₂).2)
          have hi1 : (ψ.symm x₁).1 = i := by
            apply φ.symm.injective
            exact Subtype.ext (by simpa [i] using h1.symm)
          have hi2 : (ψ.symm x₂).1 = i := by
            apply φ.symm.injective
            exact Subtype.ext (by simpa [i] using h2.symm)
          apply ψ.symm.injective
          exact Prod.ext (hi1.trans hi2.symm) hEq
        · intro j _
          refine ⟨ψ (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [hmem_iff (i, j)]
          simp [i]
      simpa using hbij
    simp [he, hcard]
  · have hemp :
        (Finset.univ : Finset (Fin (k * #G.edges))).filter (fun x ↦ ∀ v ∈ e, x ∈ F v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (hmem_iff (ψ.symm x)).mp (by simpa using (Finset.mem_filter.mp hx).2)
      exact he (h1 ▸ (φ.symm (ψ.symm x).1).2)
    simp [he, hemp, Nat.not_le_of_lt hk]

end TransportAndConstruction

section RepresentationNumbers

variable {r : ℕ} {V α : Type*}

/-- The **`k`-representation number** `θ_k(G)` of an `r`-uniform hypergraph `G`: the smallest
cardinality of a finite set `S` that `k`-represents `G`. -/
noncomputable def kRepNum (G : TauCeti.UniformHypergraph r V) (k : ℕ) : ℕ :=
  sInf {t : ℕ | IsKRep G k (Finset.univ : Finset (Fin t))}

/-- Definitional unfolding of `kRepNum`. -/
lemma kRepNum_def (G : TauCeti.UniformHypergraph r V) (k : ℕ) :
    kRepNum G k = sInf {t : ℕ | IsKRep G k (Finset.univ : Finset (Fin t))} :=
  rfl

/-- For `0 < k`, `Fin (kRepNum G k)` `k`-represents `G`. -/
theorem isKRep_kRepNum {G : TauCeti.UniformHypergraph r V} {k : ℕ} (hk : 0 < k) :
    IsKRep G k (Finset.univ : Finset (Fin (kRepNum G k))) :=
  Nat.sInf_mem (s := {t : ℕ | IsKRep G k (Finset.univ : Finset (Fin t))})
    ⟨k * #G.edges, exists_isKRep_fin_mul_card_edges G hk⟩

/-- If `S` `k`-represents `G`, then `kRepNum G k ≤ #S`. -/
theorem kRepNum_le_of_isKRep [DecidableEq α] {G : TauCeti.UniformHypergraph r V} {k : ℕ}
    {S : Finset α} (h : IsKRep G k S) : kRepNum G k ≤ #S :=
  Nat.sInf_le (isKRep_iff_univ_fin.mp h)

/-- For `0 < k`, `kRepNum G k ≤ k * #G.edges`. -/
theorem kRepNum_le_mul_card_edges (G : TauCeti.UniformHypergraph r V) {k : ℕ} (hk : 0 < k) :
    kRepNum G k ≤ k * #G.edges :=
  Nat.sInf_le (exists_isKRep_fin_mul_card_edges G hk)

/-- For `1 ≤ r` and `0 < k`, `kRepNum G k ≤ t` if and only if `Fin t` `k`-represents `G`. -/
theorem kRepNum_le_iff {G : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r) {k t : ℕ} (hk : 0 < k) :
    kRepNum G k ≤ t ↔ IsKRep G k (Finset.univ : Finset (Fin t)) :=
  ⟨fun h ↦ isKRep_univ_fin_of_le hr h (isKRep_kRepNum hk), fun h ↦ Nat.sInf_le h⟩

/-- For `0 < k`, the empty `r`-uniform hypergraph has `k`-representation number `0`. -/
@[simp]
theorem kRepNum_empty (r : ℕ) (V : Type*) {k : ℕ} (hk : 0 < k) :
    kRepNum (TauCeti.UniformHypergraph.empty r V) k = 0 := by
  have h := kRepNum_le_mul_card_edges (TauCeti.UniformHypergraph.empty r V) hk
  simpa using h

/-- The **representation number** `θ(G) = θ_1(G)` of an `r`-uniform hypergraph `G`. -/
noncomputable def repNum (G : TauCeti.UniformHypergraph r V) : ℕ :=
  kRepNum G 1

/-- Definitional unfolding of `repNum`. -/
lemma repNum_def (G : TauCeti.UniformHypergraph r V) : repNum G = kRepNum G 1 :=
  rfl

/-- `repNum G` equals `kRepNum G 1`. -/
@[simp]
theorem repNum_eq_kRepNum_one (G : TauCeti.UniformHypergraph r V) :
    repNum G = kRepNum G 1 :=
  rfl

/-- `Fin (repNum G)` represents `G`. -/
theorem isRep_repNum (G : TauCeti.UniformHypergraph r V) :
    IsRep G (Finset.univ : Finset (Fin (repNum G))) :=
  isKRep_kRepNum zero_lt_one

/-- If `S` represents `G`, then `repNum G ≤ #S`. -/
theorem repNum_le_of_isRep [DecidableEq α] {G : TauCeti.UniformHypergraph r V}
    {S : Finset α} (h : IsRep G S) : repNum G ≤ #S :=
  kRepNum_le_of_isKRep h

/-- `repNum G ≤ #G.edges`. -/
theorem repNum_le_card_edges (G : TauCeti.UniformHypergraph r V) : repNum G ≤ #G.edges := by
  simpa using kRepNum_le_mul_card_edges G zero_lt_one

/-- The **minimum representation number** `\tilde{θ}(G) = \min_{k > 0} θ_k(G)` of an `r`-uniform
hypergraph `G`. -/
noncomputable def tildeRepNum (G : TauCeti.UniformHypergraph r V) : ℕ :=
  sInf {t : ℕ | ∃ k : ℕ, 0 < k ∧ t = kRepNum G k}

/-- Definitional unfolding of `tildeRepNum`. -/
lemma tildeRepNum_def (G : TauCeti.UniformHypergraph r V) :
    tildeRepNum G = sInf {t : ℕ | ∃ k : ℕ, 0 < k ∧ t = kRepNum G k} :=
  rfl

/-- For every `0 < k`, `tildeRepNum G ≤ kRepNum G k`. -/
theorem tildeRepNum_le_kRepNum (G : TauCeti.UniformHypergraph r V) {k : ℕ} (hk : 0 < k) :
    tildeRepNum G ≤ kRepNum G k :=
  Nat.sInf_le ⟨k, hk, rfl⟩

/-- If `0 < k` and `S` `k`-represents `G`, then `tildeRepNum G ≤ #S`. -/
theorem tildeRepNum_le_of_isKRep [DecidableEq α] {G : TauCeti.UniformHypergraph r V}
    {k : ℕ} (hk : 0 < k) {S : Finset α} (h : IsKRep G k S) : tildeRepNum G ≤ #S :=
  (tildeRepNum_le_kRepNum G hk).trans (kRepNum_le_of_isKRep h)

/-- The minimum representation number `tildeRepNum G` is attained by `kRepNum G k` for some
`0 < k`. -/
theorem exists_kRepNum_eq_tildeRepNum (G : TauCeti.UniformHypergraph r V) :
    ∃ k : ℕ, 0 < k ∧ kRepNum G k = tildeRepNum G := by
  obtain ⟨k, hk, hEq⟩ := Nat.sInf_mem
    (s := {t : ℕ | ∃ k : ℕ, 0 < k ∧ t = kRepNum G k}) ⟨kRepNum G 1, 1, zero_lt_one, rfl⟩
  exact ⟨k, hk, hEq.symm⟩

/-- `tildeRepNum G ≤ repNum G`. -/
theorem tildeRepNum_le_repNum (G : TauCeti.UniformHypergraph r V) :
    tildeRepNum G ≤ repNum G :=
  tildeRepNum_le_kRepNum G zero_lt_one

/-- `tildeRepNum G ≤ #G.edges`. -/
theorem tildeRepNum_le_card_edges (G : TauCeti.UniformHypergraph r V) :
    tildeRepNum G ≤ #G.edges :=
  (tildeRepNum_le_repNum G).trans (repNum_le_card_edges G)

/-- The empty `r`-uniform hypergraph has `\tilde{θ}` equal to `0`. -/
@[simp]
theorem tildeRepNum_empty (r : ℕ) (V : Type*) :
    tildeRepNum (TauCeti.UniformHypergraph.empty r V) = 0 := by
  have h := tildeRepNum_le_card_edges (TauCeti.UniformHypergraph.empty r V)
  simpa using h

/-- When `1 ≤ r`, the constant empty-set family `(fun _ ↦ ∅)` `1`-represents the empty
`r`-uniform hypergraph inside any ground finset `S`. -/
theorem isKRepFamily_empty_one {r : ℕ} {V α : Type*} [DecidableEq α] (hr : 1 ≤ r)
    (S : Finset α) :
    IsKRepFamily (TauCeti.UniformHypergraph.empty r V) 1 S (fun _ ↦ ∅) := by
  refine ⟨fun _ ↦ Finset.empty_subset S, fun e he ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (he ▸ hr)
  have hemp : S.filter (fun x ↦ ∀ v ∈ e, x ∈ (∅ : Finset α)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact Finset.notMem_empty x ((Finset.mem_filter.mp hx).2 v₀ hv₀)
  rw [hemp]
  simp

/-- For `1 ≤ r`, if `tildeRepNum G ≤ t`, then either `G = TauCeti.UniformHypergraph.empty r V` or
there exist `k` with `1 ≤ k ∧ k ≤ t` and a family `F : V → Finset (Fin t)` that `k`-represents `G`
inside `Fin t`. -/
theorem exists_k_le_of_tildeRepNum_le {G : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r) {t : ℕ}
    (ht : tildeRepNum G ≤ t) :
    G = TauCeti.UniformHypergraph.empty r V ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧ ∃ F : V → Finset (Fin t), IsKRepFamily G k Finset.univ F := by
  obtain ⟨k, hk, hkEq⟩ := exists_kRepNum_eq_tildeRepNum G
  have hrep : IsKRep G k (Finset.univ : Finset (Fin t)) :=
    isKRep_univ_fin_of_le hr (hkEq.trans_le ht) (isKRep_kRepNum hk)
  rcases hrep with ⟨F, hF⟩
  by_cases hkt : k ≤ t
  · exact Or.inr ⟨k, hk, hkt, F, hF⟩
  · left
    ext e
    simp only [TauCeti.UniformHypergraph.edges_empty, Finset.notMem_empty, iff_false]
    intro he
    have hle : k ≤ #((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ v ∈ e, x ∈ F v) :=
      (hF.2 e (G.edge_card e he)).mp he
    have hcard : #((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ v ∈ e, x ∈ F v) ≤ t :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega

/-- For `1 ≤ r` and `1 ≤ t`, if `tildeRepNum G ≤ t`, then there exist `k` with `1 ≤ k ∧ k ≤ t` and
a family `F : V → Finset (Fin t)` that `k`-represents `G` inside `Fin t`. -/
theorem exists_k_le_of_tildeRepNum_le_of_pos {G : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {t : ℕ} (ht_pos : 1 ≤ t) (ht : tildeRepNum G ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧ ∃ F : V → Finset (Fin t), IsKRepFamily G k Finset.univ F := by
  rcases exists_k_le_of_tildeRepNum_le hr ht with rfl | h
  · exact ⟨1, le_rfl, ht_pos, fun _ ↦ ∅, isKRepFamily_empty_one hr Finset.univ⟩
  · exact h

end RepresentationNumbers

section BenchmarksAndNonVacuity

/-- The `2`-uniform path `P_3` on `3` vertices with edges `{0, 1}` and `{1, 2}`. -/
def pathThreeGraph : TauCeti.UniformHypergraph 2 (Fin 3) where
  edges := {{0, 1}, {1, 2}}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he'
    · decide
    · rw [Finset.mem_singleton.mp he']
      decide

/-- The `2`-uniform path `P_3` on `3` vertices is not represented by a `1`-element set. -/
theorem not_isRep_pathThreeGraph_fin_one :
    ¬ IsRep pathThreeGraph (Finset.univ : Finset (Fin 1)) := by
  rintro ⟨F, _, hmem⟩
  have h01 := (hmem {0, 1} (by decide)).mp (by simp [pathThreeGraph])
  have h12 := (hmem {1, 2} (by decide)).mp (by simp [pathThreeGraph])
  obtain ⟨x01, hx01⟩ := Finset.card_pos.mp h01
  obtain ⟨x12, hx12⟩ := Finset.card_pos.mp h12
  have hx01' : ∀ v ∈ ({0, 1} : Finset (Fin 3)), x01 ∈ F v := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx01
  have hx12' : ∀ v ∈ ({1, 2} : Finset (Fin 3)), x12 ∈ F v := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx12
  have h0 : (0 : Fin 1) ∈ F 0 := by
    have : x01 = 0 := Fin.eq_zero x01
    simpa [this] using hx01' 0 (by simp)
  have h2 : (0 : Fin 1) ∈ F 2 := by
    have : x12 = 0 := Fin.eq_zero x12
    simpa [this] using hx12' 2 (by simp)
  have h02_edge : ({0, 2} : Finset (Fin 3)) ∈ pathThreeGraph.edges := by
    refine (hmem {0, 2} (by decide)).mpr (Finset.card_pos.mpr ⟨0, ?_⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact h0
    · rw [Finset.mem_singleton.mp hv']
      exact h2
  revert h02_edge
  decide

/-- The `2`-uniform path `P_3` on `3` vertices has representation number `θ(P_3) = 2`. -/
theorem repNum_pathThreeGraph : repNum pathThreeGraph = 2 := by
  have hle : repNum pathThreeGraph ≤ 2 := by
    have hcard : #pathThreeGraph.edges ≤ 2 := by decide
    exact (repNum_le_card_edges pathThreeGraph).trans hcard
  have h0 : repNum pathThreeGraph ≠ 0 := by
    intro hzero
    obtain ⟨F, _, hmem⟩ := hzero ▸ isRep_repNum pathThreeGraph
    have h01 := (hmem {0, 1} (by decide)).mp (by simp [pathThreeGraph])
    simp at h01
  have h1 : repNum pathThreeGraph ≠ 1 := by
    intro hone
    exact not_isRep_pathThreeGraph_fin_one (hone ▸ isRep_repNum pathThreeGraph)
  omega

/-- The `3`-uniform hypergraph on `4` vertices with edges `{0, 1, 2}` and `{1, 2, 3}`. -/
def twoEdgeThreeUniform : TauCeti.UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {1, 2, 3}}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he'
    · decide
    · rw [Finset.mem_singleton.mp he']
      decide

/-- The `3`-uniform hypergraph on `4` vertices with edges `{0, 1, 2}` and `{1, 2, 3}` satisfies
`\tilde{θ}(H) ≤ 2` and is not represented by a `1`-element set. -/
theorem twoEdgeThreeUniform_tildeRepNum_le_and_not_isRep_fin_one :
    tildeRepNum twoEdgeThreeUniform ≤ 2 ∧
      ¬ IsRep twoEdgeThreeUniform (Finset.univ : Finset (Fin 1)) := by
  refine ⟨?_, ?_⟩
  · have hcard : #twoEdgeThreeUniform.edges ≤ 2 := by decide
    exact (tildeRepNum_le_card_edges twoEdgeThreeUniform).trans hcard
  · rintro ⟨F, _, hmem⟩
    have h012 := (hmem {0, 1, 2} (by decide)).mp (by simp [twoEdgeThreeUniform])
    have h123 := (hmem {1, 2, 3} (by decide)).mp (by simp [twoEdgeThreeUniform])
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp h012
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp h123
    have hx1' : ∀ v ∈ ({0, 1, 2} : Finset (Fin 4)), x1 ∈ F v := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx1
    have hx2' : ∀ v ∈ ({1, 2, 3} : Finset (Fin 4)), x2 ∈ F v := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx2
    have h0 : (0 : Fin 1) ∈ F 0 := by
      have : x1 = 0 := Fin.eq_zero x1
      simpa [this] using hx1' 0 (by simp)
    have h1 : (0 : Fin 1) ∈ F 1 := by
      have : x1 = 0 := Fin.eq_zero x1
      simpa [this] using hx1' 1 (by simp)
    have h3 : (0 : Fin 1) ∈ F 3 := by
      have : x2 = 0 := Fin.eq_zero x2
      simpa [this] using hx2' 3 (by simp)
    have h013_edge : ({0, 1, 3} : Finset (Fin 4)) ∈ twoEdgeThreeUniform.edges := by
      refine (hmem {0, 1, 3} (by decide)).mpr (Finset.card_pos.mpr ⟨0, ?_⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact h1
        · rw [Finset.mem_singleton.mp hv'']
          exact h3
    revert h013_edge
    decide

end BenchmarksAndNonVacuity

end Papers.arxiv_2402_16984
