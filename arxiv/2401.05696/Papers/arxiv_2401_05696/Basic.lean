module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.Choose.Basic

/-!
# General Position Sets, General Position Polynomials, and Unimodality

Core definitions and foundational properties for `arXiv:2401.05696` (*General Position Polynomials*
by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite):

1. **General position sets (`IsGeneralPositionSet`)**: a vertex subset `S : Set V` of a simple
   graph `G : SimpleGraph V` is in general position if no three distinct vertices of `S` lie on
   a common shortest path (`SimpleGraph.Walk.IsGeodesic`), equivalently no three distinct
   vertices `u, v, w ∈ S` satisfy `G.Reachable u v` and `G.dist u w + G.dist w v = G.dist u v`.
2. **General position number (`generalPositionNum`)**: the maximum cardinality `gp(G)` of a
   general position set of `G`.
3. **General position polynomial (`generalPositionPoly`)**: $\psi(G) = \sum_{i \ge 0} a_i x^i$,
   where $a_i$ is the number of general position sets of `G` of cardinality $i$, together with
   its degree $\deg \psi(G) = \gp(G)$ and its initial expansion
   $1 + n x + \binom{n}{2} x^2 + \cdots$.
4. **Unimodality (`IsUnimodal`)**: unimodality of integer polynomials via non-decreasing then
   non-increasing coefficient sequences, linked to `IsUnimodalFin`.

## Main declarations

- `Papers.arxiv_2401_05696.IsGeneralPositionSet`,
  `Papers.arxiv_2401_05696.isGeneralPositionSet_iff_dist`,
  `Papers.arxiv_2401_05696.Iso.isGeneralPositionSet_image_iff`
- `Papers.arxiv_2401_05696.generalPositionNum`,
  `Papers.arxiv_2401_05696.exists_finset_card_eq_generalPositionNum`,
  `Papers.arxiv_2401_05696.Iso.generalPositionNum_eq`
- `Papers.arxiv_2401_05696.generalPositionPoly`,
  `Papers.arxiv_2401_05696.generalPositionPoly_coeff`,
  `Papers.arxiv_2401_05696.generalPositionPoly_coeff_eq_card_filter`,
  `Papers.arxiv_2401_05696.natDegree_generalPositionPoly`,
  `Papers.arxiv_2401_05696.generalPositionPoly_coeff_zero`,
  `Papers.arxiv_2401_05696.generalPositionPoly_coeff_one`,
  `Papers.arxiv_2401_05696.generalPositionPoly_coeff_two`,
  `Papers.arxiv_2401_05696.generalPositionPoly_eq_one_add_linear_add_quad_add`
- `Papers.arxiv_2401_05696.IsUnimodal`, `Papers.arxiv_2401_05696.isUnimodal_iff`,
  `Papers.arxiv_2401_05696.isUnimodal_iff_natDegree`,
  `Papers.arxiv_2401_05696.isUnimodal_iff_isUnimodalFin`,
  `Papers.arxiv_2401_05696.isUnimodal_one_add_X_pow`

## Source correspondence

- `main.tex`:
  - Section 1 (`sec:introduction`, lines 92–100): `IsGeneralPositionSet`, `generalPositionNum`,
    `generalPositionPoly`, `IsUnimodal`.
  - Section 2 (`sec:basics`, lines 111–115, Eq. (1) `\eqref{eq:first-3-terms}`):
    `natDegree_generalPositionPoly`, `generalPositionPoly_coeff_zero`,
    `generalPositionPoly_coeff_one`, `generalPositionPoly_coeff_two`,
    `generalPositionPoly_eq_one_add_linear_add_quad_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section GeneralPositionSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set `S : Set V` of vertices of a simple graph `G` is a *general position set* if no three
distinct vertices from `S` lie on a common shortest path (geodesic walk) in `G`. -/
def IsGeneralPositionSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
    ∀ ⦃x y : V⦄ (p : G.Walk x y), p.IsGeodesic →
      u ∈ p.support → v ∈ p.support → w ∈ p.support → False

/-- Definitional unfolding of `IsGeneralPositionSet`. -/
theorem isGeneralPositionSet_def (G : SimpleGraph V) (S : Set V) :
    IsGeneralPositionSet G S =
      (∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
        ∀ ⦃x y : V⦄ (p : G.Walk x y), p.IsGeodesic →
          u ∈ p.support → v ∈ p.support → w ∈ p.support → False) := by
  rfl

private lemma dist_add_eq_of_geodesic_indices {x y : V} {p : G.Walk x y}
    (hp : p.IsGeodesic) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ p.length) :
    G.Reachable (p.getVert i) (p.getVert k) ∧
      G.dist (p.getVert i) (p.getVert j) + G.dist (p.getVert j) (p.getVert k) =
        G.dist (p.getVert i) (p.getVert k) := by
  have hj : j ≤ p.length := hjk.trans hk
  refine ⟨⟨((p.drop i).take (k - i)).copy rfl ?_⟩, ?_⟩
  · rw [Walk.drop_getVert, Nat.add_sub_of_le (hij.trans hjk)]
  · rw [hp.dist_getVert hij hj, hp.dist_getVert hjk hk, hp.dist_getVert (hij.trans hjk) hk]
    omega

/-- Metric characterization of `IsGeneralPositionSet`: `S` is a general position set if and only
if for every triple of pairwise distinct vertices `u, v, w ∈ S`, `w` does not lie on a shortest
`(u, v)`-walk. -/
theorem isGeneralPositionSet_iff_dist {S : Set V} :
    IsGeneralPositionSet G S ↔
      ∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
        ¬ (G.Reachable u v ∧ G.dist u w + G.dist w v = G.dist u v) := by
  rw [isGeneralPositionSet_def]
  refine ⟨fun hgp u v w hu hv hw huv huw hvw ⟨huv_r, hdist⟩ ↦ ?_,
    fun hdist u v w hu hv hw huv huw hvw x y p hp hu_p hv_p hw_p ↦ ?_⟩
  · have hpos : 0 < G.dist u v := huv_r.pos_dist_of_ne huv
    have huw_r : G.Reachable u w := by
      by_contra hnr
      rw [dist_eq_zero_of_not_reachable hnr, zero_add] at hdist
      have hwv_r : G.Reachable w v := by
        by_contra hnr2
        rw [dist_eq_zero_of_not_reachable hnr2] at hdist
        omega
      exact hnr (huv_r.trans hwv_r.symm)
    have hwv_r : G.Reachable w v := (huv_r.symm.trans huw_r).symm
    obtain ⟨p₁, hp₁⟩ := huw_r.exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂⟩ := hwv_r.exists_walk_length_eq_dist
    have hp_geo : (p₁.append p₂).IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_append, hp₁, hp₂, hdist]
    exact hgp hu hv hw huv huw hvw (p₁.append p₂) hp_geo
      (Walk.start_mem_support _) (Walk.end_mem_support _)
      (by rw [Walk.support_append]; simp)
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu_p
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv_p
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw_p
    rcases le_total i j with hij | hji
    · rcases le_total j k with hjk | hkj
      · exact hdist hu hw hv huw huv hvw.symm
          (dist_add_eq_of_geodesic_indices hp hij hjk hk)
      · rcases le_total i k with hik | hki
        · exact hdist hu hv hw huv huw hvw
            (dist_add_eq_of_geodesic_indices hp hik hkj hj)
        · exact hdist hw hv hu hvw.symm huw.symm huv.symm
            (dist_add_eq_of_geodesic_indices hp hki hij hj)
    · rcases le_total i k with hik | hki
      · exact hdist hv hw hu hvw huv.symm huw.symm
          (dist_add_eq_of_geodesic_indices hp hji hik hk)
      · rcases le_total j k with hjk | hkj
        · exact hdist hv hu hw huv.symm hvw huw
            (dist_add_eq_of_geodesic_indices hp hjk hki hi)
        · exact hdist hw hu hv huw.symm hvw.symm huv
            (dist_add_eq_of_geodesic_indices hp hkj hji hi)

/-- A subsingleton vertex set is always a general position set. -/
theorem isGeneralPositionSet_of_subsingleton {S : Set V} (hS : S.Subsingleton) :
    IsGeneralPositionSet G S := by
  rw [isGeneralPositionSet_def]
  exact fun _ _ _ hu hv _ huv _ _ _ _ _ _ _ ↦ absurd (hS hu hv) huv

/-- The empty set is a general position set. -/
@[simp]
theorem isGeneralPositionSet_empty : IsGeneralPositionSet G ∅ :=
  isGeneralPositionSet_of_subsingleton Set.subsingleton_empty

/-- Every singleton vertex set is a general position set. -/
@[simp]
theorem isGeneralPositionSet_singleton (v : V) : IsGeneralPositionSet G {v} :=
  isGeneralPositionSet_of_subsingleton Set.subsingleton_singleton

/-- Every two-element vertex set is a general position set. -/
@[simp]
theorem isGeneralPositionSet_pair (u v : V) : IsGeneralPositionSet G {u, v} := by
  rw [isGeneralPositionSet_def]
  intro a b c ha hb hc hab hac hbc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  grind

/-- Every finite vertex set of cardinality at most `2` is a general position set. -/
theorem isGeneralPositionSet_of_card_le_two {S : Finset V} (hS : S.card ≤ 2) :
    IsGeneralPositionSet G (S : Set V) := by
  classical
  rw [isGeneralPositionSet_iff_dist]
  intro u v w hu hv hw huv huw hvw _
  have hsub : {u, v, w} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  have h3 : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
    simp [huv, huw]
  have := (Finset.card_le_card hsub).trans hS
  omega

/-- Any subset of a general position set is a general position set. -/
theorem IsGeneralPositionSet.subset {S T : Set V} (hT : IsGeneralPositionSet G T)
    (hST : S ⊆ T) : IsGeneralPositionSet G S := by
  rw [isGeneralPositionSet_def] at hT ⊢
  exact fun _ _ _ hu hv hw huv huw hvw _ _ p hp hu_p hv_p hw_p ↦
    hT (hST hu) (hST hv) (hST hw) huv huw hvw p hp hu_p hv_p hw_p

/-- Every clique is a general position set. -/
theorem IsClique.isGeneralPositionSet {S : Set V} (hS : G.IsClique S) :
    IsGeneralPositionSet G S := by
  rw [isGeneralPositionSet_iff_dist]
  rintro u v w hu hv hw huv huw hvw ⟨_, hd⟩
  have h1 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr (hS hu hw huw)
  have h2 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr (hS hw hv hvw.symm)
  have h3 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr (hS hu hv huv)
  omega

/-- Graph isomorphisms preserve and reflect general position sets. -/
theorem Iso.isGeneralPositionSet_image_iff (e : G ≃g H) (S : Set V) :
    IsGeneralPositionSet H (e '' S) ↔ IsGeneralPositionSet G S := by
  simp only [isGeneralPositionSet_iff_dist]
  refine ⟨fun h u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_,
    fun h u' v' w' ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ huv huw hvw ⟨hr, hd⟩ ↦ ?_⟩
  · have hu' : e u ∈ e '' S := ⟨u, hu, rfl⟩
    have hv' : e v ∈ e '' S := ⟨v, hv, rfl⟩
    have hw' : e w ∈ e '' S := ⟨w, hw, rfl⟩
    apply h hu' hv' hw' (e.injective.ne huv) (e.injective.ne huw) (e.injective.ne hvw)
    refine ⟨hr.map e.toHom, ?_⟩
    rw [e.dist_eq, e.dist_eq, e.dist_eq]
    exact hd
  · subst hu' hv' hw'
    apply h hu hv hw (fun h' ↦ huv (congrArg e h')) (fun h' ↦ huw (congrArg e h'))
      (fun h' ↦ hvw (congrArg e h'))
    have hr' : G.Reachable u v := by simpa using hr.map e.symm.toHom
    refine ⟨hr', ?_⟩
    rw [← e.dist_eq, ← e.dist_eq, ← e.dist_eq]
    exact hd

/-- Finset-map form of isomorphism invariance for general position sets. -/
theorem Iso.isGeneralPositionSet_finset_map_iff (e : G ≃g H) (S : Finset V) :
    IsGeneralPositionSet H (S.map e.toEquiv.toEmbedding : Set W) ↔
      IsGeneralPositionSet G (S : Set V) := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  exact Iso.isGeneralPositionSet_image_iff e (S : Set V)

end GeneralPositionSet

section GeneralPositionNum

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *general position number* `gp(G)` of a simple graph `G`: the maximum cardinality of a
general position set of `G`. -/
noncomputable def generalPositionNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k}

/-- Definitional unfolding of `generalPositionNum`. -/
theorem generalPositionNum_def (G : SimpleGraph V) :
    generalPositionNum G =
      sSup {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k} := by
  rfl

private lemma bddAbove_generalPositionCard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨S, _, rfl⟩; exact S.card_le_univ⟩

/-- A finite simple graph admits a general position set of cardinality `generalPositionNum G`. -/
theorem exists_finset_card_eq_generalPositionNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = generalPositionNum G := by
  rw [generalPositionNum_def]
  have hne : {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k}.Nonempty :=
    ⟨0, ∅, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_generalPositionCard G)

/-- Every finite general position set has cardinality at most `generalPositionNum G`. -/
theorem card_le_generalPositionNum [Finite V] {S : Finset V}
    (hS : IsGeneralPositionSet G (S : Set V)) : S.card ≤ generalPositionNum G := by
  rw [generalPositionNum_def]
  exact le_csSup (bddAbove_generalPositionCard G) ⟨S, hS, rfl⟩

/-- Every finite simple graph satisfies `generalPositionNum G ≤ Nat.card V`. -/
theorem generalPositionNum_le_card [Finite V] (G : SimpleGraph V) :
    generalPositionNum G ≤ Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, _, hcard⟩ := exists_finset_card_eq_generalPositionNum G
  rw [← hcard, Nat.card_eq_fintype_card]
  exact S.card_le_univ

/-- Graph isomorphisms preserve the general position number. -/
theorem Iso.generalPositionNum_eq (e : G ≃g H) :
    generalPositionNum G = generalPositionNum H := by
  have heq :
      {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k} =
      {k : ℕ | ∃ T : Finset W, IsGeneralPositionSet H (T : Set W) ∧ T.card = k} := by
    ext k
    refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨S.map e.toEquiv.toEmbedding,
        (Iso.isGeneralPositionSet_finset_map_iff e S).mpr hS, by simp [hk]⟩,
      fun ⟨T, hT, hk⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding,
        (Iso.isGeneralPositionSet_finset_map_iff e.symm T).mpr hT, by simp [hk]⟩⟩
  simp only [generalPositionNum_def, heq]

/-- On an empty vertex type, `generalPositionNum G = 0`. -/
theorem generalPositionNum_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    generalPositionNum G = 0 := by
  have h0 :
      {k : ℕ | ∃ S : Finset V, IsGeneralPositionSet G (S : Set V) ∧ S.card = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨S, _, hk⟩ ↦ by simp [Finset.eq_empty_of_isEmpty S] at hk; exact hk.symm,
      fun hk ↦ ⟨∅, by simp [hk]⟩⟩
  simp [generalPositionNum_def, h0]

/-- On a nonempty finite vertex type, `1 ≤ generalPositionNum G`. -/
theorem one_le_generalPositionNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ generalPositionNum G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using card_le_generalPositionNum (G := G) (S := {v}) (by simp)

/-- On a finite vertex type of cardinality at least `2`, `2 ≤ generalPositionNum G`. -/
theorem two_le_generalPositionNum [Finite V] (G : SimpleGraph V) (h : 2 ≤ Nat.card V) :
    2 ≤ generalPositionNum G := by
  classical
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  simpa [Finset.card_pair huv] using card_le_generalPositionNum (G := G) (S := {u, v}) (by simp)

end GeneralPositionNum

section GeneralPositionPoly

/-- The *general position polynomial* $\psi(G) = \sum_{i \ge 0} a_i x^i$, where $a_i$ is the
number of general position sets of `G` with cardinality $i$. -/
noncomputable def generalPositionPoly {V : Type*} [Finite V] (G : SimpleGraph V) :
    Polynomial ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  ∑ S ∈ @Finset.filter (Finset V) (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V))
      (Classical.decPred _) Finset.univ, Polynomial.X ^ S.card

section FintypeFilter

variable {V : Type*} [Fintype V]

/-- Definitional unfolding of `generalPositionPoly` for any `Fintype V` instance. -/
theorem generalPositionPoly_eq_sum_filter (G : SimpleGraph V)
    [DecidablePred (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V))] :
    generalPositionPoly G =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V)),
        Polynomial.X ^ S.card := by
  rw [generalPositionPoly]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `k`-th coefficient of `generalPositionPoly G` counts general position sets of size `k`,
stated using `[Fintype V]` and `[DecidablePred ...]`. -/
theorem generalPositionPoly_coeff_eq_card_filter (G : SimpleGraph V) (k : ℕ)
    [DecidablePred (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V) ∧ S.card = k)] :
    (generalPositionPoly G).coeff k =
      ((Finset.univ.filter (fun S : Finset V ↦
        IsGeneralPositionSet G (S : Set V) ∧ S.card = k)).card : ℤ) := by
  classical
  rw [generalPositionPoly_eq_sum_filter, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  congr 2
  ext S
  simp [eq_comm, and_comm]

end FintypeFilter

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The `k`-th coefficient of `generalPositionPoly G` counts general position sets of size `k`. -/
theorem generalPositionPoly_coeff (G : SimpleGraph V) (k : ℕ) :
    (generalPositionPoly G).coeff k =
      (Nat.card {S : Finset V // IsGeneralPositionSet G (S : Set V) ∧ S.card = k} : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_coeff_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every coefficient of `generalPositionPoly G` is non-negative. -/
theorem generalPositionPoly_coeff_nonneg (G : SimpleGraph V) (k : ℕ) :
    0 ≤ (generalPositionPoly G).coeff k := by
  rw [generalPositionPoly_coeff]
  exact Nat.cast_nonneg _

/-- The constant term of `generalPositionPoly G` is `1`. -/
@[simp]
theorem generalPositionPoly_coeff_zero (G : SimpleGraph V) :
    (generalPositionPoly G).coeff 0 = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_coeff_eq_card_filter]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V) ∧ S.card = 0) =
        {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩
  rw [heq]
  simp

/-- `generalPositionPoly G` is nonzero for every finite simple graph `G`. -/
theorem generalPositionPoly_ne_zero (G : SimpleGraph V) : generalPositionPoly G ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h
  simp at h0

/-- The linear coefficient of `generalPositionPoly G` equals `Nat.card V`. -/
@[simp]
theorem generalPositionPoly_coeff_one (G : SimpleGraph V) :
    (generalPositionPoly G).coeff 1 = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_coeff_eq_card_filter, Nat.card_eq_fintype_card]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V) ∧ S.card = 1) =
        Finset.univ.map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, h1⟩ ↦ ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      simp
  rw [heq, Finset.card_map, Finset.card_univ]

/-- The quadratic coefficient of `generalPositionPoly G` equals `\binom{|V|}{2}`. -/
@[simp]
theorem generalPositionPoly_coeff_two (G : SimpleGraph V) :
    (generalPositionPoly G).coeff 2 = (Nat.card V).choose 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_coeff_eq_card_filter, Nat.card_eq_fintype_card]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V) ∧ S.card = 2) =
        Finset.univ.powersetCard 2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp h2
    simp
  rw [heq, Finset.card_powersetCard, Finset.card_univ]

/-- The degree of `generalPositionPoly G` equals `generalPositionNum G`. -/
theorem natDegree_generalPositionPoly (G : SimpleGraph V) :
    (generalPositionPoly G).natDegree = generalPositionNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [generalPositionPoly_coeff_eq_card_filter]
    have h :
        Finset.univ.filter (fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V) ∧ S.card = k) =
          ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hS hcard
      have hle := card_le_generalPositionNum hS
      omega
    rw [h]
    simp
  · obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum G
    rw [← hcard]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [generalPositionPoly_coeff_eq_card_filter]
    have hmem : S ∈ Finset.univ.filter (fun T : Finset V ↦
        IsGeneralPositionSet G (T : Set V) ∧ T.card = S.card) := by
      simp [hS]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨S, hmem⟩)

/-- Graph isomorphisms preserve `generalPositionPoly`. -/
theorem Iso.generalPositionPoly_eq {W : Type*} [Finite W] {H : SimpleGraph W} (e : G ≃g H) :
    generalPositionPoly G = generalPositionPoly H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  ext k
  rw [generalPositionPoly_coeff_eq_card_filter, generalPositionPoly_coeff_eq_card_filter]
  congr 1
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨(Iso.isGeneralPositionSet_finset_map_iff e S).mpr hS.1, by simp [hS.2]⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Iso.isGeneralPositionSet_finset_map_iff e.symm T).mpr hT.1, by simp [hT.2]⟩
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hy hx; simpa using hz,
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩

/-- Initial expansion of `generalPositionPoly G` through degree `2`. -/
theorem generalPositionPoly_eq_one_add_linear_add_quad_add (G : SimpleGraph V) :
    generalPositionPoly G =
      1 + (Nat.card V : ℤ) • Polynomial.X +
        ((Nat.card V).choose 2 : ℤ) • Polynomial.X ^ 2 +
        ∑ i ∈ Finset.Icc 3 (generalPositionNum G),
          (generalPositionPoly G).coeff i • Polynomial.X ^ i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Polynomial.finsetSum_coeff]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, Nat.reduceEqDiff, eq_comm (a := k + 3),
      Finset.sum_ite_eq', Finset.mem_Icc, Nat.le_add_left, true_and, zero_add, add_zero]
    split_ifs with hle
    · rfl
    · push Not at hle
      rw [generalPositionPoly_coeff_eq_card_filter]
      have h :
          Finset.univ.filter (fun S : Finset V ↦
            IsGeneralPositionSet G (S : Set V) ∧ S.card = k + 3) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hS hcard
        have := card_le_generalPositionNum hS
        omega
      rw [h]
      simp

end GeneralPositionPoly

section Unimodal

/-- A polynomial `P : Polynomial ℤ` is *unimodal* if its coefficient sequence is non-decreasing up
to some index `m` and non-increasing thereafter. -/
def IsUnimodal (P : Polynomial ℤ) : Prop :=
  ∃ m : ℕ, (∀ i < m, P.coeff i ≤ P.coeff (i + 1)) ∧ (∀ i, m ≤ i → P.coeff (i + 1) ≤ P.coeff i)

/-- Definitional unfolding of `IsUnimodal`. -/
theorem isUnimodal_def (P : Polynomial ℤ) :
    IsUnimodal P =
      (∃ m : ℕ, (∀ i < m, P.coeff i ≤ P.coeff (i + 1)) ∧
        (∀ i, m ≤ i → P.coeff (i + 1) ≤ P.coeff i)) := by
  rfl

private lemma monotone_of_step {f : ℕ → ℤ} {m : ℕ} (h : ∀ i < m, f i ≤ f (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) : f i ≤ f j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)).trans (h j hjm)

private lemma antitone_of_step {f : ℕ → ℤ} {m : ℕ} (h : ∀ i, m ≤ i → f (i + 1) ≤ f i)
    {i j : ℕ} (hmi : m ≤ i) (hij : i ≤ j) : f j ≤ f i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h j (hmi.trans (Nat.lt_succ_iff.mp hlt))).trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Unfolding equivalence for `IsUnimodal`. -/
theorem isUnimodal_iff {P : Polynomial ℤ} :
    IsUnimodal P ↔
      ∃ m : ℕ, (∀ i < m, P.coeff i ≤ P.coeff (i + 1)) ∧
        (∀ i, m ≤ i → P.coeff (i + 1) ≤ P.coeff i) := by
  rw [isUnimodal_def]

/-- Pairwise monotonicity characterization of `IsUnimodal`. -/
theorem isUnimodal_iff_forall_le {P : Polynomial ℤ} :
    IsUnimodal P ↔
      ∃ m : ℕ, (∀ i j, i ≤ j → j ≤ m → P.coeff i ≤ P.coeff j) ∧
        (∀ i j, m ≤ i → i ≤ j → P.coeff j ≤ P.coeff i) := by
  rw [isUnimodal_iff]
  refine ⟨fun ⟨m, h1, h2⟩ ↦ ⟨m, fun i j hij hjm ↦ monotone_of_step h1 hij hjm,
      fun i j hmi hij ↦ antitone_of_step h2 hmi hij⟩,
    fun ⟨m, h1, h2⟩ ↦ ⟨m, fun i hi ↦ h1 i (i + 1) (Nat.le_succ i) hi,
      fun i hi ↦ h2 i (i + 1) hi (Nat.le_succ i)⟩⟩

/-- For a polynomial with non-negative coefficients, unimodality reduces to unimodality up to
`P.natDegree`. -/
theorem isUnimodal_iff_natDegree {P : Polynomial ℤ} (hnonneg : ∀ k, 0 ≤ P.coeff k) :
    IsUnimodal P ↔
      ∃ m ≤ P.natDegree,
        (∀ i < m, P.coeff i ≤ P.coeff (i + 1)) ∧
        (∀ i, m ≤ i → i < P.natDegree → P.coeff (i + 1) ≤ P.coeff i) := by
  rw [isUnimodal_iff]
  refine ⟨fun ⟨m, h1, h2⟩ ↦ ?_, fun ⟨m, _, h1, h2⟩ ↦ ⟨m, h1, fun i hi ↦ ?_⟩⟩
  · refine ⟨min m P.natDegree, Nat.min_le_right _ _,
      fun i hi ↦ h1 i (lt_of_lt_of_le hi (Nat.min_le_left _ _)), fun i hi1 hi2 ↦ ?_⟩
    rcases eq_or_ne P 0 with rfl | hP0
    · simp at hi2
    · have hm : m ≤ P.natDegree := by
        by_contra hlt
        push Not at hlt
        have hzero : P.coeff (P.natDegree + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
        have hpos := hnonneg P.natDegree
        have hge := h1 P.natDegree hlt
        rw [hzero] at hge
        have hdeg0 : P.coeff P.natDegree = 0 := le_antisymm hge hpos
        exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hdeg0
      rw [min_eq_left hm] at hi1
      exact h2 i hi1
  · rcases lt_or_ge i P.natDegree with hlt | hge
    · exact h2 i hi hlt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hge)]
      exact hnonneg i

/-- Unimodality of a non-negative-coefficient polynomial agrees with `IsUnimodalFin` on its
coefficient vector through `P.natDegree`. -/
theorem isUnimodal_iff_isUnimodalFin {P : Polynomial ℤ} (hnonneg : ∀ k, 0 ≤ P.coeff k) :
    IsUnimodal P ↔ IsUnimodalFin (fun i : Fin (P.natDegree + 1) ↦ P.coeff i) := by
  rw [isUnimodal_iff_natDegree hnonneg, isUnimodalFin_iff]
  refine ⟨fun ⟨m, hm, h1, h2⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [isModeOfFin_iff_adjacent]
    exact ⟨fun i _ hik ↦ h1 i.1 hik, fun j hj hkj ↦ h2 j.1 hkj (Nat.lt_of_succ_lt_succ hj)⟩
  · refine ⟨k.1, Nat.lt_succ_iff.mp k.2, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · rw [isModeOfFin_iff_adjacent] at hk
      have hik : i + 1 ≤ k.1 := hi
      have hlt : i + 1 < P.natDegree + 1 := lt_of_le_of_lt hik k.2
      exact hk.1 ⟨i, lt_trans hi k.2⟩ hlt hi
    · rw [isModeOfFin_iff_adjacent] at hk
      exact hk.2 ⟨i, Nat.lt_succ_of_lt hi2⟩ (Nat.succ_lt_succ hi2) hi1

private lemma choose_le_choose_succ_of_lt_half {n i : ℕ} (hi : i < n / 2) :
    n.choose i ≤ n.choose (i + 1) := by
  have h1 : n.choose i * (i + 1) ≤ n.choose i * (n - i) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.choose_succ_right_eq] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma choose_succ_le_choose_of_half_le {n i : ℕ} (hi : n / 2 ≤ i) :
    n.choose (i + 1) ≤ n.choose i := by
  rcases lt_or_ge n (i + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _
  · have h1 : n.choose (i + 1) * (i + 1) ≤ n.choose i * (i + 1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

/-- `(1 + X)^n` is unimodal for every `n : ℕ`. -/
theorem isUnimodal_one_add_X_pow (n : ℕ) : IsUnimodal ((1 + Polynomial.X) ^ n) := by
  rw [isUnimodal_iff]
  refine ⟨n / 2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
    exact_mod_cast choose_le_choose_succ_of_lt_half hi
  · simp only [add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
    exact_mod_cast choose_succ_le_choose_of_half_le hi

end Unimodal

end Papers.arxiv_2401_05696
