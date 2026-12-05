module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim E. Levit, Eugen Mandrescu, "On corona
   of Konig-Egervary graphs", arXiv:2411.12863, https://arxiv.org/abs/2411.12863. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12863.Defs
public import Papers.arxiv_2411_12863.CoronaStructure
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Characterization of König–Egerváry Coronas and Matching Properties

Formalization of Theorem 2.2, Corollaries 2.3–2.8, the Figure 3 examples (`G₁` and
`G₂`), and the surrounding König–Egerváry corona examples from Section 2 of Vadim E. Levit and
Eugen Mandrescu, *On corona of König–Egerváry graphs* (`arXiv:2411.12863`), in Lean with standard
axioms.

## Main declarations

- **Fundamental König–Egerváry corona theorem**: `isKonigEgervary_familyCorona_iff`,
  `isKonigEgervary_familyCorona_iff_coronaPerfectSet_empty`.
- **Constant and clique corona corollaries**: `isKonigEgervary_corona_iff`,
  `isKonigEgervary_corona_top_iff`.
- **Perfect and unique perfect matching characterizations**:
  `isKonigEgervary_and_hasPerfectMatching_familyCorona_iff`,
  `isKonigEgervary_and_hasUniquePerfectMatching_familyCorona_iff`,
  `isKonigEgervary_and_hasPerfectMatching_corona_iff`,
  `isKonigEgervary_and_hasUniquePerfectMatching_corona_iff`,
  `isKonigEgervary_and_hasPerfectMatching_corona_top_iff`,
  `erratum_cor27_K2_K2_counterexample`, `twoTriBridge`, `erratum_cor27_K1_counterexample`.
- **Examples and Figures 2–3**:
  `not_isKonigEgervary_fig2G`, `not_isKonigEgervary_P2_C4`, `not_isKonigEgervary_P3_K3_K1_K1`,
  `isKonigEgervary_K1_qK1_pK2`, `isOneKonigEgervary_K1_pK2`, `fig3G1`, `fig3G2`,
  `isOneKonigEgervary_fig3G1`, `isKonigEgervary_fig3G2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12863`):
- Section 1, Figure 2: `not_isKonigEgervary_fig2G`.
- Section 2, Theorem 2.2: `isKonigEgervary_familyCorona_iff`.
- Section 2, Corollary 2.3: `isKonigEgervary_corona_iff`.
- Section 2, Corollary 2.4: `isKonigEgervary_corona_top_iff`.
- Section 2, inline examples (`P_2 ∘ {C_4, K_1}`, `P_3 ∘ {K_3, K_1, K_1}`,
  `K_1 ∘ (q K_1 ∪ p K_2)`, `K_1 ∘ p K_2`): `not_isKonigEgervary_P2_C4`,
  `not_isKonigEgervary_P3_K3_K1_K1`, `isKonigEgervary_K1_qK1_pK2`, `isOneKonigEgervary_K1_pK2`.
- Section 2, Figure 3: `fig3G1`, `fig3G2`, `isOneKonigEgervary_fig3G1`,
  `isKonigEgervary_fig3G2`.
- Section 2, Corollaries 2.5–2.8: `isKonigEgervary_and_hasPerfectMatching_familyCorona_iff`,
  `isKonigEgervary_and_hasUniquePerfectMatching_familyCorona_iff`,
  `isKonigEgervary_and_hasPerfectMatching_corona_iff`,
  `isKonigEgervary_and_hasUniquePerfectMatching_corona_iff` (repaired Corollary 2.7 sentence 2,
  with counterexamples `erratum_cor27_K2_K2_counterexample` and `erratum_cor27_K1_counterexample`),
  `isKonigEgervary_and_hasPerfectMatching_corona_top_iff`.

## Formalization Notes

See `README.md#formalization-notes` for details:
- Section 2, Corollary 2.7, second sentence (`main.tex`, lines
  566–568) asserts that $H \circ X$ has a unique perfect matching if and only if $X$ is a
  König–Egerváry graph with a unique almost perfect matching, omitting the hypothesis that
  $H \circ X$ is König–Egerváry on the left-hand side. The counterexamples
  `erratum_cor27_K2_K2_counterexample` (`K_2 ∘ K_2`) and `erratum_cor27_K1_counterexample`
  (`K_1 ∘ (twoTriBridge ⊕g K_1)`) show that both `HasAlmostPerfectMatching X` and
  `IsKonigEgervary X` can fail when `HasUniquePerfectMatching (H.corona X)` holds;
  `isKonigEgervary_and_hasUniquePerfectMatching_corona_iff` gives the sharp repaired biconditional.
- In Corollary 2.3, Corollary 2.4 (`n ≥ 1`), Corollary 2.7, and Corollary 2.8 (`n ≥ 1`), `V(H)`
  and `V(X)` are nonempty finite sets (`[Nonempty V]`, `[Nonempty U]`, `[∀ v, Nonempty (W v)]`).
-/

@[expose] public section

namespace Papers.arxiv_2411_12863

open SimpleGraph

/-! ### 1. Fundamental Balance Equation and Theorem 2.2 -/

section KonigCorona

variable {V U : Type*} {W : V → Type*}

/-- Key König–Egerváry deficit balance for a family corona `H ∘ X` with nonempty finite fibers:
`(α(H ∘ X) + μ(H ∘ X)) + ∑ v, κ(X_v) + |F| = |V(H ∘ X)| + μ(H[F])`. -/
theorem familyCorona_balance_eq [Fintype V] [∀ v, Fintype (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).indepNum + (familyCorona H X).maxMatchingSize +
        ∑ v : V, konigDeficiency (X v) + Fintype.card (coronaPerfectSet X) =
      Fintype.card (V ⊕ Σ v : V, W v) + (H.induce (coronaPerfectSet X)).maxMatchingSize := by
  classical
  have h1 : (familyCorona H X).indepNum = ∑ v : V, (X v).indepNum := indepNum_familyCorona H X
  have h2 : (familyCorona H X).maxMatchingSize =
      (H.induce (coronaPerfectSet X)).maxMatchingSize +
        ∑ v : V, (coneGraph (X v)).maxMatchingSize := maxMatchingSize_familyCorona H X
  have h3 := sum_maxMatchingSize_coneGraph_eq_add_sub X
  have hcard : Fintype.card (V ⊕ Σ v : V, W v) = Fintype.card V + ∑ v : V, Fintype.card (W v) :=
    card_familyCorona_verts
  have hdef : ∀ v : V, (X v).indepNum + (X v).maxMatchingSize + konigDeficiency (X v) =
      Fintype.card (W v) := fun v ↦ indepNum_add_maxMatchingSize_add_konigDeficiency (X v)
  have hsum_def :
      (∑ v : V, (X v).indepNum) + (∑ v : V, (X v).maxMatchingSize) +
        (∑ v : V, konigDeficiency (X v)) = ∑ v : V, Fintype.card (W v) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hdef v
  have hF_le : Fintype.card (coronaPerfectSet X) ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

/-- Clean natural-number deficit identity for `familyCorona H X`:
`κ(H ∘ X) + μ(H[F]) = ∑ v, κ(X_v) + |F|`. -/
theorem konigDeficiency_familyCorona_add [Fintype V] [∀ v, Fintype (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    konigDeficiency (familyCorona H X) + (H.induce (coronaPerfectSet X)).maxMatchingSize =
      (∑ v : V, konigDeficiency (X v)) + Fintype.card (coronaPerfectSet X) := by
  have hbal := familyCorona_balance_eq H X
  have hdef := indepNum_add_maxMatchingSize_add_konigDeficiency (familyCorona H X)
  omega

/-- Reformulation of the König–Egerváry characterization for `H ∘ X` with nonempty finite fibers:
`H ∘ X` is König–Egerváry iff `coronaPerfectSet X = ∅` and every fiber `X_v` is König–Egerváry. -/
theorem isKonigEgervary_familyCorona_iff_coronaPerfectSet_empty [Fintype V] [∀ v, Fintype (W v)]
    [∀ v, Nonempty (W v)] (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    IsKonigEgervary (familyCorona H X) ↔
      coronaPerfectSet X = ∅ ∧ ∀ v : V, IsKonigEgervary (X v) := by
  classical
  have hbal := konigDeficiency_familyCorona_add H X
  have hF_le : 2 * (H.induce (coronaPerfectSet X)).maxMatchingSize ≤
      Fintype.card (coronaPerfectSet X) :=
    (H.induce (coronaPerfectSet X)).two_mul_maxMatchingSize_le_card
  rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff]
  constructor
  · intro hκ
    rw [hκ, zero_add] at hbal
    have hF0 : Fintype.card (coronaPerfectSet X) = 0 := by omega
    have hF_empty : coronaPerfectSet X = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      have hpos : 0 < Fintype.card (coronaPerfectSet X) := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
      omega
    have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := by
      have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
      omega
    refine ⟨hF_empty, fun v ↦ ?_⟩
    rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff]
    exact Finset.sum_eq_zero_iff.mp hsum0 v (Finset.mem_univ v)
  · rintro ⟨hF_empty, hX⟩
    have hF0 : Fintype.card (coronaPerfectSet X) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ by rw [hF_empty] at hv; exact hv⟩
    have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
    have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := Finset.sum_eq_zero fun v _ ↦ by
      have hv := hX v
      rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff] at hv
      exact hv
    omega

/-- Characterization of König–Egerváry family coronas: for a finite base `H` and nonempty finite
fibers `X_v`, `H ∘ X` is König–Egerváry iff each `X_v` is König–Egerváry without a perfect
matching. -/
theorem isKonigEgervary_familyCorona_iff [Fintype V] [∀ v, Fintype (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    IsKonigEgervary (familyCorona H X) ↔
      ∀ v : V, IsKonigEgervary (X v) ∧ ¬ HasPerfectMatching (X v) := by
  rw [isKonigEgervary_familyCorona_iff_coronaPerfectSet_empty]
  constructor
  · rintro ⟨hF, hKE⟩ v
    refine ⟨hKE v, fun hp ↦ ?_⟩
    have hv : v ∈ coronaPerfectSet X :=
      (mem_coronaPerfectSet_iff X v).mpr ((hasPerfectMatching_iff_maxMatchingSize (X v)).mp hp)
    rw [hF] at hv
    exact hv
  · intro h
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, fun v ↦ (h v).1⟩
    exact (h v).2 ((hasPerfectMatching_iff_maxMatchingSize (X v)).mpr
      ((mem_coronaPerfectSet_iff X v).mp hv))

/-- For nonempty finite graphs `H` and `X`, `H ∘ X` is König–Egerváry iff `X` is König–Egerváry
without a perfect matching. -/
theorem isKonigEgervary_corona_iff [Fintype V] [Nonempty V] [Fintype U] [Nonempty U]
    (H : SimpleGraph V) (X : SimpleGraph U) :
    IsKonigEgervary (H.corona X) ↔ IsKonigEgervary X ∧ ¬ HasPerfectMatching X := by
  rw [← Iso.isKonigEgervary_iff (familyCoronaConstIso H X), isKonigEgervary_familyCorona_iff]
  constructor
  · intro h; exact h (Classical.arbitrary V)
  · intro h _; exact h

/-- For a nonempty finite base graph `H` and `n ≥ 1`, the clique corona `H ∘ K_n` is
König–Egerváry iff `n = 1`. -/
theorem isKonigEgervary_corona_top_iff [Fintype V] [Nonempty V] (H : SimpleGraph V) (n : ℕ)
    (hn : 0 < n) :
    IsKonigEgervary (H.corona (⊤ : SimpleGraph (Fin n))) ↔ n = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isKonigEgervary_corona_iff, isKonigEgervary_top_fin_iff_of_pos hn,
    hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]
  omega

end KonigCorona

/-! ### 2. Corollaries 2.5–2.8: Perfect and Unique Perfect Matchings -/

section MatchingsInKonigCoronas

variable {V U : Type*} {W : V → Type*}

private lemma sigma_inr_inj {V : Type*} {W : V → Type*} {v : V} {w₁ w₂ : W v}
    (h : (.inr ⟨v, w₁⟩ : V ⊕ Σ u : V, W u) = .inr ⟨v, w₂⟩) : w₁ = w₂ :=
  eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2

private def liftFiberMatchings [Fintype V] [DecidableEq V] [∀ v, DecidableEq (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (Mfib : ∀ v, Finset (Sym2 (W v))) (sat : V → Sym2 (V ⊕ Σ v : V, W v)) :
    Finset (Sym2 (V ⊕ Σ v : V, W v)) :=
  (Finset.univ.image sat) ∪
    Finset.univ.biUnion fun v ↦ (Mfib v).map (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map

private lemma liftFiberMatchings_isPerfect [Fintype V] [DecidableEq V] [∀ v, DecidableEq (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (Mfib : ∀ v, Finset (Sym2 (W v))) (hMfib : ∀ v, IsAlmostPerfectMatchingSet (X v) (Mfib v))
    (pickX : ∀ v, W v) (hpickX : ∀ v, ¬ IsSaturatedBy (Mfib v) (pickX v)) :
    IsPerfectMatchingSet (familyCorona H X)
      (liftFiberMatchings H X Mfib fun v ↦ s(.inl v, .inr ⟨v, pickX v⟩)) := by
  let sat : V → Sym2 (V ⊕ Σ v : V, W v) := fun v ↦ s(.inl v, .inr ⟨v, pickX v⟩)
  let Msat : Finset (Sym2 (V ⊕ Σ v : V, W v)) := Finset.univ.image sat
  have hMsat : (familyCorona H X).IsMatchingSet (Msat : Set _) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩; simp [sat]
    · rcases Finset.mem_image.mp he₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨v₂, _, rfl⟩
      have hv : v₁ ≠ v₂ := fun h ↦ hne (congrArg sat h)
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
      · exact hv (Sum.inl.inj h)
      · cases h
      · cases h
      · exact hv (Sigma.ext_iff.mp (Sum.inr.inj h)).1
  let Mfib_img : ∀ v, Finset (Sym2 (V ⊕ Σ u : V, W u)) :=
    fun v ↦ (Mfib v).map (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map
  have hMfib_v : ∀ v ∈ (Finset.univ : Finset V),
      (familyCorona H X).IsMatchingSet (Mfib_img v : Set _) :=
    fun v _ ↦ isMatchingSet_map_embedding (familyCoronaFiberEmbedding H X v) (hMfib v).1
  have hMfib_disj : ∀ v₁ ∈ (Finset.univ : Finset V), ∀ v₂ ∈ (Finset.univ : Finset V),
      v₁ ≠ v₂ → Disjoint (edgeMatchingVerts (Mfib_img v₁)) (edgeMatchingVerts (Mfib_img v₂)) := by
    intro v₁ _ v₂ _ hv
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨e₁, he₁, hze₁⟩ := mem_edgeMatchingVerts_iff.mp hz₁
    obtain ⟨e₂, he₂, hze₂⟩ := mem_edgeMatchingVerts_iff.mp hz₂
    rcases Finset.mem_map.mp he₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨_, _, rfl⟩
    rcases Sym2.mem_map.mp hze₁ with ⟨w₁, _, rfl⟩
    rcases Sym2.mem_map.mp hze₂ with ⟨w₂, _, h⟩
    exact hv (Sigma.ext_iff.mp (Sum.inr.inj h)).1.symm
  have hMfib_all : (familyCorona H X).IsMatchingSet
      ((Finset.univ.biUnion Mfib_img : Finset _) : Set _) :=
    isMatchingSet_biUnion Finset.univ Mfib_img hMfib_v hMfib_disj
  have hdisj_all : Disjoint (edgeMatchingVerts Msat)
      (edgeMatchingVerts (Finset.univ.biUnion Mfib_img)) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨e₁, he₁, hze₁⟩ := mem_edgeMatchingVerts_iff.mp hz₁
    rcases Finset.mem_image.mp he₁ with ⟨v₁, _, rfl⟩
    obtain ⟨e₂, he₂, hze₂⟩ := mem_edgeMatchingVerts_iff.mp hz₂
    rcases Finset.mem_biUnion.mp he₂ with ⟨v₂, _, he₂v⟩
    rcases Finset.mem_map.mp he₂v with ⟨e', he', rfl⟩
    rcases Sym2.mem_map.mp hze₂ with ⟨w₂, hw₂, rfl⟩
    rcases Sym2.mem_iff.mp hze₁ with h | h
    · cases h
    · have hv : v₁ = v₂ := (Sigma.ext_iff.mp (Sum.inr.inj h)).1.symm
      subst hv
      change (.inr ⟨v₁, w₂⟩ : V ⊕ Σ u, W u) = .inr ⟨v₁, pickX v₁⟩ at h
      exact hpickX v₁ ⟨e', he', sigma_inr_inj h ▸ hw₂⟩
  refine ⟨isMatchingSet_union_of_disjoint_verts hMsat hMfib_all hdisj_all, fun z ↦ ?_⟩
  rcases z with v | ⟨v, w⟩
  · exact ⟨sat v, Finset.mem_union_left _ (Finset.mem_image_of_mem sat (Finset.mem_univ v)),
      Sym2.mem_mk_left _ _⟩
  · by_cases hw : w = pickX v
    · subst hw
      exact ⟨sat v, Finset.mem_union_left _ (Finset.mem_image_of_mem sat (Finset.mem_univ v)),
        Sym2.mem_mk_right _ _⟩
    · have hsat_w : IsSaturatedBy (Mfib v) w := by
        by_contra hunsat
        exact hw ((hMfib v).2.unique hunsat (hpickX v))
      obtain ⟨e, he, hwe⟩ := hsat_w
      refine ⟨(familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
          Finset.mem_map_of_mem _ he⟩), Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩

private noncomputable def fiberMatchingFilter [∀ v, Fintype (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) (M : Finset (Sym2 (V ⊕ Σ v : V, W v)))
    (v : V) : Finset (Sym2 (W v)) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (W v) ↦
    (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e ∈ M

private lemma mem_fiberMatchingFilter_iff [∀ v, Fintype (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) (M : Finset (Sym2 (V ⊕ Σ v : V, W v)))
    (v : V) (e : Sym2 (W v)) :
    e ∈ fiberMatchingFilter H X M v ↔
      (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e ∈ M := by
  classical
  simp [fiberMatchingFilter]

private lemma restrictFiberMatching_isAlmostPerfect [∀ v, Fintype (W v)]
    {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)} {M : Finset (Sym2 (V ⊕ Σ v : V, W v))}
    (hM : IsPerfectMatchingSet (familyCorona H X) M) (hKE : ∀ v : V, ¬ HasPerfectMatching (X v))
    (v : V) :
    IsAlmostPerfectMatchingSet (X v) (fiberMatchingFilter H X M v) ∧
      ∃ x : W v, ¬ IsSaturatedBy (fiberMatchingFilter H X M v) x ∧ s(.inl v, .inr ⟨v, x⟩) ∈ M := by
  classical
  let emb := familyCoronaFiberEmbedding H X v
  let Mv : Finset (Sym2 (W v)) := fiberMatchingFilter H X M v
  have hMv_mem : ∀ e, e ∈ Mv ↔ emb.toEmbedding.sym2Map e ∈ M :=
    fun e ↦ mem_fiberMatchingFilter_iff H X M v e
  have hMv_match : (X v).IsMatchingSet (Mv : Set (Sym2 (W v))) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · induction e using Sym2.ind with | _ a b =>
      exact emb.map_adj_iff.mp (hM.1.1 ((hMv_mem s(a, b)).mp he))
    · have hdisj := Set.disjoint_left.mp (hM.1.2 ((hMv_mem e₁).mp he₁)
        ((hMv_mem e₂).mp he₂) (fun h ↦ hne (Sym2.map.injective emb.injective h)))
      change Disjoint (e₁ : Set (W v)) (e₂ : Set (W v))
      rw [Set.disjoint_left]
      exact fun w hw₁ hw₂ ↦ hdisj (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩)
        (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
  let Mv_img : Finset (Sym2 (V ⊕ Σ u : V, W u)) := Mv.map emb.toEmbedding.sym2Map
  have hsat_all : ∀ w : W v, IsSaturatedBy M (.inr ⟨v, w⟩) := fun w ↦ hM.2 (.inr ⟨v, w⟩)
  have hfib_edges : ∀ e ∈ M,
      (∃ w : W v, (.inr ⟨v, w⟩ : V ⊕ Σ u : V, W u) ∈ e) →
        e ∈ Mv_img ∨ ∃ w : W v, e = s(.inl v, .inr ⟨v, w⟩) := by
    intro e heM ⟨w, hwe⟩
    induction e using Sym2.ind with | _ a b =>
    have hadj : (familyCorona H X).Adj a b := hM.1.1 heM
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · rcases b with u | ⟨u, w'⟩
      · have huv : v = u := familyCorona_adj_inr_inl.mp hadj
        subst huv; exact Or.inr ⟨w, Sym2.eq_swap⟩
      · have huv : v = u := (familyCorona_adj_inr_inr.mp hadj).1
        subst huv
        refine Or.inl (Finset.mem_map.mpr
          ⟨s(w, w'), (hMv_mem s(w, w')).mpr (by simpa [emb] using heM), rfl⟩)
    · rcases a with u | ⟨u, w'⟩
      · have huv : u = v := familyCorona_adj_inl_inr.mp hadj
        subst huv; exact Or.inr ⟨w, rfl⟩
      · have huv : u = v := (familyCorona_adj_inr_inr.mp hadj).1
        subst huv
        refine Or.inl (Finset.mem_map.mpr
          ⟨s(w', w), (hMv_mem s(w', w)).mpr (by simpa [emb] using heM), rfl⟩)
  let verts_Mv : Finset (W v) := edgeMatchingVerts Mv
  have h_diff_le : (Finset.univ \ verts_Mv).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    rw [Finset.mem_sdiff] at hw₁ hw₂
    obtain ⟨e₁, he₁, hw₁e⟩ := hsat_all w₁
    obtain ⟨e₂, he₂, hw₂e⟩ := hsat_all w₂
    have hnot₁ : e₁ ∉ Mv_img := fun hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨e', he', rfl⟩
      rcases Sym2.mem_map.mp hw₁e with ⟨w', hw', hweq⟩
      exact hw₁.2 (mem_edgeMatchingVerts_iff.mpr ⟨e', he', sigma_inr_inj hweq ▸ hw'⟩)
    have hnot₂ : e₂ ∉ Mv_img := fun hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨e', he', rfl⟩
      rcases Sym2.mem_map.mp hw₂e with ⟨w', hw', hweq⟩
      exact hw₂.2 (mem_edgeMatchingVerts_iff.mpr ⟨e', he', sigma_inr_inj hweq ▸ hw'⟩)
    obtain ⟨x₁, hx₁⟩ := (hfib_edges e₁ he₁ ⟨w₁, hw₁e⟩).resolve_left hnot₁
    obtain ⟨x₂, hx₂⟩ := (hfib_edges e₂ he₂ ⟨w₂, hw₂e⟩).resolve_left hnot₂
    have heq_e : e₁ = e₂ := hM.1.eq_of_mem he₁ he₂
      (hx₁ ▸ Sym2.mem_mk_left _ _) (hx₂ ▸ Sym2.mem_mk_left _ _)
    have hxw₁ : w₁ = x₁ := by
      rw [hx₁] at hw₁e
      rcases Sym2.mem_iff.mp hw₁e with h | h
      · cases h
      · exact sigma_inr_inj h
    have hxw₂ : w₂ = x₂ := by
      rw [hx₂] at hw₂e
      rcases Sym2.mem_iff.mp hw₂e with h | h
      · cases h
      · exact sigma_inr_inj h
    have hx_eq : x₁ = x₂ := by
      have hmem : (.inr ⟨v, x₂⟩ : V ⊕ Σ u : V, W u) ∈ s(.inl v, .inr ⟨v, x₁⟩) := by
        rw [← hx₁, heq_e, hx₂]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hmem with h | h
      · cases h
      · exact (sigma_inr_inj h).symm
    exact hxw₁.trans (hx_eq.trans hxw₂.symm)
  have hno_perf : 2 * (X v).maxMatchingSize < Fintype.card (W v) :=
    lt_of_le_of_ne (X v).two_mul_maxMatchingSize_le_card
      (fun h ↦ hKE v ((hasPerfectMatching_iff_maxMatchingSize (X v)).mpr h))
  have hverts_eq : verts_Mv.card = 2 * Mv.card := hMv_match.card_edgeMatchingVerts
  have hsum_Mv : (Finset.univ \ verts_Mv).card + verts_Mv.card = Fintype.card (W v) := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ verts_Mv)
  have hMv_le : Mv.card ≤ (X v).maxMatchingSize := hMv_match.card_le_maxMatchingSize
  have hcard_eq : 2 * Mv.card + 1 = Fintype.card (W v) := by omega
  have hAP : IsAlmostPerfectMatchingSet (X v) Mv :=
    (isAlmostPerfectMatchingSet_iff_card (X v) Mv).mpr ⟨hMv_match, hcard_eq⟩
  obtain ⟨x, hx_unsat, _⟩ := hAP.2
  obtain ⟨ex, hex, hxin⟩ := hsat_all x
  have hnot_x : ex ∉ Mv_img := fun hmem ↦ by
    rcases Finset.mem_map.mp hmem with ⟨e', he', rfl⟩
    rcases Sym2.mem_map.mp hxin with ⟨w', hw', hweq⟩
    exact hx_unsat ⟨e', he', sigma_inr_inj hweq ▸ hw'⟩
  obtain ⟨x', hx'⟩ := (hfib_edges ex hex ⟨x, hxin⟩).resolve_left hnot_x
  have hxx' : x = x' := by
    rw [hx'] at hxin
    rcases Sym2.mem_iff.mp hxin with h | h
    · cases h
    · exact sigma_inr_inj h
  subst hxx'
  exact ⟨hAP, x, hx_unsat, hx' ▸ hex⟩

/-- A family corona `H ∘ X` with nonempty finite fibers is König–Egerváry with a perfect matching
iff each fiber `X_v` is König–Egerváry with an almost perfect matching. -/
theorem isKonigEgervary_and_hasPerfectMatching_familyCorona_iff [Fintype V] [∀ v, Fintype (W v)]
    [∀ v, Nonempty (W v)] (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (IsKonigEgervary (familyCorona H X) ∧ HasPerfectMatching (familyCorona H X)) ↔
      ∀ v : V, IsKonigEgervary (X v) ∧ HasAlmostPerfectMatching (X v) := by
  classical
  constructor
  · rintro ⟨hKE, hPM⟩ v
    have hKE_X := (isKonigEgervary_familyCorona_iff H X).mp hKE v
    obtain ⟨M, hM⟩ := hPM
    exact ⟨hKE_X.1, _, (restrictFiberMatching_isAlmostPerfect hM
      (fun u ↦ ((isKonigEgervary_familyCorona_iff H X).mp hKE u).2) v).1⟩
  · intro h
    have hKE : IsKonigEgervary (familyCorona H X) := by
      rw [isKonigEgervary_familyCorona_iff]
      intro v
      refine ⟨(h v).1, fun hp ↦ ?_⟩
      have h1 := (hasPerfectMatching_iff_maxMatchingSize (X v)).mp hp
      have h2 := (hasAlmostPerfectMatching_iff_maxMatchingSize (X v)).mp (h v).2
      omega
    refine ⟨hKE, ?_⟩
    let pickM : ∀ v : V, Finset (Sym2 (W v)) := fun v ↦ (h v).2.choose
    have hpickM : ∀ v : V, IsAlmostPerfectMatchingSet (X v) (pickM v) :=
      fun v ↦ (h v).2.choose_spec
    let pickX : ∀ v : V, W v := fun v ↦ (hpickM v).2.choose
    have hpickX : ∀ v : V, ¬ IsSaturatedBy (pickM v) (pickX v) :=
      fun v ↦ (hpickM v).2.choose_spec.1
    exact ⟨_, liftFiberMatchings_isPerfect H X pickM hpickM pickX hpickX⟩

private lemma mem_liftFiberMatchings_iff [Fintype V] [DecidableEq V] [∀ v, DecidableEq (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (Mfib : ∀ v, Finset (Sym2 (W v))) (sat : V → Sym2 (V ⊕ Σ v : V, W v))
    (hsat : ∀ u, ∃ x : W u, sat u = s(.inl u, .inr ⟨u, x⟩))
    (v : V) (e : Sym2 (W v)) :
    (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e ∈
        liftFiberMatchings H X Mfib sat ↔ e ∈ Mfib v := by
  simp only [liftFiberMatchings, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro (⟨u, h⟩ | ⟨u, e', he', heq⟩)
    · obtain ⟨x, hx⟩ := hsat u
      rw [hx] at h
      induction e using Sym2.ind with | _ a b =>
      change s((Sum.inl u : V ⊕ Σ u, W u), Sum.inr ⟨u, x⟩) =
        s(Sum.inr ⟨v, a⟩, Sum.inr ⟨v, b⟩) at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
    · induction e using Sym2.ind with | _ a b =>
      induction e' using Sym2.ind with | _ c d =>
      change s((Sum.inr ⟨u, c⟩ : V ⊕ Σ u, W u), Sum.inr ⟨u, d⟩) =
        s(Sum.inr ⟨v, a⟩, Sum.inr ⟨v, b⟩) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have huv : u = v := (Sigma.ext_iff.mp (Sum.inr.inj h1)).1
        subst huv
        have hac : c = a := sigma_inr_inj h1
        have hbd : d = b := sigma_inr_inj h2
        subst hac; subst hbd; exact he'
      · have huv : u = v := (Sigma.ext_iff.mp (Sum.inr.inj h1)).1
        subst huv
        have hcb : c = b := sigma_inr_inj h1
        have hda : d = a := sigma_inr_inj h2
        subst hcb; subst hda; rw [Sym2.eq_swap]; exact he'
  · intro he
    exact Or.inr ⟨v, e, he, rfl⟩

/-- A family corona `H ∘ X` with nonempty finite fibers is König–Egerváry with a unique perfect
matching iff each fiber `X_v` is König–Egerváry with a unique almost perfect matching. -/
theorem isKonigEgervary_and_hasUniquePerfectMatching_familyCorona_iff [Fintype V]
    [∀ v, Fintype (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (IsKonigEgervary (familyCorona H X) ∧ HasUniquePerfectMatching (familyCorona H X)) ↔
      ∀ v : V, IsKonigEgervary (X v) ∧ HasUniqueAlmostPerfectMatching (X v) := by
  classical
  constructor
  · rintro ⟨hKE, huniq⟩
    obtain ⟨M₀, hM₀, hM₀uniq⟩ := (hasUniquePerfectMatching_iff _).mp huniq
    have hAP : ∀ v : V, IsKonigEgervary (X v) ∧ HasAlmostPerfectMatching (X v) :=
      (isKonigEgervary_and_hasPerfectMatching_familyCorona_iff H X).mp ⟨hKE, ⟨M₀, hM₀⟩⟩
    intro v
    refine ⟨(hAP v).1, ?_⟩
    obtain ⟨Mv, hMv⟩ := (hAP v).2
    refine ⟨Mv, hMv, fun Nv hNv ↦ ?_⟩
    let pickM₁ : ∀ u : V, Finset (Sym2 (W u)) := fun u ↦
      if hu : u = v then hu ▸ Mv else (hAP u).2.choose
    have hpickM₁ : ∀ u : V, IsAlmostPerfectMatchingSet (X u) (pickM₁ u) := fun u ↦ by
      dsimp only [pickM₁]; split_ifs with hu
      · subst hu; exact hMv
      · exact (hAP u).2.choose_spec
    let pickM₂ : ∀ u : V, Finset (Sym2 (W u)) := fun u ↦
      if hu : u = v then hu ▸ Nv else (hAP u).2.choose
    have hpickM₂ : ∀ u : V, IsAlmostPerfectMatchingSet (X u) (pickM₂ u) := fun u ↦ by
      dsimp only [pickM₂]; split_ifs with hu
      · subst hu; exact hNv
      · exact (hAP u).2.choose_spec
    let x₁ : ∀ u : V, W u := fun u ↦ (hpickM₁ u).2.choose
    let hx₁ : ∀ u : V, ¬ IsSaturatedBy (pickM₁ u) (x₁ u) :=
      fun u ↦ (hpickM₁ u).2.choose_spec.1
    let x₂ : ∀ u : V, W u := fun u ↦ (hpickM₂ u).2.choose
    let hx₂ : ∀ u : V, ¬ IsSaturatedBy (pickM₂ u) (x₂ u) :=
      fun u ↦ (hpickM₂ u).2.choose_spec.1
    let M₁ := liftFiberMatchings H X pickM₁ fun u ↦ s(.inl u, .inr ⟨u, x₁ u⟩)
    let M₂ := liftFiberMatchings H X pickM₂ fun u ↦ s(.inl u, .inr ⟨u, x₂ u⟩)
    have hPM₁ := liftFiberMatchings_isPerfect H X pickM₁ hpickM₁ x₁ hx₁
    have hPM₂ := liftFiberMatchings_isPerfect H X pickM₂ hpickM₂ x₂ hx₂
    have hMeq : M₁ = M₂ := (hM₀uniq M₁ hPM₁).trans (hM₀uniq M₂ hPM₂).symm
    ext e
    have hin₁ : (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e ∈ M₁ ↔ e ∈ Mv := by
      simpa [pickM₁] using mem_liftFiberMatchings_iff H X pickM₁
        (fun u ↦ s(.inl u, .inr ⟨u, x₁ u⟩)) (fun u ↦ ⟨x₁ u, rfl⟩) v e
    have hin₂ : (familyCoronaFiberEmbedding H X v).toEmbedding.sym2Map e ∈ M₂ ↔ e ∈ Nv := by
      simpa [pickM₂] using mem_liftFiberMatchings_iff H X pickM₂
        (fun u ↦ s(.inl u, .inr ⟨u, x₂ u⟩)) (fun u ↦ ⟨x₂ u, rfl⟩) v e
    rw [← hin₁, ← hin₂, hMeq]
  · intro h
    have hPM : IsKonigEgervary (familyCorona H X) ∧ HasPerfectMatching (familyCorona H X) :=
      (isKonigEgervary_and_hasPerfectMatching_familyCorona_iff H X).mpr
        (fun v ↦ ⟨(h v).1, (h v).2.exists⟩)
    have hnoPerf : ∀ v : V, ¬ HasPerfectMatching (X v) := fun v hp ↦ by
      have h1 := (hasPerfectMatching_iff_maxMatchingSize (X v)).mp hp
      have h2 := (hasAlmostPerfectMatching_iff_maxMatchingSize (X v)).mp (h v).2.exists
      omega
    refine ⟨hPM.1, ?_⟩
    let Mv_uniq : ∀ v : V, Finset (Sym2 (W v)) := fun v ↦ (h v).2.choose
    have hMv_uniq : ∀ v : V, IsAlmostPerfectMatchingSet (X v) (Mv_uniq v) ∧
        ∀ N, IsAlmostPerfectMatchingSet (X v) N → N = Mv_uniq v :=
      fun v ↦ (h v).2.choose_spec
    let x_uniq : ∀ v : V, W v := fun v ↦ (hMv_uniq v).1.2.choose
    have hx_uniq : ∀ v : V, ¬ IsSaturatedBy (Mv_uniq v) (x_uniq v) :=
      fun v ↦ (hMv_uniq v).1.2.choose_spec.1
    let M₀ := liftFiberMatchings H X Mv_uniq fun v ↦ s(.inl v, .inr ⟨v, x_uniq v⟩)
    have hM₀ : IsPerfectMatchingSet (familyCorona H X) M₀ :=
      liftFiberMatchings_isPerfect H X Mv_uniq (fun v ↦ (hMv_uniq v).1) x_uniq hx_uniq
    have hM_eq_M₀ : ∀ M, IsPerfectMatchingSet (familyCorona H X) M → M = M₀ := by
      intro M hM
      have hsub : M₀ ⊆ M := by
        intro e he₀
        simp only [M₀, liftFiberMatchings, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_map] at he₀
        rcases he₀ with ⟨v, rfl⟩ | ⟨v, e', he', rfl⟩
        · obtain ⟨hAP, x, hx_unsat, hx_mem⟩ :=
            restrictFiberMatching_isAlmostPerfect hM hnoPerf v
          have hMeq : fiberMatchingFilter H X M v = Mv_uniq v := (hMv_uniq v).2 _ hAP
          have hxe : x = x_uniq v := (hMv_uniq v).1.2.unique (hMeq ▸ hx_unsat) (hx_uniq v)
          exact hxe ▸ hx_mem
        · obtain ⟨hAP, _, _, _⟩ := restrictFiberMatching_isAlmostPerfect hM hnoPerf v
          have hMeq : fiberMatchingFilter H X M v = Mv_uniq v := (hMv_uniq v).2 _ hAP
          exact (mem_fiberMatchingFilter_iff H X M v e').mp (hMeq.symm ▸ he')
      have hcard_eq : M₀.card = M.card := by
        have hc0 := ((isPerfectMatchingSet_iff_card _ M₀).mp hM₀).2
        have hc1 := ((isPerfectMatchingSet_iff_card _ M).mp hM).2
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact ⟨M₀, hM₀, hM_eq_M₀⟩

/-- For nonempty finite graphs `H` and `X`, `H ∘ X` is König–Egerváry with a perfect matching iff
`X` is König–Egerváry with an almost perfect matching. -/
theorem isKonigEgervary_and_hasPerfectMatching_corona_iff [Fintype V] [Nonempty V] [Fintype U]
    [Nonempty U] (H : SimpleGraph V) (X : SimpleGraph U) :
    (IsKonigEgervary (H.corona X) ∧ HasPerfectMatching (H.corona X)) ↔
      IsKonigEgervary X ∧ HasAlmostPerfectMatching X := by
  have iso := familyCoronaConstIso H X
  rw [← Iso.isKonigEgervary_iff iso, ← Iso.hasPerfectMatching_iff iso,
    isKonigEgervary_and_hasPerfectMatching_familyCorona_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary V), fun h _ ↦ h⟩

/-- For nonempty finite graphs `H` and `X`, `H ∘ X` is König–Egerváry with a unique perfect
matching iff `X` is König–Egerváry with a unique almost perfect matching. -/
theorem isKonigEgervary_and_hasUniquePerfectMatching_corona_iff [Fintype V] [Nonempty V]
    [Fintype U] [Nonempty U] (H : SimpleGraph V) (X : SimpleGraph U) :
    (IsKonigEgervary (H.corona X) ∧ HasUniquePerfectMatching (H.corona X)) ↔
      IsKonigEgervary X ∧ HasUniqueAlmostPerfectMatching X := by
  have iso := familyCoronaConstIso H X
  rw [← Iso.isKonigEgervary_iff iso, ← Iso.hasUniquePerfectMatching_iff iso,
    isKonigEgervary_and_hasUniquePerfectMatching_familyCorona_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary V), fun h _ ↦ h⟩

private lemma exists_adj_of_isPerfectMatchingSet {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsPerfectMatchingSet G M) (x : V) :
    ∃ y : V, G.Adj x y ∧ s(x, y) ∈ M := by
  obtain ⟨e, he, hmem⟩ := hM.2 x
  induction e using Sym2.ind with | _ a b =>
  have hadj : G.Adj a b := hM.1.1 he
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · exact ⟨b, hadj, he⟩
  · exact ⟨a, hadj.symm, Sym2.eq_swap ▸ he⟩

/-- Counterexample showing that `HasUniquePerfectMatching (H.corona X)` alone does not imply
`IsKonigEgervary X ∧ HasUniqueAlmostPerfectMatching X` (nor `IsKonigEgervary (H.corona X)`):
`K_2 ∘ K_2` has a unique perfect matching, whereas `K_2` has no almost perfect matching and
`K_2 ∘ K_2` is not König–Egerváry. -/
theorem erratum_cor27_K2_K2_counterexample :
    HasUniquePerfectMatching ((⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ HasAlmostPerfectMatching (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ IsKonigEgervary ((⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 2))) := by
  let V := Fin 2 ⊕ Fin 2 × Fin 2
  let G : SimpleGraph V := (⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 2))
  let es : List (V × V) :=
    [(.inl 0, .inl 1), (.inr (0, 0), .inr (0, 1)), (.inr (1, 0), .inr (1, 1))]
  let M₀ : Finset (Sym2 V) := (es.map fun p ↦ s(p.1, p.2)).toFinset
  have hM₀ : IsPerfectMatchingSet G M₀ :=
    (isPerfectMatchingSet_iff_card G M₀).mpr
      ⟨isMatchingSet_of_disjoint_list G es (by decide) (by decide), by decide⟩
  have huniq : HasUniquePerfectMatching G := by
    refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
    have hnot : ∀ j w : Fin 2, s((Sum.inl j : V), Sum.inr (j, w)) ∉ M := by
      intro j w hw
      obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM (.inr (j, w + 1))
      have hy_in : y ∈ s((Sum.inl j : V), Sum.inr (j, w)) := by
        fin_cases j <;> fin_cases w <;>
          (rcases y with k | ⟨k, u⟩ <;> [fin_cases k; (fin_cases k <;> fin_cases u)]) <;>
          revert hy_adj <;> decide
      have heq := hM.1.eq_of_mem hy_mem hw (Sym2.mem_mk_right _ _) hy_in
      have hbad : (Sum.inr (j, w + 1) : V) ∈ s((Sum.inl j : V), Sum.inr (j, w)) :=
        heq ▸ Sym2.mem_mk_left _ _
      fin_cases j <;> fin_cases w <;> revert hbad <;> decide
    have hfib : ∀ j : Fin 2, s((Sum.inr (j, 0) : V), Sum.inr (j, 1)) ∈ M := by
      intro j
      obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM (.inr (j, 0))
      fin_cases j <;>
        (rcases y with k | ⟨k, u⟩ <;> [fin_cases k; (fin_cases k <;> fin_cases u)])
      all_goals try (exfalso; revert hy_adj; decide)
      · rw [Sym2.eq_swap] at hy_mem; exact absurd hy_mem (hnot 0 0)
      · exact hy_mem
      · rw [Sym2.eq_swap] at hy_mem; exact absurd hy_mem (hnot 1 0)
      · exact hy_mem
    have hbase : s((Sum.inl 0 : V), Sum.inl 1) ∈ M := by
      obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM (.inl 0)
      rcases y with k | ⟨k, u⟩ <;> [fin_cases k; (fin_cases k <;> fin_cases u)]
      all_goals try (exfalso; revert hy_adj; decide)
      · exact hy_mem
      · exact absurd hy_mem (hnot 0 0)
      · exact absurd hy_mem (hnot 0 1)
    have hsub : M₀ ⊆ M := by
      intro e he
      simp only [M₀, es, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hbase
      · exact hfib 0
      · exact hfib 1
    have hc1 := (isPerfectMatchingSet_iff_card G M).mp hM
    have hc0 := (isPerfectMatchingSet_iff_card G M₀).mp hM₀
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨huniq, ?_, ?_⟩
  · rw [hasAlmostPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]
    decide
  · rw [isKonigEgervary_corona_iff]
    rintro ⟨_, hnp⟩
    apply hnp
    rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]

/-- Six-vertex graph formed by two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the bridge
edge `{2, 3}`. -/
def twoTriBridge : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5), s(3, 5), s(2, 3)}

/-- Decidability of adjacency in `twoTriBridge`. -/
instance instDecidableRelTwoTriBridgeAdj : DecidableRel twoTriBridge.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5),
      s(3, 5), s(2, 3)} : Finset (Sym2 (Fin 6))))
    (by simp [twoTriBridge, SimpleGraph.fromEdgeSet_adj, and_comm])

private lemma hasUniquePerfectMatching_twoTriBridge : HasUniquePerfectMatching twoTriBridge := by
  let es : List (Fin 6 × Fin 6) := [(0, 1), (2, 3), (4, 5)]
  let M₀ : Finset (Sym2 (Fin 6)) := (es.map fun p ↦ s(p.1, p.2)).toFinset
  have hM₀ : IsPerfectMatchingSet twoTriBridge M₀ :=
    (isPerfectMatchingSet_iff_card twoTriBridge M₀).mpr
      ⟨isMatchingSet_of_disjoint_list twoTriBridge es (by decide) (by decide), by decide⟩
  refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  have h23 : s((2 : Fin 6), 3) ∈ M := by
    by_contra hnot
    let M' : Finset (Sym2 (Fin 6)) := M.filter fun e ↦ ∀ v ∈ e, v ∈ ({0, 1, 2} : Finset (Fin 6))
    have hM' : twoTriBridge.IsMatchingSet (M' : Set (Sym2 (Fin 6))) :=
      hM.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hverts : edgeMatchingVerts M' = {0, 1, 2} := by
      ext v
      rw [mem_edgeMatchingVerts_iff]
      constructor
      · rintro ⟨e, he, hve⟩; exact (Finset.mem_filter.mp he).2 v hve
      · intro hv
        obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM v
        have hy_sub : y ∈ ({0, 1, 2} : Finset (Fin 6)) := by
          fin_cases v <;> simp at hv <;> fin_cases y <;> revert hy_adj hy_mem <;>
            first
            | (intro _ _; decide)
            | (intro h _; exfalso; revert h; decide)
            | (intro _ hm; exact absurd hm hnot)
        refine ⟨s(v, y), Finset.mem_filter.mpr ⟨hy_mem, fun z hz ↦ ?_⟩, Sym2.mem_mk_left _ _⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hc := hM'.card_edgeMatchingVerts
    rw [hverts] at hc
    have h3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
    omega
  have h01 : s((0 : Fin 6), 1) ∈ M := by
    obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM 0
    fin_cases y
    all_goals try (exfalso; revert hy_adj; decide)
    · exact hy_mem
    · have heq := hM.1.eq_of_mem hy_mem h23 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      have h0in : (0 : Fin 6) ∈ s((2 : Fin 6), 3) := heq ▸ Sym2.mem_mk_left _ _
      exact absurd h0in (by decide)
  have h45 : s((4 : Fin 6), 5) ∈ M := by
    obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM 4
    fin_cases y
    all_goals try (exfalso; revert hy_adj; decide)
    · have heq := hM.1.eq_of_mem hy_mem h23 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      have h4in : (4 : Fin 6) ∈ s((2 : Fin 6), 3) := heq ▸ Sym2.mem_mk_left _ _
      exact absurd h4in (by decide)
    · exact hy_mem
  have hsub : M₀ ⊆ M := by
    intro e he
    simp only [M₀, es, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hc1 := (isPerfectMatchingSet_iff_card twoTriBridge M).mp hM
  have hc0 := (isPerfectMatchingSet_iff_card twoTriBridge M₀).mp hM₀
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma not_isKonigEgervary_twoTriBridge : ¬ IsKonigEgervary twoTriBridge := by
  have hind : twoTriBridge.indepNum ≤ 2 := by
    obtain ⟨S, hS⟩ := twoTriBridge.maximumIndepSet_exists
    rw [← twoTriBridge.maximumIndepSet_card_eq_indepNum S hS]
    have hA : (S ∩ ({0, 1, 2} : Finset (Fin 6))).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl <;>
        first | exact hab rfl | exact hS.isIndepSet ha.1 hb.1 (by decide) (by decide)
    have hB : (S ∩ ({3, 4, 5} : Finset (Fin 6))).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl <;>
        first | exact hab rfl | exact hS.isIndepSet ha.1 hb.1 (by decide) (by decide)
    have hsub : S = (S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) := by ext x; fin_cases x <;> simp
    calc S.card = ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5})).card := by rw [← hsub]
      _ ≤ (S ∩ {0, 1, 2}).card + (S ∩ {3, 4, 5}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hA hB
  have hmu : twoTriBridge.maxMatchingSize ≤ 3 := by
    have h := twoTriBridge.two_mul_maxMatchingSize_le_card; simp at h; omega
  rw [isKonigEgervary_iff, Fintype.card_fin]; omega

private lemma hasUniqueAlmostPerfectMatching_twoTriBridge_sum_unit :
    HasUniqueAlmostPerfectMatching (twoTriBridge ⊕g (⊤ : SimpleGraph Unit)) := by
  let X := twoTriBridge ⊕g (⊤ : SimpleGraph Unit)
  rw [hasUniqueAlmostPerfectMatching_iff_exists_induce]
  let s : Set (Fin 6 ⊕ Unit) := Set.range Sum.inl
  refine ⟨s, .inr (), ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, h⟩; cases h
  · ext (i | ⟨⟨⟩⟩)
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨i, rfl⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr rfl⟩
  · rintro _ ⟨i, rfl⟩ hadj; simp at hadj
  · have hspec : ∀ z : s, Sum.inl z.2.choose = z.1 := fun z ↦ z.2.choose_spec
    let hiso : X.induce s ≃g twoTriBridge :=
      { toFun := fun x ↦ x.2.choose
        invFun := fun i ↦ ⟨Sum.inl i, i, rfl⟩
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.choose_spec
        right_inv := fun i ↦ Sum.inl.inj (⟨i, rfl⟩ : ∃ j, Sum.inl j = Sum.inl i).choose_spec
        map_rel_iff' := fun {x y} ↦ by
          change twoTriBridge.Adj x.2.choose y.2.choose ↔ X.Adj x.1 y.1
          rw [← sum_adj_inl (G := twoTriBridge) (H := (⊤ : SimpleGraph Unit)), hspec x, hspec y] }
    exact (Iso.hasUniquePerfectMatching_iff hiso).mpr hasUniquePerfectMatching_twoTriBridge

/-- Counterexample showing that `HasUniquePerfectMatching (K_1 ∘ X)` and
`HasUniqueAlmostPerfectMatching X` can both hold while `X` is not König–Egerváry (taking
`X = twoTriBridge ⊕g K_1`). -/
theorem erratum_cor27_K1_counterexample :
    let X := twoTriBridge ⊕g (⊤ : SimpleGraph Unit)
    HasUniquePerfectMatching ((⊤ : SimpleGraph Unit).corona X) ∧
      HasUniqueAlmostPerfectMatching X ∧ ¬ IsKonigEgervary X := by
  let X := twoTriBridge ⊕g (⊤ : SimpleGraph Unit)
  have hAP_X : HasUniqueAlmostPerfectMatching X :=
    hasUniqueAlmostPerfectMatching_twoTriBridge_sum_unit
  obtain ⟨M_X, hM_X, hM_X_uniq⟩ := (hasUniqueAlmostPerfectMatching_iff X).mp hAP_X
  obtain ⟨u, hu_unsat, _⟩ := ((isAlmostPerfectMatchingSet_iff X M_X).mp hM_X).2
  let G := (⊤ : SimpleGraph Unit).corona X
  let emb : X ↪g G :=
    { toFun := fun x ↦ .inr ((), x)
      inj' := fun a b h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (.inr ((), a)) (.inr ((), b)) ↔ X.Adj a b; simp [G] }
  let e₀ : Sym2 (Unit ⊕ Unit × (Fin 6 ⊕ Unit)) := s(.inl (), .inr ((), u))
  let M₀ : Finset (Sym2 (Unit ⊕ Unit × (Fin 6 ⊕ Unit))) :=
    insert e₀ (M_X.map emb.toEmbedding.sym2Map)
  have hM₀_not : e₀ ∉ M_X.map emb.toEmbedding.sym2Map := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨e', he', heq⟩
    have hmem_in : (Sum.inr ((), u) : Unit ⊕ Unit × (Fin 6 ⊕ Unit)) ∈
        emb.toEmbedding.sym2Map e' := heq ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_map.mp hmem_in with ⟨w, hw, hwe⟩
    exact hu_unsat ⟨e', he', emb.injective hwe ▸ hw⟩
  have hM₀ : IsPerfectMatchingSet G M₀ := by
    rw [isPerfectMatchingSet_iff_card]
    have hmatch_map : G.IsMatchingSet ((M_X.map emb.toEmbedding.sym2Map : Finset _) : Set _) :=
      isMatchingSet_map_embedding emb hM_X.1
    have hdisj : Disjoint (edgeMatchingVerts {e₀})
        (edgeMatchingVerts (M_X.map emb.toEmbedding.sym2Map)) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨e₁, he₁, hze₁⟩ := mem_edgeMatchingVerts_iff.mp hz₁
      rw [Finset.mem_singleton.mp he₁] at hze₁
      obtain ⟨e₂, he₂, hze₂⟩ := mem_edgeMatchingVerts_iff.mp hz₂
      rcases Finset.mem_map.mp he₂ with ⟨e', he', rfl⟩
      rcases Sym2.mem_map.mp hze₂ with ⟨w, hw, rfl⟩
      rcases Sym2.mem_iff.mp hze₁ with h | h
      · cases h
      · have hwu : w = u := (Prod.ext_iff.mp (Sum.inr.inj h)).2
        exact hu_unsat ⟨e', he', hwu ▸ hw⟩
    have he₀_match : G.IsMatchingSet (({e₀} : Finset _) : Set _) := by simp [e₀, G]
    have hM₀_union : M₀ = {e₀} ∪ M_X.map emb.toEmbedding.sym2Map := Finset.insert_eq _ _
    have hM₀_match : G.IsMatchingSet (M₀ : Set _) := by
      rw [hM₀_union]
      exact isMatchingSet_union_of_disjoint_verts he₀_match hmatch_map hdisj
    have hcardX := ((isAlmostPerfectMatchingSet_iff_card X M_X).mp hM_X).2
    have hcard_M₀ : M₀.card = M_X.card + 1 := by
      rw [Finset.card_insert_of_notMem hM₀_not, Finset.card_map]
    refine ⟨hM₀_match, ?_⟩
    have hcV : Fintype.card (Unit ⊕ Unit × (Fin 6 ⊕ Unit)) = Fintype.card (Fin 6 ⊕ Unit) + 1 := by
      simp
    omega
  have huniq : HasUniquePerfectMatching G := by
    refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
    obtain ⟨y, hy_adj, hy_mem⟩ := exists_adj_of_isPerfectMatchingSet hM (.inl ())
    rcases y with ⟨⟩ | ⟨⟨⟩, x⟩
    · exfalso; simp [G] at hy_adj
    · let M_rem : Finset (Sym2 (Fin 6 ⊕ Unit)) :=
        Finset.univ.filter fun e : Sym2 (Fin 6 ⊕ Unit) ↦ emb.toEmbedding.sym2Map e ∈ M
      have hM_rem_match : X.IsMatchingSet (M_rem : Set _) := by
        refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
        · induction e using Sym2.ind with | _ a b =>
          exact emb.map_adj_iff.mp (hM.1.1 (Finset.mem_filter.mp he).2)
        · have hdisj := Set.disjoint_left.mp (hM.1.2 (Finset.mem_filter.mp he₁).2
            (Finset.mem_filter.mp he₂).2 (fun h ↦ hne (Sym2.map.injective emb.injective h)))
          exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
            hdisj (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩) (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
      have hM_rem_img : M_rem.map emb.toEmbedding.sym2Map =
          M.erase s(.inl (), .inr ((), x)) := by
        ext e
        simp only [M_rem, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨e', he', rfl⟩
          refine ⟨fun heq ↦ ?_, he'⟩
          induction e' using Sym2.ind with | _ a b =>
          have hmem_in : (Sum.inl () : Unit ⊕ Unit × (Fin 6 ⊕ Unit)) ∈
              emb.toEmbedding.sym2Map s(a, b) := heq ▸ Sym2.mem_mk_left _ _
          change (Sum.inl () : Unit ⊕ Unit × (Fin 6 ⊕ Unit)) ∈
              Sym2.map emb.toEmbedding s(a, b) at hmem_in
          rcases Sym2.mem_map.mp hmem_in with ⟨w, _, hw⟩
          cases hw
        · rintro ⟨hne, heM⟩
          have heE : e ∈ G.edgeSet := hM.1.1 heM
          induction e using Sym2.ind with | _ a b =>
          rcases a with ⟨⟩ | ⟨⟨⟩, wa⟩ <;> rcases b with ⟨⟩ | ⟨⟨⟩, wb⟩
          · exfalso; simp [G] at heE
          · exfalso
            exact hne (hM.1.eq_of_mem heM hy_mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
          · exfalso
            exact hne (hM.1.eq_of_mem heM hy_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _))
          · exact ⟨s(wa, wb), heM, rfl⟩
      have hcM := ((isPerfectMatchingSet_iff_card G M).mp hM).2
      have hcard_erase : (M.erase s(.inl (), .inr ((), x))).card + 1 = M.card :=
        Finset.card_erase_add_one hy_mem
      have hcard_rem : 2 * M_rem.card + 1 = Fintype.card (Fin 6 ⊕ Unit) := by
        have hm : M_rem.card = (M.erase s(.inl (), .inr ((), x))).card := by
          rw [← hM_rem_img, Finset.card_map]
        have hcV : Fintype.card (Unit ⊕ Unit × (Fin 6 ⊕ Unit)) =
            Fintype.card (Fin 6 ⊕ Unit) + 1 := by simp
        omega
      have hAP_rem : IsAlmostPerfectMatchingSet X M_rem :=
        (isAlmostPerfectMatchingSet_iff_card X M_rem).mpr ⟨hM_rem_match, hcard_rem⟩
      have hMeq : M_rem = M_X := hM_X_uniq M_rem hAP_rem
      have hx_unsat : ¬ IsSaturatedBy M_rem x := by
        rintro ⟨e', he', hxe'⟩
        have heM : emb.toEmbedding.sym2Map e' ∈ M := (Finset.mem_filter.mp he').2
        have heq := hM.1.eq_of_mem heM hy_mem (Sym2.mem_map.mpr ⟨x, hxe', rfl⟩)
          (Sym2.mem_mk_right _ _)
        have hmem_in : (Sum.inl () : Unit ⊕ Unit × (Fin 6 ⊕ Unit)) ∈
            emb.toEmbedding.sym2Map e' := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_map.mp hmem_in with ⟨w, _, hw⟩
        cases hw
      have hxu : x = u := ((isAlmostPerfectMatchingSet_iff X M_X).mp hM_X).2.unique
        (hMeq ▸ hx_unsat) hu_unsat
      subst hxu
      have hM_eq : M = insert e₀ (M.erase e₀) := (Finset.insert_erase hy_mem).symm
      rw [hM_eq, ← hM_rem_img, hMeq]
  refine ⟨huniq, hAP_X, fun hKE ↦ ?_⟩
  exact not_isKonigEgervary_twoTriBridge
    ((isKonigEgervary_sum_iff twoTriBridge (⊤ : SimpleGraph Unit)).mp hKE).1

/-- For a nonempty finite base graph `H` and `n ≥ 1`, the clique corona `H ∘ K_n` is
König–Egerváry with a perfect matching iff `n = 1`. -/
theorem isKonigEgervary_and_hasPerfectMatching_corona_top_iff [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (n : ℕ) (hn : 0 < n) :
    (IsKonigEgervary (H.corona (⊤ : SimpleGraph (Fin n))) ∧
        HasPerfectMatching (H.corona (⊤ : SimpleGraph (Fin n)))) ↔
      n = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isKonigEgervary_and_hasPerfectMatching_corona_iff, isKonigEgervary_top_fin_iff_of_pos hn,
    hasAlmostPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]
  omega

end MatchingsInKonigCoronas

/-! ### 3. Examples and Figure 3

The picture environment for Figure 3 (`main.tex` lines 496–526)
places the 12 vertices of `G_1` at bottom row `0=(2,0), 1=(3,0), 2=(4,0), 3=(5,0)`, middle row
`4=(3,1), 5=(4,1), 6=(5,1)`, top row `7=(2,2), 8=(3,2), 9=(4,2), 10=(5,2), 11=(6,2)`, and places
the 13 vertices of `G_2` at bottom row `0=(8,0), 1=(9,0), 2=(10,0), 3=(11,0), 4=(12,0)`, middle row
`5=(9,1), 6=(10,1), 7=(11,1)`, top row `8=(8,2), 9=(9,2), 10=(10,2), 11=(11,2), 12=(12,2)`. -/

section Examples

/-- The 14-vertex clique corona `fig2G` is not König–Egerváry. -/
theorem not_isKonigEgervary_fig2G : ¬ IsKonigEgervary fig2G := by
  rw [isKonigEgervary_iff]
  have hlt := indepNum_add_maxMatchingSize_fig2G_lt
  omega

private lemma maxMatchingSize_cycleGraph_four : (cycleGraph 4).maxMatchingSize = 2 := by
  refine le_antisymm ?_ ?_
  · have h := (cycleGraph 4).two_mul_maxMatchingSize_le_card; simp at h; omega
  let M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hM : (cycleGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> decide
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [Set.disjoint_left]; intro x hx₁ hx₂
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h
      · rw [Set.disjoint_left]; intro x hx₁ hx₂
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h
      · exact absurd rfl hne
  simpa [M] using hM.card_le_maxMatchingSize

/-- Fiber graph of `{C_4, K_1}` over `Fin 2`. -/
def fiberC4K1 : ∀ i : Fin 2, SimpleGraph (Fin (if i = 0 then 4 else 1))
  | 0 => cycleGraph 4
  | 1 => ⊤

/-- `P_2 ∘ {C_4, K_1}` is not König–Egerváry (since `C_4` has a perfect matching). -/
theorem not_isKonigEgervary_P2_C4 : ¬ IsKonigEgervary (familyCorona (pathGraph 2) fiberC4K1) := by
  have hne : ∀ i : Fin 2, Nonempty (Fin (if i = 0 then 4 else 1)) :=
    fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isKonigEgervary_familyCorona_iff]
  intro h
  have hp : HasPerfectMatching (fiberC4K1 0) := by
    rw [hasPerfectMatching_iff_maxMatchingSize]
    change 2 * (cycleGraph 4).maxMatchingSize = Fintype.card (Fin 4)
    rw [maxMatchingSize_cycleGraph_four, Fintype.card_fin]
  exact (h 0).2 hp

/-- `P_3 ∘ {K_3, K_1, K_1}` is not König–Egerváry (since `K_3` is not König–Egerváry). -/
theorem not_isKonigEgervary_P3_K3_K1_K1 :
    ¬ IsKonigEgervary (familyCorona (pathGraph 3)
      (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (if i = 0 then 3 else 1))))) := by
  have hne : ∀ i : Fin 3, Nonempty (Fin (if i = 0 then 3 else 1)) :=
    fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isKonigEgervary_familyCorona_iff]
  intro h
  have h0 : IsKonigEgervary (⊤ : SimpleGraph (Fin 3)) := (h 0).1
  rw [isKonigEgervary_top_fin_iff_of_pos (by decide)] at h0
  omega

/-- Disjoint union `p K_2` of `p` copies of `K_2` on `Fin p × Fin 2`. -/
def disjointK2 (p : ℕ) : SimpleGraph (Fin p × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Decidability of adjacency in `disjointK2 p`. -/
instance instDecidableRelDisjointK2Adj (p : ℕ) : DecidableRel (disjointK2 p).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u.1 = v.1 ∧ u.2 ≠ v.2)

/-- Independence number of `p` disjoint edges: `α(p K_2) = p`. -/
theorem indepNum_disjointK2 (p : ℕ) : (disjointK2 p).indepNum = p := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (disjointK2 p).maximumIndepSet_exists
    rw [← (disjointK2 p).maximumIndepSet_card_eq_indepNum S hS]
    have hinj : Set.InjOn Prod.fst (S : Set (Fin p × Fin 2)) := by
      intro x hx y hy heq
      by_contra hne
      exact hS.isIndepSet hx hy hne ⟨heq, fun h2 ↦ hne (Prod.ext heq h2)⟩
    calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := Finset.card_fin p
  · let S : Finset (Fin p × Fin 2) := Finset.univ.image fun i : Fin p ↦ (i, 0)
    have hS : (disjointK2 p).IsIndepSet (S : Set (Fin p × Fin 2)) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      exact hadj.2 rfl
    have hcard : S.card = p := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1), Finset.card_fin]
    have hle := hS.card_le_indepNum
    omega

/-- Maximum matching size of `p` disjoint edges: `μ(p K_2) = p`. -/
theorem maxMatchingSize_disjointK2 (p : ℕ) : (disjointK2 p).maxMatchingSize = p := by
  classical
  refine le_antisymm ?_ ?_
  · have h := (disjointK2 p).two_mul_maxMatchingSize_le_card
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    omega
  · let g : Fin p → Sym2 (Fin p × Fin 2) := fun i ↦ s((i, 0), (i, 1))
    have hg : Function.Injective g := fun i j hij ↦ by
      simp only [g, Sym2.eq_iff, Prod.ext_iff] at hij
      rcases hij with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.1
    let M : Finset (Sym2 (Fin p × Fin 2)) := Finset.univ.map ⟨g, hg⟩
    have hM : (disjointK2 p).IsMatchingSet (M : Set (Sym2 (Fin p × Fin 2))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
      · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨i, _, rfl⟩
        exact ⟨rfl, Fin.zero_ne_one⟩
      · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨j, _, rfl⟩
        simp only [g, SetLike.mem_coe] at hz₁ hz₂
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h <;>
          exact hne (congrArg g (congrArg Prod.fst h))
    have hc : M.card = p := by simp [M]
    have hle := hM.card_le_maxMatchingSize
    omega

/-- Every disjoint union `p K_2` of `p` edges is König–Egerváry. -/
theorem isKonigEgervary_disjointK2 (p : ℕ) : IsKonigEgervary (disjointK2 p) := by
  rw [isKonigEgervary_iff, indepNum_disjointK2, maxMatchingSize_disjointK2, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `q ≥ 1` and `p ≥ 0`, the corona `K_1 ∘ (q K_1 ∪ p K_2)` is König–Egerváry. -/
theorem isKonigEgervary_K1_qK1_pK2 (q p : ℕ) (hq : 1 ≤ q) :
    IsKonigEgervary ((⊤ : SimpleGraph Unit).corona
      ((⊥ : SimpleGraph (Fin q)) ⊕g disjointK2 p)) := by
  have hne : Nonempty (Fin q ⊕ Fin p × Fin 2) := ⟨Sum.inl ⟨0, hq⟩⟩
  rw [isKonigEgervary_corona_iff]
  refine ⟨(isKonigEgervary_sum_iff _ _).mpr ⟨isKonigEgervary_bot, isKonigEgervary_disjointK2 p⟩,
    ?_⟩
  rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_sum, maxMatchingSize_disjointK2,
    maxMatchingSize_bot, zero_add, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `p ≥ 1`, the corona `K_1 ∘ p K_2` is `1`-König–Egerváry (not König–Egerváry). -/
theorem isOneKonigEgervary_K1_pK2 (p : ℕ) (hp : 1 ≤ p) :
    IsOneKonigEgervary ((⊤ : SimpleGraph Unit).corona (disjointK2 p)) ∧
      ¬ IsKonigEgervary ((⊤ : SimpleGraph Unit).corona (disjointK2 p)) := by
  have hne : Nonempty (Fin p × Fin 2) := ⟨(⟨0, hp⟩, 0)⟩
  have hnot : ¬ IsKonigEgervary ((⊤ : SimpleGraph Unit).corona (disjointK2 p)) := by
    rw [isKonigEgervary_corona_iff]
    intro ⟨_, hnp⟩
    apply hnp
    rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_disjointK2, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨?_, hnot⟩
  have iso := familyCoronaConstIso (⊤ : SimpleGraph Unit) (disjointK2 p)
  rw [← Iso.isOneKonigEgervary_iff iso, isOneKonigEgervary_iff]
  have hind : (familyCorona (⊤ : SimpleGraph Unit) (fun _ : Unit ↦ disjointK2 p)).indepNum = p := by
    rw [indepNum_familyCorona, Finset.sum_const, Finset.card_univ, Fintype.card_unique, smul_eq_mul,
      one_mul, indepNum_disjointK2]
  have hmu : (familyCorona (⊤ : SimpleGraph Unit) (fun _ : Unit ↦ disjointK2 p)).maxMatchingSize =
      p := by
    rw [maxMatchingSize_familyCorona]
    have hbase : ((⊤ : SimpleGraph Unit).induce
        (coronaPerfectSet (fun _ : Unit ↦ disjointK2 p))).maxMatchingSize = 0 := by
      have hle := ((⊤ : SimpleGraph Unit).induce
        (coronaPerfectSet (fun _ : Unit ↦ disjointK2 p))).two_mul_maxMatchingSize_le_card
      have hcard : Fintype.card ↑(coronaPerfectSet (fun _ : Unit ↦ disjointK2 p)) ≤ 1 := by
        simpa using Fintype.card_subtype_le
          (p := fun v : Unit ↦ v ∈ coronaPerfectSet (fun _ : Unit ↦ disjointK2 p))
      omega
    have hcone : (coneGraph (disjointK2 p)).maxMatchingSize = p := by
      rw [maxMatchingSize_coneGraph_eq_of_two_mul_eq
          (by simp [maxMatchingSize_disjointK2]; omega),
        maxMatchingSize_disjointK2]
    rw [hbase, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_unique, smul_eq_mul,
      one_mul, hcone]
  rw [hind, hmu, card_familyCorona_verts, Fintype.card_unique, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, smul_eq_mul, one_mul, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- The 12-vertex corona graph `fig3G1` on `Fin 12` (`P_3` base on `{4, 5, 6}` with attached
fibers `{0, 1, 7, 8}`, `{2, 3, 9}`, and `{10, 11}`). -/
def fig3G1 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromEdgeSet
    {s(0, 4), s(1, 4), s(2, 3), s(2, 5), s(3, 5), s(4, 5), s(4, 7), s(4, 8), s(5, 6), s(5, 9),
     s(6, 10), s(6, 11), s(7, 8), s(10, 11)}

/-- Decidability of adjacency in `fig3G1`. -/
instance instDecidableRelFig3G1Adj : DecidableRel fig3G1.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ s(u, v) ∈ ({s(0, 4), s(1, 4), s(2, 3), s(2, 5), s(3, 5), s(4, 5),
      s(4, 7), s(4, 8), s(5, 6), s(5, 9), s(6, 10), s(6, 11), s(7, 8), s(10, 11)} :
      Finset (Sym2 (Fin 12))))
    (by simp [fig3G1, SimpleGraph.fromEdgeSet_adj, and_comm])

/-- The 13-vertex corona graph `fig3G2` on `Fin 13` (`P_3` base on `{5, 6, 7}` with attached
fibers `{0, 8, 9}`, `{1, 2, 10}`, and `{3, 4, 11, 12}`). -/
def fig3G2 : SimpleGraph (Fin 13) :=
  SimpleGraph.fromEdgeSet
    {s(0, 5), s(1, 2), s(1, 6), s(2, 6), s(3, 4), s(3, 7), s(4, 7), s(5, 6), s(5, 8), s(5, 9),
     s(6, 7), s(6, 10), s(7, 11), s(7, 12), s(8, 9)}

/-- Decidability of adjacency in `fig3G2`. -/
instance instDecidableRelFig3G2Adj : DecidableRel fig3G2.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ s(u, v) ∈ ({s(0, 5), s(1, 2), s(1, 6), s(2, 6), s(3, 4), s(3, 7),
      s(4, 7), s(5, 6), s(5, 8), s(5, 9), s(6, 7), s(6, 10), s(7, 11), s(7, 12), s(8, 9)} :
      Finset (Sym2 (Fin 13))))
    (by simp [fig3G2, SimpleGraph.fromEdgeSet_adj, and_comm])

private lemma fig3G1_indepNum_eq : fig3G1.indepNum = 6 := by
  have hind_ge : 6 ≤ fig3G1.indepNum := by
    let S : Finset (Fin 12) := {0, 1, 2, 6, 7, 9}
    have hS : fig3G1.IsIndepSet (S : Set (Fin 12)) := by
      intro a ha b hb hab hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    exact (by decide : S.card = 6) ▸ hS.card_le_indepNum
  have hind_le : fig3G1.indepNum ≤ 6 := by
    obtain ⟨S, hS⟩ := fig3G1.maximumIndepSet_exists
    rw [← fig3G1.maximumIndepSet_card_eq_indepNum S hS]
    let A : Finset (Fin 12) := {4, 7, 8}; let B : Finset (Fin 12) := {2, 3, 5}
    let C : Finset (Fin 12) := {6, 10, 11}; let D : Finset (Fin 12) := {0, 1, 9}
    have hA : (S ∩ A).card ≤ 1 := by
      rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
        first | exact hxy rfl | exact hS.isIndepSet hx.1 hy.1 (by decide) (by decide)
    have hB : (S ∩ B).card ≤ 1 := by
      rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
      simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
        first | exact hxy rfl | exact hS.isIndepSet hx.1 hy.1 (by decide) (by decide)
    have hC : (S ∩ C).card ≤ 1 := by
      rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
      simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
        first | exact hxy rfl | exact hS.isIndepSet hx.1 hy.1 (by decide) (by decide)
    have hD : (S ∩ D).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hpart : S = (S ∩ A) ∪ (S ∩ B) ∪ (S ∩ C) ∪ (S ∩ D) := by
      ext x; fin_cases x <;> simp [A, B, C, D]
    calc S.card = ((S ∩ A) ∪ (S ∩ B) ∪ (S ∩ C) ∪ (S ∩ D)).card := by rw [← hpart]
      _ ≤ ((S ∩ A) ∪ (S ∩ B) ∪ (S ∩ C)).card + (S ∩ D).card := Finset.card_union_le _ _
      _ ≤ ((S ∩ A) ∪ (S ∩ B)).card + (S ∩ C).card + (S ∩ D).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (S ∩ A).card + (S ∩ B).card + (S ∩ C).card + (S ∩ D).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 1 + 1 + 1 + 3 := by omega
  omega

private lemma fig3G1_matching_card_le_of_mem {M : Finset (Sym2 (Fin 12))}
    (hM : fig3G1.IsMatchingSet (M : Set (Sym2 (Fin 12)))) (h45 : s((4 : Fin 12), 5) ∈ M) :
    M.card ≤ 5 := by
  let M' := M.erase s(4, 5)
  let pA' : Sym2 (Fin 12) → Prop := fun e ↦ ∀ v ∈ e, v ∈ ({7, 8} : Finset (Fin 12))
  let pB' : Sym2 (Fin 12) → Prop := fun e ↦ ∀ v ∈ e, v ∈ ({2, 3, 6, 10, 11} : Finset (Fin 12))
  let MA' := M'.filter pA'; let MB' := M'.filter pB'
  have hsub : M' ⊆ MA' ∪ MB' := by
    intro e heM'
    have heM : e ∈ M := (Finset.mem_erase.mp heM').2
    have hne45 : e ≠ s(4, 5) := (Finset.mem_erase.mp heM').1
    have h4not : (4 : Fin 12) ∉ e := fun h4 ↦ hne45
      (hM.eq_of_mem heM h45 h4 (Sym2.mem_mk_left _ _))
    have h5not : (5 : Fin 12) ∉ e := fun h5 ↦ hne45
      (hM.eq_of_mem heM h45 h5 (Sym2.mem_mk_right _ _))
    have heE : e ∈ fig3G1.edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    simp only [fig3G1, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at heE
    have hmA : ∀ {x y : Fin 12}, x ∈ ({7, 8} : Finset (Fin 12)) →
        y ∈ ({7, 8} : Finset (Fin 12)) → s(a, b) = s(x, y) → s(a, b) ∈ MA' :=
      fun hx hy h ↦ Finset.mem_filter.mpr ⟨heM', fun v hv ↦ by
        rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    have hmB : ∀ {x y : Fin 12}, x ∈ ({2, 3, 6, 10, 11} : Finset (Fin 12)) →
        y ∈ ({2, 3, 6, 10, 11} : Finset (Fin 12)) → s(a, b) = s(x, y) → s(a, b) ∈ MB' :=
      fun hx hy h ↦ Finset.mem_filter.mpr ⟨heM', fun v hv ↦ by
        rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    rcases heE.1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (by rw [h]; simp : (4 : Fin 12) ∈ s(a, b)) h4not
    · exact absurd (by rw [h]; simp : (4 : Fin 12) ∈ s(a, b)) h4not
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact absurd (by rw [h]; simp : (5 : Fin 12) ∈ s(a, b)) h5not
    · exact absurd (by rw [h]; simp : (5 : Fin 12) ∈ s(a, b)) h5not
    · exact absurd (by rw [h]; simp : (4 : Fin 12) ∈ s(a, b)) h4not
    · exact absurd (by rw [h]; simp : (4 : Fin 12) ∈ s(a, b)) h4not
    · exact absurd (by rw [h]; simp : (4 : Fin 12) ∈ s(a, b)) h4not
    · exact absurd (by rw [h]; simp : (5 : Fin 12) ∈ s(a, b)) h5not
    · exact absurd (by rw [h]; simp : (5 : Fin 12) ∈ s(a, b)) h5not
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
  have hM' : fig3G1.IsMatchingSet (M' : Set (Sym2 (Fin 12))) :=
    hM.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hMA' : 2 * MA'.card ≤ ({7, 8} : Finset (Fin 12)).card :=
    card_le_of_matching_vert_subset hM' (Finset.filter_subset pA' M')
      (fun e he ↦ (Finset.mem_filter.mp he).2)
  have hMB' : 2 * MB'.card ≤ ({2, 3, 6, 10, 11} : Finset (Fin 12)).card :=
    card_le_of_matching_vert_subset hM' (Finset.filter_subset pB' M')
      (fun e he ↦ (Finset.mem_filter.mp he).2)
  have hcA' : ({7, 8} : Finset (Fin 12)).card = 2 := by decide
  have hcB' : ({2, 3, 6, 10, 11} : Finset (Fin 12)).card = 5 := by decide
  have hM'c : M'.card + 1 = M.card := Finset.card_erase_add_one h45
  have hle' : M'.card ≤ (MA' ∪ MB').card := Finset.card_le_card hsub
  have hun' : (MA' ∪ MB').card ≤ MA'.card + MB'.card := Finset.card_union_le _ _
  omega

private lemma fig3G1_matching_card_le_of_notMem {M : Finset (Sym2 (Fin 12))}
    (hM : fig3G1.IsMatchingSet (M : Set (Sym2 (Fin 12)))) (h45 : s((4 : Fin 12), 5) ∉ M) :
    M.card ≤ 5 := by
  let A : Finset (Fin 12) := {0, 1, 4, 7, 8}; let B : Finset (Fin 12) := {2, 3, 5, 6, 9, 10, 11}
  let pA : Sym2 (Fin 12) → Prop := fun e ↦ ∀ v ∈ e, v ∈ A
  let pB : Sym2 (Fin 12) → Prop := fun e ↦ ∀ v ∈ e, v ∈ B
  let MA := M.filter pA; let MB := M.filter pB
  have hsub : M ⊆ MA ∪ MB := by
    intro e heM
    have heE : e ∈ fig3G1.edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    simp only [fig3G1, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at heE
    have hmA : ∀ {x y : Fin 12}, x ∈ A → y ∈ A → s(a, b) = s(x, y) → s(a, b) ∈ MA :=
      fun hx hy h ↦ Finset.mem_filter.mpr ⟨heM, fun v hv ↦ by
        rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    have hmB : ∀ {x y : Fin 12}, x ∈ B → y ∈ B → s(a, b) = s(x, y) → s(a, b) ∈ MB :=
      fun hx hy h ↦ Finset.mem_filter.mpr ⟨heM, fun v hv ↦ by
        rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    rcases heE.1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact absurd (h ▸ heM) h45
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
    · exact Finset.mem_union_left _ (hmA (by decide) (by decide) h)
    · exact Finset.mem_union_right _ (hmB (by decide) (by decide) h)
  have hMA : 2 * MA.card ≤ A.card := card_le_of_matching_vert_subset hM
    (Finset.filter_subset pA M) (fun e he ↦ (Finset.mem_filter.mp he).2)
  have hMB : 2 * MB.card ≤ B.card := card_le_of_matching_vert_subset hM
    (Finset.filter_subset pB M) (fun e he ↦ (Finset.mem_filter.mp he).2)
  have hcA : A.card = 5 := by decide
  have hcB : B.card = 7 := by decide
  have hle' : M.card ≤ (MA ∪ MB).card := Finset.card_le_card hsub
  have hun' : (MA ∪ MB).card ≤ MA.card + MB.card := Finset.card_union_le _ _
  omega

private lemma fig3G1_maxMatchingSize_eq : fig3G1.maxMatchingSize = 5 := by
  have hmu_ge : 5 ≤ fig3G1.maxMatchingSize := by
    let es : List (Fin 12 × Fin 12) := [(0, 4), (7, 8), (2, 3), (5, 9), (6, 10)]
    have hM := isMatchingSet_of_disjoint_list fig3G1 es (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      simp at hp) (by decide)
    have hc : (es.map fun p ↦ s(p.1, p.2)).toFinset.card = 5 := by decide
    exact hc ▸ hM.card_le_maxMatchingSize
  have hmu_le : fig3G1.maxMatchingSize ≤ 5 := by
    obtain ⟨M, hM, hMc⟩ := fig3G1.exists_isMatchingSet_card_eq_maxMatchingSize
    rw [← hMc]
    by_cases h45 : s((4 : Fin 12), 5) ∈ M
    · exact fig3G1_matching_card_le_of_mem hM h45
    · exact fig3G1_matching_card_le_of_notMem hM h45
  omega

/-- The 12-vertex graph `fig3G1` is `1`-König–Egerváry (`α = 6`, `μ = 5`, `n = 12`). -/
theorem isOneKonigEgervary_fig3G1 : IsOneKonigEgervary fig3G1 := by
  rw [isOneKonigEgervary_iff, fig3G1_indepNum_eq, fig3G1_maxMatchingSize_eq, Fintype.card_fin]

/-- The 13-vertex graph `fig3G2` is König–Egerváry (`α = 7`, `μ = 6`, `n = 13`). -/
theorem isKonigEgervary_fig3G2 : IsKonigEgervary fig3G2 := by
  have hind : 7 ≤ fig3G2.indepNum := by
    let S : Finset (Fin 13) := {0, 1, 3, 8, 10, 11, 12}
    have hS : fig3G2.IsIndepSet (S : Set (Fin 13)) := by
      intro a ha b hb hab hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    exact (by decide : S.card = 7) ▸ hS.card_le_indepNum
  have hmu : 6 ≤ fig3G2.maxMatchingSize := by
    let es : List (Fin 13 × Fin 13) :=
      [(0, 5), (1, 2), (8, 9), (6, 10), (7, 11), (3, 4)]
    have hM := isMatchingSet_of_disjoint_list fig3G2 es (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      rcases List.mem_cons.mp hp with rfl | hp; · decide
      simp at hp) (by decide)
    have hc : (es.map fun p ↦ s(p.1, p.2)).toFinset.card = 6 := by decide
    exact hc ▸ hM.card_le_maxMatchingSize
  have hle := indepNum_add_maxMatchingSize_le_card fig3G2
  rw [isKonigEgervary_iff, Fintype.card_fin] at *; omega

end Examples

end Papers.arxiv_2411_12863
