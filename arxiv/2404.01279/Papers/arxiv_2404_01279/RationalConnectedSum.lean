module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ellison, "Lower bounds and
   integrality gaps in simplicial decomposition", arXiv:2404.01279,
   https://arxiv.org/abs/2404.01279v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01279.RationalAdditivity

/-!
# Additivity of Rational Decomposition Volume $V_\mathbb{Q}$ under Connected Sum

Formalization of the `d`-simplex connected sum construction and Theorem 2 (due to Peter Doyle)
from Section 6 of Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Connected sum along a `d`-facet (`AdmissibleComplex.connectedSum`)**: given two admissible
   `d`-complexes with facets `F` and `F'` identified via `φ : F.1.1 ≃ F'.1.1` with cancelling
   induced orientations (`exists_connectedSum_equiv`), form `K # K'` on `ConnectedSumVertex V F'`.
2. **Additivity of `V_ℚ` (`volQ_connectedSum`, Theorem 2)**:
   `V_ℚ(K # K') = V_ℚ(K) + V_ℚ(K')`, proved by centering optimal dual fluxes of `K` and `K'`
   at two distinct vertices `v₀ ≠ v₁` of the glued facet (`exists_optimal_flux_centered`) so
   that every `(d - 1)`-ridge of the glued facet contains at least one of `v₀, v₁`.

## Main declarations

- `ConnectedSumVertex`, `csInl`, `csInr`, `csInr_apply_mem`, `csInr_apply_notMem`,
  `csInr_map_facet`, `exists_connectedSum_equiv`.
- `AdmissibleComplex.connectedSum`, `AdmissibleComplex.connectedSum_chain_eq`.
- `volQ_connectedSum` (Theorem 2).

## Source correspondence

- Section 6 (`main.tex`, lines 253–299):
  `AdmissibleComplex.connectedSum` and `volQ_connectedSum` (Theorem `thm: connected sum`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

section ConnectedSum

/-- Vertex type for the connected sum of complexes on `V` and `V'` along a `d`-facet `F'` of the
second complex (identifying vertices of `F'` with those of a `d`-facet `F` of the first). -/
abbrev ConnectedSumVertex (V : Type*) {V' : Type*} {d : ℕ} (F' : SimplexCell V' d) :=
  V ⊕ₗ { y : V' // y ∉ F'.1.1 }

/-- Canonical order-preserving vertex embedding `V ↪o ConnectedSumVertex V F'`. -/
def csInl {V V' : Type*} [LinearOrder V] [LinearOrder V'] {d : ℕ} (F' : SimplexCell V' d) :
    V ↪o ConnectedSumVertex V F' :=
  lexInl V { y : V' // y ∉ F'.1.1 }

@[simp]
theorem csInl_apply {V V' : Type*} [LinearOrder V] [LinearOrder V'] {d : ℕ}
    (F' : SimplexCell V' d) (x : V) :
    csInl F' x = toLex (Sum.inl x) := rfl

/-- Canonical injective vertex embedding `V' ↪ ConnectedSumVertex V F'` gluing `F'` onto `F`
along the bijection `φ : F.1.1 ≃ F'.1.1`. -/
noncomputable def csInr {V V' : Type*} {d : ℕ}
    (F : SimplexCell V d) (F' : SimplexCell V' d) (φ : F.1.1 ≃ F'.1.1) :
    V' ↪ ConnectedSumVertex V F' where
  toFun y :=
    by
      classical
      exact if hy : y ∈ F'.1.1 then toLex (Sum.inl (φ.symm ⟨y, hy⟩).1)
        else toLex (Sum.inr ⟨y, hy⟩)
  inj' y₁ y₂ h := by
    classical
    dsimp at h
    split_ifs at h with h1 h2 h2
    · have hsub : φ.symm ⟨y₁, h1⟩ = φ.symm ⟨y₂, h2⟩ :=
        Subtype.ext (Sum.inl.inj (toLex.injective h))
      exact congrArg Subtype.val (φ.symm.injective hsub)
    · cases toLex.injective h
    · cases toLex.injective h
    · exact congrArg Subtype.val (Sum.inr.inj (toLex.injective h))

theorem csInr_apply_mem {V V' : Type*} {d : ℕ}
    (F : SimplexCell V d) (F' : SimplexCell V' d) (φ : F.1.1 ≃ F'.1.1)
    {y : V'} (hy : y ∈ F'.1.1) :
    csInr F F' φ y = toLex (Sum.inl (φ.symm ⟨y, hy⟩).1) := by
  classical
  change (if h : y ∈ F'.1.1 then _ else _) = _
  split_ifs
  rfl

theorem csInr_apply_notMem {V V' : Type*} {d : ℕ}
    (F : SimplexCell V d) (F' : SimplexCell V' d) (φ : F.1.1 ≃ F'.1.1)
    {y : V'} (hy : y ∉ F'.1.1) :
    csInr F F' φ y = toLex (Sum.inr ⟨y, hy⟩) := by
  classical
  change (if h : y ∈ F'.1.1 then _ else _) = _
  split_ifs
  rfl

theorem csInr_map_facet {V V' : Type*} [LinearOrder V] [LinearOrder V'] {d : ℕ}
    (F : SimplexCell V d) (F' : SimplexCell V' d) (φ : F.1.1 ≃ F'.1.1) :
    F'.mapEmb (csInr F F' φ) = F.mapEmb (csInl F').toEmbedding := by
  ext1; ext1
  ext w
  simp only [SimplexCell.mapEmb_val, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [csInr_apply_mem F F' φ hy]
    exact ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2, ?_⟩
    rw [csInr_apply_mem F F' φ (φ ⟨x, hx⟩).2]
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    rfl

/-- For any admissible `d`-complexes `K, K'` and any facets `F ∈ K.complex` and `F' ∈ K'.complex`,
there exists a vertex bijection `φ : F.1.1 ≃ F'.1.1` along which the induced orientations of `F`
and `F'` cancel in `ConnectedSumVertex V F'`. -/
theorem exists_connectedSum_equiv
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex) :
    ∃ φ : F.1.1 ≃ F'.1.1,
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  let eF : Fin (n + 2) ≃o F.1.1 := F.1.1.orderIsoOfFin F.2
  let eF' : Fin (n + 2) ≃o F'.1.1 := F'.1.1.orderIsoOfFin F'.2
  let φ₀ : F.1.1 ≃ F'.1.1 := eF.symm.toEquiv.trans eF'.toEquiv
  let φ₁ : F.1.1 ≃ F'.1.1 :=
    eF.symm.toEquiv.trans ((Equiv.swap (0 : Fin (n + 2)) 1).trans eF'.toEquiv)
  have hsign₀ : embSign (csInr F F' φ₀) F' = 1 := by
    rw [embSign_def]
    have hcomp : csInr F F' φ₀ ∘ F'.1.1.orderEmbOfFin F'.2 =
        csInl F' ∘ F.1.1.orderEmbOfFin F.2 := by
      ext i
      have hy : F'.1.1.orderEmbOfFin F'.2 i ∈ F'.1.1 := Finset.orderEmbOfFin_mem F'.1.1 F'.2 i
      rw [Function.comp_apply, Function.comp_apply, csInr_apply_mem F F' φ₀ hy, csInl_apply]
      have hsub : φ₀.symm ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩ =
          ⟨F.1.1.orderEmbOfFin F.2 i, Finset.orderEmbOfFin_mem F.1.1 F.2 i⟩ := by
        dsimp [φ₀, eF, eF']
        change (F.1.1.orderIsoOfFin F.2) ((F'.1.1.orderIsoOfFin F'.2).symm
          ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩) = _
        have h1 : (F'.1.1.orderIsoOfFin F'.2).symm ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩ = i :=
          (F'.1.1.orderIsoOfFin F'.2).symm_apply_eq.mpr rfl
        rw [h1]
        rfl
      rw [congrArg Subtype.val hsub]
    rw [hcomp]
    have hmono : Monotone (csInl F' ∘ F.1.1.orderEmbOfFin F.2) :=
      (csInl F').monotone.comp (F.1.1.orderEmbOfFin F.2).monotone
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl, Units.val_one]
  have hsign₁ : embSign (csInr F F' φ₁) F' = -1 := by
    rw [embSign_def]
    have hcomp : csInr F F' φ₁ ∘ F'.1.1.orderEmbOfFin F'.2 =
        (csInl F' ∘ F.1.1.orderEmbOfFin F.2) ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
      ext i
      have hy : F'.1.1.orderEmbOfFin F'.2 i ∈ F'.1.1 := Finset.orderEmbOfFin_mem F'.1.1 F'.2 i
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
        csInr_apply_mem F F' φ₁ hy, csInl_apply]
      have hsub : φ₁.symm ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩ =
          ⟨F.1.1.orderEmbOfFin F.2 (Equiv.swap 0 1 i),
            Finset.orderEmbOfFin_mem F.1.1 F.2 _⟩ := by
        dsimp [φ₁, eF, eF']
        change (F.1.1.orderIsoOfFin F.2) ((Equiv.swap 0 1).symm
          ((F'.1.1.orderIsoOfFin F'.2).symm ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩)) = _
        have h1 : (F'.1.1.orderIsoOfFin F'.2).symm ⟨F'.1.1.orderEmbOfFin F'.2 i, hy⟩ = i :=
          (F'.1.1.orderIsoOfFin F'.2).symm_apply_eq.mpr rfl
        rw [h1, Equiv.symm_swap]
        rfl
      rw [congrArg Subtype.val hsub]
    rw [hcomp]
    let g := csInl F' ∘ F.1.1.orderEmbOfFin F.2
    have hstrict : StrictMono g :=
      (csInl F').strictMono.comp (F.1.1.orderEmbOfFin F.2).strictMono
    have hsort : Tuple.sort (g ∘ Equiv.swap 0 1) = Equiv.swap 0 1 := by
      have h1 : StrictMono ((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1) := by
        have hid : (g ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = g := by ext j; simp
        rw [hid]; exact hstrict
      have hinj : Function.Injective (g ∘ Equiv.swap 0 1) :=
        hstrict.injective.comp (Equiv.swap 0 1).injective
      have h2 : StrictMono ((g ∘ Equiv.swap 0 1) ∘ Tuple.sort (g ∘ Equiv.swap 0 1)) :=
        (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp (Tuple.sort _).injective)
      have hord : OrderEmbedding.ofStrictMono _ h2 = OrderEmbedding.ofStrictMono _ h1 :=
        (Finset.orderEmbOfFin_unique' (s := Finset.univ.image (g ∘ Equiv.swap 0 1))
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
          (fun k ↦ Finset.mem_image.mpr ⟨Tuple.sort _ k, Finset.mem_univ _, rfl⟩)).trans
          (Finset.orderEmbOfFin_unique' _
            (fun k ↦ Finset.mem_image.mpr ⟨Equiv.swap 0 1 k, Finset.mem_univ _, rfl⟩)).symm
      ext j
      exact congrArg Fin.val (hinj (DFunLike.congr_fun hord j))
    have h01_ne : (0 : Fin (n + 2)) ≠ 1 := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    rw [hsort, Equiv.Perm.sign_swap h01_ne, Units.val_neg, Units.val_one]
  rcases K.coeff_facet F hF with hKF | hKF <;> rcases K'.coeff_facet F' hF' with hK'F' | hK'F'
  · refine ⟨φ₁, ?_⟩
    rw [pushChain_orderEmbedding_single, pushChain_single, csInr_map_facet F F' φ₁,
      hKF, hK'F', hsign₁]
    ext c; simp
  · refine ⟨φ₀, ?_⟩
    rw [pushChain_orderEmbedding_single, pushChain_single, csInr_map_facet F F' φ₀,
      hKF, hK'F', hsign₀]
    ext c; simp
  · refine ⟨φ₀, ?_⟩
    rw [pushChain_orderEmbedding_single, pushChain_single, csInr_map_facet F F' φ₀,
      hKF, hK'F', hsign₀]
    ext c; simp
  · refine ⟨φ₁, ?_⟩
    rw [pushChain_orderEmbedding_single, pushChain_single, csInr_map_facet F F' φ₁,
      hKF, hK'F', hsign₁]
    ext c; simp

/-- Connected sum `K # K'` of two admissible `d`-complexes along facets `F` and `F'` glued via
`φ : F.1.1 ≃ F'.1.1` with cancelling induced orientations. -/
noncomputable def AdmissibleComplex.connectedSum
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    AdmissibleComplex (ConnectedSumVertex V F') d where
  one_le_dim := K.one_le_dim
  complex :=
    let gen : Set (Finset (ConnectedSumVertex V F')) :=
      { s | (∃ G : SimplexCell V d, G ≠ F ∧ G.1.1 ∈ K.complex ∧
          s = G.1.1.map (csInl F').toEmbedding) ∨
        (∃ G' : SimplexCell V' d, G' ≠ F' ∧ G'.1.1 ∈ K'.complex ∧
          s = G'.1.1.map (csInr F F' φ)) }
    { faces := { σ | σ.Nonempty ∧ ∃ s ∈ gen, σ ⊆ s }
      isRelLowerSet_faces := by
        rintro σ ⟨hσ, s, hs, hσs⟩
        exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, s, hs, hτσ.trans hσs⟩⟩
      singleton_mem := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
        intro w
        cases hw : ofLex w with
        | inl x =>
          have hw' : w = toLex (Sum.inl x) := ofLex.injective hw
          by_cases hxF : x ∈ F.1.1
          · have hF_card : 1 < F.1.1.card := by have := F.2; omega
            obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF_card
            have hex_other : ∃ x' ∈ F.1.1, x ≠ x' := by
              by_cases hxa : x = a
              · exact ⟨b, hbF, hxa ▸ hab⟩
              · exact ⟨a, haF, hxa⟩
            obtain ⟨x', hx'F, hxx'⟩ := hex_other
            let τs : Finset V := F.1.1.erase x'
            have hτs_card : τs.card = n + 1 := by
              rw [Finset.card_erase_of_mem hx'F, F.2]; omega
            let τ : SimplexCell V n := ⟨⟨τs, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (Finset.card_pos.mp (by omega))⟩, hτs_card⟩
            have hxτ : x ∈ τ.1.1 := Finset.mem_erase.mpr ⟨hxx', hxF⟩
            have hbd0 : simplexBoundary V ℤ n K.chain τ = 0 := by
              have hb : simplexBoundary V ℤ n K.chain = 0 := K.simplexBoundary_chain
              rw [hb, Finsupp.zero_apply]
            have hF_bd : simplexBoundary V ℤ n (single F (1 : ℤ)) τ ≠ 0 := by
              obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (F.image_vertexEmbedding.symm ▸ hx'F)
              have hface_j : F.face j = τ := by
                apply AbstractSimplicialComplex.RealizationCell.ext
                simp [AbstractSimplicialComplex.RealizationCell.face_val, hj, τ, τs]
              rw [simplexBoundary_single, Finsupp.finsetSum_apply,
                Finset.sum_eq_single j (fun i _ hij ↦ by
                  have hne_face : F.face i ≠ τ := by
                    rw [← hface_j]
                    intro heq
                    have hmem : F.vertexEmbedding i ∈ F.1.1 := F.vertexEmbedding_mem i
                    have hne : F.vertexEmbedding i ≠ F.vertexEmbedding j :=
                      F.vertexEmbedding.injective.ne hij
                    have hvi : F.vertexEmbedding i ∈ (F.face j).1.1 := by
                      rw [AbstractSimplicialComplex.RealizationCell.face_val]
                      exact Finset.mem_erase.mpr ⟨hne, hmem⟩
                    rw [← heq, AbstractSimplicialComplex.RealizationCell.face_val] at hvi
                    exact (Finset.mem_erase.mp hvi).1 rfl
                  simp [Finsupp.single_apply, ite_eq_right_iff.mpr
                    (fun h ↦ False.elim (hne_face h))])
                  (fun h ↦ False.elim (h (Finset.mem_univ j))),
                Finsupp.smul_apply, Finsupp.single_apply, ite_eq_left_iff.mpr
                  (fun h ↦ False.elim (h hface_j)), smul_eq_mul, mul_one]
              exact pow_ne_zero _ (by norm_num)
            have hexG : ∃ G : SimplexCell V (n + 1), G ≠ F ∧ G.1.1 ∈ K.complex ∧ τ.1.1 ⊆ G.1.1 := by
              by_contra hnone
              push Not at hnone
              have hlin : simplexBoundary V ℤ n K.chain =
                  ∑ G ∈ K.chain.support, K.chain G • simplexBoundary V ℤ n (single G (1 : ℤ)) := by
                conv_lhs => rw [← Finsupp.sum_single K.chain, Finsupp.sum, map_sum]
                refine Finset.sum_congr rfl fun G _ ↦ ?_
                have hsingle_G : single G (K.chain G) = K.chain G • single G (1 : ℤ) := by simp
                rw [hsingle_G, map_smul]
              have hsum0 : simplexBoundary V ℤ n K.chain τ =
                  K.chain F * simplexBoundary V ℤ n (single F (1 : ℤ)) τ := by
                rw [hlin, Finsupp.finsetSum_apply]
                refine Finset.sum_eq_single F (fun G _ hGF ↦ ?_) (fun hnot ↦ ?_)
                · by_cases hGK : G.1.1 ∈ K.complex
                  · have hnot_sub : ¬ τ.1.1 ⊆ G.1.1 := hnone G hGF hGK
                    rw [Finsupp.smul_apply, smul_eq_mul, simplexBoundary_single,
                      ← TauCeti.OrderedSimplicialChain.boundaryCell_def,
                      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
                        ℤ G τ hnot_sub, mul_zero]
                  · rw [K.coeff_outside G hGK, zero_smul, Finsupp.zero_apply]
                · rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, Finsupp.zero_apply]
              rw [hbd0] at hsum0
              rcases mul_eq_zero.mp hsum0.symm with hKF0 | hbdF0
              · rcases K.coeff_facet F hF with h1 | h1 <;> omega
              · exact hF_bd hbdF0
            obtain ⟨G, hGF, hGK, hτG⟩ := hexG
            refine ⟨Finset.singleton_nonempty _, G.1.1.map (csInl F').toEmbedding,
              Or.inl ⟨G, hGF, hGK, rfl⟩, Finset.singleton_subset_iff.mpr ?_⟩
            exact Finset.mem_map.mpr ⟨x, hτG hxτ, hw'.symm⟩
          · obtain ⟨sG, hsGK, hxsG, hcardG⟩ :=
              PreAbstractSimplicialComplex.isPure_iff.mp K.isPure {x} (K.complex.singleton_mem x)
            let G : SimplexCell V (n + 1) := ⟨⟨sG, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (K.complex.isRelLowerSet_faces hsGK).1⟩, hcardG⟩
            have hGF : G ≠ F := fun h ↦ hxF (by rw [← h]; exact Finset.singleton_subset_iff.mp hxsG)
            refine ⟨Finset.singleton_nonempty _, G.1.1.map (csInl F').toEmbedding,
              Or.inl ⟨G, hGF, hsGK, rfl⟩, Finset.singleton_subset_iff.mpr ?_⟩
            exact Finset.mem_map.mpr ⟨x, Finset.singleton_subset_iff.mp hxsG, hw'.symm⟩
        | inr ysub =>
          rcases ysub with ⟨y, hy⟩
          have hw' : w = toLex (Sum.inr ⟨y, hy⟩) := ofLex.injective hw
          obtain ⟨sG', hsG'K', hysG', hcardG'⟩ :=
            PreAbstractSimplicialComplex.isPure_iff.mp K'.isPure {y} (K'.complex.singleton_mem y)
          let G' : SimplexCell V' (n + 1) :=
            ⟨⟨sG', TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (K'.complex.isRelLowerSet_faces hsG'K').1⟩, hcardG'⟩
          have hG'F' : G' ≠ F' :=
            fun h ↦ hy (by rw [← h]; exact Finset.singleton_subset_iff.mp hysG')
          refine ⟨Finset.singleton_nonempty _, G'.1.1.map (csInr F F' φ),
            Or.inr ⟨G', hG'F', hsG'K', rfl⟩, Finset.singleton_subset_iff.mpr ?_⟩
          refine Finset.mem_map.mpr ⟨y, Finset.singleton_subset_iff.mp hysG', ?_⟩
          exact (csInr_apply_notMem F F' φ hy).trans hw'.symm }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro σ ⟨_, s, (⟨G, hGF, hGK, rfl⟩ | ⟨G', hG'F', hG'K', rfl⟩), hσs⟩
    · have hG_pos : 0 < G.1.1.card := by have := G.2; omega
      exact ⟨G.1.1.map (csInl F').toEmbedding,
        ⟨Finset.Nonempty.map (f := (csInl F').toEmbedding) (Finset.card_pos.mp hG_pos),
          G.1.1.map (csInl F').toEmbedding, Or.inl ⟨G, hGF, hGK, rfl⟩, Subset.rfl⟩,
        hσs, by rw [Finset.card_map, G.2]⟩
    · have hG'_pos : 0 < G'.1.1.card := by have := G'.2; omega
      exact ⟨G'.1.1.map (csInr F F' φ),
        ⟨Finset.Nonempty.map (f := csInr F F' φ) (Finset.card_pos.mp hG'_pos),
          G'.1.1.map (csInr F F' φ), Or.inr ⟨G', hG'F', hG'K', rfl⟩, Subset.rfl⟩,
        hσs, by rw [Finset.card_map, G'.2]⟩
  chain :=
    pushChain (csInl F').toEmbedding ℤ d (K.chain - single F (K.chain F)) +
      pushChain (csInr F F' φ) ℤ d (K'.chain - single F' (K'.chain F'))
  coeff_facet := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
    rintro c ⟨_, s, (⟨G, hGF, hGK, rfl⟩ | ⟨G', hG'F', hG'K', rfl⟩), hcs⟩
    · have hc_eq_s : c.1.1 = G.1.1.map (csInl F').toEmbedding :=
        Finset.eq_of_subset_of_card_le hcs (by rw [Finset.card_map, G.2, c.2])
      have hcG : G.mapEmb (csInl F').toEmbedding = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.mapEmb_val]
        exact hc_eq_s.symm
      have hdisj : ∀ G' : SimplexCell V' (n + 1), G' ≠ F' → G'.1.1 ∈ K'.complex →
          G'.mapEmb (csInr F F' φ) ≠ c := by
        intro G' hG'F' _ h
        have hsubF' : G'.1.1 ⊆ F'.1.1 := by
          intro y hyG'
          by_contra hyF'
          have hmem : toLex (Sum.inr (⟨y, hyF'⟩ : { y : V' // y ∉ F'.1.1 })) ∈ c.1.1 := by
            rw [← h, SimplexCell.mapEmb_val, Finset.mem_map]
            exact ⟨y, hyG', csInr_apply_notMem F F' φ hyF'⟩
          rw [hc_eq_s, Finset.mem_map] at hmem
          obtain ⟨x, -, hx⟩ := hmem
          change toLex (Sum.inl x) =
            toLex (Sum.inr (⟨y, hyF'⟩ : { y : V' // y ∉ F'.1.1 })) at hx
          cases toLex.injective hx
        exact hG'F' (by
          ext1; ext1; exact Finset.eq_of_subset_of_card_le hsubF' (by rw [F'.2, G'.2]))
      have hterm2 :
          pushChain (csInr F F' φ) ℤ (n + 1) (K'.chain - single F' (K'.chain F')) c = 0 := by
        by_cases hex : ∃ G' : SimplexCell V' (n + 1), G'.mapEmb (csInr F F' φ) = c
        · obtain ⟨G', hG'c⟩ := hex
          rw [← hG'c, pushChain_apply_mapEmb, Finsupp.sub_apply, Finsupp.single_apply]
          by_cases hG'F' : G' = F'
          · subst hG'F'; simp
          · by_cases hG'K' : G'.1.1 ∈ K'.complex
            · exact False.elim (hdisj G' hG'F' hG'K' hG'c)
            · rw [K'.coeff_outside G' hG'K',
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hG'F' h.symm)), sub_self, zero_mul]
        · push Not at hex
          exact pushChain_apply_of_not_mem_range _ _ _ _ hex
      rw [Finsupp.add_apply, hterm2, add_zero, ← hcG, pushChain_apply_mapEmb,
        embSign_orderEmbedding, Int.cast_one, mul_one, Finsupp.sub_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hGF h.symm)), sub_zero]
      exact K.coeff_facet G hGK
    · have hc_eq_s : c.1.1 = G'.1.1.map (csInr F F' φ) :=
        Finset.eq_of_subset_of_card_le hcs (by rw [Finset.card_map, G'.2, c.2])
      have hcG' : G'.mapEmb (csInr F F' φ) = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.mapEmb_val]
        exact hc_eq_s.symm
      have hdisj : ∀ G : SimplexCell V (n + 1), G ≠ F → G.1.1 ∈ K.complex →
          G.mapEmb (csInl F').toEmbedding ≠ c := by
        intro G hGF _ h
        have hsubF' : G'.1.1 ⊆ F'.1.1 := by
          intro y hyG'
          by_contra hyF'
          have hmem : toLex (Sum.inr (⟨y, hyF'⟩ : { y : V' // y ∉ F'.1.1 })) ∈ c.1.1 := by
            rw [hc_eq_s, Finset.mem_map]
            exact ⟨y, hyG', csInr_apply_notMem F F' φ hyF'⟩
          rw [← h, SimplexCell.mapEmb_val, Finset.mem_map] at hmem
          obtain ⟨x, -, hx⟩ := hmem
          change toLex (Sum.inl x) =
            toLex (Sum.inr (⟨y, hyF'⟩ : { y : V' // y ∉ F'.1.1 })) at hx
          cases toLex.injective hx
        exact hG'F' (by
          ext1; ext1; exact Finset.eq_of_subset_of_card_le hsubF' (by rw [F'.2, G'.2]))
      have hterm1 :
          pushChain (csInl F').toEmbedding ℤ (n + 1) (K.chain - single F (K.chain F)) c = 0 := by
        by_cases hex : ∃ G : SimplexCell V (n + 1), G.mapEmb (csInl F').toEmbedding = c
        · obtain ⟨G, hGc⟩ := hex
          rw [← hGc, pushChain_apply_mapEmb, Finsupp.sub_apply, Finsupp.single_apply]
          by_cases hGF : G = F
          · have hF_eq : SimplexCell.mapEmb (csInl F').toEmbedding F =
                SimplexCell.mapEmb (csInr F F' φ) F' :=
              (csInr_map_facet F F' φ).symm
            have hGcF : SimplexCell.mapEmb (csInl F').toEmbedding F = c := hGF ▸ hGc
            exact False.elim (hG'F' (SimplexCell.mapEmb_injective (csInr F F' φ)
              (hcG'.trans (hGcF.symm.trans hF_eq))))
          · by_cases hGK : G.1.1 ∈ K.complex
            · exact False.elim (hdisj G hGF hGK hGc)
            · rw [K.coeff_outside G hGK, ite_eq_right_iff.mpr (fun h ↦ False.elim (hGF h.symm)),
                sub_self, zero_mul]
        · push Not at hex
          exact pushChain_apply_of_not_mem_range _ _ _ _ hex
      rw [Finsupp.add_apply, hterm1, zero_add, ← hcG', pushChain_apply_mapEmb,
        Finsupp.sub_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hG'F' h.symm)), sub_zero]
      rcases K'.coeff_facet G' hG'K' with hc' | hc' <;>
        rcases embSign_eq_one_or_neg_one (csInr F F' φ) G' with hs | hs <;> simp [hc', hs]
  coeff_outside := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
    intro c hc
    have h1 :
        pushChain (csInl F').toEmbedding ℤ (n + 1) (K.chain - single F (K.chain F)) c = 0 := by
      by_cases hex : ∃ G : SimplexCell V (n + 1), G.mapEmb (csInl F').toEmbedding = c
      · obtain ⟨G, hGc⟩ := hex
        rw [← hGc, pushChain_apply_mapEmb, Finsupp.sub_apply, Finsupp.single_apply]
        by_cases hGF : G = F
        · subst hGF; simp
        · have hGK : G.1.1 ∉ K.complex := fun hmem ↦
            hc ⟨Finset.card_pos.mp (by have := c.2; omega),
              G.1.1.map (csInl F').toEmbedding, Or.inl ⟨G, hGF, hmem, rfl⟩,
              by simp [← hGc]⟩
          rw [K.coeff_outside G hGK, ite_eq_right_iff.mpr (fun h ↦ False.elim (hGF h.symm)),
            sub_self, zero_mul]
      · push Not at hex
        exact pushChain_apply_of_not_mem_range _ _ _ _ hex
    have h2 : pushChain (csInr F F' φ) ℤ (n + 1) (K'.chain - single F' (K'.chain F')) c = 0 := by
      by_cases hex : ∃ G' : SimplexCell V' (n + 1), G'.mapEmb (csInr F F' φ) = c
      · obtain ⟨G', hG'c⟩ := hex
        rw [← hG'c, pushChain_apply_mapEmb, Finsupp.sub_apply, Finsupp.single_apply]
        by_cases hG'F' : G' = F'
        · subst hG'F'; simp
        · have hG'K' : G'.1.1 ∉ K'.complex := fun hmem ↦
            hc ⟨Finset.card_pos.mp (by have := c.2; omega),
              G'.1.1.map (csInr F F' φ), Or.inr ⟨G', hG'F', hmem, rfl⟩,
              by simp [← hG'c]⟩
          rw [K'.coeff_outside G' hG'K', ite_eq_right_iff.mpr (fun h ↦ False.elim (hG'F' h.symm)),
            sub_self, zero_mul]
      · push Not at hex
        exact pushChain_apply_of_not_mem_range _ _ _ _ hex
    rw [Finsupp.add_apply, h1, h2, add_zero]
  boundaryless := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
    rw [isBoundaryless_succ_iff]
    have hsum :
        pushChain (csInl F').toEmbedding ℤ (n + 1) (K.chain - single F (K.chain F)) +
          pushChain (csInr F F' φ) ℤ (n + 1) (K'.chain - single F' (K'.chain F')) =
        pushChain (csInl F').toEmbedding ℤ (n + 1) K.chain +
          pushChain (csInr F F' φ) ℤ (n + 1) K'.chain := by
      simp only [map_sub]
      calc (pushChain (csInl F').toEmbedding ℤ (n + 1) K.chain -
              pushChain (csInl F').toEmbedding ℤ (n + 1) (single F (K.chain F))) +
            (pushChain (csInr F F' φ) ℤ (n + 1) K'.chain -
              pushChain (csInr F F' φ) ℤ (n + 1) (single F' (K'.chain F')))
          = (pushChain (csInl F').toEmbedding ℤ (n + 1) K.chain +
              pushChain (csInr F F' φ) ℤ (n + 1) K'.chain) -
            (pushChain (csInl F').toEmbedding ℤ (n + 1) (single F (K.chain F)) +
              pushChain (csInr F F' φ) ℤ (n + 1) (single F' (K'.chain F'))) := by abel
        _ = pushChain (csInl F').toEmbedding ℤ (n + 1) K.chain +
              pushChain (csInr F F' φ) ℤ (n + 1) K'.chain := by rw [hcancel, sub_zero]
    rw [hsum, map_add, simplexBoundary_pushChain, simplexBoundary_pushChain]
    have hk1 : simplexBoundary V ℤ n K.chain = 0 := K.simplexBoundary_chain
    have hk2 : simplexBoundary V' ℤ n K'.chain = 0 := K'.simplexBoundary_chain
    rw [hk1, hk2, map_zero, map_zero, add_zero]

theorem AdmissibleComplex.connectedSum_chain_eq
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    (K.connectedSum K' hF hF' φ hcancel).chain =
      pushChain (csInl F').toEmbedding ℤ d K.chain +
        pushChain (csInr F F' φ) ℤ d K'.chain := by
  dsimp [AdmissibleComplex.connectedSum]
  simp only [map_sub]
  calc (pushChain (csInl F').toEmbedding ℤ d K.chain -
          pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F))) +
        (pushChain (csInr F F' φ) ℤ d K'.chain -
          pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')))
      = (pushChain (csInl F').toEmbedding ℤ d K.chain +
          pushChain (csInr F F' φ) ℤ d K'.chain) -
        (pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
          pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F'))) := by abel
    _ = pushChain (csInl F').toEmbedding ℤ d K.chain +
          pushChain (csInr F F' φ) ℤ d K'.chain := by rw [hcancel, sub_zero]

/-- **Theorem 2 (`main.tex` Theorem `thm: connected sum`, due to Peter Doyle)**: rational
simplicial decomposition volume is additive under connected sum of admissible `d`-complexes
along a facet: `V_ℚ(K # K') = V_ℚ(K) + V_ℚ(K')`. -/
theorem volQ_connectedSum
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
        (K.connectedSum K' hF hF' φ hcancel).chain) =
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  have hF_card : 1 < F.1.1.card := by have := F.2; omega
  obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := Finset.one_lt_card.mp hF_card
  let v'₁ : V' := (φ ⟨v₁, hv₁⟩).1
  obtain ⟨ϕ₁, hvalid₁, hopt₁, hbox₁, hcent₁⟩ := exists_optimal_flux_centered_rat K v₀
  obtain ⟨ϕ₂, hvalid₂, hopt₂, hbox₂, hcent₂⟩ := exists_optimal_flux_centered_rat K' v'₁
  have hcenter : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b₁ b₂ : Bool),
      ((SimplexCell.mapEmb (csInl F').toEmbedding c₁).1.1 ∩
        (SimplexCell.mapEmb (csInr F F' φ) c₂).1.1 :
          Finset (ConnectedSumVertex V F')).card = n + 1 →
      ϕ₁ (c₁, b₁) = 0 ∨ ϕ₂ (c₂, b₂) = 0 := by
    intro c₁ c₂ b₁ b₂ hcard
    let I : Finset (ConnectedSumVertex V F') :=
      (SimplexCell.mapEmb (csInl F').toEmbedding c₁).1.1 ∩
        (SimplexCell.mapEmb (csInr F F' φ) c₂).1.1
    have hI_sub : I ⊆ (SimplexCell.mapEmb (csInl F').toEmbedding F).1.1 := by
      intro w hw
      rw [Finset.mem_inter, SimplexCell.mapEmb_val, SimplexCell.mapEmb_val,
        Finset.mem_map, Finset.mem_map] at hw
      obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hw
      by_cases hyF' : y ∈ F'.1.1
      · rw [csInr_apply_mem F F' φ hyF'] at hy
        have hx_eq : x = (φ.symm ⟨y, hyF'⟩).1 :=
          Sum.inl.inj (toLex.injective ((hx.trans hy.symm)))
        rw [SimplexCell.mapEmb_val, Finset.mem_map]
        exact ⟨x, hx_eq ▸ (φ.symm ⟨y, hyF'⟩).2, hx⟩
      · rw [csInr_apply_notMem F F' φ hyF'] at hy
        cases toLex.injective (hx.trans hy.symm)
    have hmem_v₀_or_v₁ : toLex (Sum.inl v₀) ∈ I ∨ toLex (Sum.inl v₁) ∈ I := by
      by_contra hneither
      push Not at hneither
      have hI_sub2 : I ⊆ ((SimplexCell.mapEmb (csInl F').toEmbedding F).1.1.erase
          (toLex (Sum.inl v₀))).erase (toLex (Sum.inl v₁)) := by
        intro w hw
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, hI_sub hw⟩
        · rintro rfl; exact hneither.2 hw
        · rintro rfl; exact hneither.1 hw
      have hv₀_map : toLex (Sum.inl v₀) ∈ (SimplexCell.mapEmb (csInl F').toEmbedding F).1.1 := by
        rw [SimplexCell.mapEmb_val, Finset.mem_map]
        exact ⟨v₀, hv₀, rfl⟩
      have hv₁_map : toLex (Sum.inl v₁) ∈
          (SimplexCell.mapEmb (csInl F').toEmbedding F).1.1.erase (toLex (Sum.inl v₀)) := by
        rw [Finset.mem_erase, SimplexCell.mapEmb_val, Finset.mem_map]
        exact ⟨fun h ↦ hv₀₁ (Sum.inl.inj (toLex.injective h)).symm, ⟨v₁, hv₁, rfl⟩⟩
      have hcard_le := Finset.card_le_card hI_sub2
      rw [Finset.card_erase_of_mem hv₁_map, Finset.card_erase_of_mem hv₀_map,
        SimplexCell.mapEmb_val, Finset.card_map, F.2] at hcard_le
      change I.card = n + 1 at hcard
      omega
    rcases hmem_v₀_or_v₁ with hv₀I | hv₁I
    · left
      have hv₀_c₁ : v₀ ∈ c₁.1.1 := by
        have hm := (Finset.mem_inter.mp hv₀I).1
        rw [SimplexCell.mapEmb_val, Finset.mem_map] at hm
        obtain ⟨x, hxc₁, hx⟩ := hm
        have hx' : toLex (Sum.inl x) = (toLex (Sum.inl v₀) : ConnectedSumVertex V F') := hx
        exact Sum.inl.inj (toLex.injective hx') ▸ hxc₁
      exact hcent₁ (c₁, b₁) hv₀_c₁
    · right
      have hv'₁_c₂ : v'₁ ∈ c₂.1.1 := by
        have hm := (Finset.mem_inter.mp hv₁I).2
        rw [SimplexCell.mapEmb_val, Finset.mem_map] at hm
        obtain ⟨y, hyc₂, hy⟩ := hm
        by_cases hyF' : y ∈ F'.1.1
        · rw [csInr_apply_mem F F' φ hyF'] at hy
          have hsub : φ.symm ⟨y, hyF'⟩ = ⟨v₁, hv₁⟩ :=
            Subtype.ext (Sum.inl.inj (toLex.injective hy))
          have hy_eq : y = v'₁ := congrArg Subtype.val ((Equiv.symm_apply_eq φ).mp hsub)
          exact hy_eq ▸ hyc₂
        · rw [csInr_apply_notMem F F' φ hyF'] at hy
          cases toLex.injective hy
      exact hcent₂ (c₂, b₂) hv'₁_c₂
  classical
  have hchain_eq :
      mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
          (K.connectedSum K' hF hF' φ hcancel).chain =
        pushChain (csInl F').toEmbedding ℚ (n + 1) (mapChain V (Int.castRingHom ℚ) K.chain) +
          pushChain (csInr F F' φ) ℚ (n + 1) (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
    rw [K.connectedSum_chain_eq K' hF hF' φ hcancel, mapChain_add_chain, pushChain_mapChain,
      pushChain_mapChain]
  have hupper :
      volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
          (K.connectedSum K' hF hF' φ hcancel).chain) ≤
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
          volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
    obtain ⟨α₁, hopt₁, hvol₁⟩ := K.exists_isOptimalQDecomp
    obtain ⟨α₂, hopt₂, hvol₂⟩ := K'.exists_isOptimalQDecomp
    obtain ⟨β, hoptβ, _⟩ := (K.connectedSum K' hF hF' φ hcancel).exists_isOptimalQDecomp
    rw [hvol₁, hvol₂]
    have hdecomp : IsDecomp ℚ
        (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
          (K.connectedSum K' hF hF' φ hcancel).chain)
        (pushChain (csInl F').toEmbedding ℚ (n + 2) α₁ +
          pushChain (csInr F F' φ) ℚ (n + 2) α₂) := by
      rw [isDecomp_iff, hchain_eq, map_add, simplexBoundary_pushChain, simplexBoundary_pushChain,
        hopt₁.1, hopt₂.1]
    calc volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
            (K.connectedSum K' hF hF' φ hcancel).chain)
        ≤ l1Norm (pushChain (csInl F').toEmbedding ℚ (n + 2) α₁ +
            pushChain (csInr F F' φ) ℚ (n + 2) α₂) :=
          volQ_le_of_isOptimal_exists ⟨β, hoptβ⟩ hdecomp
      _ ≤ l1Norm (pushChain (csInl F').toEmbedding ℚ (n + 2) α₁) +
            l1Norm (pushChain (csInr F F' φ) ℚ (n + 2) α₂) := l1Norm_add_le _ _
      _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
  have hvanish : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b : Bool),
      c₁.mapEmb (csInl F').toEmbedding = c₂.mapEmb (csInr F F' φ) →
      ϕ₁ (c₁, b) = 0 ∧ ϕ₂ (c₂, b) = 0 := by
    intro c₁ c₂ b heq
    have hset : (c₁.mapEmb (csInl F').toEmbedding).1.1 = (c₂.mapEmb (csInr F F' φ)).1.1 :=
      congrArg (fun x : SimplexCell (ConnectedSumVertex V F') (n + 1) ↦ x.1.1) heq
    have hc₁_sub_F : c₁.1.1 ⊆ F.1.1 := by
      intro x hxc₁
      have hmem : toLex (Sum.inl x) ∈ c₂.1.1.map (csInr F F' φ) := by
        rw [← SimplexCell.mapEmb_val, ← hset, SimplexCell.mapEmb_val, Finset.mem_map]
        exact ⟨x, hxc₁, csInl_apply F' x⟩
      obtain ⟨y, _, hy_eq⟩ := Finset.mem_map.mp hmem
      by_cases hyF' : y ∈ F'.1.1
      · rw [csInr_apply_mem F F' φ hyF'] at hy_eq
        have hx_eq : x = (φ.symm ⟨y, hyF'⟩).1 := Sum.inl.inj (toLex.injective hy_eq.symm)
        rw [hx_eq]
        exact (φ.symm ⟨y, hyF'⟩).2
      · rw [csInr_apply_notMem F F' φ hyF'] at hy_eq
        cases toLex.injective hy_eq
    have hc₁_eq_F : c₁ = F := by
      ext1; ext1; exact Finset.eq_of_subset_of_card_le hc₁_sub_F (by rw [F.2, c₁.2])
    have hc₂_eq_F' : c₂ = F' := by
      apply SimplexCell.mapEmb_injective (csInr F F' φ)
      rw [← heq, hc₁_eq_F, csInr_map_facet]
    refine ⟨hcent₁ (c₁, b) (hc₁_eq_F ▸ hv₀), hcent₂ (c₂, b) (hc₂_eq_F' ▸ (φ ⟨v₁, hv₁⟩).2)⟩
  have hcover : ∀ w : ConnectedSumVertex V F',
      w ∈ Set.range (csInl F').toEmbedding ∨ w ∈ Set.range (csInr F F' φ) := by
    intro w
    cases hw : ofLex w with
    | inl x => exact Or.inl ⟨x, (ofLex.injective hw).symm⟩
    | inr y => exact Or.inr ⟨y.1, (csInr_apply_notMem F F' φ y.2).trans (ofLex.injective hw).symm⟩
  let ϕStar := gluedFlux (csInl F').toEmbedding (csInr F F' φ) ϕ₁ ϕ₂
  have hvalidStar : IsValidFlux ϕStar :=
    gluedFlux_isValidFlux _ _ hcover hvalid₁ hvalid₂ hbox₁ hbox₂ hvanish
      (fun c₁ c₂ b₁ b₂ h ↦ hcenter c₁ c₂ b₁ b₂ (by convert h))
  have hpair : fluxPairing ϕStar
      (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
        (K.connectedSum K' hF hF' φ hcancel).chain) =
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
    rw [hchain_eq, fluxPairing_add, fluxPairing_gluedFlux_pushChain_left,
      fluxPairing_gluedFlux_pushChain_right _ _ hvanish, hopt₁, hopt₂]
  have hlower :
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) ≤
      volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
        (K.connectedSum K' hF hF' φ hcancel).chain) := by
    rw [← hpair]
    obtain ⟨α₁₂, hopt₁₂, _⟩ := (K.connectedSum K' hF hF' φ hcancel).exists_isOptimalQDecomp
    exact flux_lb_lemma_rat ⟨α₁₂, hopt₁₂.1⟩ hvalidStar
  exact le_antisymm hupper hlower

end ConnectedSum

end Papers.arxiv_2404_01279
