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

public import Papers.arxiv_2404_01279.RationalConnectedSum
public import Papers.arxiv_2404_01279.IntegralAdditivity

/-!
# Additivity of Integral Decomposition Volume $V_\mathbb{Z}$ under Connected Sum

Formalization of the integral connected-sum additivity theorem and its corollaries from
Section 7 of Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Theorem 4 (`main.tex` Theorem `thm: Z connected sum`)**:
   `volZ_connectedSum` proves `V_ℤ(K # K') = V_ℤ(K) + V_ℤ(K')` for admissible `d`-complexes
   glued along facets `F` and `F'`. Choosing two distinct vertices `v₀ ≠ v₁` in `F` (with
   `v'₁ = φ(v₁)` in `F'`), we project any optimal integral decomposition `α` of `K # K'`
   simultaneously along two simplicial vertex retractions `r₁ : ConnectedSumVertex V F' → V`
   (collapsing `K' \ F'` to `v₀`) and `r₂ : ConnectedSumVertex V F' → V'` (collapsing `K \ F` to
   `v'₁` and identifying `F` with `F'` via `φ`). Because `∂² = 0` and `∂F ≠ 0`, `r₁_* α` and
   `r₂_* α` decompose `K` and `K'` respectively, no `(d + 1)`-simplex in `K # K'` can remain
   non-degenerate under both `r₁` and `r₂`, and their pushforward sum
   `α' = ι₁_*(r₁_* α) + ι₂_*(r₂_* α)` decomposes `K # K'` with `|α'|_1 ≤ |α|_1`
   (`connectedSum_retractedChain_isDecomp`).
2. **Corollaries 3 & 4 (`main.tex` Section 7, lines 387–404)**:
   `exists_optimal_connectedSum_split` and `optimal_connectedSum_simplex_dichotomy`.
3. **Concrete connected-sum benchmark (`cycle3Pos # cycle3Neg`)**:
   `cycle3Pos`, `cycle3Neg`, and `cycle3_connectedSum_volZ_eq_two` instantiate
   `AdmissibleComplex.connectedSum` and `volZ_connectedSum` on two oriented `3`-cycles glued
   along a shared edge (`V_ℤ = 1 + 1 = 2`).

## Main declarations

- `volZ_connectedSum` (Theorem 4), `connectedSum_retractedChain_isDecomp`.
- `exists_optimal_connectedSum_split` (Corollary 3).
- `optimal_connectedSum_simplex_dichotomy` (Corollary 4).
- `cycle3Pos`, `cycle3Neg`, `cycle3_connectedSum_volZ_eq_two`.

## Source correspondence

- Section 7 (`main.tex`, lines 351–404):
  `volZ_connectedSum`, `connectedSum_retractedChain_isDecomp`,
  `exists_optimal_connectedSum_split`, and `optimal_connectedSum_simplex_dichotomy`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

section IntegralConnectedSum

private lemma simplexBoundary_single_ne_zero
    {V : Type*} [LinearOrder V] {n : ℕ} (F : SimplexCell V (n + 1)) :
    simplexBoundary V ℤ n (single F (1 : ℤ)) ≠ 0 := by
  intro h0
  have hval : simplexBoundary V ℤ n (single F (1 : ℤ)) (F.face 0) = 0 := by
    rw [h0, Finsupp.zero_apply]
  rw [simplexBoundary_single, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (0 : Fin (n + 2)) (fun i _ hi ↦ by
      have hne_face : F.face i ≠ F.face 0 := by
        intro heq
        have hmem : F.vertexEmbedding i ∈ F.1.1 := F.vertexEmbedding_mem i
        have hne : F.vertexEmbedding i ≠ F.vertexEmbedding 0 :=
          F.vertexEmbedding.injective.ne hi
        have hvi : F.vertexEmbedding i ∈ (F.face 0).1.1 := by
          rw [AbstractSimplicialComplex.RealizationCell.face_val]
          exact Finset.mem_erase.mpr ⟨hne, hmem⟩
        rw [← heq, AbstractSimplicialComplex.RealizationCell.face_val] at hvi
        exact (Finset.mem_erase.mp hvi).1 rfl
      simp [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_face h))])
      (fun h ↦ False.elim (h (Finset.mem_univ 0))),
    Finsupp.smul_apply, Finsupp.single_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    smul_eq_mul, mul_one] at hval
  exact pow_ne_zero _ (by norm_num) hval

private noncomputable def csRetractLeft
    {V V' : Type*} {n : ℕ} (F' : SimplexCell V' (n + 1)) (v₀ : V) :
    ConnectedSumVertex V F' → V :=
  fun w ↦ match ofLex w with
    | Sum.inl x => x
    | Sum.inr _ => v₀

private noncomputable def csRetractRight
    {V V' : Type*} {n : ℕ} (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) (v'₁ : V') :
    ConnectedSumVertex V F' → V' := by
  classical
  exact fun w ↦ match ofLex w with
    | Sum.inl x => if hx : x ∈ F.1.1 then (φ ⟨x, hx⟩).1 else v'₁
    | Sum.inr y => y.1

private lemma csRetractLeft_csInr_mem
    {V V' : Type*} {n : ℕ} (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) {v₀ : V} (hv₀ : v₀ ∈ F.1.1) (y : V') :
    csRetractLeft F' v₀ (csInr F F' φ y) ∈ F.1.1 := by
  by_cases hy : y ∈ F'.1.1
  · rw [csInr_apply_mem F F' φ hy]
    dsimp [csRetractLeft]
    exact (φ.symm ⟨y, hy⟩).2
  · rw [csInr_apply_notMem F F' φ hy]
    exact hv₀

private lemma csRetractRight_csInr
    {V V' : Type*} {n : ℕ} (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) (v'₁ : V') (y : V') :
    csRetractRight F F' φ v'₁ (csInr F F' φ y) = y := by
  classical
  by_cases hy : y ∈ F'.1.1
  · rw [csInr_apply_mem F F' φ hy]
    dsimp [csRetractRight]
    have hx : (φ.symm ⟨y, hy⟩).1 ∈ F.1.1 := (φ.symm ⟨y, hy⟩).2
    simp only [hx, ↓reduceIte, Equiv.apply_symm_apply]
  · rw [csInr_apply_notMem F F' φ hy]
    rfl

private lemma csRetractRight_csInl_mem
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) {v'₁ : V'} (hv'₁ : v'₁ ∈ F'.1.1) (x : V) :
    csRetractRight F F' φ v'₁ (csInl F' x) ∈ F'.1.1 := by
  classical
  rw [csInl_apply]
  dsimp [csRetractRight]
  by_cases hx : x ∈ F.1.1
  · simp only [hx, ↓reduceDIte]
    exact (φ ⟨x, hx⟩).2
  · simp only [hx, ↓reduceDIte]
    exact hv'₁

private lemma mapVertexChain_csRetractLeft_inl
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F' : SimplexCell V' (n + 1)) (v₀ : V) (z : VertexChain V ℤ (n + 1)) :
    mapVertexChain (csRetractLeft F' v₀) ℤ (n + 1)
        (pushChain (csInl F').toEmbedding ℤ (n + 1) z) = z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c a =>
    rw [pushChain_orderEmbedding_single, mapVertexChain_single]
    have hcard : ((SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.image
        (csRetractLeft F' v₀)).card = n + 2 := by
      have himg : (SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.image
          (csRetractLeft F' v₀) = c.1.1 := by
        ext x; simp [csRetractLeft]
      rw [himg, c.2]
    rw [mapVertexCell_of_injOn (csRetractLeft F' v₀) ℤ _ hcard]
    have hcell : (SimplexCell.mapEmb (csInl F').toEmbedding c).imageCell
        (csRetractLeft F' v₀) hcard = c := by
      ext1; ext1; ext x; simp [csRetractLeft]
    have hsign : vertexEmbSign (csRetractLeft F' v₀)
        (SimplexCell.mapEmb (csInl F').toEmbedding c) = 1 := by
      rw [vertexEmbSign_def]
      have hmono : Monotone (csRetractLeft F' v₀ ∘
          (SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.orderEmbOfFin
            (SimplexCell.mapEmb (csInl F').toEmbedding c).2) := by
        intro i j hij
        set e_c := (SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.orderEmbOfFin
          (SimplexCell.mapEmb (csInl F').toEmbedding c).2
        have hlt : e_c i ≤ e_c j := e_c.monotone hij
        have hmi : e_c i ∈ c.1.1.map (csInl F').toEmbedding := by
          rw [← SimplexCell.mapEmb_val]
          exact Finset.orderEmbOfFin_mem _ _ i
        have hmj : e_c j ∈ c.1.1.map (csInl F').toEmbedding := by
          rw [← SimplexCell.mapEmb_val]
          exact Finset.orderEmbOfFin_mem _ _ j
        obtain ⟨x, _, hxi⟩ := Finset.mem_map.mp hmi
        obtain ⟨y, _, hyj⟩ := Finset.mem_map.mp hmj
        rw [← hxi, ← hyj] at hlt
        have hxy : x ≤ y := (csInl F').le_iff_le.mp hlt
        change csRetractLeft F' v₀ (e_c i) ≤ csRetractLeft F' v₀ (e_c j)
        rw [← hxi, ← hyj]
        exact hxy
      rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl, Units.val_one]
    rw [hcell, hsign]
    ext x
    simp

private lemma mapVertexChain_csRetractRight_inr
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) (v'₁ : V') (z' : VertexChain V' ℤ (n + 1)) :
    mapVertexChain (csRetractRight F F' φ v'₁) ℤ (n + 1)
        (pushChain (csInr F F' φ) ℤ (n + 1) z') = z' := by
  classical
  induction z' using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c' a =>
    rw [pushChain_single, map_smul, mapVertexChain_single]
    have himg : (SimplexCell.mapEmb (csInr F F' φ) c').1.1.image
        (csRetractRight F F' φ v'₁) = c'.1.1 := by
      ext y
      simp only [SimplexCell.mapEmb_val, Finset.mem_image, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
        rw [csRetractRight_csInr]
        exact hy₀
      · intro hy
        exact ⟨csInr F F' φ y, ⟨y, hy, rfl⟩, csRetractRight_csInr F F' φ v'₁ y⟩
    have hcard : ((SimplexCell.mapEmb (csInr F F' φ) c').1.1.image
        (csRetractRight F F' φ v'₁)).card = n + 2 := by
      rw [himg, c'.2]
    rw [mapVertexCell_of_injOn (csRetractRight F F' φ v'₁) ℤ _ hcard]
    have hcell : (SimplexCell.mapEmb (csInr F F' φ) c').imageCell
        (csRetractRight F F' φ v'₁) hcard = c' := by
      ext1; ext1; exact himg
    let e' := c'.1.1.orderEmbOfFin c'.2
    let e_w := (SimplexCell.mapEmb (csInr F F' φ) c').1.1.orderEmbOfFin
      (SimplexCell.mapEmb (csInr F F' φ) c').2
    let σ : Equiv.Perm (Fin (n + 2)) := Tuple.sort (csInr F F' φ ∘ e')
    have hstrict : StrictMono ((csInr F F' φ ∘ e') ∘ σ) :=
      (Tuple.monotone_sort (csInr F F' φ ∘ e')).strictMono_of_injective
        (((csInr F F' φ).injective.comp e'.injective).comp σ.injective)
    have hord_eq : OrderEmbedding.ofStrictMono ((csInr F F' φ ∘ e') ∘ σ) hstrict = e_w :=
      Finset.orderEmbOfFin_unique' (SimplexCell.mapEmb (csInr F F' φ) c').2 fun i ↦ by
        simp only [OrderEmbedding.coe_ofStrictMono, Function.comp_apply,
          SimplexCell.mapEmb_val, Finset.mem_map]
        exact ⟨e' (σ i), Finset.orderEmbOfFin_mem c'.1.1 c'.2 _, rfl⟩
    have hcomp_eq : csRetractRight F F' φ v'₁ ∘ e_w = e' ∘ σ := by
      ext i
      have hwi : e_w i = csInr F F' φ (e' (σ i)) :=
        congrFun (congrArg DFunLike.coe hord_eq.symm) i
      dsimp [Function.comp]
      rw [hwi, csRetractRight_csInr]
    have hsort_inv : Tuple.sort (csRetractRight F F' φ v'₁ ∘ e_w) = σ.symm := by
      rw [hcomp_eq]
      have hmono : Monotone ((e' ∘ σ) ∘ σ.symm) := by
        have hid : (e' ∘ σ) ∘ σ.symm = e' := by ext i; simp
        rw [hid]
        exact e'.monotone
      have hinj : Function.Injective (e' ∘ σ) := e'.injective.comp σ.injective
      apply Equiv.ext
      intro i
      have hstrict1 : StrictMono ((e' ∘ σ) ∘ σ.symm) :=
        hmono.strictMono_of_injective (hinj.comp σ.symm.injective)
      have hstrict2 : StrictMono ((e' ∘ σ) ∘ Tuple.sort (e' ∘ σ)) :=
        (Tuple.monotone_sort (e' ∘ σ)).strictMono_of_injective
          (hinj.comp (Tuple.sort (e' ∘ σ)).injective)
      have hord : OrderEmbedding.ofStrictMono ((e' ∘ σ) ∘ σ.symm) hstrict1 =
          OrderEmbedding.ofStrictMono ((e' ∘ σ) ∘ Tuple.sort (e' ∘ σ)) hstrict2 :=
        (Finset.orderEmbOfFin_unique' (s := Finset.univ.image (e' ∘ σ))
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
          (fun k ↦ Finset.mem_image.mpr ⟨σ.symm k, Finset.mem_univ _, rfl⟩)).trans
          (Finset.orderEmbOfFin_unique' _
            (fun k ↦ Finset.mem_image.mpr ⟨Tuple.sort (e' ∘ σ) k, Finset.mem_univ _, rfl⟩)).symm
      exact (hinj (congrFun (congrArg DFunLike.coe hord) i)).symm
    have hsign_prod :
        (embSign (csInr F F' φ) c' : ℤ) * vertexEmbSign (csRetractRight F F' φ v'₁)
          (SimplexCell.mapEmb (csInr F F' φ) c') = 1 := by
      rw [embSign_def, vertexEmbSign_def]
      change (Equiv.Perm.sign σ : ℤ) *
        (Equiv.Perm.sign (Tuple.sort (csRetractRight F F' φ v'₁ ∘ e_w)) : ℤ) = 1
      have hinv : σ.symm = σ⁻¹ := rfl
      rw [hsort_inv, hinv, map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hcell, smul_single, smul_eq_mul, mul_one, smul_smul, smul_single, smul_eq_mul, mul_one]
    congr 1
    calc a * (embSign (csInr F F' φ) c' : ℤ) *
          vertexEmbSign (csRetractRight F F' φ v'₁)
            (SimplexCell.mapEmb (csInr F F' φ) c')
        = a * ((embSign (csInr F F' φ) c' : ℤ) *
            vertexEmbSign (csRetractRight F F' φ v'₁)
              (SimplexCell.mapEmb (csInr F F' φ) c')) := by ring
      _ = a * 1 := by rw [hsign_prod]
      _ = a := mul_one a

private lemma mapVertexChain_csRetractLeft_inr_multiple
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) {v₀ : V} (hv₀ : v₀ ∈ F.1.1)
    (z' : VertexChain V' ℤ (n + 1)) :
    ∃ k₁ : ℤ, mapVertexChain (csRetractLeft F' v₀) ℤ (n + 1)
        (pushChain (csInr F F' φ) ℤ (n + 1) z') = k₁ • single F (1 : ℤ) := by
  classical
  induction z' using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, hk₁⟩ := hx
    obtain ⟨k₂, hk₂⟩ := hy
    exact ⟨k₁ + k₂, by rw [map_add, map_add, hk₁, hk₂, add_smul]⟩
  | single c' a =>
    rw [pushChain_single, map_smul, mapVertexChain_single, one_smul]
    by_cases hcard : ((SimplexCell.mapEmb (csInr F F' φ) c').1.1.image
        (csRetractLeft F' v₀)).card = n + 2
    · rw [mapVertexCell_of_injOn (csRetractLeft F' v₀) ℤ _ hcard]
      have hsub : (SimplexCell.mapEmb (csInr F F' φ) c').1.1.image
          (csRetractLeft F' v₀) ⊆ F.1.1 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
        obtain ⟨y, _, rfl⟩ := hw
        exact csRetractLeft_csInr_mem F F' φ hv₀ y
      have hcell : (SimplexCell.mapEmb (csInr F F' φ) c').imageCell
          (csRetractLeft F' v₀) hcard = F := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.imageCell_val]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [F.2, hcard])
      rw [hcell, smul_smul]
      exact ⟨_, rfl⟩
    · rw [mapVertexCell_of_not_injOn (csRetractLeft F' v₀) ℤ _ hcard, smul_zero]
      exact ⟨0, by simp⟩

private lemma mapVertexChain_csRetractRight_inl_multiple
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) {v'₁ : V'} (hv'₁ : v'₁ ∈ F'.1.1)
    (z : VertexChain V ℤ (n + 1)) :
    ∃ k₂ : ℤ, mapVertexChain (csRetractRight F F' φ v'₁) ℤ (n + 1)
        (pushChain (csInl F').toEmbedding ℤ (n + 1) z) = k₂ • single F' (1 : ℤ) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, hk₁⟩ := hx
    obtain ⟨k₂, hk₂⟩ := hy
    exact ⟨k₁ + k₂, by rw [map_add, map_add, hk₁, hk₂, add_smul]⟩
  | single c a =>
    rw [pushChain_orderEmbedding_single, mapVertexChain_single]
    by_cases hcard : ((SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.image
        (csRetractRight F F' φ v'₁)).card = n + 2
    · rw [mapVertexCell_of_injOn (csRetractRight F F' φ v'₁) ℤ _ hcard]
      have hsub : (SimplexCell.mapEmb (csInl F').toEmbedding c).1.1.image
          (csRetractRight F F' φ v'₁) ⊆ F'.1.1 := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
        obtain ⟨x, _, rfl⟩ := hw
        exact csRetractRight_csInl_mem F F' φ hv'₁ x
      have hcell : (SimplexCell.mapEmb (csInl F').toEmbedding c).imageCell
          (csRetractRight F F' φ v'₁) hcard = F' := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.imageCell_val]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [F'.2, hcard])
      rw [hcell, smul_smul]
      exact ⟨_, rfl⟩
    · rw [mapVertexCell_of_not_injOn (csRetractRight F F' φ v'₁) ℤ _ hcard, smul_zero]
      exact ⟨0, by simp⟩

private lemma csRetract_decomp_both
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {n : ℕ}
    (K : AdmissibleComplex V (n + 1)) (K' : AdmissibleComplex V' (n + 1))
    {F : SimplexCell V (n + 1)} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' (n + 1)} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ (n + 1) (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ (n + 1) (single F' (K'.chain F')) = 0)
    {v₀ : V} (hv₀ : v₀ ∈ F.1.1) {v'₁ : V'} (hv'₁ : v'₁ ∈ F'.1.1)
    {α : VertexChain (ConnectedSumVertex V F') ℤ (n + 2)}
    (hα : IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain α) :
    IsDecomp ℤ K.chain (mapVertexChain (csRetractLeft F' v₀) ℤ (n + 2) α) ∧
      IsDecomp ℤ K'.chain (mapVertexChain (csRetractRight F F' φ v'₁) ℤ (n + 2) α) := by
  constructor
  · obtain ⟨k₁, hk₁⟩ := mapVertexChain_csRetractLeft_inr_multiple F F' φ hv₀ K'.chain
    have hbd1 : simplexBoundary V ℤ (n + 1) (mapVertexChain (csRetractLeft F' v₀) ℤ (n + 2) α) =
        K.chain + k₁ • single F (1 : ℤ) := by
      rw [simplexBoundary_mapVertexChain, hα, K.connectedSum_chain_eq K' hF hF' φ hcancel,
        map_add, mapVertexChain_csRetractLeft_inl, hk₁]
    have hbd2 : simplexBoundary V ℤ n
        (simplexBoundary V ℤ (n + 1) (mapVertexChain (csRetractLeft F' v₀) ℤ (n + 2) α)) = 0 :=
      simplexBoundary_simplexBoundary V ℤ _
    rw [hbd1, map_add, map_smul] at hbd2
    have hK0 : simplexBoundary V ℤ n K.chain = 0 := K.simplexBoundary_chain
    rw [hK0, zero_add] at hbd2
    rcases smul_eq_zero.mp hbd2 with hk1_0 | hF0
    · rw [isDecomp_def, hbd1, hk1_0, zero_smul, add_zero]
    · exact False.elim (simplexBoundary_single_ne_zero F hF0)
  · obtain ⟨k₂, hk₂⟩ := mapVertexChain_csRetractRight_inl_multiple F F' φ hv'₁ K.chain
    have hbd1 : simplexBoundary V' ℤ (n + 1)
        (mapVertexChain (csRetractRight F F' φ v'₁) ℤ (n + 2) α) =
        K'.chain + k₂ • single F' (1 : ℤ) := by
      rw [simplexBoundary_mapVertexChain, hα, K.connectedSum_chain_eq K' hF hF' φ hcancel,
        map_add, hk₂, mapVertexChain_csRetractRight_inr]
      exact add_comm _ _
    have hbd2 : simplexBoundary V' ℤ n
        (simplexBoundary V' ℤ (n + 1)
          (mapVertexChain (csRetractRight F F' φ v'₁) ℤ (n + 2) α)) = 0 :=
      simplexBoundary_simplexBoundary V' ℤ _
    rw [hbd1, map_add, map_smul] at hbd2
    have hK'0 : simplexBoundary V' ℤ n K'.chain = 0 := K'.simplexBoundary_chain
    rw [hK'0, zero_add] at hbd2
    rcases smul_eq_zero.mp hbd2 with hk2_0 | hF'0
    · rw [isDecomp_def, hbd1, hk2_0, zero_smul, add_zero]
    · exact False.elim (simplexBoundary_single_ne_zero F' hF'0)

private lemma csRetract_cell_bound
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (F : SimplexCell V (n + 1)) (F' : SimplexCell V' (n + 1))
    (φ : F.1.1 ≃ F'.1.1) {v₀ v₁ : V} (hv₀ : v₀ ∈ F.1.1) (hv₁ : v₁ ∈ F.1.1) (hv₀₁ : v₀ ≠ v₁)
    (T : SimplexCell (ConnectedSumVertex V F') (n + 2)) :
    l1Norm (mapVertexCell (csRetractLeft F' v₀) ℤ T) +
      l1Norm (mapVertexCell (csRetractRight F F' φ (φ ⟨v₁, hv₁⟩).1) ℤ T) ≤ 1 := by
  classical
  let r₁ := csRetractLeft F' v₀
  let r₂ := csRetractRight F F' φ (φ ⟨v₁, hv₁⟩).1
  by_cases h1 : (T.1.1.image r₁).card = n + 3
  · have hinj1 := Finset.card_image_iff.mp (h1.trans T.2.symm)
    have hnot2 : (T.1.1.image r₂).card ≠ n + 3 := by
      intro h2
      have hinj2 := Finset.card_image_iff.mp (h2.trans T.2.symm)
      let sR := T.1.1.filter (fun w ↦ (ofLex w).isRight)
      let sOutL := T.1.1.filter (fun w ↦
        match ofLex w with | Sum.inl x => x ∉ F.1.1 | Sum.inr _ => false)
      let sC := T.1.1.filter (fun w ↦
        match ofLex w with | Sum.inl x => x ∈ F.1.1 | Sum.inr _ => false)
      have hsR_le : sR.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        refine hinj1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ?_
        rcases ha_eq : ofLex a with xa | ya <;> rcases hb_eq : ofLex b with xb | yb
        · exfalso; simpa [sR, ha_eq] using (Finset.mem_filter.mp ha).2
        · exfalso; simpa [sR, ha_eq] using (Finset.mem_filter.mp ha).2
        · exfalso; simpa [sR, hb_eq] using (Finset.mem_filter.mp hb).2
        · simp [r₁, csRetractLeft, ha_eq, hb_eq]
      have hsOutL_le : sOutL.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        refine hinj2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ?_
        rcases ha_eq : ofLex a with xa | ya <;> rcases hb_eq : ofLex b with xb | yb
        · have hxa : xa ∉ F.1.1 := by simpa [sOutL, ha_eq] using (Finset.mem_filter.mp ha).2
          have hxb : xb ∉ F.1.1 := by simpa [sOutL, hb_eq] using (Finset.mem_filter.mp hb).2
          simp [r₂, csRetractRight, ha_eq, hb_eq, hxa, hxb]
        · exfalso; simpa [sOutL, hb_eq] using (Finset.mem_filter.mp hb).2
        · exfalso; simpa [sOutL, ha_eq] using (Finset.mem_filter.mp ha).2
        · exfalso; simpa [sOutL, ha_eq] using (Finset.mem_filter.mp ha).2
      have hunion : T.1.1 ⊆ sC ∪ sOutL ∪ sR := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_filter, sC, sOutL, sR]
        rcases hw_eq : ofLex w with x | y
        · by_cases hxF : x ∈ F.1.1
          · exact Or.inl (Or.inl ⟨hw, by simp [hxF]⟩)
          · exact Or.inl (Or.inr ⟨hw, by simp [hxF]⟩)
        · exact Or.inr ⟨hw, by simp⟩
      have htot : T.1.1.card ≤ sC.card + sOutL.card + sR.card :=
        (Finset.card_le_card hunion).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hcardT : T.1.1.card = n + 3 := T.2
      have hsC_ge : n + 1 ≤ sC.card := by omega
      have hsC_img_sub : sC.image r₁ ⊆ F.1.1 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        have hw' := (Finset.mem_filter.mp hw).2
        rcases hw_eq : ofLex w with x' | _
        · simpa [sC, r₁, csRetractLeft, hw_eq] using hw'
        · exfalso; simp [hw_eq] at hw'
      have hsC_inj : Set.InjOn r₁ (sC : Set (ConnectedSumVertex V F')) :=
        fun a ha b hb h ↦ hinj1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
      have hsC_img_card : (sC.image r₁).card = sC.card := Finset.card_image_of_injOn hsC_inj
      have hv₀_or_v₁ : v₀ ∈ sC.image r₁ ∨ v₁ ∈ sC.image r₁ := by
        by_contra hneither
        push Not at hneither
        have hsub2 : sC.image r₁ ⊆ (F.1.1.erase v₀).erase v₁ := by
          intro x hx
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨?_, ?_, hsC_img_sub hx⟩
          · rintro rfl; exact hneither.2 hx
          · rintro rfl; exact hneither.1 hx
        have hv₁_er : v₁ ∈ F.1.1.erase v₀ := Finset.mem_erase.mpr ⟨hv₀₁.symm, hv₁⟩
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hv₁_er, Finset.card_erase_of_mem hv₀, F.2, hsC_img_card] at hle
        omega
      have hv₁_in_T : toLex (Sum.inl v₁) ∈ T.1.1 := by
        rcases hv₀_or_v₁ with hv₀_img | hv₁_img
        · obtain ⟨w₀, hw₀C, hrw₀⟩ := Finset.mem_image.mp hv₀_img
          have hw₀T : w₀ ∈ T.1.1 := (Finset.mem_filter.mp hw₀C).1
          have hsR0 : sR.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro wR hwR
            have hwRT : wR ∈ T.1.1 := (Finset.mem_filter.mp hwR).1
            have hrwR : r₁ wR = v₀ := by
              rcases hwR_eq : ofLex wR with _ | _
              · exfalso; simpa [sR, hwR_eq] using (Finset.mem_filter.mp hwR).2
              · simp [r₁, csRetractLeft, hwR_eq]
            have hw_eq : wR = w₀ := hinj1 hwRT hw₀T (hrwR.trans hrw₀.symm)
            subst hw_eq
            rcases hwR_eq : ofLex wR with _ | _ <;> simp [sR, sC, hwR_eq] at hwR hw₀C
          have hsC_full : sC.image r₁ = F.1.1 :=
            Finset.eq_of_subset_of_card_le hsC_img_sub (by rw [F.2, hsC_img_card]; omega)
          have hv₁_mem : v₁ ∈ sC.image r₁ := hsC_full ▸ hv₁
          obtain ⟨w₁, hw₁C, hrw₁⟩ := Finset.mem_image.mp hv₁_mem
          have hw₁_eq : w₁ = toLex (Sum.inl v₁) := by
            rcases hw₁_eq0 : ofLex w₁ with x₁ | _
            · have hx₁ : x₁ = v₁ := by
                have : r₁ w₁ = x₁ := by dsimp [r₁, csRetractLeft]; rw [hw₁_eq0]
                exact this.symm.trans hrw₁
              subst hx₁; exact ofLex.injective hw₁_eq0
            · simp [sC, hw₁_eq0] at hw₁C
          exact hw₁_eq ▸ (Finset.mem_filter.mp hw₁C).1
        · obtain ⟨w₁, hw₁C, hrw₁⟩ := Finset.mem_image.mp hv₁_img
          have hw₁_eq : w₁ = toLex (Sum.inl v₁) := by
            rcases hw₁_eq0 : ofLex w₁ with x₁ | _
            · have hx₁ : x₁ = v₁ := by
                have : r₁ w₁ = x₁ := by dsimp [r₁, csRetractLeft]; rw [hw₁_eq0]
                exact this.symm.trans hrw₁
              subst hx₁; exact ofLex.injective hw₁_eq0
            · simp [sC, hw₁_eq0] at hw₁C
          exact hw₁_eq ▸ (Finset.mem_filter.mp hw₁C).1
      have hsOutL0 : sOutL.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro wL hwL
        have hwLT : wL ∈ T.1.1 := (Finset.mem_filter.mp hwL).1
        have hrwL : r₂ wL = (φ ⟨v₁, hv₁⟩).1 := by
          rcases hwL_eq : ofLex wL with x | _
          · have hx : x ∉ F.1.1 := by simpa [sOutL, hwL_eq] using (Finset.mem_filter.mp hwL).2
            simp [r₂, csRetractRight, hwL_eq, hx]
          · exfalso; simpa [sOutL, hwL_eq] using (Finset.mem_filter.mp hwL).2
        have hr_v₁ : r₂ (toLex (Sum.inl v₁)) = (φ ⟨v₁, hv₁⟩).1 := by
          simp [r₂, csRetractRight, hv₁]
        have hw_eq : wL = toLex (Sum.inl v₁) := hinj2 hwLT hv₁_in_T (hrwL.trans hr_v₁.symm)
        subst hw_eq
        simp [sOutL, hv₁] at hwL
      have hsC_full2 : sC.image r₁ = F.1.1 :=
        Finset.eq_of_subset_of_card_le hsC_img_sub (by rw [F.2, hsC_img_card]; omega)
      have hv₀_mem2 : v₀ ∈ sC.image r₁ := hsC_full2 ▸ hv₀
      obtain ⟨w₀, hw₀C, hrw₀⟩ := Finset.mem_image.mp hv₀_mem2
      have hw₀T : w₀ ∈ T.1.1 := (Finset.mem_filter.mp hw₀C).1
      have hsR0 : sR.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro wR hwR
        have hwRT : wR ∈ T.1.1 := (Finset.mem_filter.mp hwR).1
        have hrwR : r₁ wR = v₀ := by
          rcases hwR_eq : ofLex wR with _ | _
          · exfalso; simpa [sR, hwR_eq] using (Finset.mem_filter.mp hwR).2
          · simp [r₁, csRetractLeft, hwR_eq]
        have hw_eq : wR = w₀ := hinj1 hwRT hw₀T (hrwR.trans hrw₀.symm)
        subst hw_eq
        rcases hwR_eq : ofLex wR with _ | _ <;> simp [sR, sC, hwR_eq] at hwR hw₀C
      have hsC_eq : sC.card = n + 2 := by rw [← hsC_img_card, hsC_full2, F.2]
      omega
    rw [mapVertexCell_of_not_injOn r₂ ℤ T hnot2, l1Norm_zero, add_zero]
    exact l1Norm_mapVertexCell_le r₁ T
  · rw [mapVertexCell_of_not_injOn r₁ ℤ T h1, l1Norm_zero, zero_add]
    exact l1Norm_mapVertexCell_le r₂ T

/-- **Theorem 4 (`main.tex` Theorem `thm: Z connected sum`)**: integral simplicial decomposition
volume is additive under connected sum of admissible `d`-complexes along a facet:
`V_ℤ(K # K') = V_ℤ(K) + V_ℤ(K')`. -/
theorem volZ_connectedSum
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    volZ (K.connectedSum K' hF hF' φ hcancel).chain = volZ K.chain + volZ K'.chain := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  classical
  have hupper : volZ (K.connectedSum K' hF hF' φ hcancel).chain ≤ volZ K.chain + volZ K'.chain := by
    obtain ⟨α₁, hα₁, hnorm₁⟩ := exists_isDecomp_volZ K.exists_isDecomp_Z_all
    obtain ⟨α₂, hα₂, hnorm₂⟩ := exists_isDecomp_volZ K'.exists_isDecomp_Z_all
    let β := pushChain (csInl F').toEmbedding ℤ (n + 2) α₁ +
      pushChain (csInr F F' φ) ℤ (n + 2) α₂
    have hdecomp : IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain β := by
      rw [isDecomp_def, K.connectedSum_chain_eq K' hF hF' φ hcancel]
      dsimp [β]
      rw [map_add, simplexBoundary_pushChain, simplexBoundary_pushChain, hα₁, hα₂]
    have hnorm_le : l1Norm β ≤ (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by
      calc l1Norm β
          ≤ l1Norm (pushChain (csInl F').toEmbedding ℤ (n + 2) α₁) +
              l1Norm (pushChain (csInr F F' φ) ℤ (n + 2) α₂) := l1Norm_add_le _ _
        _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
        _ = (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by rw [hnorm₁, hnorm₂]
    have hle_z : (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ) ≤
        ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) :=
      (volZ_le_of_isDecomp hdecomp).trans (hnorm_le.trans_eq (Nat.cast_add _ _).symm)
    exact Nat.cast_le.mp hle_z
  have hlower : volZ K.chain + volZ K'.chain ≤ volZ (K.connectedSum K' hF hF' φ hcancel).chain := by
    obtain ⟨α, hα, hnorm⟩ :=
      exists_isDecomp_volZ (K.connectedSum K' hF hF' φ hcancel).exists_isDecomp_Z_all
    have hF_card : 1 < F.1.1.card := by have := F.2; omega
    obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := Finset.one_lt_card.mp hF_card
    let r₁ := csRetractLeft F' v₀
    let r₂ := csRetractRight F F' φ (φ ⟨v₁, hv₁⟩).1
    obtain ⟨hdecomp₁, hdecomp₂⟩ :=
      csRetract_decomp_both K K' hF hF' φ hcancel hv₀ (φ ⟨v₁, hv₁⟩).2 hα
    have hnorm_sum :
        l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) ≤
          l1Norm α :=
      l1Norm_mapVertexChain_add_le r₁ r₂ α (csRetract_cell_bound F F' φ hv₀ hv₁ hv₀₁)
    have hle_z : ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) ≤
        (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ) := by
      rw [Nat.cast_add, ← hnorm]
      exact (add_le_add (volZ_le_of_isDecomp hdecomp₁)
        (volZ_le_of_isDecomp hdecomp₂)).trans hnorm_sum
    exact Nat.cast_le.mp hle_z
  exact le_antisymm hupper hlower

/-- **Section 7 (`main.tex` lines 360–384)**: for any integral decomposition `α` of `K # K'` and
any two distinct vertices `v₀ ≠ v₁` of `F`, the retracted single chain
`α' = ι₁_*(r₁_* α) + ι₂_*(r₂_* α)` on `K # K'` decomposes `K # K'` with `|α'|_1 ≤ |α|_1`, while
`r₁_* α` and `r₂_* α` decompose `K` and `K'` respectively. -/
theorem connectedSum_retractedChain_isDecomp
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0)
    {α : VertexChain (ConnectedSumVertex V F') ℤ (d + 1)}
    (hα : IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain α) :
    ∃ (α₁ : VertexChain V ℤ (d + 1)) (α₂ : VertexChain V' ℤ (d + 1)),
      IsDecomp ℤ K.chain α₁ ∧
      IsDecomp ℤ K'.chain α₂ ∧
      IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain
        (pushChain (csInl F').toEmbedding ℤ (d + 1) α₁ +
          pushChain (csInr F F' φ) ℤ (d + 1) α₂) ∧
      l1Norm (pushChain (csInl F').toEmbedding ℤ (d + 1) α₁ +
          pushChain (csInr F F' φ) ℤ (d + 1) α₂) ≤
        l1Norm α₁ + l1Norm α₂ ∧
      l1Norm α₁ + l1Norm α₂ ≤ l1Norm α := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  classical
  have hF_card : 1 < F.1.1.card := by have := F.2; omega
  obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := Finset.one_lt_card.mp hF_card
  let r₁ := csRetractLeft F' v₀
  let r₂ := csRetractRight F F' φ (φ ⟨v₁, hv₁⟩).1
  obtain ⟨hd₁, hd₂⟩ := csRetract_decomp_both K K' hF hF' φ hcancel hv₀ (φ ⟨v₁, hv₁⟩).2 hα
  refine ⟨mapVertexChain r₁ ℤ (n + 2) α, mapVertexChain r₂ ℤ (n + 2) α, hd₁, hd₂, ?_, ?_, ?_⟩
  · rw [isDecomp_def, K.connectedSum_chain_eq K' hF hF' φ hcancel, map_add,
      simplexBoundary_pushChain, simplexBoundary_pushChain, hd₁, hd₂]
  · calc l1Norm (pushChain (csInl F').toEmbedding ℤ (n + 2) (mapVertexChain r₁ ℤ (n + 2) α) +
            pushChain (csInr F F' φ) ℤ (n + 2) (mapVertexChain r₂ ℤ (n + 2) α))
        ≤ l1Norm (pushChain (csInl F').toEmbedding ℤ (n + 2) (mapVertexChain r₁ ℤ (n + 2) α)) +
            l1Norm (pushChain (csInr F F' φ) ℤ (n + 2) (mapVertexChain r₂ ℤ (n + 2) α)) :=
          l1Norm_add_le _ _
      _ = l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) := by
          rw [l1Norm_pushChain, l1Norm_pushChain]
  · exact l1Norm_mapVertexChain_add_le r₁ r₂ α
      (csRetract_cell_bound F F' φ hv₀ hv₁ hv₀₁)

/-- **Corollary 3 (`main.tex` Section 7, lines 387–391)**: there exists an optimal integral
decomposition `α'` of `K # K'` such that every simplex in `α'.support` lies either entirely on
the vertices of `K` (including the central vertices) or entirely on the vertices of `K'`
(including the central vertices). -/
theorem exists_optimal_connectedSum_split
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    ∃ α' : VertexChain (ConnectedSumVertex V F') ℤ (d + 1),
      IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain α' ∧
      l1Norm α' = (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ) ∧
      ∀ T ∈ α'.support,
        (∀ w ∈ T.1.1, w ∈ Set.range (csInl F').toEmbedding) ∨
        (∀ w ∈ T.1.1, w ∈ Set.range (csInr F F' φ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  classical
  obtain ⟨α₁, hα₁, hnorm₁⟩ := exists_isDecomp_volZ K.exists_isDecomp_Z_all
  obtain ⟨α₂, hα₂, hnorm₂⟩ := exists_isDecomp_volZ K'.exists_isDecomp_Z_all
  let α' := pushChain (csInl F').toEmbedding ℤ (n + 2) α₁ +
    pushChain (csInr F F' φ) ℤ (n + 2) α₂
  have hdecomp : IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain α' := by
    rw [isDecomp_def, K.connectedSum_chain_eq K' hF hF' φ hcancel]
    dsimp [α']
    rw [map_add, simplexBoundary_pushChain, simplexBoundary_pushChain, hα₁, hα₂]
  have hnorm_le : l1Norm α' ≤ (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ) := by
    rw [volZ_connectedSum]
    calc l1Norm α'
        ≤ l1Norm (pushChain (csInl F').toEmbedding ℤ (n + 2) α₁) +
            l1Norm (pushChain (csInr F F' φ) ℤ (n + 2) α₂) := l1Norm_add_le _ _
      _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
      _ = (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by rw [hnorm₁, hnorm₂]
      _ = ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) := by push_cast; rfl
  have hnorm_ge : (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ) ≤ l1Norm α' :=
    volZ_le_of_isDecomp hdecomp
  refine ⟨α', hdecomp, le_antisymm hnorm_le hnorm_ge, fun T hT ↦ ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hT
  by_cases h1 : pushChain (csInl F').toEmbedding ℤ (n + 2) α₁ T ≠ 0
  · left
    by_cases hex : ∃ c₁ : SimplexCell V (n + 2),
        SimplexCell.mapEmb (csInl F').toEmbedding c₁ = T
    · obtain ⟨c₁, rfl⟩ := hex
      intro w hw
      rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
      obtain ⟨v, _, rfl⟩ := hw
      exact ⟨v, rfl⟩
    · push Not at hex
      exact False.elim (h1 (pushChain_apply_of_not_mem_range _ ℤ α₁ T hex))
  · push Not at h1
    rw [h1, zero_add] at hT
    right
    by_cases hex : ∃ c₂ : SimplexCell V' (n + 2), SimplexCell.mapEmb (csInr F F' φ) c₂ = T
    · obtain ⟨c₂, rfl⟩ := hex
      intro w hw
      rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
      obtain ⟨v', _, rfl⟩ := hw
      exact ⟨v', rfl⟩
    · push Not at hex
      exact False.elim (hT (pushChain_apply_of_not_mem_range _ ℤ α₂ T hex))

/-- **Corollary 4 (`main.tex` Section 7, lines 393–404)**: for any optimal integral decomposition
`α` of `K # K'`, every simplex `T ∈ α.support` lies either entirely in `K` (including central
vertices), entirely in `K'` (including central vertices), in `K` except for one vertex in `K'`,
or in `K'` except for one vertex in `K`. -/
theorem optimal_connectedSum_simplex_dichotomy
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0)
    {α : VertexChain (ConnectedSumVertex V F') ℤ (d + 1)}
    (hdecomp : IsDecomp ℤ (K.connectedSum K' hF hF' φ hcancel).chain α)
    (hopt : l1Norm α = (volZ (K.connectedSum K' hF hF' φ hcancel).chain : ℤ))
    {T : SimplexCell (ConnectedSumVertex V F') (d + 1)} (hT : T ∈ α.support) :
    (T.1.1.filter (fun w ↦ (ofLex w).isRight)).card ≤ 1 ∨
      (T.1.1.filter (fun w ↦
        ((match ofLex w with
          | Sum.inl x => decide (x ∉ F.1.1)
          | Sum.inr _ => false) : Bool) = true)).card ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hR_gt, hOutL_gt⟩ := hboth
  let sR := T.1.1.filter (fun w ↦ (ofLex w).isRight)
  let sOutL := T.1.1.filter (fun w ↦
    ((match ofLex w with
      | Sum.inl x => decide (x ∉ F.1.1)
      | Sum.inr _ => false) : Bool) = true)
  obtain ⟨wR₁, hwR₁, wR₂, hwR₂, hwR_ne⟩ := Finset.one_lt_card.mp hR_gt
  obtain ⟨wL₁, hwL₁, wL₂, hwL₂, hwL_ne⟩ := Finset.one_lt_card.mp hOutL_gt
  have hF_card : 1 < F.1.1.card := by have := F.2; omega
  obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := Finset.one_lt_card.mp hF_card
  let r₁ := csRetractLeft F' v₀
  let r₂ := csRetractRight F F' φ (φ ⟨v₁, hv₁⟩).1
  have hT_r1 : mapVertexCell r₁ ℤ T = 0 := by
    rw [mapVertexCell_of_not_injOn]
    intro hcard
    have hinj := Finset.card_image_iff.mp (hcard.trans T.2.symm)
    have hr1_eq : r₁ wR₁ = r₁ wR₂ := by
      rcases h1 : ofLex wR₁ with _ | _ <;> rcases h2 : ofLex wR₂ with _ | _
      · exfalso; simpa [sR, h1] using (Finset.mem_filter.mp hwR₁).2
      · exfalso; simpa [sR, h1] using (Finset.mem_filter.mp hwR₁).2
      · exfalso; simpa [sR, h2] using (Finset.mem_filter.mp hwR₂).2
      · simp [r₁, csRetractLeft, h1, h2]
    exact hwR_ne (hinj (Finset.mem_filter.mp hwR₁).1 (Finset.mem_filter.mp hwR₂).1 hr1_eq)
  have hT_r2 : mapVertexCell r₂ ℤ T = 0 := by
    rw [mapVertexCell_of_not_injOn]
    intro hcard
    have hinj := Finset.card_image_iff.mp (hcard.trans T.2.symm)
    have hr2_eq : r₂ wL₁ = r₂ wL₂ := by
      rcases h1 : ofLex wL₁ with x₁ | _ <;> rcases h2 : ofLex wL₂ with x₂ | _
      · have hx₁ : x₁ ∉ F.1.1 := by simpa [sOutL, h1] using (Finset.mem_filter.mp hwL₁).2
        have hx₂ : x₂ ∉ F.1.1 := by simpa [sOutL, h2] using (Finset.mem_filter.mp hwL₂).2
        simp [r₂, csRetractRight, h1, h2, hx₁, hx₂]
      · exfalso; simpa [sOutL, h2] using (Finset.mem_filter.mp hwL₂).2
      · exfalso; simpa [sOutL, h1] using (Finset.mem_filter.mp hwL₁).2
      · exfalso; simpa [sOutL, h1] using (Finset.mem_filter.mp hwL₁).2
    exact hwL_ne (hinj (Finset.mem_filter.mp hwL₁).1 (Finset.mem_filter.mp hwL₂).1 hr2_eq)
  obtain ⟨hdecomp₁, hdecomp₂⟩ :=
    csRetract_decomp_both K K' hF hF' φ hcancel hv₀ (φ ⟨v₁, hv₁⟩).2 hdecomp
  have hα_split : α = single T (α T) + (α - single T (α T)) := by abel
  have hnorm_split : l1Norm α = |α T| + l1Norm (α - single T (α T)) := by
    have hdisj : Disjoint (single T (α T)).support (α - single T (α T)).support := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply] at hc2
      have hceq : c = T := Finset.mem_singleton.mp (Finsupp.support_single_subset hc1)
      subst hceq
      simp at hc2
    have h1 : l1Norm ((single T (α T)) + (α - single T (α T))) =
        l1Norm (single T (α T)) + l1Norm (α - single T (α T)) := by
      rw [l1Norm_def, Finsupp.sum_add_index_of_disjoint hdisj, ← l1Norm_def, ← l1Norm_def]
    rw [← hα_split] at h1
    rw [h1, l1Norm_single]
  have hr1_eq : mapVertexChain r₁ ℤ (n + 2) α =
      mapVertexChain r₁ ℤ (n + 2) (α - single T (α T)) := by
    conv_lhs => rw [hα_split]
    rw [map_add, mapVertexChain_single, hT_r1, smul_zero, zero_add]
  have hr2_eq : mapVertexChain r₂ ℤ (n + 2) α =
      mapVertexChain r₂ ℤ (n + 2) (α - single T (α T)) := by
    conv_lhs => rw [hα_split]
    rw [map_add, mapVertexChain_single, hT_r2, smul_zero, zero_add]
  let β := α - single T (α T)
  have hrest_le :
      l1Norm (mapVertexChain r₁ ℤ (n + 2) β) + l1Norm (mapVertexChain r₂ ℤ (n + 2) β) ≤
        l1Norm β :=
    l1Norm_mapVertexChain_add_le r₁ r₂ β (csRetract_cell_bound F F' φ hv₀ hv₁ hv₀₁)
  have hαT_pos : 0 < |α T| := abs_pos.mpr (Finsupp.mem_support_iff.mp hT)
  have hstrict :
      l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) <
        l1Norm α := by
    calc l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α)
        = l1Norm (mapVertexChain r₁ ℤ (n + 2) β) +
            l1Norm (mapVertexChain r₂ ℤ (n + 2) β) := by rw [hr1_eq, hr2_eq]
      _ ≤ l1Norm β := hrest_le
      _ < |α T| + l1Norm β := lt_add_of_pos_left _ hαT_pos
      _ = l1Norm α := hnorm_split.symm
  have hsum_le : ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) ≤
      l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) := by
    rw [Nat.cast_add]
    exact add_le_add (volZ_le_of_isDecomp hdecomp₁) (volZ_le_of_isDecomp hdecomp₂)
  exact (hsum_le.trans_lt hstrict).ne' (by rw [hopt, volZ_connectedSum])

end IntegralConnectedSum

/-! ### Concrete connected-sum benchmark on oriented `3`-cycles -/

section ConnectedSumCycle3Example

/-- Edge `{0, 1}` on `Fin 3`. -/
def edge01 : SimplexCell (Fin 3) 1 := mkCell1 (by decide : (0 : Fin 3) < 1)

/-- Edge `{1, 2}` on `Fin 3`. -/
def edge12 : SimplexCell (Fin 3) 1 := mkCell1 (by decide : (1 : Fin 3) < 2)

/-- Edge `{0, 2}` on `Fin 3`. -/
def edge02 : SimplexCell (Fin 3) 1 := mkCell1 (by decide : (0 : Fin 3) < 2)

/-- Oriented `3`-cycle `0 → 1 → 2 → 0` as an admissible `1`-complex on `Fin 3`. -/
noncomputable def cycle3Pos : AdmissibleComplex (Fin 3) 1 where
  one_le_dim := by decide
  complex :=
    { faces := { s : Finset (Fin 3) | s.Nonempty ∧ s.card ≤ 2 }
      isRelLowerSet_faces := by
        rintro s ⟨hs, hs2⟩
        exact ⟨hs, fun t hts ht ↦ ⟨ht, (Finset.card_le_card hts).trans hs2⟩⟩
      singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by simp⟩ }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s ⟨hs, hs2⟩
    rcases Nat.lt_or_eq_of_le hs2 with hs1 | hs2_eq
    · have hs_pos : 0 < s.card := Finset.card_pos.mpr hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      fin_cases v
      · exact ⟨{0, 1}, ⟨by decide, by decide⟩, by decide, by decide⟩
      · exact ⟨{0, 1}, ⟨by decide, by decide⟩, by decide, by decide⟩
      · exact ⟨{1, 2}, ⟨by decide, by decide⟩, by decide, by decide⟩
    · exact ⟨s, ⟨hs, hs2⟩, Subset.rfl, hs2_eq⟩
  chain := single edge01 1 + single edge12 1 + single edge02 (-1)
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    clear hc
    simp only [edge01, edge12, edge02, Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  coeff_outside := by
    intro c hc
    exfalso
    exact hc ⟨Finset.card_pos.mp (by have := c.2; omega), by have := c.2; omega⟩
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    dsimp [edge01, edge12, edge02]
    have hneg : ∀ x : SimplexCell (Fin 3) 0, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell1_single, hneg]
    abel

/-- Oppositely oriented `3`-cycle `0 → 2 → 1 → 0` as an admissible `1`-complex on `Fin 3`. -/
noncomputable def cycle3Neg : AdmissibleComplex (Fin 3) 1 where
  one_le_dim := by decide
  complex := cycle3Pos.complex
  isPure := cycle3Pos.isPure
  chain := single edge01 (-1) + single edge12 (-1) + single edge02 1
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    clear hc
    simp only [edge01, edge12, edge02, Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  coeff_outside := by
    intro c hc
    exfalso
    exact hc ⟨Finset.card_pos.mp (by have := c.2; omega), by have := c.2; omega⟩
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    dsimp [edge01, edge12, edge02]
    have hneg : ∀ x : SimplexCell (Fin 3) 0, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell1_single, hneg]
    abel

private lemma cycle3Pos_volZ_eq_one : volZ cycle3Pos.chain = 1 := by
  let tri : SimplexCell (Fin 3) 2 :=
    mkCell2 (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
  have hdec : IsDecomp ℤ cycle3Pos.chain (single tri 1) := by
    rw [isDecomp_def]
    dsimp [tri, cycle3Pos, edge01, edge12, edge02]
    have hneg : ∀ x : SimplexCell (Fin 3) 1, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [simplexBoundary_mkCell2_single, hneg]
    abel
  have hub : volZ cycle3Pos.chain ≤ 1 := by
    have hle := volZ_le_of_isDecomp hdec
    rw [l1Norm_single] at hle
    norm_num at hle
    exact_mod_cast hle
  have hne0 : volZ cycle3Pos.chain ≠ 0 := by
    intro h0
    obtain ⟨α, hα, hnorm⟩ := exists_isDecomp_volZ cycle3Pos.exists_isDecomp_Z_all
    rw [h0] at hnorm
    have hα0 : α = 0 := by
      ext c
      by_contra hnz
      have hpos : 0 < |α c| := abs_pos.mpr hnz
      have hle : |α c| ≤ l1Norm α := by
        rw [l1Norm_def, Finsupp.sum]
        exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (α x))
          (Finsupp.mem_support_iff.mpr hnz)
      omega
    rw [hα0, isDecomp_def, map_zero] at hα
    have h1 := congrArg (fun z : VertexChain (Fin 3) ℤ 1 ↦ z edge01) hα.symm
    simp [cycle3Pos, edge01, edge12, edge02, Finsupp.add_apply] at h1
  omega

private lemma cycle3Neg_volZ_eq_one : volZ cycle3Neg.chain = 1 := by
  let tri : SimplexCell (Fin 3) 2 :=
    mkCell2 (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
  have hdec : IsDecomp ℤ cycle3Neg.chain (single tri (-1)) := by
    rw [isDecomp_def]
    dsimp [tri, cycle3Neg, edge01, edge12, edge02]
    have hneg : ∀ x : SimplexCell (Fin 3) 1, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [simplexBoundary_mkCell2_single, hneg]
    abel
  have hub : volZ cycle3Neg.chain ≤ 1 := by
    have hle := volZ_le_of_isDecomp hdec
    rw [l1Norm_single] at hle
    norm_num at hle
    exact_mod_cast hle
  have hne0 : volZ cycle3Neg.chain ≠ 0 := by
    intro h0
    obtain ⟨α, hα, hnorm⟩ := exists_isDecomp_volZ cycle3Neg.exists_isDecomp_Z_all
    rw [h0] at hnorm
    have hα0 : α = 0 := by
      ext c
      by_contra hnz
      have hpos : 0 < |α c| := abs_pos.mpr hnz
      have hle : |α c| ≤ l1Norm α := by
        rw [l1Norm_def, Finsupp.sum]
        exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (α x))
          (Finsupp.mem_support_iff.mpr hnz)
      omega
    rw [hα0, isDecomp_def, map_zero] at hα
    have h1 := congrArg (fun z : VertexChain (Fin 3) ℤ 1 ↦ z edge01) hα.symm
    simp [cycle3Neg, edge01, edge12, edge02, Finsupp.add_apply] at h1
  omega

/-- Concrete intended-domain witness of Theorem 4 (`volZ_connectedSum`): gluing `cycle3Pos` and
`cycle3Neg` along the shared edge `[0, 1]` yields a `4`-cycle with `V_ℤ = 1 + 1 = 2`. -/
theorem cycle3_connectedSum_volZ_eq_two :
    ∃ (hF : edge01.1.1 ∈ cycle3Pos.complex) (hF' : edge01.1.1 ∈ cycle3Neg.complex)
      (hcancel :
        pushChain (csInl edge01).toEmbedding ℤ 1 (single edge01 (cycle3Pos.chain edge01)) +
          pushChain (csInr edge01 edge01 (Equiv.refl _)) ℤ 1
            (single edge01 (cycle3Neg.chain edge01)) = 0),
      volZ (cycle3Pos.connectedSum cycle3Neg hF hF' (Equiv.refl _) hcancel).chain = 2 := by
  have hF : edge01.1.1 ∈ cycle3Pos.complex := by
    change edge01.1.1.Nonempty ∧ edge01.1.1.card ≤ 2
    rw [edge01, mkCell1_val]
    exact ⟨by decide, by decide⟩
  have hF' : edge01.1.1 ∈ cycle3Neg.complex := by
    change edge01.1.1.Nonempty ∧ edge01.1.1.card ≤ 2
    rw [edge01, mkCell1_val]
    exact ⟨by decide, by decide⟩
  have hcancel :
      pushChain (csInl edge01).toEmbedding ℤ 1 (single edge01 (cycle3Pos.chain edge01)) +
        pushChain (csInr edge01 edge01 (Equiv.refl _)) ℤ 1
          (single edge01 (cycle3Neg.chain edge01)) = 0 := by
    have hc1 : cycle3Pos.chain edge01 = 1 := by
      simp [cycle3Pos, edge01, edge12, edge02, Finsupp.add_apply]
    have hc2 : cycle3Neg.chain edge01 = -1 := by
      simp [cycle3Neg, edge01, edge12, edge02, Finsupp.add_apply]
    rw [hc1, hc2, pushChain_orderEmbedding_single, pushChain_single,
      csInr_map_facet edge01 edge01 (Equiv.refl _)]
    have hsign : embSign (csInr edge01 edge01 (Equiv.refl _)) edge01 = 1 := by
      rw [embSign_def]
      have hmono : Monotone
          (csInr edge01 edge01 (Equiv.refl _) ∘ edge01.1.1.orderEmbOfFin edge01.2) := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hmem_i := Finset.orderEmbOfFin_mem edge01.1.1 edge01.2 i
          have hmem_j := Finset.orderEmbOfFin_mem edge01.1.1 edge01.2 j
          rw [Function.comp_apply, Function.comp_apply,
            csInr_apply_mem edge01 edge01 (Equiv.refl _) hmem_i,
            csInr_apply_mem edge01 edge01 (Equiv.refl _) hmem_j]
          exact (csInl edge01).le_iff_le.mpr
            (le_of_lt ((edge01.1.1.orderEmbOfFin edge01.2).strictMono hlt))
      rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl, Units.val_one]
    rw [hsign]
    ext c; simp
  refine ⟨hF, hF', hcancel, ?_⟩
  rw [volZ_connectedSum, cycle3Pos_volZ_eq_one, cycle3Neg_volZ_eq_one]

end ConnectedSumCycle3Example

end Papers.arxiv_2404_01279
