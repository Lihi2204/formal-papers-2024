module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Prince, "The Birational Geometry of
   Ceva's Theorem", arXiv:2406.08378, https://arxiv.org/abs/2406.08378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_08378.ProjectiveSimplex

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Projective Ceva Theorems and Rank-1 Matrix Completion

Formalization of the higher-dimensional extensions of Ceva's theorem and the rank-1 matrix
completion characterization from Section "Extensions of Ceva's theorem" of Thomas Prince's
*The Birational Geometry of Ceva's Theorem* (`arXiv:2406.08378`).

Working over an arbitrary field `K`, we formalize:

1. **The `k = 1` case on coordinate lines**: the cevian hyperplane
   `cevianHyperplane K n i j hij Q` spanned by a point `Q` on the coordinate line `⟨i, j⟩` and
   the opposite coordinate face `⟨{i, j}ᶜ⟩`, its homogeneous equation
   `mk_mem_cevianHyperplane_iff`, and the concurrency equivalence (`higher_ceva_k_one`,
   `higher_ceva_k_one_proj`, `higher_ceva_k_one_coords`) via triple ratio identities.
2. **Partial Ceva matrices and specified `2 × 2` minors**: the parameter type `SubsetCard n k`
   of `(k + 1)`-element subsets of `Fin (n + 1)`, the nonvanishing tuple locus
   `nonvanishingTupleLocus K n k`, the rational projection image `cevaProjectionImage K n k`, the
   partial matrix `cevaPartialMatrix K n k P` with `Option K` entries, and the vanishing locus
   predicate `HasVanishingSpecifiedMinors K n k P` together with row-rescaling invariance
   (`hasVanishingSpecifiedMinors_iff_of_reps`).
3. **Characterization of the projection image for `k > 1`**: equality of
   `cevaProjectionImage K n k` with the vanishing locus of all specified `2 × 2` minors inside
   `nonvanishingTupleLocus K n k` (`cevaProjectionImage_eq_vanishingLocus_minors`).
4. **Rank-1 matrix completion**: for `1 ≤ k` and `k < n`, membership of a tuple in
   `cevaProjectionImage K n k` holds if and only if its partial Ceva matrix admits a completion
   of rank `1` (`mem_cevaProjectionImage_iff_exists_rankOne_completion`).
5. **Low-dimensional examples and sharpness witnesses**: explicit form of `M_{2,1}`
   (`cevaPartialMatrix_two_one`), failure of the `2 × 2` minor characterization at `k = 1`
   (`not_cevaProjectionImage_eq_vanishingLocus_minors_one`), and explicit `ℚ`-rational
   membership and non-membership witnesses for `n = 3, k = 2`
   (`exists_cevaProjectionImage_witness_fin_four`,
   `exists_notMem_cevaProjectionImage_witness_fin_four`).

## Main declarations

- `Papers.arxiv_2406_08378.pairFinset`, `Papers.arxiv_2406_08378.pairFinset_card`,
  `Papers.arxiv_2406_08378.cevianHyperplane`,
  `Papers.arxiv_2406_08378.mk_mem_cevianHyperplane_iff`
- `Papers.arxiv_2406_08378.higher_ceva_k_one`,
  `Papers.arxiv_2406_08378.higher_ceva_k_one_proj`,
  `Papers.arxiv_2406_08378.higher_ceva_k_one_coords`
- `Papers.arxiv_2406_08378.SubsetCard`, `Papers.arxiv_2406_08378.nonvanishingTupleLocus`,
  `Papers.arxiv_2406_08378.cevaProjectionImage`,
  `Papers.arxiv_2406_08378.cevaPartialMatrix`,
  `Papers.arxiv_2406_08378.HasVanishingSpecifiedMinors`,
  `Papers.arxiv_2406_08378.hasVanishingSpecifiedMinors_iff_of_reps`
- `Papers.arxiv_2406_08378.cevaProjectionImage_eq_vanishingLocus_minors`
- `Papers.arxiv_2406_08378.mem_cevaProjectionImage_iff_exists_rankOne_completion`
- `Papers.arxiv_2406_08378.cevaPartialMatrix_two_one`,
  `Papers.arxiv_2406_08378.not_cevaProjectionImage_eq_vanishingLocus_minors_one`,
  `Papers.arxiv_2406_08378.exists_cevaProjectionImage_witness_fin_four`,
  `Papers.arxiv_2406_08378.exists_notMem_cevaProjectionImage_witness_fin_four`

## Source correspondence

Formalizes Section "Extensions of Ceva's theorem" of `arXiv:2406.08378` (Thomas Prince, *The
Birational Geometry of Ceva's Theorem*):

- Concurrency of cevian hyperplanes in the `k = 1` case: `pairFinset`, `pairFinset_card`,
  `cevianHyperplane`, `mk_mem_cevianHyperplane_iff`, `higher_ceva_k_one`,
  `higher_ceva_k_one_proj`, `higher_ceva_k_one_coords`.
- Partial Ceva matrix `M_{n,k}`, open torus `U`, projection image `V`, and specified `2 × 2`
  minors: `SubsetCard`, `nonvanishingTupleLocus`, `cevaProjectionImage`, `cevaPartialMatrix`,
  `HasVanishingSpecifiedMinors`, `hasVanishingSpecifiedMinors_iff_of_reps`.
- Explicit partial matrix `M_{2,1}`: `cevaPartialMatrix_two_one`.
- Vanishing locus of specified `2 × 2` minors for `k > 1`:
  `cevaProjectionImage_eq_vanishingLocus_minors`.
- Rank-1 matrix completion equivalence: `mem_cevaProjectionImage_iff_exists_rankOne_completion`.
- Sharpness at `k = 1` and concrete `n = 3, k = 2` witnesses over `ℚ`:
  `not_cevaProjectionImage_eq_vanishingLocus_minors_one`,
  `exists_cevaProjectionImage_witness_fin_four`,
  `exists_notMem_cevaProjectionImage_witness_fin_four`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2406_08378

/-! ### Coordinate and Projective Helpers -/

/-- A 2-vector `![a₀, a₁]` is nonzero whenever its first coordinate `a₀` is nonzero. -/
lemma vec2_ne_zero_of_fst {K : Type*} [Field K] {a₀ a₁ : K} (h : a₀ ≠ 0) :
    ![a₀, a₁] ≠ 0 := by
  intro h0
  exact h (congr_fun h0 0)

private lemma vec2_ne_zero_iff {K : Type*} [Field K] (a₀ a₁ : K) :
    ![a₀, a₁] ≠ 0 ↔ a₀ ≠ 0 ∨ a₁ ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    exact h (by ext r; fin_cases r <;> simp [h0.1, h0.2])
  · rintro (h | h)
    · exact vec2_ne_zero_of_fst h
    · exact fun h0 ↦ h (congr_fun h0 1)

private lemma rep_mk_apply {K : Type*} [Field K] {α : Type*} (v : α → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ r, (Projectivization.mk K v hv).rep r = c * v r := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨(u : K), Units.ne_zero u, fun r ↦ congr_fun hu.symm r⟩

private lemma rep_mk_vec2_ne_zero {K : Type*} [Field K] {a₀ a₁ : K}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (h : ![a₀, a₁] ≠ 0) (r : Fin 2) :
    (Projectivization.mk K ![a₀, a₁] h).rep r ≠ 0 := by
  obtain ⟨c, hc, hrep⟩ := rep_mk_apply ![a₀, a₁] h
  rw [hrep r]
  fin_cases r
  · exact mul_ne_zero hc ha₀
  · exact mul_ne_zero hc ha₁

private lemma rep_mk_vec3_ne_zero {K : Type*} [Field K] {a₀ a₁ a₂ : K}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h : ![a₀, a₁, a₂] ≠ 0) (r : Fin 3) :
    (Projectivization.mk K ![a₀, a₁, a₂] h).rep r ≠ 0 := by
  obtain ⟨c, hc, hrep⟩ := rep_mk_apply ![a₀, a₁, a₂] h
  rw [hrep r]
  fin_cases r
  · exact mul_ne_zero hc ha₀
  · exact mul_ne_zero hc ha₁
  · exact mul_ne_zero hc ha₂

private lemma mk_vec2_eq_mk_vec2_iff {K : Type*} [Field K] {a₀ a₁ b₀ b₁ : K}
    (ha : ![a₀, a₁] ≠ 0) (hb : ![b₀, b₁] ≠ 0) :
    Projectivization.mk K ![a₀, a₁] ha = Projectivization.mk K ![b₀, b₁] hb ↔
      a₀ * b₁ = a₁ * b₀ := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c * b₀ = a₀ := congr_fun hc 0
    have hc1 : c * b₁ = a₁ := congr_fun hc 1
    rw [← hc0, ← hc1]
    ring
  · intro h
    rcases (vec2_ne_zero_iff a₀ a₁).mp ha with ha0 | ha1
    · have hb0 : b₀ ≠ 0 := by
        intro hb0
        have hb1 : b₁ = 0 := (mul_eq_zero.mp (by rw [h, hb0, mul_zero])).resolve_left ha0
        exact hb (by ext r; fin_cases r <;> simp [hb0, hb1])
      refine ⟨a₀ / b₀, ?_⟩
      ext r
      fin_cases r
      · exact div_mul_cancel₀ a₀ hb0
      · change (a₀ / b₀) * b₁ = a₁
        rw [div_mul_eq_mul_div, h, mul_div_cancel_right₀ a₁ hb0]
    · have hb1 : b₁ ≠ 0 := by
        intro hb1
        have hb0 : b₀ = 0 := (mul_eq_zero.mp (by rw [← h, hb1, mul_zero])).resolve_left ha1
        exact hb (by ext r; fin_cases r <;> simp [hb0, hb1])
      refine ⟨a₁ / b₁, ?_⟩
      ext r
      fin_cases r
      · change (a₁ / b₁) * b₀ = a₀
        rw [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ a₀ hb1]
      · exact div_mul_cancel₀ a₁ hb1

private lemma mk_eq_mk_vec2_rep {K : Type*} [Field K] (Q : ℙ K (Fin 2 → K))
    (hQ : ![Q.rep 0, Q.rep 1] ≠ 0) :
    Projectivization.mk K ![Q.rep 0, Q.rep 1] hQ = Q := by
  have hrep : (![Q.rep 0, Q.rep 1] : Fin 2 → K) = Q.rep := by
    ext r
    fin_cases r <;> rfl
  conv_rhs => rw [← Projectivization.mk_rep Q]
  exact (Projectivization.mk_eq_mk_iff' K _ _ hQ Q.rep_ne_zero).mpr ⟨1, by rw [one_smul, hrep]⟩

private lemma matrix_rank_eq_one_iff {K : Type*} [Field K] {α β : Type*}
    [Finite α] [Fintype β] (A : Matrix α β K) :
    A.rank = 1 ↔
      ∃ (r : α → K) (x : β → K), r ≠ 0 ∧ x ≠ 0 ∧ ∀ i j, A i j = r i * x j := by
  rw [Matrix.rank_eq_finrank_span_row]
  constructor
  · intro h
    obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp h
    have hrow : ∀ i : α, ∃ c : K, c • v = ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
      fun i ↦ hv_span ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    choose r hr using hrow
    have hx : v.1 ≠ 0 := Subtype.coe_injective.ne hv_ne
    have hr0 : r ≠ 0 := by
      intro hr0
      have hspan0 : Submodule.span K (Set.range A.row) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        have hri : r i • v.1 = A.row i := congrArg Subtype.val (hr i)
        rw [← hri, hr0, Pi.zero_apply, zero_smul]
      have hv_bot : v.1 ∈ (⊥ : Submodule K (β → K)) := hspan0 ▸ v.2
      exact hv_ne (Subtype.ext hv_bot)
    exact ⟨r, v.1, hr0, hx, fun i j ↦ (congr_fun (congrArg Subtype.val (hr i)) j).symm⟩
  · rintro ⟨r, x, hr0, hx0, hA⟩
    have hrow : ∀ i : α, A.row i = r i • x := fun i ↦ funext fun j ↦ hA i j
    have hle : Submodule.span K (Set.range A.row) ≤ K ∙ x := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hrow i]
      exact Submodule.mem_span_singleton.mpr ⟨r i, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr0
    have hx_mem : x ∈ Submodule.span K (Set.range A.row) := by
      have h1 : (r i₀)⁻¹ • A.row i₀ = x := by
        rw [hrow i₀, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
      rw [← h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, rfl⟩)
    have hge : K ∙ x ≤ Submodule.span K (Set.range A.row) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
    rw [le_antisymm hle hge, finrank_span_singleton hx0]

/-! ### Case `k = 1`: Cevian Hyperplanes and Coordinate-Line Concurrency -/

section CaseKOne

/-- The two-element coordinate index set `{i, j}` in `Fin (n + 1)`. -/
def pairFinset {n : ℕ} (i j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {i, j}

/-- Definitional unfolding of `pairFinset`. -/
theorem pairFinset_def {n : ℕ} (i j : Fin (n + 1)) :
    pairFinset i j = {i, j} :=
  rfl

/-- Membership in `pairFinset i j`. -/
@[simp]
theorem mem_pairFinset_iff {n : ℕ} {i j x : Fin (n + 1)} :
    x ∈ pairFinset i j ↔ x = i ∨ x = j := by
  simp [pairFinset]

/-- When `i < j`, `pairFinset i j` has cardinality `1 + 1`. -/
theorem pairFinset_card {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    (pairFinset i j).card = 1 + 1 :=
  Finset.card_pair hij.ne

private lemma orderIsoOfFin_pairFinset {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    ((pairFinset i j).orderIsoOfFin (pairFinset_card hij) 0).1 = i ∧
      ((pairFinset i j).orderIsoOfFin (pairFinset_card hij) 1).1 = j := by
  set e := (pairFinset i j).orderIsoOfFin (pairFinset_card hij)
  have h0 : (e 0).1 = i ∨ (e 0).1 = j := mem_pairFinset_iff.mp (e 0).2
  have h1 : (e 1).1 = i ∨ (e 1).1 = j := mem_pairFinset_iff.mp (e 1).2
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · rw [h0, h1] at hlt
    exact absurd hlt (lt_irrefl i)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt
    exact absurd (hij.trans hlt) (lt_irrefl i)
  · rw [h0, h1] at hlt
    exact absurd hlt (lt_irrefl j)

private lemma orderIsoOfFin_pairFinset_symm_left {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (hi : i ∈ pairFinset i j := mem_pairFinset_iff.mpr (Or.inl rfl)) :
    ((pairFinset i j).orderIsoOfFin (pairFinset_card hij)).symm ⟨i, hi⟩ = 0 := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (orderIsoOfFin_pairFinset hij).1.symm

private lemma orderIsoOfFin_pairFinset_symm_right {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (hj : j ∈ pairFinset i j := mem_pairFinset_iff.mpr (Or.inr rfl)) :
    ((pairFinset i j).orderIsoOfFin (pairFinset_card hij)).symm ⟨j, hj⟩ = 1 := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (orderIsoOfFin_pairFinset hij).2.symm

private lemma coordProjLinearMap_pairFinset {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) (v : Fin (n + 1) → K) :
    coordProjLinearMap K n (pairFinset i j) (pairFinset_card hij) v = ![v i, v j] := by
  ext r
  fin_cases r
  · change v ((pairFinset i j).orderIsoOfFin (pairFinset_card hij) 0).1 = v i
    rw [(orderIsoOfFin_pairFinset hij).1]
  · change v ((pairFinset i j).orderIsoOfFin (pairFinset_card hij) 1).1 = v j
    rw [(orderIsoOfFin_pairFinset hij).2]

private lemma coordEmbedLinearMap_pairFinset_left {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) (w : Fin 2 → K) :
    coordEmbedLinearMap K n (pairFinset i j) (pairFinset_card hij) w i = w 0 := by
  have hi : i ∈ pairFinset i j := mem_pairFinset_iff.mpr (Or.inl rfl)
  rw [coordEmbedLinearMap_apply_mem _ _ _ _ _ hi, orderIsoOfFin_pairFinset_symm_left hij hi]

private lemma coordEmbedLinearMap_pairFinset_right {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) (w : Fin 2 → K) :
    coordEmbedLinearMap K n (pairFinset i j) (pairFinset_card hij) w j = w 1 := by
  have hj : j ∈ pairFinset i j := mem_pairFinset_iff.mpr (Or.inr rfl)
  rw [coordEmbedLinearMap_apply_mem _ _ _ _ _ hj, orderIsoOfFin_pairFinset_symm_right hij hj]

private lemma mk_mem_coordProjDomain_pairFinset_iff {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈
        coordProjDomain K n (pairFinset i j) (pairFinset_card hij) ↔
      v i ≠ 0 ∨ v j ≠ 0 := by
  rw [mk_mem_coordProjDomain_iff, coordProjLinearMap_pairFinset hij, vec2_ne_zero_iff]

private lemma coordProj_pairFinset_mk {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (hvij : ![v i, v j] ≠ 0) :
    coordProj K n (pairFinset i j) (pairFinset_card hij) (Projectivization.mk K v hv) =
      Projectivization.mk K ![v i, v j] hvij := by
  have hvI : coordProjLinearMap K n (pairFinset i j) (pairFinset_card hij) v ≠ 0 := by
    rw [coordProjLinearMap_pairFinset hij]
    exact hvij
  rw [coordProj_mk (pairFinset_card hij) hv hvI]
  exact (Projectivization.mk_eq_mk_iff' K _ _ hvI hvij).mpr
    ⟨1, by rw [one_smul, coordProjLinearMap_pairFinset hij]⟩

/-- The cevian hyperplane spanned by a point `Q` on the coordinate line `⟨i, j⟩` (with `i < j`)
and the opposite coordinate face `⟨{i, j}ᶜ⟩`. -/
def cevianHyperplane (K : Type*) [Field K] (n : ℕ) (i j : Fin (n + 1)) (hij : i < j)
    (Q : ℙ K (Fin 2 → K)) : Projectivization.Subspace K (Fin (n + 1) → K) :=
  facePointSpan K n (pairFinset i j)ᶜ
    (coordEmbed K n (pairFinset i j) (pairFinset_card hij) Q)

/-- Definitional unfolding of `cevianHyperplane`. -/
theorem cevianHyperplane_def (K : Type*) [Field K] (n : ℕ) (i j : Fin (n + 1)) (hij : i < j)
    (Q : ℙ K (Fin 2 → K)) :
    cevianHyperplane K n i j hij Q =
      facePointSpan K n (pairFinset i j)ᶜ
        (coordEmbed K n (pairFinset i j) (pairFinset_card hij) Q) :=
  rfl

/-- A point `[v]` in `ℙ K (Fin (n + 1) → K)` lies on the cevian hyperplane associated to
`[w] : ℙ K (Fin 2 → K)` on the coordinate line `⟨i, j⟩` (`i < j`) if and only if
`w 1 * v i = w 0 * v j`. -/
@[simp]
theorem mk_mem_cevianHyperplane_iff {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j)
    {v : Fin (n + 1) → K} (hv : v ≠ 0)
    {w : Fin 2 → K} (hw : w ≠ 0) :
    Projectivization.mk K v hv ∈
        cevianHyperplane K n i j hij (Projectivization.mk K w hw) ↔
      w 1 * v i = w 0 * v j := by
  set w' : Fin (n + 1) → K := coordEmbedLinearMap K n (pairFinset i j) (pairFinset_card hij) w
  have hw' : w' ≠ 0 :=
    map_zero (coordEmbedLinearMap K n (pairFinset i j) (pairFinset_card hij)) ▸
      (coordEmbedLinearMap_injective K n (pairFinset i j) (pairFinset_card hij)).ne hw
  rw [cevianHyperplane_def, coordEmbed_def, Projectivization.map_mk]
  change Projectivization.mk K v hv ∈
      facePointSpan K n (pairFinset i j)ᶜ (Projectivization.mk K w' hw') ↔ _
  rw [← Projectivization.Subspace.submodule.symm_apply_apply
      (facePointSpan K n (pairFinset i j)ᶜ (Projectivization.mk K w' hw')),
    submodule_facePointSpan, Submodule.mk_mem_projectivization_iff _ hv,
    Projectivization.submodule_mk, Submodule.mem_sup]
  have hw'i : w' i = w 0 := coordEmbedLinearMap_pairFinset_left hij w
  have hw'j : w' j = w 1 := coordEmbedLinearMap_pairFinset_right hij w
  constructor
  · rintro ⟨x, hx, u, hu, hvu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hui : u i = 0 := (mem_coordSubmodule_iff.mp hu) i
      (Finset.notMem_compl.mpr (mem_pairFinset_iff.mpr (Or.inl rfl)))
    have huj : u j = 0 := (mem_coordSubmodule_iff.mp hu) j
      (Finset.notMem_compl.mpr (mem_pairFinset_iff.mpr (Or.inr rfl)))
    have hvi : v i = c * w 0 := by
      have h := congr_fun hvu i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw'i, hui, add_zero] at h
      exact h.symm
    have hvj : v j = c * w 1 := by
      have h := congr_fun hvu j
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw'j, huj, add_zero] at h
      exact h.symm
    rw [hvi, hvj]
    ring
  · intro h
    have hpair : ∃ c : K, v i = c * w 0 ∧ v j = c * w 1 := by
      have hw01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra! h0
        exact hw (by ext r; fin_cases r <;> simp [h0.1, h0.2])
      rcases hw01 with hw0 | hw1
      · refine ⟨v i / w 0, (div_mul_cancel₀ (v i) hw0).symm, ?_⟩
        rw [div_mul_eq_mul_div, mul_comm (v i) (w 1), h, mul_div_cancel_left₀ (v j) hw0]
      · refine ⟨v j / w 1, ?_, (div_mul_cancel₀ (v j) hw1).symm⟩
        rw [div_mul_eq_mul_div, mul_comm (v j) (w 0), ← h, mul_div_cancel_left₀ (v i) hw1]
    obtain ⟨c, hvi, hvj⟩ := hpair
    refine ⟨c • w', Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w'),
      v - c • w', ?_, add_sub_cancel (c • w') v⟩
    rw [mem_coordSubmodule_iff]
    intro m hm
    rw [Finset.notMem_compl, mem_pairFinset_iff] at hm
    rcases hm with rfl | rfl
    · simp [hw'i, hvi]
    · simp [hw'j, hvj]

/-- Representative form of `mk_mem_cevianHyperplane_iff`. -/
theorem mem_cevianHyperplane_iff {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j)
    (P : ℙ K (Fin (n + 1) → K)) (Q : ℙ K (Fin 2 → K)) :
    P ∈ cevianHyperplane K n i j hij Q ↔ Q.rep 1 * P.rep i = Q.rep 0 * P.rep j := by
  simpa only [Projectivization.mk_rep] using
    mk_mem_cevianHyperplane_iff hij P.rep_ne_zero Q.rep_ne_zero

/-- Representative form of `mk_mem_cevianHyperplane_iff` for a point `P` and coordinate vector
`[w]`. -/
theorem mem_cevianHyperplane_mk_iff {K : Type*} [Field K] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j)
    (P : ℙ K (Fin (n + 1) → K)) {w : Fin 2 → K} (hw : w ≠ 0) :
    P ∈ cevianHyperplane K n i j hij (Projectivization.mk K w hw) ↔
      w 1 * P.rep i = w 0 * P.rep j := by
  simpa only [Projectivization.mk_rep] using
    mk_mem_cevianHyperplane_iff hij P.rep_ne_zero hw

/-- For a family `Pij` of points on the coordinate lines `⟨i, j⟩` with nonvanishing homogeneous
coordinates, a point `P` lies on every `cevianHyperplane K n i j hij (Pij i j hij)` if and only
if `P` lies in the domain of every `π_{i,j}` and projects to `Pij i j hij`. -/
theorem forall_mem_cevianHyperplane_iff_forall_coordProj_eq {K : Type*} [Field K] (n : ℕ)
    (Pij : ∀ i j : Fin (n + 1), i < j → ℙ K (Fin 2 → K))
    (hPij : ∀ i j (hij : i < j) r, (Pij i j hij).rep r ≠ 0)
    (P : ℙ K (Fin (n + 1) → K)) :
    (∀ i j (hij : i < j), P ∈ cevianHyperplane K n i j hij (Pij i j hij)) ↔
      ∀ i j (hij : i < j),
        P ∈ coordProjDomain K n (pairFinset i j) (pairFinset_card hij) ∧
          coordProj K n (pairFinset i j) (pairFinset_card hij) P = Pij i j hij := by
  constructor
  · intro h
    have hP_rep : ∀ m : Fin (n + 1), P.rep m ≠ 0 := by
      intro m hm
      apply P.rep_ne_zero
      ext k
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hmem := (mem_cevianHyperplane_iff hkm P (Pij k m hkm)).mp (h k m hkm)
        rw [hm, mul_zero] at hmem
        exact (mul_eq_zero.mp hmem).resolve_left (hPij k m hkm 1)
      · exact hm
      · have hmem := (mem_cevianHyperplane_iff hmk P (Pij m k hmk)).mp (h m k hmk)
        rw [hm, mul_zero] at hmem
        exact (mul_eq_zero.mp hmem.symm).resolve_left (hPij m k hmk 0)
    intro i j hij
    have hdom : P ∈ coordProjDomain K n (pairFinset i j) (pairFinset_card hij) := by
      rw [← Projectivization.mk_rep P, mk_mem_coordProjDomain_pairFinset_iff hij]
      exact Or.inl (hP_rep i)
    exact ⟨hdom, (mem_facePointSpan_opposite_iff_coordProj_eq
      (pairFinset_card hij) hdom (Pij i j hij)).mp (h i j hij)⟩
  · intro h i j hij
    exact (mem_facePointSpan_opposite_iff_coordProj_eq
      (pairFinset_card hij) (h i j hij).1 (Pij i j hij)).mpr (h i j hij).2

private lemma higher_ceva_k_one_vec {K : Type*} [Field K] (n : ℕ)
    (x₀ x₁ : ∀ i j : Fin (n + 1), i < j → K)
    (hx₀ : ∀ i j (hij : i < j), x₀ i j hij ≠ 0)
    (hx₁ : ∀ i j (hij : i < j), x₁ i j hij ≠ 0) :
    (∃ v : Fin (n + 1) → K,
      (∀ i, v i ≠ 0) ∧ ∀ i j (hij : i < j), x₁ i j hij * v i = x₀ i j hij * v j) ↔
      ∀ a b c (hab : a < b) (hbc : b < c),
        (x₀ a b hab / x₁ a b hab) * (x₀ b c hbc / x₁ b c hbc) *
          (x₁ a c (hab.trans hbc) / x₀ a c (hab.trans hbc)) = 1 := by
  constructor
  · rintro ⟨v, hv, hrel⟩ a b c hab hbc
    have hab' := hrel a b hab
    have hbc' := hrel b c hbc
    have hac' := hrel a c (hab.trans hbc)
    have h1 : x₀ a b hab / x₁ a b hab = v a / v b := by
      rw [div_eq_div_iff (hx₁ a b hab) (hv b), mul_comm (v a), hab']
    have h2 : x₀ b c hbc / x₁ b c hbc = v b / v c := by
      rw [div_eq_div_iff (hx₁ b c hbc) (hv c), mul_comm (v b), hbc']
    have h3 : x₁ a c (hab.trans hbc) / x₀ a c (hab.trans hbc) = v c / v a := by
      rw [div_eq_div_iff (hx₀ a c (hab.trans hbc)) (hv a), mul_comm (v c), hac'.symm]
    rw [h1, h2, h3]
    have hva := hv a
    have hvb := hv b
    have hvc := hv c
    field_simp
  · intro hceva
    let v : Fin (n + 1) → K := fun j ↦
      if hj : j = 0 then 1 else x₁ 0 j (Fin.pos_iff_ne_zero.mpr hj) /
        x₀ 0 j (Fin.pos_iff_ne_zero.mpr hj)
    have hv : ∀ i, v i ≠ 0 := by
      intro i
      by_cases hi : i = 0
      · simp [v, hi]
      · simp only [v, hi, ↓reduceDIte]
        exact div_ne_zero (hx₁ 0 i _) (hx₀ 0 i _)
    refine ⟨v, hv, fun i j hij ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      have hj0 : j ≠ 0 := hij.ne'
      simp only [v, ↓reduceDIte, hj0, mul_one]
      exact (mul_div_cancel₀ (x₁ 0 j hij) (hx₀ 0 j hij)).symm
    · have h0i : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
      have hj0 : j ≠ 0 := (h0i.trans hij).ne'
      have h0j : (0 : Fin (n + 1)) < j := h0i.trans hij
      have htriple := hceva 0 i j h0i hij
      have hx0_0i := hx₀ 0 i h0i
      have hx1_0i := hx₁ 0 i h0i
      have hx0_ij := hx₀ i j hij
      have hx1_ij := hx₁ i j hij
      have hx0_0j := hx₀ 0 j h0j
      have hx1_0j := hx₁ 0 j h0j
      simp only [v, hi, hj0, ↓reduceDIte]
      field_simp at htriple ⊢
      exact htriple.symm

/-- Coordinate form of the `k = 1` higher-dimensional Ceva theorem: given nonzero homogeneous
coordinates `(x₀^{i,j} : x₁^{i,j})` on every coordinate line `⟨i, j⟩` (`i < j`), the
corresponding cevian hyperplanes concur at a point of `ℙ K (Fin (n + 1) → K)` if and only if
the triple ratio identity holds for all `a < b < c`. -/
theorem higher_ceva_k_one_coords {K : Type*} [Field K] (n : ℕ)
    (x₀ x₁ : ∀ i j : Fin (n + 1), i < j → K)
    (hx₀ : ∀ i j (hij : i < j), x₀ i j hij ≠ 0)
    (hx₁ : ∀ i j (hij : i < j), x₁ i j hij ≠ 0) :
    (∃ P : ℙ K (Fin (n + 1) → K),
      ∀ i j (hij : i < j),
        P ∈ cevianHyperplane K n i j hij
          (Projectivization.mk K ![x₀ i j hij, x₁ i j hij]
            (vec2_ne_zero_of_fst (hx₀ i j hij)))) ↔
      ∀ a b c (hab : a < b) (hbc : b < c),
        (x₀ a b hab / x₁ a b hab) * (x₀ b c hbc / x₁ b c hbc) *
          (x₁ a c (hab.trans hbc) / x₀ a c (hab.trans hbc)) = 1 := by
  rw [← higher_ceva_k_one_vec n x₀ x₁ hx₀ hx₁]
  constructor
  · rintro ⟨P, hP⟩
    have hP_rep : ∀ m : Fin (n + 1), P.rep m ≠ 0 := by
      intro m hm
      apply P.rep_ne_zero
      ext k
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hmem := (mem_cevianHyperplane_mk_iff hkm P
          (vec2_ne_zero_of_fst (hx₀ k m hkm))).mp (hP k m hkm)
        rw [hm, mul_zero] at hmem
        exact (mul_eq_zero.mp hmem).resolve_left (hx₁ k m hkm)
      · exact hm
      · have hmem := (mem_cevianHyperplane_mk_iff hmk P
          (vec2_ne_zero_of_fst (hx₀ m k hmk))).mp (hP m k hmk)
        rw [hm, mul_zero] at hmem
        exact (mul_eq_zero.mp hmem.symm).resolve_left (hx₀ m k hmk)
    exact ⟨P.rep, hP_rep, fun i j hij ↦
      (mem_cevianHyperplane_mk_iff hij P (vec2_ne_zero_of_fst (hx₀ i j hij))).mp (hP i j hij)⟩
  · rintro ⟨v, hv, hrel⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hv 0 (congr_fun h0 0)
    refine ⟨Projectivization.mk K v hv0, fun i j hij ↦ ?_⟩
    rw [mk_mem_cevianHyperplane_iff hij hv0 (vec2_ne_zero_of_fst (hx₀ i j hij))]
    exact hrel i j hij

/-- Higher-dimensional Ceva theorem for `k = 1` (hyperplane concurrency formulation): given points
`Pij` with nonvanishing coordinates on each coordinate line `⟨i, j⟩` (`i < j`), the cevian
hyperplanes through `Pij` and the opposite coordinate faces concur at a point of
`ℙ K (Fin (n + 1) → K)` if and only if the triple ratio identity holds for all `a < b < c`. -/
theorem higher_ceva_k_one {K : Type*} [Field K] (n : ℕ)
    (Pij : ∀ i j : Fin (n + 1), i < j → ℙ K (Fin 2 → K))
    (hPij : ∀ i j (hij : i < j) r, (Pij i j hij).rep r ≠ 0) :
    (∃ P : ℙ K (Fin (n + 1) → K),
      ∀ i j (hij : i < j), P ∈ cevianHyperplane K n i j hij (Pij i j hij)) ↔
      ∀ a b c (hab : a < b) (hbc : b < c),
        ((Pij a b hab).rep 0 / (Pij a b hab).rep 1) *
          ((Pij b c hbc).rep 0 / (Pij b c hbc).rep 1) *
          ((Pij a c (hab.trans hbc)).rep 1 / (Pij a c (hab.trans hbc)).rep 0) = 1 := by
  have hmk : ∀ i j (hij : i < j),
      Projectivization.mk K ![(Pij i j hij).rep 0, (Pij i j hij).rep 1]
        (vec2_ne_zero_of_fst (hPij i j hij 0)) = Pij i j hij :=
    fun i j hij ↦ mk_eq_mk_vec2_rep (Pij i j hij) (vec2_ne_zero_of_fst (hPij i j hij 0))
  simpa only [hmk] using
    higher_ceva_k_one_coords n
      (fun i j hij ↦ (Pij i j hij).rep 0)
      (fun i j hij ↦ (Pij i j hij).rep 1)
      (fun i j hij ↦ hPij i j hij 0)
      (fun i j hij ↦ hPij i j hij 1)

/-- Higher-dimensional Ceva theorem for `k = 1` (coordinate projection formulation): given points
`Pij` with nonvanishing coordinates on each coordinate line `⟨i, j⟩` (`i < j`), there exists a
single point `P : ℙ K (Fin (n + 1) → K)` in the domain of every `π_{i,j}` projecting to `Pij`
if and only if the triple ratio identity holds for all `a < b < c`. -/
theorem higher_ceva_k_one_proj {K : Type*} [Field K] (n : ℕ)
    (Pij : ∀ i j : Fin (n + 1), i < j → ℙ K (Fin 2 → K))
    (hPij : ∀ i j (hij : i < j) r, (Pij i j hij).rep r ≠ 0) :
    (∃ P : ℙ K (Fin (n + 1) → K),
      ∀ i j (hij : i < j),
        P ∈ coordProjDomain K n (pairFinset i j) (pairFinset_card hij) ∧
          coordProj K n (pairFinset i j) (pairFinset_card hij) P = Pij i j hij) ↔
      ∀ a b c (hab : a < b) (hbc : b < c),
        ((Pij a b hab).rep 0 / (Pij a b hab).rep 1) *
          ((Pij b c hbc).rep 0 / (Pij b c hbc).rep 1) *
          ((Pij a c (hab.trans hbc)).rep 1 / (Pij a c (hab.trans hbc)).rep 0) = 1 := by
  rw [← higher_ceva_k_one n Pij hPij]
  exact exists_congr
    (fun P ↦ (forall_mem_cevianHyperplane_iff_forall_coordProj_eq n Pij hPij P).symm)

end CaseKOne

/-! ### Partial Ceva Matrices and Specified `2 × 2` Minors -/

section PartialMatricesAndMinors

/-- The finite type of `(k + 1)`-element subsets of `Fin (n + 1)`. -/
abbrev SubsetCard (n k : ℕ) : Type :=
  { I : Finset (Fin (n + 1)) // I.card = k + 1 }

/-- The cardinality of `SubsetCard n k` is `Nat.choose (n + 1) (k + 1)`. -/
theorem card_subsetCard (n k : ℕ) :
    Fintype.card (SubsetCard n k) = Nat.choose (n + 1) (k + 1) := by
  simp [Fintype.card_finset_len]

/-- The open torus `U ⊂ ∏_I ℙᵏ` of tuples of points whose homogeneous coordinates are all
nonzero. -/
def nonvanishingTupleLocus (K : Type*) [Field K] (n k : ℕ) :
    Set (SubsetCard n k → ℙ K (Fin (k + 1) → K)) :=
  { P | ∀ I r, (P I).rep r ≠ 0 }

/-- Definitional unfolding of `nonvanishingTupleLocus`. -/
theorem nonvanishingTupleLocus_def (K : Type*) [Field K] (n k : ℕ) :
    nonvanishingTupleLocus K n k = { P | ∀ I r, (P I).rep r ≠ 0 } :=
  rfl

/-- Membership in `nonvanishingTupleLocus K n k`. -/
@[simp]
theorem mem_nonvanishingTupleLocus_iff {K : Type*} [Field K] {n k : ℕ}
    {P : SubsetCard n k → ℙ K (Fin (k + 1) → K)} :
    P ∈ nonvanishingTupleLocus K n k ↔ ∀ I r, (P I).rep r ≠ 0 :=
  Iff.rfl

/-- The locus `V ⊂ U` of tuples in `nonvanishingTupleLocus K n k` realized as the coordinate
projections `(π_I(P))_I` of a single point `P : ℙ K (Fin (n + 1) → K)`. -/
def cevaProjectionImage (K : Type*) [Field K] (n k : ℕ) :
    Set (SubsetCard n k → ℙ K (Fin (k + 1) → K)) :=
  { Q ∈ nonvanishingTupleLocus K n k |
    ∃ P : ℙ K (Fin (n + 1) → K),
      ∀ I : SubsetCard n k,
        P ∈ coordProjDomain K n I.1 I.2 ∧ coordProj K n I.1 I.2 P = Q I }

/-- Definitional unfolding of `cevaProjectionImage`. -/
theorem cevaProjectionImage_def (K : Type*) [Field K] (n k : ℕ) :
    cevaProjectionImage K n k =
      { Q ∈ nonvanishingTupleLocus K n k |
        ∃ P : ℙ K (Fin (n + 1) → K),
          ∀ I : SubsetCard n k,
            P ∈ coordProjDomain K n I.1 I.2 ∧ coordProj K n I.1 I.2 P = Q I } :=
  rfl

/-- Membership in `cevaProjectionImage K n k`. -/
@[simp]
theorem mem_cevaProjectionImage_iff {K : Type*} [Field K] {n k : ℕ}
    {Q : SubsetCard n k → ℙ K (Fin (k + 1) → K)} :
    Q ∈ cevaProjectionImage K n k ↔
      Q ∈ nonvanishingTupleLocus K n k ∧
        ∃ P : ℙ K (Fin (n + 1) → K),
          ∀ I : SubsetCard n k,
            P ∈ coordProjDomain K n I.1 I.2 ∧ coordProj K n I.1 I.2 P = Q I :=
  Iff.rfl

/-- The partial `(n + 1).choose (k + 1) × (n + 1)` Ceva matrix `M_{n,k}` associated to a tuple
`P : SubsetCard n k → ℙ K (Fin (k + 1) → K)`, whose `(I, j)` entry is `some x^I_j` when `j ∈ I`
and `none` otherwise. -/
noncomputable def cevaPartialMatrix (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K)) :
    Matrix (SubsetCard n k) (Fin (n + 1)) (Option K) :=
  Matrix.of fun I j ↦
    if hj : j ∈ I.1 then
      some ((P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩))
    else
      none

/-- Definitional unfolding of `cevaPartialMatrix`. -/
theorem cevaPartialMatrix_def (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K)) :
    cevaPartialMatrix K n k P =
      Matrix.of fun I j ↦
        if hj : j ∈ I.1 then
          some ((P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩))
        else
          none :=
  rfl

/-- Evaluating `cevaPartialMatrix K n k P` at `(I, j)` when `j ∈ I.1`. -/
@[simp]
theorem cevaPartialMatrix_apply_mem (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K))
    (I : SubsetCard n k) {j : Fin (n + 1)} (hj : j ∈ I.1) :
    cevaPartialMatrix K n k P I j =
      some ((P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩)) := by
  simp [cevaPartialMatrix, hj]

/-- Evaluating `cevaPartialMatrix K n k P` at `(I, j)` when `j ∉ I.1`. -/
@[simp]
theorem cevaPartialMatrix_apply_notMem (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K))
    (I : SubsetCard n k) {j : Fin (n + 1)} (hj : j ∉ I.1) :
    cevaPartialMatrix K n k P I j = none := by
  simp [cevaPartialMatrix, hj]

/-- Predicate asserting that every `2 × 2` minor of `cevaPartialMatrix K n k P` containing no
unspecified (`none`) entries vanishes. -/
def HasVanishingSpecifiedMinors (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K)) : Prop :=
  ∀ (I J : SubsetCard n k) (i j : Fin (n + 1))
    (hiI : i ∈ I.1) (hjI : j ∈ I.1) (hiJ : i ∈ J.1) (hjJ : j ∈ J.1),
    (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) *
        (P J).rep ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩) -
      (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) *
        (P J).rep ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩) = 0

/-- Definitional unfolding of `HasVanishingSpecifiedMinors`. -/
theorem hasVanishingSpecifiedMinors_def (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K)) :
    HasVanishingSpecifiedMinors K n k P ↔
      ∀ (I J : SubsetCard n k) (i j : Fin (n + 1))
        (hiI : i ∈ I.1) (hjI : j ∈ I.1) (hiJ : i ∈ J.1) (hjJ : j ∈ J.1),
        (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) *
            (P J).rep ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩) -
          (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) *
            (P J).rep ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩) = 0 :=
  Iff.rfl

private lemma eq_of_cevaPartialMatrix_eq_some {K : Type*} [Field K] {n k : ℕ}
    {P : SubsetCard n k → ℙ K (Fin (k + 1) → K)} {I : SubsetCard n k} {j : Fin (n + 1)} {a : K}
    (h : cevaPartialMatrix K n k P I j = some a) :
    ∃ hj : j ∈ I.1, (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩) = a := by
  by_cases hj : j ∈ I.1
  · rw [cevaPartialMatrix_apply_mem K n k P I hj, Option.some.injEq] at h
    exact ⟨hj, h⟩
  · rw [cevaPartialMatrix_apply_notMem K n k P I hj] at h
    cases h

/-- Formulation of `HasVanishingSpecifiedMinors` directly in terms of specified (`some`) entries
of `cevaPartialMatrix K n k P` and `2 × 2` matrix determinants. -/
theorem hasVanishingSpecifiedMinors_iff_partialMatrix (K : Type*) [Field K] (n k : ℕ)
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K)) :
    HasVanishingSpecifiedMinors K n k P ↔
      ∀ (I J : SubsetCard n k) (i j : Fin (n + 1)) (a b c d : K),
        cevaPartialMatrix K n k P I i = some a →
        cevaPartialMatrix K n k P I j = some b →
        cevaPartialMatrix K n k P J i = some c →
        cevaPartialMatrix K n k P J j = some d →
        Matrix.det (Matrix.of (fun r s : Fin 2 ↦
          if r = 0 then (if s = 0 then a else b) else (if s = 0 then c else d))) = 0 := by
  constructor
  · intro hmin I J i j a b c d ha hb hc hd
    obtain ⟨hiI, rfl⟩ := eq_of_cevaPartialMatrix_eq_some ha
    obtain ⟨hjI, rfl⟩ := eq_of_cevaPartialMatrix_eq_some hb
    obtain ⟨hiJ, rfl⟩ := eq_of_cevaPartialMatrix_eq_some hc
    obtain ⟨hjJ, rfl⟩ := eq_of_cevaPartialMatrix_eq_some hd
    rw [Matrix.det_fin_two]
    exact hmin I J i j hiI hjI hiJ hjJ
  · intro hdet I J i j hiI hjI hiJ hjJ
    have h := hdet I J i j _ _ _ _
      (cevaPartialMatrix_apply_mem K n k P I hiI)
      (cevaPartialMatrix_apply_mem K n k P I hjI)
      (cevaPartialMatrix_apply_mem K n k P J hiJ)
      (cevaPartialMatrix_apply_mem K n k P J hjJ)
    rw [Matrix.det_fin_two] at h
    exact h

/-- `HasVanishingSpecifiedMinors` is invariant under arbitrary nonzero row rescalings
`c I ≠ 0`. -/
theorem hasVanishingSpecifiedMinors_iff_of_reps {K : Type*} [Field K] {n k : ℕ}
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K))
    (x : SubsetCard n k → Fin (k + 1) → K)
    (c : SubsetCard n k → K) (hc : ∀ I, c I ≠ 0)
    (hrep : ∀ I, (P I).rep = c I • x I) :
    HasVanishingSpecifiedMinors K n k P ↔
      ∀ (I J : SubsetCard n k) (i j : Fin (n + 1))
        (hiI : i ∈ I.1) (hjI : j ∈ I.1) (hiJ : i ∈ J.1) (hjJ : j ∈ J.1),
        x I ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩) -
          x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩) = 0 := by
  refine forall_congr' fun I ↦ forall_congr' fun J ↦ forall_congr' fun i ↦
    forall_congr' fun j ↦ forall_congr' fun hiI ↦ forall_congr' fun hjI ↦
      forall_congr' fun hiJ ↦ forall_congr' fun hjJ ↦ ?_
  rw [congr_fun (hrep I) _, congr_fun (hrep I) _, congr_fun (hrep J) _, congr_fun (hrep J) _]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hfactor :
      (c I * x I ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩)) *
          (c J * x J ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩)) -
        (c I * x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩)) *
          (c J * x J ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩)) =
      (c I * c J) *
        (x I ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩) -
          x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩)) := by
    ring
  rw [hfactor, mul_eq_zero, or_iff_right (mul_ne_zero (hc I) (hc J))]

/-- Evaluation of `HasVanishingSpecifiedMinors` on any choice of homogeneous coordinate
representatives `x I` with `Projectivization.mk K (x I) hxI = P I`. -/
theorem hasVanishingSpecifiedMinors_iff_of_mk {K : Type*} [Field K] {n k : ℕ}
    (P : SubsetCard n k → ℙ K (Fin (k + 1) → K))
    (x : SubsetCard n k → Fin (k + 1) → K)
    (hx : ∀ I, ∃ hxI : x I ≠ 0, Projectivization.mk K (x I) hxI = P I) :
    HasVanishingSpecifiedMinors K n k P ↔
      ∀ (I J : SubsetCard n k) (i j : Fin (n + 1))
        (hiI : i ∈ I.1) (hjI : j ∈ I.1) (hiJ : i ∈ J.1) (hjJ : j ∈ J.1),
        x I ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨j, hjJ⟩) -
          x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) *
            x J ((J.1.orderIsoOfFin J.2).symm ⟨i, hiJ⟩) = 0 := by
  have hunit : ∀ I : SubsetCard n k, ∃ u : Kˣ, (P I).rep = (u : K) • x I := by
    intro I
    obtain ⟨hxI, hmk⟩ := hx I
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (x I) hxI
    rw [hmk] at hu
    exact ⟨u, hu.symm⟩
  choose u hu using hunit
  exact hasVanishingSpecifiedMinors_iff_of_reps P x (fun I ↦ (u I : K))
    (fun I ↦ Units.ne_zero (u I)) hu

end PartialMatricesAndMinors

/-! ### Characterization of `V` for `k > 1` via Vanishing `2 × 2` Minors -/

section VanishingLocusMinors

private lemma coordProj_pairFinset_coordEmbed {K : Type*} [Field K] {n k : ℕ}
    (I : SubsetCard n k) {i j : Fin (n + 1)} (hij : i < j)
    (hiI : i ∈ I.1) (hjI : j ∈ I.1)
    (A : ℙ K (Fin (k + 1) → K))
    (hAij : ![A.rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩),
      A.rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩)] ≠ 0) :
    coordProj K n (pairFinset i j) (pairFinset_card hij) (coordEmbed K n I.1 I.2 A) =
      Projectivization.mk K
        ![A.rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩),
          A.rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩)] hAij := by
  set w : Fin (n + 1) → K := coordEmbedLinearMap K n I.1 I.2 A.rep
  have hw : w ≠ 0 :=
    map_zero (coordEmbedLinearMap K n I.1 I.2) ▸
      (coordEmbedLinearMap_injective K n I.1 I.2).ne A.rep_ne_zero
  have hwi : w i = A.rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩) :=
    coordEmbedLinearMap_apply_mem K n I.1 I.2 A.rep hiI
  have hwj : w j = A.rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩) :=
    coordEmbedLinearMap_apply_mem K n I.1 I.2 A.rep hjI
  have hwij : ![w i, w j] ≠ 0 := by rwa [hwi, hwj]
  conv_lhs => rw [← Projectivization.mk_rep A, coordEmbed_def, Projectivization.map_mk]
  change coordProj K n (pairFinset i j) (pairFinset_card hij)
    (Projectivization.mk K w hw) = _
  rw [coordProj_pairFinset_mk hij hw hwij]
  exact (Projectivization.mk_eq_mk_iff' K _ _ hwij hAij).mpr
    ⟨1, by ext r; fin_cases r <;> simp [hwi, hwj]⟩

private lemma eq_of_pair_mk_eq {K : Type*} [Field K] {k : ℕ}
    (A B : ℙ K (Fin (k + 1) → K))
    (hB : ∀ t, B.rep t ≠ 0)
    (hpair : ∀ r s : Fin (k + 1), r < s →
      ∃ (hA_rs : ![A.rep r, A.rep s] ≠ 0) (hB_rs : ![B.rep r, B.rep s] ≠ 0),
        Projectivization.mk K ![A.rep r, A.rep s] hA_rs =
          Projectivization.mk K ![B.rep r, B.rep s] hB_rs) :
    A = B := by
  have hA0 : A.rep 0 ≠ 0 := by
    cases k with
    | zero =>
      intro h0
      exact A.rep_ne_zero (by ext t; fin_cases t; exact h0)
    | succ m =>
      obtain ⟨hA_01, hB_01, heq⟩ := hpair 0 1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      have hmul := (mk_vec2_eq_mk_vec2_iff hA_01 hB_01).mp heq
      intro h0
      rw [h0, zero_mul] at hmul
      have hA1 : A.rep 1 = 0 := (mul_eq_zero.mp hmul.symm).resolve_right (hB 0)
      exact hA_01 (by ext r; fin_cases r <;> simp [h0, hA1])
  let u : Kˣ := Units.mk0 (A.rep 0 / B.rep 0) (div_ne_zero hA0 (hB 0))
  have hsmul : (u : K) • B.rep = A.rep := by
    ext s
    rcases eq_or_ne s 0 with rfl | hs
    · exact div_mul_cancel₀ (A.rep 0) (hB 0)
    · obtain ⟨hA_0s, hB_0s, heq⟩ := hpair 0 s (Fin.pos_iff_ne_zero.mpr hs)
      have hmul := (mk_vec2_eq_mk_vec2_iff hA_0s hB_0s).mp heq
      change (A.rep 0 / B.rep 0) * B.rep s = A.rep s
      rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ (A.rep s) (hB 0)]
  rw [← Projectivization.mk_rep B, ← Projectivization.mk_rep A]
  exact (Projectivization.mk_eq_mk_iff' K A.rep B.rep A.rep_ne_zero B.rep_ne_zero).mpr
    ⟨u, hsmul⟩

private lemma exists_subsetCard_superset_pair {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {i j : Fin (n + 1)} (hij : i < j) :
    ∃ I : SubsetCard n k, i ∈ I.1 ∧ j ∈ I.1 := by
  have hle1 : (pairFinset i j).card ≤ k + 1 := by rw [pairFinset_card hij]; omega
  have hle2 : k + 1 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by simp; omega
  obtain ⟨I, hsub, _, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ (pairFinset i j)) hle1 hle2
  exact ⟨⟨I, hcard⟩,
    hsub (mem_pairFinset_iff.mpr (Or.inl rfl)),
    hsub (mem_pairFinset_iff.mpr (Or.inr rfl))⟩

private lemma exists_subsetCard_superset_triple {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    {a b c : Fin (n + 1)} (hab : a < b) (hbc : b < c) :
    ∃ I : SubsetCard n k, a ∈ I.1 ∧ b ∈ I.1 ∧ c ∈ I.1 := by
  set T : Finset (Fin (n + 1)) := insert a (pairFinset b c)
  have ha_notMem : a ∉ pairFinset b c := by
    rw [mem_pairFinset_iff]
    rintro (rfl | rfl)
    · exact lt_irrefl a hab
    · exact lt_irrefl a (hab.trans hbc)
  have hle1 : T.card ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem ha_notMem, pairFinset_card hbc]
    omega
  have hle2 : k + 1 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by simp; omega
  obtain ⟨I, hsub, _, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hle1 hle2
  exact ⟨⟨I, hcard⟩,
    hsub (Finset.mem_insert_self a (pairFinset b c)),
    hsub (Finset.mem_insert_of_mem (mem_pairFinset_iff.mpr (Or.inl rfl))),
    hsub (Finset.mem_insert_of_mem (mem_pairFinset_iff.mpr (Or.inr rfl)))⟩

/-- For `k > 1`, the projection image `cevaProjectionImage K n k` (`V`) coincides with the
vanishing locus inside `nonvanishingTupleLocus K n k` (`U`) of all specified `2 × 2` minors of
`cevaPartialMatrix K n k P`. -/
theorem cevaProjectionImage_eq_vanishingLocus_minors (K : Type*) [Field K] (n k : ℕ)
    (hk : 1 < k) :
    cevaProjectionImage K n k =
      { P ∈ nonvanishingTupleLocus K n k | HasVanishingSpecifiedMinors K n k P } := by
  ext P
  rw [mem_cevaProjectionImage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hP_nonvan, Q, hQ⟩
    refine ⟨hP_nonvan, ?_⟩
    have hvI : ∀ I : SubsetCard n k, coordProjLinearMap K n I.1 I.2 Q.rep ≠ 0 :=
      fun I ↦ (mem_coordProjDomain_iff I.2).mp (hQ I).1
    have hmk : ∀ I : SubsetCard n k,
        Projectivization.mk K (coordProjLinearMap K n I.1 I.2 Q.rep) (hvI I) = P I := by
      intro I
      conv_rhs =>
        rw [← (hQ I).2, ← Projectivization.mk_rep Q, coordProj_mk I.2 Q.rep_ne_zero (hvI I)]
    rw [hasVanishingSpecifiedMinors_iff_of_mk P
      (fun I ↦ coordProjLinearMap K n I.1 I.2 Q.rep) (fun I ↦ ⟨hvI I, hmk I⟩)]
    intro I J i j hiI hjI hiJ hjJ
    simp only [coordProjLinearMap_apply, OrderIso.apply_symm_apply]
    ring
  · rintro ⟨hP_nonvan, hmin⟩
    refine ⟨hP_nonvan, ?_⟩
    rcases le_or_gt n k with hnk | hkn
    · rcases eq_or_lt_of_le hnk with rfl | hnk_lt
      · let I₀ : SubsetCard n n := ⟨Finset.univ, Finset.card_fin (n + 1)⟩
        refine ⟨coordEmbed K n I₀.1 I₀.2 (P I₀), fun I ↦ ?_⟩
        have hI_eq : I = I₀ := Subtype.ext (Finset.eq_univ_of_card I.1 (by simp [I.2]))
        subst hI_eq
        exact ⟨coordEmbed_mem_coordProjDomain I₀.1 I₀.2 (P I₀),
          coordProj_coordEmbed K n I₀.1 I₀.2 (P I₀)⟩
      · refine ⟨stdVertex K n 0, fun I ↦ ?_⟩
        exfalso
        have hcard := I.1.card_le_univ
        simp only [I.2, Fintype.card_fin] at hcard
        omega
    · have hk1 : 1 ≤ k := hk.le
      have hkn_le : k ≤ n := hkn.le
      let supPair : ∀ i j : Fin (n + 1), i < j →
          { I : SubsetCard n k // i ∈ I.1 ∧ j ∈ I.1 } :=
        fun i j hij ↦
          let h := exists_subsetCard_superset_pair hk1 hkn_le hij
          ⟨Classical.choose h, Classical.choose_spec h⟩
      let projPair : ∀ (I : SubsetCard n k) (i j : Fin (n + 1)), i < j →
          ℙ K (Fin 2 → K) :=
        fun I i j hij ↦
          coordProj K n (pairFinset i j) (pairFinset_card hij)
            (coordEmbed K n I.1 I.2 (P I))
      have hprojPair_eq : ∀ (I : SubsetCard n k) {i j : Fin (n + 1)} (hij : i < j)
          (hiI : i ∈ I.1) (hjI : j ∈ I.1),
          projPair I i j hij =
            Projectivization.mk K
              ![(P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩),
                (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩)]
              (vec2_ne_zero_of_fst (hP_nonvan I _)) :=
        fun I i j hij hiI hjI ↦
          coordProj_pairFinset_coordEmbed I hij hiI hjI (P I)
            (vec2_ne_zero_of_fst (hP_nonvan I _))
      have hprojPair_indep : ∀ (I J : SubsetCard n k) {i j : Fin (n + 1)} (hij : i < j),
          i ∈ I.1 → j ∈ I.1 → i ∈ J.1 → j ∈ J.1 →
          projPair I i j hij = projPair J i j hij := by
        intro I J i j hij hiI hjI hiJ hjJ
        rw [hprojPair_eq I hij hiI hjI, hprojPair_eq J hij hiJ hjJ,
          mk_vec2_eq_mk_vec2_iff]
        exact sub_eq_zero.mp (hmin I J i j hiI hjI hiJ hjJ)
      let Pij : ∀ i j : Fin (n + 1), i < j → ℙ K (Fin 2 → K) :=
        fun i j hij ↦ projPair (supPair i j hij).1 i j hij
      have hprojPair_eq_Pij : ∀ (I : SubsetCard n k) {i j : Fin (n + 1)} (hij : i < j),
          i ∈ I.1 → j ∈ I.1 → projPair I i j hij = Pij i j hij :=
        fun I i j hij hiI hjI ↦
          hprojPair_indep I (supPair i j hij).1 hij hiI hjI
            (supPair i j hij).2.1 (supPair i j hij).2.2
      have hPij_nonvan : ∀ i j (hij : i < j) r, (Pij i j hij).rep r ≠ 0 := by
        intro i j hij r
        set I := (supPair i j hij).1
        have hiI : i ∈ I.1 := (supPair i j hij).2.1
        have hjI : j ∈ I.1 := (supPair i j hij).2.2
        have hvec : ![(P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩),
            (P I).rep ((I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩)] ≠ 0 :=
          vec2_ne_zero_of_fst (hP_nonvan I _)
        have hPij_mk : Pij i j hij = Projectivization.mk K _ hvec :=
          hprojPair_eq I hij hiI hjI
        rw [hPij_mk]
        exact rep_mk_vec2_ne_zero (hP_nonvan I _) (hP_nonvan I _) hvec r
      have htriple : ∀ a b c (hab : a < b) (hbc : b < c),
          ((Pij a b hab).rep 0 / (Pij a b hab).rep 1) *
            ((Pij b c hbc).rep 0 / (Pij b c hbc).rep 1) *
            ((Pij a c (hab.trans hbc)).rep 1 / (Pij a c (hab.trans hbc)).rep 0) = 1 := by
        intro a b c hab hbc
        obtain ⟨I, haI, hbI, hcI⟩ := exists_subsetCard_superset_triple hk hkn_le hab hbc
        set R : ℙ K (Fin (n + 1) → K) := coordEmbed K n I.1 I.2 (P I)
        have hR_dom : ∀ {u v : Fin (n + 1)} (huv : u < v),
            u ∈ I.1 → v ∈ I.1 →
            R ∈ coordProjDomain K n (pairFinset u v) (pairFinset_card huv) :=
          fun {_ _} huv huI hvI ↦ coordEmbed_mem_coordProjDomain_of_forall_ne_zero
            (Finset.insert_subset_iff.mpr ⟨huI, Finset.singleton_subset_iff.mpr hvI⟩)
            (pairFinset_card huv) I.2 (hP_nonvan I)
        have hR_rel : ∀ {u v : Fin (n + 1)} (huv : u < v),
            u ∈ I.1 → v ∈ I.1 →
            (Pij u v huv).rep 1 * R.rep u = (Pij u v huv).rep 0 * R.rep v :=
          fun {u v} huv huI hvI ↦ (mem_cevianHyperplane_iff huv R (Pij u v huv)).mp
            ((mem_facePointSpan_opposite_iff_coordProj_eq (pairFinset_card huv)
              (hR_dom huv huI hvI) (Pij u v huv)).mpr (hprojPair_eq_Pij I huv huI hvI))
        have hR_rep : ∀ {u v : Fin (n + 1)} (huv : u < v),
            u ∈ I.1 → v ∈ I.1 → R.rep u ≠ 0 := by
          intro u v huv huI hvI hu0
          have hmem := hR_rel huv huI hvI
          rw [hu0, mul_zero] at hmem
          have hRv0 : R.rep v = 0 :=
            (mul_eq_zero.mp hmem.symm).resolve_left (hPij_nonvan u v huv 0)
          have hdom' := (mk_mem_coordProjDomain_pairFinset_iff huv R.rep_ne_zero).mp
            (by simpa only [Projectivization.mk_rep] using hR_dom huv huI hvI)
          exact hdom'.elim (fun h ↦ h hu0) (fun h ↦ h hRv0)
        have hRa : R.rep a ≠ 0 := hR_rep hab haI hbI
        have hRb : R.rep b ≠ 0 := hR_rep hbc hbI hcI
        have hRc : R.rep c ≠ 0 := by
          have hmem := hR_rel hbc hbI hcI
          intro hc0
          rw [hc0, mul_zero] at hmem
          exact hRb ((mul_eq_zero.mp hmem).resolve_left (hPij_nonvan b c hbc 1))
        have hab_rel := hR_rel hab haI hbI
        have hbc_rel := hR_rel hbc hbI hcI
        have hac_rel := hR_rel (hab.trans hbc) haI hcI
        have h0ab := hPij_nonvan a b hab 0
        have h1ab := hPij_nonvan a b hab 1
        have h0bc := hPij_nonvan b c hbc 0
        have h1bc := hPij_nonvan b c hbc 1
        have h0ac := hPij_nonvan a c (hab.trans hbc) 0
        have h1ac := hPij_nonvan a c (hab.trans hbc) 1
        have hprod : (Pij a b hab).rep 1 * (Pij b c hbc).rep 1 *
            (Pij a c (hab.trans hbc)).rep 0 =
            (Pij a b hab).rep 0 * (Pij b c hbc).rep 0 *
            (Pij a c (hab.trans hbc)).rep 1 := by
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hRa hRb) hRc)
          calc
            ((Pij a b hab).rep 1 * (Pij b c hbc).rep 1 *
                (Pij a c (hab.trans hbc)).rep 0) * (R.rep a * R.rep b * R.rep c)
              = ((Pij a b hab).rep 1 * R.rep a) * ((Pij b c hbc).rep 1 * R.rep b) *
                  ((Pij a c (hab.trans hbc)).rep 0 * R.rep c) := by ring
            _ = ((Pij a b hab).rep 0 * R.rep b) * ((Pij b c hbc).rep 0 * R.rep c) *
                  ((Pij a c (hab.trans hbc)).rep 1 * R.rep a) := by
                rw [hab_rel, hbc_rel, ← hac_rel]
            _ = ((Pij a b hab).rep 0 * (Pij b c hbc).rep 0 *
                (Pij a c (hab.trans hbc)).rep 1) * (R.rep a * R.rep b * R.rep c) := by ring
        field_simp
        exact hprod.symm
      obtain ⟨Q, hQ⟩ := (higher_ceva_k_one_proj n Pij hPij_nonvan).mpr htriple
      refine ⟨Q, fun I ↦ ?_⟩
      let idx0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      let idx1 : Fin (k + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hk)⟩
      let i₀ : Fin (n + 1) := (I.1.orderIsoOfFin I.2 idx0).1
      let i₁ : Fin (n + 1) := (I.1.orderIsoOfFin I.2 idx1).1
      have hi₀₁ : i₀ < i₁ :=
        (I.1.orderIsoOfFin I.2).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      have hpair_sub : pairFinset i₀ i₁ ⊆ I.1 :=
        Finset.insert_subset_iff.mpr
          ⟨(I.1.orderIsoOfFin I.2 idx0).2,
           Finset.singleton_subset_iff.mpr (I.1.orderIsoOfFin I.2 idx1).2⟩
      have hQ_dom : Q ∈ coordProjDomain K n I.1 I.2 :=
        coordProjDomain_mono hpair_sub (pairFinset_card hi₀₁) I.2 (hQ i₀ i₁ hi₀₁).1
      refine ⟨hQ_dom, ?_⟩
      set Q_I : ℙ K (Fin (k + 1) → K) := coordProj K n I.1 I.2 Q
      refine eq_of_pair_mk_eq Q_I (P I) (hP_nonvan I) fun r s hrs ↦ ?_
      let i : Fin (n + 1) := (I.1.orderIsoOfFin I.2 r).1
      let j : Fin (n + 1) := (I.1.orderIsoOfFin I.2 s).1
      have hiI : i ∈ I.1 := (I.1.orderIsoOfFin I.2 r).2
      have hjI : j ∈ I.1 := (I.1.orderIsoOfFin I.2 s).2
      have hij : i < j := (I.1.orderIsoOfFin I.2).strictMono hrs
      have hr_eq : (I.1.orderIsoOfFin I.2).symm ⟨i, hiI⟩ = r :=
        OrderIso.symm_apply_apply (I.1.orderIsoOfFin I.2) r
      have hs_eq : (I.1.orderIsoOfFin I.2).symm ⟨j, hjI⟩ = s :=
        OrderIso.symm_apply_apply (I.1.orderIsoOfFin I.2) s
      have hQ_ij_dom : Q ∈ coordProjDomain K n (pairFinset i j) (pairFinset_card hij) :=
        (hQ i j hij).1
      have hQ_ij_proj : coordProj K n (pairFinset i j) (pairFinset_card hij) Q =
          projPair I i j hij :=
        (hQ i j hij).2.trans (hprojPair_eq_Pij I hij hiI hjI).symm
      have hQ_ij_nonvan : ![Q_I.rep r, Q_I.rep s] ≠ 0 := by
        have hQi_dom := (mk_mem_coordProjDomain_pairFinset_iff hij Q.rep_ne_zero).mp
          (by simpa only [Projectivization.mk_rep] using hQ_ij_dom)
        have hvQ : coordProjLinearMap K n I.1 I.2 Q.rep ≠ 0 :=
          (mem_coordProjDomain_iff I.2).mp hQ_dom
        have hQ_mk : Projectivization.mk K (coordProjLinearMap K n I.1 I.2 Q.rep) hvQ = Q_I := by
          dsimp only [Q_I]
          conv_rhs => rw [← Projectivization.mk_rep Q, coordProj_mk I.2 Q.rep_ne_zero hvQ]
        obtain ⟨c, hc0, hc⟩ := rep_mk_apply (coordProjLinearMap K n I.1 I.2 Q.rep) hvQ
        rw [hQ_mk] at hc
        have hQr : Q_I.rep r = c * Q.rep i := by
          simpa [coordProjLinearMap_apply, i] using hc r
        have hQs : Q_I.rep s = c * Q.rep j := by
          simpa [coordProjLinearMap_apply, j] using hc s
        rw [vec2_ne_zero_iff, hQr, hQs]
        exact hQi_dom.imp (mul_ne_zero hc0) (mul_ne_zero hc0)
      refine ⟨hQ_ij_nonvan, vec2_ne_zero_of_fst (hP_nonvan I r), ?_⟩
      have hsub_ij : pairFinset i j ⊆ I.1 :=
        Finset.insert_subset_iff.mpr ⟨hiI, Finset.singleton_subset_iff.mpr hjI⟩
      have hcomp := coordProj_comp_subset hsub_ij (pairFinset_card hij) I.2 hQ_ij_dom
      change coordProj K n (pairFinset i j) (pairFinset_card hij)
        (coordEmbed K n I.1 I.2 Q_I) = _ at hcomp
      have hQ_embed := coordProj_pairFinset_coordEmbed I hij hiI hjI Q_I
        (by rwa [hr_eq, hs_eq])
      simp only [hr_eq, hs_eq] at hQ_embed
      rw [← hQ_embed, hcomp, hQ_ij_proj]
      have hP_eq := hprojPair_eq I hij hiI hjI
      simp only [hr_eq, hs_eq] at hP_eq
      exact hP_eq

end VanishingLocusMinors

/-! ### Rank-1 Matrix Completion of `M_{n,k}` -/

section RankOneCompletion

/-- For `1 ≤ k` and `k < n`, a tuple `Q ∈ nonvanishingTupleLocus K n k` with homogeneous
representatives `x I` belongs to `cevaProjectionImage K n k` (`V`) if and only if the partial
matrix `M_{n,k}` admits a rank-1 completion `A` agreeing with `x I` on all specified entries. -/
theorem mem_cevaProjectionImage_iff_exists_rankOne_completion
    {K : Type*} [Field K] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (Q : SubsetCard n k → ℙ K (Fin (k + 1) → K))
    (hQ : Q ∈ nonvanishingTupleLocus K n k)
    (x : SubsetCard n k → Fin (k + 1) → K)
    (hx : ∀ I, ∃ hxI : x I ≠ 0, Projectivization.mk K (x I) hxI = Q I) :
    Q ∈ cevaProjectionImage K n k ↔
      ∃ A : Matrix (SubsetCard n k) (Fin (n + 1)) K,
        A.rank = 1 ∧
        ∀ I j (hj : j ∈ I.1),
          A I j = x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩) := by
  have hx_nonvan : ∀ I r, x I r ≠ 0 := by
    intro I r hr0
    obtain ⟨hxI, hmk⟩ := hx I
    obtain ⟨c, _, hc⟩ := rep_mk_apply (x I) hxI
    rw [hmk] at hc
    have hr := hc r
    rw [hr0, mul_zero] at hr
    exact hQ I r hr
  constructor
  · rintro ⟨_, P, hP⟩
    set v : Fin (n + 1) → K := P.rep
    have hv : v ≠ 0 := P.rep_ne_zero
    have hunit : ∀ I : SubsetCard n k,
        ∃ c : K, c • coordProjLinearMap K n I.1 I.2 v = x I := by
      intro I
      obtain ⟨hxI, hmk⟩ := hx I
      have hvI : coordProjLinearMap K n I.1 I.2 v ≠ 0 :=
        (mem_coordProjDomain_iff I.2).mp (hP I).1
      have hproj : Projectivization.mk K (x I) hxI =
          Projectivization.mk K (coordProjLinearMap K n I.1 I.2 v) hvI := by
        rw [← coordProj_mk I.2 hv hvI, Projectivization.mk_rep, (hP I).2, hmk]
      exact (Projectivization.mk_eq_mk_iff' K _ _ hxI hvI).mp hproj
    choose r hr using hunit
    have hr0 : r ≠ 0 := by
      have hle : k + 1 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
        simp
        omega
      obtain ⟨I₀, _, hI₀⟩ := Finset.exists_subset_card_eq hle
      obtain ⟨hxI₀, _⟩ := hx ⟨I₀, hI₀⟩
      intro hr_eq
      apply hxI₀
      have h0 := hr ⟨I₀, hI₀⟩
      rw [hr_eq, Pi.zero_apply, zero_smul] at h0
      exact h0.symm
    refine ⟨Matrix.of (fun I j ↦ r I * v j), (matrix_rank_eq_one_iff _).mpr ?_, ?_⟩
    · exact ⟨r, v, hr0, hv, fun _ _ ↦ rfl⟩
    · intro I j hj
      change r I * v j = x I ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩)
      have h := congr_fun (hr I) ((I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩)
      simpa [coordProjLinearMap_apply] using h
  · rintro ⟨A, hrank, hA_spec⟩
    obtain ⟨r, v, _, hv0, hA⟩ := (matrix_rank_eq_one_iff A).mp hrank
    let idx0 : Fin (k + 1) := ⟨0, Nat.lt_succ_of_lt hk1⟩
    have hr_ne : ∀ I : SubsetCard n k, r I ≠ 0 := by
      intro I hrI
      have hj0 : (I.1.orderIsoOfFin I.2 idx0).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 idx0).2
      have h0 := hA_spec I (I.1.orderIsoOfFin I.2 idx0).1 hj0
      rw [OrderIso.symm_apply_apply, hA, hrI, zero_mul] at h0
      exact hx_nonvan I idx0 h0.symm
    set P : ℙ K (Fin (n + 1) → K) := Projectivization.mk K v hv0
    refine ⟨hQ, P, fun I ↦ ?_⟩
    have hvI : coordProjLinearMap K n I.1 I.2 v ≠ 0 := by
      intro hvI0
      have hj0 : (I.1.orderIsoOfFin I.2 idx0).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 idx0).2
      have hv0_at : v (I.1.orderIsoOfFin I.2 idx0).1 = 0 := congr_fun hvI0 idx0
      have h0 := hA_spec I (I.1.orderIsoOfFin I.2 idx0).1 hj0
      rw [OrderIso.symm_apply_apply, hA, hv0_at, mul_zero] at h0
      exact hx_nonvan I idx0 h0.symm
    have hdom : P ∈ coordProjDomain K n I.1 I.2 :=
      (mk_mem_coordProjDomain_iff I.2 hv0).mpr hvI
    refine ⟨hdom, ?_⟩
    obtain ⟨hxI, hmk⟩ := hx I
    rw [coordProj_mk I.2 hv0 hvI, ← hmk, Projectivization.mk_eq_mk_iff']
    refine ⟨(r I)⁻¹, ?_⟩
    ext s
    have hjs : (I.1.orderIsoOfFin I.2 s).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 s).2
    have hs_eq := hA_spec I (I.1.orderIsoOfFin I.2 s).1 hjs
    rw [OrderIso.symm_apply_apply, hA] at hs_eq
    simp only [Pi.smul_apply, smul_eq_mul, coordProjLinearMap_apply]
    rw [← hs_eq, ← mul_assoc, inv_mul_cancel₀ (hr_ne I), one_mul]

end RankOneCompletion

/-! ### Example `M_{2,1}`, Sharpness at `k = 1`, and Concrete `n = 3, k = 2` Witnesses -/

section ExamplesAndWitnesses

private lemma fin3_fun_eq {α : Type*} (f g : Fin 3 → α)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext ⟨j, hj⟩
  rcases j with _ | _ | _ | j
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma cevaPartialMatrix_two_one_entry (K : Type*) [Field K]
    (P : SubsetCard 2 1 → ℙ K (Fin 2 → K))
    {i j : Fin 3} (hij : i < j) {k : Fin 3} (hk : k ∉ pairFinset i j) :
    let I : SubsetCard 2 1 := ⟨pairFinset i j, pairFinset_card hij⟩
    cevaPartialMatrix K 2 1 P I k = none ∧
      cevaPartialMatrix K 2 1 P I i = some ((P I).rep 0) ∧
      cevaPartialMatrix K 2 1 P I j = some ((P I).rep 1) := by
  intro I
  have hi : i ∈ I.1 := mem_pairFinset_iff.mpr (Or.inl rfl)
  have hj : j ∈ I.1 := mem_pairFinset_iff.mpr (Or.inr rfl)
  refine ⟨cevaPartialMatrix_apply_notMem K 2 1 P I hk, ?_, ?_⟩
  · rw [cevaPartialMatrix_apply_mem K 2 1 P I hi, orderIsoOfFin_pairFinset_symm_left hij hi]
  · rw [cevaPartialMatrix_apply_mem K 2 1 P I hj, orderIsoOfFin_pairFinset_symm_right hij hj]

/-- Explicit form of the partial `3 × 3` Ceva matrix `M_{2,1}`: its three rows indexed by
`{1, 2}`, `{0, 2}`, and `{0, 1}` have unspecified entries on the main diagonal and the
coordinates of `P {1, 2}`, `P {0, 2}`, and `P {0, 1}` in the remaining positions. -/
theorem cevaPartialMatrix_two_one (K : Type*) [Field K]
    (P : SubsetCard 2 1 → ℙ K (Fin 2 → K)) :
    let I12 : SubsetCard 2 1 := ⟨pairFinset 1 2, pairFinset_card (by decide : (1 : Fin 3) < 2)⟩
    let I02 : SubsetCard 2 1 := ⟨pairFinset 0 2, pairFinset_card (by decide : (0 : Fin 3) < 2)⟩
    let I01 : SubsetCard 2 1 := ⟨pairFinset 0 1, pairFinset_card (by decide : (0 : Fin 3) < 1)⟩
    cevaPartialMatrix K 2 1 P I12 = ![none, some ((P I12).rep 0), some ((P I12).rep 1)] ∧
      cevaPartialMatrix K 2 1 P I02 = ![some ((P I02).rep 0), none, some ((P I02).rep 1)] ∧
      cevaPartialMatrix K 2 1 P I01 = ![some ((P I01).rep 0), some ((P I01).rep 1), none] := by
  intro I12 I02 I01
  obtain ⟨h12_0, h12_1, h12_2⟩ := cevaPartialMatrix_two_one_entry K P
    (by decide : (1 : Fin 3) < 2) (by decide : (0 : Fin 3) ∉ pairFinset 1 2)
  obtain ⟨h02_1, h02_0, h02_2⟩ := cevaPartialMatrix_two_one_entry K P
    (by decide : (0 : Fin 3) < 2) (by decide : (1 : Fin 3) ∉ pairFinset 0 2)
  obtain ⟨h01_2, h01_0, h01_1⟩ := cevaPartialMatrix_two_one_entry K P
    (by decide : (0 : Fin 3) < 1) (by decide : (2 : Fin 3) ∉ pairFinset 0 1)
  exact ⟨fin3_fun_eq _ _ h12_0 h12_1 h12_2,
    fin3_fun_eq _ _ h02_0 h02_1 h02_2,
    fin3_fun_eq _ _ h01_0 h01_1 h01_2⟩

/-- Sharpness of the `1 < k` hypothesis: for `n = 2, k = 1`, every point of
`nonvanishingTupleLocus ℚ 2 1` satisfies `HasVanishingSpecifiedMinors ℚ 2 1` (since `M_{2,1}` has
no specified `2 × 2` minors across distinct rows and columns), yet `cevaProjectionImage ℚ 2 1`
is a proper subset of `nonvanishingTupleLocus ℚ 2 1`. -/
theorem not_cevaProjectionImage_eq_vanishingLocus_minors_one :
    (∀ P ∈ nonvanishingTupleLocus ℚ 2 1, HasVanishingSpecifiedMinors ℚ 2 1 P) ∧
      cevaProjectionImage ℚ 2 1 ≠ nonvanishingTupleLocus ℚ 2 1 := by
  constructor
  · intro P _ I J i j hiI hjI hiJ hjJ
    rcases eq_or_ne i j with rfl | hij
    · ring
    · have hsubI : ({i, j} : Finset (Fin 3)) ⊆ I.1 :=
        Finset.insert_subset_iff.mpr ⟨hiI, Finset.singleton_subset_iff.mpr hjI⟩
      have hsubJ : ({i, j} : Finset (Fin 3)) ⊆ J.1 :=
        Finset.insert_subset_iff.mpr ⟨hiJ, Finset.singleton_subset_iff.mpr hjJ⟩
      have hI_eq : I.1 = {i, j} :=
        (Finset.eq_of_subset_of_card_le hsubI (by rw [I.2, Finset.card_pair hij])).symm
      have hJ_eq : J.1 = {i, j} :=
        (Finset.eq_of_subset_of_card_le hsubJ (by rw [J.2, Finset.card_pair hij])).symm
      have hIJ : I = J := Subtype.ext (hI_eq.trans hJ_eq.symm)
      subst hIJ
      ring
  · intro heq
    let Q : SubsetCard 2 1 → ℙ ℚ (Fin 2 → ℚ) := fun I ↦
      if (2 : Fin 3) ∈ I.1 then
        Projectivization.mk ℚ ![1, 1] (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0))
      else
        Projectivization.mk ℚ ![2, 1] (vec2_ne_zero_of_fst (two_ne_zero : (2 : ℚ) ≠ 0))
    have hQ_nonvan : Q ∈ nonvanishingTupleLocus ℚ 2 1 := by
      intro I r
      by_cases h2 : (2 : Fin 3) ∈ I.1
      · rw [show Q I = Projectivization.mk ℚ ![1, 1]
            (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0)) from ite_eq_left h2]
        exact rep_mk_vec2_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) (one_ne_zero : (1 : ℚ) ≠ 0) _ r
      · rw [show Q I = Projectivization.mk ℚ ![2, 1]
            (vec2_ne_zero_of_fst (two_ne_zero : (2 : ℚ) ≠ 0)) from ite_eq_right h2]
        exact rep_mk_vec2_ne_zero (two_ne_zero : (2 : ℚ) ≠ 0) (one_ne_zero : (1 : ℚ) ≠ 0) _ r
    obtain ⟨_, P, hP⟩ := heq ▸ hQ_nonvan
    let I01 : SubsetCard 2 1 := ⟨pairFinset 0 1, pairFinset_card (by decide : (0 : Fin 3) < 1)⟩
    let I02 : SubsetCard 2 1 := ⟨pairFinset 0 2, pairFinset_card (by decide : (0 : Fin 3) < 2)⟩
    let I12 : SubsetCard 2 1 := ⟨pairFinset 1 2, pairFinset_card (by decide : (1 : Fin 3) < 2)⟩
    have h01 := (mem_facePointSpan_opposite_iff_coordProj_eq I01.2 (hP I01).1 (Q I01)).mpr
      (hP I01).2
    have h02 := (mem_facePointSpan_opposite_iff_coordProj_eq I02.2 (hP I02).1 (Q I02)).mpr
      (hP I02).2
    have h12 := (mem_facePointSpan_opposite_iff_coordProj_eq I12.2 (hP I12).1 (Q I12)).mpr
      (hP I12).2
    have hQ01 : Q I01 = Projectivization.mk ℚ ![2, 1]
        (vec2_ne_zero_of_fst (two_ne_zero : (2 : ℚ) ≠ 0)) :=
      ite_eq_right (by decide : (2 : Fin 3) ∉ I01.1)
    have hQ02 : Q I02 = Projectivization.mk ℚ ![1, 1]
        (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0)) :=
      ite_eq_left (by decide : (2 : Fin 3) ∈ I02.1)
    have hQ12 : Q I12 = Projectivization.mk ℚ ![1, 1]
        (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0)) :=
      ite_eq_left (by decide : (2 : Fin 3) ∈ I12.1)
    rw [hQ01] at h01
    rw [hQ02] at h02
    rw [hQ12] at h12
    have hrel01 := (mem_cevianHyperplane_mk_iff (by decide : (0 : Fin 3) < 1) P
      (vec2_ne_zero_of_fst (two_ne_zero : (2 : ℚ) ≠ 0))).mp h01
    have hrel02 := (mem_cevianHyperplane_mk_iff (by decide : (0 : Fin 3) < 2) P
      (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0))).mp h02
    have hrel12 := (mem_cevianHyperplane_mk_iff (by decide : (1 : Fin 3) < 2) P
      (vec2_ne_zero_of_fst (one_ne_zero : (1 : ℚ) ≠ 0))).mp h12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hrel01 hrel02 hrel12
    have hP2 : P.rep 2 = 0 := by linarith
    have hP1 : P.rep 1 = 0 := by linarith
    have hP0 : P.rep 0 = 0 := by linarith
    exact P.rep_ne_zero (by ext r; fin_cases r <;> assumption)

/-- Direct negation of the minor characterization equality at `n = 2, k = 1`. -/
theorem not_cevaProjectionImage_eq_vanishingLocus_minors_at_one :
    cevaProjectionImage ℚ 2 1 ≠
      { P ∈ nonvanishingTupleLocus ℚ 2 1 | HasVanishingSpecifiedMinors ℚ 2 1 P } := by
  obtain ⟨hall, hne⟩ := not_cevaProjectionImage_eq_vanishingLocus_minors_one
  have hset :
      { P ∈ nonvanishingTupleLocus ℚ 2 1 | HasVanishingSpecifiedMinors ℚ 2 1 P } =
        nonvanishingTupleLocus ℚ 2 1 := by
    ext P
    exact ⟨fun ⟨hP, _⟩ ↦ hP, fun hP ↦ ⟨hP, hall P hP⟩⟩
  rwa [hset]

private lemma vec4_one_two_three_five_ne_zero : (![1, 2, 3, 5] : Fin 4 → ℚ) ≠ 0 := by
  decide

private lemma vec3_one_one_one_ne_zero : (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := by
  decide

private lemma vec3_one_two_one_ne_zero : (![1, 2, 1] : Fin 3 → ℚ) ≠ 0 := by
  decide

/-- Concrete witness over `ℚ` for `n = 3, k = 2`: the projections to all 3-element subsets of
`Fin 4` of `[1 : 2 : 3 : 5] ∈ ℙ³(ℚ)` form a point of `cevaProjectionImage ℚ 3 2`. -/
theorem exists_cevaProjectionImage_witness_fin_four :
    ∃ P : SubsetCard 3 2 → ℙ ℚ (Fin 3 → ℚ),
      P ∈ cevaProjectionImage ℚ 3 2 := by
  let Q : ℙ ℚ (Fin 4 → ℚ) := Projectivization.mk ℚ ![1, 2, 3, 5] vec4_one_two_three_five_ne_zero
  have hQ_coord : ∀ j : Fin 4, (![1, 2, 3, 5] : Fin 4 → ℚ) j ≠ 0 := by
    intro j
    fin_cases j <;> decide
  have hdom : ∀ I : SubsetCard 3 2, Q ∈ coordProjDomain ℚ 3 I.1 I.2 := by
    intro I
    rw [mk_mem_coordProjDomain_iff I.2 vec4_one_two_three_five_ne_zero]
    intro h0
    have h00 := congr_fun h0 0
    rw [Pi.zero_apply, coordProjLinearMap_apply] at h00
    exact hQ_coord _ h00
  let P : SubsetCard 3 2 → ℙ ℚ (Fin 3 → ℚ) := fun I ↦ coordProj ℚ 3 I.1 I.2 Q
  refine ⟨P, ?_, Q, fun I ↦ ⟨hdom I, rfl⟩⟩
  intro I r
  have hvI : coordProjLinearMap ℚ 3 I.1 I.2 ![1, 2, 3, 5] ≠ 0 :=
    (mk_mem_coordProjDomain_iff I.2 vec4_one_two_three_five_ne_zero).mp (hdom I)
  have hPI : P I = Projectivization.mk ℚ (coordProjLinearMap ℚ 3 I.1 I.2 ![1, 2, 3, 5]) hvI :=
    coordProj_mk I.2 vec4_one_two_three_five_ne_zero hvI
  obtain ⟨c, hc, hrep⟩ := rep_mk_apply (coordProjLinearMap ℚ 3 I.1 I.2 ![1, 2, 3, 5]) hvI
  rw [← hPI] at hrep
  rw [hrep r, coordProjLinearMap_apply]
  exact mul_ne_zero hc (hQ_coord _)

private lemma orderIsoOfFin_triple_symm {n : ℕ} {a b c : Fin (n + 1)}
    (hab : a < b) (hbc : b < c)
    (hI : ({a, b, c} : Finset (Fin (n + 1))).card = 2 + 1)
    (ha : a ∈ ({a, b, c} : Finset (Fin (n + 1))))
    (hb : b ∈ ({a, b, c} : Finset (Fin (n + 1)))) :
    (({a, b, c} : Finset (Fin (n + 1))).orderIsoOfFin hI).symm ⟨a, ha⟩ = 0 ∧
      (({a, b, c} : Finset (Fin (n + 1))).orderIsoOfFin hI).symm ⟨b, hb⟩ = 1 := by
  set e := ({a, b, c} : Finset (Fin (n + 1))).orderIsoOfFin hI
  have h0 : (e 0).1 = a ∨ (e 0).1 = b ∨ (e 0).1 = c := by
    have h := (e 0).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have h1 : (e 1).1 = a ∨ (e 1).1 = b ∨ (e 1).1 = c := by
    have h := (e 1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have h2 : (e 2).1 = a ∨ (e 2).1 = b ∨ (e 2).1 = c := by
    have h := (e 2).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have h01 : (e 0).1.val < (e 1).1.val := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (e 1).1.val < (e 2).1.val := e.strictMono (by decide : (1 : Fin 3) < 2)
  have habv : a.val < b.val := hab
  have hbcv : b.val < c.val := hbc
  have he01 : (e 0).1 = a ∧ (e 1).1 = b := by
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> simp_all <;> omega
  exact ⟨(OrderIso.symm_apply_eq e).mpr (Subtype.ext he01.1.symm),
    (OrderIso.symm_apply_eq e).mpr (Subtype.ext he01.2.symm)⟩

/-- Concrete witness over `ℚ` for `n = 3, k = 2`: there exists a point in
`nonvanishingTupleLocus ℚ 3 2` that fails a specified `2 × 2` minor and hence does not lie in
`cevaProjectionImage ℚ 3 2`. -/
theorem exists_notMem_cevaProjectionImage_witness_fin_four :
    ∃ P : SubsetCard 3 2 → ℙ ℚ (Fin 3 → ℚ),
      P ∈ nonvanishingTupleLocus ℚ 3 2 ∧ P ∉ cevaProjectionImage ℚ 3 2 := by
  let P : SubsetCard 3 2 → ℙ ℚ (Fin 3 → ℚ) := fun I ↦
    if (3 : Fin 4) ∈ I.1 then
      Projectivization.mk ℚ ![1, 2, 1] vec3_one_two_one_ne_zero
    else
      Projectivization.mk ℚ ![1, 1, 1] vec3_one_one_one_ne_zero
  have hP_nonvan : P ∈ nonvanishingTupleLocus ℚ 3 2 := by
    intro I r
    by_cases h3 : (3 : Fin 4) ∈ I.1
    · rw [show P I = Projectivization.mk ℚ ![1, 2, 1] vec3_one_two_one_ne_zero from
          ite_eq_left h3]
      exact rep_mk_vec3_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) (two_ne_zero : (2 : ℚ) ≠ 0)
        (one_ne_zero : (1 : ℚ) ≠ 0) vec3_one_two_one_ne_zero r
    · rw [show P I = Projectivization.mk ℚ ![1, 1, 1] vec3_one_one_one_ne_zero from
          ite_eq_right h3]
      exact rep_mk_vec3_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) (one_ne_zero : (1 : ℚ) ≠ 0)
        (one_ne_zero : (1 : ℚ) ≠ 0) vec3_one_one_one_ne_zero r
  refine ⟨P, hP_nonvan, ?_⟩
  rw [cevaProjectionImage_eq_vanishingLocus_minors ℚ 3 2 (by decide : 1 < 2)]
  rintro ⟨_, hmin⟩
  let I012 : SubsetCard 3 2 := ⟨{0, 1, 2}, by decide⟩
  let I013 : SubsetCard 3 2 := ⟨{0, 1, 3}, by decide⟩
  have h0I : (0 : Fin 4) ∈ I012.1 := by decide
  have h1I : (1 : Fin 4) ∈ I012.1 := by decide
  have h0J : (0 : Fin 4) ∈ I013.1 := by decide
  have h1J : (1 : Fin 4) ∈ I013.1 := by decide
  have hPI : P I012 = Projectivization.mk ℚ ![1, 1, 1] vec3_one_one_one_ne_zero :=
    ite_eq_right (by decide : (3 : Fin 4) ∉ I012.1)
  have hPJ : P I013 = Projectivization.mk ℚ ![1, 2, 1] vec3_one_two_one_ne_zero :=
    ite_eq_left (by decide : (3 : Fin 4) ∈ I013.1)
  obtain ⟨u, _, hu⟩ := rep_mk_apply ![1, 1, 1] vec3_one_one_one_ne_zero
  rw [← hPI] at hu
  obtain ⟨v, _, hv⟩ := rep_mk_apply ![1, 2, 1] vec3_one_two_one_ne_zero
  rw [← hPJ] at hv
  obtain ⟨hI_ord0, hI_ord1⟩ :=
    orderIsoOfFin_triple_symm (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
      I012.2 h0I h1I
  obtain ⟨hJ_ord0, hJ_ord1⟩ :=
    orderIsoOfFin_triple_symm (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
      I013.2 h0J h1J
  have hminor := hmin I012 I013 0 1 h0I h1I h0J h1J
  rw [hI_ord0, hI_ord1, hJ_ord0, hJ_ord1] at hminor
  have hu0 : (P I012).rep 0 = u * 1 := hu 0
  have hu1 : (P I012).rep 1 = u * 1 := hu 1
  have hv0 : (P I013).rep 0 = v * 1 := hv 0
  have hv1 : (P I013).rep 1 = v * 2 := hv 1
  rw [hu0, hu1, hv0, hv1] at hminor
  have huv : u * v = 0 := by linarith
  exact (mul_eq_zero.mp huv).elim ‹u ≠ 0› ‹v ≠ 0›

end ExamplesAndWitnesses

end Papers.arxiv_2406_08378
