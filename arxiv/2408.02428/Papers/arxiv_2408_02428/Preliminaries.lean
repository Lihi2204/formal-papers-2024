module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Preliminaries for Linear Sign-Regularity Preservers

General linear-algebraic and matrix-theoretic preliminaries for the classification of linear
preservers of sign-regular matrices:

* The Berman–Hershkowitz–Johnson closure and span preserver lemma on finite-dimensional real
  normed spaces.
* Automatic invertibility of linear maps preserving a subset containing nonzero scalar multiples
  of all standard matrix units `Matrix.single i j 1`.
* Sign regularity of nonnegative linear combinations of two standard matrix units, and the
  uniform entry-sign theorem for injective linear maps preserving entry-sign uniformity on
  two-unit combinations.
* Positive monomial matrices and their characterization as invertible entrywise nonnegative
  matrices with entrywise nonnegative inverse; the diagonal-first ordered basis `𝔅` of
  `Matrix (Fin m) (Fin n) ℝ`; support sets `supportSingle`; and monomiality of
  sign-uniform bijective matrix operators.
* General `2 × 2` minor sign-flip perturbation arithmetic helpers.

## Main declarations

* Closure and span preserver lemma: `image_span_eq_of_image_eq`,
  `span_closure_eq_span`, `image_closure_eq_of_image_eq`,
  `image_span_eq_of_image_closure_eq`, `preserver_closure_and_span_subset`.
* Invertibility of matrix preservers: `span_eq_top_of_exists_single_mem`,
  `bijective_of_image_eq_of_exists_single_mem`,
  `exists_linearEquiv_of_image_eq_of_exists_single_mem`.
* Two-unit sign regularity and uniform entry sign: `isSignRegular_single_add_single`,
  `single_image_same_sign`.
* Positive monomial matrices, ordered basis `𝔅`, and monomiality: `IsPosMonomial`,
  `isPosMonomial_iff_nonneg_and_inv_nonneg`, `diagFirstEquiv`,
  `diagFirstEquiv_apply_of_lt_min`, `diagFirstEquiv_lt_min_strictMono`,
  `diagFirstEquiv_offDiag`, `diagFirstEquiv_strictMono_offDiag`,
  `diagFirstBasis`, `supportSingle`,
  `toMatrix_diagFirstBasis_isPosMonomial`,
  `exists_perm_pos_weight_of_nonneg_and_symm_same_sign`,
  `existsUnique_perm_pos_weight_of_nonneg_and_symm_same_sign`,
  `supportSingle_eq_singleton_and_disjoint`.
* `2 × 2` minor sign-flip helpers: `not_exists_unit_sign_of_mul_neg`,
  `exists_pos_mul_sub_opposite_signs`, `exists_pos_sq_mul_sub_opposite_signs`,
  `exists_pos_mul_sub_neg`, `exists_pos_sign_mul_sub_neg`,
  `exists_pos_sign_sub_mul_neg`, `exists_pos_sign_sq_mul_sub_neg`,
  `exists_pos_sign_sub_sq_mul_neg`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Section 2(ii) -> `supportSingle`
  - Section 2(vi) -> `IsPosMonomial`, `isPosMonomial_iff_nonneg_and_inv_nonneg`
  - `\label{basis}` (eq. (2.1)) -> `diagFirstEquiv`, `diagFirstBasis`
  - `\label{lemma_preserver}` -> `image_span_eq_of_image_eq`,
    `span_closure_eq_span`, `image_closure_eq_of_image_eq`,
    `image_span_eq_of_image_closure_eq`, `preserver_closure_and_span_subset`
  - `\label{SR_square_image_same_epsilon_1_sign}` -> `isSignRegular_single_add_single`,
    `single_image_same_sign`
  - `\label{SR_square_monomial}`, `\label{SR_epsilon_monomial}` ->
    `toMatrix_diagFirstBasis_isPosMonomial`,
    `exists_perm_pos_weight_of_nonneg_and_symm_same_sign`,
    `existsUnique_perm_pos_weight_of_nonneg_and_symm_same_sign`
  - `\label{Sij_singleton}` -> `supportSingle_eq_singleton_and_disjoint`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Closure and span preserver lemma -/

section SpanPreserver

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If a linear endomorphism `L` maps a subset `S` onto itself, then `L` maps the linear span of
`S` onto itself. -/
theorem image_span_eq_of_image_eq {S : Set V} {L : V →ₗ[ℝ] V} (hL : L '' S = S) :
    L '' (Submodule.span ℝ S : Set V) = (Submodule.span ℝ S : Set V) := by
  have hmap : (Submodule.span ℝ S).map L = Submodule.span ℝ S := by
    rw [Submodule.map_span, hL]
  exact congrArg (fun W : Submodule ℝ V ↦ (W : Set V)) hmap

end SpanPreserver

section ClosurePreserver

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- In a finite-dimensional real normed space, the linear span of the closure of a subset equals
the linear span of the subset. -/
theorem span_closure_eq_span (S : Set V) :
    Submodule.span ℝ (closure S) = Submodule.span ℝ S := by
  apply le_antisymm
  · exact Submodule.span_le.mpr
      (closure_minimal Submodule.subset_span (Submodule.span ℝ S).isClosed_of_finiteDimensional)
  · exact Submodule.span_mono subset_closure

/-- If a linear endomorphism `L` of a finite-dimensional real normed space maps a subset `S` onto
itself, then `L` maps `closure S` onto itself. -/
theorem image_closure_eq_of_image_eq {S : Set V} {L : V →ₗ[ℝ] V} (hL : L '' S = S) :
    L '' closure S = closure S := by
  let W : Submodule ℝ V := Submodule.span ℝ S
  have hWmap : ∀ x ∈ W, L x ∈ W := by
    intro x hx
    have hmem : L x ∈ L '' (W : Set V) := ⟨x, hx, rfl⟩
    rwa [image_span_eq_of_image_eq hL] at hmem
  let L_W : W →ₗ[ℝ] W := L.restrict hWmap
  have hsurj : Function.Surjective L_W := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ L '' (W : Set V) := by
      rwa [image_span_eq_of_image_eq hL]
    obtain ⟨x, hxW, hxy⟩ := hy'
    exact ⟨⟨x, hxW⟩, Subtype.ext hxy⟩
  have hbij : Function.Bijective L_W := ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let eW : W ≃ₜ W := (LinearEquiv.ofBijective L_W hbij).toContinuousLinearEquiv.toHomeomorph
  have hSW : S ⊆ (W : Set V) := Submodule.subset_span
  let S_W : Set W := ((↑) : W → V) ⁻¹' S
  have himgS : ((↑) : W → V) '' S_W = S := by
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hSW hx⟩, hx, rfl⟩
  have hWclosed : IsClosed (W : Set V) := W.isClosed_of_finiteDimensional
  have hEmb : Topology.IsClosedEmbedding ((↑) : W → V) := hWclosed.isClosedEmbedding_subtypeVal
  have hcl_eq : ((↑) : W → V) '' closure S_W = closure S := by
    rw [← hEmb.closure_image_eq S_W, himgS]
  have heW_S : eW '' S_W = S_W := by
    ext ⟨y, hyW⟩
    constructor
    · rintro ⟨⟨x, hxW⟩, hxS, hxy⟩
      have hLx : L x = y := congrArg Subtype.val hxy
      change y ∈ S
      rw [← hL]
      exact ⟨x, hxS, hLx⟩
    · intro hyS
      have hy' : y ∈ L '' S := by rwa [hL]
      obtain ⟨x, hxS, hxy⟩ := hy'
      exact ⟨⟨x, hSW hxS⟩, hxS, Subtype.ext hxy⟩
  have heW_cl : eW '' closure S_W = closure S_W := by
    rw [eW.image_closure, heW_S]
  have hcomm : ∀ x : W, L (x : V) = ((eW x : W) : V) := fun _ ↦ rfl
  calc
    L '' closure S = L '' (((↑) : W → V) '' closure S_W) := by rw [hcl_eq]
    _ = ((↑) : W → V) '' (eW '' closure S_W) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨eW x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(x : V), ⟨x, hx, rfl⟩, hcomm x⟩
    _ = ((↑) : W → V) '' closure S_W := by rw [heW_cl]
    _ = closure S := hcl_eq

/-- If a linear endomorphism `L` of a finite-dimensional real normed space maps `closure S` onto
itself, then `L` maps the linear span of `S` onto itself. -/
theorem image_span_eq_of_image_closure_eq {S : Set V} {L : V →ₗ[ℝ] V}
    (hL : L '' closure S = closure S) :
    L '' (Submodule.span ℝ S : Set V) = (Submodule.span ℝ S : Set V) := by
  rw [← span_closure_eq_span S]
  exact image_span_eq_of_image_eq hL

/-- For any subset `S` of a finite-dimensional real normed space, the set of linear preservers of
`S` is contained in that of `closure S`, which in turn is contained in that of `span S`. -/
theorem preserver_closure_and_span_subset (S : Set V) :
    {L : V →ₗ[ℝ] V | L '' S = S} ⊆ {L : V →ₗ[ℝ] V | L '' closure S = closure S} ∧
      {L : V →ₗ[ℝ] V | L '' closure S = closure S} ⊆
        {L : V →ₗ[ℝ] V | L '' (Submodule.span ℝ S : Set V) = (Submodule.span ℝ S : Set V)} :=
  ⟨fun _ hL ↦ image_closure_eq_of_image_eq hL,
   fun _ hL ↦ image_span_eq_of_image_closure_eq hL⟩

end ClosurePreserver

/-! ### 2. Invertibility of linear preservers on real matrices -/

section MatrixPreserverInvertibility

variable {m n : Type*} [Finite m] [DecidableEq m] [Finite n] [DecidableEq n]

/-- A subset of `Matrix m n ℝ` containing a nonzero scalar multiple of every standard matrix unit
spans `Matrix m n ℝ`. -/
theorem span_eq_top_of_exists_single_mem {S : Set (Matrix m n ℝ)}
    (hS : ∀ i j, ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈ S) :
    Submodule.span ℝ S = ⊤ := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  rw [eq_top_iff]
  intro A _
  have hsingle : ∀ i j, Matrix.single i j (1 : ℝ) ∈ Submodule.span ℝ S := by
    intro i j
    obtain ⟨c, hc, hmem⟩ := hS i j
    have hsmul : c⁻¹ • Matrix.single i j c = Matrix.single i j (1 : ℝ) := by
      ext p q
      simp [Matrix.single, hc]
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have hdecomp : A = ∑ i : m, ∑ j : n, A i j • Matrix.single i j (1 : ℝ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hsingle i j)

/-- A linear endomorphism of `Matrix m n ℝ` mapping a subset `S` containing nonzero multiples of
all matrix units onto itself is bijective. -/
theorem bijective_of_image_eq_of_exists_single_mem {S : Set (Matrix m n ℝ)}
    (hS : ∀ i j, ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈ S)
    {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ} (hL : L '' S = S) :
    Function.Bijective L := by
  have hspan : Submodule.span ℝ S = ⊤ := span_eq_top_of_exists_single_mem hS
  have hrange : LinearMap.range L = ⊤ := by
    rw [← Submodule.map_top, ← hspan, Submodule.map_span, hL, hspan]
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp hrange
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- A linear endomorphism of `Matrix m n ℝ` mapping a subset `S` containing nonzero multiples of
all matrix units onto itself extends to a linear equivalence whose inverse also maps `S` onto
`S`. -/
theorem exists_linearEquiv_of_image_eq_of_exists_single_mem {S : Set (Matrix m n ℝ)}
    (hS : ∀ i j, ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈ S)
    {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ} (hL : L '' S = S) :
    ∃ e : Matrix m n ℝ ≃ₗ[ℝ] Matrix m n ℝ, e.toLinearMap = L ∧ e.symm '' S = S := by
  let e : Matrix m n ℝ ≃ₗ[ℝ] Matrix m n ℝ :=
    LinearEquiv.ofBijective L (bijective_of_image_eq_of_exists_single_mem hS hL)
  refine ⟨e, rfl, ?_⟩
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hB' : B ∈ L '' S := by rwa [hL]
    obtain ⟨C, hCS, hLC⟩ := hB'
    have hCe : e C = B := hLC
    have hsymm : e.symm B = C := e.symm_apply_eq.mpr hCe.symm
    rwa [hsymm]
  · intro hA
    exact ⟨e A, by rw [← hL]; exact ⟨A, hA, rfl⟩, e.symm_apply_apply A⟩

end MatrixPreserverInvertibility

/-! ### 3. Two-basis-element sign regularity and uniform entry signs -/

section TwoUnitSignRegularity

private lemma single_add_single_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (e k : m) (f l : n) (c₁ c₂ : ℝ) (p : m) (q : n) :
    (Matrix.single e f c₁ + Matrix.single k l c₂) p q =
      (if e = p ∧ f = q then c₁ else 0) + (if k = p ∧ l = q then c₂ else 0) := by
  simp [Matrix.single]

private lemma two_unit_row_zero_of_ne {m n : Type*} [LinearOrder m] [DecidableEq n]
    {e k r₀ r₁ : m} (f l : n) (c₁ c₂ : ℝ) (hrlt : r₀ < r₁)
    (hnot : ¬((r₀ = e ∧ r₁ = k) ∨ (r₀ = k ∧ r₁ = e))) (q₀ q₁ : n) :
    (Matrix.single e f c₁ + Matrix.single k l c₂) r₀ q₀ *
        (Matrix.single e f c₁ + Matrix.single k l c₂) r₁ q₁ -
      (Matrix.single e f c₁ + Matrix.single k l c₂) r₀ q₁ *
        (Matrix.single e f c₁ + Matrix.single k l c₂) r₁ q₀ = 0 := by
  by_cases h0e : r₀ = e
  · have h1k : r₁ ≠ k := fun h ↦ hnot (Or.inl ⟨h0e, h⟩)
    have h1e : r₁ ≠ e := if h0k : r₀ = k then fun h ↦ hnot (Or.inr ⟨h0k, h⟩) else (h0e ▸ hrlt).ne'
    simp [h1e.symm, h1k.symm]
  · by_cases h0k : r₀ = k
    · have h1e : r₁ ≠ e := fun h ↦ hnot (Or.inr ⟨h0k, h⟩)
      have h1k : r₁ ≠ k := (h0k ▸ hrlt).ne'
      simp [h1e.symm, h1k.symm]
    · simp [Ne.symm h0e, Ne.symm h0k]

/-- Any nonnegative linear combination of two standard matrix units is sign-regular. -/
theorem isSignRegular_single_add_single {m n : Type*} [LinearOrder m] [LinearOrder n]
    (e k : m) (f l : n) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (Matrix.single e f c₁ + Matrix.single k l c₂).IsSignRegular := by
  let A : Matrix m n ℝ := Matrix.single e f c₁ + Matrix.single k l c₂
  let ε₂ : ℤˣ := if (e < k ∧ f < l) ∨ (k < e ∧ l < f) then 1 else -1
  refine ⟨fun r ↦ if r = 2 then ε₂ else 1, fun r hr rows cols hrows hcols ↦ ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, Units.val_one, Int.cast_one, one_mul,
      Matrix.det_fin_one, Matrix.submatrix_apply, single_add_single_apply]
    positivity
  · by_cases hr2 : r = 2
    · subst hr2
      simp only [↓reduceIte, Matrix.det_fin_two, Matrix.submatrix_apply]
      have hrlt : rows 0 < rows 1 := hrows (by decide)
      have hclt : cols 0 < cols 1 := hcols (by decide)
      by_cases hrow_eq : (rows 0 = e ∧ rows 1 = k) ∨ (rows 0 = k ∧ rows 1 = e)
      · by_cases hcol_eq : (cols 0 = f ∧ cols 1 = l) ∨ (cols 0 = l ∧ cols 1 = f)
        · rcases hrow_eq with ⟨hr0, hr1'⟩ | ⟨hr0, hr1'⟩ <;>
            rcases hcol_eq with ⟨hc0, hc1'⟩ | ⟨hc0, hc1'⟩
          · have hek : e < k := hr0 ▸ hr1' ▸ hrlt
            have hfl : f < l := hc0 ▸ hc1' ▸ hclt
            simp [ite_eq_left (Or.inl ⟨hek, hfl⟩ : (e < k ∧ f < l) ∨ (k < e ∧ l < f)), ε₂,
              hr0, hr1', hc0, hc1', hek.ne, hek.ne', hfl.ne, hfl.ne', mul_nonneg hc₁ hc₂]
          · have hek : e < k := hr0 ▸ hr1' ▸ hrlt
            have hlf : l < f := hc0 ▸ hc1' ▸ hclt
            have hnot : ¬((e < k ∧ f < l) ∨ (k < e ∧ l < f)) := by
              rintro (⟨_, h⟩ | ⟨h, _⟩); exacts [lt_asymm hlf h, lt_asymm hek h]
            simp only [ε₂, ite_eq_right hnot, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, hr0, hr1', hc0, hc1', single_add_single_apply, hek.ne, hek.ne',
              hlf.ne, hlf.ne', and_false, false_and, and_self, ↓reduceIte, add_zero, zero_add,
              mul_zero, zero_sub]
            nlinarith
          · have hke : k < e := hr0 ▸ hr1' ▸ hrlt
            have hfl : f < l := hc0 ▸ hc1' ▸ hclt
            have hnot : ¬((e < k ∧ f < l) ∨ (k < e ∧ l < f)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [lt_asymm hke h, lt_asymm hfl h]
            simp only [ε₂, ite_eq_right hnot, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, hr0, hr1', hc0, hc1', single_add_single_apply, hke.ne, hke.ne',
              hfl.ne, hfl.ne', and_false, false_and, and_self, ↓reduceIte, add_zero, zero_add,
              mul_zero, zero_sub]
            nlinarith
          · have hke : k < e := hr0 ▸ hr1' ▸ hrlt
            have hlf : l < f := hc0 ▸ hc1' ▸ hclt
            simp [ite_eq_left (Or.inr ⟨hke, hlf⟩ : (e < k ∧ f < l) ∨ (k < e ∧ l < f)), ε₂,
              hr0, hr1', hc0, hc1', hke.ne, hke.ne', hlf.ne, hlf.ne', mul_nonneg hc₂ hc₁]
        · have htr := two_unit_row_zero_of_ne e k c₁ c₂ hclt hcol_eq (rows 0) (rows 1)
          have hswap : ∀ p q, (Matrix.single f e c₁ + Matrix.single l k c₂) q p = A p q :=
            fun p q ↦ by simp [A, Matrix.single_apply, and_comm]
          simp only [hswap] at htr
          have hzero : A (rows 0) (cols 0) * A (rows 1) (cols 1) -
              A (rows 0) (cols 1) * A (rows 1) (cols 0) = 0 := by linarith
          rw [hzero, mul_zero]
      · rw [two_unit_row_zero_of_ne f l c₁ c₂ hrlt hrow_eq (cols 0) (cols 1), mul_zero]
    · have hex : ∃ a : Fin r, rows a ≠ e ∧ rows a ≠ k := by
        by_contra hall
        push Not at hall
        have hsub : Finset.image rows Finset.univ ⊆ {e, k} := fun x hx ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          by_cases hae : rows a = e
          · simp [hae]
          · simp [hall a hae]
        have hcard1 : (Finset.image rows Finset.univ).card = r := by
          rw [Finset.card_image_of_injective _ hrows.injective, Finset.card_fin]
        have hle : r ≤ 2 := hcard1 ▸ (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      obtain ⟨a, hae, hak⟩ := hex
      rw [Matrix.det_eq_zero_of_row_eq_zero a (fun b ↦ by simp [Ne.symm hae, Ne.symm hak]),
        mul_zero]

/-- If an injective linear operator on `Matrix m n ℝ` sends every standard matrix unit and every
positive linear combination of two distinct standard matrix units to a matrix of uniform entry
sign, then all images of standard matrix units share the same entry sign (all nonnegative or all
nonpositive). -/
theorem single_image_same_sign {m n : Type*} [DecidableEq m] [DecidableEq n]
    {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hLinj : Function.Injective L)
    (h1 : ∀ i j, (∀ p q, 0 ≤ L (Matrix.single i j 1) p q) ∨
      (∀ p q, L (Matrix.single i j 1) p q ≤ 0))
    (h2 : ∀ e f k l, (e, f) ≠ (k, l) → ∀ c : ℝ, 0 < c →
      (∀ p q, 0 ≤ L (Matrix.single e f 1 + c • Matrix.single k l 1) p q) ∨
      (∀ p q, L (Matrix.single e f 1 + c • Matrix.single k l 1) p q ≤ 0)) :
    (∀ i j p q, 0 ≤ L (Matrix.single i j 1) p q) ∨
      (∀ i j p q, L (Matrix.single i j 1) p q ≤ 0) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨⟨k, l, p₁, q₁, hneg⟩, ⟨e, f, p₂, q₂, hpos⟩⟩ := hcontra
  have hU_nonneg : ∀ p q, 0 ≤ L (Matrix.single e f 1) p q := by
    rcases h1 e f with h | h
    · exact h
    · exact absurd hpos (not_lt.mpr (h p₂ q₂))
  have hV_nonpos : ∀ p q, L (Matrix.single k l 1) p q ≤ 0 := by
    rcases h1 k l with h | h
    · exact absurd hneg (not_lt.mpr (h p₁ q₁))
    · exact h
  have hne : (e, f) ≠ (k, l) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact absurd hpos (not_lt.mpr (hV_nonpos p₂ q₂))
  set U : Matrix m n ℝ := L (Matrix.single e f 1)
  set V : Matrix m n ℝ := L (Matrix.single k l 1)
  have hUV_sign : ∀ c : ℝ, 0 < c →
      (∀ p q, 0 ≤ (U + c • V) p q) ∨ (∀ p q, (U + c • V) p q ≤ 0) := by
    intro c hc
    have hlin : L (Matrix.single e f 1 + c • Matrix.single k l 1) = U + c • V := by
      rw [map_add, map_smul]
    have hsign := h2 e f k l hne c hc
    rwa [hlin] at hsign
  have hsupp : ∀ s t, U s t ≠ 0 ↔ V s t ≠ 0 := by
    intro s t
    constructor
    · intro hUst hVst
      have hUst_pos : 0 < U s t := lt_of_le_of_ne (hU_nonneg s t) (Ne.symm hUst)
      let c : ℝ := (U p₁ q₁ + 1) / (-V p₁ q₁)
      have hc_pos : 0 < c := div_pos (by linarith [hU_nonneg p₁ q₁]) (by linarith)
      have h1pos : 0 < (U + c • V) s t := by
        simp [hVst, hUst_pos]
      have h2neg : (U + c • V) p₁ q₁ < 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
        have hVne : V p₁ q₁ ≠ 0 := hneg.ne
        have hcalc : U p₁ q₁ + (U p₁ q₁ + 1) / (-V p₁ q₁) * V p₁ q₁ = -1 := by
          field_simp [hVne]
          ring
        linarith
      rcases hUV_sign c hc_pos with hall | hall
      · exact absurd h2neg (not_lt.mpr (hall p₁ q₁))
      · exact absurd h1pos (not_lt.mpr (hall s t))
    · intro hVst hUst
      have hVst_neg : V s t < 0 := lt_of_le_of_ne (hV_nonpos s t) hVst
      let c : ℝ := U p₂ q₂ / (2 * (-V p₂ q₂ + 1))
      have hden_pos : 0 < 2 * (-V p₂ q₂ + 1) := by linarith [hV_nonpos p₂ q₂]
      have hc_pos : 0 < c := div_pos hpos hden_pos
      have h1neg : (U + c • V) s t < 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hUst, zero_add]
        exact mul_neg_of_pos_of_neg hc_pos hVst_neg
      have h2pos : 0 < (U + c • V) p₂ q₂ := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
        have h1 : 0 ≤ -V p₂ q₂ := by linarith [hV_nonpos p₂ q₂]
        have hmul : U p₂ q₂ / (2 * (-V p₂ q₂ + 1)) * (-V p₂ q₂) ≤ U p₂ q₂ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num)]
          nlinarith
        linarith
      rcases hUV_sign c hc_pos with hall | hall
      · exact absurd h1neg (not_lt.mpr (hall s t))
      · exact absurd h2pos (not_lt.mpr (hall p₂ q₂))
  have hnot_smul : ∀ α : ℝ, U ≠ α • V := by
    intro α hα
    have hL_eq : L (Matrix.single e f (1 : ℝ)) = L (α • Matrix.single k l (1 : ℝ)) := by
      rw [map_smul]
      exact hα
    have hmat : Matrix.single e f (1 : ℝ) = α • Matrix.single k l (1 : ℝ) := hLinj hL_eq
    have hentry := congrFun (congrFun hmat e) f
    simp only [Matrix.single_apply, true_and, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hentry
    have hkl : ¬(k = e ∧ l = f) := fun ⟨h1', h2'⟩ ↦ hne (Prod.ext h1'.symm h2'.symm)
    simp [hkl] at hentry
  have hVp2_neg : V p₂ q₂ < 0 :=
    lt_of_le_of_ne (hV_nonpos p₂ q₂) ((hsupp p₂ q₂).mp hpos.ne')
  set r₀ : ℝ := -U p₂ q₂ / V p₂ q₂
  have hex_diff : ∃ s t, V s t ≠ 0 ∧ -U s t / V s t ≠ r₀ := by
    by_contra hall
    push Not at hall
    apply hnot_smul (-r₀)
    ext s t
    simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases hVst : V s t = 0
    · have hUst : U s t = 0 := not_not.mp ((not_congr (hsupp s t)).mpr (not_not.mpr hVst))
      simp [hUst, hVst]
    · have hreq := hall s t hVst
      have h1 : -U s t = r₀ * V s t := (div_eq_iff hVst).mp hreq
      linarith
  obtain ⟨s, t, hVst, hratio_ne⟩ := hex_diff
  have hVst_neg : V s t < 0 := lt_of_le_of_ne (hV_nonpos s t) hVst
  have hUst_pos : 0 < U s t :=
    lt_of_le_of_ne (hU_nonneg s t) (Ne.symm ((hsupp s t).mpr hVst))
  set r₁ : ℝ := -U s t / V s t
  have hr0_pos : 0 < r₀ := div_pos_of_neg_of_neg (by linarith) hVp2_neg
  have hr1_pos : 0 < r₁ := div_pos_of_neg_of_neg (by linarith) hVst_neg
  set c : ℝ := (r₀ + r₁) / 2
  have hc_def : c = (r₀ + r₁) / 2 := rfl
  have hc_pos : 0 < c := by linarith
  rcases lt_or_gt_of_ne hratio_ne with hlt | hgt
  · have hr1_lt_r0 : r₁ < r₀ := hlt
    have hc_gt : r₁ < c := by linarith
    have hc_lt : c < r₀ := by linarith
    have hst_neg : (U + c • V) s t < 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hmul : c * V s t < r₁ * V s t := mul_lt_mul_of_neg_right hc_gt hVst_neg
      have hr1_mul : r₁ * V s t = -U s t := div_mul_cancel₀ _ hVst_neg.ne
      linarith
    have hp2_pos : 0 < (U + c • V) p₂ q₂ := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hmul : r₀ * V p₂ q₂ < c * V p₂ q₂ := mul_lt_mul_of_neg_right hc_lt hVp2_neg
      have hr0_mul : r₀ * V p₂ q₂ = -U p₂ q₂ := div_mul_cancel₀ _ hVp2_neg.ne
      linarith
    rcases hUV_sign c hc_pos with hall | hall
    · exact absurd hst_neg (not_lt.mpr (hall s t))
    · exact absurd hp2_pos (not_lt.mpr (hall p₂ q₂))
  · have hr0_lt_r1 : r₀ < r₁ := hgt
    have hc_gt : r₀ < c := by linarith
    have hc_lt : c < r₁ := by linarith
    have hp2_neg : (U + c • V) p₂ q₂ < 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hmul : c * V p₂ q₂ < r₀ * V p₂ q₂ := mul_lt_mul_of_neg_right hc_gt hVp2_neg
      have hr0_mul : r₀ * V p₂ q₂ = -U p₂ q₂ := div_mul_cancel₀ _ hVp2_neg.ne
      linarith
    have hst_pos : 0 < (U + c • V) s t := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hmul : r₁ * V s t < c * V s t := mul_lt_mul_of_neg_right hc_lt hVst_neg
      have hr1_mul : r₁ * V s t = -U s t := div_mul_cancel₀ _ hVst_neg.ne
      linarith
    rcases hUV_sign c hc_pos with hall | hall
    · exact absurd hp2_neg (not_lt.mpr (hall p₂ q₂))
    · exact absurd hst_pos (not_lt.mpr (hall s t))

end TwoUnitSignRegularity

/-! ### 4. Positive monomial matrices, ordered basis `𝔅`, and monomiality -/

section PositiveMonomial

/-- A square matrix `M` over an ordered type with zero is **positive monomial** if there exist a
permutation `σ` and strictly positive weights `w` such that `M i j = w i` when `σ j = i` and `0`
otherwise. -/
def IsPosMonomial {ι R : Type*} [Zero R] [PartialOrder R] [DecidableEq ι]
    (M : Matrix ι ι R) : Prop :=
  ∃ (σ : Equiv.Perm ι) (w : ι → R), (∀ i, 0 < w i) ∧
    ∀ i j, M i j = if σ j = i then w i else 0

theorem isPosMonomial_def {ι R : Type*} [Zero R] [PartialOrder R] [DecidableEq ι]
    (M : Matrix ι ι R) :
    IsPosMonomial M ↔
      ∃ (σ : Equiv.Perm ι) (w : ι → R), (∀ i, 0 < w i) ∧
        ∀ i j, M i j = if σ j = i then w i else 0 :=
  Iff.rfl

@[simp, grind =] theorem isPosMonomial_iff {ι R : Type*} [Zero R] [PartialOrder R]
    [DecidableEq ι] (M : Matrix ι ι R) :
    IsPosMonomial M ↔
      ∃ (σ : Equiv.Perm ι) (w : ι → R), (∀ i, 0 < w i) ∧
        ∀ i j, M i j = if σ j = i then w i else 0 :=
  Iff.rfl

private lemma nonneg_mul_eq_one_row_unique {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hAB : A * B = 1) (hBA : B * A = 1) :
    (∀ i, ∃ j, 0 < A i j) ∧ ∀ i j₁ j₂, 0 < B i j₁ → 0 < B i j₂ → j₁ = j₂ := by
  have hex : ∀ i, ∃ j, 0 < A i j := fun i ↦ by
    have hdiag : (A * B) i i = 1 := by simp [hAB]
    rw [Matrix.mul_apply] at hdiag
    by_contra hall
    push Not at hall
    have hzero : ∀ j, A i j = 0 := fun j ↦ le_antisymm (hall j) (hA i j)
    have hsum : ∑ j, A i j * B j i = 0 := by simp [hzero]
    exact zero_ne_one (hsum.symm.trans hdiag)
  have hex_col : ∀ i, ∃ k, 0 < A k i := fun i ↦ by
    have hdiag : (B * A) i i = 1 := by simp [hBA]
    rw [Matrix.mul_apply] at hdiag
    by_contra hall
    push Not at hall
    have hzero : ∀ k, A k i = 0 := fun k ↦ le_antisymm (hall k) (hA k i)
    have hsum : ∑ k, B i k * A k i = 0 := by simp [hzero]
    exact zero_ne_one (hsum.symm.trans hdiag)
  refine ⟨hex, fun i j₁ j₂ hj₁ hj₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨k, hk⟩ := hex_col i
  have hterm_zero : ∀ j, k ≠ j → A k i * B i j = 0 := fun j hkj ↦ by
    have hoff : (A * B) k j = 0 := by simp [hAB, hkj]
    rw [Matrix.mul_apply] at hoff
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hA k r) (hB r j)).mp
      hoff i (Finset.mem_univ i)
  by_cases hkj₁ : k = j₁
  · exact absurd (hterm_zero j₂ (hkj₁.symm ▸ hne)) (mul_pos hk hj₂).ne'
  · exact absurd (hterm_zero j₁ hkj₁) (mul_pos hk hj₁).ne'

/-- An invertible square matrix over a linearly ordered field is positive monomial if and only if
both `M` and `M⁻¹` are entrywise nonnegative. -/
theorem isPosMonomial_iff_nonneg_and_inv_nonneg {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix ι ι R} (hM : IsUnit M.det) :
    IsPosMonomial M ↔ (∀ i j, 0 ≤ M i j) ∧ (∀ i j, 0 ≤ M⁻¹ i j) := by
  constructor
  · rintro ⟨σ, w, hw, hMeq⟩
    have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
      rw [hMeq i j]; split_ifs with h; exacts [(hw i).le, le_rfl]
    let N : Matrix ι ι R := Matrix.of fun i j ↦ if σ i = j then (w (σ i))⁻¹ else 0
    have hMN : M * N = 1 := by
      ext i j
      simp only [Matrix.mul_apply, hMeq, N, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp [mul_inv_cancel₀ (hw i).ne']
      · intro k _ hk; simp [show σ k ≠ i from fun h ↦ hk (σ.eq_symm_apply.mpr h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Matrix.inv_eq_right_inv hMN]
    refine ⟨hM_nn, fun i j ↦ ?_⟩
    simp only [N, Matrix.of_apply]
    split_ifs with h; exacts [inv_nonneg.mpr (hw (σ i)).le, le_rfl]
  · rintro ⟨hM_nn, hMinv_nn⟩
    have hmulL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
    have hmulR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have ⟨_, hrow_uniq⟩ := nonneg_mul_eq_one_row_unique hMinv_nn hM_nn hmulL hmulR
    have hMtr : ∀ i j, 0 ≤ Mᵀ i j := fun i j ↦ hM_nn j i
    have hMinvtr : ∀ i j, 0 ≤ (M⁻¹)ᵀ i j := fun i j ↦ hMinv_nn j i
    have htrL : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hmulR, Matrix.transpose_one]
    have htrR : Mᵀ * (M⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hmulL, Matrix.transpose_one]
    have ⟨hcol_ex, _⟩ := nonneg_mul_eq_one_row_unique hMtr hMinvtr htrR htrL
    have ⟨_, hcol_uniqM⟩ := nonneg_mul_eq_one_row_unique hMinvtr hMtr htrL htrR
    choose f hf using hcol_ex
    have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦
      hrow_uniq (f j₁) j₁ j₂ (hf j₁) (heq ▸ hf j₂)
    let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, fun i ↦ M i (σ.symm i), fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hf' : f (σ.symm i) = i := σ.apply_symm_apply i
      simpa [hf'] using hf (σ.symm i)
    · split_ifs with h
      · subst h; simp
      · by_contra hne
        exact h (hcol_uniqM j (σ j) i (hf j) (lt_of_le_of_ne (hM_nn i j) (Ne.symm hne)))

private lemma card_diagLexFinset (m n : ℕ) :
    (Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 = (ofLex p).2.1).card = min m n := by
  let g : Fin (min m n) → Fin m ×ₗ Fin n := fun t ↦
    toLex (⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_left m n)⟩,
      ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right m n)⟩)
  have hginj : Function.Injective g := fun a b hab ↦ by
    have h1 := congrArg (fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1) hab
    exact Fin.ext h1
  have himg : Finset.image g Finset.univ =
      Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 = (ofLex p).2.1 := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, g]
    constructor
    · rintro ⟨t, rfl⟩; rfl
    · intro h
      refine ⟨⟨(ofLex p).1.1, lt_min (ofLex p).1.2 (h ▸ (ofLex p).2.2)⟩, ?_⟩
      apply toLex.symm.injective
      ext <;> simp [h]
  rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_fin]

private lemma card_offDiagLexFinset (m n : ℕ) :
    (Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 ≠ (ofLex p).2.1).card =
      m * n - min m n := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m ×ₗ Fin n))) (fun p ↦ (ofLex p).1.1 = (ofLex p).2.1)
  have huniv : (Finset.univ : Finset (Fin m ×ₗ Fin n)).card = m * n := by
    simp [Fintype.card_prod]
  rw [card_diagLexFinset m n, huniv] at hpart
  have heq : (Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 ≠ (ofLex p).2.1) =
      (Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ ¬(ofLex p).1.1 = (ofLex p).2.1) := rfl
  rw [heq]
  omega

private noncomputable def diagFirstFun (m n : ℕ) (t : Fin (m * n)) : Fin m × Fin n :=
  if h : t.1 < min m n then
    (⟨t.1, lt_of_lt_of_le h (Nat.min_le_left m n)⟩,
      ⟨t.1, lt_of_lt_of_le h (Nat.min_le_right m n)⟩)
  else
    ofLex ((Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦
      (ofLex p).1.1 ≠ (ofLex p).2.1).orderEmbOfFin
        (card_offDiagLexFinset m n) ⟨t.1 - min m n, by omega⟩)

private lemma injective_diagFirstFun (m n : ℕ) : Function.Injective (diagFirstFun m n) := by
  let s : Finset (Fin m ×ₗ Fin n) :=
    Finset.univ.filter fun p ↦ (ofLex p).1.1 ≠ (ofLex p).2.1
  let offEmb : Fin (m * n - min m n) ↪o Fin m ×ₗ Fin n :=
    s.orderEmbOfFin (card_offDiagLexFinset m n)
  intro a b hab
  by_cases ha : a.1 < min m n <;> by_cases hb : b.1 < min m n
  · simp only [diagFirstFun, ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab.1
  · simp only [diagFirstFun, ha, hb, ↓reduceDIte] at hab
    have hb_idx : b.1 - min m n < m * n - min m n := by omega
    have hmem := Finset.orderEmbOfFin_mem s (card_offDiagLexFinset m n) ⟨b.1 - min m n, hb_idx⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : (ofLex (offEmb ⟨b.1 - min m n, hb_idx⟩)).1.1 =
        (ofLex (offEmb ⟨b.1 - min m n, hb_idx⟩)).2.1 := by
      change (ofLex (s.orderEmbOfFin _ _)).1.1 = (ofLex (s.orderEmbOfFin _ _)).2.1
      rw [← hab]
    exact absurd heq hmem
  · simp only [diagFirstFun, ha, hb, ↓reduceDIte] at hab
    have ha_idx : a.1 - min m n < m * n - min m n := by omega
    have hmem := Finset.orderEmbOfFin_mem s (card_offDiagLexFinset m n) ⟨a.1 - min m n, ha_idx⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : (ofLex (offEmb ⟨a.1 - min m n, ha_idx⟩)).1.1 =
        (ofLex (offEmb ⟨a.1 - min m n, ha_idx⟩)).2.1 := by
      change (ofLex (s.orderEmbOfFin _ _)).1.1 = (ofLex (s.orderEmbOfFin _ _)).2.1
      rw [hab]
    exact absurd heq hmem
  · simp only [diagFirstFun, ha, hb, ↓reduceDIte] at hab
    have hlex := ofLex.injective hab
    have hidx := offEmb.injective hlex
    have hsub : a.1 - min m n = b.1 - min m n := congrArg Fin.val hidx
    exact Fin.ext (by omega)

/-- The diagonal-first ordering of `Fin m × Fin n`: indices `0 ≤ t < min m n` enumerate the
diagonal pairs `(t, t)` in increasing order, followed by all off-diagonal pairs `(i, j)` (`i ≠ j`)
in strict lexicographic order. -/
@[no_expose] noncomputable def diagFirstEquiv (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n :=
  Equiv.ofBijective (diagFirstFun m n)
    ((Fintype.bijective_iff_injective_and_card (diagFirstFun m n)).mpr
      ⟨injective_diagFirstFun m n, by simp⟩)

/-- For `t < min m n`, `diagFirstEquiv m n` maps `t` to the diagonal pair `(t, t)`. -/
theorem diagFirstEquiv_apply_of_lt_min {m n : ℕ} {t : Fin (m * n)} (ht : t.1 < min m n) :
    diagFirstEquiv m n t =
      (⟨t.1, lt_of_lt_of_le ht (Nat.min_le_left m n)⟩,
        ⟨t.1, lt_of_lt_of_le ht (Nat.min_le_right m n)⟩) := by
  change diagFirstFun m n t = _
  simp [diagFirstFun, ht]

/-- On diagonal indices `t₁ < t₂ < min m n`, `diagFirstEquiv m n` is strictly increasing on
both coordinates. -/
theorem diagFirstEquiv_lt_min_strictMono {m n : ℕ} {t₁ t₂ : Fin (m * n)}
    (ht₂ : t₂.1 < min m n) (hlt : t₁ < t₂) :
    (diagFirstEquiv m n t₁).1 < (diagFirstEquiv m n t₂).1 ∧
      (diagFirstEquiv m n t₁).2 < (diagFirstEquiv m n t₂).2 := by
  have ht₁ : t₁.1 < min m n := lt_trans hlt ht₂
  rw [diagFirstEquiv_apply_of_lt_min ht₁, diagFirstEquiv_apply_of_lt_min ht₂]
  exact ⟨hlt, hlt⟩

/-- For `min m n ≤ t`, `diagFirstEquiv m n t` is an off-diagonal pair. -/
theorem diagFirstEquiv_offDiag {m n : ℕ} {t : Fin (m * n)} (ht : min m n ≤ t.1) :
    (diagFirstEquiv m n t).1.1 ≠ (diagFirstEquiv m n t).2.1 := by
  have hnot : ¬ t.1 < min m n := not_lt.mpr ht
  change (diagFirstFun m n t).1.1 ≠ (diagFirstFun m n t).2.1
  simp only [diagFirstFun, hnot, ↓reduceDIte]
  have ht_idx : t.1 - min m n < m * n - min m n := by omega
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 ≠ (ofLex p).2.1)
    (card_offDiagLexFinset m n) ⟨t.1 - min m n, ht_idx⟩
  exact (Finset.mem_filter.mp hmem).2

/-- On off-diagonal indices `min m n ≤ t₁ < t₂`, `diagFirstEquiv m n` is strictly increasing
in the lexicographic order on `Fin m × Fin n`. -/
theorem diagFirstEquiv_strictMono_offDiag {m n : ℕ} {t₁ t₂ : Fin (m * n)}
    (ht₁ : min m n ≤ t₁.1) (hlt : t₁ < t₂) :
    toLex (diagFirstEquiv m n t₁) < toLex (diagFirstEquiv m n t₂) := by
  have hnot₁ : ¬ t₁.1 < min m n := not_lt.mpr ht₁
  have hnot₂ : ¬ t₂.1 < min m n := not_lt.mpr (ht₁.trans hlt.le)
  change toLex (diagFirstFun m n t₁) < toLex (diagFirstFun m n t₂)
  simp only [diagFirstFun, hnot₁, hnot₂, ↓reduceDIte, toLex_ofLex]
  have hidx : (⟨t₁.1 - min m n, by omega⟩ : Fin (m * n - min m n)) <
      ⟨t₂.1 - min m n, by omega⟩ := by
    change t₁.1 - min m n < t₂.1 - min m n
    have hval : t₁.1 < t₂.1 := hlt
    omega
  exact ((Finset.univ.filter fun p : Fin m ×ₗ Fin n ↦ (ofLex p).1.1 ≠ (ofLex p).2.1).orderEmbOfFin
    (card_offDiagLexFinset m n)).strictMono hidx

/-- The fixed diagonal-first ordered basis `𝔅` of `Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def diagFirstBasis (m n : ℕ) :
    Module.Basis (Fin (m * n)) ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  (Matrix.stdBasis ℝ (Fin m) (Fin n)).reindex (diagFirstEquiv m n).symm

theorem diagFirstBasis_def (m n : ℕ) :
    diagFirstBasis m n =
      (Matrix.stdBasis ℝ (Fin m) (Fin n)).reindex (diagFirstEquiv m n).symm :=
  rfl

@[simp, grind =] theorem diagFirstBasis_apply (m n : ℕ) (t : Fin (m * n)) :
    diagFirstBasis m n t =
      Matrix.single (diagFirstEquiv m n t).1 (diagFirstEquiv m n t).2 (1 : ℝ) := by
  rw [diagFirstBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    ← Matrix.stdBasis_eq_single]

/-- Coordinates of a matrix `A` in `diagFirstBasis m n` read off the entries of `A` along
`diagFirstEquiv m n`. -/
theorem diagFirstBasis_repr_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (t : Fin (m * n)) :
    (diagFirstBasis m n).repr A t =
      A (diagFirstEquiv m n t).1 (diagFirstEquiv m n t).2 := by
  let c : Fin (m * n) → ℝ := fun s ↦
    A (diagFirstEquiv m n s).1 (diagFirstEquiv m n s).2
  have hdecomp : A = ∑ s : Fin (m * n), c s • diagFirstBasis m n s := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagFirstBasis_apply,
      Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ((diagFirstEquiv m n).symm (i, j))]
    · simp [c]
    · intro s _ hs
      have hne : diagFirstEquiv m n s ≠ (i, j) := fun h ↦
        hs ((diagFirstEquiv m n).eq_symm_apply.mpr h)
      have hnot : ¬((diagFirstEquiv m n s).1 = i ∧ (diagFirstEquiv m n s).2 = j) :=
        fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  conv_lhs => rw [hdecomp]
  exact congrFun ((diagFirstBasis m n).repr_sum_self c) t

/-- The support set `S_{ij}` of standard matrix units appearing with nonzero coefficient in
`L (Matrix.single i j 1)`. -/
def supportSingle {m n R : Type*} [DecidableEq m] [DecidableEq n] [Semiring R]
    (L : Matrix m n R →ₗ[R] Matrix m n R) (i : m) (j : n) : Set (Matrix m n R) :=
  {E | ∃ p q, E = Matrix.single p q 1 ∧ L (Matrix.single i j 1) p q ≠ 0}

theorem supportSingle_def {m n R : Type*} [DecidableEq m] [DecidableEq n] [Semiring R]
    (L : Matrix m n R →ₗ[R] Matrix m n R) (i : m) (j : n) :
    supportSingle L i j =
      {E | ∃ p q, E = Matrix.single p q 1 ∧ L (Matrix.single i j 1) p q ≠ 0} :=
  rfl

@[simp, grind =] theorem mem_supportSingle_iff {m n R : Type*} [DecidableEq m]
    [DecidableEq n] [Semiring R] (L : Matrix m n R →ₗ[R] Matrix m n R) (i : m) (j : n)
    (E : Matrix m n R) :
    E ∈ supportSingle L i j ↔
      ∃ p q, E = Matrix.single p q 1 ∧ L (Matrix.single i j 1) p q ≠ 0 :=
  Iff.rfl

/-- If a linear equivalence `e` on `Matrix (Fin m) (Fin n) ℝ` (`m, n ≥ 1`) sends every standard
matrix unit to an entrywise nonnegative matrix and `e.symm` sends all standard matrix units to
matrices of the same uniform entry sign, then the matrix representation of `e` with respect to the
diagonal-first basis `diagFirstBasis m n` is positive monomial. -/
theorem toMatrix_diagFirstBasis_isPosMonomial {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (he : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q)
    (hesymm : (∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q) ∨
      (∀ i j p q, e.symm (Matrix.single i j 1) p q ≤ 0)) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n)
      e.toLinearMap) := by
  let b := diagFirstBasis m n
  let M : Matrix (Fin (m * n)) (Fin (m * n)) ℝ := LinearMap.toMatrix b b e.toLinearMap
  let N : Matrix (Fin (m * n)) (Fin (m * n)) ℝ := LinearMap.toMatrix b b e.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix_comp b b b e.toLinearMap e.symm.toLinearMap]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext A; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hdet : IsUnit M.det := by
    have h1 : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact IsUnit.of_mul_eq_one N.det h1
  have hinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  have hM_nn : ∀ s t, 0 ≤ M s t := by
    intro s t
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, diagFirstBasis_apply, diagFirstBasis_repr_apply]
    exact he _ _ _ _
  have hN_nn : ∀ s t, 0 ≤ N s t := by
    rcases hesymm with hpos | hneg
    · intro s t
      dsimp only [N]
      rw [LinearMap.toMatrix_apply, diagFirstBasis_apply, diagFirstBasis_repr_apply]
      exact hpos _ _ _ _
    · exfalso
      have hN_np : ∀ s t, N s t ≤ 0 := by
        intro s t
        dsimp only [N]
        rw [LinearMap.toMatrix_apply, diagFirstBasis_apply, diagFirstBasis_repr_apply]
        exact hneg _ _ _ _
      have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
      let t₀ : Fin (m * n) := ⟨0, hmn⟩
      have hdiag : (M * N) t₀ t₀ = 1 := by simp [hMN]
      rw [Matrix.mul_apply] at hdiag
      have hle : ∑ k, M t₀ k * N k t₀ ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hM_nn t₀ k) (hN_np k t₀)
      linarith
  exact (isPosMonomial_iff_nonneg_and_inv_nonneg hdet).mpr ⟨hM_nn, hinv ▸ hN_nn⟩

/-- Under the hypotheses of `toMatrix_diagFirstBasis_isPosMonomial`, `e` acts as a
positively weighted permutation on the standard matrix units, with explicit inverse action. -/
theorem exists_perm_pos_weight_of_nonneg_and_symm_same_sign {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (he : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q)
    (hesymm : (∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q) ∨
      (∀ i j p q, e.symm (Matrix.single i j 1) p q ≤ 0)) :
    ∃ (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ), (∀ p, 0 < w p) ∧
      (∀ i j, e (Matrix.single i j 1) =
        w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
      (∀ i j, e.symm (Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) =
        (w (i, j))⁻¹ • Matrix.single i j 1) := by
  obtain ⟨τ, u, hu, hMeq⟩ :=
    toMatrix_diagFirstBasis_isPosMonomial hm hn e he hesymm
  let φ : Fin (m * n) ≃ Fin m × Fin n := diagFirstEquiv m n
  let σ : Equiv.Perm (Fin m × Fin n) := (φ.symm.trans τ).trans φ
  let w : Fin m × Fin n → ℝ := fun p ↦ u (τ (φ.symm p))
  have hw : ∀ p, 0 < w p := fun p ↦ hu _
  have he_act : ∀ i j, e (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1 := by
    intro i j
    ext p q
    let t : Fin (m * n) := φ.symm (i, j)
    let s : Fin (m * n) := φ.symm (p, q)
    have hMst : (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n)
        e.toLinearMap) s t = e (Matrix.single i j 1) p q := by
      rw [LinearMap.toMatrix_apply, diagFirstBasis_apply, diagFirstBasis_repr_apply]
      have ht : diagFirstEquiv m n t = (i, j) := φ.apply_symm_apply (i, j)
      have hs : diagFirstEquiv m n s = (p, q) := φ.apply_symm_apply (p, q)
      rw [ht, hs]
      rfl
    rw [← hMst, hMeq s t]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    by_cases h : τ t = s
    · have hσ : σ (i, j) = (p, q) := by
        simp [σ, t, h, s]
      simp [h, hσ, w, t]
    · have hσ : σ (i, j) ≠ (p, q) := by
        intro heq
        apply h
        have h1 : φ (τ t) = (p, q) := heq
        exact φ.injective (h1.trans (φ.apply_symm_apply (p, q)).symm)
      have hnot : ¬((σ (i, j)).1 = p ∧ (σ (i, j)).2 = q) := fun ⟨h1, h2⟩ ↦ hσ (Prod.ext h1 h2)
      simp [h, hnot]
  refine ⟨σ, w, hw, he_act, fun i j ↦ ?_⟩
  have h1 := congrArg e.symm (he_act i j)
  rw [e.symm_apply_apply, map_smul] at h1
  have h2 := congrArg (fun M ↦ (w (i, j))⁻¹ • M) h1.symm
  simpa [smul_smul, inv_mul_cancel₀ (hw (i, j)).ne'] using h2

/-- Unique existence of the permutation `σ` and positive weight function `w` representing `e` on
standard matrix units under the hypotheses of
`toMatrix_diagFirstBasis_isPosMonomial`. -/
theorem existsUnique_perm_pos_weight_of_nonneg_and_symm_same_sign {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (he : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q)
    (hesymm : (∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q) ∨
      (∀ i j p q, e.symm (Matrix.single i j 1) p q ≤ 0)) :
    ∃! sw : Equiv.Perm (Fin m × Fin n) × (Fin m × Fin n → ℝ),
      (∀ p, 0 < sw.2 p) ∧
      (∀ i j, e (Matrix.single i j 1) =
        sw.2 (i, j) • Matrix.single (sw.1 (i, j)).1 (sw.1 (i, j)).2 1) ∧
      (∀ i j, e.symm (Matrix.single (sw.1 (i, j)).1 (sw.1 (i, j)).2 1) =
        (sw.2 (i, j))⁻¹ • Matrix.single i j 1) := by
  obtain ⟨σ, w, hw, he_act, hesymm_act⟩ :=
    exists_perm_pos_weight_of_nonneg_and_symm_same_sign hm hn e he hesymm
  refine ⟨(σ, w), ⟨hw, he_act, hesymm_act⟩, ?_⟩
  rintro ⟨σ', w'⟩ ⟨hw', he_act', _⟩
  dsimp only at hw' he_act'
  have hσ_eq : σ' = σ := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    have hmat : w' (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 (1 : ℝ) =
        w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 (1 : ℝ) := by
      rw [← he_act' i j, he_act i j]
    have hentry := congrFun (congrFun hmat (σ' (i, j)).1) (σ' (i, j)).2
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
      mul_one] at hentry
    have hpq : (σ (i, j)).1 = (σ' (i, j)).1 ∧ (σ (i, j)).2 = (σ' (i, j)).2 := by
      by_contra hnot
      simp only [hnot, ↓reduceIte, mul_zero] at hentry
      exact (hw' (i, j)).ne' hentry
    exact Prod.ext hpq.1.symm hpq.2.symm
  subst hσ_eq
  refine Prod.ext rfl ?_
  funext ⟨i, j⟩
  have hmat : w' (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 (1 : ℝ) =
      w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 (1 : ℝ) := by
    rw [← he_act' i j, he_act i j]
  have hentry := congrFun (congrFun hmat (σ' (i, j)).1) (σ' (i, j)).2
  simpa [Matrix.single_apply] using hentry

/-- Under the hypotheses of `toMatrix_diagFirstBasis_isPosMonomial`, the support sets
`supportSingle e.toLinearMap i j` are pairwise disjoint singletons indexed by a permutation
`σ` of `Fin m × Fin n`, with `∀ i j, (supportSingle e.toLinearMap i j).Nonempty`. -/
theorem supportSingle_eq_singleton_and_disjoint {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (he : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q)
    (hesymm : (∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q) ∨
      (∀ i j p q, e.symm (Matrix.single i j 1) p q ≤ 0)) :
    ∃ σ : Equiv.Perm (Fin m × Fin n),
      (∀ i j, supportSingle e.toLinearMap i j =
        {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
      (∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (supportSingle e.toLinearMap i j)
          (supportSingle e.toLinearMap k l)) := by
  obtain ⟨σ, w, hw, he_act, _⟩ :=
    exists_perm_pos_weight_of_nonneg_and_symm_same_sign hm hn e he hesymm
  have hsing : ∀ i j, supportSingle e.toLinearMap i j =
      {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1} := by
    intro i j
    ext E
    simp only [mem_supportSingle_iff, Set.mem_singleton_iff, LinearEquiv.coe_coe, he_act,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    constructor
    · rintro ⟨p, q, rfl, hne⟩
      have hpq : (σ (i, j)).1 = p ∧ (σ (i, j)).2 = q := by
        by_contra h
        simp [h] at hne
      rw [hpq.1, hpq.2]
    · rintro rfl
      refine ⟨(σ (i, j)).1, (σ (i, j)).2, rfl, ?_⟩
      simpa using (hw (i, j)).ne'
  refine ⟨σ, hsing, fun i j k l hne ↦ ?_⟩
  rw [hsing i j, hsing k l, Set.disjoint_singleton]
  intro heq
  have h1 := congrFun (congrFun heq (σ (i, j)).1) (σ (i, j)).2
  simp only [Matrix.single_apply, and_self, ↓reduceIte] at h1
  have hσeq : σ (i, j) = σ (k, l) := by
    by_contra hneq
    have hnot : ¬((σ (k, l)).1 = (σ (i, j)).1 ∧ (σ (k, l)).2 = (σ (i, j)).2) :=
      fun ⟨h1', h2'⟩ ↦ hneq (Prod.ext h1'.symm h2'.symm)
    simp [hnot] at h1
  exact hne (σ.injective hσeq)

end PositiveMonomial

/-! ### 5. `2 × 2` minor sign-flip perturbation helpers -/

section MinorPerturbationHelpers

/-- Two quantities of strictly opposite sign cannot both be made nonnegative by a single unit
sign `ε₂ : ℤˣ`. -/
theorem not_exists_unit_sign_of_mul_neg {d₁ d₂ : ℝ} (h : d₁ * d₂ < 0) :
    ¬ ∃ ε₂ : ℤˣ, 0 ≤ (ε₂ : ℝ) * d₁ ∧ 0 ≤ (ε₂ : ℝ) * d₂ := by
  rintro ⟨ε₂, h1, h2⟩
  rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2
    nlinarith
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1 h2
    nlinarith

/-- Given four strictly positive reals, there exists `c > 0` simultaneously making `c * a₁ - b₁`
positive and `b₂ - c * a₂` negative. -/
theorem exists_pos_mul_sub_opposite_signs {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∃ c : ℝ, 0 < c ∧ 0 < c * a₁ - b₁ ∧ b₂ - c * a₂ < 0 := by
  let q₁ : ℝ := b₁ / a₁
  let q₂ : ℝ := b₂ / a₂
  have hq₁ : 0 < q₁ := div_pos hb₁ ha₁
  have hq₂ : 0 < q₂ := div_pos hb₂ ha₂
  refine ⟨q₁ + q₂ + 1, by linarith, ?_, ?_⟩
  · have hc1 : b₁ / a₁ < q₁ + q₂ + 1 := by change q₁ < q₁ + q₂ + 1; linarith
    have := (div_lt_iff₀ ha₁).mp hc1
    linarith
  · have hc2 : b₂ / a₂ < q₁ + q₂ + 1 := by change q₂ < q₁ + q₂ + 1; linarith
    have := (div_lt_iff₀ ha₂).mp hc2
    linarith

/-- Given four strictly positive reals, there exists `c > 0` simultaneously making `c ^ 2 * a₁ - b₁`
positive and `b₂ - c ^ 2 * a₂` negative. -/
theorem exists_pos_sq_mul_sub_opposite_signs {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∃ c : ℝ, 0 < c ∧ 0 < c ^ 2 * a₁ - b₁ ∧ b₂ - c ^ 2 * a₂ < 0 := by
  obtain ⟨d, hd, hd1, hd2⟩ := exists_pos_mul_sub_opposite_signs ha₁ hb₁ ha₂ hb₂
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, ?_, ?_⟩ <;> rwa [Real.sq_sqrt hd.le]

/-- Given `a, b > 0`, there exists `c > 0` with `c * a - b < 0`. -/
theorem exists_pos_mul_sub_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c * a - b < 0 := by
  refine ⟨b / (2 * a), div_pos hb (by linarith), ?_⟩
  have hmul : b / (2 * a) * a = b / 2 := by field_simp [ha.ne']
  linarith

/-- Given a unit sign `ε₂ : ℤˣ` and `a, b > 0`, there exists `c > 0` making
`(ε₂ : ℝ) * (c * a - b) < 0`. -/
theorem exists_pos_sign_mul_sub_neg (ε₂ : ℤˣ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ (ε₂ : ℝ) * (c * a - b) < 0 := by
  rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · obtain ⟨c, hc, hneg⟩ := exists_pos_mul_sub_neg ha hb
    exact ⟨c, hc, by simpa using hneg⟩
  · refine ⟨b / a + 1, by positivity, ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hmul : (b / a + 1) * a = b + a := by field_simp [ha.ne']
    linarith

/-- Given a unit sign `ε₂ : ℤˣ` and `a, b > 0`, there exists `c > 0` making
`(ε₂ : ℝ) * (b - c * a) < 0`. -/
theorem exists_pos_sign_sub_mul_neg (ε₂ : ℤˣ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ (ε₂ : ℝ) * (b - c * a) < 0 := by
  obtain ⟨c, hc, hneg⟩ := exists_pos_sign_mul_sub_neg (-ε₂) ha hb
  refine ⟨c, hc, ?_⟩
  push_cast at hneg
  linarith

/-- Given a unit sign `ε₂ : ℤˣ` and `a, b > 0`, there exists `c > 0` making
`(ε₂ : ℝ) * (c ^ 2 * a - b) < 0`. -/
theorem exists_pos_sign_sq_mul_sub_neg (ε₂ : ℤˣ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ (ε₂ : ℝ) * (c ^ 2 * a - b) < 0 := by
  obtain ⟨d, hd, hneg⟩ := exists_pos_sign_mul_sub_neg ε₂ ha hb
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, ?_⟩
  rwa [Real.sq_sqrt hd.le]

/-- Given a unit sign `ε₂ : ℤˣ` and `a, b > 0`, there exists `c > 0` making
`(ε₂ : ℝ) * (b - c ^ 2 * a) < 0`. -/
theorem exists_pos_sign_sub_sq_mul_neg (ε₂ : ℤˣ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ (ε₂ : ℝ) * (b - c ^ 2 * a) < 0 := by
  obtain ⟨d, hd, hneg⟩ := exists_pos_sign_sub_mul_neg ε₂ ha hb
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, ?_⟩
  rwa [Real.sq_sqrt hd.le]

end MinorPerturbationHelpers

end Papers.arxiv_2408_02428
