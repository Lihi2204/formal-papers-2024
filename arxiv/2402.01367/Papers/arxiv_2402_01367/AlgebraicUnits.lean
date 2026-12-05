module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalemUnits
public import Mathlib.Analysis.Complex.Order
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Complex Embeddings of $\mathbb{Q}(\delta)$, Lattice Finiteness, and Short-Interval Primes

This module develops the complex field embedding, denominator clearing, Northcott finiteness, unit
exponent periodicity, and short-interval prime existence results used in the proofs of Theorem A,
Theorem B, and Theorem C of `main.tex` (`arXiv:2402.01367`), building
on the canonical algebraic, Pisot, and Salem unit predicates from
`PaperLib.NumberTheory.AlgebraicIntegers.PisotSalemUnits`.

## Main declarations

* `Papers.«arxiv-2402.01367».canonicalComplexEmbedding`,
  `Papers.«arxiv-2402.01367».algHom_eq_canonicalComplexEmbedding_iff`,
  `Papers.«arxiv-2402.01367».adjoin_int_subset_adjoin_rat`,
  `Papers.«arxiv-2402.01367».algHom_gen_mem_rootSet`,
  `Papers.«arxiv-2402.01367».exists_algHom_of_mem_rootSet`,
  `Papers.«arxiv-2402.01367».exists_ne_canonicalComplexEmbedding_of_isAlgebraicUnit_of_one_lt`,
  `Papers.«arxiv-2402.01367».norm_algHom_gen_lt_one_of_isPisot`,
  `Papers.«arxiv-2402.01367».norm_algHom_gen_le_one_of_isPisot_or_isSalem`
* `Papers.«arxiv-2402.01367».exists_pos_nat_mul_mem_adjoin_int`,
  `Papers.«arxiv-2402.01367».exists_pos_nat_and_int_poly_of_finite_subset_adjoin`,
  `Papers.«arxiv-2402.01367».finite_adjoin_int_of_norm_complexEmbedding_lt`,
  `Papers.«arxiv-2402.01367».infinite_mul_pow_sub_one_mem_adjoin_int`
* `Papers.«arxiv-2402.01367».exists_nat_forall_gt_exists_prime_mem_Ioo`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Proposition 8
  (`\label{prop:HardyWright}`):
  `Papers.«arxiv-2402.01367».exists_nat_forall_gt_exists_prime_mem_Ioo`
- `main.tex` (`arXiv:2402.01367`), Theorem B
  (`\label{thm:necessary}`) and Lemma 10 (`\label{l:deltaAlgebraic4}`):
  `Papers.«arxiv-2402.01367».canonicalComplexEmbedding`,
  `Papers.«arxiv-2402.01367».canonicalComplexEmbedding_def`,
  `Papers.«arxiv-2402.01367».canonicalComplexEmbedding_apply`,
  `Papers.«arxiv-2402.01367».algHom_eq_canonicalComplexEmbedding_iff`,
  `Papers.«arxiv-2402.01367».algHom_gen_mem_rootSet`,
  `Papers.«arxiv-2402.01367».exists_algHom_of_mem_rootSet`,
  `Papers.«arxiv-2402.01367».exists_ne_canonicalComplexEmbedding_of_isAlgebraicUnit_of_one_lt`,
  `Papers.«arxiv-2402.01367».norm_algHom_gen_le_one_of_isPisot_or_isSalem`,
  `Papers.«arxiv-2402.01367».exists_pos_nat_and_int_poly_of_finite_subset_adjoin`
- `main.tex` (`arXiv:2402.01367`), Theorem C
  (`\label{thm:sufficient}`) and Lemma 11 (`\label{le:pomoc1}`):
  `Papers.«arxiv-2402.01367».adjoin_int_subset_adjoin_rat`,
  `Papers.«arxiv-2402.01367».norm_algHom_gen_lt_one_of_isPisot`,
  `Papers.«arxiv-2402.01367».exists_pos_nat_mul_mem_adjoin_int`,
  `Papers.«arxiv-2402.01367».finite_adjoin_int_of_norm_complexEmbedding_lt`,
  `Papers.«arxiv-2402.01367».infinite_mul_pow_sub_one_mem_adjoin_int`
-/

@[expose] public section

namespace Papers.arxiv_2402_01367

open Filter Finset Polynomial
open scoped IntermediateField ComplexOrder Topology

private lemma aeval_mem_adjoin_int (x : ℝ) (P : ℤ[X]) :
    aeval x P ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨P, rfl⟩

/-! ### Complex Embeddings of `ℚ⟮δ⟯` and Algebraic Integer Lattice Properties -/

/-- The canonical complex embedding of the intermediate field `ℚ⟮δ⟯ ≤ ℝ` into `ℂ`, induced by the
inclusion `ℚ⟮δ⟯ → ℝ → ℂ`. -/
noncomputable def canonicalComplexEmbedding (δ : ℝ) : ℚ⟮δ⟯ →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp ℚ⟮δ⟯.val).toRatAlgHom

/-- Definitional characterization of `canonicalComplexEmbedding`. -/
theorem canonicalComplexEmbedding_def (δ : ℝ) :
    canonicalComplexEmbedding δ = (Complex.ofRealHom.comp ℚ⟮δ⟯.val).toRatAlgHom := rfl

@[simp, grind =] theorem canonicalComplexEmbedding_apply (δ : ℝ) (x : ℚ⟮δ⟯) :
    canonicalComplexEmbedding δ x = ((x : ℝ) : ℂ) := rfl

/-- A `ℚ`-algebra embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` equals `canonicalComplexEmbedding δ` if and only if
it maps the generator `δ` to `(δ : ℂ)`. -/
theorem algHom_eq_canonicalComplexEmbedding_iff {δ : ℝ} (ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ) :
    ψ = canonicalComplexEmbedding δ ↔
      ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ = (δ : ℂ) := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ IntermediateField.adjoin_algHom_ext ℚ fun x hx ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hx with rfl
  simpa using h

/-- The integer subalgebra `Algebra.adjoin ℤ {δ}` is contained in the simple field extension
`ℚ⟮δ⟯`. -/
theorem adjoin_int_subset_adjoin_rat (δ : ℝ) :
    (Algebra.adjoin ℤ ({δ} : Set ℝ) : Set ℝ) ⊆ (ℚ⟮δ⟯ : Set ℝ) :=
  show Algebra.adjoin ℤ ({δ} : Set ℝ) ≤ ℚ⟮δ⟯.toSubalgebra.restrictScalars ℤ from
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ δ))

private lemma minpoly_rat_adjoin_gen (δ : ℝ) :
    minpoly ℚ (⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ : ℚ⟮δ⟯) = minpoly ℚ δ :=
  (minpoly.algHom_eq ℚ⟮δ⟯.val ℚ⟮δ⟯.val.injective
    ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩).symm

/-- For `δ : ℝ` algebraic over `ℚ`, every complex embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` sends the generator
`δ` into `(minpoly ℚ δ).rootSet ℂ`. -/
theorem algHom_gen_mem_rootSet {δ : ℝ} (hδ : IsAlgebraic ℚ δ) (ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ) :
    ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ ∈ (minpoly ℚ δ).rootSet ℂ := by
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  rw [mem_rootSet_of_ne (minpoly.ne_zero hδ.isIntegral), ← minpoly_rat_adjoin_gen δ,
    aeval_algHom_apply, minpoly.aeval, map_zero]

/-- For `δ : ℝ` algebraic over `ℚ` and any complex root `η ∈ (minpoly ℚ δ).rootSet ℂ`, there exists
a `ℚ`-algebra embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` sending `δ` to `η`. -/
theorem exists_algHom_of_mem_rootSet {δ : ℝ} (hδ : IsAlgebraic ℚ δ) {η : ℂ}
    (hη : η ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ, ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ = η := by
  have : Algebra.IsAlgebraic ℚ ℚ⟮δ⟯ := IntermediateField.isAlgebraic_adjoin_simple hδ.isIntegral
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  rw [← minpoly_rat_adjoin_gen δ, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ g] at hη
  exact hη

/-- Every real algebraic unit `δ > 1` admits at least one non-identical complex embedding
`ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` (`ψ ≠ canonicalComplexEmbedding δ`). -/
theorem exists_ne_canonicalComplexEmbedding_of_isAlgebraicUnit_of_one_lt {δ : ℝ}
    (hu : δ.IsAlgebraicUnit) (h1 : 1 < δ) :
    ∃ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ, ψ ≠ canonicalComplexEmbedding δ := by
  have ⟨hint, hunit⟩ := Real.isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mp hu
  have hnot_int : δ ∉ Set.range (algebraMap ℤ ℝ) := by
    rintro ⟨n, hn⟩
    rw [eq_intCast] at hn
    have hmin : minpoly ℤ (n : ℝ) = X - C n :=
      minpoly.eq_X_sub_C_of_algebraMap_inj n (RingHom.injective_int (algebraMap ℤ ℝ))
    rw [← hn, hmin, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, Int.isUnit_iff] at hunit
    have hn_le : n ≤ 1 := by omega
    have hδ_le : δ ≤ 1 := hn ▸ (by exact_mod_cast hn_le)
    linarith
  have hdeg2 : 2 ≤ (minpoly ℚ δ).natDegree := by
    rw [hint.natDegree_minpoly_rat_eq]
    exact (minpoly.two_le_natDegree_iff hint).mpr hnot_int
  have hcard : Fintype.card ((minpoly ℚ δ).rootSet ℂ) = (minpoly ℚ δ).natDegree :=
    Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible hint.tower_top).separable
      (IsAlgClosed.splits _)
  have h1lt : 1 < Fintype.card ((minpoly ℚ δ).rootSet ℂ) := by omega
  let δc : (minpoly ℚ δ).rootSet ℂ :=
    ⟨(δ : ℂ), ofReal_mem_rootSet_minpoly hint.tower_top.isAlgebraic⟩
  obtain ⟨η, hη_ne⟩ := Fintype.exists_ne_of_one_lt_card h1lt δc
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_mem_rootSet hint.tower_top.isAlgebraic η.2
  refine ⟨ψ, fun h_eq ↦ hη_ne (Subtype.ext ?_)⟩
  rw [← hψ, (algHom_eq_canonicalComplexEmbedding_iff ψ).mp h_eq]

/-- For a Pisot number `δ`, every non-identical complex embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` maps the
generator `δ` strictly inside the open unit disk `‖ψ δ‖ < 1`. -/
theorem norm_algHom_gen_lt_one_of_isPisot {δ : ℝ} (hδ : TauCeti.IsPisot δ) {ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ}
    (hne : ψ ≠ canonicalComplexEmbedding δ) :
    ‖ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩‖ < 1 :=
  hδ.hasConjugatesLtOne.norm_lt_one
    (algHom_gen_mem_rootSet hδ.isIntegral.tower_top.isAlgebraic ψ)
    (mt (algHom_eq_canonicalComplexEmbedding_iff ψ).mpr hne)

/-- For a Pisot or Salem number `δ`, every non-identical complex embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` maps
the generator `δ` into the closed unit disk `‖ψ δ‖ ≤ 1`. -/
theorem norm_algHom_gen_le_one_of_isPisot_or_isSalem {δ : ℝ} (hδ : TauCeti.IsPisot δ ∨ δ.IsSalem)
    {ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ} (hne : ψ ≠ canonicalComplexEmbedding δ) :
    ‖ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩‖ ≤ 1 := by
  rcases hδ with hp | hs
  · exact (norm_algHom_gen_lt_one_of_isPisot hp hne).le
  · exact hs.norm_le_one
      (algHom_gen_mem_rootSet hs.isIntegral.tower_top.isAlgebraic ψ)
      (mt (algHom_eq_canonicalComplexEmbedding_iff ψ).mpr hne)

private lemma exists_pos_nat_mul_mem_adjoin_int_single {δ : ℝ} (hδ : IsIntegral ℤ δ) {d : ℝ}
    (hd : d ∈ (ℚ⟮δ⟯ : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * d ∈ Algebra.adjoin ℤ ({δ} : Set ℝ) := by
  have hmem : d ∈ Algebra.adjoin ℚ ({δ} : Set ℝ) := by
    rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hδ.tower_top.isAlgebraic]
  refine Algebra.adjoin_induction
    (fun x hx ↦ ⟨1, Nat.one_pos, by
      rcases Set.mem_singleton_iff.mp hx with rfl
      rw [Nat.cast_one, one_mul]
      exact Algebra.self_mem_adjoin_singleton ℤ x⟩)
    (fun r ↦ ⟨r.den, r.den_pos, ?_⟩)
    (fun x y _ _ ⟨q₁, hq₁, hx₁⟩ ⟨q₂, hq₂, hy₂⟩ ↦ ⟨q₁ * q₂, Nat.mul_pos hq₁ hq₂, ?_⟩)
    (fun x y _ _ ⟨q₁, hq₁, hx₁⟩ ⟨q₂, hq₂, hy₂⟩ ↦ ⟨q₁ * q₂, Nat.mul_pos hq₁ hq₂, ?_⟩) hmem
  · have hr : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num r
    rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, hr]
    exact Subalgebra.intCast_mem _ r.num
  · rw [Nat.cast_mul, show (q₁ : ℝ) * (q₂ : ℝ) * (x + y) =
        (q₂ : ℝ) * ((q₁ : ℝ) * x) + (q₁ : ℝ) * ((q₂ : ℝ) * y) by ring]
    exact add_mem (mul_mem (Subalgebra.natCast_mem _ q₂) hx₁)
      (mul_mem (Subalgebra.natCast_mem _ q₁) hy₂)
  · rw [Nat.cast_mul, show (q₁ : ℝ) * (q₂ : ℝ) * (x * y) =
        ((q₁ : ℝ) * x) * ((q₂ : ℝ) * y) by ring]
    exact mul_mem hx₁ hy₂

/-- For an algebraic integer `δ : ℝ` and any finite subset `S ⊆ ℚ⟮δ⟯`, there exists a positive
natural number `q` clearing denominators simultaneously so that `(q : ℝ) * d ∈ Algebra.adjoin ℤ {δ}`
for all `d ∈ S`. -/
theorem exists_pos_nat_mul_mem_adjoin_int {δ : ℝ} (hδ : IsIntegral ℤ δ) {S : Set ℝ}
    (hSfin : S.Finite) (hS : S ⊆ (ℚ⟮δ⟯ : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∀ d ∈ S, (q : ℝ) * d ∈ Algebra.adjoin ℤ ({δ} : Set ℝ) := by
  classical
  obtain ⟨T, rfl⟩ := hSfin.exists_finset_coe
  clear hSfin
  induction T using Finset.induction with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | insert a T _ ih =>
    have ha_in : a ∈ (ℚ⟮δ⟯ : Set ℝ) := hS (Finset.mem_coe.mpr (Finset.mem_insert_self a T))
    have hT_sub : (T : Set ℝ) ⊆ (ℚ⟮δ⟯ : Set ℝ) :=
      (Finset.coe_subset.mpr (Finset.subset_insert a T)).trans hS
    obtain ⟨q₁, hq₁, ha⟩ := exists_pos_nat_mul_mem_adjoin_int_single hδ ha_in
    obtain ⟨q₂, hq₂, hT⟩ := ih hT_sub
    refine ⟨q₁ * q₂, Nat.mul_pos hq₁ hq₂, fun d hd ↦ ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hd
    rcases hd with rfl | hdT
    · rw [Nat.cast_mul, show (q₁ : ℝ) * (q₂ : ℝ) * d = (q₂ : ℝ) * ((q₁ : ℝ) * d) by ring]
      exact mul_mem (Subalgebra.natCast_mem _ q₂) ha
    · rw [Nat.cast_mul, mul_assoc]
      exact mul_mem (Subalgebra.natCast_mem _ q₁) (hT d hdT)

/-- For an algebraic integer `δ : ℝ` and any finite subset `S ⊆ ℚ⟮δ⟯`, there exists a positive
integer `q` such that every `d ∈ S` has the form `(aeval δ P) / q` for some integer polynomial
`P : ℤ[X]` of degree strictly smaller than `(minpoly ℤ δ).degree`. -/
theorem exists_pos_nat_and_int_poly_of_finite_subset_adjoin {δ : ℝ} (hδ : IsIntegral ℤ δ)
    {S : Set ℝ} (hSfin : S.Finite) (hS : S ⊆ (ℚ⟮δ⟯ : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∀ d ∈ S, ∃ P : ℤ[X], P.degree < (minpoly ℤ δ).degree ∧
      d = (Polynomial.aeval δ P) / (q : ℝ) := by
  obtain ⟨q, hq, hmem⟩ := exists_pos_nat_mul_mem_adjoin_int hδ hSfin hS
  have hm : (minpoly ℤ δ).Monic := minpoly.monic hδ
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨q, hq, fun d hd ↦ ?_⟩
  have hqd := hmem d hd
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hqd
  obtain ⟨Q, hQ⟩ := hqd
  change aeval δ Q = (q : ℝ) * d at hQ
  refine ⟨Q %ₘ minpoly ℤ δ, degree_modByMonic_lt Q hm, ?_⟩
  have hdiv : aeval δ (Q %ₘ minpoly ℤ δ + minpoly ℤ δ * (Q /ₘ minpoly ℤ δ)) = aeval δ Q := by
    rw [modByMonic_add_div Q (minpoly ℤ δ)]
  rw [map_add, map_mul, minpoly.aeval ℤ δ, zero_mul, add_zero] at hdiv
  rw [hdiv, hQ, mul_div_cancel_left₀ d hq_ne]

/-- For an algebraic integer `δ : ℝ` and any real bound `H`, there are only finitely many elements
`x ∈ Algebra.adjoin ℤ {δ}` whose images under every complex embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ` have norm
strictly less than `H`. -/
theorem finite_adjoin_int_of_norm_complexEmbedding_lt {δ : ℝ} (hδ : IsIntegral ℤ δ) (H : ℝ) :
    {x : ℝ | ∃ hx : x ∈ Algebra.adjoin ℤ ({δ} : Set ℝ),
      ∀ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ, ‖ψ ⟨x, adjoin_int_subset_adjoin_rat δ hx⟩‖ < H}.Finite := by
  have : FiniteDimensional ℚ ℚ⟮δ⟯ := IntermediateField.adjoin.finiteDimensional hδ.tower_top
  have : NumberField ℚ⟮δ⟯ := {}
  have hfin := (NumberField.Embeddings.finite_of_norm_le ℚ⟮δ⟯ ℂ H).image (Subtype.val : ℚ⟮δ⟯ → ℝ)
  refine hfin.subset fun x ⟨hx, hnorm⟩ ↦ ⟨⟨x, adjoin_int_subset_adjoin_rat δ hx⟩, ⟨?_, ?_⟩, rfl⟩
  · have hx_int : IsIntegral ℤ x :=
      Algebra.adjoin_le (S := integralClosure ℤ ℝ) (Set.singleton_subset_iff.mpr hδ) hx
    rwa [← isIntegral_algebraMap_iff (A := ℚ⟮δ⟯) (B := ℝ)]
  · intro φ
    exact (hnorm φ.toRatAlgHom).le

private lemma finite_quotient_span_natCast_adjoin_int {δ : ℝ} (hδ : IsIntegral ℤ δ) {b : ℕ}
    (hb : 0 < b) :
    Finite (Algebra.adjoin ℤ ({δ} : Set ℝ) ⧸
      Ideal.span {(b : Algebra.adjoin ℤ ({δ} : Set ℝ))}) := by
  let R := Algebra.adjoin ℤ ({δ} : Set ℝ)
  let I : Ideal R := Ideal.span {(b : R)}
  let m : ℤ[X] := minpoly ℤ δ
  have hm : m.Monic := minpoly.monic hδ
  have hm_ne_one : m ≠ 1 := fun h1 ↦ by
    have := minpoly.aeval ℤ δ
    rw [show minpoly ℤ δ = 1 from h1, map_one] at this
    exact one_ne_zero this
  let D : ℕ := m.natDegree
  have : NeZero b := ⟨hb.ne'⟩
  let f : (Fin D → Fin b) → R ⧸ I := fun c ↦
    Ideal.Quotient.mk I ⟨aeval δ (∑ i : Fin D, monomial (i : ℕ) ((c i : ℕ) : ℤ)),
      aeval_mem_adjoin_int δ _⟩
  refine Finite.of_surjective f fun z ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx' := hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨A, hA⟩ := hx'
  change aeval δ A = x at hA
  let B : ℤ[X] := A %ₘ m
  have hB_eval : aeval δ B = x := by
    have hdiv : aeval δ (A %ₘ m + m * (A /ₘ m)) = aeval δ A := by rw [modByMonic_add_div A m]
    rw [map_add, map_mul, minpoly.aeval ℤ δ, zero_mul, add_zero, hA] at hdiv
    exact hdiv
  have hB_sum : B = ∑ i : Fin D, monomial (i : ℕ) (B.coeff (i : ℕ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ monomial i (B.coeff i)) D]
    by_cases hB0 : B = 0
    · simp [hB0]
    · have hlt : B.natDegree < D := natDegree_modByMonic_lt A hm hm_ne_one
      exact as_sum_range' B D hlt
  have hb_pos : (0 : ℤ) < (b : ℤ) := Nat.cast_pos.mpr hb
  let c : Fin D → Fin b := fun i ↦
    ⟨(B.coeff (i : ℕ) % (b : ℤ)).toNat, by
      have h0 : 0 ≤ B.coeff (i : ℕ) % (b : ℤ) := Int.emod_nonneg _ hb_pos.ne'
      have hlt : B.coeff (i : ℕ) % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos _ hb_pos
      omega⟩
  let W : ℤ[X] := ∑ i : Fin D, monomial (i : ℕ) (B.coeff (i : ℕ) / (b : ℤ))
  have hB_decomp : B = C (b : ℤ) * W + ∑ i : Fin D, monomial (i : ℕ) ((c i : ℕ) : ℤ) := by
    rw [hB_sum, mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [C_mul_monomial, ← map_add (monomial (i : ℕ))]
    congr 1
    have h0 : 0 ≤ B.coeff (i : ℕ) % (b : ℤ) := Int.emod_nonneg _ hb_pos.ne'
    have hc_eq : ((c i : ℕ) : ℤ) = B.coeff (i : ℕ) % (b : ℤ) := Int.toNat_of_nonneg h0
    rw [hc_eq]
    exact (Int.mul_ediv_add_emod (B.coeff (i : ℕ)) (b : ℤ)).symm
  refine ⟨c, ?_⟩
  dsimp only [f]
  rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨aeval δ W, aeval_mem_adjoin_int δ W⟩, Subtype.ext ?_⟩
  push_cast
  have heval := congr_arg (aeval δ) hB_decomp
  rw [hB_eval, map_add, map_mul, aeval_C, eq_intCast, Int.cast_natCast] at heval
  linarith

/-- For any real algebraic unit `δ` and any rational number `q`, there exist infinitely many
positive natural numbers `N` such that `(q : ℝ) * (δ ^ N - 1) ∈ Algebra.adjoin ℤ {δ}`. -/
theorem infinite_mul_pow_sub_one_mem_adjoin_int {δ : ℝ} (hu : δ.IsAlgebraicUnit) (q : ℚ) :
    {N : ℕ | 0 < N ∧ (q : ℝ) * (δ ^ N - 1) ∈ Algebra.adjoin ℤ ({δ} : Set ℝ)}.Infinite := by
  let R := Algebra.adjoin ℤ ({δ} : Set ℝ)
  let b : ℕ := q.den
  let I : Ideal R := Ideal.span {(b : R)}
  have : Finite (R ⧸ I) := finite_quotient_span_natCast_adjoin_int hu.isIntegral q.den_pos
  let rδ : R := ⟨δ, Algebra.self_mem_adjoin_singleton ℤ δ⟩
  let uR : Rˣ := ⟨rδ, ⟨δ⁻¹, Real.mem_adjoin_int_inv_of_isAlgebraicUnit hu⟩,
    Subtype.ext (mul_inv_cancel₀ hu.ne_zero), Subtype.ext (inv_mul_cancel₀ hu.ne_zero)⟩
  let uQ : (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom uR
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite uQ)
  have hrange_inf : (Set.range fun k : ℕ ↦ (k + 1) * m).Infinite :=
    Set.infinite_range_of_injective fun k₁ k₂ h ↦
      Nat.succ_injective (mul_right_cancel₀ hm_pos.ne' h)
  refine hrange_inf.mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨Nat.mul_pos (Nat.succ_pos k) hm_pos, ?_⟩
  have hu_km : uQ ^ ((k + 1) * m) = 1 := by
    rw [mul_comm, pow_mul, hm_pow, one_pow]
  have hmk_eq : Ideal.Quotient.mk I (rδ ^ ((k + 1) * m) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact congr_arg Units.val hu_km
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk_eq
  obtain ⟨t, ht⟩ := hmk_eq
  have ht_val : δ ^ ((k + 1) * m) - 1 = (b : ℝ) * (t : ℝ) := by
    simpa [rδ] using congr_arg Subtype.val ht
  have hqb : (q : ℝ) * (b : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  rw [ht_val, ← mul_assoc, hqb]
  exact mul_mem (Subalgebra.intCast_mem R q.num) t.2

/-! ### Prime Existence in Multiplicative Open Intervals -/

private lemma tendsto_log_div_log_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun A : ℝ ↦ Real.log A / Real.log (A * c)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun A : ℝ ↦ 1 + Real.log c * (Real.log A)⁻¹)
      atTop (𝓝 (1 + Real.log c * 0)) :=
    tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul _)
  rw [mul_zero, add_zero] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with A hA
  have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
  have hAc2 : 2 ≤ A * c := by
    have hdiv : 2 / c ≤ A := (le_max_right _ _).trans hA
    rwa [div_le_iff₀ hc] at hdiv
  have hlogA : Real.log A ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul (by linarith) hc.ne']
  field_simp [hlogA]

/-- For every `ε > 0`, there exists a natural number threshold `A₁` such that for every real
`A > A₁`, the open interval `(A, A * (1 + ε))` contains at least one prime natural number. -/
theorem exists_nat_forall_gt_exists_prime_mem_Ioo {ε : ℝ} (hε : 0 < ε) :
    ∃ A₁ : ℕ, ∀ A : ℝ, (A₁ : ℝ) < A → ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioo A (A * (1 + ε)) := by
  let c : ℝ := 1 + ε / 2
  have hc_gt1 : 1 < c := by dsimp [c]; linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNT_c :
      Tendsto (fun A : ℝ ↦ (Nat.primeCounting ⌊A * c⌋₊ : ℝ) / ((A * c) / Real.log (A * c)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.atTop_mul_const hc_pos)
  have hc_term : Tendsto (fun A : ℝ ↦ (Nat.primeCounting ⌊A * c⌋₊ : ℝ) / (A / Real.log A))
      atTop (𝓝 c) := by
    have hprod := (hPNT_c.mul (tendsto_log_div_log_mul_const hc_pos)).mul_const c
    simp only [mul_one, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with A hA
    have hA0 : A ≠ 0 := by linarith
    have hAc : 2 < A * c := by nlinarith
    have hlogA : Real.log A ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogAc : Real.log (A * c) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hA0, hc_pos.ne', hlogA, hlogAc]
  have hdiff : Tendsto
      (fun A : ℝ ↦ ((Nat.primeCounting ⌊A * c⌋₊ : ℝ) - (Nat.primeCounting ⌊A⌋₊ : ℝ)) /
        (A / Real.log A)) atTop (𝓝 (c - 1)) :=
    (hc_term.sub hPNT).congr fun A ↦ (sub_div _ _ _).symm
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_order.mp hdiff).1 0 (by linarith : 0 < c - 1))
  refine ⟨max 2 ⌈B⌉₊, fun A hA ↦ ?_⟩
  have h2_le : 2 ≤ max 2 ⌈B⌉₊ := le_max_left 2 ⌈B⌉₊
  have hA2 : (2 : ℝ) < A := lt_of_le_of_lt (by exact_mod_cast h2_le) hA
  have hceil_le : ⌈B⌉₊ ≤ max 2 ⌈B⌉₊ := le_max_right 2 ⌈B⌉₊
  have hAB : B ≤ A := (Nat.le_ceil B).trans ((Nat.cast_le.mpr hceil_le).trans hA.le)
  have hquot_pos : 0 < A / Real.log A := div_pos (by linarith) (Real.log_pos (by linarith))
  have hdiv_pos := hB A hAB
  have hsub_pos : 0 < (Nat.primeCounting ⌊A * c⌋₊ : ℝ) - (Nat.primeCounting ⌊A⌋₊ : ℝ) :=
    (div_pos_iff_of_pos_right hquot_pos).mp hdiv_pos
  have hlt_cnt : Nat.primeCounting ⌊A⌋₊ < Nat.primeCounting ⌊A * c⌋₊ := by
    exact_mod_cast sub_pos.mp hsub_pos
  have hcard_pos : 0 < ((Ioc ⌊A⌋₊ ⌊A * c⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub
      (Nat.floor_le_floor (le_mul_of_one_le_right (by linarith) hc_gt1.le))]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨p, hp.2, (Nat.floor_lt (by linarith : 0 ≤ A)).mp hp.1.1, ?_⟩
  have hp_le : (p : ℝ) ≤ A * c := (Nat.le_floor_iff (by positivity)).mp hp.1.2
  have hAc_lt : A * c < A * (1 + ε) :=
    mul_lt_mul_of_pos_left (by dsimp [c]; linarith) (by linarith)
  exact hp_le.trans_lt hAc_lt

end Papers.arxiv_2402_01367
