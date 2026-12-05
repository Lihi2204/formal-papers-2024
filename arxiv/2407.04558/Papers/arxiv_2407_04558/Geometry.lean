module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Langrenez, Stephan De Bièvre,
   David R. M. Arvidsson-Shukur, "Convex roofs witnessing Kirkwood-Dirac nonpositivity",
   arXiv:2407.04558 (v1), https://arxiv.org/abs/2407.04558v1, DOI:
   https://doi.org/10.1088/1751-8121/add58f. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryZeroLocus
public import PaperLib.LinearAlgebra.Matrix.ChebotarevMinor
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Papers.arxiv_2407_04558.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Geometry of KD-Positive States and Complete Incompatibility

Formalization of Sections 2.1 and 2.2 of `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`):

1. **Span-to-convex-hull bridge and extremal collapse**: whenever `0 < minOverlap a b` and
   `kdPositiveSet a b` is contained in `Submodule.span ℝ (basisProjSetA a ∪ basisProjSetB b)`,
   the extremal identities `basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b =
   (kdPositiveSet a b).extremePoints ℝ` and `kdPositiveSet a b = convexHull ℝ
   (basisProjSetA a ∪ basisProjSetB b)` hold.
2. **Simple geometry criteria**: unconditional extremal collapse for `d = 2` (`0 < minOverlap`),
   for prime dimension `p` with the DFT transition matrix `Matrix.dftMatrix p`, and generically
   for an open, dense, Haar-probability-`1` set of unitary matrices in dimension `d ≥ 2`.
3. **Complete incompatibility**: nonvanishing of all square minors of the transition matrix
   `a.transitionMatrix b`, noncommutativity of proper nontrivial basis subspace projectors,
   equivalence with `0 < minOverlap` for `d ≤ 3` (with `d = 4` DFT sharpness), Haar-probability-`1`
   genericity, and equivalence with primality for DFT bases (`d ≥ 2`).

## Main declarations

- `mem_convexHull_basisProj_of_mem_span_of_isKDPositive`, `simpleGeom_of_kdPositiveSet_subset_span`
- `simpleGeom_of_card_eq_two`, `simpleGeom_of_prime_dft`, `simpleGeom_of_prime_dft_fin`
- `unitaryBasis` (`_def`, `_apply`, `transitionMatrix_basisFun_unitaryBasis`),
  `simpleGeom_generic_unitary`
- `CompletelyIncompatible` (`_def`, `_iff`, `minOverlap_pos_of_completelyIncompatible`),
  `basisSubspaceProj` (`_def`, `_apply`, `isSymmetric_basisSubspaceProj`,
  `basisSubspaceProj_mul_self`), `not_commute_basisSubspaceProj_of_completelyIncompatible`,
  `completelyIncompatible_iff_minOverlap_pos_of_card_le_three`,
  `exists_minOverlap_pos_not_completelyIncompatible_finFour`,
  `isOpen_dense_haarProb_one_completelyIncompatible`, `completelyIncompatible_dft_iff_prime`,
  `completelyIncompatible_dft_fin_iff_prime`

## Source correspondence

Corresponds to `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`): `\label{eq:Extegal}`, and Section
`\label{s:coinc}` (complete incompatibility).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04558

open InnerProductSpace (rankOne rankOne_apply)
open Matrix (HermFrobenius dftMatrix dftCirculantEigenvalue rowCirculant)
open QuantumInformation (IsDensityOperator)
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Span-to-Convex-Hull Bridge and Extremal Collapse (`eq:Extegal`) -/
section SpanBridge

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

private lemma sum_rankOne_basis_eq_one (b : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, (rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) = 1 := by
  ext x; simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
    one_apply_eq_self]
  exact b.sum_repr' x

private lemma kdDist_sum {α : Type*} (s : Finset α) (a b : OrthonormalBasis ι ℂ H)
    (f : α → (H →ₗ[ℂ] H)) (i j : ι) :
    kdDist a b (∑ k ∈ s, f k) i j = ∑ k ∈ s, kdDist a b (f k) i j := by
  classical
  induction s using Finset.induction with
  | empty => simp [kdDist_apply]
  | @insert k s hks ih => rw [Finset.sum_insert hks, kdDist_add, ih, Finset.sum_insert hks]

private lemma kdDist_basisSpanComb (a b : OrthonormalBasis ι ℂ H) (c s : ι → ℝ) (i j : ι) :
    kdDist a b (∑ k : ι, c k • (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H) +
        ∑ k : ι, s k • (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H)) i j =
      (((c i + s j) * ‖⟪a i, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [kdDist_add, kdDist_sum, kdDist_sum]
  have hA : ∑ k : ι, kdDist a b (c k • (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H)) i j =
      ((c i * ‖⟪a i, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        rw [kdDist_real_smul, kdDist_basisA, ite_eq_right_iff.mpr (absurd · hki.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), kdDist_real_smul, kdDist_basisA]; simp
  have hB : ∑ k : ι, kdDist a b (s k • (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H)) i j =
      ((s j * ‖⟪a i, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [kdDist_real_smul, kdDist_basisB, ite_eq_right_iff.mpr (absurd · hkj.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h), kdDist_real_smul, kdDist_basisB]; simp
  rw [hA, hB, ← Complex.ofReal_add, add_mul]

/-- If `0 < minOverlap a b`, every KD-positive density operator lying in
`Submodule.span ℝ (basisProjSetA a ∪ basisProjSetB b)` lies in
`convexHull ℝ (basisProjSetA a ∪ basisProjSetB b)`. -/
theorem mem_convexHull_basisProj_of_mem_span_of_isKDPositive [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hkd : IsKDPositive a b ρ)
    (hspan : ρ ∈
      (Submodule.span ℝ (basisProjSetA a ∪ basisProjSetB b) : Set (H →ₗ[ℂ] H))) :
    ρ ∈ convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hadd⟩ := Submodule.mem_sup.mp (by rwa [← Submodule.span_union] :
    ρ ∈ Submodule.span ℝ (basisProjSetA a) ⊔ Submodule.span ℝ (basisProjSetB b))
  have hsetA : basisProjSetA a = Set.range fun i : ι ↦ (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) := by
    ext T; simp only [Set.mem_range, mem_basisProjSetA_iff, eq_comm]
  have hsetB : basisProjSetB b = Set.range fun j : ι ↦ (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H) := by
    ext T; simp only [Set.mem_range, mem_basisProjSetB_iff, eq_comm]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hsetA ▸ hρ₁)
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hsetB ▸ hρ₂)
  have hρ_eq : ρ = ∑ i : ι, c i • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) +
      ∑ j : ι, s j • (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H) := by rw [hc, hs, hadd]
  have hnonneg : ∀ i j : ι, 0 ≤ c i + s j := fun i j ↦ by
    have hre : (kdDist a b ρ i j).re = (c i + s j) * ‖⟪a i, b j⟫_ℂ‖ ^ 2 := by
      rw [hρ_eq, kdDist_basisSpanComb, Complex.ofReal_re]
    exact nonneg_of_mul_nonneg_left (hre ▸ ((isKDPositive_iff a b ρ).mp hkd i j).2)
      (sq_pos_of_pos (norm_pos_iff.mpr ((minOverlap_pos_iff a b).mp hm i j)))
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty s
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  have hc_nn : ∀ i : ι, 0 ≤ c i + m := fun i ↦ by dsimp only [m]; rw [hj₀]; exact hnonneg i j₀
  have hs_nn : ∀ j : ι, 0 ≤ s j - m := fun j ↦
    sub_nonneg.mpr (Finset.inf'_le s (Finset.mem_univ j))
  have hshift : ρ = ∑ i : ι, (c i + m) • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) +
      ∑ j : ι, (s j - m) • (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H) := by
    have hsum1 (u : OrthonormalBasis ι ℂ H) :
        ∑ i : ι, m • (rankOne ℂ (u i) (u i) : H →ₗ[ℂ] H) = m • (1 : H →ₗ[ℂ] H) := by
      rw [← Finset.smul_sum, sum_rankOne_basis_eq_one]
    simp_rw [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1 a, hsum1 b]
    rw [hρ_eq]; abel
  have htrace : ∑ i : ι, (c i + m) + ∑ j : ι, (s j - m) = 1 := by
    have htr_c : LinearMap.trace ℂ H ρ =
        ((∑ i : ι, (c i + m) + ∑ j : ι, (s j - m) : ℝ) : ℂ) := by
      conv_lhs => rw [hshift]
      simp only [map_add, map_sum, ← Complex.coe_smul, map_smul, smul_eq_mul,
        QuantumInformation.trace_rankOne_self_eq_norm_sq, a.norm_eq_one, b.norm_eq_one,
        Complex.ofReal_one, one_pow, mul_one]
      push_cast; rfl
    rw [hρ.trace_eq_one] at htr_c; exact Complex.ofReal_injective (by simpa using htr_c.symm)
  let w : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ c i + m) (fun j ↦ s j - m)
  let p : ι ⊕ ι → (H →ₗ[ℂ] H) := Sum.elim (fun i ↦ (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H))
    (fun j ↦ (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H))
  have hw_sum : ∑ x : ι ⊕ ι, w x = 1 := by rw [Fintype.sum_sum_type]; simpa [w] using htrace
  have hcm : Finset.univ.centerMass w p = ρ := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul, Fintype.sum_sum_type]
    simpa [w, p] using hshift.symm
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun x _ ↦ Sum.casesOn x hc_nn hs_nn)
    (by rw [hw_sum]; norm_num) (fun x _ ↦ Sum.casesOn x
      (fun i ↦ Or.inl ((mem_basisProjSetA_iff a _).mpr ⟨i, rfl⟩))
      (fun j ↦ Or.inr ((mem_basisProjSetB_iff b _).mpr ⟨j, rfl⟩)))

/-- Extremal collapse criterion: if `0 < minOverlap a b` and `kdPositiveSet a b` is contained in
`Submodule.span ℝ (basisProjSetA a ∪ basisProjSetB b)`, then `basisProjSetA a ∪ basisProjSetB b =
pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ` and `kdPositiveSet a b =
convexHull ℝ (basisProjSetA a ∪ basisProjSetB b)`. -/
theorem simpleGeom_of_kdPositiveSet_subset_span [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    (hspan : kdPositiveSet a b ⊆
      (Submodule.span ℝ (basisProjSetA a ∪ basisProjSetB b) : Set (H →ₗ[ℂ] H))) :
    basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b ∧
      pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ ∧
      kdPositiveSet a b = convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hinc := convexHull_basisProj_subset_convexHull_pureKDPositiveSet_subset_kdPositiveSet a b
  have hkd_eq : kdPositiveSet a b = convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
    refine Set.Subset.antisymm (fun ρ hρ ↦ ?_) (hinc.1.trans hinc.2)
    obtain ⟨h1, h2⟩ := (mem_kdPositiveSet_iff a b ρ).mp hρ
    exact mem_convexHull_basisProj_of_mem_span_of_isKDPositive hm h1 h2 (hspan hρ)
  have hext_sub : (kdPositiveSet a b).extremePoints ℝ ⊆ basisProjSetA a ∪ basisProjSetB b :=
    hkd_eq ▸ extremePoints_convexHull_subset
  have h1 := basisProj_union_subset_pureKDPositiveSet a b
  have h2 := pureKDPositiveSet_subset_extremePoints_kdPositiveSet a b
  exact ⟨Set.Subset.antisymm h1 (h2.trans hext_sub),
    Set.Subset.antisymm h2 (hext_sub.trans h1), hkd_eq⟩

end SpanBridge

/-! ### 2. Simple Geometry for Dimension `d = 2` (`thm:simplegeom` Part 1) -/
section DimTwo

private lemma isSymmetric_im_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (x : H) :
    (⟪x, T x⟫_ℂ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  change star ⟪x, T x⟫_ℂ = ⟪x, T x⟫_ℂ; rw [RCLike.star_def, inner_conj_symm, hT x x]

/-- In dimension `2`, whenever `0 < minOverlap a b`, `kdPositiveSet a b` collapses to the convex
hull of `basisProjSetA a ∪ basisProjSetB b` and `basisProjSetA a ∪ basisProjSetB b =
pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ`. -/
theorem simpleGeom_of_card_eq_two
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hcard : Fintype.card ι = 2) (hm : 0 < minOverlap a b) :
    basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b ∧
      pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ ∧
      kdPositiveSet a b = convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
  classical
  refine simpleGeom_of_kdPositiveSet_subset_span hm fun ρ hρ ↦ ?_
  have hρ_mem := (mem_kdPositiveSet_iff a b ρ).mp hρ
  have hρ_sym : ρ.IsSymmetric := hρ_mem.1.isPositive.isSymmetric
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let i₀ : ι := e.symm 0; let i₁ : ι := e.symm 1
  have hi_ne : i₀ ≠ i₁ := e.symm.injective.ne (by decide)
  have huniv : ∀ i : ι, i = i₀ ∨ i = i₁ := fun i ↦ by
    match h : e i with
    | 0 => exact Or.inl (e.eq_symm_apply.mpr h)
    | 1 => exact Or.inr (e.eq_symm_apply.mpr h)
  have hsum_two : ∀ f : ι → H, ∑ i : ι, f i = f i₀ + f i₁ := fun f ↦ by
    rw [← Fintype.sum_equiv e.symm (fun k ↦ f (e.symm k)) f (fun _ ↦ rfl), Fin.sum_univ_two]
  let w : ℂ := ⟪b i₀, a i₀⟫_ℂ * ⟪a i₁, b i₀⟫_ℂ
  have hw_ne : w ≠ 0 := mul_ne_zero (by
      rw [← inner_conj_symm, ← RCLike.star_def]
      exact star_ne_zero.mpr ((minOverlap_pos_iff a b).mp hm i₀ i₀))
    ((minOverlap_pos_iff a b).mp hm i₁ i₀)
  have hb0_repr : b i₀ = ⟪a i₀, b i₀⟫_ℂ • a i₀ + ⟪a i₁, b i₀⟫_ℂ • a i₁ := by
    have h := a.sum_repr' (b i₀); rw [hsum_two] at h; exact h.symm
  have hQ00 : kdDist a b ρ i₀ i₀ =
      (((‖⟪a i₀, b i₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪a i₀, ρ (a i₀)⟫_ℂ) + w * ⟪a i₀, ρ (a i₁)⟫_ℂ := by
    rw [kdDist_apply]; nth_rw 2 [hb0_repr]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, mul_add]
    have hnorm : ⟪b i₀, a i₀⟫_ℂ * ⟪a i₀, b i₀⟫_ℂ = ((‖⟪a i₀, b i₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (b i₀) (a i₀), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [← mul_assoc, hnorm, ← mul_assoc]
  have hw_im : (w * ⟪a i₀, ρ (a i₁)⟫_ℂ).im = 0 := by
    have hQ_im : (kdDist a b ρ i₀ i₀).im = 0 := ((isKDPositive_iff _ _ _).mp hρ_mem.2 i₀ i₀).1
    rw [hQ00, Complex.add_im, Complex.im_ofReal_mul, isSymmetric_im_inner_eq_zero hρ_sym (a i₀),
      mul_zero, zero_add] at hQ_im; exact hQ_im
  let s : ℝ := (w * ⟪a i₀, ρ (a i₁)⟫_ℂ).re / Complex.normSq w
  let B₀ : H →ₗ[ℂ] H := (rankOne ℂ (b i₀) (b i₀) : H →ₗ[ℂ] H)
  let D : H →ₗ[ℂ] H := ρ - s • B₀
  have hD_01 : ⟪a i₀, D (a i₁)⟫_ℂ = 0 := by
    have hB₀ : ⟪a i₀, B₀ (a i₁)⟫_ℂ = star w := by
      simp only [B₀, ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right, w, star_mul,
        RCLike.star_def, inner_conj_symm]
    have hns_ne : (Complex.normSq w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw_ne).ne'
    have hs_mul : (s : ℂ) * star w = ⟪a i₀, ρ (a i₁)⟫_ℂ := by
      have hmul : w * star w = (Complex.normSq w : ℂ) := by rw [RCLike.star_def, Complex.mul_conj]
      have hre_eq : ((w * ⟪a i₀, ρ (a i₁)⟫_ℂ).re : ℂ) = w * ⟪a i₀, ρ (a i₁)⟫_ℂ :=
        Complex.ext rfl hw_im.symm
      dsimp only [s]; rw [Complex.ofReal_div, hre_eq, div_mul_eq_mul_div, mul_comm _ (star w),
        ← mul_assoc, mul_comm (star w) w, hmul]; field_simp [hns_ne]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, ← Complex.coe_smul,
      inner_smul_right, hB₀, hs_mul, sub_self]
  have hD_sym : D.IsSymmetric := hρ_sym.sub
    ((InnerProductSpace.isPositive_rankOne_self (b i₀)).isSymmetric.smul (Complex.conj_ofReal s))
  have hD_10 : ⟪a i₁, D (a i₀)⟫_ℂ = 0 := by
    rw [← inner_conj_symm (a i₁) (D (a i₀)), hD_sym (a i₀) (a i₁), hD_01, map_zero]
  let c₀ : ℝ := (⟪a i₀, D (a i₀)⟫_ℂ).re; let c₁ : ℝ := (⟪a i₁, D (a i₁)⟫_ℂ).re
  have hD_00 : ⟪a i₀, D (a i₀)⟫_ℂ = (c₀ : ℂ) :=
    Complex.ext rfl (isSymmetric_im_inner_eq_zero hD_sym (a i₀))
  have hD_11 : ⟪a i₁, D (a i₁)⟫_ℂ = (c₁ : ℂ) :=
    Complex.ext rfl (isSymmetric_im_inner_eq_zero hD_sym (a i₁))
  have hD_eq : D = c₀ • (rankOne ℂ (a i₀) (a i₀) : H →ₗ[ℂ] H) +
      c₁ • (rankOne ℂ (a i₁) (a i₁) : H →ₗ[ℂ] H) := by
    apply a.toBasis.ext; intro j; apply a.repr.injective; ext i
    rw [a.repr_apply_apply, a.repr_apply_apply, a.coe_toBasis]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply, inner_add_right, ← Complex.coe_smul, inner_smul_right]
    rcases huniv i with rfl | rfl <;> rcases huniv j with rfl | rfl <;>
      simp [a.inner_eq_ite, hi_ne, hi_ne.symm, hD_00, hD_01, hD_10, hD_11]
  rw [show ρ = D + s • B₀ by simp [D]]
  refine Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left ?_)
    (Submodule.span_mono Set.subset_union_right (Submodule.smul_mem _ _
      (Submodule.subset_span ((mem_basisProjSetB_iff b _).mpr ⟨i₀, rfl⟩))))
  rw [hD_eq]; exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ((mem_basisProjSetA_iff a _).mpr ⟨i₀, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ((mem_basisProjSetA_iff a _).mpr ⟨i₁, rfl⟩)))

end DimTwo

/-! ### 3. Simple Geometry for Prime Dimension and DFT Transition (`thm:simplegeom` Part 2) -/
section PrimeDFT

private lemma inv_sqrt_mul_self (p : ℕ) :
    (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_natCast]

private lemma dftMatrix_mul_conj_self {p : ℕ} [NeZero p] (r k : Fin p) :
    (p : ℂ) * dftMatrix p r k * star (dftMatrix p r k) = 1 := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let z := Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))
  have hnorm : z * starRingEnd ℂ z = 1 := by
    dsimp only [z]; rw [← Complex.exp_conj, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  rw [Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  calc (p : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * z) * ((Real.sqrt p : ℂ)⁻¹ * starRingEnd ℂ z)
      = (p : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) * (z * starRingEnd ℂ z) := by ring
    _ = 1 := by rw [inv_sqrt_mul_self, hnorm, mul_inv_cancel₀ hpne, mul_one]

private lemma dftMatrix_entry_mul_conj_exp {p : ℕ} [NeZero p] (r s₀ k : Fin p) :
    (p : ℂ) * dftMatrix p r k * dftMatrix p r k * star (dftMatrix p s₀ k) =
      dftMatrix p (r + r - s₀) k := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let t : Fin p := r + r - s₀
  have hnat : (t.1 + s₀.1) % p = (r.1 + r.1) % p := by
    have hval := congrArg Fin.val (sub_add_cancel (r + r) s₀)
    rw [Fin.val_add, Fin.val_add] at hval; exact hval
  have hmod : (t.1 : ℤ) + (s₀.1 : ℤ) ≡ 2 * (r.1 : ℤ) [ZMOD p] := by
    simpa [two_mul] using
      (show (t.1 : ℤ) + (s₀.1 : ℤ) ≡ (r.1 : ℤ) + (r.1 : ℤ) [ZMOD p] from by exact_mod_cast hnat)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hm_c : ((t : ℕ) : ℂ) = 2 * (r : ℂ) - (s₀ : ℂ) + (p : ℂ) * (m : ℂ) := by
    exact_mod_cast (by linarith : (t.1 : ℤ) = 2 * (r.1 : ℤ) - (s₀.1 : ℤ) + (p : ℤ) * m)
  simp only [Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  rw [show starRingEnd ℂ (-2 * Real.pi * Complex.I * (s₀ : ℂ) * (k : ℂ) / (p : ℂ)) =
      2 * Real.pi * Complex.I * (s₀ : ℂ) * (k : ℂ) / (p : ℂ) by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
  let zr := Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))
  let zs := Complex.exp (2 * Real.pi * Complex.I * (s₀ : ℂ) * (k : ℂ) / (p : ℂ))
  have hpre : (p : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * zr) * ((Real.sqrt p : ℂ)⁻¹ * zr) *
      ((Real.sqrt p : ℂ)⁻¹ * zs) = (Real.sqrt p : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (2 * (r : ℂ) - (s₀ : ℂ)) * (k : ℂ) / (p : ℂ)) := by
    calc _ = ((p : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹)) * (Real.sqrt p : ℂ)⁻¹ *
          (zr * zr * zs) := by ring
      _ = _ := by
          dsimp only [zr, zs]; rw [inv_sqrt_mul_self, mul_inv_cancel₀ hpne, one_mul,
            ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  rw [hpre, hm_c]
  have hexp_eq : -2 * Real.pi * Complex.I * (2 * (r : ℂ) - (s₀ : ℂ) + (p : ℂ) * (m : ℂ)) *
      (k : ℂ) / (p : ℂ) =
      (-2 * Real.pi * Complex.I * (2 * (r : ℂ) - (s₀ : ℂ)) * (k : ℂ) / (p : ℂ)) +
        ((-m * (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hpne]; ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fin_val_nsmul {p : ℕ} [NeZero p] (k : ℕ) (m : Fin p) :
    (k • m).1 = k * m.1 % p := by
  induction k with | zero => simp | succ k ih => simp [succ_nsmul, Fin.val_add, ih, add_mul]

private lemma prime_nsmul_surjective {p : ℕ} [NeZero p] (hp : p.Prime)
    (m : Fin p) (hm : m ≠ 0) : ∀ r : Fin p, ∃ t : ℕ, t • m = r := by
  let f : Fin p → Fin p := fun k ↦ k.1 • m
  have hinj : Function.Injective f := by
    have hle_case : ∀ a b : Fin p, a.1 ≤ b.1 → f a = f b → a = b := fun a b hle hab ↦ by
      have hdiff : (b.1 - a.1) • m = 0 := add_right_cancel (by
        rw [← add_nsmul, Nat.sub_add_cancel hle, zero_add]; exact hab.symm)
      have hdvd : p ∣ (b.1 - a.1) * m.1 := by
        have hval := congrArg Fin.val hdiff
        rw [fin_val_nsmul, Fin.val_zero] at hval; exact Nat.dvd_of_mod_eq_zero hval
      have hm_ndvd : ¬ p ∣ m.1 := fun hpm ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)) hpm) m.isLt.not_ge
      have hpdvd : p ∣ b.1 - a.1 := (hp.dvd_mul.mp hdvd).resolve_right hm_ndvd
      have hsub0 : b.1 - a.1 = 0 := by
        by_contra hnz; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hpdvd) (by omega)
      exact Fin.ext (by omega)
    intro k₁ k₂ hEq; rcases le_total k₁.1 k₂.1 with hle | hle
    · exact hle_case k₁ k₂ hle hEq
    · exact (hle_case k₂ k₁ hle hEq.symm).symm
  intro r; obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2 r
  exact ⟨k.1, hk⟩

private lemma matrix_eq_diagonal_add_rowCirculant_of_prime_dft {p : ℕ} [NeZero p] (hp : p.Prime)
    {M : Matrix (Fin p) (Fin p) ℂ} (hM : M.IsHermitian)
    (hQ : ∀ r k : Fin p,
      (star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s).im = 0) :
    let c : Fin p → ℂ := fun m ↦ if m = 0 then 0 else M 0 m
    (∀ m : Fin p, star (c m) = c (-m)) ∧
      (∀ r : Fin p, (dftCirculantEigenvalue c r).im = 0) ∧
      M = Matrix.diagonal (fun r ↦ M r r) + rowCirculant c := by
  intro c
  have hM_star : ∀ r s : Fin p, star (M r s) = M s r := fun r s ↦ congrFun (congrFun hM s) r
  have hUU : dftMatrix p * (dftMatrix p)ᴴ = 1 := Matrix.dftMatrix_mul_conjTranspose_self p
  have hshift : ∀ r s₀ : Fin p, M r s₀ = M (r + r - s₀) r := fun r s₀ ↦ by
    have hconj_eq (k : Fin p) :
        star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s =
          dftMatrix p r k * ∑ s : Fin p, star (dftMatrix p s k) * M s r := by
      have hst : star (star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s) =
          star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s :=
        Complex.conj_eq_iff_im.mpr (hQ r k)
      rw [← hst, star_mul, star_star, mul_comm _ (dftMatrix p r k), star_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [star_mul, hM_star, mul_comm]
    have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦
      congrArg ((p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) * ·) (hconj_eq k)
    have hlhs : ∑ k : Fin p, (p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) *
          (star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s) = M r s₀ := by
      have hterm (k : Fin p) :
          (p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) *
            (star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s) =
            ∑ s : Fin p, (dftMatrix p s k * (dftMatrix p)ᴴ k s₀) * M r s := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc (p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) *
              (star (dftMatrix p r k) * (dftMatrix p s k * M r s))
            = ((p : ℂ) * dftMatrix p r k * star (dftMatrix p r k)) *
                (dftMatrix p s k * (dftMatrix p)ᴴ k s₀ * M r s) := by
                  simp only [Matrix.conjTranspose_apply]; ring
          _ = _ := by rw [dftMatrix_mul_conj_self r k, one_mul]
      simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      have hmat (s : Fin p) : ∑ k : Fin p, dftMatrix p s k * (dftMatrix p)ᴴ k s₀ =
          if s = s₀ then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUU s) s₀
      simp_rw [hmat]; simp
    have hrhs : ∑ k : Fin p, (p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) *
          (dftMatrix p r k * ∑ s : Fin p, star (dftMatrix p s k) * M s r) = M (r + r - s₀) r := by
      have hterm (k : Fin p) :
          (p : ℂ) * dftMatrix p r k * star (dftMatrix p s₀ k) *
            (dftMatrix p r k * ∑ s : Fin p, star (dftMatrix p s k) * M s r) =
            ∑ s : Fin p, (dftMatrix p (r + r - s₀) k * (dftMatrix p)ᴴ k s) * M s r := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← dftMatrix_entry_mul_conj_exp r s₀ k]; simp only [Matrix.conjTranspose_apply]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      have hmat (s : Fin p) : ∑ k : Fin p, dftMatrix p (r + r - s₀) k * (dftMatrix p)ᴴ k s =
          if r + r - s₀ = s then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUU (r + r - s₀)) s
      simp_rw [hmat]; simp
    exact hlhs.symm.trans (hsum.trans hrhs)
  have hstep : ∀ (m r : Fin p), M (r + m) ((r + m) - m) = M r (r - m) := fun m r ↦ by
    have h1 := hshift r (r - m); rw [show r + r - (r - m) = r + m by abel] at h1
    simpa [add_sub_cancel_right] using h1.symm
  have hconst : ∀ m : Fin p, m ≠ 0 → ∀ r : Fin p, M r (r - m) = M 0 (-m) := fun m hm r ↦ by
    obtain ⟨t, ht⟩ := prime_nsmul_surjective hp m hm r
    have hforall : ∀ k : ℕ, M (k • m) (k • m - m) = M 0 (-m) := fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [succ_nsmul]; exact (hstep m _).trans ih
    exact ht ▸ hforall t
  have hM_off : ∀ r j : Fin p, r ≠ j → M r j = M 0 (j - r) := fun r j hrj ↦ by
    conv_lhs => rw [← sub_sub_cancel r j]
    rw [show j - r = -(r - j) from (neg_sub r j).symm]
    exact hconst (r - j) (sub_ne_zero.mpr hrj) r
  have hc_star : ∀ m : Fin p, star (c m) = c (-m) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [c]
    · simp only [c, hm, ↓reduceIte, neg_ne_zero.mpr hm, hM_star 0 m]
      exact (hM_off m 0 hm).trans (by simp)
  have heig_im : ∀ r : Fin p, (dftCirculantEigenvalue c r).im = 0 := fun r ↦ by
    refine Complex.conj_eq_iff_im.mp ?_
    change star (dftCirculantEigenvalue c r) = dftCirculantEigenvalue c r
    calc star (dftCirculantEigenvalue c r)
        = dftCirculantEigenvalue (star ∘ c) (-r) := Matrix.star_dftCirculantEigenvalue c r
      _ = dftCirculantEigenvalue (fun j ↦ c (-j)) (-r) := by congr 1; ext j; exact hc_star j
      _ = dftCirculantEigenvalue c r := by
          rw [Matrix.dftCirculantEigenvalue_comp_neg c (-r), neg_neg]
  refine ⟨hc_star, heig_im, ?_⟩; ext r j
  by_cases hrj : r = j
  · subst hrj; simp [c, Matrix.rowCirculant_apply]
  · simp [c, hrj, Matrix.rowCirculant_apply, sub_eq_zero, Ne.symm hrj, hM_off r j hrj]

private lemma toLinearMap_rankOne_sum_eq_matrix {H : Type*} {p : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a' b' : OrthonormalBasis (Fin p) ℂ H) (d : Fin p → ℝ) :
    let U : Matrix (Fin p) (Fin p) ℂ := a'.transitionMatrix b'
    ∀ r s : Fin p,
      ⟪a' r, (∑ k : Fin p, d k • (rankOne ℂ (b' k) (b' k) : H →ₗ[ℂ] H)) (a' s)⟫_ℂ =
        (U * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Uᴴ) r s := by
  intro U r s; rw [Matrix.mul_assoc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    rankOne_apply, inner_sum, ← Complex.coe_smul, inner_smul_right, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [U]; simp_rw [OrthonormalBasis.transitionMatrix_apply]
  rw [RCLike.star_def, inner_conj_symm]; ring

/-- In prime dimension `p`, if the transition matrix of `(a, b)` equals `Matrix.dftMatrix p`, then
`0 < minOverlap a b` and `kdPositiveSet a b` collapses to `convexHull ℝ (basisProjSetA a ∪
basisProjSetB b)` with `basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b =
(kdPositiveSet a b).extremePoints ℝ`. -/
theorem simpleGeom_of_prime_dft
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} {p : ℕ} (hp : p.Prime) (e : ι ≃ Fin p)
    (hU : Matrix.of (fun i j : Fin p ↦ ⟪a (e.symm i), b (e.symm j)⟫_ℂ) = Matrix.dftMatrix p) :
    0 < minOverlap a b ∧
      basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b ∧
      pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ ∧
      kdPositiveSet a b = convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinner : ∀ i j : Fin p, ⟪a (e.symm i), b (e.symm j)⟫_ℂ = dftMatrix p i j := fun i j ↦ by
    simpa using congrFun (congrFun hU i) j
  have hm : 0 < minOverlap a b := (minOverlap_pos_iff _ _).mpr fun i j ↦ by
    rw [show ⟪a i, b j⟫_ℂ = dftMatrix p (e i) (e j) by simpa using hinner (e i) (e j),
      Matrix.dftMatrix_apply]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne')) (Complex.exp_ne_zero _)
  refine ⟨hm, simpleGeom_of_kdPositiveSet_subset_span hm fun ρ hρ ↦ ?_⟩
  have hρ_mem := (mem_kdPositiveSet_iff a b ρ).mp hρ
  have hρ_sym : ρ.IsSymmetric := hρ_mem.1.isPositive.isSymmetric
  let a' : OrthonormalBasis (Fin p) ℂ H := a.reindex e
  let b' : OrthonormalBasis (Fin p) ℂ H := b.reindex e
  have ha' : ∀ i : Fin p, a' i = a (e.symm i) := a.reindex_apply e
  have hb' : ∀ j : Fin p, b' j = b (e.symm j) := b.reindex_apply e
  have hU' : a'.transitionMatrix b' = dftMatrix p := by
    ext i j; simp [a', b', OrthonormalBasis.transitionMatrix_apply, hinner]
  let M : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun r s ↦ ⟪a' r, ρ (a' s)⟫_ℂ
  have hM_herm : M.IsHermitian := by
    ext r s; simp [M, RCLike.star_def, inner_conj_symm, hρ_sym (a' r) (a' s)]
  have hQ_im : ∀ r k : Fin p,
      (star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s).im = 0 := fun r k ↦ by
    have hqd : kdDist a b ρ (e.symm r) (e.symm k) =
        star (dftMatrix p r k) * ∑ s : Fin p, dftMatrix p s k * M r s := by
      rw [kdDist_apply, ← ha' r, ← hb' k]
      have hbk : b' k = ∑ s : Fin p, dftMatrix p s k • a' s := by
        conv_lhs => rw [← a'.sum_repr' (b' k)]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [ha', hb', hinner]
      rw [show ⟪b' k, a' r⟫_ℂ = star (dftMatrix p r k) by
        rw [RCLike.star_def, ← inner_conj_symm (b' k) (a' r), ha', hb', hinner]]
      congr 1; conv_lhs => rw [hbk, map_sum]
      simp_rw [map_smul, inner_sum, inner_smul_right]; rfl
    rw [← hqd]; exact ((isKDPositive_iff _ _ _).mp hρ_mem.2 (e.symm r) (e.symm k)).1
  obtain ⟨-, heig_im, hM_eq⟩ :=
    matrix_eq_diagonal_add_rowCirculant_of_prime_dft hp hM_herm hQ_im
  let c : Fin p → ℂ := fun m ↦ if m = 0 then 0 else M 0 m
  let wB : Fin p → ℝ := fun k ↦ (dftCirculantEigenvalue c k).re
  let wA : Fin p → ℝ := fun r ↦ (M r r).re
  have hCDT : rowCirculant c =
      dftMatrix p * Matrix.diagonal (fun k ↦ (wB k : ℂ)) * (dftMatrix p)ᴴ := by
    rw [show (fun k ↦ (wB k : ℂ)) = dftCirculantEigenvalue c from
      funext fun k ↦ Complex.ext rfl (heig_im k).symm]
    exact Matrix.rowCirculant_eq_dftMatrix_mul_diagonal c
  have hdiagA : ∀ r : Fin p, M r r = (wA r : ℂ) := fun r ↦
    Complex.ext rfl (isSymmetric_im_inner_eq_zero hρ_sym (a' r))
  let ρA : H →ₗ[ℂ] H := ∑ i : Fin p, wA i • (rankOne ℂ (a' i) (a' i) : H →ₗ[ℂ] H)
  let ρB : H →ₗ[ℂ] H := ∑ j : Fin p, wB j • (rankOne ℂ (b' j) (b' j) : H →ₗ[ℂ] H)
  have hρ_split : ρ = ρA + ρB := by
    apply a'.toBasis.ext; intro s; apply a'.repr.injective; ext r
    rw [a'.repr_apply_apply, a'.repr_apply_apply, a'.coe_toBasis, LinearMap.add_apply,
      inner_add_right]
    have hA_entry : ⟪a' r, ρA (a' s)⟫_ℂ = Matrix.diagonal (fun k ↦ M k k) r s := by
      simp only [ρA, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        rankOne_apply, inner_sum, ← Complex.coe_smul, inner_smul_right, a'.inner_eq_ite]
      rw [Finset.sum_eq_single s (fun _ _ hks ↦ by simp [hks])
        (fun h ↦ absurd (Finset.mem_univ s) h)]
      by_cases hrs : r = s <;> simp [hrs, hdiagA]
    have hB_entry : ⟪a' r, ρB (a' s)⟫_ℂ = rowCirculant c r s := by
      rw [toLinearMap_rankOne_sum_eq_matrix a' b' wB r s, hU', ← hCDT]
    change M r s = _; rw [hA_entry, hB_entry]; simpa using congrFun (congrFun hM_eq r) s
  rw [hρ_split]
  exact Submodule.add_mem _
    (Submodule.span_mono Set.subset_union_left (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ((mem_basisProjSetA_iff a _).mpr
        ⟨e.symm i, by rw [ha']⟩))))
    (Submodule.span_mono Set.subset_union_right (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ((mem_basisProjSetB_iff b _).mpr
        ⟨e.symm j, by rw [hb']⟩))))

/-- Specialization of `simpleGeom_of_prime_dft` to `ι = Fin p`. -/
theorem simpleGeom_of_prime_dft_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℕ} (hp : p.Prime) [NeZero p]
    {a b : OrthonormalBasis (Fin p) ℂ H} (hU : a.transitionMatrix b = dftMatrix p) :
    0 < minOverlap a b ∧
      basisProjSetA a ∪ basisProjSetB b = pureKDPositiveSet a b ∧
      pureKDPositiveSet a b = (kdPositiveSet a b).extremePoints ℝ ∧
      kdPositiveSet a b = convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) :=
  simpleGeom_of_prime_dft hp (Equiv.refl (Fin p)) (by simpa [OrthonormalBasis.transitionMatrix_def])

end PrimeDFT

/-! ### 4. Generic Simple Geometry on the Unitary Group (`thm:simplegeom` Part 3) -/
section GenericUnitary

/-- The orthonormal basis of `EuclideanSpace ℂ ι` whose `j`-th vector is the `j`-th column of a
unitary matrix `U : Matrix.unitaryGroup ι ℂ`. -/
@[expose] def unitaryBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)

lemma unitaryBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) :
    unitaryBasis U =
      (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U) := rfl

@[simp]
theorem unitaryBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    unitaryBasis U j = WithLp.toLp 2 (U.1.col j) := by
  simp only [unitaryBasis_def, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single U j

@[simp]
theorem transitionMatrix_basisFun_unitaryBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (EuclideanSpace.basisFun ι ℂ).transitionMatrix (unitaryBasis U) = U.1 := by
  ext i j
  rw [OrthonormalBasis.transitionMatrix_apply, EuclideanSpace.basisFun_inner, unitaryBasis_apply]
  rfl

private def hermBase (d : ℕ) (q : Fin d × Fin d) : HermFrobenius (Fin d) :=
  Matrix.hermRealEquiv.symm (Pi.single q (1 : ℝ))

private def qImMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q ↦
    (star (U p.1 p.2) * ∑ k : Fin d, U k p.2 * (hermBase d q).toMatrix p.1 k).im

private def qImLin {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    HermFrobenius (Fin d) →ₗ[ℝ] (Fin d × Fin d → ℝ) :=
  (qImMat U).mulVecLin ∘ₗ Matrix.hermRealEquiv.toLinearMap

private lemma qImLin_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (X : HermFrobenius (Fin d)) (i j : Fin d) :
    qImLin U X (i, j) = (star (U i j) * ∑ k : Fin d, U k j * X.toMatrix i k).im := by
  have hdecomp : X = ∑ q : Fin d × Fin d, Matrix.hermRealEquiv X q • hermBase d q := by
    apply Matrix.hermRealEquiv.injective
    simp only [hermBase, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hlhs : qImLin U X (i, j) =
      ∑ q : Fin d × Fin d, Matrix.hermRealEquiv X q * qImMat U (i, j) q := by
    simp only [qImLin, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  have hrhs : (star (U i j) * ∑ k : Fin d, U k j * X.toMatrix i k).im =
      ∑ q : Fin d × Fin d, Matrix.hermRealEquiv X q * qImMat U (i, j) q := by
    conv_lhs => rw [hdecomp, map_sum]; simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.real_smul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Complex.im_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show ∑ k : Fin d, star (U i j) *
        (U k j * ((Matrix.hermRealEquiv X q : ℂ) * (hermBase d q).toMatrix i k)) =
        (Matrix.hermRealEquiv X q : ℂ) *
          (star (U i j) * ∑ k : Fin d, U k j * (hermBase d q).toMatrix i k) by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      Complex.im_ofReal_mul]; rfl
  exact hlhs.trans hrhs.symm

private lemma qImLin_eq_kdDist_im {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (X : HermFrobenius (Fin d)) (i j : Fin d) :
    qImLin U.1 X (i, j) =
      (kdDist (EuclideanSpace.basisFun (Fin d) ℂ) (unitaryBasis U)
        (HermFrobenius.toLinearMap (EuclideanSpace.basisFun (Fin d) ℂ) X) i j).im := by
  let a := EuclideanSpace.basisFun (Fin d) ℂ
  have ha_in : ∀ (k : Fin d) (v : EuclideanSpace ℂ (Fin d)), ⟪a k, v⟫_ℂ = v.ofLp k :=
    fun k v ↦ EuclideanSpace.basisFun_inner (Fin d) ℂ v k
  rw [qImLin_apply, kdDist_apply]; congr 1
  have hbj : unitaryBasis U j = ∑ k : Fin d, U.1 k j • a k := by
    conv_lhs => rw [← a.sum_repr' (unitaryBasis U j)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ha_in, unitaryBasis_apply]; rfl
  rw [show ⟪unitaryBasis U j, a i⟫_ℂ = star (U.1 i j) by
    rw [RCLike.star_def, ← inner_conj_symm (unitaryBasis U j) (a i), ha_in, unitaryBasis_apply]
    rfl]
  congr 1; rw [hbj, map_sum]; dsimp only [a]
  simp_rw [map_smul, inner_sum, inner_smul_right, HermFrobenius.inner_basis_toLinearMap]

private def projCol {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Fin d ⊕ Fin (d - 1) → HermFrobenius (Fin d)
  | Sum.inl k => HermFrobenius.outerSelf (EuclideanSpace.single k (1 : ℂ))
  | Sum.inr k =>
    HermFrobenius.outerSelf (WithLp.toLp 2 (U.col (Fin.castLE (Nat.sub_le d 1) k)))

private def projMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d ⊕ Fin (d - 1)) ℝ :=
  Matrix.of fun p v ↦ Matrix.hermRealEquiv (projCol U v) p

private def uRe {d : ℕ} (i j : Fin d) : MvPolynomial (Fin d × Fin d × Bool) ℝ :=
  MvPolynomial.X (i, j, false)

private def uIm {d : ℕ} (i j : Fin d) : MvPolynomial (Fin d × Fin d × Bool) ℝ :=
  MvPolynomial.X (i, j, true)

private def qImPolyMat (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) (MvPolynomial (Fin d × Fin d × Bool) ℝ) :=
  Matrix.of fun p q ↦
    let M := (hermBase d q).toMatrix
    let reSum := ∑ k : Fin d,
      (uRe k p.2 * MvPolynomial.C (M p.1 k).re - uIm k p.2 * MvPolynomial.C (M p.1 k).im)
    let imSum := ∑ k : Fin d,
      (uRe k p.2 * MvPolynomial.C (M p.1 k).im + uIm k p.2 * MvPolynomial.C (M p.1 k).re)
    uRe p.1 p.2 * imSum - uIm p.1 p.2 * reSum

private def projPolyMat (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d ⊕ Fin (d - 1)) (MvPolynomial (Fin d × Fin d × Bool) ℝ) :=
  Matrix.of fun p v ↦ match v with
    | Sum.inl k =>
      MvPolynomial.C (Matrix.hermRealEquiv (HermFrobenius.outerSelf
        (EuclideanSpace.single k (1 : ℂ))) p)
    | Sum.inr k =>
      let j : Fin d := Fin.castLE (Nat.sub_le d 1) k
      if p.1 ≤ p.2 then uRe p.1 j * uRe p.2 j + uIm p.1 j * uIm p.2 j
      else uIm p.2 j * uRe p.1 j - uRe p.2 j * uIm p.1 j

private lemma eval_qImPolyMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    (MvPolynomial.eval (Matrix.realCoord U)).mapMatrix (qImPolyMat d) = qImMat U := by
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, qImPolyMat, Matrix.of_apply, qImMat,
    map_sub, map_mul, map_sum, map_add, MvPolynomial.eval_C, uRe, uIm, MvPolynomial.eval_X,
    Matrix.realCoord_apply, Bool.false_eq_true, ↓reduceIte, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.im_sum, Complex.re_sum, Complex.mul_re, RCLike.star_def]
  ring

private lemma eval_projPolyMat_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d × Fin d) (v : Fin d ⊕ Fin (d - 1)) :
    MvPolynomial.eval (Matrix.realCoord U) (projPolyMat d p v) = projMat U p v := by
  rcases v with k | k
  · simp [projPolyMat, projMat, projCol]
  · simp only [projPolyMat, Matrix.of_apply, projMat, projCol, Matrix.hermRealEquiv_apply,
      HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply,
      RCLike.star_def]
    split_ifs <;> simp [uRe, uIm, Complex.mul_re, Complex.mul_im]; ring

private def allOnesMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun _ _ ↦ 1

private lemma isHermitian_allOnesMat (d : ℕ) : (allOnesMat d).IsHermitian := by
  ext i j; simp [allOnesMat]

private lemma cayley_allOnesMat_formula (d : ℕ) :
    let α : ℂ := 2 * Complex.I / (1 - Complex.I * (d : ℂ))
    Matrix.cayley (allOnesMat d) = 1 + α • allOnesMat d := by
  intro α; let J := allOnesMat d
  have hJJ : J * J = (d : ℂ) • J := by ext i j; simp [J, allOnesMat, Matrix.mul_apply]
  have hden : 1 - Complex.I * (d : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  let β : ℂ := Complex.I / (1 - Complex.I * (d : ℂ))
  have hinv : (1 - Complex.I • J)⁻¹ = 1 + β • J := Matrix.inv_eq_right_inv <| by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hJJ]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, J, allOnesMat, Matrix.of_apply]
    dsimp only [β]; by_cases hij : i = j <;> simp [hij] <;> field_simp [hden] <;> ring
  rw [Matrix.cayley_def]; change (1 + Complex.I • J) * (1 - Complex.I • J)⁻¹ = 1 + α • J
  rw [hinv]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hJJ]
  ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    J, allOnesMat, Matrix.of_apply]
  dsimp only [α, β]; by_cases hij : i = j <;> simp [hij] <;> field_simp [hden] <;> ring

private lemma witness_alpha_props (d : ℕ) :
    let α : ℂ := 2 * Complex.I / (1 - Complex.I * (d : ℂ))
    α = (((-2 * (d : ℝ) / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) +
        (((2 / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I ∧
      α.im = 2 / (1 + (d : ℝ) ^ 2) ∧
      α⁻¹ = -(((d : ℝ) / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * Complex.I := by
  intro α
  have hden : 1 - Complex.I * (d : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hpos_c : (1 + (d : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + (d : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hα_form : α = (((-2 * (d : ℝ) / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) +
      (((2 / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I := by
    dsimp only [α]; push_cast; field_simp [hden, hpos_c]; ring_nf; simp [Complex.I_sq]
  have him : α.im = 2 / (1 + (d : ℝ) ^ 2) := by
    rw [hα_form]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hinv : α⁻¹ = -(((d : ℝ) / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * Complex.I := by
    dsimp only [α]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [inv_div]; field_simp [h2i]; ring_nf; simp [Complex.I_sq]; ring
  exact ⟨hα_form, him, hinv⟩

private def witnessMat (d : ℕ) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.cayley (allOnesMat d), (isHermitian_allOnesMat d).cayley_mem_unitaryGroup⟩

private lemma witnessMat_entry (d : ℕ) (i j : Fin d) :
    (witnessMat d).1 i j =
      (if i = j then 1 else 0) + 2 * Complex.I / (1 - Complex.I * (d : ℂ)) := by
  change Matrix.cayley (allOnesMat d) i j = _
  rw [cayley_allOnesMat_formula d]; simp [allOnesMat, Matrix.one_apply]

private lemma sum_outerSelf_basisFun {d : ℕ} :
    ∑ i : Fin d, HermFrobenius.outerSelf (EuclideanSpace.single i (1 : ℂ)) =
      HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by
  ext r s
  simp only [map_sum, Matrix.sum_apply, HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    PiLp.ofLp_single, Pi.star_apply]
  by_cases hrs : r = s <;> simp [hrs, Pi.single_apply]

private lemma sum_outerSelf_unitary_col {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ k : Fin d, HermFrobenius.outerSelf (WithLp.toLp 2 (U.1.col k)) =
      HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by
  ext r s
  simp only [map_sum, Matrix.sum_apply, HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Matrix.col_apply, Pi.star_apply]
  simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) r) s

private lemma witness_ker_subset_span {d : ℕ} (hd : 2 ≤ d) :
    LinearMap.ker (qImLin (witnessMat d).1) ≤
      Submodule.span ℝ (Set.range (projCol (witnessMat d).1)) := by
  intro X hX
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d).ne'
  let α : ℂ := 2 * Complex.I / (1 - Complex.I * (d : ℂ))
  have hU_entry : ∀ i j : Fin d, (witnessMat d).1 i j = (if i = j then 1 else 0) + α :=
    witnessMat_entry d
  obtain ⟨hα_form, him, hα_inv⟩ := witness_alpha_props d
  have hX_herm : ∀ i j : Fin d, star (X.toMatrix j i) = X.toMatrix i j := fun i j ↦
    congrFun (congrFun X.isHermitian_toMatrix i) j
  let R : Fin d → ℂ := fun i ↦ ∑ k : Fin d, X.toMatrix i k
  let η : Fin d → ℝ := fun i ↦ (R i).im
  have hsum_η : ∑ i : Fin d, η i = 0 := by
    have hreal : star (∑ i : Fin d, R i) = ∑ i : Fin d, R i := by
      simp only [R, star_sum, hX_herm]; exact Finset.sum_comm
    simpa [η, Complex.im_sum] using Complex.conj_eq_iff_im.mp hreal
  have hX_off : ∀ i j : Fin d, i ≠ j →
      (X.toMatrix i j).re = η i + η j ∧ (X.toMatrix i j).im = (η i - η j) / (d : ℝ) := by
    have heq : ∀ i j : Fin d, i ≠ j →
        (X.toMatrix i j).re = -(d : ℝ) * (X.toMatrix i j).im + 2 * η i := fun i j hij ↦ by
      have hker := congrFun (LinearMap.mem_ker.mp hX) (i, j); rw [qImLin_apply] at hker
      have hUij : (witnessMat d).1 i j = α := by simp [hU_entry i j, hij]
      have hsum : ∑ k : Fin d, (witnessMat d).1 k j * X.toMatrix i k =
          X.toMatrix i j + α * R i := by
        have h1 (k : Fin d) : (witnessMat d).1 k j * X.toMatrix i k =
            (if k = j then X.toMatrix i j else 0) + α * X.toMatrix i k := by
          by_cases hk : k = j <;> simp [hU_entry, hk, add_mul]
        simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]; simp [R]
      have hα_ne : α ≠ 0 := fun h0 ↦ by
        have hpos : (0 : ℝ) < 2 / (1 + (d : ℝ) ^ 2) := by positivity
        linarith [him, h0 ▸ Complex.zero_im]
      have hns_pos : (0 : ℝ) < Complex.normSq α := Complex.normSq_pos.mpr hα_ne
      have hst : star α = (Complex.normSq α : ℂ) * α⁻¹ := by
        rw [← Complex.mul_conj, ← RCLike.star_def, mul_comm α, mul_assoc,
          mul_inv_cancel₀ hα_ne, mul_one]
      have hmul : star α * (X.toMatrix i j + α * R i) =
          (Complex.normSq α : ℂ) * (α⁻¹ * X.toMatrix i j + R i) := by
        rw [mul_add, ← mul_assoc, mul_comm (star α) α, RCLike.star_def, Complex.mul_conj,
          ← RCLike.star_def, hst]; ring
      rw [hUij, hsum, hmul, Complex.im_ofReal_mul] at hker
      have him_zero := (mul_eq_zero.mp hker).resolve_left hns_pos.ne'
      have hα_inv' : α⁻¹ = -(((d : ℝ) / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * Complex.I := hα_inv
      have hinv_re : α⁻¹.re = -((d : ℝ) / 2) := by rw [hα_inv']; simp
      have hinv_im : α⁻¹.im = -(1 / 2 : ℝ) := by rw [hα_inv']; simp
      rw [Complex.add_im, Complex.mul_im, hinv_re, hinv_im] at him_zero
      dsimp only [η] at him_zero ⊢; linarith
    intro i j hij
    have hij_eq := heq i j hij; have hji_eq := heq j i hij.symm
    have hre_sym : (X.toMatrix j i).re = (X.toMatrix i j).re := by
      simpa using congrArg Complex.re (hX_herm j i).symm
    have him_sym : (X.toMatrix j i).im = -(X.toMatrix i j).im := by
      simpa using congrArg Complex.im (hX_herm j i).symm
    rw [hre_sym, him_sym] at hji_eq; exact ⟨by linarith, eq_div_of_mul_eq hd_ne (by linarith)⟩
  let s : Fin d → ℝ := fun k ↦ -((1 + (d : ℝ) ^ 2) / (2 * (d : ℝ))) * η k
  have hs_sum : ∑ k : Fin d, s k = 0 := by simp_rw [s, ← Finset.mul_sum, hsum_η, mul_zero]
  let B : Fin d → HermFrobenius (Fin d) :=
    fun k ↦ HermFrobenius.outerSelf (WithLp.toLp 2 ((witnessMat d).1.col k))
  let A : Fin d → HermFrobenius (Fin d) :=
    fun i ↦ HermFrobenius.outerSelf (EuclideanSpace.single i (1 : ℂ))
  have hB_span : ∀ k : Fin d, B k ∈ Submodule.span ℝ (Set.range (projCol (witnessMat d).1)) := by
    intro k; by_cases hk : k.1 < d - 1
    · exact Submodule.subset_span ⟨Sum.inr ⟨k.1, hk⟩, rfl⟩
    · let j₁ : Fin d := ⟨d - 1, by omega⟩
      have hbij : ∑ k' ∈ Finset.univ.erase j₁, B k' =
          ∑ k' : Fin (d - 1), B (Fin.castLE (Nat.sub_le d 1) k') :=
        (Finset.sum_nbij (Fin.castLE (Nat.sub_le d 1))
          (fun k' _ ↦ Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp [j₁]; omega), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun m hm ↦ ⟨⟨m.1, by
              have hne : m.1 ≠ d - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
              omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)).symm
      have hBj₁ : B j₁ =
          ∑ i : Fin d, A i - ∑ k' : Fin (d - 1), B (Fin.castLE (Nat.sub_le d 1) k') := by
        rw [← hbij, eq_sub_iff_add_eq.mpr
          (Finset.add_sum_erase Finset.univ B (Finset.mem_univ j₁)),
          sum_outerSelf_unitary_col, sum_outerSelf_basisFun]
      rw [show k = j₁ from Fin.ext (by dsimp [j₁]; omega), hBj₁]
      exact Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.sum_mem _ fun k' _ ↦ Submodule.subset_span ⟨Sum.inr k', rfl⟩)
  let XB : HermFrobenius (Fin d) := ∑ k : Fin d, s k • B k
  let Y : HermFrobenius (Fin d) := X - XB
  have hY_off : ∀ i j : Fin d, i ≠ j → Y.toMatrix i j = 0 := fun i j hij ↦ by
    have hXB_entry : XB.toMatrix i j = (s i : ℂ) * star α + (s j : ℂ) * α := by
      have hterm (k : Fin d) : (s k • B k).toMatrix i j = (s k : ℂ) *
          (star α * (if k = i then 1 else 0) + α * (if k = j then 1 else 0) + α * star α) := by
        simp only [B, map_smul, Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf,
          Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply, Complex.real_smul, hU_entry]
        congr 1; by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · subst hki; simp [hkj, Ne.symm hkj]; ring
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
      simp only [XB, map_sum, Matrix.sum_apply, hterm]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs_sum,
        Complex.ofReal_zero, zero_mul, add_zero]
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [↓reduceIte, mul_one]
    have hα_val : α = (((-2 * (d : ℝ) / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) +
        (((2 / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I := hα_form
    have hstar_form : star α = (((-2 * (d : ℝ) / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) -
        (((2 / (1 + (d : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I := by
      rw [hα_val, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]; ring
    have hpos : (1 + (d : ℝ) ^ 2) ≠ 0 := by positivity
    have h1 : XB.toMatrix i j =
        (((η i + η j : ℝ) : ℂ)) + ((((η i - η j) / (d : ℝ) : ℝ) : ℂ)) * Complex.I := by
      rw [hXB_entry, hstar_form, hα_val]; dsimp only [s]; push_cast
      field_simp [hd_ne, hpos]; ring
    obtain ⟨hre, him_eq⟩ := hX_off i j hij
    have hXB_eq : XB.toMatrix i j = X.toMatrix i j :=
      Complex.ext (by rw [h1]; simp [hre]) (by rw [h1]; simp [him_eq])
    simp [Y, hXB_eq]
  have hY_eq : Y = ∑ i : Fin d, (Y.toMatrix i i).re • A i := by
    ext i j
    simp only [A, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.star_apply]
    by_cases hij : i = j
    · subst hij
      have him0 : (Y.toMatrix i i).im = 0 :=
        Complex.conj_eq_iff_im.mp (congrFun (congrFun Y.isHermitian_toMatrix i) i)
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [Complex.ext_iff, him0]
    · rw [hY_off i j hij]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i <;> simp [hki, hij, Ne.symm]).symm
  rw [show X = Y + XB by simp [Y]]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hB_span k))
  rw [hY_eq]; exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)

private lemma witness_projCol_linearIndependent {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent ℝ (projCol (witnessMat d).1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let α : ℂ := 2 * Complex.I / (1 - Complex.I * (d : ℂ))
  have him := (witness_alpha_props d).2.1
  let j₁ : Fin d := ⟨d - 1, by omega⟩
  have hc_inr : ∀ j : Fin (d - 1), c (Sum.inr j) = 0 := fun j ↦ by
    let i : Fin d := Fin.castLE (Nat.sub_le d 1) j
    have hij₁ : i ≠ j₁ := Fin.ne_of_val_ne (by dsimp [i, j₁]; omega)
    have hentry := congrArg (fun M : HermFrobenius (Fin d) ↦ M.toMatrix i j₁) hc
    rw [map_sum, Matrix.sum_apply, Fintype.sum_sum_type] at hentry
    have hA_zero : ∑ k : Fin d,
        (c (Sum.inl k) • projCol (witnessMat d).1 (Sum.inl k)).toMatrix i j₁ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp only [projCol, map_smul, Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf,
          Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.star_apply, Complex.real_smul]
        by_cases hki : k = i <;> simp [hki, hij₁]
    have hB_calc : ∑ k : Fin (d - 1),
          (c (Sum.inr k) • projCol (witnessMat d).1 (Sum.inr k)).toMatrix i j₁ =
        (c (Sum.inr j) : ℂ) * star α +
          ((∑ k : Fin (d - 1), c (Sum.inr k) : ℝ) : ℂ) * ((Complex.normSq α : ℝ) : ℂ) := by
      have hterm (k : Fin (d - 1)) :
          (c (Sum.inr k) • projCol (witnessMat d).1 (Sum.inr k)).toMatrix i j₁ =
            (c (Sum.inr k) : ℂ) *
              ((if k = j then star α else 0) + ((Complex.normSq α : ℝ) : ℂ)) := by
        let k' : Fin d := Fin.castLE (Nat.sub_le d 1) k
        have hkj₁ : k' ≠ j₁ := Fin.ne_of_val_ne (by dsimp [k', j₁]; omega)
        simp only [projCol, map_smul, Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf,
          Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply, Complex.real_smul]
        have h1 : (witnessMat d).1 i k' = (if k = j then 1 else 0) + α := by
          rw [witnessMat_entry]
          simp [show i = k' ↔ k = j by simp only [i, k', Fin.ext_iff, Fin.val_castLE, eq_comm], α]
        have h2 : star ((witnessMat d).1 j₁ k') = star α := by
          simp [witnessMat_entry, hkj₁.symm, α]
        have hns : α * star α = ((Complex.normSq α : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj]
        change (c (Sum.inr k) : ℂ) * ((witnessMat d).1 i k' * star ((witnessMat d).1 j₁ k')) = _
        rw [h1, h2, ← hns]; split_ifs <;> ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      · rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp
      · push_cast; rfl
    rw [hA_zero, zero_add, hB_calc, map_zero, Matrix.zero_apply] at hentry
    have him_eq := congrArg Complex.im hentry.symm
    simp only [Complex.zero_im, Complex.add_im, Complex.im_ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_im, add_zero] at him_eq
    have hstar_ne : (star α).im ≠ 0 := by
      rw [RCLike.star_def, Complex.conj_im, him]; exact neg_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp him_eq.symm).resolve_right hstar_ne
  intro v; rcases v with i | j
  · have hentry := congrArg (fun M : HermFrobenius (Fin d) ↦ M.toMatrix i i) hc
    rw [map_sum, Matrix.sum_apply, Fintype.sum_sum_type] at hentry
    have hB_zero : ∑ k : Fin (d - 1),
        (c (Sum.inr k) • projCol (witnessMat d).1 (Sum.inr k)).toMatrix i i = 0 := by simp [hc_inr]
    have hA_calc : ∑ k : Fin d,
        (c (Sum.inl k) • projCol (witnessMat d).1 (Sum.inl k)).toMatrix i i =
        (c (Sum.inl i) : ℂ) := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [projCol, Matrix.vecMulVec_apply, hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [projCol, Complex.real_smul, Matrix.vecMulVec_apply]
    rw [hB_zero, add_zero, hA_calc, map_zero, Matrix.zero_apply] at hentry
    exact Complex.ofReal_injective (by simpa using hentry)
  · exact hc_inr j

private lemma rank_qImMat_add_finrank_ker (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    (qImMat U).rank + Module.finrank ℝ (LinearMap.ker (qImLin U)) = d * d := by
  have hdim : Module.finrank ℝ (HermFrobenius (Fin d)) = d * d := by
    rw [Matrix.hermRealEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_prod,
      Fintype.card_fin]
  have hrange_eq : LinearMap.range (qImLin U) = LinearMap.range (qImMat U).mulVecLin := by
    ext y; simp only [LinearMap.mem_range, qImLin, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨Matrix.hermRealEquiv X, hX⟩,
      fun ⟨x, hx⟩ ↦ ⟨Matrix.hermRealEquiv.symm x, by simpa using hx⟩⟩
  change Module.finrank ℝ (LinearMap.range (qImMat U).mulVecLin) +
    Module.finrank ℝ (LinearMap.ker (qImLin U)) = d * d
  rw [← hrange_eq, ← hdim]; exact LinearMap.finrank_range_add_finrank_ker (qImLin U)

private lemma sq_sub_pred_sq {d : ℕ} (hd : 1 ≤ d) : d * d - (d - 1) ^ 2 = 2 * d - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show (1 + k) * (1 + k) - (1 + k - 1) ^ 2 = (2 * k + 1) + k ^ 2 - k ^ 2 by
      congr 1 <;> [ring; simp], Nat.add_sub_cancel]; omega

/-- Generic simple geometry (`thm:simplegeom` Part 3): for every dimension `d ≥ 2`, there exists an
open, dense, Haar-probability-`1` subset `S ⊆ Matrix.unitaryGroup (Fin d) ℂ` such that for every
`U ∈ S`, `0 < minOverlap a (unitaryBasis U)` and `basisProjSetA a ∪ basisProjSetB (unitaryBasis U)
= pureKDPositiveSet a (unitaryBasis U) = (kdPositiveSet a (unitaryBasis U)).extremePoints ℝ` and
`kdPositiveSet a (unitaryBasis U) = convexHull ℝ (basisProjSetA a ∪ basisProjSetB
(unitaryBasis U))` (`a = EuclideanSpace.basisFun (Fin d) ℂ`). -/
theorem simpleGeom_generic_unitary (d : ℕ) (hd : 2 ≤ d) :
    let H := EuclideanSpace ℂ (Fin d)
    let a : OrthonormalBasis (Fin d) ℂ H := EuclideanSpace.basisFun (Fin d) ℂ
    let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    ∃ S : Set (Matrix.unitaryGroup (Fin d) ℂ),
      IsOpen S ∧ Dense S ∧ TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) S = 1 ∧
      ∀ U ∈ S,
        0 < minOverlap a (unitaryBasis U) ∧
        basisProjSetA a ∪ basisProjSetB (unitaryBasis U) = pureKDPositiveSet a (unitaryBasis U) ∧
        pureKDPositiveSet a (unitaryBasis U) =
          (kdPositiveSet a (unitaryBasis U)).extremePoints ℝ ∧
        kdPositiveSet a (unitaryBasis U) =
          convexHull ℝ (basisProjSetA a ∪ basisProjSetB (unitaryBasis U)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  let H := EuclideanSpace ℂ (Fin d)
  let a : OrthonormalBasis (Fin d) ℂ H := EuclideanSpace.basisFun (Fin d) ℂ
  have hQ_rank : (d - 1) ^ 2 ≤ (qImMat (witnessMat d).1).rank := by
    have hker_le : Module.finrank ℝ (LinearMap.ker (qImLin (witnessMat d).1)) ≤ 2 * d - 1 := by
      have h3 : (Set.range (projCol (witnessMat d).1)).toFinset.card ≤ 2 * d - 1 :=
        ((Finset.card_le_card fun x hx ↦ by
            obtain ⟨v, rfl⟩ := Set.mem_toFinset.mp hx
            exact Finset.mem_image_of_mem _ (Finset.mem_univ v)).trans
          Finset.card_image_le).trans (by simp; omega)
      exact (Submodule.finrank_mono (witness_ker_subset_span hd)).trans
        ((finrank_span_le_card (R := ℝ) _).trans (by simpa using h3))
    have hrn := rank_qImMat_add_finrank_ker d (witnessMat d).1
    have hsq := sq_sub_pred_sq (show 1 ≤ d by omega); omega
  obtain ⟨rQ, cQ, hrQ_det⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hQ_rank
  have hP_rank : 2 * d - 1 ≤ (projMat (witnessMat d).1).rank := by
    have hcol : LinearIndependent ℝ (projMat (witnessMat d).1).col :=
      (witness_projCol_linearIndependent hd).map'
        Matrix.hermRealEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr Matrix.hermRealEquiv.injective)
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol]; simp; omega
  obtain ⟨rP, cP, hrP_det⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hP_rank
  let P_entry : MvPolynomial (Fin d × Fin d × Bool) ℝ :=
    ∏ i : Fin d, ∏ j : Fin d, (uRe i j ^ 2 + uIm i j ^ 2)
  let P := P_entry * ((qImPolyMat d).submatrix rQ cQ).det * ((projPolyMat d).submatrix rP cP).det
  have hP_entry_eval (U : Matrix (Fin d) (Fin d) ℂ) :
      MvPolynomial.eval (Matrix.realCoord U) P_entry =
        ∏ i : Fin d, ∏ j : Fin d, Complex.normSq (U i j) := by
    simp only [P_entry, map_prod, map_add, map_pow, uRe, uIm, MvPolynomial.eval_X,
      Matrix.realCoord_apply, Bool.false_eq_true, ↓reduceIte, Complex.normSq_apply]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hP_Q_eval (U : Matrix (Fin d) (Fin d) ℂ) :
      MvPolynomial.eval (Matrix.realCoord U) ((qImPolyMat d).submatrix rQ cQ).det =
        ((qImMat U).submatrix rQ cQ).det := by
    rw [RingHom.map_det]; congr 1; ext a' b'
    exact congrFun (congrFun (eval_qImPolyMat U) (rQ a')) (cQ b')
  have hP_proj_eval (U : Matrix (Fin d) (Fin d) ℂ) :
      MvPolynomial.eval (Matrix.realCoord U) ((projPolyMat d).submatrix rP cP).det =
        ((projMat U).submatrix rP cP).det := by
    rw [RingHom.map_det]; congr 1; ext a' b'; exact eval_projPolyMat_apply U (rP a') (cP b')
  have hUstar_ne : MvPolynomial.eval (Matrix.realCoord (witnessMat d).1) P ≠ 0 := by
    rw [map_mul, map_mul, hP_entry_eval, hP_Q_eval, hP_proj_eval]
    refine mul_ne_zero (mul_ne_zero ?_ hrQ_det) hrP_det
    rw [Finset.prod_ne_zero_iff]; intro i _; rw [Finset.prod_ne_zero_iff]; intro j _
    refine (Complex.normSq_pos.mpr fun h0 ↦ ?_).ne'
    have hpos : (0 : ℝ) < 2 / (1 + (d : ℝ) ^ 2) := by positivity
    have hUim : ((witnessMat d).1 i j).im = 2 / (1 + (d : ℝ) ^ 2) := by
      rw [witnessMat_entry, Complex.add_im, (witness_alpha_props d).2.1]
      by_cases hij : i = j <;> simp [hij]
    rw [h0, Complex.zero_im] at hUim; linarith
  obtain ⟨hopen, hdense, hprob⟩ :=
    Matrix.isOpen_dense_haarProb_one_eval_ne_zero P ⟨(witnessMat d).1, (witnessMat d).2, hUstar_ne⟩
  refine ⟨{U : Matrix.unitaryGroup (Fin d) ℂ | MvPolynomial.eval (Matrix.realCoord U.1) P ≠ 0},
    hopen, hdense, hprob, fun U hU ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, P] at hU
  rw [map_mul, map_mul, hP_entry_eval, hP_Q_eval, hP_proj_eval, mul_ne_zero_iff,
    mul_ne_zero_iff] at hU
  have hU_entry : ∀ i j : Fin d, U.1 i j ≠ 0 := fun i j ↦ by
    have h1 := Finset.prod_ne_zero_iff.mp hU.1.1 i (Finset.mem_univ i)
    have h2 := Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)
    exact Complex.normSq_pos.mp (lt_of_le_of_ne (Complex.normSq_nonneg _) h2.symm)
  have hm_pos : 0 < minOverlap a (unitaryBasis U) := (minOverlap_pos_iff _ _).mpr fun i j ↦ by
    rw [← OrthonormalBasis.transitionMatrix_apply, transitionMatrix_basisFun_unitaryBasis]
    exact hU_entry i j
  refine ⟨hm_pos, simpleGeom_of_kdPositiveSet_subset_span hm_pos fun ρ hρ ↦ ?_⟩
  have hker_le : Module.finrank ℝ (LinearMap.ker (qImLin U.1)) ≤ 2 * d - 1 := by
    have hrn := rank_qImMat_add_finrank_ker d U.1
    have hQ_ge := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rQ, cQ, hU.1.2⟩
    have hsq := sq_sub_pred_sq (show 1 ≤ d by omega); omega
  have hP_ge : 2 * d - 1 ≤ (projMat U.1).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rP, cP, hU.2⟩
  have hspan_ge : 2 * d - 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (projCol U.1))) := by
    have hmap_eq : Submodule.map Matrix.hermRealEquiv.toLinearMap
        (Submodule.span ℝ (Set.range (projCol U.1))) =
        Submodule.span ℝ (Set.range (projMat U.1).col) := by
      rw [LinearMap.map_span, ← Set.range_comp]; rfl
    rw [← LinearEquiv.finrank_map_eq Matrix.hermRealEquiv
      (Submodule.span ℝ (Set.range (projCol U.1))), hmap_eq, ← Matrix.rank_eq_finrank_span_cols]
    exact hP_ge
  have hcolA (k : Fin d) : projCol U.1 (Sum.inl k) = HermFrobenius.outerSelf (a.repr (a k)) := by
    dsimp only [projCol, a]; rw [OrthonormalBasis.repr_self]
  have hcolB (k : Fin (d - 1)) : projCol U.1 (Sum.inr k) =
      HermFrobenius.outerSelf (a.repr (unitaryBasis U (Fin.castLE (Nat.sub_le d 1) k))) := by
    refine congrArg HermFrobenius.outerSelf ?_; ext m; dsimp only [a]
    rw [EuclideanSpace.basisFun_repr, unitaryBasis_apply]
  have hspan_le_ker : Submodule.span ℝ (Set.range (projCol U.1)) ≤ LinearMap.ker (qImLin U.1) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; ext ⟨i, j⟩
    rw [qImLin_eq_kdDist_im U, Pi.zero_apply]
    rcases v with k | k
    · rw [hcolA, HermFrobenius.toLinearMap_outerSelf_repr]
      exact ((isKDPositive_iff _ _ _).mp (isKDPositive_rankOne_self_a a (unitaryBasis U) k) i j).1
    · rw [hcolB, HermFrobenius.toLinearMap_outerSelf_repr]
      exact ((isKDPositive_iff _ _ _).mp
        (isKDPositive_rankOne_self_b a (unitaryBasis U) (Fin.castLE (Nat.sub_le d 1) k)) i j).1
  have hker_eq : Submodule.span ℝ (Set.range (projCol U.1)) = LinearMap.ker (qImLin U.1) :=
    Submodule.eq_of_le_of_finrank_le hspan_le_ker (hker_le.trans hspan_ge)
  have hρ_mem := (mem_kdPositiveSet_iff a (unitaryBasis U) ρ).mp hρ
  let X := HermFrobenius.ofIsSymmetric a ρ hρ_mem.1.isPositive.isSymmetric
  have hX_ker : X ∈ LinearMap.ker (qImLin U.1) := by
    rw [LinearMap.mem_ker]; ext ⟨i, j⟩
    rw [qImLin_eq_kdDist_im U, HermFrobenius.toLinearMap_ofIsSymmetric, Pi.zero_apply]
    exact ((isKDPositive_iff _ _ _).mp hρ_mem.2 i j).1
  rw [← hker_eq] at hX_ker
  have hX_span : X ∈
      Submodule.span ℝ (basisProjHermSetA a ∪ basisProjHermSetB a (unitaryBasis U)) := by
    refine Submodule.span_mono ?_ hX_ker; rintro _ ⟨v, rfl⟩
    rcases v with k | k
    · exact Or.inl ((mem_basisProjHermSetA_iff _ _).mpr ⟨k, hcolA k⟩)
    · exact Or.inr ((mem_basisProjHermSetB_iff _ _ _).mpr
        ⟨Fin.castLE (Nat.sub_le d 1) k, hcolB k⟩)
  have himg := Submodule.mem_map.mpr
    ⟨X, hX_span, HermFrobenius.toLinearMap_ofIsSymmetric a ρ hρ_mem.1.isPositive.isSymmetric⟩
  rwa [LinearMap.map_span, Set.image_union,
    image_toLinearMap_basisProjHermSetA, image_toLinearMap_basisProjHermSetB] at himg

end GenericUnitary

/-! ### 5. Complete Incompatibility (`s:coinc`) -/
section CompleteIncompatibility

section DefAndNoncommute

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Two orthonormal bases `a` and `b` are completely incompatible if every square minor of their
transition matrix `a.transitionMatrix b` is nonzero. -/
@[expose] def CompletelyIncompatible (a b : OrthonormalBasis ι ℂ H) : Prop :=
  (a.transitionMatrix b).AllMinorsNeZero

lemma completelyIncompatible_def (a b : OrthonormalBasis ι ℂ H) :
    CompletelyIncompatible a b = (a.transitionMatrix b).AllMinorsNeZero := rfl

@[simp]
lemma completelyIncompatible_iff (a b : OrthonormalBasis ι ℂ H) :
    CompletelyIncompatible a b ↔ (a.transitionMatrix b).AllMinorsNeZero := Iff.rfl

/-- Complete incompatibility implies strictly positive minimum overlap `0 < minOverlap a b`. -/
theorem minOverlap_pos_of_completelyIncompatible [Nonempty ι] {a b : OrthonormalBasis ι ℂ H}
    (h : CompletelyIncompatible a b) : 0 < minOverlap a b := by
  rw [minOverlap_pos_iff]; intro i j; exact h.apply_ne_zero i j

/-- Basis subspace projector `Π_A(S) = ∑ i ∈ S, |a_i⟩⟨a_i|`. -/
@[expose] def basisSubspaceProj (a : OrthonormalBasis ι ℂ H) (S : Finset ι) : H →ₗ[ℂ] H :=
  ∑ i ∈ S, (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H)

lemma basisSubspaceProj_def (a : OrthonormalBasis ι ℂ H) (S : Finset ι) :
    basisSubspaceProj a S = ∑ i ∈ S, (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) := rfl

@[simp]
theorem basisSubspaceProj_apply (a : OrthonormalBasis ι ℂ H) (S : Finset ι) (x : H) :
    basisSubspaceProj a S x = ∑ i ∈ S, ⟪a i, x⟫_ℂ • a i := by
  simp [basisSubspaceProj_def]

/-- Every basis subspace projector `basisSubspaceProj a S` is symmetric. -/
theorem isSymmetric_basisSubspaceProj (a : OrthonormalBasis ι ℂ H) (S : Finset ι) :
    (basisSubspaceProj a S).IsSymmetric := fun x y ↦ by
  simp only [basisSubspaceProj_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← inner_conj_symm x (a i), mul_comm]

private lemma basisSubspaceProj_apply_basis [DecidableEq ι] (a : OrthonormalBasis ι ℂ H)
    (S : Finset ι) {i : ι} : basisSubspaceProj a S (a i) = if i ∈ S then a i else 0 := by
  rw [basisSubspaceProj_apply]; split_ifs with hi
  · rw [Finset.sum_eq_single i (fun _ _ hki ↦ by simp [a.inner_eq_ite, hki])
      (fun h ↦ absurd hi h)]; simp
  · exact Finset.sum_eq_zero fun _ hk ↦ by
      simp [a.inner_eq_ite, show _ ≠ i from fun h ↦ hi (h ▸ hk)]

/-- Every basis subspace projector `basisSubspaceProj a S` is idempotent. -/
theorem basisSubspaceProj_mul_self (a : OrthonormalBasis ι ℂ H) (S : Finset ι) :
    basisSubspaceProj a S * basisSubspaceProj a S = basisSubspaceProj a S := by
  classical
  apply a.toBasis.ext; intro i
  rw [a.coe_toBasis, mul_apply_eq_comp, basisSubspaceProj_apply_basis]
  split_ifs with hi
  · rw [basisSubspaceProj_apply_basis]; simp [hi]
  · simp

private lemma not_commute_basisSubspaceProj_of_card_le {a b : OrthonormalBasis ι ℂ H}
    (h : CompletelyIncompatible a b) {S T : Finset ι} [DecidableEq ι]
    (hS : S.Nonempty) (hT : T.Nonempty) (hle : T.card ≤ Sᶜ.card) :
    basisSubspaceProj a S * basisSubspaceProj b T ≠
      basisSubspaceProj b T * basisSubspaceProj a S := by
  intro hcomm
  obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨j₀, hj₀⟩ := hT
  let P := basisSubspaceProj a S; let Q := basisSubspaceProj b T
  let x := a i₀; let y := Q x
  have hPx : P x = x := by dsimp only [P, x]; rw [basisSubspaceProj_apply_basis]; simp [hi₀]
  have hPy : P y = y := by change (P * Q) x = Q x; rw [hcomm]; exact congrArg Q hPx
  have hy_zero : ∀ i ∈ Sᶜ, ⟪a i, y⟫_ℂ = 0 := fun i hi ↦ by
    have h1 := (isSymmetric_basisSubspaceProj a S (a i) y).symm
    rw [hPy, basisSubspaceProj_apply_basis] at h1
    simpa [Finset.mem_compl.mp hi] using h1
  obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hle
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let eR : Fin T.card ≃ R' :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe R').trans hR'_card)).symm
  let r : Fin T.card ↪ ι := ⟨fun k ↦ (eR k).1, fun _ _ hEq ↦ eR.injective (Subtype.ext hEq)⟩
  let c : Fin T.card ↪ ι := ⟨fun k ↦ (eT k).1, fun _ _ hEq ↦ eT.injective (Subtype.ext hEq)⟩
  let v : Fin T.card → ℂ := fun k ↦ ⟪b (c k), x⟫_ℂ
  have hmulVec : ((a.transitionMatrix b).submatrix r c).mulVec v = 0 := by
    ext u
    have hsum : ∑ k : Fin T.card, (a.transitionMatrix b).submatrix r c u k * v k =
        ⟪a (r u), y⟫_ℂ := by
      have hy_eq : ⟪a (r u), y⟫_ℂ = ∑ j ∈ T, ⟪a (r u), b j⟫_ℂ * ⟪b j, x⟫_ℂ := by
        dsimp only [y, Q]; rw [basisSubspaceProj_apply, inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
      rw [hy_eq]
      refine Finset.sum_bij (fun k _ ↦ c k) (fun k _ ↦ (eT k).2)
        (fun _ _ _ _ h ↦ c.injective h) (fun j hj ↦ ⟨eT.symm ⟨j, hj⟩, Finset.mem_univ _,
          congrArg Subtype.val (eT.apply_symm_apply ⟨j, hj⟩)⟩)
        (fun k _ ↦ by rw [Matrix.submatrix_apply, OrthonormalBasis.transitionMatrix_apply])
    rw [Matrix.mulVec, dotProduct, hsum, hy_zero (r u) (hR'_sub (eR u).2), Pi.zero_apply]
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero (h.submatrix_det_ne_zero r c) hmulVec
  have hk₀ : ⟪x, b j₀⟫_ℂ = 0 := by
    have h1 := congrFun hv0 (eT.symm ⟨j₀, hj₀⟩)
    change ⟪b (eT (eT.symm ⟨j₀, hj₀⟩)).1, x⟫_ℂ = 0 at h1
    rw [Equiv.apply_symm_apply] at h1
    rw [← inner_conj_symm x (b j₀), h1, map_zero]
  exact h.apply_ne_zero i₀ j₀ (by simpa [x] using hk₀)

/-- Complete incompatibility implies noncommutativity of proper nontrivial basis subspace
projectors: if `CompletelyIncompatible a b`, `S.Nonempty`, `T.Nonempty`, `S ≠ Finset.univ`,
and `T ≠ Finset.univ`, then `basisSubspaceProj a S * basisSubspaceProj b T ≠
basisSubspaceProj b T * basisSubspaceProj a S`. -/
theorem not_commute_basisSubspaceProj_of_completelyIncompatible {a b : OrthonormalBasis ι ℂ H}
    (h : CompletelyIncompatible a b) {S T : Finset ι}
    (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    (hS_univ : S ≠ Finset.univ) (hT_univ : T ≠ Finset.univ) :
    basisSubspaceProj a S * basisSubspaceProj b T ≠
      basisSubspaceProj b T * basisSubspaceProj a S := by
  classical
  by_cases hle : T.card ≤ Sᶜ.card
  · exact not_commute_basisSubspaceProj_of_card_le h hS_ne hT_ne hle
  · have hS_compl_ne : Sᶜ.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt (Finset.compl_eq_empty_iff S).mp hS_univ)
    have hT_compl_ne : Tᶜ.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt (Finset.compl_eq_empty_iff T).mp hT_univ)
    have hle' : Tᶜ.card ≤ (Sᶜ)ᶜ.card := by
      have := Finset.card_compl S; have := Finset.card_compl T; rw [compl_compl]; omega
    intro hcomm
    apply not_commute_basisSubspaceProj_of_card_le h hS_compl_ne hT_compl_ne hle'
    have hP : basisSubspaceProj a S + basisSubspaceProj a Sᶜ = 1 := by
      simp only [basisSubspaceProj_def, Finset.sum_add_sum_compl, sum_rankOne_basis_eq_one]
    have hQ : basisSubspaceProj b T + basisSubspaceProj b Tᶜ = 1 := by
      simp only [basisSubspaceProj_def, Finset.sum_add_sum_compl, sum_rankOne_basis_eq_one]
    rw [eq_sub_of_add_eq' hP, eq_sub_of_add_eq' hQ]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm]; abel

end DefAndNoncommute

section CharacterizationAndGenericity

/-- For dimension `Fintype.card ι ≤ 3`, complete incompatibility is equivalent to strictly positive
minimum overlap `0 < minOverlap a b`. -/
theorem completelyIncompatible_iff_minOverlap_pos_of_card_le_three
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hn : Fintype.card ι ≤ 3) :
    CompletelyIncompatible a b ↔ 0 < minOverlap a b := by
  classical rw [completelyIncompatible_iff, minOverlap_pos_iff,
    Matrix.allMinorsNeZero_iff_entry_ne_zero_of_card_le_three hn
      (a.transitionMatrix_mem_unitaryGroup b)]; rfl

/-- Sharpness witness for `Fintype.card ι ≤ 3`: in dimension `4`, the standard basis and
`Matrix.dftBasis 4` have `0 < minOverlap`, yet are not completely incompatible. -/
theorem exists_minOverlap_pos_not_completelyIncompatible_finFour :
    let H := EuclideanSpace ℂ (Fin 4)
    let a : OrthonormalBasis (Fin 4) ℂ H := EuclideanSpace.basisFun (Fin 4) ℂ
    let b : OrthonormalBasis (Fin 4) ℂ H := Matrix.dftBasis 4
    0 < minOverlap a b ∧ ¬ CompletelyIncompatible a b := by
  intro H a b
  have hU : a.transitionMatrix b = dftMatrix 4 := by
    ext i j; rw [OrthonormalBasis.transitionMatrix_apply, EuclideanSpace.basisFun_inner,
      Matrix.dftBasis_apply]; rfl
  obtain ⟨_, hentry, hnot⟩ := Matrix.dftMatrix_finFour_unitary_entry_ne_zero_not_allMinorsNeZero
  exact ⟨(minOverlap_pos_iff _ _).mpr fun i j ↦ by
      rw [← OrthonormalBasis.transitionMatrix_apply, hU]; exact hentry i j,
    by rwa [completelyIncompatible_iff, hU]⟩

/-- In any dimension `d`, the set of unitary matrices `U` whose column basis `unitaryBasis U` is
completely incompatible with `EuclideanSpace.basisFun (Fin d) ℂ` is open, dense, and has
`TauCeti.haarProb` measure `1`. -/
theorem isOpen_dense_haarProb_one_completelyIncompatible (d : ℕ) :
    let H := EuclideanSpace ℂ (Fin d)
    let a : OrthonormalBasis (Fin d) ℂ H := EuclideanSpace.basisFun (Fin d) ℂ
    IsOpen {U : Matrix.unitaryGroup (Fin d) ℂ | CompletelyIncompatible a (unitaryBasis U)} ∧
      Dense {U : Matrix.unitaryGroup (Fin d) ℂ | CompletelyIncompatible a (unitaryBasis U)} ∧
      TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)
        {U : Matrix.unitaryGroup (Fin d) ℂ | CompletelyIncompatible a (unitaryBasis U)} = 1 := by
  intro H a
  have hset : {U : Matrix.unitaryGroup (Fin d) ℂ | CompletelyIncompatible a (unitaryBasis U)} =
      {U : Matrix.unitaryGroup (Fin d) ℂ | U.1.AllMinorsNeZero} := by
    ext U; dsimp only [a]; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, completelyIncompatible_iff,
      transitionMatrix_basisFun_unitaryBasis]
  rw [hset]; exact Matrix.isOpen_dense_haarProb_one_allMinorsNeZero d

/-- For dimension `2 ≤ d` and two bases with transition matrix `Matrix.dftMatrix d`, complete
incompatibility holds if and only if `d` is prime. -/
theorem completelyIncompatible_dft_iff_prime
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    {a b : OrthonormalBasis ι ℂ H} {d : ℕ} (hd : 2 ≤ d) (e : ι ≃ Fin d)
    (hU : Matrix.of (fun i j : Fin d ↦ ⟪a (e.symm i), b (e.symm j)⟫_ℂ) = dftMatrix d) :
    CompletelyIncompatible a b ↔ d.Prime := by
  have hsub1 : (a.transitionMatrix b).submatrix e.symm e.symm = dftMatrix d := by
    ext i j; simpa [OrthonormalBasis.transitionMatrix_apply] using congrFun (congrFun hU i) j
  have hsub2 : (dftMatrix d).submatrix e e = a.transitionMatrix b := by
    ext i j; rw [Matrix.submatrix_apply, ← hsub1, Matrix.submatrix_apply]
    simp [OrthonormalBasis.transitionMatrix_apply]
  have heq : (a.transitionMatrix b).AllMinorsNeZero ↔ (dftMatrix d).AllMinorsNeZero :=
    ⟨fun h ↦ hsub1 ▸ h.submatrix e.symm.toEmbedding e.symm.toEmbedding,
     fun h ↦ hsub2 ▸ h.submatrix e.toEmbedding e.toEmbedding⟩
  rw [completelyIncompatible_iff, heq, Matrix.allMinorsNeZero_dftMatrix_iff hd]

/-- Specialization of `completelyIncompatible_dft_iff_prime` to `ι = Fin d`. -/
theorem completelyIncompatible_dft_fin_iff_prime
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 2 ≤ d)
    {a b : OrthonormalBasis (Fin d) ℂ H} (hU : a.transitionMatrix b = dftMatrix d) :
    CompletelyIncompatible a b ↔ d.Prime :=
  completelyIncompatible_dft_iff_prime hd (Equiv.refl (Fin d))
    (by simpa [OrthonormalBasis.transitionMatrix_def])

end CharacterizationAndGenericity

end CompleteIncompatibility

end Papers.arxiv_2407_04558
