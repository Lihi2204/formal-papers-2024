module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2412_08354.Defs
public import Papers.arxiv_2412_08354.NewtonPolyhedron

import Papers.arxiv_2412_08354.ConsecutivePhase
import Papers.arxiv_2412_08354.FaceComputation
import Papers.arxiv_2412_08354.FaceRecurrence
import Papers.arxiv_2412_08354.SingularityBounds
import Papers.arxiv_2412_08354.StationaryPhase

/-!
# Important Lemma for Thom--Sebastiani Simplicial Cones (Section 4.2)

This module proves Lemma `important-lemma` (Section 4.2 of Quy Thuong Lê and Hoang Long Nguyen,
*The Igusa local zeta function of certain Thom-Sebastiani type functions*, `arXiv:2412.08354`)
under standard Lean axioms:

1. `facetNormalsOf`: finite set of primitive facet normals containing a face `τ`.
2. `poleFactorProd_ratPoly_sum`: finite-sum common-denominator combination for `poleFactor`.
3. `important_lemma_zero_left` / `important_lemma_zero_right`: degenerate cases `u = 0` / `v = 0`
   on `f ⊕ g` (without requiring `m_f(a_i) > 0` or `m_g(b_j) > 0`).
4. `important_lemma`: for Newton non-critical `f, g`, proper faces `τ, γ`, and `ℝ`-linearly
   independent subsets `a, b` of facet normals containing `τ, γ`, `Z_{Δ₁ × Δ₂}(f ⊕ g; s)` equals
   `P(q^{-s}) / ((1 - q^{-1-s}) ∏_{i,j} (1 - q^{c_{a_i,b_j}(s)}))` for some `P : ℚ[X]`.

## Main declarations

* `Papers.arxiv_2412_08354.facetNormalsOf`, `facetNormalsOf_def`, `mem_facetNormalsOf_iff`
* `Papers.arxiv_2412_08354.poleFactorProd_ratPoly_sum`
* `Papers.arxiv_2412_08354.important_lemma_zero_left`, `important_lemma_zero_right`
* `Papers.arxiv_2412_08354.important_lemma`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 4.2 (L684--859): `important_lemma` (Lemma `important-lemma`).
-/

public section

open Filter MeasureTheory Set ValuativeRel
open scoped Polynomial

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Facet Normals, Face Intersections, and Uniform Cone Partitions -/

section FacetAndConeHelpers

/-- The finite set of primitive facet normals of `Γ_f` whose facets contain `τ`. -/
noncomputable def facetNormalsOf {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) : Finset (ι → ℕ) :=
  let _ := Classical.propDecidable
  (facetNormalSet_finite f).toFinset.filter
    (fun a ↦ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ)))

/-- Defining formula for `facetNormalsOf`. -/
theorem facetNormalsOf_def {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    facetNormalsOf f τ =
      let _ := Classical.propDecidable
      (facetNormalSet_finite f).toFinset.filter
        (fun a ↦ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))) := by rfl

/-- Membership characterization for `facetNormalsOf`. -/
@[simp]
theorem mem_facetNormalsOf_iff {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {τ : Set (ι → ℝ)} {a : ι → ℕ} :
    a ∈ facetNormalsOf f τ ↔
      a ∈ facetNormalSet f ∧ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ)) := by
  classical
  simp [facetNormalsOf_def, (facetNormalSet_finite f).mem_toFinset]

private lemma facetNormalsOf_eq_of_support_eq {ι R S : Type*} [Fintype ι]
    [CommSemiring R] [CommSemiring S] {f : MvPolynomial ι R} {g : MvPolynomial ι S}
    (h : f.support = g.support) (τ : Set (ι → ℝ)) :
    facetNormalsOf f τ = facetNormalsOf g τ := by
  ext a
  simp only [mem_facetNormalsOf_iff, facetNormalSet_eq_of_support_eq h,
    firstMeetLocus_eq_of_support_eq h]

private lemma facetNormalsOf_mono {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) {τ τ' : Set (ι → ℝ)} (h : τ ⊆ τ') :
    facetNormalsOf f τ' ⊆ facetNormalsOf f τ := fun _ ha ↦ by
  rw [mem_facetNormalsOf_iff] at ha ⊢
  exact ⟨ha.1, h.trans ha.2⟩

private lemma card_facetNormalsOf_lt_of_ssubset {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ τ' : Set (ι → ℝ)}
    (hτ : IsProperFace f τ) (hτ' : IsProperFace f τ') (hsub : τ ⊆ τ') (hne : τ ≠ τ') :
    (facetNormalsOf f τ').card < (facetNormalsOf f τ).card := by
  have hfin_sub : facetNormalsOf f τ' ⊆ facetNormalsOf f τ := facetNormalsOf_mono f hsub
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfin_sub, fun heq ↦ hne ?_⟩)
  rw [isProperFace_eq_inter_facets hf hτ, isProperFace_eq_inter_facets hf hτ']
  have hset_eq : {a ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))} =
      {a ∈ facetNormalSet f | τ' ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))} := by
    ext a
    simp only [Set.mem_ofPred_eq, ← mem_facetNormalsOf_iff, heq]
  rw [hset_eq]

private lemma support_monomialScale_eq {ι R : Type*} [Finite ι] [CommRing R] [IsDomain R]
    {π : R} (hπ : π ≠ 0) (k : ι → ℕ) (f : MvPolynomial ι R) :
    (monomialScale π k f).support = f.support := by
  let _ := Fintype.ofFinite ι
  ext ω
  simp only [MvPolynomial.mem_support_iff, coeff_monomialScale, ne_eq, mul_eq_zero,
    pow_ne_zero _ hπ, false_or]

private lemma firstMeetLocus_iInter_nat {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {u : ℕ} (hu : 0 < u) (a : Fin u → ι → ℕ)
    (ha_ne : ∀ i, a i ≠ 0)
    (hne : (⋂ i : Fin u, firstMeetLocus f (fun r ↦ (a i r : ℝ))).Nonempty) :
    IsProperFace f (⋂ i : Fin u, firstMeetLocus f (fun r ↦ (a i r : ℝ))) ∧
      ∀ k : Fin u → ℕ,
        (fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ)) ∈
            closedFaceCone f (⋂ i : Fin u, firstMeetLocus f (fun r ↦ (a i r : ℝ))) ∧
          supportMinNat f (fun r ↦ ∑ i, k i * a i r) = ∑ i, k i * supportMinNat f (a i) := by
  let τ' : Set (ι → ℝ) := ⋂ i : Fin u, firstMeetLocus f (fun r ↦ (a i r : ℝ))
  have hcomb : ∀ k : Fin u → ℕ,
      (fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ)) ∈ closedFaceCone f τ' ∧
        supportMinNat f (fun r ↦ ∑ i, k i * a i r) = ∑ i, k i * supportMinNat f (a i) ∧
        ((∀ i, 0 < k i) → τ' = firstMeetLocus f (fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ))) := by
    intro k
    let w : ι → ℕ := fun r ↦ ∑ i, k i * a i r
    let wR : ι → ℝ := fun r ↦ (w r : ℝ)
    have hwR_nn : wR ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _
    have hwR_eq : wR = ∑ i : Fin u, (k i : ℝ) • (fun r ↦ (a i r : ℝ)) := funext fun r ↦ by
      simp only [wR, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
    rcases hne with ⟨x₀, hx₀⟩
    have hx₀i : ∀ i : Fin u, x₀ ∈ firstMeetLocus f (fun r ↦ (a i r : ℝ)) :=
      Set.mem_iInter.mp hx₀
    have hx₀Γ : x₀ ∈ newtonPolyhedron f := (mem_firstMeetLocus_iff.mp (hx₀i ⟨0, hu⟩)).1
    have hmin_w :
        supportMin f wR = ∑ i : Fin u, (k i : ℝ) * supportMin f (fun r ↦ (a i r : ℝ)) := by
      refine le_antisymm ?_ ?_
      · refine (supportMin_le_dotProduct hwR_nn hx₀Γ).trans_eq ?_
        rw [hwR_eq, sum_dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_dotProduct, smul_eq_mul, (mem_firstMeetLocus_iff.mp (hx₀i i)).2]
      · obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg hf hwR_nn
        rw [mem_firstMeetLocus_iff] at hy
        rw [← hy.2, hwR_eq, sum_dotProduct]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (supportMin_le_dotProduct (mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _) hy.1)
          (Nat.cast_nonneg _)
    have hτ'_sub : τ' ⊆ firstMeetLocus f wR := fun x hx ↦ by
      have hxi : ∀ i : Fin u, x ∈ firstMeetLocus f (fun r ↦ (a i r : ℝ)) := Set.mem_iInter.mp hx
      refine mem_firstMeetLocus_iff.mpr ⟨(mem_firstMeetLocus_iff.mp (hxi ⟨0, hu⟩)).1, ?_⟩
      calc
        wR ⬝ᵥ x = (∑ i : Fin u, (k i : ℝ) • (fun r ↦ (a i r : ℝ))) ⬝ᵥ x := by rw [hwR_eq]
        _ = ∑ i : Fin u, (k i : ℝ) * (fun r ↦ (a i r : ℝ)) ⬝ᵥ x := by
          rw [sum_dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul]
        _ = ∑ i : Fin u, (k i : ℝ) * supportMin f (fun r ↦ (a i r : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(mem_firstMeetLocus_iff.mp (hxi i)).2]
        _ = supportMin f wR := hmin_w.symm
    have hm_nat : supportMinNat f w = ∑ i, k i * supportMinNat f (a i) := by
      apply Nat.cast_injective (R := ℝ)
      rw [← supportMin_nat_eq hf w, hmin_w, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, supportMin_nat_eq hf (a i)]
    refine ⟨mem_closedFaceCone_iff.mpr ⟨hwR_nn, hτ'_sub⟩, hm_nat, fun hk_pos ↦ ?_⟩
    refine Set.Subset.antisymm hτ'_sub fun x hx ↦ ?_
    rw [mem_firstMeetLocus_iff] at hx
    rw [Set.mem_iInter]
    intro i
    refine mem_firstMeetLocus_iff.mpr ⟨hx.1, ?_⟩
    have hzero : ∑ j : Fin u, (k j : ℝ) *
        (dotProduct (fun r ↦ (a j r : ℝ)) x - supportMin f (fun r ↦ (a j r : ℝ))) = 0 := by
      have h1 : ∑ j : Fin u, (k j : ℝ) * dotProduct (fun r ↦ (a j r : ℝ)) x = supportMin f wR := by
        rw [← show dotProduct wR x = supportMin f wR from hx.2, hwR_eq, sum_dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_dotProduct, smul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, hmin_w, sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin u)),
        0 ≤ (k j : ℝ) *
          (dotProduct (fun r ↦ (a j r : ℝ)) x - supportMin f (fun r ↦ (a j r : ℝ))) := fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr
          (supportMin_le_dotProduct (mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _) hx.1))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i (Finset.mem_univ i)
    have hki_pos : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (hk_pos i)
    linarith [(mul_eq_zero.mp hterm).resolve_left hki_pos.ne']
  obtain ⟨hsum_cc, _, hτ'_eq⟩ := hcomb (fun _ ↦ 1)
  have hsum_ne : (fun r ↦ ((∑ i : Fin u, 1 * a i r : ℕ) : ℝ)) ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (ha_ne ⟨0, hu⟩)
    intro h0
    have h0r := congrFun h0 r₀
    have hpos : 0 < ∑ i : Fin u, 1 * a i r₀ :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨⟨0, hu⟩, Finset.mem_univ _, by simpa using Nat.pos_of_ne_zero hr₀⟩
    have hzero : ∑ i : Fin u, 1 * a i r₀ = 0 := Nat.cast_eq_zero.mp h0r
    omega
  have hprop : IsProperFace f τ' := (isProperFace_iff_exists_firstMeetLocus hf).mpr
    ⟨_, (mem_closedFaceCone_iff.mp hsum_cc).1, hsum_ne,
      hτ'_eq (fun _ ↦ zero_lt_one)⟩
  exact ⟨hprop, fun k ↦ ⟨(hcomb k).1, (hcomb k).2.1⟩⟩

private lemma natCone_comp_equiv {ι α β : Type*} [Fintype α] [Fintype β]
    (a : β → ι → ℕ) (e : α ≃ β) : natCone (a ∘ e) = natCone a := by
  ext x
  simp only [mem_natCone_iff, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k ∘ e.symm, funext fun r ↦ ?_⟩
    congr 1
    calc
      ∑ i, k i * a (e i) r = ∑ i, k (e.symm (e i)) * a (e i) r :=
        Finset.sum_congr rfl fun i _ ↦ by rw [e.symm_apply_apply]
      _ = ∑ j, (k ∘ e.symm) j * a j r :=
        Equiv.sum_comp e (fun j ↦ (k ∘ e.symm) j * a j r)
  · rintro ⟨k, rfl⟩
    refine ⟨k ∘ e, funext fun r ↦ ?_⟩
    congr 1
    exact (Equiv.sum_comp e (fun i ↦ k i * a i r)).symm

private noncomputable def compEquiv {u : ℕ} (I : Finset (Fin u)) :
    Fin (Finset.univ \ I).card ≃ ↥(Finset.univ \ I) :=
  (Finset.univ \ I).equivFin.symm

private noncomputable def subGens {ι : Type*} {u : ℕ} (a : Fin u → ι → ℕ)
    (I : Finset (Fin u)) : Fin (Finset.univ \ I).card → ι → ℕ :=
  fun l r ↦ a ((compEquiv I l).1) r

private def shiftVec {ι : Type*} {u : ℕ} (a : Fin u → ι → ℕ) (M : ℕ)
    (I : Finset (Fin u)) (rI : I → Fin M) : ι → ℕ :=
  fun r ↦ ∑ i : Fin u, (if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ) else M) * a i r

private noncomputable def subCone {ι : Type*} {u : ℕ} (a : Fin u → ι → ℕ) (M : ℕ)
    (I : Finset (Fin u)) (rI : I → Fin M) : Set (ι → ℝ) :=
  (fun y ↦ (fun r ↦ (shiftVec a M I rI r : ℝ)) + y) '' natCone (subGens a I)

private lemma mem_subCone_iff {ι : Type*} {u : ℕ} (a : Fin u → ι → ℕ) (M : ℕ)
    (I : Finset (Fin u)) (rI : I → Fin M) (x : ι → ℝ) :
    x ∈ subCone a M I rI ↔
      ∃ k : Fin u → ℕ,
        (∀ i (hi : i ∈ I), k i = (rI ⟨i, hi⟩ : ℕ)) ∧ (∀ i, i ∉ I → M ≤ k i) ∧
        x = fun r ↦ ((∑ i : Fin u, k i * a i r : ℕ) : ℝ) := by
  classical
  have hsum_split : ∀ (f : Fin u → ℕ),
      ∑ i : Fin u, f i =
        (∑ i ∈ I, f i) + ∑ l : Fin (Finset.univ \ I).card, f ((compEquiv I l).1) := by
    intro f
    have hpart := (Finset.sum_sdiff (Finset.subset_univ I) (f := f)).symm
    have hsdiff : ∑ i ∈ Finset.univ \ I, f i =
        ∑ l : Fin (Finset.univ \ I).card, f ((compEquiv I l).1) := by
      rw [← Finset.sum_coe_sort (Finset.univ \ I) f]
      exact (Equiv.sum_comp (compEquiv I) (fun x : ↥(Finset.univ \ I) ↦ f x.1)).symm
    rw [add_comm, hsdiff] at hpart
    exact hpart
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_natCone_iff] at hy
    rcases hy with ⟨k', rfl⟩
    let k : Fin u → ℕ := fun i ↦
      if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ)
      else M + k' ((compEquiv I).symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    refine ⟨k, fun i hi ↦ by simp [k, hi], fun i hi ↦ by simp [k, hi], funext fun r ↦ ?_⟩
    simp only [Pi.add_apply, shiftVec, subGens]
    rw [← Nat.cast_add]
    congr 1
    rw [hsum_split (fun i ↦ (if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ) else M) * a i r),
      hsum_split (fun i ↦ k i * a i r)]
    have hI : ∑ i ∈ I, (if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ) else M) * a i r =
        ∑ i ∈ I, k i * a i r := Finset.sum_congr rfl fun i hi ↦ by simp [k, hi]
    have hS : (∑ l : Fin (Finset.univ \ I).card,
          (if hi : (compEquiv I l).1 ∈ I then (rI ⟨_, hi⟩ : ℕ) else M) *
            a (compEquiv I l).1 r) +
          ∑ l : Fin (Finset.univ \ I).card, k' l * a (compEquiv I l).1 r =
        ∑ l : Fin (Finset.univ \ I).card, k (compEquiv I l).1 * a (compEquiv I l).1 r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl : (compEquiv I l).1 ∉ I := (Finset.mem_sdiff.mp (compEquiv I l).2).2
      simp only [k, hl, ↓reduceDIte]
      have hidx : (compEquiv I).symm ⟨(compEquiv I l).1, (compEquiv I l).2⟩ = l := by
        simp
      rw [hidx, add_mul]
    rw [hI, ← hS]
    ring
  · rintro ⟨k, hkI, hkM, rfl⟩
    let k' : Fin (Finset.univ \ I).card → ℕ := fun l ↦ k (compEquiv I l).1 - M
    refine ⟨fun r ↦ ((∑ l, k' l * subGens a I l r : ℕ) : ℝ), mem_natCone_iff.mpr ⟨k', rfl⟩,
      funext fun r ↦ ?_⟩
    simp only [Pi.add_apply, shiftVec, subGens, ← Nat.cast_add]
    congr 1
    rw [hsum_split (fun i ↦ (if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ) else M) * a i r),
      hsum_split (fun i ↦ k i * a i r)]
    have hI : ∑ i ∈ I, (if hi : i ∈ I then (rI ⟨i, hi⟩ : ℕ) else M) * a i r =
        ∑ i ∈ I, k i * a i r :=
      Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceDIte, hkI i hi]
    have hS : (∑ l : Fin (Finset.univ \ I).card,
          (if hi : (compEquiv I l).1 ∈ I then (rI ⟨_, hi⟩ : ℕ) else M) *
            a (compEquiv I l).1 r) +
          ∑ l : Fin (Finset.univ \ I).card, k' l * a (compEquiv I l).1 r =
        ∑ l : Fin (Finset.univ \ I).card, k (compEquiv I l).1 * a (compEquiv I l).1 r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl : (compEquiv I l).1 ∉ I := (Finset.mem_sdiff.mp (compEquiv I l).2).2
      simp only [k', hl, ↓reduceDIte, ← add_mul]
      rw [Nat.add_sub_cancel' (hkM _ hl)]
    rw [hI, ← hS]
    ring

private lemma natCone_eq_biUnion_subCone {ι : Type*} {u M : ℕ} (a : Fin u → ι → ℕ) :
    natCone a =
      ⋃ p ∈ (Finset.univ : Finset (Σ I : Finset (Fin u), I → Fin M)), subCone a M p.1 p.2 := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_natCone_iff]
  constructor
  · rintro ⟨k, rfl⟩
    let I : Finset (Fin u) := Finset.univ.filter fun i ↦ k i < M
    let rI : I → Fin M := fun i ↦ ⟨k i.1, (Finset.mem_filter.mp i.2).2⟩
    refine ⟨⟨I, rI⟩, (mem_subCone_iff a M I rI _).mpr ⟨k, fun _ _ ↦ rfl, fun i hi ↦ ?_, rfl⟩⟩
    exact not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  · rintro ⟨p, hp⟩
    obtain ⟨k, _, _, rfl⟩ := (mem_subCone_iff a M p.1 p.2 x).mp hp
    exact ⟨k, rfl⟩

private lemma pairwiseDisjoint_subCone {ι : Type*} {u M : ℕ} (a : Fin u → ι → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ))) :
    ((Finset.univ : Finset (Σ I : Finset (Fin u), I → Fin M)) :
        Set (Σ I : Finset (Fin u), I → Fin M)).PairwiseDisjoint
      (fun p ↦ subCone a M p.1 p.2) := by
  intro p₁ _ p₂ _ hne
  change Disjoint (subCone a M p₁.1 p₁.2) (subCone a M p₂.1 p₂.2)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨k₁, hk₁I, hk₁M, rfl⟩ := (mem_subCone_iff a M p₁.1 p₁.2 x).mp hx₁
  obtain ⟨k₂, hk₂I, hk₂M, hk₂⟩ := (mem_subCone_iff a M p₂.1 p₂.2 _).mp hx₂
  have hk_eq : k₁ = k₂ := natCone_rep_inj ha_li hk₂
  have hI_eq : p₁.1 = p₂.1 := by
    ext i
    constructor
    · intro hi₁
      by_contra hi₂
      have h1 : k₁ i < M := by rw [hk₁I i hi₁]; exact (p₁.2 ⟨i, hi₁⟩).isLt
      have h2 : M ≤ k₁ i := hk_eq ▸ hk₂M i hi₂
      omega
    · intro hi₂
      by_contra hi₁
      have h1 : M ≤ k₁ i := hk₁M i hi₁
      have h2 : k₁ i < M := by rw [hk_eq, hk₂I i hi₂]; exact (p₂.2 ⟨i, hi₂⟩).isLt
      omega
  refine hne ?_
  cases p₁ with | mk I₁ rI₁ =>
  cases p₂ with | mk I₂ rI₂ =>
  dsimp only at hI_eq
  subst hI_eq
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨i, hi⟩ ↦ Fin.ext ?_))
  have h1 := hk₁I i hi
  have h2 := hk₂I i hi
  rw [← h1, ← h2, hk_eq]

/-- Combines a finite sum of rational expressions with denominators `(1 - q^{-1-s})` times
subsets of `poleFactor`s into a single rational expression over a common superset `U`. -/
theorem poleFactorProd_ratPoly_sum {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (vec : α → (ι → ℕ) × (κ → ℕ))
    (t : Finset β) (S : β → Finset α) (U : Finset α) (hSU : ∀ b ∈ t, S b ⊆ U)
    (Z : β → ℂ → ℂ)
    (hZ : ∀ b ∈ t, ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      Z b s = Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
        ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
          ∏ p ∈ S b, poleFactor K f g (vec p).1 (vec p).2 s)) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      (∑ b ∈ t, Z b s) =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ U, poleFactor K f g (vec p).1 (vec p).2 s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, fun s _ ↦ ?_⟩
    simp
  | insert b t' hb ih =>
    obtain ⟨P₁, hP₁⟩ := hZ b (Finset.mem_insert_self b t')
    obtain ⟨P₂, hP₂⟩ := ih (fun c hc ↦ hSU c (Finset.mem_insert_of_mem hc))
      (fun c hc ↦ hZ c (Finset.mem_insert_of_mem hc))
    obtain ⟨P, hP⟩ := poleFactorProd_ratPoly_add f g vec (hSU b (Finset.mem_insert_self b t'))
      (Finset.Subset.refl U) P₁ P₂
    refine ⟨P, fun s hs ↦ ?_⟩
    rw [Finset.sum_insert hb, hP₁ s hs, hP₂ s hs, hP s hs]

private lemma thomSebastiani_add {R : Type*} [CommRing R] {ι κ : Type*}
    (f₁ f₂ : MvPolynomial ι R) (g₁ g₂ : MvPolynomial κ R) :
    thomSebastiani (f₁ + f₂) (g₁ + g₂) = thomSebastiani f₁ g₁ + thomSebastiani f₂ g₂ := by
  simp only [thomSebastiani_def, map_add]
  abel

private lemma thomSebastiani_C_mul {R : Type*} [CommRing R] {ι κ : Type*}
    (c : R) (f : MvPolynomial ι R) (g : MvPolynomial κ R) :
    thomSebastiani (MvPolynomial.C c * f) (MvPolynomial.C c * g) =
      MvPolynomial.C c * thomSebastiani f g := by
  simp only [thomSebastiani_def, map_mul, MvPolynomial.rename_C, mul_add]

private lemma cpow_neg_natCast_eq_aeval {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ν : ℕ) (s : ℂ) :
    (Nat.card 𝓀[K] : ℂ) ^ (-(ν : ℂ)) =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s))
        (Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ ν)) := by
  simpa using cpow_neg_mul_sub_natCast (K := K) 0 ν s

end FacetAndConeHelpers

/-! ### Part 2: Degenerate Cases `u = 0` and `v = 0` -/

section ZeroCases

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma important_lemma_zero_left_aux [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ∀ (v : ℕ) {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]},
      IsNewtonNonCritical K f → IsNewtonNonCritical K g →
      ∀ {γ : Set (κ → ℝ)}, IsProperFace g γ →
      ∀ (b : Fin v → κ → ℕ),
        (∀ j, b j ∈ facetNormalsOf g γ) →
        LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)) →
        ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
              (thomSebastiani f g) s =
            Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
              (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro f g hf hg γ hγ b hb_mem hb_li
    cases v with
    | zero =>
      rw [natCone_isEmpty b]
      exact igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div f g
        (Or.inl fun P hP ↦ not_isCriticalPoint_on_units hf hP)
    | succ v' =>
      classical
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
      have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
      have h0_nn : ({(0 : ι → ℝ)} : Set (ι → ℝ)) ⊆ nonnegOrthant ι := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
      have hb_ne : ∀ j : Fin (v' + 1), b j ≠ 0 := fun j h0 ↦
        hb_li.ne_zero j (funext fun t ↦ by simp [h0])
      let γ' : Set (κ → ℝ) := ⋂ j : Fin (v' + 1), firstMeetLocus g (fun t ↦ (b j t : ℝ))
      have hγ_sub_γ' : γ ⊆ γ' := Set.subset_iInter fun j ↦ (mem_facetNormalsOf_iff.mp (hb_mem j)).2
      have hγ'_ne : γ'.Nonempty := ((isProperFace_def g γ).mp hγ).1.mono hγ_sub_γ'
      obtain ⟨hγ'_prop, hcomb⟩ := firstMeetLocus_iInter_nat hg0 (Nat.succ_pos v') b hb_ne hγ'_ne
      let Dbar_f : Set (ι → 𝓀[K]) := {Pbar | ∀ i, Pbar i ≠ 0}
      have hlt_top : supCritIndex f (preimageResidueInt K Dbar_f) < ⊤ :=
        supCritIndex_lt_top (isCompact_preimageResidueInt Dbar_f) f
          fun P hP ↦ not_isCriticalPoint_on_units hf hP
      obtain ⟨C_f, hC_f⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
      let M : ℕ := 2 * C_f + 2
      have hM_gt : 2 * supCritIndex f (preimageResidueInt K Dbar_f) + 1 < (M : ℕ∞) := by
        rw [← hC_f]
        exact_mod_cast (by omega : 2 * C_f + 1 < M)
      let Pidx := Finset.univ (α := Σ J : Finset (Fin (v' + 1)), J → Fin M)
      have hpart :
          prodRegion {(0 : ι → ℝ)} (natCone b) =
            ⋃ p ∈ Pidx, prodRegion {(0 : ι → ℝ)} (subCone b M p.1 p.2) := by
        rw [natCone_eq_biUnion_subCone b, prodRegion_iUnion_right]
      have hdisj :
          (Pidx : Set (Σ J : Finset (Fin (v' + 1)), J → Fin M)).PairwiseDisjoint
            (fun p ↦ prodRegion {(0 : ι → ℝ)} (subCone b M p.1 p.2)) :=
        fun p₁ hp₁ p₂ hp₂ hne ↦
          disjoint_prodRegion_right {(0 : ι → ℝ)} (pairwiseDisjoint_subCone b hb_li hp₁ hp₂ hne)
      have hpiece : ∀ p : (Σ J : Finset (Fin (v' + 1)), J → Fin M),
          ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (subCone b M p.1 p.2))
                (thomSebastiani f g) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
                (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
        intro ⟨J, tJ⟩
        by_cases hJ : J = ∅
        · subst hJ
          let e0 : Fin (Finset.univ \ (∅ : Finset (Fin (v' + 1)))).card ≃ Fin (v' + 1) :=
            (compEquiv (∅ : Finset (Fin (v' + 1)))).trans
              { toFun := fun x ↦ x.1
                invFun := fun j ↦
                  ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_empty j⟩⟩
                left_inv := fun ⟨_, _⟩ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have hsubGens_eq : subGens b (∅ : Finset (Fin (v' + 1))) = b ∘ e0 := by
            funext l t
            rfl
          have hnat_eq : natCone (subGens b (∅ : Finset (Fin (v' + 1)))) = natCone b := by
            rw [hsubGens_eq, natCone_comp_equiv]
          have htail_eq : ∀ {s : ℂ}, 0 < s.re →
              igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (subCone b M ∅ tJ))
                  (thomSebastiani f g) s =
                igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (subCone b M ∅ tJ))
                  (thomSebastiani f (facePoly g γ')) s := by
            intro s hs
            rw [igusaZetaRegion_eq_tsum hπ _ _ hs, igusaZetaRegion_eq_tsum hπ _ _ hs]
            refine tsum_congr fun z ↦ ?_
            congr 1
            have hz0 : z.1 ∘ Sum.inl = 0 := funext fun i ↦ by
              have h_eq : ((z.1 (Sum.inl i) : ℕ) : ℝ) = (0 : ℝ) := by
                simpa using congrFun (Set.mem_singleton_iff.mp (mem_prodRegion_iff.mp z.2).1) i
              exact Nat.cast_eq_zero.mp h_eq
            obtain ⟨c, _, hcM, hc_eq⟩ :=
              (mem_subCone_iff b M ∅ tJ _).mp (mem_prodRegion_iff.mp z.2).2
            have hzr : z.1 ∘ Sum.inr = fun t ↦ ∑ j, c j * b j t := funext fun t ↦
              Nat.cast_injective (congrFun hc_eq t)
            have hz_elim : z.1 = Sum.elim (0 : ι → ℕ) (z.1 ∘ Sum.inr) := funext fun u ↦ by
              cases u with | inl i => exact congrFun hz0 i | inr t => rfl
            obtain ⟨h, hms⟩ :=
              monomialScale_eq_facePoly_add_pow π hg0 b rfl fun j ↦ hcM j (Finset.notMem_empty j)
            have hms' : monomialScale π (z.1 ∘ Sum.inr) g =
                MvPolynomial.C (π ^ ∑ j, c j * supportMinNat g (b j)) *
                  (facePoly g γ' + MvPolynomial.C (π ^ M) * h) := by
              rw [← hzr] at hms
              exact hms
            have hms_face : monomialScale π (z.1 ∘ Sum.inr) (facePoly g γ') =
                MvPolynomial.C (π ^ ∑ j, c j * supportMinNat g (b j)) * facePoly g γ' := by
              have h0 := monomialScale_facePoly_eq_C_mul π hg0 (hcomb c).1
              rw [(hcomb c).2, ← hzr] at h0
              exact h0
            let e := ∑ j : Fin (v' + 1), c j * supportMinNat g (b j)
            change igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                (monomialScale π z.1 (thomSebastiani f g)) s =
              igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                (monomialScale π z.1 (thomSebastiani f (facePoly g γ'))) s
            rw [hz_elim, monomialScale_thomSebastiani, monomialScale_thomSebastiani,
              monomialScale_zero_vec, hms', hms_face, mul_add, ← mul_assoc, ← map_mul, ← pow_add,
              thomSebastiani_def, thomSebastiani_def]
            simp only [map_add, map_mul, MvPolynomial.rename_C]
            rw [show MvPolynomial.rename Sum.inl f +
                  (MvPolynomial.C (π ^ e) * MvPolynomial.rename Sum.inr (facePoly g γ') +
                    MvPolynomial.C (π ^ (e + M)) * MvPolynomial.rename Sum.inr h) =
                (MvPolynomial.rename Sum.inl f +
                  MvPolynomial.C (π ^ e) * MvPolynomial.rename Sum.inr (facePoly g γ')) +
                  MvPolynomial.C (π ^ (e + M)) * MvPolynomial.rename Sum.inr h by abel,
              show MvPolynomial.rename Sum.inl f +
                  MvPolynomial.C (π ^ e) * MvPolynomial.rename Sum.inr (facePoly g γ') =
                thomSebastiani f (MvPolynomial.C (π ^ e) * facePoly g γ') by
                  simp [thomSebastiani_def]]
            let gE := MvPolynomial.C (π ^ e) * facePoly g γ'
            have hnc : ∀ P ∈ preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0},
                ¬ IsCriticalPoint (thomSebastiani f gE) P := by
              intro P hP hcrit
              rw [mem_preimageResidueInt_iff] at hP
              rw [show P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) from funext fun u ↦ by
                  cases u <;> rfl, isCriticalPoint_thomSebastiani_iff] at hcrit
              exact not_isCriticalPoint_on_units hf
                (mem_preimageResidueInt_iff.mpr fun i ↦ hP (Sum.inl i)) hcrit.1
            have hsup :
                supCritIndex (thomSebastiani f gE)
                    (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) ≤
                  supCritIndex f (preimageResidueInt K Dbar_f) := by
              have hset :
                  preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0} =
                    {w : ι ⊕ κ → 𝒪[K] |
                      (w ∘ Sum.inl) ∈ preimageResidueInt K Dbar_f ∧
                      (w ∘ Sum.inr) ∈
                        preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0}} := by
                ext w
                simp only [mem_preimageResidueInt_iff, Set.mem_ofPred_eq, Function.comp_apply,
                  Sum.forall, Dbar_f]
              rw [hset]
              exact supCritIndex_thomSebastiani_le_left f gE _ _
            have hβ : 2 * supCritIndex (thomSebastiani f gE)
                (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) + 1 <
                ((e + M : ℕ) : ℕ∞) :=
              (add_le_add (mul_le_mul_right hsup 2) le_rfl).trans_lt
                (hM_gt.trans_le (Nat.cast_le.mpr (Nat.le_add_left M e)))
            exact (igusaZetaSet_eq_of_add_pow_mul_of_no_critical hπ _ (thomSebastiani f gE)
              (MvPolynomial.rename Sum.inr h) hnc hβ hs).symm
          have hsh : (fun t ↦ (shiftVec b M ∅ tJ t : ℝ)) ∈ closedFaceCone g γ' := by
            have hsh_eq : shiftVec b M ∅ tJ = fun t ↦ ∑ j : Fin (v' + 1), M * b j t := by
              funext t
              simp [shiftVec]
            rw [hsh_eq]
            exact (hcomb (fun _ ↦ M)).1
          let E₀ := supportMinNat g (shiftVec b M ∅ tJ)
          have hE₀_ne : π ^ E₀ ≠ 0 := pow_ne_zero E₀ hπ.ne_zero
          let g' := MvPolynomial.C (π ^ E₀) * g
          have hg' : IsNewtonNonCritical K g' := isNewtonNonCritical_C_mul hE₀_ne hg
          have hγ'_face : IsFace g' γ' :=
            (isFace_iff_of_support_eq (support_C_mul_eq hE₀_ne g) γ').mpr
              ((isFace_def g γ').mpr (Or.inl hγ'_prop))
          have hb_sub' : natCone b ⊆ closedFaceCone g' γ' := by
            rw [closedFaceCone_eq_of_support_eq (support_C_mul_eq hE₀_ne g) γ']
            intro x hx
            rw [mem_natCone_iff] at hx
            rcases hx with ⟨c, rfl⟩
            exact (hcomb c).1
          obtain ⟨P₀, hP₀⟩ := faceComputation_zero_left hf hg'
            ((isFace_def f (newtonPolyhedron f)).mpr (Or.inr rfl)) hγ'_face b hb_li hb_sub'
          refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ vecWeight (shiftVec b M ∅ tJ)) * P₀,
            fun s hs ↦ ?_⟩
          have htr := igusaZetaRegion_prodRegion_translate_nat hπ (0 : ι → ℕ) (shiftVec b M ∅ tJ)
            h0_nn (natCone_subset_nonnegOrthant (subGens b ∅)) f (facePoly g γ') hs
          rw [image_add_zero_nat, monomialScale_zero_vec,
            monomialScale_facePoly_eq_C_mul π hg0 hsh, ← facePoly_C_mul,
            show MvPolynomial.C (π ^ E₀) * g = g' from rfl, hnat_eq,
            show vecWeight (0 : ι → ℕ) = 0 by simp [vecWeight_def], zero_add,
            show f = facePoly f (newtonPolyhedron f) from (facePoly_newtonPolyhedron f).symm] at htr
          rw [htail_eq hs, show subCone b M ∅ tJ =
              (fun y ↦ (fun t ↦ (shiftVec b M ∅ tJ t : ℝ)) + y) ''
                natCone (subGens b ∅) from rfl,
            hnat_eq, ← facePoly_newtonPolyhedron f, htr, hP₀ s hs,
            cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
        · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
          have hcard_lt : (Finset.univ \ J).card < v' + 1 := by
            have hlt : (Finset.univ \ J).card < (Finset.univ : Finset (Fin (v' + 1))).card :=
              Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ J) hJne)
            simpa using hlt
          let g' := monomialScale π (shiftVec b M J tJ) g
          have hsupp : g'.support = g.support := support_monomialScale_eq hπ.ne_zero _ g
          have hg' : IsNewtonNonCritical K g' :=
            isNewtonNonCritical_monomialScale hπ.ne_zero _ hg
          have hγ' : IsProperFace g' γ := (isProperFace_iff_of_support_eq hsupp γ).mpr hγ
          have hsub_mem : ∀ l, subGens b J l ∈ facetNormalsOf g' γ := fun l ↦ by
            rw [facetNormalsOf_eq_of_support_eq hsupp γ]
            exact hb_mem _
          have hsub_li : LinearIndependent ℝ (fun l t ↦ (subGens b J l t : ℝ)) :=
            hb_li.comp (fun l ↦ (compEquiv J l).1) fun l₁ l₂ h ↦
              (compEquiv J).injective (Subtype.ext h)
          obtain ⟨P₀, hP₀⟩ := ih (Finset.univ \ J).card hcard_lt hf hg' hγ' (subGens b J)
            hsub_mem hsub_li
          refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ vecWeight (shiftVec b M J tJ)) * P₀,
            fun s hs ↦ ?_⟩
          have htr := igusaZetaRegion_prodRegion_translate_nat hπ (0 : ι → ℕ) (shiftVec b M J tJ)
            h0_nn (natCone_subset_nonnegOrthant (subGens b J)) f g hs
          rw [image_add_zero_nat, monomialScale_zero_vec,
            show vecWeight (0 : ι → ℕ) = 0 by simp [vecWeight_def], zero_add] at htr
          rw [show subCone b M J tJ =
              (fun y ↦ (fun t ↦ (shiftVec b M J tJ t : ℝ)) + y) ''
                natCone (subGens b J) from rfl, htr, hP₀ s hs,
            cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
      choose Q_piece hQ_piece using hpiece
      refine ⟨∑ p ∈ Pidx, Q_piece p, fun s hs ↦ ?_⟩
      rw [hpart, igusaZetaRegion_biUnion_finset Pidx hdisj _ hs]
      simp_rw [hQ_piece _ s hs, ← Finset.sum_div, ← map_sum]

/-- Degenerate `u = 0` case of Lemma `important-lemma`: rationality of
`Z_{{0} × Δ₂}(f ⊕ g; s)` for Newton non-critical `f, g`, a proper face `γ` of `Γ_g`, and
`ℝ`-linearly independent `b` in `facetNormalsOf g γ`. -/
theorem important_lemma_zero_left [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {γ : Set (κ → ℝ)} (hγ : IsProperFace g γ)
    {v : ℕ} (b : Fin v → κ → ℕ)
    (hb_mem : ∀ j, b j ∈ facetNormalsOf g γ)
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ))) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b)) (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) :=
  important_lemma_zero_left_aux v hf hg hγ b hb_mem hb_li

/-- Degenerate `v = 0` case of Lemma `important-lemma`: rationality of
`Z_{Δ₁ × {0}}(f ⊕ g; s)` for Newton non-critical `f, g`, a proper face `τ` of `Γ_f`, and
`ℝ`-linearly independent `a` in `facetNormalsOf f τ`. -/
theorem important_lemma_zero_right [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ)
    {u : ℕ} (a : Fin u → ι → ℕ)
    (ha_mem : ∀ i, a i ∈ facetNormalsOf f τ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ))) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion (natCone a) {(0 : κ → ℝ)}) (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  obtain ⟨P, hP⟩ := important_lemma_zero_left hg hf hτ a ha_mem ha_li
  exact ⟨P, fun s hs ↦ by
    rw [igusaZetaRegion_prodRegion_thomSebastiani_symm]
    exact hP s hs⟩

end ZeroCases

/-! ### Part 3: Full Proof of Lemma `important-lemma` -/

section ImportantLemmaMain

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma important_lemma_aux [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ∀ (A B : ℕ) {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]},
      IsNewtonNonCritical K f → IsNewtonNonCritical K g →
      ∀ {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)}, IsProperFace f τ → IsProperFace g γ →
      ∀ {u v : ℕ} (a : Fin u → ι → ℕ) (b : Fin v → κ → ℕ),
        (facetNormalsOf f τ).card + (facetNormalsOf g γ).card = A →
        u + v = B →
        (∀ i, a i ∈ facetNormalsOf f τ) → (∀ j, b j ∈ facetNormalsOf g γ) →
        LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)) →
        LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)) →
        ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
          igusaZetaRegion K (prodRegion (natCone a) (natCone b)) (thomSebastiani f g) s =
            Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
              ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                ∏ i : Fin u, ∏ j : Fin v, poleFactor K f g (a i) (b j) s) := by
  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih_A =>
    intro B
    induction B using Nat.strong_induction_on with
    | ind B ih_B =>
      intro f g hf hg τ γ hτ hγ u v a b hA hB ha_mem hb_mem ha_li hb_li
      cases u with
      | zero =>
        obtain ⟨P, hP⟩ := important_lemma_zero_left hf hg hγ b hb_mem hb_li
        refine ⟨P, fun s hs ↦ ?_⟩
        rw [natCone_isEmpty a, hP s hs, Fin.prod_univ_zero, mul_one]
      | succ u' =>
        cases v with
        | zero =>
          obtain ⟨P, hP⟩ := important_lemma_zero_right hf hg hτ a ha_mem ha_li
          refine ⟨P, fun s hs ↦ ?_⟩
          rw [natCone_isEmpty b, hP s hs]
          simp only [Fin.prod_univ_zero, Finset.prod_const_one, mul_one]
        | succ v' =>
          classical
          obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
          have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
          have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
          have ha_ne : ∀ i : Fin (u' + 1), a i ≠ 0 := fun i h0 ↦
            ha_li.ne_zero i (funext fun r ↦ by simp [h0])
          have hb_ne : ∀ j : Fin (v' + 1), b j ≠ 0 := fun j h0 ↦
            hb_li.ne_zero j (funext fun t ↦ by simp [h0])
          let τ' : Set (ι → ℝ) := ⋂ i : Fin (u' + 1), firstMeetLocus f (fun r ↦ (a i r : ℝ))
          let γ' : Set (κ → ℝ) := ⋂ j : Fin (v' + 1), firstMeetLocus g (fun t ↦ (b j t : ℝ))
          have hτ_sub : τ ⊆ τ' := Set.subset_iInter fun i ↦ (mem_facetNormalsOf_iff.mp (ha_mem i)).2
          have hγ_sub : γ ⊆ γ' := Set.subset_iInter fun j ↦ (mem_facetNormalsOf_iff.mp (hb_mem j)).2
          have hτ'_ne : τ'.Nonempty := ((isProperFace_def f τ).mp hτ).1.mono hτ_sub
          have hγ'_ne : γ'.Nonempty := ((isProperFace_def g γ).mp hγ).1.mono hγ_sub
          obtain ⟨hτ'_prop, hcomb_f⟩ :=
            firstMeetLocus_iInter_nat hf0 (Nat.succ_pos u') a ha_ne hτ'_ne
          obtain ⟨hγ'_prop, hcomb_g⟩ :=
            firstMeetLocus_iInter_nat hg0 (Nat.succ_pos v') b hb_ne hγ'_ne
          by_cases hface_eq : τ = τ' ∧ γ = γ'
          · obtain ⟨rfl, rfl⟩ := hface_eq
            let Dbar_f : Set (ι → 𝓀[K]) := {Pbar | ∀ i, Pbar i ≠ 0}
            let Dbar_g : Set (κ → 𝓀[K]) := {Qbar | ∀ j, Qbar j ≠ 0}
            have hlt_f : supCritIndex (facePoly f τ') (preimageResidueInt K Dbar_f) < ⊤ :=
              supCritIndex_lt_top (isCompact_preimageResidueInt Dbar_f) (facePoly f τ')
                fun P hP ↦ not_isCriticalPoint_facePoly_on_units hf
                  ((isFace_def f τ').mpr (Or.inl hτ'_prop)) hP
            have hlt_g : supCritIndex (facePoly g γ') (preimageResidueInt K Dbar_g) < ⊤ :=
              supCritIndex_lt_top (isCompact_preimageResidueInt Dbar_g) (facePoly g γ')
                fun Q hQ ↦ not_isCriticalPoint_facePoly_on_units hg
                  ((isFace_def g γ').mpr (Or.inl hγ'_prop)) hQ
            obtain ⟨C_f, hC_f⟩ := ENat.ne_top_iff_exists.mp hlt_f.ne
            obtain ⟨C_g, hC_g⟩ := ENat.ne_top_iff_exists.mp hlt_g.ne
            let M : ℕ := 2 * C_f + 2 * C_g + 2
            have hMf : 2 * supCritIndex (facePoly f τ') (preimageResidueInt K Dbar_f) + 1 <
                (M : ℕ∞) := by
              rw [← hC_f]; exact_mod_cast (by omega : 2 * C_f + 1 < M)
            have hMg : 2 * supCritIndex (facePoly g γ') (preimageResidueInt K Dbar_g) + 1 <
                (M : ℕ∞) := by
              rw [← hC_g]; exact_mod_cast (by omega : 2 * C_g + 1 < M)
            let Idx₁ := Σ I : Finset (Fin (u' + 1)), I → Fin M
            let Idx₂ := Σ J : Finset (Fin (v' + 1)), J → Fin M
            let Pidx : Finset (Idx₁ × Idx₂) := Finset.univ
            have hpart :
                prodRegion (natCone a) (natCone b) =
                  ⋃ p ∈ Pidx, prodRegion (subCone a M p.1.1 p.1.2) (subCone b M p.2.1 p.2.2) := by
              rw [natCone_eq_biUnion_subCone (M := M) a, natCone_eq_biUnion_subCone (M := M) b,
                prodRegion_iUnion_left]
              simp_rw [prodRegion_iUnion_right]
              ext z
              simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Prod.exists, Pidx]
              rfl
            have hdisj :
                (Pidx : Set (Idx₁ × Idx₂)).PairwiseDisjoint
                  (fun p ↦ prodRegion (subCone a M p.1.1 p.1.2) (subCone b M p.2.1 p.2.2)) := by
              intro p₁ _ p₂ _ hne
              change Disjoint
                (prodRegion (subCone a M p₁.1.1 p₁.1.2) (subCone b M p₁.2.1 p₁.2.2))
                (prodRegion (subCone a M p₂.1.1 p₂.1.2) (subCone b M p₂.2.1 p₂.2.2))
              rw [Set.disjoint_left]
              intro z hz₁ hz₂
              rw [mem_prodRegion_iff] at hz₁ hz₂
              by_cases h1 : p₁.1 = p₂.1
              · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
                exact Set.disjoint_left.mp
                  (pairwiseDisjoint_subCone b hb_li (Finset.mem_univ _) (Finset.mem_univ _) h2)
                  hz₁.2 hz₂.2
              · exact Set.disjoint_left.mp
                  (pairwiseDisjoint_subCone a ha_li (Finset.mem_univ _) (Finset.mem_univ _) h1)
                  hz₁.1 hz₂.1
            let vec : Fin (u' + 1) × Fin (v' + 1) → (ι → ℕ) × (κ → ℕ) :=
              fun q ↦ (a q.1, b q.2)
            let S_of : Idx₁ × Idx₂ → Finset (Fin (u' + 1) × Fin (v' + 1)) := fun p ↦
              if p.1.1 = Finset.univ ∨ p.2.1 = Finset.univ then ∅
              else (Finset.univ \ p.1.1) ×ˢ (Finset.univ \ p.2.1)
            have hS_sub : ∀ p ∈ Pidx, S_of p ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
            have hpiece : ∀ p : Idx₁ × Idx₂,
                ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
                  igusaZetaRegion K
                      (prodRegion (subCone a M p.1.1 p.1.2) (subCone b M p.2.1 p.2.2))
                      (thomSebastiani f g) s =
                    Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                      ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                        ∏ q ∈ S_of p, poleFactor K f g (vec q).1 (vec q).2 s) := by
              rintro ⟨⟨I, rI⟩, ⟨J, tJ⟩⟩
              by_cases hIJ_univ : I = Finset.univ ∨ J = Finset.univ
              · have hS_eq : S_of (⟨I, rI⟩, ⟨J, tJ⟩) = ∅ := by simp [S_of, hIJ_univ]
                simp only [hS_eq, Finset.prod_empty, mul_one]
                let f' := monomialScale π (shiftVec a M I rI) f
                let g' := monomialScale π (shiftVec b M J tJ) g
                have hsf : f'.support = f.support := support_monomialScale_eq hπ.ne_zero _ f
                have hsg : g'.support = g.support := support_monomialScale_eq hπ.ne_zero _ g
                have hf' : IsNewtonNonCritical K f' :=
                  isNewtonNonCritical_monomialScale hπ.ne_zero _ hf
                have hg' : IsNewtonNonCritical K g' :=
                  isNewtonNonCritical_monomialScale hπ.ne_zero _ hg
                have htr := fun {s : ℂ} (hs : 0 < s.re) ↦
                  igusaZetaRegion_prodRegion_translate_nat hπ
                    (shiftVec a M I rI) (shiftVec b M J tJ)
                    (natCone_subset_nonnegOrthant (subGens a I))
                    (natCone_subset_nonnegOrthant (subGens b J)) f g hs
                rcases hIJ_univ with rfl | rfl
                · have hI0 : (Finset.univ \ (Finset.univ : Finset (Fin (u' + 1)))).card = 0 := by
                    simp
                  have hcone0 : natCone (subGens a Finset.univ) = {(0 : ι → ℝ)} := by
                    have :
                        IsEmpty (Fin (Finset.univ \ (Finset.univ : Finset (Fin (u' + 1)))).card) :=
                      by rw [hI0]; infer_instance
                    exact natCone_isEmpty _
                  have hγ'_g' : IsProperFace g' γ' :=
                    (isProperFace_iff_of_support_eq hsg γ').mpr hγ'_prop
                  have hsub_mem : ∀ m, subGens b J m ∈ facetNormalsOf g' γ' := fun m ↦ by
                    rw [facetNormalsOf_eq_of_support_eq hsg γ']
                    exact hb_mem _
                  have hsub_li : LinearIndependent ℝ (fun m t ↦ (subGens b J m t : ℝ)) :=
                    hb_li.comp (fun m ↦ (compEquiv J m).1) fun _ _ h ↦
                      (compEquiv J).injective (Subtype.ext h)
                  obtain ⟨P₀, hP₀⟩ := important_lemma_zero_left hf' hg' hγ'_g' (subGens b J)
                    hsub_mem hsub_li
                  refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^
                      (vecWeight (shiftVec a M Finset.univ rI) + vecWeight (shiftVec b M J tJ))) *
                    P₀, fun s hs ↦ ?_⟩
                  rw [show subCone a M Finset.univ rI =
                      (fun y ↦ (fun r ↦ (shiftVec a M Finset.univ rI r : ℝ)) + y) ''
                        natCone (subGens a Finset.univ) from rfl,
                    show subCone b M J tJ =
                      (fun y ↦ (fun t ↦ (shiftVec b M J tJ t : ℝ)) + y) ''
                        natCone (subGens b J) from rfl,
                    htr hs, hcone0, hP₀ s hs,
                    cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
                · have hJ0 : (Finset.univ \ (Finset.univ : Finset (Fin (v' + 1)))).card = 0 := by
                    simp
                  have hcone0 : natCone (subGens b Finset.univ) = {(0 : κ → ℝ)} := by
                    have :
                        IsEmpty (Fin (Finset.univ \ (Finset.univ : Finset (Fin (v' + 1)))).card) :=
                      by rw [hJ0]; infer_instance
                    exact natCone_isEmpty _
                  have hτ'_f' : IsProperFace f' τ' :=
                    (isProperFace_iff_of_support_eq hsf τ').mpr hτ'_prop
                  have hsub_mem : ∀ l, subGens a I l ∈ facetNormalsOf f' τ' := fun l ↦ by
                    rw [facetNormalsOf_eq_of_support_eq hsf τ']
                    exact ha_mem _
                  have hsub_li : LinearIndependent ℝ (fun l r ↦ (subGens a I l r : ℝ)) :=
                    ha_li.comp (fun l ↦ (compEquiv I l).1) fun _ _ h ↦
                      (compEquiv I).injective (Subtype.ext h)
                  obtain ⟨P₀, hP₀⟩ := important_lemma_zero_right hf' hg' hτ'_f' (subGens a I)
                    hsub_mem hsub_li
                  refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^
                      (vecWeight (shiftVec a M I rI) + vecWeight (shiftVec b M Finset.univ tJ))) *
                    P₀, fun s hs ↦ ?_⟩
                  rw [show subCone a M I rI =
                      (fun y ↦ (fun r ↦ (shiftVec a M I rI r : ℝ)) + y) ''
                        natCone (subGens a I) from rfl,
                    show subCone b M Finset.univ tJ =
                      (fun y ↦ (fun t ↦ (shiftVec b M Finset.univ tJ t : ℝ)) + y) ''
                        natCone (subGens b Finset.univ) from rfl,
                    htr hs, hcone0, hP₀ s hs,
                    cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
              · push Not at hIJ_univ
                have hS_eq : S_of (⟨I, rI⟩, ⟨J, tJ⟩) =
                    (Finset.univ \ I) ×ˢ (Finset.univ \ J) := by
                  simp [S_of, hIJ_univ.1, hIJ_univ.2]
                dsimp only
                rw [hS_eq]
                by_cases hIJ_empty : I = ∅ ∧ J = ∅
                · obtain ⟨rfl, rfl⟩ := hIJ_empty
                  let e₁ : Fin (Finset.univ \ (∅ : Finset (Fin (u' + 1)))).card ≃ Fin (u' + 1) :=
                    (compEquiv (∅ : Finset (Fin (u' + 1)))).trans
                      { toFun := fun x ↦ x.1
                        invFun := fun i ↦ ⟨i, Finset.mem_sdiff.mpr
                          ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩
                        left_inv := fun ⟨_, _⟩ ↦ rfl
                        right_inv := fun _ ↦ rfl }
                  let e₂ : Fin (Finset.univ \ (∅ : Finset (Fin (v' + 1)))).card ≃ Fin (v' + 1) :=
                    (compEquiv (∅ : Finset (Fin (v' + 1)))).trans
                      { toFun := fun x ↦ x.1
                        invFun := fun j ↦ ⟨j, Finset.mem_sdiff.mpr
                          ⟨Finset.mem_univ j, Finset.notMem_empty j⟩⟩
                        left_inv := fun ⟨_, _⟩ ↦ rfl
                        right_inv := fun _ ↦ rfl }
                  have hnat₁ : natCone (subGens a ∅) = natCone a := by
                    rw [show subGens a ∅ = a ∘ e₁ from rfl, natCone_comp_equiv]
                  have hnat₂ : natCone (subGens b ∅) = natCone b := by
                    rw [show subGens b ∅ = b ∘ e₂ from rfl, natCone_comp_equiv]
                  have htail_eq : ∀ {s : ℂ}, 0 < s.re →
                      igusaZetaRegion K (prodRegion (subCone a M ∅ rI) (subCone b M ∅ tJ))
                          (thomSebastiani f g) s =
                        igusaZetaRegion K (prodRegion (subCone a M ∅ rI) (subCone b M ∅ tJ))
                          (thomSebastiani (facePoly f τ') (facePoly g γ')) s := by
                    intro s hs
                    rw [igusaZetaRegion_eq_tsum hπ _ _ hs, igusaZetaRegion_eq_tsum hπ _ _ hs]
                    refine tsum_congr fun z ↦ ?_
                    congr 1
                    obtain ⟨c₁, _, hc₁M, hc₁_eq⟩ :=
                      (mem_subCone_iff a M ∅ rI _).mp (mem_prodRegion_iff.mp z.2).1
                    obtain ⟨c₂, _, hc₂M, hc₂_eq⟩ :=
                      (mem_subCone_iff b M ∅ tJ _).mp (mem_prodRegion_iff.mp z.2).2
                    have hzl : z.1 ∘ Sum.inl = fun r ↦ ∑ i, c₁ i * a i r :=
                      funext fun r ↦ Nat.cast_injective (congrFun hc₁_eq r)
                    have hzr : z.1 ∘ Sum.inr = fun t ↦ ∑ j, c₂ j * b j t :=
                      funext fun t ↦ Nat.cast_injective (congrFun hc₂_eq t)
                    have hz_elim : z.1 = Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) :=
                      funext fun u ↦ by cases u <;> rfl
                    obtain ⟨h₁, hms₁⟩ := monomialScale_eq_facePoly_add_pow π hf0 a rfl
                      fun i ↦ hc₁M i (Finset.notMem_empty i)
                    obtain ⟨h₂, hms₂⟩ := monomialScale_eq_facePoly_add_pow π hg0 b rfl
                      fun j ↦ hc₂M j (Finset.notMem_empty j)
                    let e₁v := ∑ i : Fin (u' + 1), c₁ i * supportMinNat f (a i)
                    let e₂v := ∑ j : Fin (v' + 1), c₂ j * supportMinNat g (b j)
                    have hms₁' : monomialScale π (z.1 ∘ Sum.inl) f =
                        MvPolynomial.C (π ^ e₁v) *
                          (facePoly f τ' + MvPolynomial.C (π ^ M) * h₁) := by
                      rw [← hzl] at hms₁
                      exact hms₁
                    have hms₂' : monomialScale π (z.1 ∘ Sum.inr) g =
                        MvPolynomial.C (π ^ e₂v) *
                          (facePoly g γ' + MvPolynomial.C (π ^ M) * h₂) := by
                      rw [← hzr] at hms₂
                      exact hms₂
                    have hmsf : monomialScale π (z.1 ∘ Sum.inl) (facePoly f τ') =
                        MvPolynomial.C (π ^ e₁v) * facePoly f τ' := by
                      have h0 := monomialScale_facePoly_eq_C_mul π hf0 (hcomb_f c₁).1
                      rw [(hcomb_f c₁).2, ← hzl] at h0
                      exact h0
                    have hmsg : monomialScale π (z.1 ∘ Sum.inr) (facePoly g γ') =
                        MvPolynomial.C (π ^ e₂v) * facePoly g γ' := by
                      have h0 := monomialScale_facePoly_eq_C_mul π hg0 (hcomb_g c₂).1
                      rw [(hcomb_g c₂).2, ← hzr] at h0
                      exact h0
                    change igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                        (monomialScale π z.1 (thomSebastiani f g)) s =
                      igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                        (monomialScale π z.1 (thomSebastiani (facePoly f τ') (facePoly g γ'))) s
                    rw [hz_elim, monomialScale_thomSebastiani, monomialScale_thomSebastiani,
                      hms₁', hms₂', hmsf, hmsg]
                    rcases le_total e₂v e₁v with hle | hle
                    · let d := e₁v - e₂v
                      have he₁ : e₁v = e₂v + d := (Nat.add_sub_of_le hle).symm
                      have hpi₁ : (MvPolynomial.C (π ^ e₁v) : MvPolynomial ι 𝒪[K]) =
                          MvPolynomial.C (π ^ e₂v) * MvPolynomial.C (π ^ d) := by
                        rw [he₁, pow_add, map_mul]
                      rw [hpi₁,
                        show MvPolynomial.C (π ^ e₂v) * MvPolynomial.C (π ^ d) *
                            (facePoly f τ' + MvPolynomial.C (π ^ M) * h₁) =
                          MvPolynomial.C (π ^ e₂v) *
                            (MvPolynomial.C (π ^ d) * facePoly f τ' +
                              MvPolynomial.C (π ^ M) * (MvPolynomial.C (π ^ d) * h₁)) by ring,
                        show MvPolynomial.C (π ^ e₂v) * MvPolynomial.C (π ^ d) * facePoly f τ' =
                          MvPolynomial.C (π ^ e₂v) *
                            (MvPolynomial.C (π ^ d) * facePoly f τ') by ring,
                        thomSebastiani_C_mul, thomSebastiani_C_mul,
                        igusaZetaSet_C_mul_pow hπ _ e₂v _ s, igusaZetaSet_C_mul_pow hπ _ e₂v _ s]
                      congr 1
                      rw [thomSebastiani_add, thomSebastiani_C_mul]
                      let fE := MvPolynomial.C (π ^ d) * facePoly f τ'
                      have hnc : ∀ P ∈ preimageResidueInt K
                          {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0},
                          ¬ IsCriticalPoint (thomSebastiani fE (facePoly g γ')) P := by
                        intro P hP hcrit
                        rw [mem_preimageResidueInt_iff] at hP
                        rw [show P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) from funext fun u ↦ by
                            cases u <;> rfl, isCriticalPoint_thomSebastiani_iff] at hcrit
                        exact not_isCriticalPoint_facePoly_on_units hg
                          ((isFace_def g γ').mpr (Or.inl hγ'_prop))
                          (mem_preimageResidueInt_iff.mpr fun j ↦ hP (Sum.inr j)) hcrit.2
                      have hsup :
                          supCritIndex (thomSebastiani fE (facePoly g γ'))
                              (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) ≤
                            supCritIndex (facePoly g γ') (preimageResidueInt K Dbar_g) := by
                        have hset :
                            preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0} =
                              {w : ι ⊕ κ → 𝒪[K] |
                                (w ∘ Sum.inl) ∈ preimageResidueInt K Dbar_f ∧
                                (w ∘ Sum.inr) ∈ preimageResidueInt K Dbar_g} := by
                          ext w
                          simp only [mem_preimageResidueInt_iff, Set.mem_ofPred_eq,
                            Function.comp_apply, Sum.forall, Dbar_f, Dbar_g]
                        rw [hset]
                        exact supCritIndex_thomSebastiani_le_right fE (facePoly g γ') _ _
                      have hβ : 2 * supCritIndex (thomSebastiani fE (facePoly g γ'))
                          (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) + 1 <
                          (M : ℕ∞) :=
                        (add_le_add (mul_le_mul_right hsup 2) le_rfl).trans_lt hMg
                      exact (igusaZetaSet_eq_of_add_pow_mul_of_no_critical hπ _
                        (thomSebastiani fE (facePoly g γ')) _ hnc hβ hs).symm
                    · let d := e₂v - e₁v
                      have he₂ : e₂v = e₁v + d := (Nat.add_sub_of_le hle).symm
                      have hpi₂ : (MvPolynomial.C (π ^ e₂v) : MvPolynomial κ 𝒪[K]) =
                          MvPolynomial.C (π ^ e₁v) * MvPolynomial.C (π ^ d) := by
                        rw [he₂, pow_add, map_mul]
                      rw [hpi₂,
                        show MvPolynomial.C (π ^ e₁v) * MvPolynomial.C (π ^ d) *
                            (facePoly g γ' + MvPolynomial.C (π ^ M) * h₂) =
                          MvPolynomial.C (π ^ e₁v) *
                            (MvPolynomial.C (π ^ d) * facePoly g γ' +
                              MvPolynomial.C (π ^ M) * (MvPolynomial.C (π ^ d) * h₂)) by ring,
                        show MvPolynomial.C (π ^ e₁v) * MvPolynomial.C (π ^ d) * facePoly g γ' =
                          MvPolynomial.C (π ^ e₁v) *
                            (MvPolynomial.C (π ^ d) * facePoly g γ') by ring,
                        thomSebastiani_C_mul, thomSebastiani_C_mul,
                        igusaZetaSet_C_mul_pow hπ _ e₁v _ s, igusaZetaSet_C_mul_pow hπ _ e₁v _ s]
                      congr 1
                      rw [thomSebastiani_add, thomSebastiani_C_mul]
                      let gE := MvPolynomial.C (π ^ d) * facePoly g γ'
                      have hnc : ∀ P ∈ preimageResidueInt K
                          {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0},
                          ¬ IsCriticalPoint (thomSebastiani (facePoly f τ') gE) P := by
                        intro P hP hcrit
                        rw [mem_preimageResidueInt_iff] at hP
                        rw [show P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) from funext fun u ↦ by
                            cases u <;> rfl, isCriticalPoint_thomSebastiani_iff] at hcrit
                        exact not_isCriticalPoint_facePoly_on_units hf
                          ((isFace_def f τ').mpr (Or.inl hτ'_prop))
                          (mem_preimageResidueInt_iff.mpr fun i ↦ hP (Sum.inl i)) hcrit.1
                      have hsup :
                          supCritIndex (thomSebastiani (facePoly f τ') gE)
                              (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) ≤
                            supCritIndex (facePoly f τ') (preimageResidueInt K Dbar_f) := by
                        have hset :
                            preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0} =
                              {w : ι ⊕ κ → 𝒪[K] |
                                (w ∘ Sum.inl) ∈ preimageResidueInt K Dbar_f ∧
                                (w ∘ Sum.inr) ∈ preimageResidueInt K Dbar_g} := by
                          ext w
                          simp only [mem_preimageResidueInt_iff, Set.mem_ofPred_eq,
                            Function.comp_apply, Sum.forall, Dbar_f, Dbar_g]
                        rw [hset]
                        exact supCritIndex_thomSebastiani_le_left (facePoly f τ') gE _ _
                      have hβ : 2 * supCritIndex (thomSebastiani (facePoly f τ') gE)
                          (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) + 1 <
                          (M : ℕ∞) :=
                        (add_le_add (mul_le_mul_right hsup 2) le_rfl).trans_lt hMf
                      exact (igusaZetaSet_eq_of_add_pow_mul_of_no_critical hπ _
                        (thomSebastiani (facePoly f τ') gE) _ hnc hβ hs).symm
                  have hsh₁ : (fun r ↦ (shiftVec a M ∅ rI r : ℝ)) ∈ closedFaceCone f τ' := by
                    rw [show shiftVec a M ∅ rI = fun r ↦ ∑ i : Fin (u' + 1), M * a i r from
                      funext fun r ↦ by simp [shiftVec]]
                    exact (hcomb_f (fun _ ↦ M)).1
                  have hsh₂ : (fun t ↦ (shiftVec b M ∅ tJ t : ℝ)) ∈ closedFaceCone g γ' := by
                    rw [show shiftVec b M ∅ tJ = fun t ↦ ∑ j : Fin (v' + 1), M * b j t from
                      funext fun t ↦ by simp [shiftVec]]
                    exact (hcomb_g (fun _ ↦ M)).1
                  let E₁ := supportMinNat f (shiftVec a M ∅ rI)
                  let E₂ := supportMinNat g (shiftVec b M ∅ tJ)
                  have hE₁ : π ^ E₁ ≠ 0 := pow_ne_zero E₁ hπ.ne_zero
                  have hE₂ : π ^ E₂ ≠ 0 := pow_ne_zero E₂ hπ.ne_zero
                  let f' := MvPolynomial.C (π ^ E₁) * f
                  let g' := MvPolynomial.C (π ^ E₂) * g
                  have hf' : IsNewtonNonCritical K f' := isNewtonNonCritical_C_mul hE₁ hf
                  have hg' : IsNewtonNonCritical K g' := isNewtonNonCritical_C_mul hE₂ hg
                  have hτ'_f' : IsFace f' τ' :=
                    (isFace_iff_of_support_eq (support_C_mul_eq hE₁ f) τ').mpr
                      ((isFace_def f τ').mpr (Or.inl hτ'_prop))
                  have hγ'_g' : IsFace g' γ' :=
                    (isFace_iff_of_support_eq (support_C_mul_eq hE₂ g) γ').mpr
                      ((isFace_def g γ').mpr (Or.inl hγ'_prop))
                  have ha_sub' : natCone a ⊆ closedFaceCone f' τ' := by
                    rw [closedFaceCone_eq_of_support_eq (support_C_mul_eq hE₁ f) τ']
                    intro x hx
                    rw [mem_natCone_iff] at hx
                    rcases hx with ⟨c, rfl⟩
                    exact (hcomb_f c).1
                  have hb_sub' : natCone b ⊆ closedFaceCone g' γ' := by
                    rw [closedFaceCone_eq_of_support_eq (support_C_mul_eq hE₂ g) γ']
                    intro x hx
                    rw [mem_natCone_iff] at hx
                    rcases hx with ⟨c, rfl⟩
                    exact (hcomb_g c).1
                  obtain ⟨P₀, hP₀⟩ := igusaZetaRegion_natCone_facePoly_thomSebastiani hf' hg'
                    hτ'_f' hγ'_g' a b ha_li hb_li ha_sub' hb_sub'
                  refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^
                      (vecWeight (shiftVec a M ∅ rI) + vecWeight (shiftVec b M ∅ tJ))) * P₀,
                    fun s hs ↦ ?_⟩
                  have htr := igusaZetaRegion_prodRegion_translate_nat hπ
                    (shiftVec a M ∅ rI) (shiftVec b M ∅ tJ)
                    (natCone_subset_nonnegOrthant (subGens a ∅))
                    (natCone_subset_nonnegOrthant (subGens b ∅))
                    (facePoly f τ') (facePoly g γ') hs
                  rw [monomialScale_facePoly_eq_C_mul π hf0 hsh₁,
                    monomialScale_facePoly_eq_C_mul π hg0 hsh₂,
                    ← facePoly_C_mul, ← facePoly_C_mul,
                    show MvPolynomial.C (π ^ E₁) * f = f' from rfl,
                    show MvPolynomial.C (π ^ E₂) * g = g' from rfl, hnat₁, hnat₂] at htr
                  have hprod_eq :
                      (∏ i : Fin (u' + 1), ∏ j : Fin (v' + 1), poleFactor K f' g' (a i) (b j) s) =
                        ∏ q ∈ (Finset.univ \ (∅ : Finset (Fin (u' + 1)))) ×ˢ
                            (Finset.univ \ (∅ : Finset (Fin (v' + 1)))),
                          poleFactor K f g (vec q).1 (vec q).2 s := by
                    simp only [Finset.sdiff_empty, ← Fintype.prod_prod_type (f :=
                      fun q : Fin (u' + 1) × Fin (v' + 1) ↦ poleFactor K f' g' (a q.1) (b q.2) s)]
                    refine Finset.prod_congr rfl fun q _ ↦ ?_
                    exact poleFactor_C_mul_pow hπ E₁ E₂ f g (a q.1) (b q.2) s
                  rw [htail_eq hs, show subCone a M ∅ rI =
                      (fun y ↦ (fun r ↦ (shiftVec a M ∅ rI r : ℝ)) + y) ''
                        natCone (subGens a ∅) from rfl,
                    show subCone b M ∅ tJ =
                      (fun y ↦ (fun t ↦ (shiftVec b M ∅ tJ t : ℝ)) + y) ''
                        natCone (subGens b ∅) from rfl,
                    hnat₁, hnat₂, htr, hP₀ s hs, hprod_eq,
                    cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
                · push Not at hIJ_empty
                  have hI_lt_or_hJ_lt : (Finset.univ \ I).card < u' + 1 ∨
                      (Finset.univ \ J).card < v' + 1 := by
                    by_cases hI : I = ∅
                    · right
                      have hJne : J.Nonempty := hIJ_empty hI
                      simpa using
                        Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ J) hJne)
                    · left
                      have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
                      simpa using
                        Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ I) hIne)
                  have hu_I : 0 < (Finset.univ \ I).card :=
                    Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr fun h ↦
                      hIJ_univ.1 (Finset.eq_univ_of_forall fun i ↦ h (Finset.mem_univ i)))
                  have hv_J : 0 < (Finset.univ \ J).card :=
                    Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr fun h ↦
                      hIJ_univ.2 (Finset.eq_univ_of_forall fun j ↦ h (Finset.mem_univ j)))
                  let f' := monomialScale π (shiftVec a M I rI) f
                  let g' := monomialScale π (shiftVec b M J tJ) g
                  have hsf : f'.support = f.support := support_monomialScale_eq hπ.ne_zero _ f
                  have hsg : g'.support = g.support := support_monomialScale_eq hπ.ne_zero _ g
                  have hf' : IsNewtonNonCritical K f' :=
                    isNewtonNonCritical_monomialScale hπ.ne_zero _ hf
                  have hg' : IsNewtonNonCritical K g' :=
                    isNewtonNonCritical_monomialScale hπ.ne_zero _ hg
                  let τI : Set (ι → ℝ) :=
                    ⋂ l : Fin (Finset.univ \ I).card,
                      firstMeetLocus f (fun r ↦ (subGens a I l r : ℝ))
                  let γJ : Set (κ → ℝ) :=
                    ⋂ m : Fin (Finset.univ \ J).card,
                      firstMeetLocus g (fun t ↦ (subGens b J m t : ℝ))
                  have hτ'_sub_τI : τ' ⊆ τI := Set.subset_iInter fun l ↦
                    (mem_facetNormalsOf_iff.mp (ha_mem (compEquiv I l).1)).2
                  have hγ'_sub_γJ : γ' ⊆ γJ := Set.subset_iInter fun m ↦
                    (mem_facetNormalsOf_iff.mp (hb_mem (compEquiv J m).1)).2
                  have hτI_ne : τI.Nonempty := hτ'_ne.mono hτ'_sub_τI
                  have hγJ_ne : γJ.Nonempty := hγ'_ne.mono hγ'_sub_γJ
                  have hsub_ne_a : ∀ l, subGens a I l ≠ 0 := fun l ↦ ha_ne _
                  have hsub_ne_b : ∀ m, subGens b J m ≠ 0 := fun m ↦ hb_ne _
                  obtain ⟨hτI_prop, _⟩ :=
                    firstMeetLocus_iInter_nat hf0 hu_I (subGens a I) hsub_ne_a hτI_ne
                  obtain ⟨hγJ_prop, _⟩ :=
                    firstMeetLocus_iInter_nat hg0 hv_J (subGens b J) hsub_ne_b hγJ_ne
                  have hτI_f' : IsProperFace f' τI :=
                    (isProperFace_iff_of_support_eq hsf τI).mpr hτI_prop
                  have hγJ_g' : IsProperFace g' γJ :=
                    (isProperFace_iff_of_support_eq hsg γJ).mpr hγJ_prop
                  have haI_mem : ∀ l, subGens a I l ∈ facetNormalsOf f' τI := fun l ↦ by
                    rw [facetNormalsOf_eq_of_support_eq hsf τI, mem_facetNormalsOf_iff]
                    exact ⟨(mem_facetNormalsOf_iff.mp (ha_mem _)).1, Set.iInter_subset _ l⟩
                  have hbJ_mem : ∀ m, subGens b J m ∈ facetNormalsOf g' γJ := fun m ↦ by
                    rw [facetNormalsOf_eq_of_support_eq hsg γJ, mem_facetNormalsOf_iff]
                    exact ⟨(mem_facetNormalsOf_iff.mp (hb_mem _)).1, Set.iInter_subset _ m⟩
                  have haI_li : LinearIndependent ℝ (fun l r ↦ (subGens a I l r : ℝ)) :=
                    ha_li.comp (fun l ↦ (compEquiv I l).1) fun _ _ h ↦
                      (compEquiv I).injective (Subtype.ext h)
                  have hbJ_li : LinearIndependent ℝ (fun m t ↦ (subGens b J m t : ℝ)) :=
                    hb_li.comp (fun m ↦ (compEquiv J m).1) fun _ _ h ↦
                      (compEquiv J).injective (Subtype.ext h)
                  have hcard_f' : (facetNormalsOf f' τI).card ≤ (facetNormalsOf f τ').card := by
                    rw [facetNormalsOf_eq_of_support_eq hsf τI]
                    exact Finset.card_le_card (facetNormalsOf_mono f hτ'_sub_τI)
                  have hcard_g' : (facetNormalsOf g' γJ).card ≤ (facetNormalsOf g γ').card := by
                    rw [facetNormalsOf_eq_of_support_eq hsg γJ]
                    exact Finset.card_le_card (facetNormalsOf_mono g hγ'_sub_γJ)
                  have hI_le : (Finset.univ \ I).card ≤ u' + 1 := by
                    simpa using Finset.card_le_univ (Finset.univ \ I)
                  have hJ_le : (Finset.univ \ J).card ≤ v' + 1 := by
                    simpa using Finset.card_le_univ (Finset.univ \ J)
                  let A' := (facetNormalsOf f' τI).card + (facetNormalsOf g' γJ).card
                  let B' := (Finset.univ \ I).card + (Finset.univ \ J).card
                  have hA'_le : A' ≤ A := by omega
                  have hB'_lt : B' < B := by
                    rcases hI_lt_or_hJ_lt with hlt | hlt <;> omega
                  have hrec : ∃ P₀ : ℚ[X], ∀ s : ℂ, 0 < s.re →
                      igusaZetaRegion K
                          (prodRegion (natCone (subGens a I)) (natCone (subGens b J)))
                          (thomSebastiani f' g') s =
                        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₀ /
                          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                            ∏ l : Fin (Finset.univ \ I).card,
                              ∏ m : Fin (Finset.univ \ J).card,
                                poleFactor K f' g' (subGens a I l) (subGens b J m) s) := by
                    rcases lt_or_eq_of_le hA'_le with hA'_lt | hA'_eq
                    · exact ih_A A' hA'_lt B' hf' hg' hτI_f' hγJ_g'
                        (subGens a I) (subGens b J) rfl rfl haI_mem hbJ_mem haI_li hbJ_li
                    · exact ih_B B' hB'_lt hf' hg' hτI_f' hγJ_g'
                        (subGens a I) (subGens b J) hA'_eq rfl haI_mem hbJ_mem haI_li hbJ_li
                  obtain ⟨P₀, hP₀⟩ := hrec
                  refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^
                      (vecWeight (shiftVec a M I rI) + vecWeight (shiftVec b M J tJ))) * P₀,
                    fun s hs ↦ ?_⟩
                  have htr := igusaZetaRegion_prodRegion_translate_nat hπ
                    (shiftVec a M I rI) (shiftVec b M J tJ)
                    (natCone_subset_nonnegOrthant (subGens a I))
                    (natCone_subset_nonnegOrthant (subGens b J)) f g hs
                  have hprod_eq :
                      (∏ l : Fin (Finset.univ \ I).card, ∏ m : Fin (Finset.univ \ J).card,
                          poleFactor K f' g' (subGens a I l) (subGens b J m) s) =
                        ∏ q ∈ (Finset.univ \ I) ×ˢ (Finset.univ \ J),
                          poleFactor K f g (vec q).1 (vec q).2 s := by
                    rw [← Fintype.prod_prod_type (f := fun p : Fin (Finset.univ \ I).card ×
                        Fin (Finset.univ \ J).card ↦
                      poleFactor K f' g' (subGens a I p.1) (subGens b J p.2) s)]
                    refine Finset.prod_bij (fun p _ ↦ ((compEquiv I p.1).1, (compEquiv J p.2).1))
                      (fun p _ ↦ Finset.mem_product.mpr ⟨(compEquiv I p.1).2, (compEquiv J p.2).2⟩)
                      (fun p₁ _ p₂ _ h ↦ Prod.ext
                        ((compEquiv I).injective (Subtype.ext (congrArg Prod.fst h)))
                        ((compEquiv J).injective (Subtype.ext (congrArg Prod.snd h))))
                      (fun q hq ↦ by
                        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
                        refine ⟨((compEquiv I).symm ⟨q.1, hq1⟩, (compEquiv J).symm ⟨q.2, hq2⟩),
                          Finset.mem_univ _, ?_⟩
                        simp)
                      (fun p _ ↦ by
                        simp only [poleFactor_def, qPowPoleExponent_def, poleExponent_def,
                          supportMinNat_eq_of_support_eq hsf, supportMinNat_eq_of_support_eq hsg]
                        rfl)
                  rw [show subCone a M I rI =
                      (fun y ↦ (fun r ↦ (shiftVec a M I rI r : ℝ)) + y) ''
                        natCone (subGens a I) from rfl,
                    show subCone b M J tJ =
                      (fun y ↦ (fun t ↦ (shiftVec b M J tJ t : ℝ)) + y) ''
                        natCone (subGens b J) from rfl,
                    htr, hP₀ s hs, hprod_eq,
                    cpow_neg_natCast_eq_aeval _ s, mul_div_assoc', ← map_mul]
            choose P_piece hP_piece using hpiece
            obtain ⟨P, hP⟩ := poleFactorProd_ratPoly_sum f g vec Pidx S_of Finset.univ hS_sub
              (fun p s ↦ igusaZetaRegion K
                (prodRegion (subCone a M p.1.1 p.1.2) (subCone b M p.2.1 p.2.2))
                (thomSebastiani f g) s)
              fun p _ ↦ ⟨P_piece p, hP_piece p⟩
            refine ⟨P, fun s hs ↦ ?_⟩
            rw [hpart, igusaZetaRegion_biUnion_finset Pidx hdisj _ hs, hP s hs,
              Fintype.prod_prod_type (f := fun q : Fin (u' + 1) × Fin (v' + 1) ↦
                poleFactor K f g (a q.1) (b q.2) s)]
          · have hcard_lt : (facetNormalsOf f τ').card + (facetNormalsOf g γ').card < A := by
              rw [not_and_or] at hface_eq
              rcases hface_eq with hne_τ | hne_γ
              · have h1 : (facetNormalsOf f τ').card < (facetNormalsOf f τ).card :=
                  card_facetNormalsOf_lt_of_ssubset hf0 hτ hτ'_prop hτ_sub hne_τ
                have h2 : (facetNormalsOf g γ').card ≤ (facetNormalsOf g γ).card :=
                  Finset.card_le_card (facetNormalsOf_mono g hγ_sub)
                omega
              · have h1 : (facetNormalsOf f τ').card ≤ (facetNormalsOf f τ).card :=
                  Finset.card_le_card (facetNormalsOf_mono f hτ_sub)
                have h2 : (facetNormalsOf g γ').card < (facetNormalsOf g γ).card :=
                  card_facetNormalsOf_lt_of_ssubset hg0 hγ hγ'_prop hγ_sub hne_γ
                omega
            exact ih_A ((facetNormalsOf f τ').card + (facetNormalsOf g γ').card) hcard_lt B
              hf hg hτ'_prop hγ'_prop a b rfl hB
              (fun i ↦ mem_facetNormalsOf_iff.mpr
                ⟨(mem_facetNormalsOf_iff.mp (ha_mem i)).1, Set.iInter_subset _ i⟩)
              (fun j ↦ mem_facetNormalsOf_iff.mpr
                ⟨(mem_facetNormalsOf_iff.mp (hb_mem j)).1, Set.iInter_subset _ j⟩)
              ha_li hb_li

/-- **Lemma `important-lemma`** (`arXiv:2412.08354`, Section 4.2):
for Newton non-critical `f, g`, proper faces `τ, γ` of `Γ_f, Γ_g`, and `ℝ`-linearly independent
families `a, b` of primitive facet normals containing `τ, γ`,
`Z_{Δ₁ × Δ₂}(f ⊕ g; s) = P(q^{-s}) / ((1 - q^{-1-s}) ∏_{i,j} (1 - q^{c_{a_i,b_j}(s)}))`. -/
theorem important_lemma [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsProperFace f τ) (hγ : IsProperFace g γ)
    {u v : ℕ} (a : Fin u → ι → ℕ) (b : Fin v → κ → ℕ)
    (ha_mem : ∀ i, a i ∈ facetNormalsOf f τ) (hb_mem : ∀ j, b j ∈ facetNormalsOf g γ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ))) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion (natCone a) (natCone b)) (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ i : Fin u, ∏ j : Fin v, poleFactor K f g (a i) (b j) s) :=
  important_lemma_aux ((facetNormalsOf f τ).card + (facetNormalsOf g γ).card) (u + v)
    hf hg hτ hγ a b rfl rfl ha_mem hb_mem ha_li hb_li

end ImportantLemmaMain

end Papers.arxiv_2412_08354
