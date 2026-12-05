module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.ZonalCoefficients
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Papers.arxiv_2410_13558.RadialLaplaceBeltrami
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Zonal Polynomials, Laplace–Beltrami Eigenfunctions, and Specht Character Bridge

Formalizes Section 5 (Eq. (5.3) and Theorem 5.1 eigenfunction identity for all `n` and `κ`),
Subsection 4.5 eigenfunction properties, and the canonical hook-length / Specht-character bridge
for `χ_{2κ}(1)` (Section 1, lines 109–110) of Haoming Wang,
*An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).
Re-exports `ZonalCoefficients` (and transitively `ZonalPartitionInvariants`).

## Main declarations

* `Papers.arxiv_2410_13558.zonalPoly`,
  `Papers.arxiv_2410_13558.zonalPoly_eq_zero_of_lt_card_parts`,
  `Papers.arxiv_2410_13558.zonalPoly_one_eq_psum`: zonal polynomial `Z_κ` in `n` variables.
* `Papers.arxiv_2410_13558.laplaceBeltramiRadial_msymm_explicit` and
  `Papers.arxiv_2410_13558.laplaceBeltramiRadial_zonalPoly`: explicit triangular action on
  `m_g` and eigenfunction identity `Δ(Z_κ) = λ_κ Z_κ` for all `n f : ℕ` and all `κ : f.Partition`.
* `Papers.arxiv_2410_13558.doublePartition`, `Papers.arxiv_2410_13558.hookLengthProd`,
  `Papers.arxiv_2410_13558.hookLengthProd_eq_prod_youngDiagram_hookLength`,
  `Papers.arxiv_2410_13558.chi2kOne`, `Papers.arxiv_2410_13558.chi2kOne_eq_standardCount`,
  `Papers.arxiv_2410_13558.chi2kOne_eq_spechtChar_one`,
  `Papers.arxiv_2410_13558.chi2kOne_eq_symmetricCharacterTable_one`: computable hook-length
  dimension `χ_{2κ}(1)` and its exact bridge to `YoungDiagram.hookLength`, `TauCeti.standardCount`,
  `TauCeti.spechtChar`, and `TauCeti.symmetricCharacterTable`.

## Source correspondence

* `inventiones.tex` Section 5 (lines 570–605, Eq. (5.3) &
  Theorem 5.1) and Section 1 (lines 109–110).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Finset MvPolynomial

private noncomputable def finEquivFin (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv

private lemma mapDomain_apply_inj {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    (x.mapDomain f) (f a) = x a := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba; simp only [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hf h) hba
  · intro _; simp

private lemma mapDomain_apply_notMem_range {α β M : Type*} [AddCommMonoid M] (f : α → β)
    {x : α →₀ M} {b : β} (hb : b ∉ Set.range f) :
    (x.mapDomain f) b = 0 := by
  classical
  rw [Finsupp.mapDomain_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by
    simp only [Finsupp.single_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hb

section ZonalEigenfunction

/-- Zonal polynomial `Z_κ(x) = ∑_{g ≤ κ} b_{κ;g} m_g(x)` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def zonalPoly (n f : ℕ) (κ : f.Partition) : MvPolynomial (Fin n) ℝ :=
  ∑ g : f.Partition, jamesZonalCoeff κ g • MvPolynomial.msymm (Fin n) ℝ g

theorem zonalPoly_def (n f : ℕ) (κ : f.Partition) :
    zonalPoly n f κ =
      ∑ g : f.Partition, jamesZonalCoeff κ g • MvPolynomial.msymm (Fin n) ℝ g := by rfl

theorem zonalPoly_isSymmetric (n f : ℕ) (κ : f.Partition) :
    (zonalPoly n f κ).IsSymmetric := by
  intro σ; dsimp only [zonalPoly]; simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun g _ ↦ by rw [MvPolynomial.msymm_isSymmetric (Fin n) ℝ g σ]

theorem zonalPoly_isHomogeneous (n f : ℕ) (κ : f.Partition) :
    (zonalPoly n f κ).IsHomogeneous f :=
  MvPolynomial.IsHomogeneous.sum _ _ f fun g _ d hd ↦ by
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, mul_ne_zero_iff] at hd
    exact TauCeti.isHomogeneous_msymm ℝ g hd.2

/-- A zonal polynomial in `n` variables vanishes identically when `κ` has more than `n` parts,
since every partition `g` dominated by `κ` satisfies `n < κ.parts.card ≤ g.parts.card`. -/
theorem zonalPoly_eq_zero_of_lt_card_parts {n f : ℕ} {κ : f.Partition} (h : n < κ.parts.card) :
    zonalPoly n f κ = 0 := by
  rw [zonalPoly_def]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases hdom : κ.Dominates g
  · rw [msymm_eq_zero_of_lt_card_parts (lt_of_lt_of_le h (card_parts_le_of_dominates hdom)),
      smul_zero]
  · rw [jamesZonalCoeff_eq_zero_of_not_dominates hdom, zero_smul]

/-- For every partition `κ` of `1`, the degree-`1` zonal polynomial `zonalPoly n 1 κ` equals the
first power-sum symmetric polynomial `MvPolynomial.psum (Fin n) ℝ 1`. -/
theorem zonalPoly_one_eq_psum (n : ℕ) (κ : (1 : ℕ).Partition) :
    zonalPoly n 1 κ = MvPolynomial.psum (Fin n) ℝ 1 := by
  have hsub : Subsingleton (1 : ℕ).Partition := inferInstance
  rw [Subsingleton.elim κ (TauCeti.Nat.Partition.ones 1)]; dsimp only [zonalPoly]
  rw [Finset.sum_eq_single (TauCeti.Nat.Partition.ones 1)]
  · rw [jamesZonalCoeff_bottom]; simp only [Nat.factorial_one, Nat.cast_one, one_smul]
    have hdeg1 : ∀ d : Fin n →₀ ℕ, d.degree = 1 → ∃ i : Fin n, d = Finsupp.single i 1 := by
      intro d hd
      have hne0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
      refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
      have hsum1 : ∑ r : Fin n, d r = 1 := by rwa [← Finsupp.degree_eq_sum]
      have hdi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hdi_le : d i ≤ 1 :=
        hsum1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      by_cases hji : j = i
      · subst hji; simp; omega
      · have hsum2 : d i + d j ≤ 1 := by
          have h1 : d j ≤ ∑ r ∈ Finset.univ.erase i, d r :=
            Finset.single_le_sum (fun r _ ↦ Nat.zero_le (d r))
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have h2 : d i + ∑ r ∈ Finset.univ.erase i, d r = 1 := by
            rw [Finset.add_sum_erase Finset.univ (fun r ↦ d r) (Finset.mem_univ i)]; exact hsum1
          omega
        simp [hji]; omega
    ext d; by_cases hd : ∃ i : Fin n, d = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hd
      have hdeg : (Finsupp.single i 1 : Fin n →₀ ℕ).degree = 1 := by simp
      rw [TauCeti.coeff_msymm (σ := Fin n) ℝ (TauCeti.Nat.Partition.ones 1) hdeg,
        ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ _) h]
      simp only [MvPolynomial.psum, pow_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_X]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦
          absurd ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h) hji
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · have hnd : d.degree ≠ 1 := fun hdeg ↦ by obtain ⟨i, hi⟩ := hdeg1 d hdeg; exact hd ⟨i, hi⟩
      rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ
        (TauCeti.Nat.Partition.ones 1) hnd]
      simp only [MvPolynomial.psum, pow_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_X]
      exact (Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h.symm⟩ hd).symm
  · intro g _ hg; exact absurd (Subsingleton.elim g (TauCeti.Nat.Partition.ones 1)) hg
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma laplaceUpperPoly_coeff_partWeight_eq_of_le {n m f : ℕ}
    (g ν : f.Partition) (hν : ν.parts.card ≤ n) (hnm : n ≤ m) :
    (laplaceBeltramiUpperPoly m f g).coeff (TauCeti.partWeight (Fin m) ν) =
      (laplaceBeltramiUpperPoly n f g).coeff (TauCeti.partWeight (Fin n) ν) := by
  let S := (MvPolynomial.msymm (Fin m) ℝ g).support
  let emb : Fin n → Fin m := fun k ↦
    (finEquivFin m).symm ⟨(finEquivFin n k).1, lt_of_lt_of_le (finEquivFin n k).2 hnm⟩
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ by
    have h1 := congrArg (fun x ↦ (finEquivFin m x).1) h
    simp only [emb, Equiv.apply_symm_apply] at h1
    exact (finEquivFin n).injective (Fin.ext h1)
  have hemb_val : ∀ k : Fin n, (finEquivFin m (emb k)).1 = (finEquivFin n k).1 := fun k ↦ by
    simp [emb]
  have hpw_emb : ∀ r : Fin m,
      TauCeti.partWeight (Fin m) ν r =
        if hrn : (finEquivFin m r).1 < n then
          TauCeti.partWeight (Fin n) ν ((finEquivFin n).symm ⟨(finEquivFin m r).1, hrn⟩)
        else 0 := fun r ↦ by
    rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition]
    change ((ν.parts.sort (· ≥ ·)).getD (finEquivFin m r).1 0) = _
    split_ifs with hrn
    · rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition]
      change _ = ((ν.parts.sort (· ≥ ·)).getD
        (finEquivFin n ((finEquivFin n).symm ⟨(finEquivFin m r).1, hrn⟩)).1 0)
      simp
    · have hlen : (ν.parts.sort (· ≥ ·)).length ≤ n := by rw [Multiset.length_sort]; exact hν
      exact List.getD_eq_default _ _ (by omega)
  have hmap_pw :
      (TauCeti.partWeight (Fin n) ν).mapDomain emb = TauCeti.partWeight (Fin m) ν := by
    ext r; rw [hpw_emb r]; split_ifs with hrn
    · have hr_eq : r = emb ((finEquivFin n).symm ⟨(finEquivFin m r).1, hrn⟩) := by
        apply (finEquivFin m).injective; ext; simp [emb]
      conv_lhs => rw [hr_eq]
      rw [mapDomain_apply_inj hemb_inj]
    · exact mapDomain_apply_notMem_range emb fun ⟨k, hk⟩ ↦
        hrn (by rw [← hk, hemb_val]; exact (finEquivFin n k).2)
  have hmap_tr : ∀ (a_n : Fin n →₀ ℕ) (i j : Fin n) (t : ℕ),
      transferExp (a_n.mapDomain emb) (emb i) (emb j) t =
        (transferExp a_n i j t).mapDomain emb := fun a_n i j t ↦ by
    ext r; by_cases hrn : (finEquivFin m r).1 < n
    · let kn : Fin n := (finEquivFin n).symm ⟨(finEquivFin m r).1, hrn⟩
      have hr_eq : r = emb kn := by apply (finEquivFin m).injective; ext; simp [emb, kn]
      rw [hr_eq, mapDomain_apply_inj hemb_inj]
      by_cases hkj : kn = j
      · subst hkj
        rw [transferExp_apply_same_right, transferExp_apply_same_right,
          mapDomain_apply_inj hemb_inj]
      · by_cases hki : kn = i
        · subst hki
          have hij_e : emb kn ≠ emb j := fun h ↦ hkj (hemb_inj h)
          rw [transferExp_apply_same_left _ hij_e, transferExp_apply_same_left _ hkj,
            mapDomain_apply_inj hemb_inj]
        · have hkj_e : emb kn ≠ emb j := fun h ↦ hkj (hemb_inj h)
          have hki_e : emb kn ≠ emb i := fun h ↦ hki (hemb_inj h)
          rw [transferExp_apply_of_ne _ hki_e hkj_e, transferExp_apply_of_ne _ hki hkj,
            mapDomain_apply_inj hemb_inj]
    · have hr_notMem : r ∉ Set.range emb := fun ⟨k, hk⟩ ↦
        hrn (by rw [← hk, hemb_val]; exact (finEquivFin n k).2)
      have hri : r ≠ emb i := fun h ↦ hr_notMem ⟨i, h.symm⟩
      have hrj : r ≠ emb j := fun h ↦ hr_notMem ⟨j, h.symm⟩
      rw [transferExp_apply_of_ne _ hri hrj, mapDomain_apply_notMem_range emb hr_notMem,
        mapDomain_apply_notMem_range emb hr_notMem]
  rw [laplaceBeltramiUpperPoly_def, laplaceBeltramiUpperPoly_def]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hzero_i : ∀ i : Fin m, ¬ (finEquivFin m i).1 < n →
      (∑ j : Fin m, ∑ a ∈ S.filter (fun a ↦ a j < a i), ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        if transferExp a i j t = TauCeti.partWeight (Fin m) ν then
          ((a i - a j : ℕ) : ℝ) else 0) = 0 := by
    intro i hi; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a ha ↦
      Finset.sum_eq_zero fun t ht ↦ ?_
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    have hlt_a : a j < a i := (Finset.mem_filter.mp ha).2
    have hri := DFunLike.congr_fun heq i; rw [hpw_emb i] at hri; split_ifs at hri
    have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt_a
    have ht1 := (Finset.mem_Icc.mp ht).1; have ht2 := (Finset.mem_Icc.mp ht).2
    rw [transferExp_apply_same_left a hij t] at hri; omega
  have hzero_j : ∀ (i : Fin n) (j : Fin m), ¬ (finEquivFin m j).1 < n →
      (∑ a ∈ S.filter (fun a ↦ a j < a (emb i)), ∑ t ∈ Finset.Icc 1 (a (emb i) - a j - 1),
        if transferExp a (emb i) j t = TauCeti.partWeight (Fin m) ν then
          ((a (emb i) - a j : ℕ) : ℝ) else 0) = 0 := by
    intro i j hj; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    have hrj := DFunLike.congr_fun heq j; rw [hpw_emb j] at hrj; split_ifs at hrj
    have ht1 := (Finset.mem_Icc.mp ht).1
    rw [transferExp_apply_same_right] at hrj; omega
  have hsub_i : (∑ i : Fin m, ∑ j : Fin m, ∑ a ∈ S.filter (fun a ↦ a j < a i),
      ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        if transferExp a i j t = TauCeti.partWeight (Fin m) ν then
          ((a i - a j : ℕ) : ℝ) else 0) =
      ∑ i : Fin n, ∑ j : Fin m, ∑ a ∈ S.filter (fun a ↦ a j < a (emb i)),
        ∑ t ∈ Finset.Icc 1 (a (emb i) - a j - 1),
          if transferExp a (emb i) j t = TauCeti.partWeight (Fin m) ν then
            ((a (emb i) - a j : ℕ) : ℝ) else 0 := by
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun i : Fin m ↦ (finEquivFin m i).1 < n))
      (fun i _ hi ↦ hzero_i i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))]
    exact Finset.sum_bij
      (fun i hi ↦ (finEquivFin n).symm ⟨(finEquivFin m i).1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ by
        have h1 := congrArg (fun x ↦ (finEquivFin n x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact (finEquivFin m).injective (Fin.ext h1))
      (fun i _ ↦ ⟨emb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb]⟩, by
        apply (finEquivFin n).injective; ext; simp [emb]⟩)
      (fun i hi ↦ by
        have hi_eq : emb ((finEquivFin n).symm
            ⟨(finEquivFin m i).1, (Finset.mem_filter.mp hi).2⟩) = i :=
          (finEquivFin m).injective (Fin.ext (by simp [emb]))
        rw [hi_eq])
  rw [hsub_i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub_j : (∑ j : Fin m, ∑ a ∈ S.filter (fun a ↦ a j < a (emb i)),
      ∑ t ∈ Finset.Icc 1 (a (emb i) - a j - 1),
        if transferExp a (emb i) j t = TauCeti.partWeight (Fin m) ν then
          ((a (emb i) - a j : ℕ) : ℝ) else 0) =
      ∑ j : Fin n, ∑ a ∈ S.filter (fun a ↦ a (emb j) < a (emb i)),
        ∑ t ∈ Finset.Icc 1 (a (emb i) - a (emb j) - 1),
          if transferExp a (emb i) (emb j) t = TauCeti.partWeight (Fin m) ν then
            ((a (emb i) - a (emb j) : ℕ) : ℝ) else 0 := by
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun j : Fin m ↦ (finEquivFin m j).1 < n))
      (fun j _ hj ↦ hzero_j i j fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))]
    exact Finset.sum_bij
      (fun j hj ↦ (finEquivFin n).symm ⟨(finEquivFin m j).1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ by
        have h1 := congrArg (fun x ↦ (finEquivFin n x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact (finEquivFin m).injective (Fin.ext h1))
      (fun j _ ↦ ⟨emb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb]⟩, by
        apply (finEquivFin n).injective; ext; simp [emb]⟩)
      (fun j hj ↦ by
        have hj_eq : emb ((finEquivFin n).symm
            ⟨(finEquivFin m j).1, (Finset.mem_filter.mp hj).2⟩) = j :=
          (finEquivFin m).injective (Fin.ext (by simp [emb]))
        rw [hj_eq])
  rw [hsub_j]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmap_supp : ∀ a_n : Fin n →₀ ℕ,
      a_n.mapDomain emb ∈ S ↔ a_n ∈ (MvPolynomial.msymm (Fin n) ℝ g).support := fun a_n ↦ by
    simp only [S, MvPolynomial.mem_support_iff, ne_eq]
    have hdeg_eq : (a_n.mapDomain emb).degree = a_n.degree := Finsupp.degree_mapDomain emb a_n
    by_cases hd : a_n.degree = f
    · have hd' : (a_n.mapDomain emb).degree = f := hdeg_eq.trans hd
      rw [TauCeti.coeff_msymm (σ := Fin m) ℝ g hd', TauCeti.coeff_msymm (σ := Fin n) ℝ g hd]
      have hw_eq :
          TauCeti.weightPartition (a_n.mapDomain emb) hd' = TauCeti.weightPartition a_n hd := by
        refine Nat.Partition.ext ?_
        rw [TauCeti.weightPartition_parts, TauCeti.weightPartition_parts]
        have hsupp_eq : (a_n.mapDomain emb).support = a_n.support.map ⟨emb, hemb_inj⟩ := by
          ext r
          simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hr_ne
            by_contra hnot
            exact hr_ne (mapDomain_apply_notMem_range emb fun ⟨k, hk⟩ ↦
              hnot ⟨k, by rwa [← mapDomain_apply_inj hemb_inj a_n k, hk], hk⟩)
          · rintro ⟨k, hk_ne, rfl⟩
            rwa [mapDomain_apply_inj hemb_inj]
        rw [hsupp_eq, Finset.map_val, Multiset.map_map]
        exact Multiset.map_congr rfl fun k _ ↦ mapDomain_apply_inj hemb_inj a_n k
      rw [hw_eq]
    · have hd' : (a_n.mapDomain emb).degree ≠ f := fun h ↦ hd (hdeg_eq.symm.trans h)
      rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin m) ℝ g hd',
        TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ g hd]
  have hsum_t : ∀ a_n : Fin n →₀ ℕ,
      (∑ t ∈ Finset.Icc 1 (a_n i - a_n j - 1),
        if transferExp a_n i j t = TauCeti.partWeight (Fin n) ν then
          ((a_n i - a_n j : ℕ) : ℝ) else 0) =
      ∑ t ∈ Finset.Icc 1 ((a_n.mapDomain emb) (emb i) - (a_n.mapDomain emb) (emb j) - 1),
        if transferExp (a_n.mapDomain emb) (emb i) (emb j) t = TauCeti.partWeight (Fin m) ν then
          (((a_n.mapDomain emb) (emb i) - (a_n.mapDomain emb) (emb j) : ℕ) : ℝ) else 0 :=
    fun a_n ↦ by
      simp only [mapDomain_apply_inj hemb_inj]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hmap_tr a_n i j t, ← hmap_pw]
      simp only [(Finsupp.mapDomain_injective hemb_inj).eq_iff]
  refine (Finset.sum_bij_ne_zero (fun a_n _ _ ↦ a_n.mapDomain emb)
    (fun a_n ha_n _ ↦ Finset.mem_filter.mpr
      ⟨(hmap_supp a_n).mpr (Finset.mem_filter.mp ha_n).1,
        by simpa [mapDomain_apply_inj hemb_inj] using (Finset.mem_filter.mp ha_n).2⟩)
    (fun a₁ _ _ a₂ _ _ h ↦ Finsupp.mapDomain_injective hemb_inj h)
    (fun a ha hne ↦ ?_)
    (fun a_n _ _ ↦ hsum_t a_n)).symm
  obtain ⟨t, _, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have heq_t : transferExp a (emb i) (emb j) t = TauCeti.partWeight (Fin m) ν := by
    by_contra hne_t; exact ht_ne (ite_eq_right_iff.mpr fun h ↦ absurd h hne_t)
  let a_n : Fin n →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun k ↦ a (emb k)) (fun _ _ ↦ Finset.mem_univ _)
  have ha_map : a_n.mapDomain emb = a := by
    ext r; by_cases hrn : (finEquivFin m r).1 < n
    · have hr_eq : r = emb ((finEquivFin n).symm ⟨(finEquivFin m r).1, hrn⟩) := by
        apply (finEquivFin m).injective; ext; simp [emb]
      rw [hr_eq, mapDomain_apply_inj hemb_inj]; simp [a_n]
    · have hr_notMem : r ∉ Set.range emb := fun ⟨k, hk⟩ ↦
        hrn (by rw [← hk, hemb_val]; exact (finEquivFin n k).2)
      rw [mapDomain_apply_notMem_range emb hr_notMem]
      have hri : r ≠ emb i := fun h ↦ hr_notMem ⟨i, h.symm⟩
      have hrj : r ≠ emb j := fun h ↦ hr_notMem ⟨j, h.symm⟩
      have hr_eq := DFunLike.congr_fun heq_t r
      rw [transferExp_apply_of_ne a hri hrj, hpw_emb r] at hr_eq
      split_ifs at hr_eq
      exact hr_eq.symm
  refine ⟨a_n, Finset.mem_filter.mpr ⟨(hmap_supp a_n).mp (ha_map ▸ (Finset.mem_filter.mp ha).1),
    by have hlt := (Finset.mem_filter.mp ha).2
       rwa [← ha_map, mapDomain_apply_inj hemb_inj, mapDomain_apply_inj hemb_inj] at hlt⟩,
    ?_, ha_map⟩
  intro h0; apply hne; rw [← ha_map, ← hsum_t a_n]; exact h0

private lemma laplaceUpperPoly_coeff_partWeight {n f : ℕ} (g ν : f.Partition)
    (hν : ν.parts.card ≤ n) :
    ((2 : ℝ)⁻¹) * (laplaceBeltramiUpperPoly n f g).coeff (TauCeti.partWeight (Fin n) ν) =
      laplaceBeltramiUpperCoeff g ν := by
  have h1 := laplaceUpperPoly_coeff_partWeight_eq_of_le g ν hν (le_max_left n f)
  have h2 := laplaceUpperPoly_coeff_partWeight_eq_of_le g ν ν.card_parts_le (le_max_right n f)
  rw [← h1, h2, laplaceBeltramiUpperPoly_def, laplaceBeltramiUpperCoeff_def]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

/-- Explicit upper-triangular action of `laplaceBeltramiRadial n` on the monomial symmetric
polynomial `MvPolynomial.msymm (Fin n) ℝ g` in terms of `laplaceBeltramiUpperCoeff`, valid for
all `n f : ℕ` and all partitions `g : f.Partition`. -/
theorem laplaceBeltramiRadial_msymm_explicit {n f : ℕ} (g : f.Partition)
    {y : Fin n → ℝ} (hy : Function.Injective y) :
    laplaceBeltramiRadial n (fun z ↦ MvPolynomial.aeval z (MvPolynomial.msymm (Fin n) ℝ g)) y =
      laplaceBeltramiRadialEigenvalue n (padParts n g) *
        MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g) +
      ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ g.StrictlyDominates ν),
        laplaceBeltramiUpperCoeff g ν * MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ ν) := by
  rw [laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly n f g hy]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hν : ν.parts.card ≤ n
  · rw [laplaceUpperPoly_coeff_partWeight g ν hν]
  · rw [msymm_eq_zero_of_lt_card_parts (Nat.lt_of_not_ge hν), map_zero, mul_zero, mul_zero]

/-- **Radial Laplace–Beltrami eigenfunction property of `zonalPoly`**: for all `n f : ℕ`, all
partitions `κ : f.Partition`, and all injective `y : Fin n → ℝ`, `Δ(Z_κ)(y) = λ_κ Z_κ(y)`. -/
theorem laplaceBeltramiRadial_zonalPoly {n f : ℕ} (κ : f.Partition)
    {y : Fin n → ℝ} (hy : Function.Injective y) :
    laplaceBeltramiRadial n (fun z ↦ MvPolynomial.aeval z (zonalPoly n f κ)) y =
      laplaceBeltramiRadialEigenvalue n (padParts n κ) *
        MvPolynomial.aeval y (zonalPoly n f κ) := by
  by_cases hκ : κ.parts.card ≤ n
  · have hpoly_cd : ∀ (P : MvPolynomial (Fin n) ℝ) (i : Fin n) (z : Fin n → ℝ),
        ContDiff ℝ 2 (fun t ↦ MvPolynomial.aeval (Function.update z i t) P) := by
      intro P i z
      classical
      induction P using MvPolynomial.induction_on with
      | C a =>
        have hc : (fun t : ℝ ↦ MvPolynomial.aeval (Function.update z i t) (MvPolynomial.C a)) =
            fun _ ↦ a := by ext t; simp
        rw [hc]; exact contDiff_const
      | add p q hp hq => simpa only [map_add] using hp.add hq
      | mul_X p r hp =>
        simp only [map_mul, MvPolynomial.aeval_X]
        by_cases hri : r = i
        · subst hri; simp only [Function.update_self]; exact hp.mul contDiff_id
        · simp only [Function.update_of_ne hri]; exact hp.mul contDiff_const
    dsimp only [zonalPoly]
    have haeval_sum : (fun z : Fin n → ℝ ↦ MvPolynomial.aeval z
        (∑ g : f.Partition, jamesZonalCoeff κ g • MvPolynomial.msymm (Fin n) ℝ g)) =
        fun z : Fin n → ℝ ↦ ∑ g : f.Partition,
          jamesZonalCoeff κ g * MvPolynomial.aeval z (MvPolynomial.msymm (Fin n) ℝ g) := by
      ext z; simp [map_sum, map_smul, smul_eq_mul]
    rw [haeval_sum, laplaceBeltramiRadial_sum Finset.univ n _ (fun g _ i z ↦
      contDiff_const.mul (hpoly_cd (MvPolynomial.msymm (Fin n) ℝ g) i z))]
    simp_rw [laplaceBeltramiRadial_smul, laplaceBeltramiRadial_msymm_explicit _ hy, mul_add]
    have hdiag : ∀ g : f.Partition, κ.Dominates g →
        jamesZonalCoeff κ g * (laplaceBeltramiRadialEigenvalue n (padParts n g) *
          MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g)) =
        laplaceBeltramiRadialEigenvalue n (padParts n κ) *
          (jamesZonalCoeff κ g * MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g)) -
        (∑ h' ∈ Finset.univ.filter
            (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
          jamesZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g) *
          MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g) := fun g hdom ↦ by
      by_cases hg : g.parts.card ≤ n
      · rcases eq_or_ne g κ with rfl | hne
        · have hemp : Finset.univ.filter
              (fun h' : f.Partition ↦ g.Dominates h' ∧ h'.StrictlyDominates g) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun h' _ ⟨h1, h2⟩ ↦
              (Nat.Partition.strictlyDominates_iff.mp h2).2
                (h1.antisymm (Nat.Partition.strictlyDominates_iff.mp h2).1).symm
          rw [hemp]; simp; ring
        · have hstrict := Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, Ne.symm hne⟩
          have hden_ne : (partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
              (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ) ≠ 0 :=
            (partQuadSum_sub_add_partWeightedSum_sub_pos hstrict).ne'
          have hmul : jamesZonalCoeff κ g * ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
              (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ)) =
              ∑ h' ∈ Finset.univ.filter
                  (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
                jamesZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g := by
            rw [jamesZonalCoeff_of_strictlyDominates hstrict, div_mul_cancel₀ _ hden_ne]
          have heig := laplaceBeltramiRadialEigenvalue_sub_eq κ g hκ hg
          rw [← heig] at hmul
          linear_combination -(MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g)) * hmul
      · rw [msymm_eq_zero_of_lt_card_parts (Nat.lt_of_not_ge hg), map_zero]; ring
    rw [Finset.sum_add_distrib]
    have h1 : (∑ g : f.Partition, jamesZonalCoeff κ g *
        (laplaceBeltramiRadialEigenvalue n (padParts n g) *
          MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g))) =
        laplaceBeltramiRadialEigenvalue n (padParts n κ) *
          (∑ g : f.Partition,
            jamesZonalCoeff κ g * MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g)) -
        ∑ g : f.Partition,
          (∑ h' ∈ Finset.univ.filter
              (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
            jamesZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g) *
            MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ g) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hdom : κ.Dominates g
      · exact hdiag g hdom
      · have hemp : Finset.univ.filter
            (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun h' _ ⟨h1, h2⟩ ↦
            hdom (h1.trans (Nat.Partition.strictlyDominates_iff.mp h2).1)
        rw [hemp, jamesZonalCoeff_eq_zero_of_not_dominates hdom]; simp
    have h2 : (∑ g : f.Partition, jamesZonalCoeff κ g *
        ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ g.StrictlyDominates ν),
          laplaceBeltramiUpperCoeff g ν * MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ ν)) =
        ∑ ν : f.Partition,
          (∑ g ∈ Finset.univ.filter (fun g : f.Partition ↦ κ.Dominates g ∧ g.StrictlyDominates ν),
            jamesZonalCoeff κ g * laplaceBeltramiUpperCoeff g ν) *
            MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ ν) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hdom : κ.Dominates g
      · simp only [hdom, true_and]; split_ifs <;> ring
      · simp only [hdom, false_and, ↓reduceIte, zero_mul,
          jamesZonalCoeff_eq_zero_of_not_dominates hdom]; split_ifs <;> ring
    rw [h1, h2, sub_add_cancel]; simp [map_sum, map_smul, smul_eq_mul]
  · rw [zonalPoly_eq_zero_of_lt_card_parts (Nat.lt_of_not_ge hκ)]
    simp [laplaceBeltramiRadial_def]

end ZonalEigenfunction

/-! ### Hook-length product, `YoungDiagram.hookLength`, `standardCount`, and Specht characters -/

section HookDim

/-- Partition `2κ` of `2f` obtained by doubling every part of `κ`. -/
@[expose] def doublePartition {f : ℕ} (κ : f.Partition) : (2 * f).Partition where
  parts := κ.parts.map (2 * ·)
  parts_pos := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.mul_pos (by decide) (κ.parts_pos hb)
  parts_sum := by
    rw [Multiset.sum_map_mul_left, Multiset.map_id', κ.parts_sum]

theorem doublePartition_parts {f : ℕ} (κ : f.Partition) :
    (doublePartition κ).parts = κ.parts.map (2 * ·) := by rfl

/-- Sorting the parts of `doublePartition κ` in decreasing order agrees with doubling the sorted
parts of `κ`. -/
theorem sort_parts_doublePartition {f : ℕ} (κ : f.Partition) :
    (doublePartition κ).parts.sort (· ≥ ·) = (κ.parts.sort (· ≥ ·)).map (2 * ·) := by
  have hpair : ((κ.parts.sort (· ≥ ·)).map (2 * ·)).Pairwise (· ≥ ·) :=
    List.Pairwise.map (2 * ·) (fun {a b} h ↦ Nat.mul_le_mul_left 2 h) (Multiset.pairwise_sort _ _)
  have hperm : ((doublePartition κ).parts.sort (· ≥ ·)).Perm ((κ.parts.sort (· ≥ ·)).map (2 * ·)) :=
    Multiset.coe_eq_coe.mp (by
      rw [Multiset.sort_eq, doublePartition_parts, ← Multiset.map_coe, Multiset.sort_eq])
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair

/-- Product of hook lengths `∏_{(r,c) ∈ λ} h_{r,c}(λ)` of a partition `λ` given by sorted parts. -/
@[expose] def hookLengthProd (L : List ℕ) : ℕ :=
  ∏ r ∈ (Finset.range L.length).attach,
    ∏ c ∈ (Finset.range (L.getD r.1 0)).attach,
      ((L.getD r.1 0 - c.1) + (L.filter (fun p ↦ c.1 < p)).length - (r.1 + 1))

theorem hookLengthProd_def (L : List ℕ) :
    hookLengthProd L =
      ∏ r ∈ (Finset.range L.length).attach,
        ∏ c ∈ (Finset.range (L.getD r.1 0)).attach,
          ((L.getD r.1 0 - c.1) + (L.filter (fun p ↦ c.1 < p)).length - (r.1 + 1)) := by rfl

/-- Exact equality between the computable `hookLengthProd (μ.parts.sort (· ≥ ·))` and the
canonical `YoungDiagram.hookLength` product over `(YoungDiagram.ofPartition μ).cells`. -/
theorem hookLengthProd_sort_parts_eq_prod_youngDiagram_hookLength {m : ℕ} (μ : m.Partition) :
    hookLengthProd (μ.parts.sort (· ≥ ·)) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        YoungDiagram.hookLength (YoungDiagram.ofPartition μ) c := by
  set L := μ.parts.sort (· ≥ ·)
  set D := YoungDiagram.ofPartition μ
  have hcol : ∀ c : ℕ, D.colLen c = (L.filter (fun p ↦ c < p)).length := fun c ↦ by
    rw [YoungDiagram.colLen_ofPartition]
    have hcoe : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
    rw [← hcoe]
    have hf : Multiset.filter (fun x : ℕ ↦ c < x) (L : Multiset ℕ) =
        ((L.filter (fun p : ℕ ↦ decide (c < p)) : List ℕ) : Multiset ℕ) :=
      Multiset.filter_coe (fun x : ℕ ↦ c < x) L
    rw [hf, Multiset.coe_card]
  have hrow : ∀ r : ℕ, D.rowLen r = L.getD r 0 := fun r ↦ YoungDiagram.rowLen_ofPartition μ r
  have hprod_attach : hookLengthProd L =
      ∏ r ∈ Finset.range L.length, ∏ c ∈ Finset.range (L.getD r 0),
        ((L.getD r 0 - c) + (L.filter (fun p ↦ c < p)).length - (r + 1)) := by
    rw [hookLengthProd_def]
    calc (∏ r ∈ (Finset.range L.length).attach,
            ∏ c ∈ (Finset.range (L.getD r.1 0)).attach,
              ((L.getD r.1 0 - c.1) + (L.filter (fun p ↦ c.1 < p)).length - (r.1 + 1)))
        = ∏ r ∈ (Finset.range L.length).attach,
            ∏ c ∈ Finset.range (L.getD r.1 0),
              ((L.getD r.1 0 - c) + (L.filter (fun p ↦ c < p)).length - (r.1 + 1)) := by
          refine Finset.prod_congr rfl fun r _ ↦
            Finset.prod_attach (Finset.range (L.getD r.1 0))
              (fun c ↦ (L.getD r.1 0 - c) + (L.filter (fun p ↦ c < p)).length - (r.1 + 1))
      _ = _ :=
          Finset.prod_attach (Finset.range L.length)
            (fun r ↦ ∏ c ∈ Finset.range (L.getD r 0),
              ((L.getD r 0 - c) + (L.filter (fun p ↦ c < p)).length - (r + 1)))
  rw [hprod_attach,
    ← Finset.prod_sigma (Finset.range L.length) (fun r ↦ Finset.range (L.getD r 0))
      (fun p ↦ (L.getD p.1 0 - p.2) + (L.filter (fun q ↦ p.2 < q)).length - (p.1 + 1))]
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun x hx ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact (D.mem_cells (p.1, p.2)).mpr (D.mem_iff_lt_rowLen.mpr (by rw [hrow]; exact hp.2))
  · cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  · have hmem : x ∈ D := (D.mem_cells x).mp hx
    have hlt_row : x.2 < L.getD x.1 0 := by rw [← hrow]; exact D.mem_iff_lt_rowLen.mp hmem
    have hx1_lt : x.1 < L.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hlt_row; omega
    exact ⟨⟨x.1, x.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hx1_lt,
      Finset.mem_range.mpr hlt_row⟩, rfl⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hmem : (p.1, p.2) ∈ D := D.mem_iff_lt_rowLen.mpr (by rw [hrow]; exact hp.2)
    have hlt_col : p.1 < D.colLen p.2 := D.mem_iff_lt_colLen.mp hmem
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      ← hrow, ← hcol]
    have hlt_row : p.2 < D.rowLen p.1 := by rw [hrow]; exact hp.2
    dsimp only
    omega

/-- Exact bridge from `hookLengthProd ((κ.parts.sort (· ≥ ·)).map (2 * ·))` to the canonical
`YoungDiagram.hookLength` product of `YoungDiagram.ofPartition (doublePartition κ)`. -/
theorem hookLengthProd_eq_prod_youngDiagram_hookLength {f : ℕ} (κ : f.Partition) :
    hookLengthProd ((κ.parts.sort (· ≥ ·)).map (2 * ·)) =
      ∏ c ∈ (YoungDiagram.ofPartition (doublePartition κ)).cells,
        YoungDiagram.hookLength (YoungDiagram.ofPartition (doublePartition κ)) c := by
  rw [← sort_parts_doublePartition, hookLengthProd_sort_parts_eq_prod_youngDiagram_hookLength]

/-- Dimension `χ_{2κ}(1) = (2f)! / ∏_{(r,c) ∈ 2κ} h_{r,c}(2κ)` of the irreducible `S_{2f}`
representation indexed by `2κ`. -/
def chi2kOne {f : ℕ} (κ : f.Partition) : ℚ :=
  ((2 * f).factorial : ℚ) / (hookLengthProd ((κ.parts.sort (· ≥ ·)).map (2 * ·)) : ℚ)

theorem chi2kOne_def {f : ℕ} (κ : f.Partition) :
    chi2kOne κ =
      ((2 * f).factorial : ℚ) / (hookLengthProd ((κ.parts.sort (· ≥ ·)).map (2 * ·)) : ℚ) := by rfl

/-- Exact equality between `chi2kOne κ` and the canonical standard Young tableau count
`TauCeti.standardCount (YoungDiagram.ofPartition (doublePartition κ))`. -/
theorem chi2kOne_eq_standardCount {f : ℕ} (κ : f.Partition) :
    chi2kOne κ = (TauCeti.standardCount (YoungDiagram.ofPartition (doublePartition κ)) : ℚ) := by
  rw [chi2kOne_def, hookLengthProd_eq_prod_youngDiagram_hookLength, Nat.cast_prod,
    TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength,
    YoungDiagram.card_ofPartition]

/-- Exact equality between `chi2kOne κ` and the canonical Specht character degree
`TauCeti.spechtChar (doublePartition κ) 1` of the symmetric group `S_{2f}`. -/
theorem chi2kOne_eq_spechtChar_one {f : ℕ} (κ : f.Partition) :
    chi2kOne κ = (TauCeti.spechtChar (doublePartition κ) 1 : ℚ) := by
  rw [chi2kOne_eq_standardCount, TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]; simp

/-- Exact equality between `chi2kOne κ` and the identity-class entry of the canonical symmetric
group character table `TauCeti.symmetricCharacterTable (2 * f)`. -/
theorem chi2kOne_eq_symmetricCharacterTable_one {f : ℕ} (κ : f.Partition) :
    chi2kOne κ = (TauCeti.symmetricCharacterTable (2 * f) (doublePartition κ)
      ((TauCeti.partitionEquivConjClasses (2 * f)).symm (ConjClasses.mk 1)) : ℚ) := by
  rw [chi2kOne_eq_standardCount, TauCeti.symmetricCharacterTable_one,
    TauCeti.finrank_spechtModule]; simp

theorem chi2kOne_zero (κ : (0 : ℕ).Partition) : chi2kOne κ = 1 := by
  have hsub : Subsingleton (0 : ℕ).Partition := inferInstance
  rw [Subsingleton.elim κ (TauCeti.Nat.Partition.ones 0)]
  have hhk : hookLengthProd [] = 1 := by decide
  simp [chi2kOne, hhk]

theorem chi2kOne_one (κ : (1 : ℕ).Partition) : chi2kOne κ = 1 := by
  have hsub : Subsingleton (1 : ℕ).Partition := inferInstance
  rw [Subsingleton.elim κ (TauCeti.Nat.Partition.ones 1)]
  have hhk : hookLengthProd [2] = 2 := by decide
  simp [chi2kOne, Multiset.sort_singleton, hhk]

end HookDim

end Papers.arxiv_2410_13558
