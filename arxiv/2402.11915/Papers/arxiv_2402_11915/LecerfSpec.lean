module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.Lecerf

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Specialized Lecerf Theorem (`arXiv:2402.11915` §4, Theorem `thm:lecerf` Item 2)

This module proves Lecerf's specialized criterion (`thm_lecerf_spec`, `main.tex:479-481`),
identifying the solution space of $D_{\mathbf{a}, \sigma}$ with the linear span of the
indicator vectors $\delta_{S_{\mathbf{a}, r}}$ indexed by the irreducible factors of the
ray restriction $f_{\mathbf{a}}(x, y)$.

## Main results

* `thm_lecerf_spec`: basis characterization of the solution space of $D_{\mathbf{a}, \sigma}$.
-/

public section

namespace Papers.arxiv_2402_11915

/-- `bivToPS` commutes with finite products. -/
private lemma bivToPS_prod {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) K) :
    bivToPS (∏ r ∈ s, g r) = ∏ r ∈ s, bivToPS (g r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, bivToPS_eq_map, bivToPolyXY_eq_map, map_one,
      Polynomial.map_one, Polynomial.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, bivToPS_mul, ih]

/-- Partition of the Hensel roots of `h = restrictLine a f` induced by a factorization
`h = ∏ r, fs r` into irreducible factors. -/
private lemma partition_of_biv_factorization {K : Type*} [Field K] {d s : ℕ}
    {h : MvPolynomial (Fin 2) K} (hdeg : h.totalDegree = d) (hH : SatisfiesHypH h)
    {μ : Fin d → PowerSeries K}
    (hμ_inj : Function.Injective (fun i ↦ PowerSeries.constantCoeff (μ i)))
    (hμ_fac : bivToPS h = ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)))
    {fs : Fin s → MvPolynomial (Fin 2) K}
    (hfs_irr : ∀ r, Irreducible (fs r)) (hfs_prod : h = ∏ r : Fin s, fs r) :
    ∃ S : Fin s → Finset (Fin d),
      (∀ r i, i ∈ S r ↔ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs r)) ∧
      (∀ r, (S r).Nonempty) ∧
      (Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) ∧
      (∀ i : Fin d, ∃ r : Fin s, i ∈ S r) ∧
      (∀ r : Fin s, ∃ c : K, c ≠ 0 ∧
        bivToPS ((MvPolynomial.C c⁻¹ : MvPolynomial (Fin 2) K) * fs r) =
          ∏ i ∈ S r, (Polynomial.X - Polynomial.C (μ i)) ∧
        (finLastEquiv K 1 (MvPolynomial.C c⁻¹ * fs r)).Monic) := by
  classical
  let S : Fin s → Finset (Fin d) :=
    fun r ↦ Finset.univ.filter fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs r)
  have hprod_ps : (∏ r : Fin s, bivToPS (fs r)) =
    ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [← hμ_fac, hfs_prod, bivToPS_prod]
  -- Normalize each `fs r` to be monic in `y` by scaling by its nonzero constant leading `y`-coeff.
  have hmon_scale : ∀ r : Fin s, ∃ c : K, c ≠ 0 ∧
      (finLastEquiv K 1 (MvPolynomial.C c⁻¹ * fs r)).Monic := by
    intro r
    have hdvd : fs r ∣ h := by
      rw [hfs_prod]; exact Finset.dvd_prod_of_mem fs (Finset.mem_univ r)
    obtain ⟨q, hq⟩ := hdvd
    have hfin : finLastEquiv K 1 h = finLastEquiv K 1 (fs r) * finLastEquiv K 1 q := by
      rw [hq, map_mul]
    have hlc_mul : (finLastEquiv K 1 (fs r)).leadingCoeff * (finLastEquiv K 1 q).leadingCoeff =
      1 := by
      have hh_ne : finLastEquiv K 1 h ≠ 0 := hH.monic_y.ne_zero
      have h1 : finLastEquiv K 1 (fs r) ≠ 0 := fun h0 ↦ hh_ne (by rw [hfin, h0, zero_mul])
      have h2 : finLastEquiv K 1 q ≠ 0 := fun h0 ↦ hh_ne (by rw [hfin, h0, mul_zero])
      have hlc := congr_arg Polynomial.leadingCoeff hfin
      rw [hH.monic_y.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
      exact hlc.symm
    have hu_lc : IsUnit (finLastEquiv K 1 (fs r)).leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨_, hlc_mul⟩
    have hdeg0 : ((finLastEquiv K 1 (fs r)).leadingCoeff).totalDegree = 0 := by
      obtain ⟨v, hv⟩ := hu_lc.exists_right_inv
      have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu_lc.ne_zero hv_ne
      rw [hv, MvPolynomial.totalDegree_one] at hsum
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    set c : K := ((finLastEquiv K 1 (fs r)).leadingCoeff).coeff 0
    have hc_ne : c ≠ 0 := MvPolynomial.C_ne_zero.mp (hdeg0 ▸ hu_lc.ne_zero)
    refine ⟨c, hc_ne, ?_⟩
    have hC : finLastEquiv K 1 (MvPolynomial.C c⁻¹) = Polynomial.C (MvPolynomial.C c⁻¹) := by
      have hcomm := AlgEquiv.commutes (finLastEquiv K 1) c⁻¹
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
        (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
    rw [map_mul, hC, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hdeg0, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  choose c hc_ne hc_mon using hmon_scale
  let gm : Fin s → MvPolynomial (Fin 2) K := fun r ↦ MvPolynomial.C (c r)⁻¹ * fs r
  -- For each `i`, `(X - C (μ i))` divides `bivToPS (gm r)` iff `(bivToPS (gm r)).eval (μ i) = 0`.
  -- Moreover, at `x = 0`, `evalZeroY h = ∏ i, (y - λ̄_i)` has distinct roots `λ̄_i`, so each `i`
  -- divides a unique `evalZeroY (gm r)`, hence a unique `bivToPS (gm r)`.
  have hzero_prod : (∏ r : Fin s, evalZeroY (gm r)) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff (μ i))) := by
    have hprod_c : (∏ r : Fin s, c r) = 1 := by
      have hprod_gm : (∏ r : Fin s, gm r) = MvPolynomial.C (∏ r : Fin s, (c r)⁻¹) * h := by
        dsimp [gm]
        rw [Finset.prod_mul_distrib, map_prod, hfs_prod]
      have hmon_prod : (finLastEquiv K 1 (∏ r : Fin s, gm r)).Monic := by
        rw [map_prod]; exact Polynomial.monic_prod_of_monic _ _ fun r _ ↦ hc_mon r
      have hC_inv : finLastEquiv K 1 (MvPolynomial.C (∏ r : Fin s, (c r)⁻¹)) =
          Polynomial.C (MvPolynomial.C (∏ r : Fin s, (c r)⁻¹)) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv K 1) (∏ r : Fin s, (c r)⁻¹)
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
          (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      have hlc := hmon_prod.leadingCoeff
      rw [hprod_gm, map_mul, hC_inv, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hH.monic_y.leadingCoeff, mul_one] at hlc
      have hinv : (∏ r : Fin s, (c r)⁻¹) = 1 :=
        MvPolynomial.C_injective (Fin 1) K (by simpa using hlc)
      rw [Finset.prod_inv_distrib] at hinv
      exact inv_eq_one.mp hinv
    have hgm_prod : (∏ r : Fin s, gm r) = h := by
      dsimp [gm]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hprod_c, inv_one, map_one,
        one_mul, hfs_prod]
    have hmap0 := congr_arg (Polynomial.map PowerSeries.constantCoeff) hμ_fac
    rw [bivToPS_coeff_x_zero, Polynomial.map_prod] at hmap0
    calc (∏ r : Fin s, evalZeroY (gm r))
        = (∏ r : Fin s, (bivToPS (gm r)).map PowerSeries.constantCoeff) := by
          refine Finset.prod_congr rfl fun r _ ↦ (bivToPS_coeff_x_zero _).symm
      _ = (bivToPS (∏ r : Fin s, gm r)).map PowerSeries.constantCoeff := by
          rw [← Polynomial.map_prod, bivToPS_prod]
      _ = evalZeroY h := by rw [hgm_prod, bivToPS_coeff_x_zero]
      _ = ∏ i : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff (μ i))) := by
          simpa using hmap0
  have hgm_prod_ps : (∏ r : Fin s, bivToPS (gm r)) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
    have hprod_c : (∏ r : Fin s, c r) = 1 := by
      have hprod_gm : (∏ r : Fin s, gm r) = MvPolynomial.C (∏ r : Fin s, (c r)⁻¹) * h := by
        dsimp [gm]; rw [Finset.prod_mul_distrib, map_prod, hfs_prod]
      have hmon_prod : (finLastEquiv K 1 (∏ r : Fin s, gm r)).Monic := by
        rw [map_prod]; exact Polynomial.monic_prod_of_monic _ _ fun r _ ↦ hc_mon r
      have hC_inv : finLastEquiv K 1 (MvPolynomial.C (∏ r : Fin s, (c r)⁻¹)) =
          Polynomial.C (MvPolynomial.C (∏ r : Fin s, (c r)⁻¹)) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv K 1) (∏ r : Fin s, (c r)⁻¹)
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
          (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      have hlc := hmon_prod.leadingCoeff
      rw [hprod_gm, map_mul, hC_inv, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hH.monic_y.leadingCoeff, mul_one] at hlc
      have hinv : (∏ r : Fin s, (c r)⁻¹) = 1 :=
        MvPolynomial.C_injective (Fin 1) K (by simpa using hlc)
      rw [Finset.prod_inv_distrib] at hinv
      exact inv_eq_one.mp hinv
    have hgm_prod : (∏ r : Fin s, gm r) = h := by
      dsimp [gm]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hprod_c, inv_one, map_one,
        one_mul, hfs_prod]
    rw [← hμ_fac, ← hgm_prod, bivToPS_prod]
  have hmem_iff : ∀ r i, i ∈ S r ↔ (bivToPS (gm r)).eval (μ i) = 0 := by
    intro r i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.dvd_iff_isRoot,
      Polynomial.IsRoot]
    have hscale : bivToPS (gm r) = Polynomial.C (PowerSeries.C (c r)⁻¹) * bivToPS (fs r) := by
      dsimp [gm]
      rw [bivToPS_mul]
      congr 1
      rw [bivToPS_eq_map, bivToPolyXY_eq_map]
      have hcomm := AlgEquiv.commutes (finLastEquiv K 1) (c r)⁻¹
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
        (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
      have h1 : finLastEquiv K 1 (MvPolynomial.C (c r)⁻¹) =
          Polynomial.C (MvPolynomial.C (c r)⁻¹) := by
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      rw [h1]; simp
    rw [hscale, Polynomial.eval_mul, Polynomial.eval_C]
    have hne : PowerSeries.C (c r)⁻¹ ≠ (0 : PowerSeries K) := by
      intro h0
      have := congr_arg PowerSeries.constantCoeff h0
      simp [inv_ne_zero (hc_ne r)] at this
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hne
  -- Each `μ i` is a root of some `gm r` (since `PowerSeries K` is an integral domain),
  -- and at most one `gm r` (since `evalZeroY h` has no repeated roots).
  have hcover : ∀ i : Fin d, ∃ r : Fin s, i ∈ S r := by
    intro i
    have hev : (∏ r : Fin s, (bivToPS (gm r)).eval (μ i)) = 0 := by
      rw [← Polynomial.eval_prod, hgm_prod_ps, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp hev
    exact ⟨r, (hmem_iff r i).mpr hr⟩
  have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hr1 : (evalZeroY (gm r₁)).eval (PowerSeries.constantCoeff (μ i)) = 0 := by
      have h1 := congr_arg PowerSeries.constantCoeff ((hmem_iff r₁ i).mp hi₁)
      rw [← Polynomial.eval_map_apply, bivToPS_coeff_x_zero, map_zero] at h1
      exact h1
    have hr2 : (evalZeroY (gm r₂)).eval (PowerSeries.constantCoeff (μ i)) = 0 := by
      have h2 := congr_arg PowerSeries.constantCoeff ((hmem_iff r₂ i).mp hi₂)
      rw [← Polynomial.eval_map_apply, bivToPS_coeff_x_zero, map_zero] at h2
      exact h2
    -- Then `(X - C λ̄_i)^2` divides `evalZeroY h = ∏ j, (X - C λ̄_j)`, impossible!
    have hd1 : (Polynomial.X -
      Polynomial.C (PowerSeries.constantCoeff (μ i))) ∣ evalZeroY (gm r₁) :=
      Polynomial.dvd_iff_isRoot.mpr hr1
    have hd2 : (Polynomial.X -
      Polynomial.C (PowerSeries.constantCoeff (μ i))) ∣ evalZeroY (gm r₂) :=
      Polynomial.dvd_iff_isRoot.mpr hr2
    have hprod_dvd : (evalZeroY (gm r₁)) * (evalZeroY (gm r₂)) ∣
        ∏ j : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff (μ j))) := by
      rw [← hzero_prod]
      have hpair : ({r₁, r₂} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ evalZeroY (gm r)) hpair
      rwa [Finset.prod_pair hne] at this
    have hsq : (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff (μ i))) ^ 2 ∣
        ∏ j : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff (μ j))) := by
      rw [sq]
      exact (mul_dvd_mul hd1 hd2).trans hprod_dvd
    obtain ⟨q, hq⟩ := hsq
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), sq, mul_assoc] at hq
    have hcancel :=
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (PowerSeries.constantCoeff (μ i))) hq
    have hev0 := congr_arg (Polynomial.eval (PowerSeries.constantCoeff (μ i))) hcancel
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_mul, Polynomial.eval_prod] at hev0
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hev0
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    exact hji (hμ_inj hj0.symm)
  -- Each `bivToPS (gm r)` equals `∏ i ∈ S r, (X - C (μ i))`!
  have hdvd_s : ∀ (r' : Fin s) (T : Finset (Fin d)), T ⊆ S r' →
      (∏ i ∈ T, (Polynomial.X - Polynomial.C (μ i))) ∣ bivToPS (gm r') := by
    intro r' T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.prod_insert hi]
      have hdvd_i : (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (gm r') :=
        Polynomial.dvd_iff_isRoot.mpr ((hmem_iff r' i).mp (hT (Finset.mem_insert_self i T)))
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (μ i))
          (∏ j ∈ T, (Polynomial.X - Polynomial.C (μ j))) := by
        refine IsCoprime.prod_right fun j hj ↦ ?_
        have hne : PowerSeries.constantCoeff (μ i - μ j) ≠ 0 := by
          rw [map_sub, sub_ne_zero]
          intro heq; exact hi (hμ_inj heq ▸ hj)
        have hu : IsUnit (μ i - μ j) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
        obtain ⟨u, hu_eq⟩ := hu
        let uinv : PowerSeries K := ↑(u⁻¹)
        refine ⟨-Polynomial.C uinv, Polynomial.C uinv, ?_⟩
        calc -Polynomial.C uinv * (Polynomial.X - Polynomial.C (μ i)) +
              Polynomial.C uinv * (Polynomial.X - Polynomial.C (μ j))
            = Polynomial.C (uinv * (μ i - μ j)) := by simp only [map_mul, map_sub]; ring
          _ = 1 := by
              rw [← hu_eq]
              have : uinv * (u : PowerSeries K) = 1 := by
                simp only [uinv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
              rw [this, map_one]
      exact hcop.mul_dvd hdvd_i (ih (fun x hx ↦ hT (Finset.mem_insert_of_mem hx)))
  have hfac_gm : ∀ r : Fin s,
      bivToPS (gm r) = ∏ i ∈ S r, (Polynomial.X - Polynomial.C (μ i)) := by
    intro r
    have hmon_gm : ∀ r' : Fin s, (bivToPS (gm r')).Monic := fun r' ↦ ((hc_mon r').map _).map _
    have hdeg_le : ∀ r', (S r').card ≤ (bivToPS (gm r')).natDegree := by
      intro r'
      have hdvd := hdvd_s r' (S r') (Finset.Subset.refl _)
      have hle := Polynomial.natDegree_le_of_dvd hdvd (hmon_gm r').ne_zero
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at hle
      simpa using hle
    -- Sum of `(S r').card` equals `d`, and sum of `(bivToPS (gm r')).natDegree` equals `d`,
    -- so equality holds for every `r'`!
    have hsum_card : (∑ r' : Fin s, (S r').card) = d := by
      rw [← Finset.card_biUnion (fun r₁ _ r₂ _ h ↦ hdisj h)]
      have hunion : Finset.univ.biUnion S = Finset.univ := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hcover i
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hsum_deg : (∑ r' : Fin s, (bivToPS (gm r')).natDegree) = d := by
      rw [← Polynomial.natDegree_prod_of_monic _ _ fun r' _ ↦ hmon_gm r',
        hgm_prod_ps, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hdeg_eq : (S r).card = (bivToPS (gm r)).natDegree := by
      by_contra hne
      have hlt : (S r).card < (bivToPS (gm r)).natDegree := lt_of_le_of_ne (hdeg_le r) hne
      have hsum_lt : (∑ r' : Fin s, (S r').card) < ∑ r' : Fin s, (bivToPS (gm r')).natDegree :=
        Finset.sum_lt_sum (fun r' _ ↦ hdeg_le r') ⟨r, Finset.mem_univ r, hlt⟩
      omega
    obtain ⟨q, hq⟩ := hdvd_s r (S r) (Finset.Subset.refl _)
    have hmon_p : (∏ i ∈ S r, (Polynomial.X - Polynomial.C (μ i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hmon_g : (bivToPS (gm r)).Monic := hmon_gm r
    have hq_ne : q ≠ 0 := fun h0 ↦ hmon_g.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hm := hmon_p.natDegree_mul' hq_ne
      rw [← hq, ← hdeg_eq,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at hm
      simp at hm
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [hmon_g.leadingCoeff, Polynomial.leadingCoeff_mul', hmon_p.leadingCoeff, one_mul] at hlc
      · exact hlc.symm
      · rw [hmon_p.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
      rw [this, map_one]
    simpa [hq1] using hq
  have hne : ∀ r : Fin s, (S r).Nonempty := by
    intro r
    have hu_c : IsUnit (MvPolynomial.C (c r)⁻¹ : MvPolynomial (Fin 2) K) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (hc_ne r))).map MvPolynomial.C
    have hgm_irr : Irreducible (gm r) := by
      obtain ⟨u, hu⟩ := hu_c
      exact (Associated.irreducible ⟨u, by dsimp [gm]; rw [hu, mul_comm]⟩) (hfs_irr r)
    have hgm_dvd : gm r ∣ h := by
      have hdvd : fs r ∣ h := by rw [hfs_prod]; exact Finset.dvd_prod_of_mem fs (Finset.mem_univ r)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨MvPolynomial.C (c r) * q, ?_⟩
      dsimp [gm]
      rw [hq]
      symm
      calc MvPolynomial.C (c r)⁻¹ * fs r * (MvPolynomial.C (c r) * q)
          = MvPolynomial.C ((c r)⁻¹ * c r) * (fs r * q) := by rw [map_mul]; ring
        _ = fs r * q := by rw [inv_mul_cancel₀ (hc_ne r), map_one, one_mul]
    have hprop := monic_biv_factor_properties hH hdeg hgm_dvd (hc_mon r)
    have hdeg_pos : 1 ≤ (gm r).totalDegree := by
      by_contra h0
      have hdeg0 : (gm r).totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
      have hne0 : (gm r).coeff 0 ≠ 0 := MvPolynomial.C_ne_zero.mp (hdeg0 ▸ hgm_irr.ne_zero)
      exact hgm_irr.not_isUnit (hdeg0.symm ▸ (isUnit_iff_ne_zero.mpr hne0).map MvPolynomial.C)
    have hcard_pos : 0 < (S r).card := by
      have h1 := congr_arg Polynomial.natDegree (hfac_gm r)
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
        bivToPS_eq_map, hprop.2.1.natDegree_map, hprop.2.2] at h1
      simp at h1
      omega
    exact Finset.card_pos.mp hcard_pos
  exact ⟨S, fun r i ↦ by simp [S], hne, hdisj, hcover, fun r ↦ ⟨c r, hc_ne r, hfac_gm r, hc_mon r⟩⟩

/-- Theorem 4.3, Item 2 (`thm:lecerf`, `main.tex:479-481`): under Hypothesis (H) and
$\mathrm{char}(\mathbb{K}) = 0$ or $> d(d-1)$ with $\sigma \ge 2d$, the indicator vectors
$\delta_{S_{\mathbf{a}, 1}}, \dots, \delta_{S_{\mathbf{a}, s}}$ of the irreducible factors of
$f_{\mathbf{a}}(x, y) = f(a_1 x, \dots, a_n x, y)$ form a $\mathbb{K}$-basis of the solution
space of $D_{\mathbf{a}, \sigma}$. -/
theorem thm_lecerf_spec {K : Type*} [Field K] [IsAlgClosed K] {n d σ s : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hdeg : f.totalDegree = d) (hH : SatisfiesHypH f)
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K) (hσ : 2 * d ≤ σ)
    {lam : Fin d → MvPowerSeries (Fin n) K}
    (hlam_inj : Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lam i)))
    (hlam_fac : toMvPowerSeriesPoly f = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)))
    (a : Fin n → K) {fs : Fin s → MvPolynomial (Fin 2) K}
    (hfs_irr : ∀ r, Irreducible (fs r)) (hfs_prod : restrictLine a f = ∏ r : Fin s, fs r) :
    let μ : Fin d → PowerSeries K := fun i ↦ evalRay a (substRay (lam i))
    let S : Fin s → Finset (Fin d) :=
      fun r ↦ @Finset.filter (Fin d)
        (fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs r))
        (Classical.decPred _) Finset.univ
    (∀ r, (S r).Nonempty) ∧
    (Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) ∧
    LinearIndependent K (fun r : Fin s ↦ (indicatorVec (S r) : Fin d → K)) ∧
    ∀ ℓ : Fin d → K,
      IsLecerfSolSpec lam σ a ℓ ↔
        ∃ c : Fin s → K, ℓ = ∑ r : Fin s, c r • (indicatorVec (S r) : Fin d → K) := by
  classical
  intro μ S
  let h := restrictLine a f
  have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
  have hμ_fac : bivToPS h = ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlam_fac, Polynomial.map_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [μ]
  have hμ_const : ∀ i : Fin d,
      PowerSeries.constantCoeff (μ i) = MvPowerSeries.constantCoeff (lam i) := by
    intro i
    dsimp only [μ]
    rw [evalRay_eq_map, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_substRay, MvPolynomial.eval_C]
  have hμ_inj : Function.Injective (fun i ↦ PowerSeries.constantCoeff (μ i)) := by
    intro i j hij
    dsimp only at hij
    rw [hμ_const, hμ_const] at hij
    exact hlam_inj hij
  have hh_eval0 : evalZeroY h = evalZeroY f := by
    have h1 := congr_arg (Polynomial.map PowerSeries.constantCoeff) hμ_fac
    rw [bivToPS_coeff_x_zero, Polynomial.map_prod] at h1
    have h2 := congr_arg (Polynomial.map MvPowerSeries.constantCoeff) hlam_fac
    have h2' : (toMvPowerSeriesPoly f).map MvPowerSeries.constantCoeff = evalZeroY f := by
      rw [toMvPowerSeriesPoly_eq_map, evalZeroY_eq_map_finLastEquiv, Polynomial.map_map]
      congr 1; apply MvPolynomial.ringHom_ext <;> simp
    rw [h2', Polynomial.map_prod] at h2
    rw [h1, h2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [hμ_const]
  have hh_deg : h.totalDegree = d := by
    apply le_antisymm (hdeg ▸ totalDegree_restrictLine_le a f)
    have hdegy : d ≤ (finLastEquiv K 1 h).natDegree := by
      have hmon_ps : (bivToPS h).Monic := by
        rw [hμ_fac]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdeg_ps : (bivToPS h).natDegree = d := by
        rw [hμ_fac, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      rw [← hdeg_ps, bivToPS_eq_finLast]
      exact Polynomial.natDegree_map_le
    rw [natDegree_finLastEquiv] at hdegy
    exact hdegy.trans (MvPolynomial.degreeOf_le_totalDegree h (Fin.last 1))
  have hh_monic : (finLastEquiv K 1 h).Monic := by
    have hdeg_fin : (finLastEquiv K 1 h).natDegree = d := by
      apply le_antisymm
      · rw [natDegree_finLastEquiv, ← hh_deg]; exact MvPolynomial.degreeOf_le_totalDegree _ _
      · have hdeg_ps : (bivToPS h).natDegree = d := by
          rw [hμ_fac, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
          simp
        rw [← hdeg_ps, bivToPS_eq_finLast]; exact Polynomial.natDegree_map_le
    have hlc_eq : ((finLastEquiv K 1 h).coeff d).totalDegree = 0 := by
      by_cases hc0 : (finLastEquiv K 1 h).coeff d = 0
      · rw [hc0, MvPolynomial.totalDegree_zero]
      · have := totalDegree_coeff_finLastEquiv_add_le h d hc0
        rw [hh_deg] at this; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hlc_eq
    have hev_lc : MvPolynomial.eval 0 ((finLastEquiv K 1 h).coeff d) = 1 := by
      have h1 : (evalZeroY h).coeff d = 1 := by
        rw [hh_eval0]
        have hmon0 : (evalZeroY f).Monic := hH.monic_y.map _
        have hdeg0 : (evalZeroY f).natDegree = d := by
          rw [evalZeroY_eq_map_finLastEquiv, hH.monic_y.natDegree_map, natDegree_finLastEquiv,
            hH.degreeOf_y_eq_totalDegree, hdeg]
        rw [← hdeg0]; exact hmon0.leadingCoeff
      simpa [evalZeroY_eq_map_finLastEquiv, Polynomial.coeff_map] using h1
    rw [hlc_eq, MvPolynomial.eval_C] at hev_lc
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_fin, hlc_eq, hev_lc, map_one]
  have hh_H : SatisfiesHypH h :=
    ⟨by rw [hh_deg]; exact hd1, hh_monic, by
      rw [← natDegree_finLastEquiv, hh_deg]
      have hdeg0 : (evalZeroY h).natDegree = d := by
        rw [hh_eval0, evalZeroY_eq_map_finLastEquiv, hH.monic_y.natDegree_map,
          natDegree_finLastEquiv, hH.degreeOf_y_eq_totalDegree, hdeg]
      rw [← hdeg0, evalZeroY_eq_map_finLastEquiv, hh_monic.natDegree_map],
    by rw [hh_eval0]; exact hH.resultant_ne_zero⟩
  obtain ⟨S', hS'_iff, hS_ne, hS_disj, hS_cov, hS_mon⟩ :=
    partition_of_biv_factorization hh_deg hh_H hμ_inj hμ_fac hfs_irr hfs_prod
  have hS_eq : S' = S := by
    funext r; ext i; simp [S, hS'_iff]
  rw [hS_eq] at hS_ne hS_disj hS_cov hS_mon
  choose sc hsc_ne hsc_fac hsc_mon using hS_mon
  let gm : Fin s → MvPolynomial (Fin 2) K := fun r ↦ MvPolynomial.C (sc r)⁻¹ * fs r
  have hli := linearIndependent_indicatorVec (R := K) S hS_ne hS_disj
  refine ⟨hS_ne, hS_disj, hli, fun ℓ ↦ ?_⟩
  let h_f : Fin d → Polynomial (PowerSeries K) := fun i ↦ Polynomial.X - Polynomial.C (μ i)
  let hhat : Fin d → Polynomial (PowerSeries K) := fun i ↦ ∏ j ∈ Finset.univ.erase i, h_f j
  -- Relate `eval a (lecerfEntryPoly lam σ r i)` to `hhat i` and `h_f i`.
  have heval_entry : ∀ (r : LecerfEqIdx d σ) (i : Fin d),
      MvPolynomial.eval a (lecerfEntryPoly lam σ r i) = match r with
        | Sum.inl p => xyCoeff (hhat i * (h_f i).derivative) p.1.1 p.1.2
        | Sum.inr p => xyCoeff (hhat i * derivX (h_f i)) p.1.1 p.1.2 := by
    intro r i
    have hmap_gf : ∀ j, (gFactor lam j).map (evalRay a) = h_f j := fun j ↦ by
      simp [gFactor_eq_X_sub_C, h_f, μ]
    have hmap_gc : (gCofactor lam i).map (evalRay a) = hhat i := by
      simp [gCofactor_eq_prod, hhat, Polynomial.map_prod, hmap_gf]
    have hxy_eval : ∀ (P : Polynomial (PowerSeries (MvPolynomial (Fin n) K))) (j k : ℕ),
        MvPolynomial.eval a (xyCoeff P j k) = xyCoeff (P.map (evalRay a)) j k := by
      intro P j k
      simp [xyCoeff_eq_coeff, evalRay_eq_map, Polynomial.coeff_map, PowerSeries.coeff_map]
    rcases r with ⟨⟨j, k⟩, _⟩ | ⟨⟨j, k⟩, _⟩
    · simp only [lecerfEntryPoly_inl, hxy_eval, Polynomial.map_mul, hmap_gc]
      rw [← Polynomial.derivative_map, hmap_gf]
    · simp only [lecerfEntryPoly_inr, hxy_eval, Polynomial.map_mul, hmap_gc]
      have hdx : (derivX (gFactor lam i)).map (evalRay a) = derivX (h_f i) := by
        rw [← hmap_gf i]
        exact map_derivX (MvPolynomial.eval a) (gFactor lam i)
      rw [hdx]
  -- Forward direction: each `indicatorVec (S r)` solves `D_{a, σ}`.
  have hind_sol : ∀ r : Fin s, IsLecerfSolSpec lam σ a (indicatorVec (S r)) := by
    intro r eqIdx
    have hq_biv : ∃ q : MvPolynomial (Fin 2) K,
        (gm r).totalDegree + q.totalDegree ≤ d ∧
        bivToPS q = ∏ i ∈ Finset.univ \ S r, h_f i := by
      refine ⟨∏ t ∈ Finset.univ.erase r, gm t, ?_, ?_⟩
      · have hprod_all : gm r * (∏ t ∈ Finset.univ.erase r, gm t) = ∏ t : Fin s, gm t :=
          Finset.mul_prod_erase _ _ (Finset.mem_univ r)
        have hgm_prod_h : (∏ t : Fin s, gm t) = h := by
          have h1 : bivToPS (∏ t : Fin s, gm t) = bivToPS h := by
            rw [bivToPS_prod, hμ_fac]
            calc (∏ t : Fin s, bivToPS (gm t))
                = ∏ t : Fin s, ∏ i ∈ S t, h_f i := Finset.prod_congr rfl fun t _ ↦ hsc_fac t
              _ = ∏ i ∈ Finset.univ.biUnion S, h_f i :=
                  (Finset.prod_biUnion (fun r₁ _ r₂ _ hne ↦ hS_disj hne)).symm
              _ = ∏ i : Fin d, h_f i := by
                  congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                    iff_true]; exact hS_cov i
          have hinj : Function.Injective (bivToPS (K := K)) := by
            intro p q hpq
            apply bivRingEquiv.injective
            apply Polynomial.map_injective Polynomial.coeToPowerSeries.ringHom
            · intro u v huv; ext m
              simpa using congr_arg (PowerSeries.coeff m) huv
            · exact hpq
          exact hinj h1
        have hh_ne : h ≠ 0 := by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hh_deg; omega
        have hgm_ne : gm r ≠ 0 := fun h0 ↦ hh_ne (by rw [← hgm_prod_h, ← hprod_all, h0, zero_mul])
        have hq_ne : (∏ t ∈ Finset.univ.erase r, gm t) ≠ 0 :=
          fun h0 ↦ hh_ne (by rw [← hgm_prod_h, ← hprod_all, h0, mul_zero])
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hgm_ne hq_ne, hprod_all, hgm_prod_h, hh_deg]
      · rw [bivToPS_prod]
        calc (∏ t ∈ Finset.univ.erase r, bivToPS (gm t))
            = ∏ t ∈ Finset.univ.erase r, ∏ i ∈ S t, h_f i :=
              Finset.prod_congr rfl fun t _ ↦ hsc_fac t
          _ = ∏ i ∈ (Finset.univ.erase r).biUnion S, h_f i :=
              (Finset.prod_biUnion (fun r₁ _ r₂ _ hne ↦ hS_disj hne)).symm
          _ = ∏ i ∈ Finset.univ \ S r, h_f i := by
              congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_sdiff, true_and]
              constructor
              · rintro ⟨t, htr, hit⟩ hir
                exact Finset.disjoint_left.mp (hS_disj htr) hit hir
              · intro hni
                obtain ⟨t, hit⟩ := hS_cov i
                exact ⟨t, fun htr ↦ hni (htr ▸ hit), hit⟩
    obtain ⟨q, hq_deg, hq_ps⟩ := hq_biv
    have hsplit_cof : ∀ i ∈ S r,
        hhat i = bivToPS q * ∏ j ∈ (S r).erase i, h_f j := by
      intro i hi
      rw [hq_ps, ← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_sdiff.mp hj1).2 (Finset.erase_subset i (S r) hj2))]
      dsimp [hhat]
      congr 1; ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
        true_and]
      by_cases hj : j ∈ S r
      · simp [hj, eq_comm]
      · exact ⟨fun _ ↦ Or.inl hj, fun _ h ↦ hj (h ▸ hi)⟩
    rcases eqIdx with ⟨⟨j, k⟩, _, hd_le, _⟩ | ⟨⟨j, k⟩, _, _, hd_le, _⟩
    · simp only [heval_entry, indicatorVec_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← xyCoeff_sum]
      have hprod_sum : (∑ i ∈ S r, hhat i * (h_f i).derivative) =
          bivToPS q * (bivToPS (gm r)).derivative := by
        rw [hsc_fac r, Polynomial.derivative_prod_finset, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsplit_cof i hi, mul_assoc]
      rw [hprod_sum]
      exact (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) hd_le).1
    · simp only [heval_entry, indicatorVec_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← xyCoeff_sum]
      have hprod_sum : (∑ i ∈ S r, hhat i * derivX (h_f i)) =
          bivToPS q * derivX (bivToPS (gm r)) := by
        rw [hsc_fac r, derivX_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsplit_cof i hi, mul_assoc]
      rw [hprod_sum]
      exact (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) hd_le).2
  constructor
  · -- Backward (spanning) direction: `IsLecerfSolSpec lam σ a ℓ → ℓ ∈ span {δ_{S r}}`.
    intro hsol
    -- Handle `d = 1` directly.
    by_cases hd2 : d < 2
    · have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      obtain ⟨r₀, hr₀⟩ := hS_cov 0
      refine ⟨fun r ↦ if r = r₀ then ℓ 0 else 0, ?_⟩
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r₀]
      · simp [indicatorVec_apply, hr₀]
      · intro r _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ r₀) h'
    push Not at hd2
    -- Define `H` and `G` in `K[[x]][y]` and their degree-`≤ d - 1` truncations `H₀, G₀ ∈ K[x, y]`.
    let H : Polynomial (PowerSeries K) :=
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * (h_f i).derivative)
    let G : Polynomial (PowerSeries K) :=
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i))
    let H₀ : MvPolynomial (Fin 2) K := truncBiv d H
    let G₀ : MvPolynomial (Fin 2) K := truncBiv d G
    let H₁ : Polynomial (PowerSeries K) := H - bivToPS H₀
    let G₁ : Polynomial (PowerSeries K) := G - bivToPS G₀
    -- `y`-degrees of `H` and `G` are `≤ d - 1`.
    have hH_ydeg : ∀ k, d ≤ k → H.coeff k = 0 := by
      intro k hk
      dsimp [H]
      change Polynomial.lcoeff _ k (∑ i : Fin d, _) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * (h_f i).derivative)).coeff k = 0
      rw [Polynomial.coeff_C_mul, show (h_f i).derivative = 1 by simp [h_f], mul_one]
      have hdeg_hat : (hhat i).natDegree = d - 1 := by
        dsimp [hhat]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [h_f]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hG_ydeg : ∀ k, d ≤ k → G.coeff k = 0 := by
      intro k hk
      dsimp [G]
      change Polynomial.lcoeff _ k (∑ i : Fin d, _) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i))).coeff k = 0
      rw [Polynomial.coeff_C_mul, show derivX (h_f i) =
        -Polynomial.C (PowerSeries.derivative (μ i)) by simp [h_f],
        show hhat i * -Polynomial.C (PowerSeries.derivative (μ i)) =
          -(Polynomial.C (PowerSeries.derivative (μ i)) * hhat i) by ring,
        Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      have hdeg_hat : (hhat i).natDegree = d - 1 := by
        dsimp [hhat]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [h_f]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero, mul_zero]
    have hxy_H : ∀ j k, xyCoeff H j k =
        ∑ i : Fin d, xyCoeff (hhat i * (h_f i).derivative) j k * ℓ i := by
      intro j k
      dsimp [H]
      rw [xyCoeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xyCoeff_eq_coeff, Polynomial.coeff_C_mul, PowerSeries.coeff_C_mul, mul_comm]
    have hxy_G : ∀ j k, xyCoeff G j k =
        ∑ i : Fin d, xyCoeff (hhat i * derivX (h_f i)) j k * ℓ i := by
      intro j k
      dsimp [G]
      rw [xyCoeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xyCoeff_eq_coeff, Polynomial.coeff_C_mul, PowerSeries.coeff_C_mul, mul_comm]
    -- Vanishing of `H₁` for `j + k ≤ σ - 1`, and of `G₁` for `j ≤ σ - 2 ∧ j + k ≤ σ - 1`.
    have hH₁_zero : ∀ j k, j + k ≤ σ - 1 → xyCoeff H₁ j k = 0 := by
      intro j k hjk
      dsimp [H₁]
      rw [xyCoeff_eq_coeff, Polynomial.coeff_sub, map_sub]
      change xyCoeff H j k - xyCoeff (bivToPS H₀) j k = 0
      rw [xyCoeff_bivToPS_truncBiv]
      by_cases hlt : j + k < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, sub_zero]
        by_cases hk : k ≤ d - 1
        · have heq := hsol (Sum.inl ⟨(j, k), hk, by omega, hjk⟩)
          simp only [heval_entry] at heq
          rw [hxy_H, heq]
        · rw [xyCoeff_eq_coeff, hH_ydeg k (by omega), map_zero]
    have hG₁_zero : ∀ j k, j ≤ σ - 2 → j + k ≤ σ - 1 → xyCoeff G₁ j k = 0 := by
      intro j k hj hjk
      dsimp [G₁]
      rw [xyCoeff_eq_coeff, Polynomial.coeff_sub, map_sub]
      change xyCoeff G j k - xyCoeff (bivToPS G₀) j k = 0
      rw [xyCoeff_bivToPS_truncBiv]
      by_cases hlt : j + k < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, sub_zero]
        by_cases hk : k ≤ d - 1
        · have heq := hsol (Sum.inr ⟨(j, k), hk, hj, by omega, hjk⟩)
          simp only [heval_entry] at heq
          rw [hxy_G, heq]
        · rw [xyCoeff_eq_coeff, hG_ydeg k (by omega), map_zero]
    -- Closedness PDE holds identically for `(G₀, H₀)`!
    have hΔ_zero : bivToPS h * ((bivToPS G₀).derivative - derivX (bivToPS H₀)) =
        bivToPS G₀ * (bivToPS h).derivative - bivToPS H₀ * derivX (bivToPS h) := by
      let Δ := bivToPS h * ((bivToPS G₀).derivative - derivX (bivToPS H₀)) -
        (bivToPS G₀ * (bivToPS h).derivative - bivToPS H₀ * derivX (bivToPS h))
      suffices hΔ0 : Δ = 0 from sub_eq_zero.mp hΔ0
      ext k j
      rw [Polynomial.coeff_zero, map_zero]
      change xyCoeff Δ j k = 0
      by_cases hbig : 2 * d - 2 < j + k
      · -- Every term in `Δ` has total degree `≤ 2 * d - 2`, so `xyCoeff Δ j k = 0`.
        have hG0_deg : G₀.totalDegree ≤ d - 1 := totalDegree_truncBiv_le hd1 G
        have hH0_deg : H₀.totalDegree ≤ d - 1 := totalDegree_truncBiv_le hd1 H
        have ht1 : xyCoeff (bivToPS h * (bivToPS G₀).derivative) j k = 0 :=
          (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) (by omega : 2 * d - 1 ≤ j + k)).1
        have ht2 : xyCoeff (bivToPS h * derivX (bivToPS H₀)) j k = 0 :=
          (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) (by omega : 2 * d - 1 ≤ j + k)).2
        have ht3 : xyCoeff (bivToPS G₀ * (bivToPS h).derivative) j k = 0 :=
          (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) (by omega : 2 * d - 1 ≤ j + k)).1
        have ht4 : xyCoeff (bivToPS H₀ * derivX (bivToPS h)) j k = 0 :=
          (xyCoeff_bivToPS_mul_deriv_eq_zero (by omega) (by omega : 2 * d - 1 ≤ j + k)).2
        have hΔ_exp : Δ = bivToPS h * (bivToPS G₀).derivative - bivToPS h * derivX (bivToPS H₀) -
            (bivToPS G₀ * (bivToPS h).derivative - bivToPS H₀ * derivX (bivToPS h)) := by
          dsimp [Δ]; ring
        rw [hΔ_exp]
        simp only [xyCoeff_eq_coeff, Polynomial.coeff_sub, map_sub] at ht1 ht2 ht3 ht4 ⊢
        rw [ht1, ht2, ht3, ht4]; ring
      · -- For `j + k ≤ 2 * d - 2`, rewrite `Δ` in terms of `G₁, H₁` via `closedness_identity`.
        have hclosed := closedness_identity μ ℓ
        dsimp only at hclosed
        rw [← hμ_fac] at hclosed
        have hG_eq : bivToPS G₀ = G - G₁ := by dsimp [G₁]; ring
        have hH_eq : bivToPS H₀ = H - H₁ := by dsimp [H₁]; ring
        have hΔ_tail : Δ = -(bivToPS h * (G₁.derivative - derivX H₁) -
            (G₁ * (bivToPS h).derivative - H₁ * derivX (bivToPS h))) := by
          dsimp [Δ]
          rw [hG_eq, hH_eq, Polynomial.derivative_sub, derivX_sub]
          linear_combination hclosed
        rw [hΔ_tail]
        have hmul_zero : ∀ P Q : Polynomial (PowerSeries K),
            (∀ j' k', j' + k' ≤ 2 * d - 2 → xyCoeff Q j' k' = 0) →
            xyCoeff (P * Q) j k = 0 := by
          intro P Q hQ
          rw [xyCoeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
          have hab' : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
          have hcd' : cd.1 + cd.2 = j := Finset.mem_antidiagonal.mp hcd
          rw [hQ cd.2 ab.2 (by omega), mul_zero]
        have h1 : xyCoeff (bivToPS h * G₁.derivative) j k = 0 :=
          hmul_zero _ _ fun j' k' h' ↦ by
            rw [xyCoeff_derivative]
            rw [hG₁_zero j' (k' + 1) (by omega) (by omega), zero_mul]
        have h2 : xyCoeff (bivToPS h * derivX H₁) j k = 0 :=
          hmul_zero _ _ fun j' k' h' ↦ by
            rw [xyCoeff_derivX]
            rw [hH₁_zero (j' + 1) k' (by omega), zero_mul]
        have h3 : xyCoeff ((bivToPS h).derivative * G₁) j k = 0 :=
          hmul_zero _ _ fun j' k' h' ↦ hG₁_zero j' k' (by omega) (by omega)
        have h4 : xyCoeff (derivX (bivToPS h) * H₁) j k = 0 :=
          hmul_zero _ _ fun j' k' h' ↦ hH₁_zero j' k' (by omega)
        have hrew : -(bivToPS h * (G₁.derivative - derivX H₁) -
            (G₁ * (bivToPS h).derivative - H₁ * derivX (bivToPS h))) =
            -(bivToPS h * G₁.derivative - bivToPS h * derivX H₁ -
              ((bivToPS h).derivative * G₁ - derivX (bivToPS h) * H₁)) := by ring
        rw [hrew]
        simp only [xyCoeff_eq_coeff, Polynomial.coeff_neg, Polynomial.coeff_sub, map_neg,
          map_sub] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]; ring
    -- For each irreducible factor `gm r`, show `∃ c_r : K, ∀ j ∈ S r, ℓ j = c_r`!
    have hconst_on_factor : ∀ r : Fin s, ∃ cr : K, ∀ j ∈ S r, ℓ j = cr := by
      intro r
      obtain ⟨i, hi⟩ := hS_ne r
      let A : PowerSeries K := (bivToPS H₀).eval (μ i)
      let B : PowerSeries K := (bivToPS h).derivative.eval (μ i)
      -- `B` is a unit in `K[[x]]` because `h(0, y)` has simple root `μ_i(0)`.
      have hB_const_ne : PowerSeries.constantCoeff B ≠ 0 := by
        have hdh : (bivToPS h).derivative.eval (μ i) = (hhat i).eval (μ i) := by
          rw [hμ_fac, Polynomial.derivative_prod_finset]
          change (Polynomial.evalRingHom (μ i)) (∑ a : Fin d, _) = _
          rw [map_sum, Finset.sum_eq_single i]
          · simp [h_f, hhat, Polynomial.eval_prod]
          · intro j _ hji
            change ((∏ b ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ b))) *
              (Polynomial.X - Polynomial.C (μ j)).derivative).eval (μ i) = 0
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            have : (∏ m ∈ Finset.univ.erase j, (h_f m).eval (μ i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
                (by simp [h_f])
            rw [this, zero_mul]
          · intro h'; exact absurd (Finset.mem_univ i) h'
        dsimp only [B]
        rw [hdh, show (hhat i).eval (μ i) = ∏ j ∈ Finset.univ.erase i, (h_f j).eval (μ i) from
          Polynomial.eval_prod _ _ _, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [h_f, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub]
        exact sub_ne_zero.mpr (fun heq ↦ hji (hμ_inj heq.symm))
      obtain ⟨uB, huB⟩ :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB_const_ne)
      let Binv : PowerSeries K := ↑(uB⁻¹)
      have hBBinv : B * Binv = 1 := by
        rw [← huB]; simp only [Binv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      let u : PowerSeries K := A * Binv
      -- Differentiate `hΔ_zero` wrt `y` and evaluate at `μ i` to get `u' = 0`!
      have hu' : PowerSeries.derivative u = 0 := by
        have hh_ev : (bivToPS h).eval (μ i) = 0 := by
          rw [hμ_fac, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        have hchain_h : (derivX (bivToPS h)).eval (μ i) + B * PowerSeries.derivative (μ i) = 0 := by
          have := congr_arg PowerSeries.derivative hh_ev
          rw [derivative_eval_powerSeries, map_zero] at this
          exact this
        have hmod : (bivToPS G₀).eval (μ i) * B = A * (derivX (bivToPS h)).eval (μ i) := by
          have := congr_arg (Polynomial.eval (μ i)) hΔ_zero
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, hh_ev, zero_mul] at this
          exact sub_eq_zero.mp this.symm
        have hdy_Δ :=
          congr_arg (fun P : Polynomial (PowerSeries K) ↦ P.derivative.eval (μ i)) hΔ_zero
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, hh_ev, zero_mul,
          add_zero] at hdy_Δ
        -- Multiply `hdy_Δ` by `B` and substitute `hmod` and `hchain_h`!
        have hA' : PowerSeries.derivative A =
            (derivX (bivToPS H₀)).eval (μ i) +
              (bivToPS H₀).derivative.eval (μ i) * PowerSeries.derivative (μ i) :=
          derivative_eval_powerSeries (bivToPS H₀) (μ i)
        have hB' : PowerSeries.derivative B =
            (derivX (bivToPS h)).derivative.eval (μ i) +
              (bivToPS h).derivative.derivative.eval (μ i) * PowerSeries.derivative (μ i) := by
          have h1 := derivative_eval_powerSeries (bivToPS h).derivative (μ i)
          rwa [derivX_derivative] at h1
        have hnum : PowerSeries.derivative A * B - A * PowerSeries.derivative B = 0 := by
          have h1 : B * (PowerSeries.derivative A * B - A * PowerSeries.derivative B) = 0 := by
            linear_combination
              B * B * hA' - A * B * hB' - B * hdy_Δ -
              ((bivToPS h).derivative.derivative.eval (μ i) * hmod) +
              ((bivToPS H₀).derivative.eval (μ i) * B -
                (bivToPS h).derivative.derivative.eval (μ i) * A) * hchain_h
          have hB_ne : B ≠ 0 := fun h0 ↦ hB_const_ne (by rw [h0, map_zero])
          exact (mul_eq_zero.mp h1).resolve_left hB_ne
        have hBinv' : PowerSeries.derivative Binv = -Binv ^ 2 * PowerSeries.derivative B := by
          have h1 := congr_arg PowerSeries.derivative hBBinv
          rw [Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at h1
          calc PowerSeries.derivative Binv
              = (B * Binv) * PowerSeries.derivative Binv := by rw [hBBinv, one_mul]
            _ = Binv * (B * PowerSeries.derivative Binv) := by ring
            _ = Binv * (-Binv * PowerSeries.derivative B) := by
                congr 1; linear_combination h1
            _ = -Binv ^ 2 * PowerSeries.derivative B := by ring
        dsimp [u]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hBinv']
        calc A * (-Binv ^ 2 * PowerSeries.derivative B) + Binv * PowerSeries.derivative A
            = Binv ^ 2 * (PowerSeries.derivative A * B - A * PowerSeries.derivative B) := by
              linear_combination -PowerSeries.derivative A * Binv * hBBinv
          _ = 0 := by rw [hnum, mul_zero]
      -- Build resultant `R_xT : Polynomial (Polynomial K)` (outer `x`, inner `T`) of
      -- `gm r` and `H₀ - T * ∂_y h` in `((K[T])[x])[y]`, with `R_xT.natDegree ≤ d * (d - 1)`.
      let liftT : Polynomial K →+* Polynomial (Polynomial K) := Polynomial.mapRingHom Polynomial.C
      let hr_Tx : Polynomial (Polynomial (Polynomial K)) := (bivToPolyXY (gm r)).map liftT
      let H0_Tx : Polynomial (Polynomial (Polynomial K)) := (bivToPolyXY H₀).map liftT
      let dh_Tx : Polynomial (Polynomial (Polynomial K)) := (bivToPolyXY h).derivative.map liftT
      let Tpoly : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
      let Q_Tx : Polynomial (Polynomial (Polynomial K)) := H0_Tx - Polynomial.C Tpoly * dh_Tx
      let dr : ℕ := (gm r).totalDegree
      have hgm_dvd : gm r ∣ h := by
        have hdvd : fs r ∣ h := by
          dsimp [h]; rw [hfs_prod]; exact Finset.dvd_prod_of_mem fs (Finset.mem_univ r)
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨MvPolynomial.C (sc r) * q, ?_⟩
        dsimp [gm]
        rw [hq]
        calc fs r * q = MvPolynomial.C ((sc r)⁻¹ * sc r) * (fs r * q) := by
              rw [inv_mul_cancel₀ (hsc_ne r), map_one, one_mul]
          _ = MvPolynomial.C (sc r)⁻¹ * fs r * (MvPolynomial.C (sc r) * q) := by
              rw [map_mul]; ring
      have hgm_prop := monic_biv_factor_properties hh_H hh_deg hgm_dvd (hsc_mon r)
      have hdr_le_d : dr ≤ d := by
        obtain ⟨q, hq⟩ := hgm_dvd
        have hh_ne : h ≠ 0 := by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hh_deg; omega
        have hgm_ne : gm r ≠ 0 := fun h0 ↦ hh_ne (by rw [hq, h0, zero_mul])
        have hq_ne : q ≠ 0 := fun h0 ↦ hh_ne (by rw [hq, h0, mul_zero])
        have htot := MvPolynomial.totalDegree_mul_of_isDomain hgm_ne hq_ne
        rw [← hq, hh_deg] at htot; dsimp [dr]; omega
      let R_xT : Polynomial (Polynomial K) := hr_Tx.resultant Q_Tx dr (d - 1)
      -- 1) Weighted degree bound: `R_xT.natDegree ≤ dr * (d - 1) ≤ d * (d - 1)`.
      have hR_deg : R_xT.natDegree ≤ d * (d - 1) := by
        refine (natDegree_resultant_weighted_le ?_ ?_).trans (Nat.mul_le_mul_right _ hdr_le_d)
        · intro k hk
          rw [Polynomial.coeff_map] at hk ⊢
          have hne : (bivToPolyXY (gm r)).coeff k ≠ 0 := fun h0 ↦ hk (by rw [h0, map_zero])
          dsimp [liftT]
          rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
          exact totalDegree_coeff_bivToPolyXY_le (gm r) k hne
        · intro k hk
          simp only [Q_Tx, H0_Tx, dh_Tx, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_map] at hk ⊢
          have hH0_le : (liftT ((bivToPolyXY H₀).coeff k)).natDegree + k ≤ d - 1 ∨
              liftT ((bivToPolyXY H₀).coeff k) = 0 := by
            by_cases h0 : (bivToPolyXY H₀).coeff k = 0
            · exact Or.inr (by rw [h0, map_zero])
            · left
              dsimp [liftT]
              rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
              exact (totalDegree_coeff_bivToPolyXY_le H₀ k h0).trans (totalDegree_truncBiv_le hd1 H)
          have hdh_le : (Tpoly * liftT ((bivToPolyXY h).derivative.coeff k)).natDegree + k ≤ d - 1 ∨
              Tpoly * liftT ((bivToPolyXY h).derivative.coeff k) = 0 := by
            by_cases h0 : (bivToPolyXY h).derivative.coeff k = 0
            · exact Or.inr (by rw [h0, map_zero, mul_zero])
            · left
              rw [Polynomial.coeff_derivative] at h0 ⊢
              have hk1 : (bivToPolyXY h).coeff (k + 1) ≠ 0 := fun hz ↦ h0 (by rw [hz, zero_mul])
              have hdeg1 := totalDegree_coeff_bivToPolyXY_le h (k + 1) hk1
              rw [hh_deg] at hdeg1
              have hleT : (Tpoly * liftT ((bivToPolyXY h).coeff (k + 1) * (k + 1))).natDegree ≤
                  ((bivToPolyXY h).coeff (k + 1)).natDegree := by
                refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
                dsimp [liftT]
                rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
                have hcast : ((k : Polynomial K) + 1) = Polynomial.C ((k : K) + 1) := by simp
                rw [hcast, mul_comm]
                exact Polynomial.natDegree_C_mul_le _ _
              omega
          rcases hH0_le with h1 | h1 <;> rcases hdh_le with h2 | h2
          · have hsub_le := Polynomial.natDegree_sub_le (liftT ((bivToPolyXY H₀).coeff k))
              (Tpoly * liftT ((bivToPolyXY h).derivative.coeff k))
            have hmax : max (liftT ((bivToPolyXY H₀).coeff k)).natDegree
                (Tpoly * liftT ((bivToPolyXY h).derivative.coeff k)).natDegree + k ≤ d - 1 := by
              omega
            exact (Nat.add_le_add_right hsub_le k).trans hmax
          · rw [h2, sub_zero]; exact h1
          · rw [h1, zero_sub, Polynomial.natDegree_neg]; exact h2
          · rw [h1, h2, sub_self] at hk; exact absurd rfl hk
      -- 2) `R_xT ≠ 0` by evaluating at `x = 0`!
      have hR_ne : R_xT ≠ 0 := by
        intro h0
        have hev0 := congr_arg (Polynomial.evalRingHom 0) h0
        rw [map_zero] at hev0
        dsimp [R_xT] at hev0
        change (Polynomial.evalRingHom 0) (hr_Tx.resultant Q_Tx dr (d - 1)) = 0 at hev0
        rw [← Polynomial.resultant_map_map] at hev0
        have hmap_hr : hr_Tx.map (Polynomial.evalRingHom 0) =
            (evalZeroY (gm r)).map Polynomial.C := by
          dsimp [hr_Tx]
          rw [Polynomial.map_map, ← coeff_zero_bivToPolyXY_eq_evalZeroY (gm r), Polynomial.map_map]
          congr 1; apply Polynomial.ringHom_ext <;> simp [liftT]
        have hmap_Q : Q_Tx.map (Polynomial.evalRingHom 0) =
            (evalZeroY H₀).map Polynomial.C -
              Polynomial.C Polynomial.X * (evalZeroY h).derivative.map Polynomial.C := by
          dsimp [Q_Tx, H0_Tx, dh_Tx, Tpoly]
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
            Polynomial.map_map]
          have hcomp : (Polynomial.evalRingHom (0 : Polynomial K)).comp liftT =
              Polynomial.C.comp (Polynomial.evalRingHom (0 : K)) := by
            apply Polynomial.ringHom_ext <;> simp [liftT]
          rw [hcomp, ← Polynomial.map_map, ← Polynomial.map_map,
            coeff_zero_bivToPolyXY_eq_evalZeroY, ← Polynomial.derivative_map,
            coeff_zero_bivToPolyXY_eq_evalZeroY]
          simp
        rw [hmap_hr, hmap_Q] at hev0
        have hfac0 : (evalZeroY (gm r)).map Polynomial.C =
            ∏ j ∈ S r, (Polynomial.X -
              Polynomial.C (Polynomial.C (PowerSeries.constantCoeff (μ j)))) := by
          have h1 := congr_arg (Polynomial.map PowerSeries.constantCoeff) (hsc_fac r)
          rw [bivToPS_coeff_x_zero, Polynomial.map_prod] at h1
          rw [h1, Polynomial.map_prod]
          refine Finset.prod_congr rfl fun j _ ↦ by simp
        have hcard_r : (S r).card = dr := by
          have h1 := congr_arg Polynomial.natDegree (hsc_fac r)
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
            bivToPS_eq_map, hgm_prop.2.1.natDegree_map, hgm_prop.2.2] at h1
          simpa [dr] using h1.symm
        have hQ0_deg : ((evalZeroY H₀).map Polynomial.C -
            Polynomial.C Polynomial.X * (evalZeroY h).derivative.map Polynomial.C).natDegree ≤
              d - 1 := by
          have h1 : ((evalZeroY H₀).map Polynomial.C).natDegree ≤ d - 1 := by
            refine Polynomial.natDegree_map_le.trans ?_
            rw [evalZeroY_eq_map_finLastEquiv]
            exact Polynomial.natDegree_map_le.trans (by
              rw [natDegree_finLastEquiv]
              exact (MvPolynomial.degreeOf_le_totalDegree H₀ _).trans
                (totalDegree_truncBiv_le hd1 H))
          have h2 : (Polynomial.C Polynomial.X *
              (evalZeroY h).derivative.map Polynomial.C).natDegree ≤ d - 1 := by
            refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
            have hdeg0 : (evalZeroY h).natDegree = d := by
              rw [evalZeroY_eq_map_finLastEquiv, hh_monic.natDegree_map, natDegree_finLastEquiv,
                hh_H.degreeOf_y_eq_totalDegree, hh_deg]
            exact (Polynomial.natDegree_derivative_le _).trans (by omega)
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        -- Evaluate the resultant against the product of linear factors!
        have hres_prod : ∀ T : Finset (Fin d),
            (∏ j ∈ T, (Polynomial.X -
              Polynomial.C (Polynomial.C (PowerSeries.constantCoeff (μ j))))).resultant
              ((evalZeroY H₀).map Polynomial.C -
                Polynomial.C Polynomial.X * (evalZeroY h).derivative.map Polynomial.C)
              T.card (d - 1) =
            ∏ j ∈ T, (Polynomial.C ((evalZeroY H₀).eval (PowerSeries.constantCoeff (μ j))) -
              Polynomial.X * Polynomial.C
                ((evalZeroY h).derivative.eval (PowerSeries.constantCoeff (μ j)))) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [Polynomial.resultant_zero_left_deg]
          | insert j T hj ih =>
            rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm T.card 1,
              Polynomial.resultant_mul_left_of_natDegree_le (Polynomial.natDegree_X_sub_C _).le
                (by
                  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
                  simp)
                hQ0_deg,
              Polynomial.resultant_X_sub_C_left _ _ _ hQ0_deg, ih, Finset.prod_insert hj]
            congr 1
            simp [Polynomial.eval_map]
        rw [hfac0, ← hcard_r, hres_prod] at hev0
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hev0
        have hc1 := congr_arg (fun p : Polynomial K ↦ p.coeff 1) hj0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte,
          Polynomial.coeff_X_mul, Polynomial.coeff_zero, zero_sub,
          neg_eq_zero] at hc1
        -- Yet `(evalZeroY h).derivative.eval (λ̄_j) ≠ 0`!
        have hdh_j : (evalZeroY h).derivative.eval (PowerSeries.constantCoeff (μ j)) ≠ 0 := by
          have hdh : (bivToPS h).derivative.eval (μ j) = (hhat j).eval (μ j) := by
            rw [hμ_fac, Polynomial.derivative_prod_finset]
            change (Polynomial.evalRingHom (μ j)) (∑ a : Fin d, _) = _
            rw [map_sum, Finset.sum_eq_single j]
            · simp [h_f, hhat, Polynomial.eval_prod]
            · intro m _ hmj
              change ((∏ b ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (μ b))) *
                (Polynomial.X - Polynomial.C (μ m)).derivative).eval (μ j) = 0
              rw [Polynomial.eval_mul, Polynomial.eval_prod]
              have : (∏ t ∈ Finset.univ.erase m, (h_f t).eval (μ j)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj.symm, Finset.mem_univ j⟩)
                  (by simp [h_f])
              rw [this, zero_mul]
            · intro h'; exact absurd (Finset.mem_univ j) h'
          have hc := congr_arg PowerSeries.constantCoeff hdh
          rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, bivToPS_coeff_x_zero] at hc
          rw [hc, show (hhat j).eval (μ j) = ∏ m ∈ Finset.univ.erase j, (h_f m).eval (μ j) from
            Polynomial.eval_prod _ _ _, map_prod]
          refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          simp only [h_f, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub]
          exact sub_ne_zero.mpr (fun heq ↦ hmj (hμ_inj heq.symm))
        exact hdh_j hc1
      -- 3) `evalXU u (swapPoly R_xT) = 0`!
      have hR_root : evalXU u (swapPoly R_xT) = 0 := by
        rw [evalXU_swapPoly]
        let evU : Polynomial (Polynomial K) →+* PowerSeries K :=
          (Polynomial.evalRingHom PowerSeries.X).comp
            (Polynomial.mapRingHom (Polynomial.eval₂RingHom PowerSeries.C u))
        change evU R_xT = 0
        dsimp [R_xT]
        rw [← Polynomial.resultant_map_map]
        have hev_hr : hr_Tx.map evU = bivToPS (gm r) := by
          dsimp [hr_Tx]
          rw [Polynomial.map_map, bivToPS_eq_map]
          congr 1; apply Polynomial.ringHom_ext <;> simp [evU, liftT]
        have hev_Q : Q_Tx.map evU = bivToPS H₀ - Polynomial.C u * (bivToPS h).derivative := by
          dsimp [Q_Tx, H0_Tx, dh_Tx, Tpoly]
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
            Polynomial.map_map, bivToPS_eq_map, bivToPS_eq_map, Polynomial.derivative_map]
          have hcomp : evU.comp liftT = Polynomial.coeToPowerSeries.ringHom := by
            apply Polynomial.ringHom_ext <;> simp [evU, liftT]
          rw [hcomp]
          have hT : evU (Polynomial.C Polynomial.X) = u := by simp [evU]
          rw [hT]
        rw [hev_hr, hev_Q]
        have hdvd_i : (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (gm r) := by
          rw [hsc_fac r]; exact Finset.dvd_prod_of_mem _ hi
        obtain ⟨q₁, hq₁⟩ := hdvd_i
        have hmon_gm : (bivToPS (gm r)).Monic := (hgm_prop.2.1).map _
        have hdeg_gm : (bivToPS (gm r)).natDegree = dr := by
          rw [bivToPS_eq_map, hgm_prop.2.1.natDegree_map, hgm_prop.2.2]
        have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hmon_gm.ne_zero (by rw [hq₁, h0, mul_zero])
        have hdeg_q1 : dr = 1 + q₁.natDegree := by
          rw [← hdeg_gm, hq₁, (Polynomial.monic_X_sub_C (μ i)).natDegree_mul' hq₁_ne,
            Polynomial.natDegree_X_sub_C]
        have hQ_deg : (bivToPS H₀ - Polynomial.C u * (bivToPS h).derivative).natDegree ≤ d - 1 := by
          have h1 : (bivToPS H₀).natDegree ≤ d - 1 :=
            Polynomial.natDegree_map_le.trans (by
              rw [bivToPolyXY_eq_map]
              exact Polynomial.natDegree_map_le.trans (by
                rw [natDegree_finLastEquiv]
                exact (MvPolynomial.degreeOf_le_totalDegree H₀ _).trans
                  (totalDegree_truncBiv_le hd1 H)))
          have h2 : (Polynomial.C u * (bivToPS h).derivative).natDegree ≤ d - 1 := by
            refine (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_derivative_le _).trans ?_)
            have hdeg_h : (bivToPS h).natDegree = d := by
              rw [hμ_fac,
                Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
              simp
            omega
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        rw [hq₁, hdeg_q1, Polynomial.resultant_mul_left_of_natDegree_le
          (Polynomial.natDegree_X_sub_C (μ i)).le le_rfl hQ_deg,
          Polynomial.resultant_X_sub_C_left _ _ (μ i) hQ_deg]
        have hev_zero : (bivToPS H₀ - Polynomial.C u * (bivToPS h).derivative).eval (μ i) = 0 := by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, u]
          change A - A * Binv * B = 0
          rw [mul_assoc, mul_comm Binv B, hBBinv, mul_one, sub_self]
        rw [hev_zero, zero_mul]
      -- 4) Constant-series descent gives `cr : K` with `u = C cr`!
      have hswap_ne : swapPoly R_xT ≠ 0 := by
        intro h0
        apply hR_ne
        ext a' b'
        have := congr_arg (fun P : Polynomial (Polynomial K) ↦ (P.coeff b').coeff a') h0
        simpa [coeff_coeff_swapPoly] using this
      have hswap_deg : ∀ k, ((swapPoly R_xT).coeff k).natDegree ≤ d * (d - 1) := by
        intro k
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        rw [coeff_coeff_swapPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg.trans_lt hj),
          Polynomial.coeff_zero]
      obtain ⟨cr, hcr⟩ := exists_eq_C_of_derivative_eq_zero hchar hu' hswap_ne hswap_deg hR_root
      -- 5) `H₀ - cr * ∂_y h` vanishes at `(x, μ i)`, so `gm r ∣ H₀ - cr * ∂_y h`, giving `ℓ j = cr`
      -- for EVERY `j ∈ S r`!
      let dh_biv : MvPolynomial (Fin 2) K := bivRingEquiv.symm (bivToPolyXY h).derivative
      have hdh_ps : bivToPS dh_biv = (bivToPS h).derivative := by
        rw [bivToPS_eq_map, bivToPS_eq_map, Polynomial.derivative_map]
        congr 1
        exact bivRingEquiv.apply_symm_apply _
      let P_r : MvPolynomial (Fin 2) K := H₀ - MvPolynomial.C cr * dh_biv
      have hP_ps : bivToPS P_r =
        bivToPS H₀ - Polynomial.C (PowerSeries.C cr) * (bivToPS h).derivative := by
        dsimp [P_r]
        have hsub : bivToPS (H₀ - MvPolynomial.C cr * dh_biv) =
            bivToPS H₀ - bivToPS (MvPolynomial.C cr * dh_biv) := by
          rw [bivToPS_eq_map, bivToPS_eq_map, bivToPS_eq_map, bivToPolyXY_eq_map,
            bivToPolyXY_eq_map, bivToPolyXY_eq_map, map_sub, Polynomial.map_sub, Polynomial.map_sub]
        rw [hsub, bivToPS_mul, hdh_ps]
        congr 2
        rw [bivToPS_eq_map, bivToPolyXY_eq_map]
        have hcomm := AlgEquiv.commutes (finLastEquiv K 1) cr
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
          (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
        have h1 : finLastEquiv K 1 (MvPolynomial.C cr) = Polynomial.C (MvPolynomial.C cr) := by
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
        rw [h1]; simp
      have hP_root_i : (bivToPS P_r).eval (μ i) = 0 := by
        rw [hP_ps, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        change A - PowerSeries.C cr * B = 0
        rw [← hcr]
        dsimp [u]
        rw [mul_assoc, mul_comm Binv B, hBBinv, mul_one, sub_self]
      have hgm_irr : Irreducible (gm r) := by
        have hu : IsUnit (MvPolynomial.C (sc r)⁻¹ : MvPolynomial (Fin 2) K) :=
          (isUnit_iff_ne_zero.mpr (inv_ne_zero (hsc_ne r))).map MvPolynomial.C
        exact (Associated.irreducible_iff ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩).mp
          (hfs_irr r)
      have hgm_root_i : (bivToPS (gm r)).eval (μ i) = 0 := by
        rw [hsc_fac r, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hi (by simp)
      have hdvd_P : gm r ∣ P_r :=
        dvd_of_eval_powerSeries_eq_zero hgm_irr hgm_prop.2.1 hgm_root_i hP_root_i
      refine ⟨cr, fun j hj ↦ ?_⟩
      obtain ⟨w, hw⟩ := hdvd_P
      have hP_root_j : (bivToPS P_r).eval (μ j) = 0 := by
        rw [hw, bivToPS_mul, Polynomial.eval_mul, hsc_fac r, Polynomial.eval_prod,
          Finset.prod_eq_zero hj (by simp), zero_mul]
      rw [hP_ps, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hP_root_j
      have hconst_j := congr_arg PowerSeries.constantCoeff hP_root_j
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, map_zero, sub_eq_zero] at hconst_j
      -- Note `constantCoeff ((bivToPS H₀).eval (μ j)) = constantCoeff (H.eval (μ j))` since
      -- `H₀` and `H` agree on all `(0, k)` for `k ≤ d - 1` and vanish for `k ≥ d`.
      have hH0_const : (bivToPS H₀).map PowerSeries.constantCoeff =
          H.map PowerSeries.constantCoeff := by
        ext k
        rw [Polynomial.coeff_map, Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff]
        change xyCoeff (bivToPS H₀) 0 k = xyCoeff H 0 k
        rw [xyCoeff_bivToPS_truncBiv, zero_add]
        by_cases hk : k < d
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          rw [xyCoeff_eq_coeff, hH_ydeg k (by omega), map_zero]
      have hH_ev_j : H.eval (μ j) = PowerSeries.C (ℓ j) * (bivToPS h).derivative.eval (μ j) := by
        have hdh : (bivToPS h).derivative.eval (μ j) = (hhat j).eval (μ j) := by
          rw [hμ_fac, Polynomial.derivative_prod_finset]
          change (Polynomial.evalRingHom (μ j)) (∑ a : Fin d, _) = _
          rw [map_sum, Finset.sum_eq_single j]
          · simp [h_f, hhat, Polynomial.eval_prod]
          · intro m _ hmj
            change ((∏ b ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (μ b))) *
              (Polynomial.X - Polynomial.C (μ m)).derivative).eval (μ j) = 0
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            have : (∏ t ∈ Finset.univ.erase m, (h_f t).eval (μ j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj.symm, Finset.mem_univ j⟩)
                (by simp [h_f])
            rw [this, zero_mul]
          · intro h'; exact absurd (Finset.mem_univ j) h'
        rw [hdh]
        dsimp [H]
        change (Polynomial.evalRingHom (μ j)) (∑ i : Fin d, _) = _
        rw [map_sum, Finset.sum_eq_single j]
        · simp [h_f]
        · intro m _ hmj
          change (Polynomial.C (PowerSeries.C (ℓ m)) * (hhat m * (h_f m).derivative)).eval (μ j) = 0
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
            show (hhat m).eval (μ j) = ∏ t ∈ Finset.univ.erase m, (h_f t).eval (μ j) from
              Polynomial.eval_prod _ _ _]
          have : (∏ t ∈ Finset.univ.erase m, (h_f t).eval (μ j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj.symm, Finset.mem_univ j⟩)
              (by simp [h_f])
          rw [this, zero_mul, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ j) h'
      have hH0_eq_ell : PowerSeries.constantCoeff ((bivToPS H₀).eval (μ j)) =
          ℓ j * PowerSeries.constantCoeff ((bivToPS h).derivative.eval (μ j)) := by
        rw [← Polynomial.eval_map_apply, hH0_const, Polynomial.eval_map_apply, hH_ev_j, map_mul,
          PowerSeries.constantCoeff_C]
      rw [hH0_eq_ell] at hconst_j
      have hB_j_ne : PowerSeries.constantCoeff ((bivToPS h).derivative.eval (μ j)) ≠ 0 := by
        have hdh : (bivToPS h).derivative.eval (μ j) = (hhat j).eval (μ j) := by
          rw [hμ_fac, Polynomial.derivative_prod_finset]
          change (Polynomial.evalRingHom (μ j)) (∑ a : Fin d, _) = _
          rw [map_sum, Finset.sum_eq_single j]
          · simp [h_f, hhat, Polynomial.eval_prod]
          · intro m _ hmj
            change ((∏ b ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (μ b))) *
              (Polynomial.X - Polynomial.C (μ m)).derivative).eval (μ j) = 0
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            have : (∏ t ∈ Finset.univ.erase m, (h_f t).eval (μ j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj.symm, Finset.mem_univ j⟩)
                (by simp [h_f])
            rw [this, zero_mul]
          · intro h'; exact absurd (Finset.mem_univ j) h'
        rw [hdh, show (hhat j).eval (μ j) = ∏ m ∈ Finset.univ.erase j, (h_f m).eval (μ j) from
          Polynomial.eval_prod _ _ _, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        simp only [h_f, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub]
        exact sub_ne_zero.mpr (fun heq ↦ hmj (hμ_inj heq.symm))
      exact mul_right_cancel₀ hB_j_ne hconst_j
    choose cr hcr using hconst_on_factor
    refine ⟨cr, ?_⟩
    ext i
    obtain ⟨r, hir⟩ := hS_cov i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp [indicatorVec_apply, hir, hcr r i hir]
    · intro t _ htr
      have hni : i ∉ S t := Finset.disjoint_left.mp (hS_disj htr.symm) hir
      simp [indicatorVec_apply, hni]
    · intro h'; exact absurd (Finset.mem_univ r) h'
  · -- Linear combination of `indicatorVec (S r)` solves `D_{a, σ}`.
    rintro ⟨c, rfl⟩ eqIdx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    calc ∑ i : Fin d, MvPolynomial.eval a (lecerfEntryPoly lam σ eqIdx i) *
            (c r * (indicatorVec (S r) i : K))
        = c r * ∑ i : Fin d, MvPolynomial.eval a (lecerfEntryPoly lam σ eqIdx i) *
            (indicatorVec (S r) i : K) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hind_sol r eqIdx, mul_zero]


end Papers.arxiv_2402_11915
