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

public import Papers.arxiv_2402_11915.LecerfSpec

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Lecerf Theorem (`arXiv:2402.11915` §4, Theorem `thm:lecerf` Item 1)

This module proves Lecerf's generic criterion (`thm_lecerf_generic`, `main.tex:478`), showing
that over $\mathbb{K}(\mathbf{z})$ the solution space of $D_{\mathbf{z}, \sigma}$ has basis
given by the indicator vectors of the irreducible factors of $f$.

## Main results

* `thm_lecerf_generic`: basis characterization of the solution space of $D_{\mathbf{z}, \sigma}$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 6. Generic Lecerf Theorem (`thm:lecerf` Item 1) via Homogeneity Descent -/

/-- For an irreducible polynomial `f ∈ K[x, y]` satisfying Hypothesis (H) over an algebraically
closed field `K`, its generic ray restriction `f(z₁ x, ..., zₙ x, y)` remains irreducible over
`L = AlgebraicClosure (Frac(K[z]))`. -/
theorem irreducible_generic_ray_of_irreducible {K : Type*} [Field K]
    {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) K} (hdeg : f.totalDegree = d)
    (hH : SatisfiesHypH f) (hirr : Irreducible f)
    {lam : Fin d → MvPowerSeries (Fin n) K}
    (hlam_inj : Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lam i)))
    (hlam_fac : toMvPowerSeriesPoly f = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i))) :
    let Kz := FractionRing (MvPolynomial (Fin n) K)
    let L := AlgebraicClosure Kz
    let ιK : K →+* L := (algebraMap Kz L).comp (algebraMap K Kz)
    let ιZ : MvPolynomial (Fin n) K →+* L :=
      (algebraMap Kz L).comp (algebraMap (MvPolynomial (Fin n) K) Kz)
    let aGen : Fin n → L := fun i ↦ ιZ (MvPolynomial.X i)
    Irreducible (restrictLine aGen (MvPolynomial.map ιK f)) := by
  classical
  intro Kz L ιK ιZ aGen
  let fL := MvPolynomial.map ιK f
  let hGen := restrictLine aGen fL
  have hιZ_inj : Function.Injective ιZ :=
    (algebraMap Kz L).injective.comp (IsFractionRing.injective (MvPolynomial (Fin n) K) Kz)
  -- `bivToPS hGen = ∏ i, (y - PowerSeries.map ιZ (substRay (lam i)))`.
  have hhGen_ps : bivToPS hGen =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam i)))) := by
    have hcomp : ∀ s : PowerSeries (MvPolynomial (Fin n) K),
        evalRay aGen (PowerSeries.map (MvPolynomial.map ιK) s) = PowerSeries.map ιZ s := by
      intro s; apply PowerSeries.ext; intro m
      simp only [evalRay_eq_map, PowerSeries.coeff_map]
      have hring : (MvPolynomial.eval aGen).comp (MvPolynomial.map ιK) = ιZ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, ιK, ιZ]
          congr 1
        · intro i; simp [aGen]
      exact congr_fun (congr_arg DFunLike.coe hring) _
    have hlamL : toMvPowerSeriesPoly fL =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (MvPowerSeries.map ιK (lam i))) := by
      have hmap_to : toMvPowerSeriesPoly fL =
          (toMvPowerSeriesPoly f).map (MvPowerSeries.map ιK) := by
        rw [toMvPowerSeriesPoly_eq_map, toMvPowerSeriesPoly_eq_map]
        dsimp only [fL]
        have hfl : ∀ p : MvPolynomial (Fin (n + 1)) K,
            finLastEquiv L n (MvPolynomial.map ιK p) =
              (finLastEquiv K n p).map (MvPolynomial.map ιK) := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C r =>
            have h1 : finLastEquiv K n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
              have hcomm := AlgEquiv.commutes (finLastEquiv K n) r
              rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
                (Polynomial (MvPolynomial (Fin n) K))] at hcomm
              simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
            have h2 : finLastEquiv L n (MvPolynomial.C (ιK r)) =
                Polynomial.C (MvPolynomial.C (ιK r)) := by
              have hcomm := AlgEquiv.commutes (finLastEquiv L n) (ιK r)
              rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
                (Polynomial (MvPolynomial (Fin n) L))] at hcomm
              simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
            rw [MvPolynomial.map_C, h1, h2, Polynomial.map_C, MvPolynomial.map_C]
          | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add]
          | mul_X p j hp =>
            rw [map_mul, MvPolynomial.map_X, map_mul, hp, map_mul, Polynomial.map_mul]
            congr 1
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
            · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C,
                MvPolynomial.map_X]
        rw [hfl f, Polynomial.map_map, Polynomial.map_map]
        congr 1
      rw [hmap_to, hlam_fac, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ by simp
    have hsubst_map : ∀ i, substRay (MvPowerSeries.map ιK (lam i)) =
        PowerSeries.map (MvPolynomial.map ιK) (substRay (lam i)) := by
      intro i
      apply PowerSeries.ext; intro m
      apply MvPolynomial.ext; intro e
      simp only [coeff_coeff_substRay, PowerSeries.coeff_map, MvPolynomial.coeff_map,
        MvPowerSeries.coeff_map]
      split_ifs <;> simp
    rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlamL, Polynomial.map_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hsubst_map, hcomp]
  -- Homogeneity of `xyCoeff (∏ i ∈ T, gFactor lam i) j k` of degree `j` in `z`!
  have hhomog : ∀ (T : Finset (Fin d)) (j k : ℕ),
      (xyCoeff (∏ i ∈ T, gFactor lam i) j k).IsHomogeneous j := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro j k
      simp only [Finset.prod_empty, xyCoeff_eq_coeff, Polynomial.coeff_one]
      split_ifs
      · simp only [PowerSeries.coeff_one]
        split_ifs with hj
        · subst hj; exact MvPolynomial.isHomogeneous_one _ _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | insert i T hi ih =>
      intro j k
      rw [Finset.prod_insert hi, xyCoeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ab _ ↦ ?_
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun cd hcd ↦ ?_
      have hsum : cd.1 + cd.2 = j := Finset.mem_antidiagonal.mp hcd
      rw [← hsum]
      refine MvPolynomial.IsHomogeneous.mul ?_ (ih cd.2 ab.2)
      simp only [xyCoeff_eq_coeff, gFactor_eq_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) one_ne_zero
      · simp only [sub_zero, PowerSeries.coeff_one]
        split_ifs with h0
        · rw [h0]; exact MvPolynomial.isHomogeneous_one _ _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · simp only [zero_sub, map_neg]
        refine MvPolynomial.IsHomogeneous.neg ?_
        intro e he
        rw [coeff_coeff_substRay] at he
        by_contra hne
        have hdeg_ne : e.degree ≠ cd.1 := fun heq ↦
          hne (by
            have h1 : Finsupp.weight 1 e = e.degree := by
              simp [Finsupp.weight_apply, Finsupp.sum]; rfl
            exact h1.trans heq)
        simp [hdeg_ne] at he
      · rw [sub_self, map_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  -- Now prove `Irreducible hGen` by contradiction using homogeneity descent!
  have hhGen_ne : hGen ≠ 0 := by
    intro h0
    have hps0 : bivToPS hGen = 0 := by rw [h0]; simp [bivToPS_eq_map, bivToPolyXY_eq_map]
    rw [hhGen_ps] at hps0
    have hmon : (∏ i : Fin d, (Polynomial.X -
        Polynomial.C (PowerSeries.map ιZ (substRay (lam i))))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    exact hmon.ne_zero hps0
  have hhGen_not_u : ¬ IsUnit hGen := by
    intro hu
    have hdeg0 : hGen.totalDegree = 0 := by
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hv_ne
      rw [hv, MvPolynomial.totalDegree_one] at hsum; omega
    have h1 := congr_arg Polynomial.natDegree hhGen_ps
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at h1
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have hle : (bivToPS hGen).natDegree ≤ hGen.totalDegree :=
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (by
        rw [natDegree_finLastEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _))
    have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
    omega
  refine ⟨hhGen_not_u, fun A B hAB ↦ ?_⟩
  change hGen = A * B at hAB
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hA_nu, hB_nu⟩
  have hA_ne : A ≠ 0 := fun h0 ↦ hhGen_ne (by rw [hAB, h0, zero_mul])
  have hB_ne : B ≠ 0 := fun h0 ↦ hhGen_ne (by rw [hAB, h0, mul_zero])
  -- Scale `A` and `B` to be monic in `y` (`A'`, `B'`).
  have hhGen_mon : (bivToPolyXY hGen).Monic := by
    have hps_mon : (bivToPS hGen).Monic := by
      rw [hhGen_ps]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hinj : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := L)) := by
      intro p q hpq; ext m
      simpa using congr_arg (PowerSeries.coeff m) hpq
    rw [Polynomial.Monic]
    apply hinj
    rw [← Polynomial.leadingCoeff_map_of_injective hinj, map_one]
    exact hps_mon
  have hlc_mul : (bivToPolyXY A).leadingCoeff * (bivToPolyXY B).leadingCoeff = 1 := by
    have h1 := congr_arg Polynomial.leadingCoeff (by rw [← bivToPolyXY_mul, ← hAB] :
      bivToPolyXY A * bivToPolyXY B = bivToPolyXY hGen)
    rw [Polynomial.leadingCoeff_mul, hhGen_mon.leadingCoeff] at h1
    exact h1
  have hlcA_u : IsUnit (bivToPolyXY A).leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc_mul⟩
  have hlcA_deg0 : (bivToPolyXY A).leadingCoeff.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hlcA_u
  set cA : L := (bivToPolyXY A).leadingCoeff.coeff 0
  have hcA_ne : cA ≠ 0 := Polynomial.C_ne_zero.mp
    (Polynomial.eq_C_of_natDegree_eq_zero hlcA_deg0 ▸ hlcA_u.ne_zero)
  let A' : MvPolynomial (Fin 2) L := MvPolynomial.C cA⁻¹ * A
  let B' : MvPolynomial (Fin 2) L := MvPolynomial.C cA * B
  have hA'B' : A' * B' = hGen := by
    dsimp [A', B']
    calc MvPolynomial.C cA⁻¹ * A * (MvPolynomial.C cA * B)
        = MvPolynomial.C (cA⁻¹ * cA) * (A * B) := by rw [map_mul]; ring
      _ = hGen := by rw [inv_mul_cancel₀ hcA_ne, map_one, one_mul, hAB]
  have hA'_mon : (bivToPolyXY A').Monic := by
    dsimp [A']
    rw [bivToPolyXY_mul, Polynomial.Monic, Polynomial.leadingCoeff_mul]
    have hC : bivToPolyXY (MvPolynomial.C cA⁻¹) = Polynomial.C (Polynomial.C cA⁻¹) := by
      rw [bivToPolyXY_eq_map]
      have hcomm := AlgEquiv.commutes (finLastEquiv L 1) cA⁻¹
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 1) L)
        (Polynomial (MvPolynomial (Fin 1) L))] at hcomm
      have h1 : finLastEquiv L 1 (MvPolynomial.C cA⁻¹) = Polynomial.C (MvPolynomial.C cA⁻¹) := by
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      rw [h1]; simp
    rw [hC, Polynomial.leadingCoeff_C, Polynomial.eq_C_of_natDegree_eq_zero hlcA_deg0, ← map_mul,
      inv_mul_cancel₀ hcA_ne, map_one]
  have hB'_mon : (bivToPolyXY B').Monic := by
    have h1 := congr_arg Polynomial.leadingCoeff (by rw [← bivToPolyXY_mul, hA'B'] :
      bivToPolyXY A' * bivToPolyXY B' = bivToPolyXY hGen)
    rw [Polynomial.leadingCoeff_mul, hA'_mon.leadingCoeff, one_mul, hhGen_mon.leadingCoeff] at h1
    exact h1
  have hA'_deg : 1 ≤ (bivToPolyXY A').natDegree := by
    by_contra h0
    have hd0 : (bivToPolyXY A').natDegree = 0 := by omega
    have h1 : bivToPolyXY A' = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have : (bivToPolyXY A').coeff 0 = 1 := by rw [← hd0]; exact hA'_mon.leadingCoeff
      rw [this, map_one]
    have hA'1 : A' = 1 := bivToPolyXY_injective (by simpa [bivToPolyXY_eq_map] using h1)
    apply hA_nu
    have : A = MvPolynomial.C cA := by
      calc A = MvPolynomial.C cA * A' := by
            dsimp [A']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcA_ne, map_one, one_mul]
        _ = MvPolynomial.C cA := by rw [hA'1, mul_one]
    rw [this]; exact (isUnit_iff_ne_zero.mpr hcA_ne).map MvPolynomial.C
  have hB'_deg : 1 ≤ (bivToPolyXY B').natDegree := by
    by_contra h0
    have hd0 : (bivToPolyXY B').natDegree = 0 := by omega
    have h1 : bivToPolyXY B' = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have : (bivToPolyXY B').coeff 0 = 1 := by rw [← hd0]; exact hB'_mon.leadingCoeff
      rw [this, map_one]
    have hB'1 : B' = 1 := bivToPolyXY_injective (by simpa [bivToPolyXY_eq_map] using h1)
    apply hB_nu
    have : B = MvPolynomial.C cA⁻¹ := by
      calc B = MvPolynomial.C cA⁻¹ * B' := by
            dsimp [B']; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcA_ne, map_one, one_mul]
        _ = MvPolynomial.C cA⁻¹ := by rw [hB'1, mul_one]
    rw [this]; exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hcA_ne)).map MvPolynomial.C
  -- Split the Hensel roots of `hGen` into `T` (dividing `bivToPS A'`) and `Tᶜ` (dividing `bivToPS
  -- B'`).
  let μL : Fin d → PowerSeries L := fun i ↦ PowerSeries.map ιZ (substRay (lam i))
  have hμL_const : ∀ i, PowerSeries.constantCoeff (μL i) =
    ιK (MvPowerSeries.constantCoeff (lam i)) := by
    intro i
    change PowerSeries.constantCoeff (PowerSeries.map ιZ (substRay (lam i))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_substRay]
    simp only [ιZ, ιK, RingHom.comp_apply]
    congr 1
  have hμL_inj : Function.Injective (fun i ↦ PowerSeries.constantCoeff (μL i)) := by
    intro i j hij; dsimp only at hij
    rw [hμL_const, hμL_const] at hij; exact hlam_inj (ιK.injective hij)
  let T : Finset (Fin d) := Finset.univ.filter fun i ↦ (bivToPS A').eval (μL i) = 0
  have hB'_root : ∀ i, i ∉ T → (bivToPS B').eval (μL i) = 0 := by
    intro i hi
    have hprod0 : (bivToPS A').eval (μL i) * (bivToPS B').eval (μL i) = 0 := by
      rw [← Polynomial.eval_mul, ← bivToPS_mul, hA'B', hhGen_ps, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μL])
    exact (mul_eq_zero.mp hprod0).resolve_left (by simpa [T] using hi)
  have hdvd_prod_L : ∀ (P : Polynomial (PowerSeries L)) (S' : Finset (Fin d)),
      (∀ i ∈ S', P.eval (μL i) = 0) →
      (∏ i ∈ S', (Polynomial.X - Polynomial.C (μL i))) ∣ P := by
    intro P S' hS'
    induction S' using Finset.induction_on with
    | empty => simp
    | insert i S' hi ih =>
      rw [Finset.prod_insert hi]
      have hdvd_i : (Polynomial.X - Polynomial.C (μL i)) ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr (hS' i (Finset.mem_insert_self i S'))
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (μL i))
          (∏ j ∈ S', (Polynomial.X - Polynomial.C (μL j))) := by
        refine IsCoprime.prod_right fun j hj ↦ ?_
        have hne : PowerSeries.constantCoeff (μL i - μL j) ≠ 0 := by
          rw [map_sub, sub_ne_zero]; intro heq; exact hi (hμL_inj heq ▸ hj)
        obtain ⟨u, hu_eq⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
        let uinv : PowerSeries L := ↑(u⁻¹)
        refine ⟨-Polynomial.C uinv, Polynomial.C uinv, ?_⟩
        calc -Polynomial.C uinv * (Polynomial.X - Polynomial.C (μL i)) +
              Polynomial.C uinv * (Polynomial.X - Polynomial.C (μL j))
            = Polynomial.C (uinv * (μL i - μL j)) := by simp only [map_mul, map_sub]; ring
          _ = 1 := by
              rw [← hu_eq]
              have : uinv * (u : PowerSeries L) = 1 := by
                simp only [uinv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
              rw [this, map_one]
      exact hcop.mul_dvd hdvd_i (ih fun j hj ↦ hS' j (Finset.mem_insert_of_mem hj))
  have hdvd_A : (∏ i ∈ T, (Polynomial.X - Polynomial.C (μL i))) ∣ bivToPS A' :=
    hdvd_prod_L _ T (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hdvd_B : (∏ i ∈ Finset.univ \ T, (Polynomial.X - Polynomial.C (μL i))) ∣ bivToPS B' :=
    hdvd_prod_L _ (Finset.univ \ T) (fun i hi ↦ hB'_root i (Finset.mem_sdiff.mp hi).2)
  have hdeg_A_le : T.card ≤ (bivToPS A').natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_A (hA'_mon.map _).ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at hle
    simpa using hle
  have hdeg_B_le : (Finset.univ \ T).card ≤ (bivToPS B').natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_B (hB'_mon.map _).ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at hle
    simpa using hle
  have hdeg_sum : (bivToPS A').natDegree + (bivToPS B').natDegree = d := by
    rw [bivToPS_eq_map, bivToPS_eq_map, ← (hA'_mon.map _).natDegree_mul (hB'_mon.map _),
      ← Polynomial.map_mul, ← bivToPolyXY_mul, hA'B']
    change (bivToPS hGen).natDegree = d
    rw [hhGen_ps, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hcard_sum : T.card + (Finset.univ \ T).card = d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ T; rw [Fintype.card_fin] at this; omega
  have hdeg_A_eq : T.card = (bivToPS A').natDegree := by omega
  have hdeg_B_eq : (Finset.univ \ T).card = (bivToPS B').natDegree := by omega
  -- Helper: monic product dividing a monic polynomial of the same degree is equal!
  have heq_of_dvd_monic : ∀ (P Q : Polynomial (PowerSeries L)), P.Monic → Q.Monic →
      P ∣ Q → P.natDegree = Q.natDegree → Q = P := by
    intro P Q hP hQ hdvd hdeg_eq
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hQ.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hm := hP.natDegree_mul' hq_ne; rw [← hq, hdeg_eq] at hm; omega
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [hQ.leadingCoeff, Polynomial.leadingCoeff_mul', hP.leadingCoeff, one_mul] at hlc
      · exact hlc.symm
      · rw [hP.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
      rw [this, map_one]
    simpa [hq1] using hq
  have hA'_fac : bivToPS A' = ∏ i ∈ T, (Polynomial.X - Polynomial.C (μL i)) :=
    heq_of_dvd_monic _ _ (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (hA'_mon.map _) hdvd_A (by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simpa using hdeg_A_eq)
  have hB'_fac : bivToPS B' = ∏ i ∈ Finset.univ \ T, (Polynomial.X - Polynomial.C (μL i)) :=
    heq_of_dvd_monic _ _ (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (hB'_mon.map _) hdvd_B (by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simpa using hdeg_B_eq)
  -- Homogeneity descent: reconstruct `Ã, B̃ ∈ K[x, y]` from `∏_{i ∈ T} gFactor lam i` and
  -- `∏_{i ∉ T} gFactor lam i`!
  have hdesc : ∀ (P : MvPolynomial (Fin 2) L) (S' : Finset (Fin d)),
      bivToPS P = ∏ i ∈ S', (Polynomial.X - Polynomial.C (μL i)) →
      ∃ Ptilde : MvPolynomial (Fin (n + 1)) K,
        rayPoly Ptilde = ∏ i ∈ S', gFactor lam i ∧
        (finLastEquiv K n Ptilde).natDegree = S'.card := by
    intro P S' hP_fac
    -- Every `xyCoeff (∏ i ∈ S', gFactor lam i) j k` vanishes for `j > M` (since `P` is a
    -- polynomial).
    let M : ℕ := (bivToPolyXY P).support.sup fun k ↦ ((bivToPolyXY P).coeff k).natDegree
    have hcoeff_eq : ∀ j k, ιZ (xyCoeff (∏ i ∈ S', gFactor lam i) j k) =
      xyCoeff (bivToPS P) j k := by
      intro j k
      rw [hP_fac]
      have hmap : (∏ i ∈ S', gFactor lam i).map (PowerSeries.map ιZ) =
          ∏ i ∈ S', (Polynomial.X - Polynomial.C (μL i)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ by simp [gFactor_eq_X_sub_C, μL]
      rw [← hmap]
      simp [xyCoeff_eq_coeff, Polynomial.coeff_map, PowerSeries.coeff_map]
    have hzero_big : ∀ j k, M < j → xyCoeff (∏ i ∈ S', gFactor lam i) j k = 0 := by
      intro j k hj
      apply hιZ_inj
      rw [map_zero, hcoeff_eq, xyCoeff_eq_coeff, bivToPS_eq_map, Polynomial.coeff_map]
      change PowerSeries.coeff j (↑((bivToPolyXY P).coeff k) : PowerSeries L) = 0
      rw [Polynomial.coeff_coe]
      by_cases hk : k ∈ (bivToPolyXY P).support
      · have hle : ((bivToPolyXY P).coeff k).natDegree ≤ M :=
          Finset.le_sup (f := fun k' ↦ ((bivToPolyXY P).coeff k').natDegree) hk
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hle.trans_lt hj)
      · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.coeff_zero]
    let Ppoly : Polynomial (MvPolynomial (Fin n) K) :=
      ∑ k ∈ Finset.range (S'.card + 1),
        Polynomial.monomial k (∑ j ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j k)
    refine ⟨(finLastEquiv K n).symm Ppoly, ?_, ?_⟩
    · -- Check `rayPoly ((finLastEquiv K n).symm Ppoly) = ∏ i ∈ S', gFactor lam i`!
      have hsubst_hom : ∀ (q : MvPolynomial (Fin n) K) (j : ℕ), q.IsHomogeneous j →
          substRay (MvPolynomial.coeToMvPowerSeries.ringHom q) =
            PowerSeries.C q * PowerSeries.X ^ j := by
        intro q j hq
        apply PowerSeries.ext; intro m
        apply MvPolynomial.ext; intro e
        rw [coeff_coeff_substRay, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        change (if e.degree = m then q.coeff e else 0) = (q * if m = j then 1 else 0).coeff e
        by_cases h1 : e.degree = m
        · by_cases h2 : m = j
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, mul_zero, AddMonoidAlgebra.coeff_zero]
            by_contra hqe
            have hdeg_e : e.degree = j :=
              (by simp [Finsupp.weight_apply, Finsupp.sum]; rfl :
                e.degree = Finsupp.weight 1 e).trans (hq hqe)
            exact h2 (h1.symm.trans hdeg_e)
        · by_cases h2 : m = j
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
            simp only [h2, ↓reduceIte, mul_one]
            symm
            by_contra hqe
            have hdeg_e : e.degree = j :=
              (by simp [Finsupp.weight_apply, Finsupp.sum]; rfl :
                e.degree = Finsupp.weight 1 e).trans (hq hqe)
            exact h1 (hdeg_e.trans h2.symm)
          · simp [h1, h2]
      have hray_eq : rayPoly ((finLastEquiv K n).symm Ppoly) =
          Ppoly.map (substRay.comp MvPolynomial.coeToMvPowerSeries.ringHom) := by
        rw [rayPoly_eq_map, toMvPowerSeriesPoly_eq_map, AlgEquiv.apply_symm_apply,
          Polynomial.map_map]
      rw [hray_eq]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      apply PowerSeries.ext; intro j
      rw [Polynomial.coeff_map]
      change PowerSeries.coeff j _ = xyCoeff (∏ i ∈ S', gFactor lam i) j k
      have hPpoly_k : Ppoly.coeff k = if k ≤ S'.card then
          ∑ j' ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j' k else 0 := by
        dsimp [Ppoly]
        rw [show (∑ k' ∈ Finset.range (S'.card + 1),
            Polynomial.monomial k'
              (∑ j' ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j' k')).coeff k =
          ∑ k' ∈ Finset.range (S'.card + 1),
            (Polynomial.monomial k'
              (∑ j' ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j' k')).coeff k from
          map_sum (Polynomial.lcoeff _ k) _ _]
        by_cases hk : k ≤ S'.card
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hne; rw [Polynomial.coeff_monomial]; simp [hne]
          · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          rw [Polynomial.coeff_monomial]
          have hne : k' ≠ k := by have := Finset.mem_range.mp hk'; omega
          simp [hne]
      rw [hPpoly_k]
      by_cases hk : k ≤ S'.card
      · simp only [hk, ↓reduceIte, RingHom.comp_apply]
        rw [map_sum, map_sum, Finset.sum_congr rfl fun j' _ ↦ hsubst_hom _ j' (hhomog S' j' k),
          map_sum]
        by_cases hj : j ≤ M
        · rw [Finset.sum_eq_single j]
          · simp [PowerSeries.coeff_C_mul]
          · intro j' _ hne; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [hne.symm]
          · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
        · rw [hzero_big j k (by omega)]
          refine Finset.sum_eq_zero fun j' hj' ↦ ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have hne : j ≠ j' := by have := Finset.mem_range.mp hj'; omega
          simp [hne]
      · simp only [hk, ↓reduceIte, map_zero]
        have hdeg_g : (∏ i ∈ S', gFactor lam i).natDegree = S'.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
          simp [gFactor_eq_X_sub_C]
        rw [xyCoeff_eq_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · -- `natDegree` of `Ppoly` is `S'.card` (monic!).
      rw [AlgEquiv.apply_symm_apply]
      have hdeg_g : (∏ i ∈ S', gFactor lam i).natDegree = S'.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [gFactor_eq_X_sub_C]
      have hmon_g : (∏ i ∈ S', gFactor lam i).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hlc : Ppoly.coeff S'.card = 1 := by
        dsimp [Ppoly]
        rw [show (∑ k' ∈ Finset.range (S'.card + 1),
            Polynomial.monomial k'
              (∑ j' ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j' k')).coeff
              S'.card =
          ∑ k' ∈ Finset.range (S'.card + 1),
            (Polynomial.monomial k'
              (∑ j' ∈ Finset.range (M + 1), xyCoeff (∏ i ∈ S', gFactor lam i) j' k')).coeff
              S'.card from map_sum (Polynomial.lcoeff _ S'.card) _ _]
        rw [Finset.sum_eq_single S'.card]
        · rw [Polynomial.coeff_monomial_same, Finset.sum_eq_single 0]
          · have h1 : (∏ i ∈ S', gFactor lam i).coeff S'.card = 1 := by
              rw [← hdeg_g]; exact hmon_g.leadingCoeff
            simp [xyCoeff_eq_coeff, h1]
          · intro j _ hj0
            have h1 : (∏ i ∈ S', gFactor lam i).coeff S'.card = 1 := by
              rw [← hdeg_g]; exact hmon_g.leadingCoeff
            simp [xyCoeff_eq_coeff, h1, PowerSeries.coeff_one, hj0]
          · intro h'; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h'
        · intro k' _ hne; rw [Polynomial.coeff_monomial]; simp [hne]
        · intro h'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h'
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hlc]; exact one_ne_zero))
      dsimp [Ppoly]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ (Polynomial.natDegree_monomial_le _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
  obtain ⟨Atilde, hAtilde_ray, hAtilde_deg⟩ := hdesc A' T hA'_fac
  obtain ⟨Btilde, hBtilde_ray, hBtilde_deg⟩ := hdesc B' (Finset.univ \ T) hB'_fac
  -- `Atilde * Btilde = f`!
  have hprod_eq : Atilde * Btilde = f := by
    have hray_mul : rayPoly (Atilde * Btilde) = rayPoly f := by
      rw [rayPoly_eq_map, toMvPowerSeriesPoly_eq_map, map_mul, Polynomial.map_mul,
        Polynomial.map_mul]
      change rayPoly Atilde * rayPoly Btilde = _
      rw [hAtilde_ray, hBtilde_ray, ← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ T), rayPoly_eq_map, hlam_fac,
        Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [gFactor_eq_X_sub_C]
    -- `rayPoly` is injective on `MvPolynomial (Fin (n + 1)) K` (evaluating `x ↦ 1` recovers `p`)!
    have hray_inj : Function.Injective (rayPoly (R := K) (n := n)) := by
      intro p q hpq
      apply (finLastEquiv K n).injective
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      apply MvPolynomial.ext; intro e
      have h1 := congr_arg (fun P ↦ (xyCoeff P e.degree k).coeff e) hpq
      have hcoeff_ray : ∀ (r : MvPolynomial (Fin (n + 1)) K),
          (xyCoeff (rayPoly r) e.degree k).coeff e = ((finLastEquiv K n r).coeff k).coeff e := by
        intro r
        simp only [xyCoeff_eq_coeff, rayPoly_eq_map, toMvPowerSeriesPoly_eq_map,
          Polynomial.coeff_map, coeff_coeff_substRay, ↓reduceIte]
        rfl
      rwa [hcoeff_ray p, hcoeff_ray q] at h1
    exact hray_inj hray_mul
  -- Yet neither `Atilde` nor `Btilde` is a unit (their `y`-degrees are `≥ 1`)!
  have hAtilde_nu : ¬ IsUnit Atilde := by
    intro hu
    have hdeg0 : (finLastEquiv K n Atilde).natDegree = 0 := by
      have h1 : Atilde.totalDegree = 0 := by
        obtain ⟨v, hv⟩ := hu.exists_right_inv
        have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm)
        have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hv_ne
        rw [hv, MvPolynomial.totalDegree_one] at hsum; omega
      rw [natDegree_finLastEquiv]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree _ _).trans h1.le)
    rw [hAtilde_deg, hdeg_A_eq, bivToPS_eq_map, hA'_mon.natDegree_map] at hdeg0
    omega
  have hBtilde_nu : ¬ IsUnit Btilde := by
    intro hu
    have hdeg0 : (finLastEquiv K n Btilde).natDegree = 0 := by
      have h1 : Btilde.totalDegree = 0 := by
        obtain ⟨v, hv⟩ := hu.exists_right_inv
        have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm)
        have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hv_ne
        rw [hv, MvPolynomial.totalDegree_one] at hsum; omega
      rw [natDegree_finLastEquiv]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree _ _).trans h1.le)
    rw [hBtilde_deg, hdeg_B_eq, bivToPS_eq_map, hB'_mon.natDegree_map] at hdeg0
    omega
  rcases hirr.isUnit_or_isUnit hprod_eq.symm with h | h
  · exact hAtilde_nu h
  · exact hBtilde_nu h

/-- Theorem 4.3, Item 1 (`thm:lecerf`, `main.tex:478`): under Hypothesis (H) and
$\mathrm{char}(\mathbb{K}) = 0$ or $> d(d-1)$ with $\sigma \ge 2d$, if $f = \prod_{r=1}^s f_r$ is
the factorization of $f$ into irreducible factors over $\mathbb{K}$, then the indicator vectors
$\delta_{S_1}, \dots, \delta_{S_s}$ form a $\mathbb{K}(\mathbf{z})$-basis of the solution space of
$D_{\mathbf{z}, \sigma}$. -/
theorem thm_lecerf_generic {K : Type*} [Field K] [IsAlgClosed K] {n d σ s : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hdeg : f.totalDegree = d) (hH : SatisfiesHypH f)
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K) (hσ : 2 * d ≤ σ)
    {lam : Fin d → MvPowerSeries (Fin n) K}
    (hlam_inj : Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lam i)))
    (hlam_fac : toMvPowerSeriesPoly f = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)))
    {fs : Fin s → MvPolynomial (Fin (n + 1)) K}
    (hfs_irr : ∀ r, Irreducible (fs r)) (hfs_prod : f = ∏ r : Fin s, fs r) :
    let Kz := FractionRing (MvPolynomial (Fin n) K)
    let S : Fin s → Finset (Fin d) :=
      fun r ↦ @Finset.filter (Fin d)
        (fun i ↦ (Polynomial.X - Polynomial.C (lam i)) ∣ toMvPowerSeriesPoly (fs r))
        (Classical.decPred _) Finset.univ
    (∀ r, (S r).Nonempty) ∧
    (Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) ∧
    LinearIndependent Kz (fun r : Fin s ↦ (indicatorVec (S r) : Fin d → Kz)) ∧
    ∀ ℓ : Fin d → Kz,
      IsLecerfSolZ lam σ ℓ ↔
        ∃ c : Fin s → Kz, ℓ = ∑ r : Fin s, c r • (indicatorVec (S r) : Fin d → Kz) := by
  classical
  intro Kz S
  let L := AlgebraicClosure Kz
  let ιK : K →+* L := (algebraMap Kz L).comp (algebraMap K Kz)
  let ιZ : MvPolynomial (Fin n) K →+* L :=
    (algebraMap Kz L).comp (algebraMap (MvPolynomial (Fin n) K) Kz)
  let aGen : Fin n → L := fun i ↦ ιZ (MvPolynomial.X i)
  let fL : MvPolynomial (Fin (n + 1)) L := MvPolynomial.map ιK f
  let lamL : Fin d → MvPowerSeries (Fin n) L := fun i ↦ MvPowerSeries.map ιK (lam i)
  -- Helper: `finLastEquiv` commutes with `MvPolynomial.map ιK`.
  have hfinLast_map : ∀ p : MvPolynomial (Fin (n + 1)) K,
      finLastEquiv L n (MvPolynomial.map ιK p) =
        (finLastEquiv K n p).map (MvPolynomial.map ιK) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h1 : finLastEquiv K n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv K n) r
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
          (Polynomial (MvPolynomial (Fin n) K))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      have h2 : finLastEquiv L n (MvPolynomial.C (ιK r)) =
        Polynomial.C (MvPolynomial.C (ιK r)) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv L n) (ιK r)
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
          (Polynomial (MvPolynomial (Fin n) L))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      rw [MvPolynomial.map_C, h1, h2, Polynomial.map_C, MvPolynomial.map_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add]
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.map_X, map_mul, hp, map_mul, Polynomial.map_mul]
      congr 1
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
      · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C, MvPolynomial.map_X]
  have hdeg_map : ∀ p : MvPolynomial (Fin (n + 1)) K,
      (MvPolynomial.map ιK p).totalDegree = p.totalDegree := by
    intro p
    apply le_antisymm
    · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun e he ↦ ?_
      have hne : p.coeff e ≠ 0 := fun hz ↦
        (MvPolynomial.mem_support_iff.mp he) (by rw [MvPolynomial.coeff_map, hz, map_zero])
      exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun e he ↦ ?_
      have hne : (MvPolynomial.map ιK p).coeff e ≠ 0 := by
        rw [MvPolynomial.coeff_map]
        exact fun hz ↦ (MvPolynomial.mem_support_iff.mp he) (ιK.injective (by simpa using hz))
      exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hfL_deg : fL.totalDegree = d := by rw [hdeg_map, hdeg]
  have hfL_H : SatisfiesHypH fL := by
    have hev0 : evalZeroY fL = (evalZeroY f).map ιK := by
      simp only [evalZeroY_eq_map_finLastEquiv, fL, hfinLast_map, Polynomial.map_map]
      congr 1; apply MvPolynomial.ringHom_ext <;> simp
    refine ⟨by rw [hfL_deg, ← hdeg]; exact hH.one_le_totalDegree,
      by rw [hfinLast_map]; exact hH.monic_y.map _,
      by rw [← natDegree_finLastEquiv, hfinLast_map, hH.monic_y.natDegree_map,
          natDegree_finLastEquiv, hfL_deg, ← hdeg, hH.degreeOf_y_eq_totalDegree], ?_⟩
    rw [hev0, Polynomial.derivative_map]
    have h1 := Polynomial.natDegree_map_eq_of_injective ιK.injective (evalZeroY f)
    have h2 := Polynomial.natDegree_map_eq_of_injective ιK.injective (evalZeroY f).derivative
    change Polynomial.resultant _ _ _ _ ≠ 0
    rw [h1, h2, Polynomial.resultant_map_map]
    exact (map_ne_zero_iff ιK ιK.injective).mpr hH.resultant_ne_zero
  have hcharL : ringChar L = 0 ∨ d * (d - 1) < ringChar L := by
    have heq : ringChar L = ringChar K := by
      have : CharP L (ringChar K) :=
        RingHom.charP_iff_charP ιK (ringChar K) |>.mp (ringChar.charP K)
      exact ringChar.eq L (ringChar K)
    rwa [heq]
  have hlamL_inj : Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lamL i)) := by
    intro i j hij
    have h1 : ∀ t, MvPowerSeries.constantCoeff (lamL t) =
      ιK (MvPowerSeries.constantCoeff (lam t)) :=
      fun t ↦ by simp [lamL]
    dsimp only at hij
    rw [h1, h1] at hij
    exact hlam_inj (ιK.injective hij)
  have hlamL_fac : toMvPowerSeriesPoly fL =
    ∏ i : Fin d, (Polynomial.X - Polynomial.C (lamL i)) := by
    have hmap_to : toMvPowerSeriesPoly fL = (toMvPowerSeriesPoly f).map (MvPowerSeries.map ιK) := by
      rw [toMvPowerSeriesPoly_eq_map, toMvPowerSeriesPoly_eq_map]
      dsimp only [fL]
      rw [hfinLast_map, Polynomial.map_map, Polynomial.map_map]
      congr 1
    rw [hmap_to, hlam_fac, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [lamL]
  -- Each `fs r` satisfies Hypothesis (H) (up to a nonzero scalar) and its ray restriction is
  -- irreducible over `L`!
  have hfs_scale : ∀ r : Fin s, ∃ c : K, c ≠ 0 ∧
      SatisfiesHypH (MvPolynomial.C c⁻¹ * fs r) ∧
      (finLastEquiv K n (MvPolynomial.C c⁻¹ * fs r)).Monic := by
    intro r
    have hdvd : fs r ∣ f := by rw [hfs_prod]; exact Finset.dvd_prod_of_mem fs (Finset.mem_univ r)
    obtain ⟨q, hq⟩ := hdvd
    have hfin : finLastEquiv K n f = finLastEquiv K n (fs r) * finLastEquiv K n q := by
      rw [hq, map_mul]
    have hlc_mul : (finLastEquiv K n (fs r)).leadingCoeff * (finLastEquiv K n q).leadingCoeff =
      1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hfin
      rw [hH.monic_y.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
      exact hlc.symm
    have hu : IsUnit (finLastEquiv K n (fs r)).leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨_, hlc_mul⟩
    have hdeg0 : ((finLastEquiv K n (fs r)).leadingCoeff).totalDegree = 0 := by
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hv_ne
      rw [hv, MvPolynomial.totalDegree_one] at hsum; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    set c : K := ((finLastEquiv K n (fs r)).leadingCoeff).coeff 0
    have hc_ne : c ≠ 0 := MvPolynomial.C_ne_zero.mp (hdeg0 ▸ hu.ne_zero)
    have hC : finLastEquiv K n (MvPolynomial.C c⁻¹) = Polynomial.C (MvPolynomial.C c⁻¹) := by
      have hcomm := AlgEquiv.commutes (finLastEquiv K n) c⁻¹
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (Polynomial (MvPolynomial (Fin n) K))] at hcomm
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
    have hmon : (finLastEquiv K n (MvPolynomial.C c⁻¹ * fs r)).Monic := by
      rw [map_mul, hC, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hdeg0, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    have hgm_irr : Irreducible (MvPolynomial.C c⁻¹ * fs r) := by
      rw [mul_comm]
      exact (associated_mul_unit_right (fs r) _
        ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc_ne)).map MvPolynomial.C)).irreducible (hfs_irr r)
    have hgm_pos : 1 ≤ (MvPolynomial.C c⁻¹ * fs r).totalDegree := by
      by_contra h0
      have hd0 : (MvPolynomial.C c⁻¹ * fs r).totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
      have hne0 := MvPolynomial.C_ne_zero.mp (hd0 ▸ hgm_irr.ne_zero)
      exact hgm_irr.not_isUnit (hd0.symm ▸ (isUnit_iff_ne_zero.mpr hne0).map MvPolynomial.C)
    have hgm_degy : MvPolynomial.degreeOf (Fin.last n) (MvPolynomial.C c⁻¹ * fs r) =
        (MvPolynomial.C c⁻¹ * fs r).totalDegree := by
      let gm := MvPolynomial.C c⁻¹ * fs r
      let q' := MvPolynomial.C c * q
      have hmul : gm * q' = f := by
        dsimp [gm, q']
        calc MvPolynomial.C c⁻¹ * fs r * (MvPolynomial.C c * q)
            = MvPolynomial.C (c⁻¹ * c) * (fs r * q) := by rw [map_mul]; ring
          _ = f := by rw [inv_mul_cancel₀ hc_ne, map_one, one_mul, ← hq]
      have hf_ne : f ≠ 0 := by intro h0; have := hH.one_le_totalDegree; simp [h0] at this
      have hgm_ne : gm ≠ 0 := fun h0 ↦ hf_ne (by rw [← hmul, h0, zero_mul])
      have hq'_ne : q' ≠ 0 := fun h0 ↦ hf_ne (by rw [← hmul, h0, mul_zero])
      have htot := MvPolynomial.totalDegree_mul_of_isDomain hgm_ne hq'_ne
      rw [hmul] at htot
      have hq'_fin_ne : finLastEquiv K n q' ≠ 0 :=
        fun h0 ↦ hq'_ne ((finLastEquiv K n).injective (h0.trans (map_zero _).symm))
      have hnat := hmon.natDegree_mul' hq'_fin_ne
      rw [← map_mul, hmul, natDegree_finLastEquiv, natDegree_finLastEquiv,
        natDegree_finLastEquiv, hH.degreeOf_y_eq_totalDegree] at hnat
      change f.totalDegree =
        MvPolynomial.degreeOf (Fin.last n) gm + MvPolynomial.degreeOf (Fin.last n) q' at hnat
      have hle1 := MvPolynomial.degreeOf_le_totalDegree gm (Fin.last n)
      have hle2 := MvPolynomial.degreeOf_le_totalDegree q' (Fin.last n)
      change MvPolynomial.degreeOf (Fin.last n) gm = gm.totalDegree
      omega
    -- `evalZeroY (C c⁻¹ * fs r)` divides separable `evalZeroY f`, so its resultant is nonzero!
    have hres_ne : (evalZeroY (MvPolynomial.C c⁻¹ * fs r)).resultant
        (evalZeroY (MvPolynomial.C c⁻¹ * fs r)).derivative ≠ 0 := by
      have hdvd0 : evalZeroY (MvPolynomial.C c⁻¹ * fs r) ∣ evalZeroY f := by
        refine ⟨evalZeroY (MvPolynomial.C c * q), ?_⟩
        simp only [evalZeroY_eq_map_finLastEquiv, ← Polynomial.map_mul, ← map_mul]
        congr 2
        calc f = MvPolynomial.C (c⁻¹ * c) * (fs r * q) := by
              rw [inv_mul_cancel₀ hc_ne, map_one, one_mul, ← hq]
          _ = MvPolynomial.C c⁻¹ * fs r * (MvPolynomial.C c * q) := by rw [map_mul]; ring
      have hf_sep : (evalZeroY f).Separable := by
        have hres := hH.resultant_ne_zero
        have hmon0 : (evalZeroY f).Monic := hH.monic_y.map _
        rw [Polynomial.Separable, ← Polynomial.isUnit_resultant_iff_isCoprime hmon0]
        exact isUnit_iff_ne_zero.mpr hres
      have hgm_sep : (evalZeroY (MvPolynomial.C c⁻¹ * fs r)).Separable :=
        Polynomial.Separable.of_dvd hf_sep hdvd0
      have hmon0 : (evalZeroY (MvPolynomial.C c⁻¹ * fs r)).Monic := hmon.map _
      exact ((Polynomial.isUnit_resultant_iff_isCoprime hmon0).mpr hgm_sep).ne_zero
    exact ⟨c, hc_ne, ⟨hgm_pos, hmon, hgm_degy, hres_ne⟩, hmon⟩
  choose cs hcs_ne hcs_H hcs_mon using hfs_scale
  let fsGen : Fin s → MvPolynomial (Fin 2) L :=
    fun r ↦ restrictLine aGen (MvPolynomial.map ιK (fs r))
  have hfsGen_prod : restrictLine aGen fL = ∏ r : Fin s, fsGen r := by
    dsimp [fL, fsGen]
    rw [hfs_prod, map_prod, map_prod]
  have hfsGen_irr : ∀ r : Fin s, Irreducible (fsGen r) := by
    intro r
    let gm := MvPolynomial.C (cs r)⁻¹ * fs r
    have hgm_irr : Irreducible gm := by
      dsimp [gm]; rw [mul_comm]
      exact (associated_mul_unit_right (fs r) _
        ((isUnit_iff_ne_zero.mpr (inv_ne_zero (hcs_ne r))).map MvPolynomial.C)).irreducible
        (hfs_irr r)
    obtain ⟨lam_r, hlam_r_inj, hlam_r_fac⟩ := exists_henselFactorization rfl (hcs_H r)
    have hirr_gm :=
      irreducible_generic_ray_of_irreducible rfl (hcs_H r) hgm_irr hlam_r_inj hlam_r_fac
    have hscale : restrictLine aGen (MvPolynomial.map ιK gm) =
        MvPolynomial.C (ιK (cs r)⁻¹) * fsGen r := by
      dsimp [gm, fsGen]
      rw [map_mul, MvPolynomial.map_C, map_mul]
      have hC : restrictLine aGen (MvPolynomial.C (ιK (cs r)⁻¹)) =
        MvPolynomial.C (ιK (cs r)⁻¹) := by
        simp [MvPolynomial.algebraMap_eq]
      rw [hC]
    dsimp only at hirr_gm
    rw [hscale] at hirr_gm
    have hu : IsUnit (MvPolynomial.C (ιK (cs r)⁻¹) : MvPolynomial (Fin 2) L) :=
      (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ιK ιK.injective).mpr (inv_ne_zero (hcs_ne r)))).map
        MvPolynomial.C
    rw [mul_comm] at hirr_gm
    exact (associated_mul_unit_right (fsGen r) _ hu).symm.irreducible hirr_gm
  -- Apply `thm_lecerf_spec` over `L` at `aGen`!
  have hspec :=
    thm_lecerf_spec hfL_deg hfL_H hcharL hσ hlamL_inj hlamL_fac aGen hfsGen_irr hfsGen_prod
  rcases hspec with ⟨hSL_ne, hSL_disj, _, hSL_iff⟩
  -- The index sets `S r` (from `toMvPowerSeriesPoly (fs r)`) equal `SL r` (from `bivToPS (fsGen
  -- r)`)!
  have hS_eq : ∀ r : Fin s, S r = Finset.univ.filter fun i ↦
      (Polynomial.X - Polynomial.C (evalRay aGen (substRay (lamL i)))) ∣ bivToPS (fsGen r) := by
    intro r
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.dvd_iff_isRoot,
      Polynomial.IsRoot]
    have hcomp : ∀ s : PowerSeries (MvPolynomial (Fin n) K),
        evalRay aGen (PowerSeries.map (MvPolynomial.map ιK) s) = PowerSeries.map ιZ s := by
      intro s; apply PowerSeries.ext; intro m
      simp only [evalRay_eq_map, PowerSeries.coeff_map]
      have hring : (MvPolynomial.eval aGen).comp (MvPolynomial.map ιK) = ιZ := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, ιK, ιZ]
          congr 1
        · intro j; simp [aGen]
      exact congr_fun (congr_arg DFunLike.coe hring) _
    have hsubst_map : ∀ s : MvPowerSeries (Fin n) K,
        substRay (MvPowerSeries.map ιK s) =
          PowerSeries.map (MvPolynomial.map ιK) (substRay s) := by
      intro s
      apply PowerSeries.ext; intro m
      apply MvPolynomial.ext; intro e
      simp only [coeff_coeff_substRay, PowerSeries.coeff_map, MvPolynomial.coeff_map,
        MvPowerSeries.coeff_map]
      split_ifs <;> simp
    have hev_eq : (bivToPS (fsGen r)).eval (evalRay aGen (substRay (lamL i))) =
        PowerSeries.map ιZ (substRay ((toMvPowerSeriesPoly (fs r)).eval (lam i))) := by
      have hmap_fs : toMvPowerSeriesPoly (MvPolynomial.map ιK (fs r)) =
          (toMvPowerSeriesPoly (fs r)).map (MvPowerSeries.map ιK) := by
        rw [toMvPowerSeriesPoly_eq_map, toMvPowerSeriesPoly_eq_map]
        rw [hfinLast_map, Polynomial.map_map, Polynomial.map_map]
        congr 1
      rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hmap_fs,
        show evalRay aGen (substRay (lamL i)) =
          PowerSeries.map ιZ (substRay (lam i)) from by rw [hsubst_map, hcomp]]
      rw [Polynomial.map_map, Polynomial.map_map]
      have hring_eq : (PowerSeries.map ιZ).comp substRay =
          ((evalRay aGen).comp substRay).comp (MvPowerSeries.map ιK) := by
        ext s
        simp only [RingHom.comp_apply, hsubst_map, hcomp]
      rw [← hring_eq]
      exact Polynomial.eval_map_apply ((PowerSeries.map ιZ).comp substRay) (lam i)
    rw [hev_eq]
    have hinj_ps : Function.Injective ((PowerSeries.map ιZ).comp substRay) := by
      intro s₁ s₂ h
      apply MvPowerSeries.ext; intro e
      have h1 := congr_arg (PowerSeries.coeff e.degree) h
      simp only [RingHom.comp_apply, PowerSeries.coeff_map] at h1
      have hιZ_inj : Function.Injective ιZ :=
        (algebraMap Kz L).injective.comp (IsFractionRing.injective (MvPolynomial (Fin n) K) Kz)
      have h2 := congr_arg (fun p : MvPolynomial (Fin n) K ↦ p.coeff e) (hιZ_inj h1)
      simpa [coeff_coeff_substRay] using h2
    exact ⟨fun h0 ↦ by rw [h0, map_zero, map_zero],
      fun h0 ↦ hinj_ps (by rw [RingHom.comp_apply, map_zero]; exact h0)⟩
  have hS_ne : ∀ r, (S r).Nonempty := fun r ↦ by rw [hS_eq]; exact hSL_ne r
  have hS_disj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂) := fun r₁ r₂ hne ↦ by
    dsimp only; rw [hS_eq, hS_eq]; exact hSL_disj hne
  refine ⟨hS_ne, hS_disj, linearIndependent_indicatorVec S hS_ne hS_disj, fun ℓ ↦ ?_⟩
  -- Relate `IsLecerfSolZ lam σ ℓ` directly to `IsLecerfSolSpec lamL σ aGen (algebraMap Kz L ∘ ℓ)`!
  have hentry_eq : ∀ (eqIdx : LecerfEqIdx d σ) (i : Fin d),
      MvPolynomial.eval aGen (lecerfEntryPoly lamL σ eqIdx i) =
        ιZ (lecerfEntryPoly lam σ eqIdx i) := by
    intro eqIdx i
    have hcomp : (MvPolynomial.eval aGen).comp (MvPolynomial.map ιK) = ιZ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, ιK, ιZ]
        congr 1
      · intro j; simp [aGen]
    have hmap_gf : ∀ j : Fin d, gFactor lamL j =
        (gFactor lam j).map (PowerSeries.map (MvPolynomial.map ιK)) := by
      intro j
      rw [gFactor_eq_X_sub_C, gFactor_eq_X_sub_C]
      dsimp only [lamL]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      apply PowerSeries.ext; intro m
      apply MvPolynomial.ext; intro e
      simp only [coeff_coeff_substRay, PowerSeries.coeff_map, MvPolynomial.coeff_map,
        MvPowerSeries.coeff_map]
      split_ifs <;> simp
    have hmap_gc : gCofactor lamL i =
        (gCofactor lam i).map (PowerSeries.map (MvPolynomial.map ιK)) := by
      rw [gCofactor_eq_prod, gCofactor_eq_prod, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ hmap_gf j
    rcases eqIdx with ⟨⟨j, k⟩, _⟩ | ⟨⟨j, k⟩, _⟩
    · rw [lecerfEntryPoly_inl, lecerfEntryPoly_inl, xyCoeff_eq_coeff, xyCoeff_eq_coeff]
      rw [hmap_gc, hmap_gf i, Polynomial.derivative_map, ← Polynomial.map_mul,
        Polynomial.coeff_map, PowerSeries.coeff_map]
      exact congr_fun (congr_arg DFunLike.coe hcomp) _
    · rw [lecerfEntryPoly_inr, lecerfEntryPoly_inr, xyCoeff_eq_coeff, xyCoeff_eq_coeff]
      rw [hmap_gc, hmap_gf i, ← map_derivX, ← Polynomial.map_mul,
        Polynomial.coeff_map, PowerSeries.coeff_map]
      exact congr_fun (congr_arg DFunLike.coe hcomp) _
  have hsol_iff : IsLecerfSolZ lam σ ℓ ↔
      IsLecerfSolSpec lamL σ aGen (fun i ↦ algebraMap Kz L (ℓ i)) := by
    constructor
    · intro hsol eqIdx
      have h1 := congr_arg (algebraMap Kz L) (hsol eqIdx)
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hentry_eq, map_mul]; rfl
    · intro hsol eqIdx
      apply (algebraMap Kz L).injective
      rw [map_sum, map_zero]
      have h1 := hsol eqIdx
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hentry_eq, map_mul]; rfl
  rw [hsol_iff, hSL_iff]
  constructor
  · rintro ⟨cL, hcL⟩
    -- Since each `S r` is nonempty, pick `i_r ∈ S r`: then `cL r = algebraMap Kz L (ℓ i_r)`!
    choose pick hpick using hS_ne
    refine ⟨fun r ↦ ℓ (pick r), ?_⟩
    ext i
    apply (algebraMap Kz L).injective
    have hi_eq := congr_fun hcL i
    rw [hi_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcr : cL r = algebraMap Kz L (ℓ (pick r)) := by
      have hp := congr_fun hcL (pick r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
      rw [Finset.sum_eq_single r] at hp
      · have hmem := hS_eq r ▸ hpick r
        simpa [indicatorVec_apply, hmem] using hp.symm
      · intro t _ htr
        have hni : pick r ∉ S t := Finset.disjoint_left.mp (hS_disj htr.symm) (hpick r)
        have hni' : pick r ∉ Finset.univ.filter fun j ↦
            (Polynomial.X - Polynomial.C (evalRay aGen (substRay (lamL j)))) ∣ bivToPS (fsGen t) :=
          hS_eq t ▸ hni
        simp [indicatorVec_apply, hni']
      · intro h'; exact absurd (Finset.mem_univ r) h'
    rw [hcr, ← hS_eq r]
    congr 1
    rw [indicatorVec_apply, indicatorVec_apply]; split_ifs <;> simp
  · rintro ⟨c, rfl⟩
    refine ⟨fun r ↦ algebraMap Kz L (c r), ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ← hS_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [indicatorVec_apply, indicatorVec_apply]; split_ifs <;> simp

end Papers.arxiv_2402_11915

