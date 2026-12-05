/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.OrdinarySingularity
public import PaperLib.AlgebraicGeometry.SingularityTheory.SimpleCurveSingularity
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Intersection Multiplicities and Ordinary/Non-Ordinary Singularity Witnesses

Formal power series theory in `MvPowerSeries (Fin 2) K` for local intersection multiplicities,
transverse and $A_{2m - 1}$ branch intersections, and concrete witnesses over `ℚ`:

1. Local intersection multiplicity `interMult`, symmetry, unit invariance, unit-vanishing
   `interMult_eq_zero_of_isUnit_left` / `interMult_eq_zero_of_isUnit_right`, transverse
   intersection ($I_0 = 1$), primality of $X_1 \pm X_0^m$, two-branch $A_{2m - 1}$ intersection
   multiplicity ($I_0 = m$), and branch-count / multiplicity extraction from
   `u * ∏ i ∈ s, g i = aSingularity (2 * m - 1)`;
2. Concrete `[Nontrivial]` witnesses over `ℚ`: ordinary double, triple, and non-homogeneous
   quadruple points, the non-quasi-homogeneous ordinary quintic `X₀^5 + X₁^5 + X₀^3 * X₁^3` with
   `μ = 16` and `τ = 15` (sharpness of `r ≤ 4`), and negative witnesses for `MvPowerSeries.order`,
   `IsSmoothBranch`, and `IsOrdinarySingularity`.

## Main declarations
- `interMult`, `interMult_def`, `interMult_comm`,
  `interMult_unit_mul_left`, `interMult_unit_mul_right`,
  `interMult_eq_zero_of_isUnit_left`,
  `interMult_eq_zero_of_isUnit_right`,
  `span_eq_maximalIdeal_of_transverse`,
  `interMult_eq_one_of_transverse`.
- `prime_X_one_sub_X_zero_pow`, `prime_X_one_add_X_zero_pow`,
  `mul_aSingularity_branches`, `interMult_aSingularity_branches`,
  `card_and_interMult_of_prod_eq_aSingularity`.
- `ordinaryDouble_witness`, `ordinaryTriple_witness`,
  `ordinaryQuadruple_witness`, `nonQuasiHomogQuintic`,
  `nonQuasiHomogQuintic_def`,
  `nonQuasiHomogQuintic_isOrdinarySingularity`,
  `milnorNumber_nonQuasiHomogQuintic`,
  `tjurinaNumber_nonQuasiHomogQuintic`,
  `exists_nonOrdinarySingularity_witness`.

## Source correspondence
Corresponds to local intersection multiplicity and $A_{2m - 1}$ two-branch decomposition used
in Section 3 (Proposition 3.7 / `\eqref{con}`, Theorem 1.6 / `\ref{conics}`, Examples 4--5)
of `arXiv:2412.08436` (`source.tex`, lines 121--126, 289--326).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open MvPowerSeries

/-! ### 1. Local intersection multiplicities and $A_{2m - 1}$ branches -/

section IntersectionMultiplicity
variable {K : Type*} [Field K]
/-- The local intersection multiplicity `I₀(f, g) = length_K (K⟦X₀, X₁⟧ ⧸ (f, g))` of two formal
plane curve germs at the origin. -/
noncomputable def interMult (f g : MvPowerSeries (Fin 2) K) : ℕ∞ :=
  Module.length K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {f, g})
/-- Definitional unfolding of `interMult`. -/
theorem interMult_def (f g : MvPowerSeries (Fin 2) K) :
    interMult f g = Module.length K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {f, g}) := by rfl
/-- Symmetry of local intersection multiplicity: `I₀(f, g) = I₀(g, f)`. -/
theorem interMult_comm (f g : MvPowerSeries (Fin 2) K) : interMult f g = interMult g f := by
  rw [interMult_def, interMult_def]
  have h : ({f, g} : Set (MvPowerSeries (Fin 2) K)) = {g, f} := Set.pair_comm f g; rw [h]

private lemma span_unit_mul_left {u f g : MvPowerSeries (Fin 2) K} (hu : IsUnit u) :
    Ideal.span ({u * f, g} : Set (MvPowerSeries (Fin 2) K)) = Ideal.span {f, g} := by
  obtain ⟨u₀, rfl⟩ := hu
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro _ (h1 | h2)
    · rw [h1]
      have hmem : (↑u₀ * f : MvPowerSeries (Fin 2) K) ∈
          Ideal.span ({(↑u₀ : MvPowerSeries (Fin 2) K) * f, g} : Set _) :=
        Ideal.subset_span (Set.mem_insert _ _)
      simpa [← mul_assoc] using Ideal.mul_mem_left _ (↑u₀⁻¹ : MvPowerSeries (Fin 2) K) hmem
    · rw [Set.mem_singleton_iff.mp h2]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Multiplying the first germ by a unit preserves `interMult`. -/
@[simp, grind =] theorem interMult_unit_mul_left {u f g : MvPowerSeries (Fin 2) K}
    (hu : IsUnit u) : interMult (u * f) g = interMult f g := by
  rw [interMult_def, interMult_def]
  exact (Ideal.quotientEquivAlgOfEq K (span_unit_mul_left hu)).toLinearEquiv.length_eq
/-- Multiplying the second germ by a unit preserves `interMult`. -/
@[simp, grind =] theorem interMult_unit_mul_right {u f g : MvPowerSeries (Fin 2) K}
    (hu : IsUnit u) : interMult f (u * g) = interMult f g := by
  rw [interMult_comm, interMult_unit_mul_left hu, interMult_comm]
/-- If the first germ is a unit, then `I₀(f, g) = 0`. -/
@[simp, grind =] theorem interMult_eq_zero_of_isUnit_left {f g : MvPowerSeries (Fin 2) K}
    (hf : IsUnit f) : interMult f g = 0 := by
  rw [interMult_def, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]
  change Ideal.span ({f, g} : Set (MvPowerSeries (Fin 2) K)) = ⊤
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hf
/-- If the second germ is a unit, then `I₀(f, g) = 0`. -/
@[simp, grind =] theorem interMult_eq_zero_of_isUnit_right {f g : MvPowerSeries (Fin 2) K}
    (hg : IsUnit g) : interMult f g = 0 := by
  rw [interMult_comm]; exact interMult_eq_zero_of_isUnit_left hg

private lemma isRelPrime_initialForm_one_of_transverse {f g : MvPowerSeries (Fin 2) K}
    (hf : IsSmoothBranch f) (hg : IsSmoothBranch g)
    (hli : LinearIndependent K
      ![homogeneousComponentPolynomial 1 f, homogeneousComponentPolynomial 1 g]) :
    ∀ d, d ∣ homogeneousComponentPolynomial 1 f →
      d ∣ homogeneousComponentPolynomial 1 g → IsUnit d := fun d hdf hdg ↦ by
  by_contra hnu
  have hf0 : homogeneousComponentPolynomial 1 f ≠ 0 :=
    homogeneousComponentPolynomial_ne_zero_of_order_eq hf
  have hg0 : homogeneousComponentPolynomial 1 g ≠ 0 :=
    homogeneousComponentPolynomial_ne_zero_of_order_eq hg
  have hpf := prime_of_isHomogeneous_one (isHomogeneous_homogeneousComponentPolynomial 1 f) hf0
  have hpg := prime_of_isHomogeneous_one (isHomogeneous_homogeneousComponentPolynomial 1 g) hg0
  have h1 : Associated (homogeneousComponentPolynomial 1 f) d :=
    (hpf.irreducible.dvd_iff.mp hdf).resolve_left hnu
  have h2 : Associated (homogeneousComponentPolynomial 1 g) d :=
    (hpg.irreducible.dvd_iff.mp hdg).resolve_left hnu
  exact (linearIndependent_pair_iff_not_associated hf0 hg0).mp hli (h1.trans h2.symm)

/-- **Transverse intersection ideal theorem**: two smooth branches with linearly independent initial
linear forms generate the maximal ideal of `K⟦X₀, X₁⟧`. -/
theorem span_eq_maximalIdeal_of_transverse {f g : MvPowerSeries (Fin 2) K}
    (hf : IsSmoothBranch f) (hg : IsSmoothBranch g)
    (hli : LinearIndependent K
      ![homogeneousComponentPolynomial 1 f, homogeneousComponentPolynomial 1 g]) :
    Ideal.span {f, g} = IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) K) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ (rfl | rfl)
    · simpa using le_order_iff_mem_maximalIdeal_pow.mp (le_of_eq hf.symm)
    · simpa using le_order_iff_mem_maximalIdeal_pow.mp (le_of_eq hg.symm)
  · simpa using maximalIdeal_pow_le_span_of_isRelPrime_initialForm (m := 1) le_rfl hf hg rfl rfl
      (isRelPrime_initialForm_one_of_transverse hf hg hli)
/-- **Transverse intersection multiplicity theorem**: two smooth branches with linearly independent
initial linear forms have local intersection multiplicity `I₀(f, g) = 1`. -/
theorem interMult_eq_one_of_transverse {f g : MvPowerSeries (Fin 2) K}
    (hf : IsSmoothBranch f) (hg : IsSmoothBranch g)
    (hli : LinearIndependent K
      ![homogeneousComponentPolynomial 1 f, homogeneousComponentPolynomial 1 g]) :
    interMult f g = 1 := by
  rw [interMult_def]
  simpa using length_quotient_span_pair_of_isRelPrime_initialForm (m := 1) le_rfl hf hg rfl rfl
    (isRelPrime_initialForm_one_of_transverse hf hg hli)

private lemma prime_X_one : Prime (X 1 : MvPowerSeries (Fin 2) K) := by
  refine ⟨fun h ↦ one_ne_zero (by
      have hc := congrArg (coeff (Finsupp.single (1 : Fin 2) 1)) h
      rwa [coeff_X, ite_eq_left rfl, map_zero] at hc),
    fun hu ↦ not_isUnit_zero (by
      have hc := isUnit_iff_constantCoeff.mp hu; rwa [constantCoeff_X] at hc),
    fun f g hfg ↦ ?_⟩
  let a : Fin 2 → MvPowerSeries Unit K := fun i ↦ if i = 0 then X () else 0
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [a]
  have hsub_zero {h : MvPowerSeries (Fin 2) K} : X 1 ∣ h ↔ subst a h = 0 := by
    rw [X_dvd_iff, MvPowerSeries.ext_iff]
    have hcoeff (n : ℕ) :
        coeff (Finsupp.single () n) (subst a h) = coeff (Finsupp.single 0 n) h := by
      rw [coeff_subst ha, finsum_eq_single _ (Finsupp.single 0 n)]
      · have hprod : (Finsupp.single (0 : Fin 2) n).prod (fun s k ↦ a s ^ k) =
            (X () : MvPowerSeries Unit K) ^ n := by
          rw [Finsupp.prod_of_support_subset (f := Finsupp.single (0 : Fin 2) n)
            (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [a]
        rw [hprod, X_pow_eq, coeff_monomial_same, smul_eq_mul, mul_one]
      · intro d hd
        by_cases hd1 : d 1 = 0
        · have hd0 : d = Finsupp.single 0 (d 0) :=
            Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd1]
          have hprod : d.prod (fun s k ↦ a s ^ k) = (X () : MvPowerSeries Unit K) ^ (d 0) := by
            rw [Finsupp.prod_of_support_subset (f := d) (s := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
            simp [a, hd1]
          have hne : Finsupp.single () (d 0) ≠ Finsupp.single () n := fun hEq ↦ hd <| by
            have h0 : d 0 = n := by simpa using DFunLike.congr_fun hEq ()
            rw [hd0, h0]
          rw [hprod, X_pow_eq, coeff_monomial, ite_eq_right hne.symm, smul_zero]
        · have hprod : d.prod (fun s k ↦ a s ^ k) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd1) (by simp [a, zero_pow hd1])
          rw [hprod, map_zero, smul_zero]
    refine ⟨fun hh e ↦ ?_, fun hh d hd1 ↦ ?_⟩
    · have he : e = Finsupp.single () (e.toFun ()) := Finsupp.ext fun u ↦ by
        rw [Subsingleton.elim u (), Finsupp.single_eq_same]; rfl
      conv_lhs => rw [he]
      rw [hcoeff, map_zero]
      exact hh _ (Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide))
    · rw [show d = Finsupp.single 0 (d 0) from Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd1],
        ← hcoeff, hh, map_zero]
  rw [hsub_zero, hsub_zero, ← mul_eq_zero, ← subst_mul ha, ← hsub_zero]; exact hfg

private lemma hasSubst_shear (c : K) {m : ℕ} (hm : 1 ≤ m) :
    HasSubst (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPowerSeries (Fin 2) K)
      else X 1 + C c * X 0 ^ m) :=
  hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [zero_pow (by omega : m ≠ 0)]

private noncomputable def shearAut (c : K) {m : ℕ} (hm : 1 ≤ m) :
    MvPowerSeries (Fin 2) K ≃ₐ[K] MvPowerSeries (Fin 2) K := by
  have hcomp_eq (c₁ c₂ : K) (hc : c₁ + c₂ = 0) :
      (fun s : Fin 2 ↦ subst (fun i ↦ if i = 0 then X 0 else X 1 + C c₁ * X 0 ^ m)
        ((fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPowerSeries (Fin 2) K)
          else X 1 + C c₂ * X 0 ^ m) s)) = X := funext fun s ↦ by
    have hs1 := hasSubst_shear c₁ hm
    fin_cases s
    · change subst _ (if (0 : Fin 2) = 0 then X 0 else _) = X 0
      rw [ite_eq_left rfl, subst_X hs1, ite_eq_left rfl]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      change subst _ (if (1 : Fin 2) = 0 then X 0 else _) = X (1 : Fin 2)
      rw [ite_eq_right h10, subst_add hs1, subst_mul hs1, subst_pow hs1, subst_X hs1,
        subst_X hs1, subst_C, ite_eq_right h10, ite_eq_left rfl]
      calc (X (1 : Fin 2) + C c₁ * X 0 ^ m) + C c₂ * X 0 ^ m =
            X (1 : Fin 2) + C (c₁ + c₂) * X 0 ^ m := by rw [map_add]; ring
        _ = X (1 : Fin 2) := by rw [hc, map_zero, zero_mul, add_zero]
  exact AlgEquiv.ofAlgHom (substAlgHom (hasSubst_shear c hm)) (substAlgHom (hasSubst_shear (-c) hm))
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_substAlgHom]
      rw [subst_comp_subst_apply (hasSubst_shear (-c) hm) (hasSubst_shear c hm),
        hcomp_eq c (-c) (add_neg_cancel c), subst_self]; rfl)
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_substAlgHom]
      rw [subst_comp_subst_apply (hasSubst_shear c hm) (hasSubst_shear (-c) hm),
        hcomp_eq (-c) c (neg_add_cancel c), subst_self]; rfl)

private lemma prime_X_one_add_C_mul_X_zero_pow (c : K) {m : ℕ} (hm : 1 ≤ m) :
    Prime (X 1 + C c * X 0 ^ m : MvPowerSeries (Fin 2) K) := by
  have hmap : shearAut c hm (X 1) = X 1 + C c * X 0 ^ m := by
    change substAlgHom (hasSubst_shear c hm) (X 1) = _
    rw [coe_substAlgHom, subst_X (hasSubst_shear c hm)]; simp
  rw [← hmap]; exact (MulEquiv.prime_iff (shearAut c hm).toMulEquiv).mpr prime_X_one

/-- For `m ≥ 1`, the branch `X₁ - X₀^m` is prime in `K⟦X₀, X₁⟧`. -/
theorem prime_X_one_sub_X_zero_pow {m : ℕ} (hm : 1 ≤ m) :
    Prime (X 1 - X 0 ^ m : MvPowerSeries (Fin 2) K) := by
  simpa [sub_eq_add_neg] using prime_X_one_add_C_mul_X_zero_pow (-1 : K) hm
/-- For `m ≥ 1`, the branch `X₁ + X₀^m` is prime in `K⟦X₀, X₁⟧`. -/
theorem prime_X_one_add_X_zero_pow {m : ℕ} (hm : 1 ≤ m) :
    Prime (X 1 + X 0 ^ m : MvPowerSeries (Fin 2) K) := by
  simpa using prime_X_one_add_C_mul_X_zero_pow (1 : K) hm
/-- Factorization of the `A_{2m - 1}` singularity into its two smooth branches. -/
theorem mul_aSingularity_branches {m : ℕ} (hm : 1 ≤ m) :
    (X 1 - X 0 ^ m : MvPowerSeries (Fin 2) K) * (X 1 + X 0 ^ m) = aSingularity (2 * m - 1) := by
  rw [aSingularity_def, show 2 * m - 1 + 1 = 2 * m by omega, two_mul, pow_add]; ring

private lemma mem_span_X0_pow_X1_iff (m : ℕ) (f : MvPowerSeries (Fin 2) K) :
    f ∈ Ideal.span ({X 0 ^ m, X 1} : Set (MvPowerSeries (Fin 2) K)) ↔
      ∀ i < m, coeff (Finsupp.single 0 i) f = 0 := by
  refine ⟨fun hf i hi ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
    rw [map_add, (X_pow_dvd_iff.mp (dvd_mul_left (X 0 ^ m) a)) _ (by simpa using hi),
      (X_dvd_iff.mp (dvd_mul_left (X 1) b)) _ (by simp), add_zero]
  · let f₀ : MvPowerSeries (Fin 2) K := fun d ↦ if d 1 = 0 then coeff d f else 0
    let f₁ : MvPowerSeries (Fin 2) K := fun d ↦ if d 1 = 0 then 0 else coeff d f
    have hsum : f = f₀ + f₁ := ext fun d ↦ by
      rw [map_add]; change coeff d f = (if d 1 = 0 then _ else _) + (if d 1 = 0 then _ else _)
      split_ifs <;> simp
    obtain ⟨a, ha⟩ : X 0 ^ m ∣ f₀ := X_pow_dvd_iff.mpr fun d hd ↦ by
      change (if d 1 = 0 then coeff d f else 0) = 0
      split_ifs with hd1
      · rw [show d = Finsupp.single 0 (d 0) from Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd1]]
        exact hf (d 0) hd
      · rfl
    obtain ⟨b, hb⟩ : X 1 ∣ f₁ := X_dvd_iff.mpr fun d hd1 ↦ by
      change (if d 1 = 0 then 0 else coeff d f) = 0; simp [hd1]
    exact Ideal.mem_span_pair.mpr ⟨a, b, by rw [hsum, ha, hb]; ring⟩

private lemma length_quotient_span_X0_pow_X1 (m : ℕ) :
    Module.length K (MvPowerSeries (Fin 2) K ⧸
      Ideal.span ({X 0 ^ m, X 1} : Set (MvPowerSeries (Fin 2) K))) = m := by
  let I : Ideal (MvPowerSeries (Fin 2) K) := Ideal.span {X 0 ^ m, X 1}
  let desc : (MvPowerSeries (Fin 2) K ⧸ I) →ₗ[K] (Fin m → K) :=
    Submodule.liftQ (I.restrictScalars K)
      { toFun := fun f i ↦ coeff (Finsupp.single 0 i) f
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
      fun f hf ↦ funext fun i ↦
        (mem_span_X0_pow_X1_iff m f).mp ((Submodule.restrictScalars_mem K I f).mp hf) i i.isLt
  let inv : (Fin m → K) →ₗ[K] (MvPowerSeries (Fin 2) K ⧸ I) :=
    { toFun := fun v ↦ Ideal.Quotient.mkₐ K I (∑ i : Fin m, v i • X 0 ^ (i : ℕ))
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have heqv : (MvPowerSeries (Fin 2) K ⧸ I) ≃ₗ[K] (Fin m → K) :=
    LinearEquiv.ofLinearMap desc inv
      (LinearMap.ext fun v ↦ funext fun j ↦ by
        change coeff (Finsupp.single 0 j) (∑ i : Fin m, v i • X 0 ^ (i : ℕ)) = v j
        rw [map_sum, Finset.sum_eq_single j]
        · rw [map_smul, X_pow_eq, coeff_monomial_same, smul_eq_mul, mul_one]
        · intro i _ hne; rw [map_smul, X_pow_eq, coeff_monomial,
            ite_eq_right fun h ↦ hne (Fin.ext (by simpa using (DFunLike.congr_fun h 0).symm)),
            smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot)
      (LinearMap.ext fun x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I (∑ i : Fin m, coeff (Finsupp.single 0 i) f • X 0 ^ (i : ℕ)) =
          Ideal.Quotient.mk I f
        rw [Ideal.Quotient.eq, mem_span_X0_pow_X1_iff]; intro j hj
        rw [map_sub, map_sum, Finset.sum_eq_single ⟨j, hj⟩]
        · simp [X_pow_eq]
        · intro i _ hne; rw [map_smul, X_pow_eq, coeff_monomial,
            ite_eq_right fun h ↦ hne (Fin.ext (by simpa using (DFunLike.congr_fun h 0).symm)),
            smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot)
  have := Module.Finite.equiv heqv.symm
  rw [Module.length_eq_finrank, heqv.finrank_eq, Module.finrank_fin_fun]

/-- **Two-branch $A_{2m - 1}$ intersection multiplicity**: for `(2 : K) ≠ 0`,
`I₀(X₁ - X₀^m, X₁ + X₀^m) = m`. -/
theorem interMult_aSingularity_branches {m : ℕ} (h2 : (2 : K) ≠ 0) :
    interMult (X 1 - X 0 ^ m : MvPowerSeries (Fin 2) K) (X 1 + X 0 ^ m) = m := by
  have hspan : Ideal.span ({X 1 - X 0 ^ m, X 1 + X 0 ^ m} : Set (MvPowerSeries (Fin 2) K)) =
      Ideal.span {X 0 ^ m, X 1} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
    · have hm1 : X 1 - X 0 ^ m ∈ Ideal.span ({X 1 - X 0 ^ m, X 1 + X 0 ^ m} :
          Set (MvPowerSeries (Fin 2) K)) := Ideal.subset_span (Set.mem_insert _ _)
      have hm2 : X 1 + X 0 ^ m ∈ Ideal.span ({X 1 - X 0 ^ m, X 1 + X 0 ^ m} :
          Set (MvPowerSeries (Fin 2) K)) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have scale (z : MvPowerSeries (Fin 2) K) (hz : C (2 : K) * z ∈
          Ideal.span ({X 1 - X 0 ^ m, X 1 + X 0 ^ m} : Set (MvPowerSeries (Fin 2) K))) :
          z ∈ Ideal.span ({X 1 - X 0 ^ m, X 1 + X 0 ^ m} : Set (MvPowerSeries (Fin 2) K)) := by
        have h := Ideal.mul_mem_left _ (C (2 : K)⁻¹) hz
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at h
      rintro _ (rfl | rfl)
      · exact scale _ (by
          have : C (2 : K) * (X 0 ^ m : MvPowerSeries (Fin 2) K) =
              (X 1 + X 0 ^ m) - (X 1 - X 0 ^ m) := by rw [map_ofNat]; ring
          rw [this]; exact Ideal.sub_mem _ hm2 hm1)
      · exact scale _ (by
          have : C (2 : K) * (X 1 : MvPowerSeries (Fin 2) K) =
              (X 1 + X 0 ^ m) + (X 1 - X 0 ^ m) := by rw [map_ofNat]; ring
          rw [this]; exact Ideal.add_mem _ hm2 hm1)
  rw [interMult_def, (Ideal.quotientEquivAlgOfEq K hspan).toLinearEquiv.length_eq]
  exact length_quotient_span_X0_pow_X1 m

private lemma order_X_one_add_C_mul_X_zero_pow (c : K) {m : ℕ} (hm : 1 ≤ m) :
    (X 1 + C c * X 0 ^ m : MvPowerSeries (Fin 2) K).order = 1 := by
  refine order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨?_, fun h0 ↦ ?_⟩
  · rw [Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, map_add, map_mul, map_pow,
      constantCoeff_X, constantCoeff_X, zero_pow (by omega : m ≠ 0), mul_zero, add_zero]
  · have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) h0
    rw [coeff_homogeneousComponentPolynomial, Finsupp.degree_single, ite_eq_left rfl, map_add,
      coeff_X, ite_eq_left rfl, coeff_C_mul, X_pow_eq, coeff_monomial] at hc
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 m := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    rw [ite_eq_right hne, mul_zero, add_zero] at hc; simp at hc

/-- **Product factorization theorem for $A_{2m - 1}$**: if `u * ∏ i ∈ s, g i = aSingularity (2m-1)`
for a unit `u`, smooth branches `g i`, `m ≥ 1`, and `(2 : K) ≠ 0`, then `s.card = 2` and any two
distinct branches `g i, g j` have local intersection multiplicity `I₀(g i, g j) = m`. -/
theorem card_and_interMult_of_prod_eq_aSingularity {ι : Type*} {s : Finset ι} {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : K) ≠ 0) {u : MvPowerSeries (Fin 2) K}
    {g : ι → MvPowerSeries (Fin 2) K} (hu : IsUnit u) (hg : ∀ i ∈ s, IsSmoothBranch (g i))
    (hprod : u * ∏ i ∈ s, g i = aSingularity (2 * m - 1)) :
    s.card = 2 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → interMult (g i) (g j) = m := by
  let p₁ : MvPowerSeries (Fin 2) K := X 1 - X 0 ^ m
  let p₂ : MvPowerSeries (Fin 2) K := X 1 + X 0 ^ m
  have hp₁_ord : p₁.order = 1 := by
    simpa [p₁, sub_eq_add_neg] using order_X_one_add_C_mul_X_zero_pow (-1 : K) hm
  have hp₂_ord : p₂.order = 1 := by
    simpa [p₂] using order_X_one_add_C_mul_X_zero_pow (1 : K) hm
  have hp₁_prime : Prime p₁ := prime_X_one_sub_X_zero_pow hm
  have hmul_eq : u * ∏ i ∈ s, g i = p₁ * p₂ := hprod.trans (mul_aSingularity_branches hm).symm
  have hord_prod : (∏ i ∈ s, g i).order = (s.card : ℕ∞) := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      order_finset_prod_eq_sum (r := fun _ ↦ 1) (g := g) hg
  have hcard : s.card = 2 := by
    have hcard_enat : (s.card : ℕ∞) = (2 : ℕ∞) := by
      rw [← hord_prod, ← order_unit_mul hu, hmul_eq, order_mul_eq_add hp₁_ord hp₂_ord]
      rfl
    exact_mod_cast hcard_enat
  refine ⟨hcard, fun i hi j hj hij ↦ ?_⟩
  classical
  have hs_eq : s = {i, j} := (Finset.eq_of_subset_of_card_le (fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hi) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hj))
    (by rw [hcard, Finset.card_pair hij])).symm
  have hpair : u * (g i * g j) = p₁ * p₂ := by rwa [hs_eq, Finset.prod_pair hij] at hmul_eq
  have hdvd_pair : p₁ ∣ g i * g j := by
    obtain ⟨u₀, rfl⟩ := hu
    exact ⟨↑u₀⁻¹ * p₂, by calc g i * g j = ↑u₀⁻¹ * (↑u₀ * (g i * g j)) := by simp [← mul_assoc]
      _ = p₁ * (↑u₀⁻¹ * p₂) := by rw [hpair]; ring⟩
  have inter_of_dvd {a b : MvPowerSeries (Fin 2) K} (ha : IsSmoothBranch a)
      (hab : u * (a * b) = p₁ * p₂) (hd : p₁ ∣ a) : interMult a b = m := by
    obtain ⟨v, hv_eq⟩ := hd
    have hv : IsUnit v := by
      rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]; intro hc0
      have hv1 : (1 : ℕ∞) ≤ v.order := one_le_order_iff_constCoeff_eq_zero.mpr hc0
      have h2a : ((2 : ℕ) : ℕ∞) ≤ a.order := by
        rw [hv_eq, show ((2 : ℕ) : ℕ∞) = (1 : ℕ∞) + 1 by decide]
        exact (add_le_add hp₁_ord.symm.le hv1).trans le_order_mul
      have ha1 : a.order = 1 := ha
      rw [ha1] at h2a
      exact absurd h2a (by decide)
    have hb_mul : (u * v) * b = p₂ :=
      mul_left_cancel₀ hp₁_prime.ne_zero (by linear_combination hab - u * b * hv_eq)
    obtain ⟨uv, huv⟩ := hu.mul hv
    have hb_eq : b = (↑uv⁻¹ : MvPowerSeries (Fin 2) K) * p₂ := by
      calc b = ↑uv⁻¹ * (↑uv * b) := by simp [← mul_assoc]
        _ = ↑uv⁻¹ * p₂ := by rw [huv, hb_mul]
    rw [hv_eq, mul_comm p₁ v, hb_eq, interMult_unit_mul_left hv,
      interMult_unit_mul_right (Units.isUnit uv⁻¹)]
    exact interMult_aSingularity_branches h2
  rcases hp₁_prime.dvd_or_dvd hdvd_pair with hdi | hdj
  · exact inter_of_dvd (hg i hi) hpair hdi
  · rw [interMult_comm]
    exact inter_of_dvd (hg j hj) (by rw [mul_comm (g j)]; exact hpair) hdj
end IntersectionMultiplicity

/-! ### 2. Concrete `[Nontrivial]` witnesses and sharpness counterexample over `ℚ` -/

section Witnesses
private lemma coe_sub_mvPoly (p q : MvPolynomial (Fin 2) ℚ) :
    ((p - q : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = p - q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p q
private lemma coe_neg_mvPoly (p : MvPolynomial (Fin 2) ℚ) :
    ((-p : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = -p :=
  map_neg MvPolynomial.coeToMvPowerSeries.ringHom p

private lemma isRelPrime_X_zero_X_one :
    IsRelPrime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) := by
  intro d hd0 hd1; by_contra hnu
  have hass : Associated (MvPolynomial.X 0) d :=
    (MvPolynomial.prime_X.irreducible.dvd_iff.mp hd0).resolve_left hnu
  obtain ⟨q, hq⟩ := hass.dvd.trans hd1
  have hev := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) hq; simp at hev

private lemma isRelPrime_C_mul_X_pow (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℕ) :
    ∀ g : MvPolynomial (Fin 2) ℚ,
      g ∣ MvPolynomial.C a * MvPolynomial.X 0 ^ m →
      g ∣ MvPolynomial.C b * MvPolynomial.X 1 ^ n → IsUnit g := fun g ⟨q₀, hq₀⟩ ⟨q₁, hq₁⟩ ↦
  (isRelPrime_X_zero_X_one.pow_left (m := m)).pow_right (n := n)
    ⟨MvPolynomial.C a⁻¹ * q₀, by
      calc MvPolynomial.X 0 ^ m =
            MvPolynomial.C a⁻¹ * (MvPolynomial.C a * MvPolynomial.X 0 ^ m) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
        _ = g * (MvPolynomial.C a⁻¹ * q₀) := by rw [hq₀]; ring⟩
    ⟨MvPolynomial.C b⁻¹ * q₁, by
      calc MvPolynomial.X 1 ^ n =
            MvPolynomial.C b⁻¹ * (MvPolynomial.C b * MvPolynomial.X 1 ^ n) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]
        _ = g * (MvPolynomial.C b⁻¹ * q₁) := by rw [hq₁]; ring⟩

/-- Concrete ordinary double point witness over `ℚ`: `X₀ * X₁` is an ordinary `2`-fold singularity
with `μ = τ = 1`. -/
theorem ordinaryDouble_witness :
    let f : MvPowerSeries (Fin 2) ℚ := X 0 * X 1
    IsOrdinarySingularity 2 f ∧ milnorNumber f = 1 ∧ tjurinaNumber f = 1 := by
  intro f; let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hP : P.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1)
  have hf_coe : f = (P : MvPowerSeries (Fin 2) ℚ) := by
    simp only [f, P, MvPolynomial.coe_mul, MvPolynomial.coe_X]
  have hpart : homogeneousComponentPolynomial 2 f = P := by
    rw [hf_coe, homogeneousComponentPolynomial_coe_of_isHomogeneous hP]
  have hord : IsOrdinarySingularity 2 f := by
    refine ⟨le_rfl, order_eq_nat_iff_le_order_and_ne_zero.mpr
      ⟨hf_coe ▸ le_order_coe_of_isHomogeneous hP,
        hpart ▸ mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)⟩, ?_⟩
    rw [hpart]; refine squarefree_of_isRelPrime_pderiv fun g hg0 hg1 ↦ ?_
    have hd0 : MvPolynomial.pderiv (0 : Fin 2) P = MvPolynomial.X 1 := by
      simp [P, Derivation.leibniz]
    have hd1 : MvPolynomial.pderiv (1 : Fin 2) P = MvPolynomial.X 0 := by
      simp [P, Derivation.leibniz]
    exact isRelPrime_X_zero_X_one (hd1 ▸ hg1) (hd0 ▸ hg0)
  exact ⟨hord, by simpa using hord.milnorNumber_eq,
    by simpa using hord.tjurinaNumber_eq_of_le_four (by omega)⟩

/-- Concrete ordinary triple point witness over `ℚ`: `X₀^3 - X₁^3` is an ordinary `3`-fold
singularity with `μ = τ = 4`. -/
theorem ordinaryTriple_witness :
    let f : MvPowerSeries (Fin 2) ℚ := X 0 ^ 3 - X 1 ^ 3
    IsOrdinarySingularity 3 f ∧ milnorNumber f = 4 ∧ tjurinaNumber f = 4 := by
  intro f; let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 3
  have hP : P.IsHomogeneous 3 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).sub (MvPolynomial.isHomogeneous_X_pow 1 3)
  have hf_coe : f = (P : MvPowerSeries (Fin 2) ℚ) := by
    simp only [f, P, coe_sub_mvPoly, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hpart : homogeneousComponentPolynomial 3 f = P := by
    rw [hf_coe, homogeneousComponentPolynomial_coe_of_isHomogeneous hP]
  have hne : P ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0; simp [P] at this
  have hord : IsOrdinarySingularity 3 f := by
    refine ⟨by omega, order_eq_nat_iff_le_order_and_ne_zero.mpr
      ⟨hf_coe ▸ le_order_coe_of_isHomogeneous hP, hpart ▸ hne⟩, ?_⟩
    rw [hpart]; refine squarefree_of_isRelPrime_pderiv fun g hg0 hg1 ↦ ?_
    have hd0 : MvPolynomial.pderiv (0 : Fin 2) P =
        MvPolynomial.C (3 : ℚ) * MvPolynomial.X 0 ^ 2 := by simp [P, map_ofNat]
    have hd1 : MvPolynomial.pderiv (1 : Fin 2) P =
        MvPolynomial.C (-3 : ℚ) * MvPolynomial.X 1 ^ 2 := by simp [P, map_neg, map_ofNat]
    exact isRelPrime_C_mul_X_pow 3 (-3) (by norm_num) (by norm_num) 2 2 g (hd0 ▸ hg0) (hd1 ▸ hg1)
  exact ⟨hord, by simpa using hord.milnorNumber_eq,
    by simpa using hord.tjurinaNumber_eq_of_le_four (by omega)⟩

/-- Concrete non-homogeneous ordinary quadruple point witness over `ℚ`:
`X₀ * X₁ * (X₀ - X₁) * (X₀ + X₁) + X₀^5` is an ordinary `4`-fold singularity with `μ = τ = 9`. -/
theorem ordinaryQuadruple_witness :
    let f : MvPowerSeries (Fin 2) ℚ := X 0 * X 1 * (X 0 - X 1) * (X 0 + X 1) + X 0 ^ 5
    IsOrdinarySingularity 4 f ∧ milnorNumber f = 9 ∧ tjurinaNumber f = 9 := by
  intro f
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1) *
      (MvPolynomial.X 0 + MvPolynomial.X 1)
  have hP : P.IsHomogeneous 4 := by
    have hX0 := MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)
    have hX1 := MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)
    exact ((hX0.mul hX1).mul (hX0.sub hX1)).mul (hX0.add hX1)
  have hcoe4 : (X 0 * X 1 * (X 0 - X 1) * (X 0 + X 1) : MvPowerSeries (Fin 2) ℚ) = P := by
    simp only [P, MvPolynomial.coe_mul, coe_sub_mvPoly, MvPolynomial.coe_add, MvPolynomial.coe_X]
  have hX5 : ((5 : ℕ) : ℕ∞) ≤ (X 0 ^ 5 : MvPowerSeries (Fin 2) ℚ).order := by
    rw [show (X 0 ^ 5 : MvPowerSeries (Fin 2) ℚ) =
      ((MvPolynomial.X 0 ^ 5 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) by
        simp only [MvPolynomial.coe_pow, MvPolynomial.coe_X]]
    exact le_order_coe_of_isHomogeneous (MvPolynomial.isHomogeneous_X_pow 0 5)
  have hne : P ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval (![2, 1] : Fin 2 → ℚ)) h0
    simp [P] at this; norm_num at this
  have hord4 : (X 0 * X 1 * (X 0 - X 1) * (X 0 + X 1) : MvPowerSeries (Fin 2) ℚ).order =
      ((4 : ℕ) : ℕ∞) :=
    order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨hcoe4 ▸ le_order_coe_of_isHomogeneous hP, by
      rw [hcoe4, homogeneousComponentPolynomial_coe_of_isHomogeneous hP]; exact hne⟩
  have hsq : Squarefree P := by
    refine squarefree_of_isRelPrime_pderiv fun g ⟨q₀, hq₀⟩ ⟨q₁, hq₁⟩ ↦ ?_
    have hP_exp : P =
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 := by
      dsimp [P]; ring
    have hd0 : MvPolynomial.pderiv (0 : Fin 2) P =
        MvPolynomial.C (3 : ℚ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
          MvPolynomial.X 1 ^ 3 := by
      rw [hP_exp]; simp [Derivation.leibniz, map_ofNat]; ring
    have hd1 : MvPolynomial.pderiv (1 : Fin 2) P =
        MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (3 : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
      rw [hP_exp]; simp [Derivation.leibniz, map_ofNat]; ring
    have hgX0 : g ∣ MvPolynomial.C (8 : ℚ) * MvPolynomial.X 0 ^ 5 :=
      ⟨MvPolynomial.C 9 * MvPolynomial.X 0 * MvPolynomial.X 1 * q₀ +
          (MvPolynomial.C 8 * MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2) * q₁, by
        rw [hd0] at hq₀; rw [hd1] at hq₁
        simp only [map_ofNat] at hq₀ hq₁ ⊢
        linear_combination 9 * MvPolynomial.X 0 * MvPolynomial.X 1 * hq₀ +
          (8 * MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 1 ^ 2) * hq₁⟩
    have hgX1 : g ∣ MvPolynomial.C (8 : ℚ) * MvPolynomial.X 1 ^ 5 :=
      ⟨(MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C 8 * MvPolynomial.X 1 ^ 2) * q₀ -
          MvPolynomial.C 9 * MvPolynomial.X 0 * MvPolynomial.X 1 * q₁, by
        rw [hd0] at hq₀; rw [hd1] at hq₁
        simp only [map_ofNat] at hq₀ hq₁ ⊢
        linear_combination (3 * MvPolynomial.X 0 ^ 2 - 8 * MvPolynomial.X 1 ^ 2) * hq₀ -
          9 * MvPolynomial.X 0 * MvPolynomial.X 1 * hq₁⟩
    exact isRelPrime_C_mul_X_pow 8 8 (by norm_num) (by norm_num) 5 5 g hgX0 hgX1
  have hord : IsOrdinarySingularity 4 f :=
    ⟨by omega, order_add_of_order_eq hord4 hX5, by
      rw [show f = X 0 * X 1 * (X 0 - X 1) * (X 0 + X 1) + X 0 ^ 5 from rfl,
        homogeneousComponentPolynomial_add_of_le_order hX5, hcoe4,
        homogeneousComponentPolynomial_coe_of_isHomogeneous hP]
      exact hsq⟩
  exact ⟨hord, by simpa using hord.milnorNumber_eq,
    by simpa using hord.tjurinaNumber_eq_of_le_four le_rfl⟩

/-- The non-quasi-homogeneous ordinary `5`-fold plane curve germ `X₀^5 + X₁^5 + X₀^3 * X₁^3` over
`ℚ`, witnessing sharpness of the `r ≤ 4` threshold for automatic `τ = μ`. -/
noncomputable def nonQuasiHomogQuintic : MvPowerSeries (Fin 2) ℚ :=
  X 0 ^ 5 + X 1 ^ 5 + X 0 ^ 3 * X 1 ^ 3
/-- Definitional unfolding of `nonQuasiHomogQuintic`. -/
theorem nonQuasiHomogQuintic_def :
    nonQuasiHomogQuintic = X 0 ^ 5 + X 1 ^ 5 + X 0 ^ 3 * X 1 ^ 3 := by rfl

private lemma homogeneousComponentPolynomial_five_nonQuasiHomogQuintic :
    homogeneousComponentPolynomial 5 nonQuasiHomogQuintic =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 := by
  let P5 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5
  let P6 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3
  have hP5 : P5.IsHomogeneous 5 :=
    (MvPolynomial.isHomogeneous_X_pow 0 5).add (MvPolynomial.isHomogeneous_X_pow 1 5)
  have hP6 : P6.IsHomogeneous 6 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).mul (MvPolynomial.isHomogeneous_X_pow 1 3)
  have hc5 : (X 0 ^ 5 + X 1 ^ 5 : MvPowerSeries (Fin 2) ℚ) = P5 := by
    simp only [P5, MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hc6 : (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ) = P6 := by
    simp only [P6, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  rw [nonQuasiHomogQuintic_def, hc5, hc6,
    homogeneousComponentPolynomial_add_of_le_order (le_order_coe_of_isHomogeneous hP6),
    homogeneousComponentPolynomial_coe_of_isHomogeneous hP5]

/-- `nonQuasiHomogQuintic` is an ordinary `5`-fold singularity. -/
theorem nonQuasiHomogQuintic_isOrdinarySingularity :
    IsOrdinarySingularity 5 nonQuasiHomogQuintic := by
  let P5 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5
  let P6 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3
  have hP5 : P5.IsHomogeneous 5 :=
    (MvPolynomial.isHomogeneous_X_pow 0 5).add (MvPolynomial.isHomogeneous_X_pow 1 5)
  have hP6 : P6.IsHomogeneous 6 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).mul (MvPolynomial.isHomogeneous_X_pow 1 3)
  have hc5 : (X 0 ^ 5 + X 1 ^ 5 : MvPowerSeries (Fin 2) ℚ) = P5 := by
    simp only [P5, MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hc6 : (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ) = P6 := by
    simp only [P6, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hge5 : ((5 : ℕ) : ℕ∞) ≤ nonQuasiHomogQuintic.order := by
    rw [nonQuasiHomogQuintic_def, hc5, hc6]
    exact le_order_add (le_order_coe_of_isHomogeneous hP5)
      (le_trans (by decide) (le_order_coe_of_isHomogeneous hP6))
  have hne : P5 ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0; simp [P5] at this
  refine ⟨by omega, order_eq_nat_iff_le_order_and_ne_zero.mpr
      ⟨hge5, homogeneousComponentPolynomial_five_nonQuasiHomogQuintic ▸ hne⟩, ?_⟩
  rw [homogeneousComponentPolynomial_five_nonQuasiHomogQuintic]
  refine squarefree_of_isRelPrime_pderiv fun g hg0 hg1 ↦ ?_
  have hd0 : MvPolynomial.pderiv (0 : Fin 2) P5 =
      MvPolynomial.C (5 : ℚ) * MvPolynomial.X 0 ^ 4 := by simp [P5, map_ofNat]
  have hd1 : MvPolynomial.pderiv (1 : Fin 2) P5 =
      MvPolynomial.C (5 : ℚ) * MvPolynomial.X 1 ^ 4 := by simp [P5, map_ofNat]
  exact isRelPrime_C_mul_X_pow 5 5 (by norm_num) (by norm_num) 4 4 g (hd0 ▸ hg0) (hd1 ▸ hg1)

/-- The Milnor number of `nonQuasiHomogQuintic` is `16`. -/
theorem milnorNumber_nonQuasiHomogQuintic : milnorNumber nonQuasiHomogQuintic = 16 := by
  simpa using nonQuasiHomogQuintic_isOrdinarySingularity.milnorNumber_eq

/-- **Sharpness at `r = 5`**: the Tjurina number of `nonQuasiHomogQuintic` is `15 < 16 = μ`. -/
theorem tjurinaNumber_nonQuasiHomogQuintic : tjurinaNumber nonQuasiHomogQuintic = 15 := by
  let f := nonQuasiHomogQuintic
  obtain ⟨h0, h1, hcop⟩ := pderiv_order_and_coprime nonQuasiHomogQuintic_isOrdinarySingularity
  have hpow7 : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℚ) ^ 7 ≤ jacobianIdeal f := by
    rw [jacobianIdeal_eq_span_pair]
    exact maximalIdeal_pow_le_span_of_isRelPrime_initialForm (m := 4) (by omega) h0 h1 rfl rfl hcop
  have hp0 : pderiv (0 : Fin 2) f = C (5 : ℚ) * X 0 ^ 4 + C (3 : ℚ) * X 0 ^ 2 * X 1 ^ 3 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, nonQuasiHomogQuintic_def, map_add, Derivation.leibniz, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne h10, mul_one, mul_zero, smul_eq_mul, add_zero, map_ofNat]
    ring
  have hp1 : pderiv (1 : Fin 2) f = C (5 : ℚ) * X 1 ^ 4 + C (3 : ℚ) * X 0 ^ 3 * X 1 ^ 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [f, nonQuasiHomogQuintic_def, map_add, Derivation.leibniz, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne h01, mul_one, mul_zero, smul_eq_mul, zero_add, map_ofNat]
    ring
  have heuler_rem :
      C (5 : ℚ) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f = -(X 0 ^ 3 * X 1 ^ 3) := by
    rw [hp0, hp1]; simp only [f, nonQuasiHomogQuintic_def, map_ofNat]; ring
  let P6 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3
  have hP6 : P6.IsHomogeneous 6 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).mul (MvPolynomial.isHomogeneous_X_pow 1 3)
  have hc6 : (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ) = P6 := by
    simp only [P6, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hmon_ge6 : ((6 : ℕ) : ℕ∞) ≤ (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ).order :=
    hc6 ▸ le_order_coe_of_isHomogeneous hP6
  have hmon_not_mem : (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ) ∉ jacobianIdeal f := by
    intro hmem; rw [jacobianIdeal_eq_span_pair] at hmem
    have hpm := homogeneousComponentPolynomial_mem_span_of_mem_span_of_isRelPrime (m := 4)
      (by omega) h0 h1 rfl rfl hcop hmem hmon_ge6
    have hP0_eq : homogeneousComponentPolynomial 4 (pderiv 0 f) =
        MvPolynomial.C (5 : ℚ) * MvPolynomial.X 0 ^ 4 := by
      rw [homogeneousComponentPolynomial_pderiv,
        homogeneousComponentPolynomial_five_nonQuasiHomogQuintic]
      simp [map_ofNat]
    have hP1_eq : homogeneousComponentPolynomial 4 (pderiv 1 f) =
        MvPolynomial.C (5 : ℚ) * MvPolynomial.X 1 ^ 4 := by
      rw [homogeneousComponentPolynomial_pderiv,
        homogeneousComponentPolynomial_five_nonQuasiHomogQuintic]
      simp [map_ofNat]
    rw [hP0_eq, hP1_eq, hc6, homogeneousComponentPolynomial_coe_of_isHomogeneous hP6,
      Ideal.mem_span_pair] at hpm
    obtain ⟨A, B, hAB⟩ := hpm
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (biExp 3 3)) hAB
    have hkill (i : Fin 2) (Q : MvPolynomial (Fin 2) ℚ) :
        (Q * (MvPolynomial.C (5 : ℚ) * MvPolynomial.X i ^ 4)).coeff (biExp 3 3) = 0 := by
      rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hsingle
      · exfalso
        have hle : uv.2 i ≤ (biExp 3 3) i := by
          have := DFunLike.congr_fun (Finset.mem_antidiagonal.mp huv) i
          simp only [Finsupp.add_apply] at this; omega
        rw [← hsingle, Finsupp.single_eq_same] at hle
        fin_cases i
        · change 4 ≤ (biExp 3 3) 0 at hle; rw [biExp_zero] at hle; omega
        · change 4 ≤ (biExp 3 3) 1 at hle; rw [biExp_one] at hle; omega
      · simp
    have hrhs : P6.coeff (biExp 3 3) = 1 := by
      simp only [P6, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      change (MvPolynomial.monomial (biExp 3 3) (1 : ℚ)).coeff (biExp 3 3) = 1; simp
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hkill 0 A, hkill 1 B, add_zero, hrhs] at hc
    exact zero_ne_one hc
  have hf_eq_mon : mkMilnor f f = (-5⁻¹ : ℚ) • mkMilnor f (X 0 ^ 3 * X 1 ^ 3) := by
    have h1 : mkMilnor f (C (5 : ℚ) * f) = mkMilnor f (-(X 0 ^ 3 * X 1 ^ 3)) := by
      rw [RingTheory.mkMilnor_eq_iff, ← heuler_rem,
        show C (5 : ℚ) * f - (C (5 : ℚ) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f) =
          X 0 * pderiv 0 f + X 1 * pderiv 1 f by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f 0))
        (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f 1))
    rw [← smul_eq_C_mul, map_smul, map_neg] at h1
    calc mkMilnor f f = (5 : ℚ)⁻¹ • ((5 : ℚ) • mkMilnor f f) := by rw [inv_smul_smul₀ (by norm_num)]
      _ = (-5⁻¹ : ℚ) • mkMilnor f (X 0 ^ 3 * X 1 ^ 3) := by rw [h1, smul_neg, neg_smul]
  let π : MilnorAlgebra f →ₗ[ℚ] TjurinaAlgebra f := (milnorToTjurina f).toLinearMap
  have hker_eq : LinearMap.ker π = Submodule.span ℚ {mkMilnor f (X 0 ^ 3 * X 1 ^ 3)} := by
    ext x; obtain ⟨g, rfl⟩ := RingTheory.mkMilnor_surjective _ f x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change milnorToTjurina f (mkMilnor f g) = 0 ↔ _
    rw [RingTheory.milnorToTjurina_mkMilnor, RingTheory.mkTjurina_eq_zero_iff]
    refine ⟨fun hg_tj ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hg_sup : g ∈ Ideal.span {f} ⊔ jacobianIdeal f := by
        simpa only [RingTheory.tjurinaIdeal_def] using hg_tj
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hg_sup
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      let c₀ : ℚ := constantCoeff c
      have hc_sub : (1 : ℕ∞) ≤ (c - C c₀).order :=
        one_le_order_iff_constCoeff_eq_zero.mpr (by simp [c₀])
      have htail : (c - C c₀) * (X 0 ^ 3 * X 1 ^ 3) ∈ jacobianIdeal f := by
        refine hpow7 (le_order_iff_mem_maximalIdeal_pow.mp ?_)
        have h7 : ((7 : ℕ) : ℕ∞) = 1 + 6 := by decide
        rw [h7]; exact (add_le_add hc_sub hmon_ge6).trans le_order_mul
      refine ⟨-5⁻¹ * c₀, ?_⟩
      have hfc : mkMilnor f (f * c + b) = (-5⁻¹ * c₀ : ℚ) • mkMilnor f (X 0 ^ 3 * X 1 ^ 3) := by
        rw [map_add, RingTheory.mkMilnor_eq_zero_iff.mpr hb, add_zero, map_mul, hf_eq_mon,
          smul_mul_assoc, ← map_mul]
        have hcm :
            mkMilnor f ((X 0 ^ 3 * X 1 ^ 3) * c) = c₀ • mkMilnor f (X 0 ^ 3 * X 1 ^ 3) := by
          rw [← map_smul, RingTheory.mkMilnor_eq_iff, smul_eq_C_mul]
          simpa [show (X 0 ^ 3 * X 1 ^ 3) * c - C c₀ * (X 0 ^ 3 * X 1 ^ 3) =
            (c - C c₀) * (X 0 ^ 3 * X 1 ^ 3) by ring] using htail
        rw [hcm, smul_smul]
      rw [← hab]; exact hfc.symm
    · have hmon_mem : (X 0 ^ 3 * X 1 ^ 3 : MvPowerSeries (Fin 2) ℚ) ∈ tjurinaIdeal f :=
        neg_mem_iff.mp (heuler_rem ▸ Ideal.sub_mem _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal _ f))
            (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ f 0)))
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ f 1)))
      have hdiff : g - C c * (X 0 ^ 3 * X 1 ^ 3) ∈ jacobianIdeal f := by
        rw [← RingTheory.mkMilnor_eq_iff, ← smul_eq_C_mul, map_smul, hc]
      rw [show g = C c * (X 0 ^ 3 * X 1 ^ 3) + (g - C c * (X 0 ^ 3 * X 1 ^ 3)) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmon_mem)
        (RingTheory.jacobianIdeal_le_tjurinaIdeal _ f hdiff)
  have hmon_nz : mkMilnor f (X 0 ^ 3 * X 1 ^ 3) ≠ 0 :=
    fun h ↦ hmon_not_mem (RingTheory.mkMilnor_eq_zero_iff.mp h)
  have hker_len : Module.length ℚ (LinearMap.ker π) = 1 := by
    let e : ℚ ≃ₗ[ℚ] LinearMap.ker π :=
      (LinearEquiv.toSpanNonzeroSingleton ℚ (MilnorAlgebra f) (mkMilnor f (X 0 ^ 3 * X 1 ^ 3))
        hmon_nz).trans (LinearEquiv.ofEq _ _ hker_eq.symm)
    rw [← e.length_eq, Module.length_eq_one]
  have hexact := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
    (Submodule.subtype_injective _) (RingTheory.milnorToTjurina_surjective _ f)
    (LinearMap.exact_subtype_ker_map π)
  have hμ : Module.length ℚ (MilnorAlgebra f) = 16 := by
    rw [← milnorNumber_def]; exact milnorNumber_nonQuasiHomogQuintic
  rw [hμ, hker_len] at hexact; rw [tjurinaNumber_def]
  have hfin : Module.length ℚ (TjurinaAlgebra f) ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at hexact; exact ENat.natCast_ne_top 16 hexact
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hk] at hexact ⊢; norm_cast at hexact ⊢; omega

/-- Concrete negative witnesses on `MvPowerSeries (Fin 2) ℚ` showing non-tautology of
`MvPowerSeries.order`, `IsSmoothBranch`, and `IsOrdinarySingularity` (the cusp `A₂` has order
`2` with non-square-free initial form `X₁^2`). -/
theorem exists_nonOrdinarySingularity_witness :
    (∃ f : MvPowerSeries (Fin 2) ℚ, ¬ ((2 : ℕ∞) ≤ f.order)) ∧
    (∃ f : MvPowerSeries (Fin 2) ℚ, f.order ≠ 1) ∧
    (∃ f : MvPowerSeries (Fin 2) ℚ, ¬ IsSmoothBranch f) ∧
    (∃ f : MvPowerSeries (Fin 2) ℚ, f.order = 2 ∧ ¬ IsOrdinarySingularity 2 f) := by
  have hP2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
    MvPolynomial.isHomogeneous_X_pow 1 2
  have hP3 : (-(MvPolynomial.X 0 ^ 3) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).neg
  have hc2 : (X 1 ^ 2 : MvPowerSeries (Fin 2) ℚ) =
      ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
    simp only [MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hc3 : (-(X 0 ^ 3) : MvPowerSeries (Fin 2) ℚ) =
      ((-(MvPolynomial.X 0 ^ 3) : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
    simp only [coe_neg_mvPoly, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hge3 : ((3 : ℕ) : ℕ∞) ≤ (-(X 0 ^ 3) : MvPowerSeries (Fin 2) ℚ).order :=
    hc3 ▸ le_order_coe_of_isHomogeneous hP3
  have hsub : (aSingularity 2 : MvPowerSeries (Fin 2) ℚ) = X 1 ^ 2 + -(X 0 ^ 3) := by
    rw [aSingularity_def, sub_eq_add_neg]
  have hpart : homogeneousComponentPolynomial 2 (aSingularity 2 : MvPowerSeries (Fin 2) ℚ) =
      MvPolynomial.X 1 ^ 2 := by
    rw [hsub, homogeneousComponentPolynomial_add_of_le_order hge3, hc2,
      homogeneousComponentPolynomial_coe_of_isHomogeneous hP2]
  have hord2 : (X 1 ^ 2 : MvPowerSeries (Fin 2) ℚ).order = ((2 : ℕ) : ℕ∞) :=
    order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨hc2 ▸ le_order_coe_of_isHomogeneous hP2,
      by rw [hc2, homogeneousComponentPolynomial_coe_of_isHomogeneous hP2]
         exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)⟩
  refine ⟨⟨X 0, fun h ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (by
      have h1 := homogeneousComponentPolynomial_eq_zero_of_lt_order
        (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h)
      rw [← MvPolynomial.coe_X,
        homogeneousComponentPolynomial_coe_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ 0)]
        at h1
      exact h1)⟩,
    ⟨0, by rw [order_zero]; decide⟩,
    ⟨0, by rw [isSmoothBranch_iff, order_zero]; decide⟩,
    ⟨aSingularity 2, hsub ▸ order_add_of_order_eq hord2 hge3,
      fun hord ↦ MvPolynomial.prime_X.not_isUnit
        ((hpart ▸ hord.2.2) (MvPolynomial.X 1) (by rw [sq]))⟩⟩
end Witnesses

end Papers.arxiv_2412_08436
