module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.TraceMomentExpansion
public import Papers.arxiv_2410_13558.ZonalRecursion

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Topology.Algebra.MvPolynomial.Aeval

/-!
# Explicit Top Zonal Formula, Deflation, and Orthogonal Group Identities

Formalizes Section 5 (`b_{(f); g} = c_n * a_{(f); g}`, Theorem 5.1, and Eq. (5.5) deflation) and
Section 1 identities (Eqs. (1.1)–(1.3) and Example 2) of Haoming Wang, *An explicit formula for
zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.topZonalExplicitCoeff`,
  `Papers.arxiv_2410_13558.jamesZonalCoeff_indiscrete_eq`,
  `Papers.arxiv_2410_13558.jamesZonalCoeff_indiscrete_self`,
  `Papers.arxiv_2410_13558.jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff`,
  `Papers.arxiv_2410_13558.zonalPoly_indiscrete_eq`: closed-form top zonal coefficients and
  identification with scaled orthogonal group moments.
* `Papers.arxiv_2410_13558.zonalAtOne`, `Papers.arxiv_2410_13558.zonalAtOne_indiscrete`,
  `Papers.arxiv_2410_13558.deflatedMomentCoeff`,
  `Papers.arxiv_2410_13558.deflatedMomentCoeff_indiscrete_left`,
  `Papers.arxiv_2410_13558.deflatedMomentCoeff_indiscrete_right`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_trace_pow_eq_top_zonal_add_deflated`: identity
  evaluation `Z_{(f)}(I_n) = c_n` and deflated trace-moment decomposition.
* `Papers.arxiv_2410_13558.orthHaarExpectation_trace_mul_odd_pow_eq_zero`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_trace_mul_sq`,
  `Papers.arxiv_2410_13558.trace_pow_zero_eq_sum_zonalPoly`,
  `Papers.arxiv_2410_13558.trace_pow_one_eq_sum_zonalPoly`,
  `Papers.arxiv_2410_13558.trace_pow_two_eq_sum_zonalPoly`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_zonalPoly_one_conj`,
  `Papers.arxiv_2410_13558.symmKronDim`, `Papers.arxiv_2410_13558.symmKronVectorNormSq`:
  orthogonal group trace integrals, low-degree trace-power decompositions, reproductive property,
  and symmetric Kronecker identities.
* `Papers.arxiv_2410_13558.erratum_eq5_5_missing_cn_counterexample` and
  `Papers.arxiv_2410_13558.erratum_thm5_1_lower_partition_counterexample`: genuine-carrier
  counterexamples documenting the Section 5 deflation and lower-partition scaling notes.

## Source correspondence

* `inventiones.tex` Section 1 (lines 108–143, Eqs. (1.1)–(1.3) and
  Example 2) and Section 5 (lines 568–605, Eqs. (5.3)–(5.5) and Theorem 5.1).

## Formalization notes

* In `inventiones.tex` Section 5 (line 595, Eq. (5.5)), the
  deflated coefficient formula is printed as `a'_{g;h} = (2f - 1)!! a_{g;h} - b_{f;g} b_{f;h}`,
  omitting division of `b_{f;g} b_{f;h}` by `c_n` (`erratum_eq5_5_missing_cn_counterexample` at
  `n = 2, f = 2`, where the un-divided formula evaluates to `17 / 6 ≠ 4`). Dividing the subtracted
  product by `c_n` (`deflatedMomentCoeff`) restores the exact identity
  `orthHaarExpectation_trace_pow_eq_top_zonal_add_deflated`.
* In `inventiones.tex` Section 5 (line 597, Theorem 5.1), the
  proportionality `b = c_n * a` holds directly for the top partition `κ = (f)`
  (`jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff`), whereas lower partitions
  `κ ≠ (f)` require Eq. (5.5) deflation first (`erratum_thm5_1_lower_partition_counterexample` at
  `n = 2, f = 2, κ = (1, 1)`, where `c_2 * a_{(1,1);(1,1)} = 12 ≠ 2 = b_{(1,1);(1,1)}`).
-/

public section

namespace Papers.arxiv_2410_13558

open Filter Finset Matrix MeasureTheory MvPolynomial
open scoped Matrix

/-! ### Section 5: Explicit top zonal polynomial formula (Theorem 5.1, Eqs. (5.3)–(5.5)) -/

section TopZonalExplicit

/-- Closed-form monomial symmetric coefficient `f! * ∏_{p ∈ g} ((2p - 1)!! / p!)` of `Z_{(f)}`. -/
noncomputable def topZonalExplicitCoeff {f : ℕ} (g : f.Partition) : ℝ :=
  (f.factorial : ℝ) *
    (g.parts.map fun p : ℕ ↦ (Nat.doubleFactorial (2 * p - 1) : ℝ) / (p.factorial : ℝ)).prod

theorem topZonalExplicitCoeff_def {f : ℕ} (g : f.Partition) :
    topZonalExplicitCoeff g = (f.factorial : ℝ) *
      (g.parts.map fun p : ℕ ↦ (Nat.doubleFactorial (2 * p - 1) : ℝ) / (p.factorial : ℝ)).prod := by
  rfl

/-- At the top partition `(f)`, `topZonalExplicitCoeff` equals `(2f - 1)!!`. -/
theorem topZonalExplicitCoeff_indiscrete (f : ℕ) :
    topZonalExplicitCoeff (Nat.Partition.indiscrete f) = (Nat.doubleFactorial (2 * f - 1) : ℝ) := by
  rw [topZonalExplicitCoeff_def]; cases f with
  | zero =>
    have hp : (Nat.Partition.indiscrete 0).parts = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.Partition.indiscrete 0).card_parts_le)
    rw [hp]; simp
  | succ m =>
    have hp : (Nat.Partition.indiscrete (m + 1)).parts = {m + 1} := rfl
    rw [hp, Multiset.map_singleton, Multiset.prod_singleton,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- At the bottom partition `(1^f)`, `topZonalExplicitCoeff` equals `f!`. -/
theorem topZonalExplicitCoeff_bottom (f : ℕ) :
    topZonalExplicitCoeff (bottomPartition f) = (f.factorial : ℝ) := by
  rw [topZonalExplicitCoeff_def, bottomPartition_parts, Multiset.map_replicate,
    show Nat.doubleFactorial (2 * 1 - 1) = 1 by decide, Nat.factorial_one, Nat.cast_one, div_one,
    Multiset.prod_replicate, one_pow, mul_one]

private noncomputable def topPartFactor (k : ℕ) : ℝ :=
  (Nat.doubleFactorial (2 * k - 1) : ℝ) / (k.factorial : ℝ)

private lemma topPartFactor_zero : topPartFactor 0 = 1 := by
  simp [topPartFactor, show Nat.doubleFactorial 0 = 1 by decide]

private lemma topPartFactor_succ_mul (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * topPartFactor (k + 1) = (1 + 2 * (k : ℝ)) * topPartFactor k := by
  dsimp only [topPartFactor]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  cases k with
  | zero =>
    simp [show Nat.doubleFactorial 0 = 1 by decide, show Nat.doubleFactorial 1 = 1 by decide]
  | succ r =>
    have hdf : Nat.doubleFactorial (2 * (r + 1 + 1) - 1) =
        (2 * (r + 1) + 1) * Nat.doubleFactorial (2 * (r + 1) - 1) := by
      rw [show 2 * (r + 1 + 1) - 1 = (2 * (r + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, show (2 * (r + 1) - 1) + 2 = 2 * (r + 1) + 1 by omega]
    rw [hdf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      show ((2 * (r + 1) + 1 : ℕ) : ℝ) = 1 + 2 * ((r + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hk_ne, hfac_ne]

private noncomputable def qPoly (n m : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ Finset.piAntidiag Finset.univ m,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (∏ r : Fin n, topPartFactor (α r))

private noncomputable def qSum (n m : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ α ∈ Finset.piAntidiag Finset.univ m, ∏ r : Fin n, topPartFactor (α r) * y r ^ α r

private lemma aeval_qPoly (n m : ℕ) (y : Fin n → ℝ) :
    MvPolynomial.aeval y (qPoly n m) = qSum n m y := by
  dsimp only [qPoly, qSum]; rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Algebra.algebraMap_self, RingHom.id_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma sum_topZonalExplicitCoeff_msymm_eq_qPoly (n f : ℕ) :
    (∑ g : f.Partition, topZonalExplicitCoeff g • MvPolynomial.msymm (Fin n) ℝ g) =
      (f.factorial : ℝ) • qPoly n f := by
  ext d; rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, qPoly, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = f
  · simp_rw [TauCeti.coeff_msymm (σ := Fin n) ℝ _ hd]
    rw [Finset.sum_eq_single (TauCeti.weightPartition d hd)]
    · simp only [↓reduceIte, mul_one]
      have hd_mem : (d : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ f :=
        Finset.mem_piAntidiag.mpr ⟨by rwa [← Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (d : Fin n → ℕ)]
      · split_ifs with hsymm
        · rw [topZonalExplicitCoeff_def]; congr 1
          rw [TauCeti.weightPartition_parts d hd, Multiset.map_map]
          change (∏ r ∈ d.support, topPartFactor (d r)) = _
          exact Finset.prod_subset (Finset.subset_univ d.support) fun r _ hr ↦ by
            rw [Finsupp.notMem_support_iff.mp hr, topPartFactor_zero]
        · exact absurd (Finsupp.equivFunOnFinite.symm_apply_apply d) hsymm
      · intro α _ hα
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hα (Finsupp.equivFunOnFinite.symm.injective
          (h.trans (Finsupp.equivFunOnFinite.symm_apply_apply d).symm)))
      · intro hm; exact absurd hd_mem hm
    · intro g _ hg; simp [Ne.symm hg]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hlhs : (∑ g : f.Partition,
        topZonalExplicitCoeff g * (MvPolynomial.msymm (Fin n) ℝ g).coeff d) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by
        rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ g hd, mul_zero]
    have hrhs : (∑ α ∈ Finset.piAntidiag Finset.univ f,
        if Finsupp.equivFunOnFinite.symm α = d then ∏ r : Fin n, topPartFactor (α r) else 0) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hd (by
        rw [← heq, Finsupp.degree_eq_sum]; simpa using (Finset.mem_piAntidiag.mp hα).1))
    rw [hlhs, hrhs, mul_zero]

private lemma qSum_zero (n : ℕ) (y : Fin n → ℝ) : qSum n 0 y = 1 := by
  dsimp only [qSum]; rw [Finset.piAntidiag_zero, Finset.sum_singleton]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [topPartFactor_zero]

private noncomputable def qRawDeriv (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ α ∈ Finset.piAntidiag Finset.univ m,
    (∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r) *
      ((α i : ℝ) * topPartFactor (α i) * t ^ (α i - 1))

private lemma hasDerivAt_qSum (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u ↦ qSum n m (Function.update y i u)) (qRawDeriv n m y i t) t := by
  dsimp only [qSum, qRawDeriv]
  refine HasDerivAt.fun_sum fun α _ ↦ ?_
  have hpt : (fun u : ℝ ↦ ∏ r : Fin n, topPartFactor (α r) * Function.update y i u r ^ α r) =
      fun u : ℝ ↦ ((∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r) *
        topPartFactor (α i)) * u ^ α i := by
    ext u; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hrest : (∏ r ∈ Finset.univ.erase i,
          topPartFactor (α r) * Function.update y i u r ^ α r) =
        ∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r :=
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hrest]; ring
  rw [hpt]
  convert ((hasDerivAt_pow (α i) t).const_mul
    ((∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r) * topPartFactor (α i))) using 1
  ring

private lemma qRawDeriv_succ (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    qRawDeriv n (m + 1) y i t =
      qSum n m (Function.update y i t) + 2 * t * qRawDeriv n m y i t := by
  dsimp only [qRawDeriv]
  have hupd_sum : ∀ (γ : Fin n → ℕ) (v : ℕ),
      ∑ r ∈ Finset.univ.erase i, Function.update γ i v r = ∑ r ∈ Finset.univ.erase i, γ r :=
    fun _ _ ↦ Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
  have hupd_prod : ∀ (γ : Fin n → ℕ) (z : Fin n → ℝ) (v : ℕ),
      (∏ r ∈ Finset.univ.erase i, topPartFactor (Function.update γ i v r) *
        z r ^ Function.update γ i v r) =
      ∏ r ∈ Finset.univ.erase i, topPartFactor (γ r) * z r ^ γ r := fun _ _ _ ↦
    Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag Finset.univ (m + 1))
    (fun α : Fin n → ℕ ↦ 1 ≤ α i)]
  have hzero : (∑ α ∈ (Finset.piAntidiag Finset.univ (m + 1)).filter (fun α ↦ ¬ 1 ≤ α i),
      (∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r) *
        ((α i : ℝ) * topPartFactor (α i) * t ^ (α i - 1))) = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by
      simp [show α i = 0 by have := (Finset.mem_filter.mp hα).2; omega]
  rw [hzero, add_zero]
  have hbij : (∑ α ∈ (Finset.piAntidiag Finset.univ (m + 1)).filter (fun α ↦ 1 ≤ α i),
      (∏ r ∈ Finset.univ.erase i, topPartFactor (α r) * y r ^ α r) *
        ((α i : ℝ) * topPartFactor (α i) * t ^ (α i - 1))) =
      ∑ β ∈ Finset.piAntidiag Finset.univ m,
        (∏ r ∈ Finset.univ.erase i, topPartFactor (β r) * y r ^ β r) *
          (((β i + 1 : ℕ) : ℝ) * topPartFactor (β i + 1) * t ^ β i) := by
    refine (Finset.sum_bij (fun β _ ↦ Function.update β i (β i + 1))
      (fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨by
        have hsum_β := (Finset.mem_piAntidiag.mp hβ).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_β ⊢
        rw [Function.update_self, hupd_sum]; omega, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩)
      (fun β₁ _ β₂ _ h ↦ funext fun r ↦ by
        by_cases hri : r = i
        · subst hri; have h1 := congrFun h r; simp at h1; omega
        · simpa [hri] using congrFun h r)
      (fun α hα ↦ by
        obtain ⟨hα_mem, hα_pos⟩ := Finset.mem_filter.mp hα
        refine ⟨Function.update α i (α i - 1), Finset.mem_piAntidiag.mpr ⟨by
          have hsum_α := (Finset.mem_piAntidiag.mp hα_mem).1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_α ⊢
          rw [Function.update_self, hupd_sum]; omega, fun _ _ ↦ Finset.mem_univ _⟩,
          funext fun r ↦ ?_⟩
        by_cases hri : r = i
        · subst hri; simp; omega
        · simp [hri])
      (fun β _ ↦ by rw [hupd_prod, Function.update_self, Nat.add_sub_cancel])).symm
  rw [hbij]
  have hsplit : ∀ β ∈ Finset.piAntidiag Finset.univ m,
      (∏ r ∈ Finset.univ.erase i, topPartFactor (β r) * y r ^ β r) *
        (((β i + 1 : ℕ) : ℝ) * topPartFactor (β i + 1) * t ^ β i) =
      (∏ r : Fin n, topPartFactor (β r) * Function.update y i t r ^ β r) +
        2 * t * ((∏ r ∈ Finset.univ.erase i, topPartFactor (β r) * y r ^ β r) *
          ((β i : ℝ) * topPartFactor (β i) * t ^ (β i - 1))) := fun β _ ↦ by
    have hrest : (∏ r ∈ Finset.univ.erase i, topPartFactor (β r) * Function.update y i t r ^ β r) =
        ∏ r ∈ Finset.univ.erase i, topPartFactor (β r) * y r ^ β r :=
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [topPartFactor_succ_mul (β i),
      ← Finset.mul_prod_erase Finset.univ
        (fun r ↦ topPartFactor (β r) * Function.update y i t r ^ β r) (Finset.mem_univ i),
      Function.update_self, mul_comm (topPartFactor (β i) * t ^ β i), hrest]
    cases β i with
    | zero => simp
    | succ s => simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

private noncomputable def qDeriv1 (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ s ∈ Finset.range m, (2 : ℝ) ^ s * t ^ s * qSum n (m - 1 - s) (Function.update y i t)

private lemma qDeriv1_succ (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    qDeriv1 n (m + 1) y i t = qSum n m (Function.update y i t) + 2 * t * qDeriv1 n m y i t := by
  dsimp only [qDeriv1]; rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show m - (s + 1) = m - 1 - s by omega, pow_succ', pow_succ']; ring

private lemma qRawDeriv_eq_qDeriv1 (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    qRawDeriv n m y i t = qDeriv1 n m y i t := by
  induction m with
  | zero => simp [qRawDeriv, qDeriv1]
  | succ m ih => rw [qRawDeriv_succ, qDeriv1_succ, ih]

private noncomputable def qDeriv2 (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  3 * ∑ s ∈ Finset.range m,
    (s : ℝ) * (2 : ℝ) ^ (s - 1) * t ^ (s - 1) * qSum n (m - 1 - s) (Function.update y i t)

private lemma qDeriv2_succ (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    qDeriv2 n (m + 1) y i t = 3 * qDeriv1 n m y i t + 2 * t * qDeriv2 n m y i t := by
  dsimp only [qDeriv2, qDeriv1]; rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [← mul_assoc (2 * t) 3 _, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show m - (s + 1) = m - 1 - s by omega]; cases s with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    rw [show ((r + 1 + 1 : ℕ) : ℝ) = 1 + ((r + 1 : ℕ) : ℝ) by push_cast; ring,
      pow_succ' (2 : ℝ) r, pow_succ' t r]; ring

private lemma hasDerivAt_qDeriv1 (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (qDeriv1 n m y i) (qDeriv2 n m y i t) t := by
  induction m generalizing t with
  | zero =>
    rw [show qDeriv1 n 0 y i = fun _ ↦ 0 by ext; simp [qDeriv1], show qDeriv2 n 0 y i t = 0 by
      simp [qDeriv2]]
    exact hasDerivAt_const t 0
  | succ m ih =>
    rw [funext (qDeriv1_succ n m y i), qDeriv2_succ]
    have hd_q : HasDerivAt (fun u ↦ qSum n m (Function.update y i u)) (qDeriv1 n m y i t) t :=
      qRawDeriv_eq_qDeriv1 n m y i t ▸ hasDerivAt_qSum n m y i t
    have hd_2t : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert hd_q.add (hd_2t.mul (ih t)) using 1; ring

private lemma deriv_qSum_update_self (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ qSum n m (Function.update y i t)) (y i) =
      ∑ s ∈ Finset.range m, (2 : ℝ) ^ s * y i ^ s * qSum n (m - 1 - s) y := by
  have hd : HasDerivAt (fun t ↦ qSum n m (Function.update y i t)) (qDeriv1 n m y i (y i)) (y i) :=
    qRawDeriv_eq_qDeriv1 n m y i (y i) ▸ hasDerivAt_qSum n m y i (y i)
  rw [hd.deriv]; dsimp only [qDeriv1]; simp [Function.update_eq_self]

private lemma iteratedDeriv_two_qSum_update_self (n m : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    iteratedDeriv 2 (fun t ↦ qSum n m (Function.update y i t)) (y i) =
      3 * ∑ s ∈ Finset.range m,
        (s : ℝ) * (2 : ℝ) ^ (s - 1) * y i ^ (s - 1) * qSum n (m - 1 - s) y := by
  have hd1_eq : deriv (fun t ↦ qSum n m (Function.update y i t)) = qDeriv1 n m y i :=
    funext fun t ↦ (qRawDeriv_eq_qDeriv1 n m y i t ▸ hasDerivAt_qSum n m y i t).deriv
  have h2 : iteratedDeriv 2 (fun t ↦ qSum n m (Function.update y i t)) (y i) =
      deriv (deriv (fun t ↦ qSum n m (Function.update y i t))) (y i) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, hd1_eq, (hasDerivAt_qDeriv1 n m y i (y i)).deriv]
  dsimp only [qDeriv2]; simp [Function.update_eq_self]

private lemma qSum_euler_raw (n m : ℕ) (y : Fin n → ℝ) :
    (∑ i : Fin n, y i * deriv (fun t ↦ qSum n m (Function.update y i t)) (y i)) =
      (m : ℝ) * qSum n m y := by
  have h1 : ∀ i : Fin n, y i * deriv (fun t ↦ qSum n m (Function.update y i t)) (y i) =
      ∑ α ∈ Finset.piAntidiag Finset.univ m,
        (α i : ℝ) * (∏ r : Fin n, topPartFactor (α r) * y r ^ α r) := fun i ↦ by
    rw [(hasDerivAt_qSum n m y i (y i)).deriv]
    dsimp only [qRawDeriv]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    cases α i with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; rw [pow_succ' (y i) r]; ring
  simp_rw [h1]; dsimp only [qSum]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [← Finset.sum_mul]; congr 1; exact_mod_cast (Finset.mem_piAntidiag.mp hα).1

private lemma qSum_euler_psum (n m : ℕ) (y : Fin n → ℝ) :
    (m : ℝ) * qSum n m y =
      ∑ s ∈ Finset.range m, (2 : ℝ) ^ s * (∑ i : Fin n, y i ^ (s + 1)) * qSum n (m - 1 - s) y := by
  rw [← qSum_euler_raw n m y]; simp_rw [deriv_qSum_update_self, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ' (y i) s]; ring

private lemma sum_erase_div_sub_pow {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) (s : ℕ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ (s + 2) / (y i - y j)) =
      ((n : ℝ) - 1 - (s : ℝ) / 2) * (∑ i : Fin n, y i ^ (s + 1)) + (1 / 2 : ℝ) *
        ∑ r ∈ Finset.range s, (∑ i : Fin n, y i ^ (r + 1)) * (∑ j : Fin n, y j ^ (s - r)) := by
  let P : ℕ → ℝ := fun k ↦ ∑ i : Fin n, y i ^ k
  have hP0 : P 0 = (n : ℝ) := by simp [P]
  let S := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ (s + 2) / (y i - y j)
  have hswap : S = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y j ^ (s + 2) / (y j - y i) := by
    dsimp only [S]
    have h1 : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, y i ^ (s + 2) / (y i - y j)) =
        ∑ j : Fin n, if j ≠ i then y i ^ (s + 2) / (y i - y j) else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have h2 : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, y j ^ (s + 2) / (y j - y i)) =
        ∑ j : Fin n, if i ≠ j then y j ^ (s + 2) / (y j - y i) else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
    simp_rw [h1, h2]; exact Finset.sum_comm
  have h2S : 2 * S = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.range (s + 2), y i ^ k * y j ^ (s + 1 - k) := by
    calc 2 * S = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ (s + 2) / (y i - y j)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y j ^ (s + 2) / (y j - y i)) := by
            rw [← hswap]; ring
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (y i ^ (s + 2) / (y i - y j) + y j ^ (s + 2) / (y j - y i)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : y i - y j ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj) (hy h).symm
    have hgeom : (∑ k ∈ Finset.range (s + 2), y i ^ k * y j ^ (s + 1 - k)) * (y i - y j) =
        y i ^ (s + 2) - y j ^ (s + 2) := geom_sum₂_mul (y i) (y j) (s + 2)
    have hpair : y i ^ (s + 2) / (y i - y j) + y j ^ (s + 2) / (y j - y i) =
        (y i ^ (s + 2) - y j ^ (s + 2)) / (y i - y j) := by
      rw [show y j - y i = -(y i - y j) by ring, div_neg, ← sub_eq_add_neg, sub_div]
    rw [hpair, ← hgeom, mul_div_cancel_right₀ _ hij]
  have hinner : ∀ k ∈ Finset.range (s + 2),
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ k * y j ^ (s + 1 - k)) =
        P k * P (s + 1 - k) - P (s + 1) := fun k hk ↦ by
    have hk_le : k ≤ s + 1 := by have := Finset.mem_range.mp hk; omega
    have hall : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, y i ^ k * y j ^ (s + 1 - k)) =
        y i ^ k * P (s + 1 - k) - y i ^ (s + 1) := fun i ↦ by
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ y i ^ k * y j ^ (s + 1 - k))
        (Finset.mem_univ i)
      have hr : (∑ j : Fin n, y i ^ k * y j ^ (s + 1 - k)) = y i ^ k * P (s + 1 - k) :=
        (Finset.mul_sum Finset.univ (fun j ↦ y j ^ (s + 1 - k)) (y i ^ k)).symm
      rw [hr, ← pow_add, show k + (s + 1 - k) = s + 1 by omega] at htot; linarith
    simp_rw [hall]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hcomm_k : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.range (s + 2), y i ^ k * y j ^ (s + 1 - k)) =
      ∑ k ∈ Finset.range (s + 2),
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ k * y j ^ (s + 1 - k) := by
    simp_rw [Finset.sum_comm (s := Finset.univ.erase _)]; exact Finset.sum_comm
  rw [hcomm_k, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h2S
  have hsplit_k : (∑ k ∈ Finset.range (s + 2), P k * P (s + 1 - k)) =
      2 * (n : ℝ) * P (s + 1) + ∑ r ∈ Finset.range s, P (r + 1) * P (s - r) := by
    rw [show s + 2 = (s + 1) + 1 from rfl, Finset.sum_range_succ, Nat.sub_self,
      Finset.sum_range_succ', Nat.sub_zero, hP0]
    have hmid : (∑ r ∈ Finset.range s, P (r + 1) * P (s + 1 - (r + 1))) =
        ∑ r ∈ Finset.range s, P (r + 1) * P (s - r) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_sub_add_right]
    rw [hmid]; ring
  rw [hsplit_k, show ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 by push_cast; ring] at h2S
  change S = ((n : ℝ) - 1 - (s : ℝ) / 2) * P (s + 1) +
    (1 / 2 : ℝ) * ∑ r ∈ Finset.range s, P (r + 1) * P (s - r)
  linarith

private lemma sum_tri_reindex (m : ℕ) (K : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.range m, ∑ r ∈ Finset.range s, K r (s - 1 - r)) =
      ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range (m - 1 - u), K u v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
    have hstep : ∀ u ∈ Finset.range m, (∑ v ∈ Finset.range (m - u), K u v) =
        (∑ v ∈ Finset.range (m - 1 - u), K u v) + K u (m - 1 - u) := fun u hu ↦ by
      have := Finset.mem_range.mp hu
      rw [show m - u = (m - 1 - u) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]

private lemma laplaceBeltramiRadial_qSum (n f : ℕ) {y : Fin n → ℝ} (hy : Function.Injective y) :
    laplaceBeltramiRadial n (qSum n f) y = ((f * (f + 1) : ℕ) : ℝ) * qSum n f y := by
  let P : ℕ → ℝ := fun k ↦ ∑ i : Fin n, y i ^ k
  let Q : ℕ → ℝ := fun k ↦ qSum n k y
  rw [laplaceBeltramiRadial_def]
  have h1 : (∑ i : Fin n, (y i ^ 2 * iteratedDeriv 2 (fun t ↦ qSum n f (Function.update y i t))
        (y i) - ((n : ℝ) - 3) * y i * deriv (fun t ↦ qSum n f (Function.update y i t)) (y i))) =
      (∑ s ∈ Finset.range f, (2 : ℝ) ^ s * (3 * (s : ℝ) / 2) * P (s + 1) * Q (f - 1 - s)) -
        ((n : ℝ) - 3) * ((f : ℝ) * Q f) := by
    rw [Finset.sum_sub_distrib]
    have ha : (∑ i : Fin n, ((n : ℝ) - 3) * y i *
        deriv (fun t ↦ qSum n f (Function.update y i t)) (y i)) = ((n : ℝ) - 3) * ((f : ℝ) * Q f) :=
      by simp_rw [mul_assoc, ← Finset.mul_sum]; rw [qSum_euler_raw]
    have hb : (∑ i : Fin n, y i ^ 2 *
        iteratedDeriv 2 (fun t ↦ qSum n f (Function.update y i t)) (y i)) =
        ∑ s ∈ Finset.range f, (2 : ℝ) ^ s * (3 * (s : ℝ) / 2) * P (s + 1) * Q (f - 1 - s) := by
      simp_rw [iteratedDeriv_two_qSum_update_self, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [P, Q]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; cases s with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ' (2 : ℝ) r, show y i ^ (r + 1 + 1) = y i ^ 2 * y i ^ r by ring]; ring
    rw [ha, hb]
  have hcross : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (y i ^ 2 / (y i - y j)) * deriv (fun t ↦ qSum n f (Function.update y i t)) (y i)) =
      (∑ s ∈ Finset.range f,
        (2 : ℝ) ^ s * ((n : ℝ) - 1 - (s : ℝ) / 2) * P (s + 1) * Q (f - 1 - s)) +
      ∑ s ∈ Finset.range f, ∑ r ∈ Finset.range s,
        (1 / 2 : ℝ) * (2 : ℝ) ^ s * P (r + 1) * P (s - r) * Q (f - 1 - s) := by
    simp_rw [deriv_qSum_update_self, Finset.mul_sum]
    have hcomm1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ s ∈ Finset.range f,
          (y i ^ 2 / (y i - y j)) * ((2 : ℝ) ^ s * y i ^ s * Q (f - 1 - s))) =
        ∑ s ∈ Finset.range f, (2 : ℝ) ^ s * Q (f - 1 - s) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i ^ (s + 2) / (y i - y j)) := by
      simp_rw [Finset.sum_comm (s := Finset.univ.erase _)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show y i ^ (s + 2) = y i ^ 2 * y i ^ s by ring]; ring
    rw [hcomm1]; simp_rw [sum_erase_div_sub_pow hy, mul_add]; rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [P]; ring
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [P]; ring
  have hdouble : (∑ s ∈ Finset.range f, ∑ r ∈ Finset.range s,
      (1 / 2 : ℝ) * (2 : ℝ) ^ s * P (r + 1) * P (s - r) * Q (f - 1 - s)) =
      ∑ u ∈ Finset.range f, (2 : ℝ) ^ u * ((f : ℝ) - 1 - (u : ℝ)) * P (u + 1) * Q (f - 1 - u) := by
    let K : ℕ → ℕ → ℝ := fun u v ↦
      (1 / 2 : ℝ) * (2 : ℝ) ^ (u + v + 1) * P (u + 1) * P (v + 1) * Q (f - 1 - u - 1 - v)
    have hlhs : (∑ s ∈ Finset.range f, ∑ r ∈ Finset.range s,
        (1 / 2 : ℝ) * (2 : ℝ) ^ s * P (r + 1) * P (s - r) * Q (f - 1 - s)) =
        ∑ s ∈ Finset.range f, ∑ r ∈ Finset.range s, K r (s - 1 - r) :=
      Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun r hr ↦ by
        have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; dsimp only [K]
        rw [show r + (s - 1 - r) + 1 = s by omega, show s - 1 - r + 1 = s - r by omega,
          show f - 1 - r - 1 - (s - 1 - r) = f - 1 - s by omega]
    rw [hlhs, sum_tri_reindex f K]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huf := Finset.mem_range.mp hu
    have hinner_u : (∑ v ∈ Finset.range (f - 1 - u), K u v) = (2 : ℝ) ^ u * P (u + 1) *
        (∑ v ∈ Finset.range (f - 1 - u), (2 : ℝ) ^ v * P (v + 1) * Q ((f - 1 - u) - 1 - v)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [K]; rw [show u + v + 1 = (u + v) + 1 from rfl, pow_succ, pow_add]; ring
    rw [hinner_u, ← qSum_euler_psum n (f - 1 - u) y, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one]; dsimp only [Q]; ring
  rw [h1, hcross, hdouble]
  have hcomb : (∑ s ∈ Finset.range f, (2 : ℝ) ^ s * (3 * (s : ℝ) / 2) * P (s + 1) * Q (f - 1 - s)) +
      (∑ s ∈ Finset.range f,
        (2 : ℝ) ^ s * ((n : ℝ) - 1 - (s : ℝ) / 2) * P (s + 1) * Q (f - 1 - s)) +
      (∑ u ∈ Finset.range f,
        (2 : ℝ) ^ u * ((f : ℝ) - 1 - (u : ℝ)) * P (u + 1) * Q (f - 1 - u)) =
      ((n : ℝ) + (f : ℝ) - 2) * ((f : ℝ) * Q f) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      show (f : ℝ) * Q f = ∑ s ∈ Finset.range f, (2 : ℝ) ^ s * P (s + 1) * Q (f - 1 - s)
        from qSum_euler_psum n f y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hgoal : (((n : ℝ) + (f : ℝ) - 2) * ((f : ℝ) * Q f) - ((n : ℝ) - 3) * ((f : ℝ) * Q f)) =
      ((f * (f + 1) : ℕ) : ℝ) * Q f := by push_cast; ring
  linarith

private lemma mvPolynomial_eq_of_aeval_eq_on_injective {n : ℕ} {R₁ R₂ : MvPolynomial (Fin n) ℝ}
    (h : ∀ y : Fin n → ℝ, Function.Injective y →
      MvPolynomial.aeval y R₁ = MvPolynomial.aeval y R₂) : R₁ = R₂ := by
  refine MvPolynomial.funext fun x ↦ ?_; change MvPolynomial.aeval x R₁ = MvPolynomial.aeval x R₂
  let C : ℝ := 1 + ∑ p : Fin n × Fin n, |((p.1.1 : ℝ) - (p.2.1 : ℝ)) / (x p.1 - x p.2)|
  have hC_ge : 1 ≤ C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg fun (p : Fin n × Fin n) (_ : p ∈ Finset.univ) ↦
      abs_nonneg (((p.1.1 : ℝ) - (p.2.1 : ℝ)) / (x p.1 - x p.2))]
  let ySeq : ℕ → Fin n → ℝ := fun m i ↦ x i + (C + (m : ℝ))⁻¹ * (i.1 : ℝ)
  have hy_inj : ∀ m : ℕ, Function.Injective (ySeq m) := fun m i j hij ↦ by
    by_contra hne
    have hpos : 0 < C + (m : ℝ) := by positivity
    have hmul : (C + (m : ℝ)) * (x i - x j) = (j.1 : ℝ) - (i.1 : ℝ) := by
      have hsub : x i - x j = (C + (m : ℝ))⁻¹ * ((j.1 : ℝ) - (i.1 : ℝ)) := by
        dsimp only [ySeq] at hij; linarith
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hx_ne : x i - x j ≠ 0 := fun hx0 ↦ hne (Fin.ext (by
      rw [hx0, mul_zero] at hmul; exact_mod_cast sub_eq_zero.mp hmul.symm)).symm
    have hdiv : C + (m : ℝ) = -(((i.1 : ℝ) - (j.1 : ℝ)) / (x i - x j)) := by
      rw [← neg_div, neg_sub, eq_div_iff hx_ne]; linarith
    have habs : C + (m : ℝ) = |((i.1 : ℝ) - (j.1 : ℝ)) / (x i - x j)| := by
      have := congrArg abs hdiv; rwa [abs_of_pos hpos, abs_neg] at this
    have hle := Finset.single_le_sum (f := fun p : Fin n × Fin n ↦
      |((p.1.1 : ℝ) - (p.2.1 : ℝ)) / (x p.1 - x p.2)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))
    have := Nat.cast_nonneg (α := ℝ) m; dsimp only [C] at habs; linarith
  have htend_inv : Tendsto (fun m : ℕ ↦ (C + (m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left atTop C tendsto_natCast_atTop_atTop)
  have htend_y : Tendsto ySeq atTop (nhds x) := tendsto_pi_nhds.mpr fun i ↦ by
    simpa [ySeq] using tendsto_const_nhds.add (htend_inv.mul_const (i.1 : ℝ))
  have ht1 := (MvPolynomial.continuous_aeval R₁).continuousAt.tendsto.comp htend_y
  have ht2 := (MvPolynomial.continuous_aeval R₂).continuousAt.tendsto.comp htend_y
  rw [Function.comp_def, funext fun m ↦ h (ySeq m) (hy_inj m)] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma indiscrete_dominates {f : ℕ} (g : f.Partition) :
    (Nat.Partition.indiscrete f).Dominates g := by
  rw [Nat.Partition.dominates_iff]; intro k; cases f with
  | zero => rw [Subsingleton.elim g (Nat.Partition.indiscrete 0)]
  | succ m =>
    have hp : (Nat.Partition.indiscrete (m + 1)).parts = {m + 1} := rfl
    rw [hp, Multiset.sort_singleton]; cases k with
    | zero => simp
    | succ r =>
      simp only [List.take_succ_cons, List.take_nil, List.sum_cons, List.sum_nil, add_zero]
      have htake_le : ∀ (L : List ℕ) (j : ℕ), (L.take j).sum ≤ L.sum := fun L ↦ by
        induction L with
        | nil => intro _; simp
        | cons _ tl ih =>
          intro j; cases j with
          | zero => simp
          | succ j' => simp only [List.take_succ_cons, List.sum_cons]; have := ih j'; omega
      exact (htake_le (g.parts.sort (· ≥ ·)) (r + 1)).trans (by rw [Nat.Partition.sum_sort_parts])

private lemma laplaceBeltramiRadialEigenvalue_indiscrete {n f : ℕ} (hfn : f ≤ n) :
    laplaceBeltramiRadialEigenvalue n (padParts n (Nat.Partition.indiscrete f)) =
      ((f * (f + 1) : ℕ) : ℝ) := by
  rw [laplaceBeltramiRadialEigenvalue_def]; cases f with
  | zero =>
    have hp : (Nat.Partition.indiscrete 0).parts = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.Partition.indiscrete 0).card_parts_le)
    simp_rw [padParts_apply, hp]; simp
  | succ m =>
    have hp : (Nat.Partition.indiscrete (m + 1)).parts = {m + 1} := rfl
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [padParts_apply, hp, Multiset.sort_singleton, List.getD_cons_zero]; push_cast; ring
    · intro i _ hi
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hi (Fin.ext h0))
      rw [padParts_apply, hp]; simp [Multiset.sort_singleton, hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma contDiff_aeval_update {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ContDiff ℝ 2 (fun t ↦ MvPolynomial.aeval (Function.update z i t) P) := by
  classical induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ a))
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ r hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    by_cases hri : r = i
    · subst hri; simp only [Function.update_self]; exact hp.mul contDiff_id
    · simp only [Function.update_of_ne hri]; exact hp.mul contDiff_const

/-- James's zonal polynomial coefficient `b_{(f); g}` at the top partition `(f)` coincides with
the closed-form expression `topZonalExplicitCoeff g`. -/
theorem jamesZonalCoeff_indiscrete_eq {f : ℕ} (g : f.Partition) :
    jamesZonalCoeff (Nat.Partition.indiscrete f) g = topZonalExplicitCoeff g := by
  symm; refine jamesZonalCoeff_unique (Nat.Partition.indiscrete f) topZonalExplicitCoeff
    (fun μ hndom ↦ absurd (indiscrete_dominates μ) hndom) (fun μ hstrict ↦ ?_)
    (topZonalExplicitCoeff_bottom f) g
  let P : MvPolynomial (Fin f) ℝ :=
    ∑ ξ : f.Partition, topZonalExplicitCoeff ξ • MvPolynomial.msymm (Fin f) ℝ ξ
  let Q₁ : MvPolynomial (Fin f) ℝ := ∑ ξ : f.Partition,
    (topZonalExplicitCoeff ξ * laplaceBeltramiRadialEigenvalue f (padParts f ξ)) •
      MvPolynomial.msymm (Fin f) ℝ ξ
  let Q₂ : MvPolynomial (Fin f) ℝ := ∑ ξ : f.Partition,
    ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ ξ.StrictlyDominates ν),
      (topZonalExplicitCoeff ξ * laplaceBeltramiUpperCoeff ξ ν) • MvPolynomial.msymm (Fin f) ℝ ν
  have hpoly_eq : Q₁ + Q₂ = ((f * (f + 1) : ℕ) : ℝ) • P := by
    refine mvPolynomial_eq_of_aeval_eq_on_injective fun y hy ↦ ?_
    have hlhs : MvPolynomial.aeval y (Q₁ + Q₂) =
        laplaceBeltramiRadial f (fun z ↦ MvPolynomial.aeval z P) y := by
      have haeval_P : (fun z : Fin f → ℝ ↦ MvPolynomial.aeval z P) = fun z ↦ ∑ ξ : f.Partition,
          topZonalExplicitCoeff ξ * MvPolynomial.aeval z (MvPolynomial.msymm (Fin f) ℝ ξ) := by
        ext z; simp [P, map_sum, map_smul, smul_eq_mul]
      rw [haeval_P, laplaceBeltramiRadial_sum Finset.univ f _ (fun ξ _ i z ↦
        contDiff_const.mul (contDiff_aeval_update (MvPolynomial.msymm (Fin f) ℝ ξ) i z))]
      simp_rw [laplaceBeltramiRadial_smul, laplaceBeltramiRadial_msymm_explicit _ hy,
        mul_add, Finset.sum_add_distrib]
      dsimp only [Q₁, Q₂]; simp only [map_add, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
    have hP_q : (fun z : Fin f → ℝ ↦ MvPolynomial.aeval z P) =
        fun z ↦ (f.factorial : ℝ) * qSum f f z := by
      ext z; rw [show P = (f.factorial : ℝ) • qPoly f f from
        sum_topZonalExplicitCoeff_msymm_eq_qPoly f f, map_smul, smul_eq_mul, aeval_qPoly]
    refine hlhs.trans ?_
    rw [hP_q, laplaceBeltramiRadial_smul, laplaceBeltramiRadial_qSum f f hy, map_smul, smul_eq_mul,
      show MvPolynomial.aeval y P = (f.factorial : ℝ) * qSum f f y from congrFun hP_q y]; ring
  have hcard_μ : μ.parts.card ≤ Fintype.card (Fin f) :=
    (Fintype.card_fin f).symm ▸ μ.card_parts_le
  have hdeg_μ := TauCeti.degree_partWeight μ hcard_μ
  have hcoeff_msymm : ∀ ξ : f.Partition,
      (MvPolynomial.msymm (Fin f) ℝ ξ).coeff (TauCeti.partWeight (Fin f) μ) =
        if μ = ξ then 1 else 0 := fun ξ ↦ by
    rw [TauCeti.coeff_msymm (σ := Fin f) ℝ ξ hdeg_μ,
      TauCeti.weightPartition_partWeight μ hdeg_μ]
  have hce : Q₁.coeff (TauCeti.partWeight (Fin f) μ) + Q₂.coeff (TauCeti.partWeight (Fin f) μ) =
      (((f * (f + 1) : ℕ) : ℝ) • P).coeff (TauCeti.partWeight (Fin f) μ) :=
    (DFunLike.congr_fun (AddMonoidAlgebra.coeff_add Q₁ Q₂) _).symm.trans
      (congrArg (fun R : MvPolynomial (Fin f) ℝ ↦ R.coeff (TauCeti.partWeight (Fin f) μ)) hpoly_eq)
  dsimp only [Q₁, Q₂, P] at hce
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hcoeff_msymm, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hce
  have h2 : (∑ ξ : f.Partition,
      if μ ∈ Finset.univ.filter (fun ν : f.Partition ↦ ξ.StrictlyDominates ν) then
        topZonalExplicitCoeff ξ * laplaceBeltramiUpperCoeff ξ μ else 0) =
      ∑ h' ∈ Finset.univ.filter (fun h' : f.Partition ↦
          (Nat.Partition.indiscrete f).Dominates h' ∧ h'.StrictlyDominates μ),
        topZonalExplicitCoeff h' * laplaceBeltramiUpperCoeff h' μ := by
    have hfilt : Finset.univ.filter (fun h' : f.Partition ↦
          (Nat.Partition.indiscrete f).Dominates h' ∧ h'.StrictlyDominates μ) =
        Finset.univ.filter (fun h' : f.Partition ↦ h'.StrictlyDominates μ) := by
      ext h'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_right (indiscrete_dominates h')]
    rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h2] at hce
  have heig_sub := laplaceBeltramiRadialEigenvalue_sub_eq (n := f)
    (Nat.Partition.indiscrete f) μ (Nat.Partition.indiscrete f).card_parts_le μ.card_parts_le
  rw [laplaceBeltramiRadialEigenvalue_indiscrete le_rfl] at heig_sub
  refine (eq_div_iff (partQuadSum_sub_add_partWeightedSum_sub_pos hstrict).ne').mpr ?_
  rw [← heig_sub]; linarith

/-- Leading top zonal coefficient `b_{(f); (f)} = (2f - 1)!!`. -/
theorem jamesZonalCoeff_indiscrete_self (f : ℕ) :
    jamesZonalCoeff (Nat.Partition.indiscrete f) (Nat.Partition.indiscrete f) =
      (Nat.doubleFactorial (2 * f - 1) : ℝ) := by
  rw [jamesZonalCoeff_indiscrete_eq, topZonalExplicitCoeff_indiscrete]

/-- For `f ≤ n` and every `g ⊢ f`, `b_{(f); g} = c_n * a_{(f); g}`. -/
theorem jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff {n f : ℕ} (hfn : f ≤ n)
    (g : f.Partition) :
    jamesZonalCoeff (Nat.Partition.indiscrete f) g =
      zonalCommonDenom n f * orthMomentPartitionCoeff n f (Nat.Partition.indiscrete f) g := by
  rw [jamesZonalCoeff_indiscrete_eq, zonalCommonDenom_mul_orthMomentPartitionCoeff_indiscrete hfn g,
    topZonalExplicitCoeff_def]

/-- Explicit monomial symmetric expansion of the top zonal polynomial `Z_{(f)}`. -/
theorem zonalPoly_indiscrete_eq (n f : ℕ) :
    zonalPoly n f (Nat.Partition.indiscrete f) =
      ∑ g : f.Partition, topZonalExplicitCoeff g • MvPolynomial.msymm (Fin n) ℝ g := by
  rw [zonalPoly_def]; exact Finset.sum_congr rfl fun g _ ↦ by rw [jamesZonalCoeff_indiscrete_eq]

end TopZonalExplicit

/-! ### Section 5: Identity evaluation `Z_{(f)}(I_n) = c_n` and Eq. (5.5) deflation -/

section Deflation

/-- Evaluation `Z_κ(I_n)` of the zonal polynomial at the `n × n` identity matrix. -/
noncomputable def zonalAtOne (n f : ℕ) (κ : f.Partition) : ℝ :=
  MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℝ)) (zonalPoly n f κ)

theorem zonalAtOne_def (n f : ℕ) (κ : f.Partition) :
    zonalAtOne n f κ = MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℝ)) (zonalPoly n f κ) := by rfl

private lemma msymm_bottomPartition_zero (n : ℕ) :
    MvPolynomial.msymm (Fin n) ℝ (bottomPartition 0) = 1 := by
  ext d; by_cases hd : d = 0
  · subst hd; have hdeg : (0 : Fin n →₀ ℕ).degree = 0 := by simp
    rw [TauCeti.coeff_msymm (σ := Fin n) ℝ (bottomPartition 0) hdeg,
      ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ _) h, MvPolynomial.coeff_one]; simp
  · rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
    refine TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ (bottomPartition 0) fun hdeg ↦ ?_
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have : d i ≤ d.degree := Finsupp.degree_eq_sum d ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Degree-`0` zonal polynomial evaluated at `I_n` equals `1`. -/
theorem zonalAtOne_zero (n : ℕ) (κ : (0 : ℕ).Partition) : zonalAtOne n 0 κ = 1 := by
  rw [Subsingleton.elim κ (bottomPartition 0), zonalAtOne_def, zonalPoly_def,
    Finset.sum_eq_single (bottomPartition 0)]
  · rw [jamesZonalCoeff_bottom, msymm_bottomPartition_zero]; simp
  · intro g _ hg; exact absurd (Subsingleton.elim g (bottomPartition 0)) hg
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Degree-`1` zonal polynomial evaluated at `I_n` equals `n`. -/
theorem zonalAtOne_one (n : ℕ) (κ : (1 : ℕ).Partition) : zonalAtOne n 1 κ = (n : ℝ) := by
  rw [zonalAtOne_def, zonalPoly_one_eq_psum, MvPolynomial.psum_one, map_sum]; simp

/-- Evaluated at `I_n`, `Z_{(f)}(I_n)` equals `zonalCommonDenom n f = n(n + 2)⋯(n + 2f - 2)`. -/
theorem zonalAtOne_indiscrete (n f : ℕ) :
    zonalAtOne n f (Nat.Partition.indiscrete f) = zonalCommonDenom n f := by
  rw [zonalAtOne_def, zonalPoly_indiscrete_eq, sum_topZonalExplicitCoeff_msymm_eq_qPoly, map_smul,
    smul_eq_mul, aeval_qPoly]
  let oneVec : Fin n → ℝ := fun _ ↦ 1
  change (f.factorial : ℝ) * qSum n f oneVec = zonalCommonDenom n f
  induction f with
  | zero => rw [qSum_zero]; simp
  | succ m ih =>
    have heuler1 := qSum_euler_psum n (m + 1) oneVec
    have heuler0 := qSum_euler_psum n m oneVec
    have hsum_one : ∀ k : ℕ, (∑ i : Fin n, oneVec i ^ k) = (n : ℝ) := fun _ ↦ by simp [oneVec]
    simp_rw [hsum_one, Nat.add_sub_cancel] at heuler1; simp_rw [hsum_one] at heuler0
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero] at heuler1
    have htail : (∑ s ∈ Finset.range m,
        (2 : ℝ) ^ (s + 1) * (n : ℝ) * qSum n (m - (s + 1)) oneVec) =
        2 * ((m : ℝ) * qSum n m oneVec) := by
      rw [heuler0, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show m - (s + 1) = m - 1 - s by omega, pow_succ']; ring
    have hstep : ((m + 1 : ℕ) : ℝ) * qSum n (m + 1) oneVec =
        ((n + 2 * m : ℕ) : ℝ) * qSum n m oneVec := by
      rw [htail] at heuler1; push_cast at heuler1 ⊢; linarith
    calc ((m + 1).factorial : ℝ) * qSum n (m + 1) oneVec
        = (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * qSum n (m + 1) oneVec) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ = ((m.factorial : ℝ) * qSum n m oneVec) * ((n + 2 * m : ℕ) : ℝ) := by rw [hstep]; ring
      _ = zonalCommonDenom n (m + 1) := by rw [ih, zonalCommonDenom_succ]

/-- Deflated bivariate orthogonal moment coefficient
`a'_{g;h} = (2f - 1)!! * a_{g;h} - (b_{(f);g} * b_{(f);h}) / c_n`. -/
noncomputable def deflatedMomentCoeff (n f : ℕ) (g h : f.Partition) : ℝ :=
  (Nat.doubleFactorial (2 * f - 1) : ℝ) * orthMomentPartitionCoeff n f g h -
    (jamesZonalCoeff (Nat.Partition.indiscrete f) g *
      jamesZonalCoeff (Nat.Partition.indiscrete f) h) / zonalCommonDenom n f

theorem deflatedMomentCoeff_def (n f : ℕ) (g h : f.Partition) :
    deflatedMomentCoeff n f g h =
      (Nat.doubleFactorial (2 * f - 1) : ℝ) * orthMomentPartitionCoeff n f g h -
        (jamesZonalCoeff (Nat.Partition.indiscrete f) g *
          jamesZonalCoeff (Nat.Partition.indiscrete f) h) / zonalCommonDenom n f := by rfl

/-- Symmetry `a'_{g;h} = a'_{h;g}` of the deflated bivariate moment coefficients. -/
theorem deflatedMomentCoeff_symm (n f : ℕ) (g h : f.Partition) :
    deflatedMomentCoeff n f g h = deflatedMomentCoeff n f h g := by
  rw [deflatedMomentCoeff_def, deflatedMomentCoeff_def, orthMomentPartitionCoeff_symm n f g h,
    mul_comm (jamesZonalCoeff (Nat.Partition.indiscrete f) g)]

/-- Vanishing of the deflated moment coefficient when the left partition is `(f)`. -/
theorem deflatedMomentCoeff_indiscrete_left {n f : ℕ} (hfn : f ≤ n) (hn : 0 < n)
    (h : f.Partition) : deflatedMomentCoeff n f (Nat.Partition.indiscrete f) h = 0 := by
  rw [deflatedMomentCoeff_def, jamesZonalCoeff_indiscrete_self,
    jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff hfn h]
  have hden_ne := zonalCommonDenom_ne_zero hn f; field_simp [hden_ne]; ring

/-- Vanishing of the deflated moment coefficient when the right partition is `(f)`. -/
theorem deflatedMomentCoeff_indiscrete_right {n f : ℕ} (hfn : f ≤ n) (hn : 0 < n)
    (g : f.Partition) : deflatedMomentCoeff n f g (Nat.Partition.indiscrete f) = 0 := by
  rw [deflatedMomentCoeff_symm, deflatedMomentCoeff_indiscrete_left hfn hn g]

private lemma doubleFactorial_pos (k : ℕ) : 0 < k.doubleFactorial := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · decide
    · decide
    · rw [Nat.doubleFactorial_add_two]; exact mul_pos (by omega) (ih m (by omega))

/-- Deflated orthogonal trace-moment decomposition separating `Z_{(f)}(β) Z_{(f)}(l) / c_n` from
the remainder supported strictly on `g ≠ (f)` and `h ≠ (f)`. -/
theorem orthHaarExpectation_trace_pow_eq_top_zonal_add_deflated {n f : ℕ} (hfn : f ≤ n)
    (hn : 0 < n) (β l : Fin n → ℝ) :
    orthHaarExpectation n
        (fun Q ↦ (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ f) =
      (1 / (Nat.doubleFactorial (2 * f - 1) : ℝ)) *
        ((MvPolynomial.aeval β (zonalPoly n f (Nat.Partition.indiscrete f)) *
            MvPolynomial.aeval l (zonalPoly n f (Nat.Partition.indiscrete f))) /
            zonalCommonDenom n f +
          ∑ g ∈ Finset.univ.erase (Nat.Partition.indiscrete f),
            ∑ h ∈ Finset.univ.erase (Nat.Partition.indiscrete f),
              deflatedMomentCoeff n f g h *
                MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ g) *
                MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ h)) := by
  let topf := Nat.Partition.indiscrete f
  have hdf_ne : (Nat.doubleFactorial (2 * f - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleFactorial_pos (2 * f - 1)).ne'
  have herase : (∑ g ∈ Finset.univ.erase topf, ∑ h ∈ Finset.univ.erase topf,
      deflatedMomentCoeff n f g h * MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ g) *
        MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ h)) =
      ∑ g : f.Partition, ∑ h : f.Partition, deflatedMomentCoeff n f g h *
        MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ g) *
        MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ h) := by
    symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ topf)]
    have htop_row : (∑ h : f.Partition, deflatedMomentCoeff n f topf h *
        MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ topf) *
        MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ h)) = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [deflatedMomentCoeff_indiscrete_left hfn hn h]; ring
    rw [htop_row, zero_add]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ topf),
      deflatedMomentCoeff_indiscrete_right hfn hn g]; ring
  have hzprod : (MvPolynomial.aeval β (zonalPoly n f topf) *
      MvPolynomial.aeval l (zonalPoly n f topf)) / zonalCommonDenom n f =
      ∑ g : f.Partition, ∑ h : f.Partition,
        ((jamesZonalCoeff topf g * jamesZonalCoeff topf h) / zonalCommonDenom n f) *
          MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ g) *
          MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ h) := by
    rw [zonalPoly_def, map_sum, map_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [map_smul, smul_eq_mul]; ring
  rw [herase, hzprod, ← Finset.sum_add_distrib, orthHaarExpectation_trace_pow_eq_sum_msymm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [deflatedMomentCoeff_def]; field_simp [hdf_ne]; ring

end Deflation

/-! ### Section 1: Orthogonal group integrals, trace powers, and symmetric Kronecker identities -/

section IntroductionIdentities

/-- Odd-power orthogonal trace integral `𝔼_{H ∈ O(n)}[(tr(A H))^{2k+1}] = 0`. -/
theorem orthHaarExpectation_trace_mul_odd_pow_eq_zero (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    orthHaarExpectation n (fun H ↦ (Matrix.trace (A * H)) ^ (2 * k + 1)) = 0 := by
  have hneg_orth : (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  have hinv := orthHaarExpectation_mul_right n
    (fun H ↦ (Matrix.trace (A * H)) ^ (2 * k + 1)) hneg_orth
  have hpt : (fun H : Matrix (Fin n) (Fin n) ℝ ↦
      (Matrix.trace (A * (H * (-1 : Matrix (Fin n) (Fin n) ℝ)))) ^ (2 * k + 1)) =
      fun H ↦ (-1 : ℝ) * (Matrix.trace (A * H)) ^ (2 * k + 1) := by
    ext H; rw [← mul_assoc, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg,
      Odd.neg_pow ⟨k, rfl⟩]; ring
  rw [hpt, orthHaarExpectation_smul] at hinv; linarith

/-- Quadratic orthogonal trace integral `𝔼_{H ∈ O(n)}[(tr(A H))²] = tr(A Aᵀ) / n` for `0 < n`. -/
theorem orthHaarExpectation_trace_mul_sq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    orthHaarExpectation n (fun H ↦ (Matrix.trace (A * H)) ^ 2) =
      Matrix.trace (A * Aᵀ) / (n : ℝ) := by
  have hexp : (fun H : Matrix (Fin n) (Fin n) ℝ ↦ (Matrix.trace (A * H)) ^ 2) = fun H ↦
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (A p.1 p.2 * A q.1 q.2) * (H p.2 p.1 * H q.2 q.1) :=
    funext fun H ↦ by
      have htr : Matrix.trace (A * H) = ∑ p : Fin n × Fin n, A p.1 p.2 * H p.2 p.1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact (Fintype.sum_prod_type' _).symm
      rw [htr, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hexp, orthHaarExpectation_sum Finset.univ n _ (fun _ _ ↦ by fun_prop)]
  have hinner : ∀ p : Fin n × Fin n, orthHaarExpectation n (fun H ↦ ∑ q : Fin n × Fin n,
        (A p.1 p.2 * A q.1 q.2) * (H p.2 p.1 * H q.2 q.1)) = (A p.1 p.2) ^ 2 * (1 / (n : ℝ)) :=
    fun p ↦ by
      rw [orthHaarExpectation_sum Finset.univ n _ (fun _ _ ↦ by fun_prop), Finset.sum_eq_single p]
      · rw [orthHaarExpectation_smul, show (fun H : Matrix (Fin n) (Fin n) ℝ ↦
          H p.2 p.1 * H p.2 p.1) = fun H ↦ (H p.2 p.1) ^ 2 by ext; ring,
          orthHaarExpectation_entry_sq hn p.2 p.1]; ring
      · intro q _ hqp
        have hne : (p.2, p.1) ≠ (q.2, q.1) := fun h ↦
          hqp (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1).symm
        rw [orthHaarExpectation_smul, orthHaarExpectation_entry_mul_of_ne p.2 p.1 q.2 q.1 hne,
          mul_zero]
      · intro hm; exact absurd (Finset.mem_univ p) hm
  simp_rw [hinner, ← Finset.sum_mul]
  have htr_aa : Matrix.trace (A * Aᵀ) = ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact (Fintype.sum_prod_type' _).symm
  rw [htr_aa]; ring

/-- Quadratic orthogonal trace integral in zonal form
`∑_{κ ⊢ 1} (χ_{2κ}(1) / Z_κ(I_n)) Z_κ(A Aᵀ)`. -/
theorem orthHaarExpectation_trace_mul_sq_eq_zonal {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    orthHaarExpectation n (fun H ↦ (Matrix.trace (A * H)) ^ 2) =
      ∑ κ : (1 : ℕ).Partition, ((chi2kOne κ : ℝ) / zonalAtOne n 1 κ) *
        MvPolynomial.aeval (fun i ↦ (A * Aᵀ) i i) (zonalPoly n 1 κ) := by
  rw [orthHaarExpectation_trace_mul_sq hn A, Finset.sum_eq_single (bottomPartition 1)]
  · rw [chi2kOne_one, zonalAtOne_one, zonalPoly_one_eq_psum, MvPolynomial.psum_one, map_sum]
    simp only [Rat.cast_one, MvPolynomial.aeval_X, Matrix.trace, Matrix.diag]; ring
  · intro κ _ hκ; exact absurd (Subsingleton.elim κ (bottomPartition 1)) hκ
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Degree-`0` trace-power zonal decomposition
`(∑ x_i)^0 = ((2^0 * 0!) / 0!) ∑_{κ ⊢ 0} χ_{2κ}(1) Z_κ(x)`. -/
theorem trace_pow_zero_eq_sum_zonalPoly (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 0 =
      (((2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ)) / (((2 * 0).factorial : ℕ) : ℝ)) *
        ∑ κ : (0 : ℕ).Partition, (chi2kOne κ : ℝ) * MvPolynomial.aeval x (zonalPoly n 0 κ) := by
  rw [Finset.sum_eq_single (bottomPartition 0)]
  · rw [chi2kOne_zero, zonalPoly_def, Finset.sum_eq_single (bottomPartition 0)]
    · rw [jamesZonalCoeff_bottom, msymm_bottomPartition_zero]; simp
    · intro g _ hg; exact absurd (Subsingleton.elim g (bottomPartition 0)) hg
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro g _ hg; exact absurd (Subsingleton.elim g (bottomPartition 0)) hg
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Degree-`1` trace-power zonal decomposition
`(∑ x_i)^1 = ((2^1 * 1!) / 2!) ∑_{κ ⊢ 1} χ_{2κ}(1) Z_κ(x)`. -/
theorem trace_pow_one_eq_sum_zonalPoly (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 1 =
      (((2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) / (((2 * 1).factorial : ℕ) : ℝ)) *
        ∑ κ : (1 : ℕ).Partition, (chi2kOne κ : ℝ) * MvPolynomial.aeval x (zonalPoly n 1 κ) := by
  rw [Finset.sum_eq_single (bottomPartition 1)]
  · rw [chi2kOne_one, zonalPoly_one_eq_psum, MvPolynomial.psum_one, map_sum]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      show (2 * 1).factorial = 2 by decide, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), one_mul,
      Rat.cast_one, MvPolynomial.aeval_X]
  · intro g _ hg; exact absurd (Subsingleton.elim g (bottomPartition 1)) hg
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma partition_two_cases (κ : (2 : ℕ).Partition) :
    κ = Nat.Partition.indiscrete 2 ∨ κ = bottomPartition 2 := by
  have hsum := κ.parts_sum
  by_cases h2 : 2 ∈ κ.parts
  · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h2
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun p hp ↦ by
      have := κ.parts_pos (ht ▸ Multiset.mem_cons_of_mem hp)
      have := Multiset.le_sum_of_mem hp; rw [ht, Multiset.sum_cons] at hsum; omega
    left; exact Nat.Partition.ext (by rw [ht, ht0]; rfl)
  · have hall1 : ∀ p ∈ κ.parts, p = 1 := fun p hp ↦ by
      have := κ.parts_pos hp; have := Multiset.le_sum_of_mem hp
      have : p ≠ 2 := fun h ↦ h2 (h ▸ hp); omega
    right; refine Nat.Partition.ext ?_; rw [bottomPartition_parts]
    have hs := congrArg Multiset.sum (Multiset.eq_replicate.mpr ⟨rfl, hall1⟩)
    rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    exact Multiset.eq_replicate.mpr ⟨hs.symm, hall1⟩

private lemma indiscrete_two_ne_bottomPartition_two :
    Nat.Partition.indiscrete 2 ≠ bottomPartition 2 := fun h ↦ by
  have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
  have hc1 : (Nat.Partition.indiscrete 2).parts.card = 1 := rfl
  rw [hc1, card_parts_bottomPartition] at hc; omega

private lemma univ_partition_two :
    (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, bottomPartition 2} := by
  ext κ; simp [partition_two_cases κ]

private lemma aeval_msymm_two_add (n : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.aeval x (MvPolynomial.msymm (Fin n) ℝ (Nat.Partition.indiscrete 2)) =
      ∑ i : Fin n, x i ^ 2 ∧
    2 * MvPolynomial.aeval x (MvPolynomial.msymm (Fin n) ℝ (bottomPartition 2)) =
      (∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2 := by
  have h1 : MvPolynomial.aeval x (MvPolynomial.msymm (Fin n) ℝ (Nat.Partition.indiscrete 2)) =
      ∑ i : Fin n, x i ^ 2 := by
    have hpoly : MvPolynomial.msymm (Fin n) ℝ (Nat.Partition.indiscrete 2) =
        ∑ i : Fin n, MvPolynomial.X i ^ 2 := by
      ext d; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_X_pow]
      by_cases hd : ∃ i : Fin n, d = Finsupp.single i 2
      · obtain ⟨i, rfl⟩ := hd
        have hdeg : (Finsupp.single i 2 : Fin n →₀ ℕ).degree = 2 := by simp
        have hwp : TauCeti.weightPartition (Finsupp.single i 2 : Fin n →₀ ℕ) hdeg =
            Nat.Partition.indiscrete 2 := Nat.Partition.ext (by
          rw [TauCeti.weightPartition_parts, Finsupp.support_single i (by decide)]
          change Multiset.map ⇑(Finsupp.single i 2) {i} = {2}; simp)
        rw [TauCeti.coeff_msymm (σ := Fin n) ℝ _ hdeg,
          ite_eq_left_iff.mpr fun h ↦ absurd hwp h, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦
            absurd ((Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)).mp h) hji
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h.symm⟩ hd]
        by_cases hdeg : d.degree = 2
        · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ _ hdeg]
          refine ite_eq_right_iff.mpr fun hwp ↦ False.elim (hd ?_)
          have hp := congrArg Nat.Partition.parts hwp; rw [TauCeti.weightPartition_parts] at hp
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by
            have hc := congrArg Multiset.card hp; rw [Multiset.card_map] at hc; exact hc)
          refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
          by_cases hji : j = i
          · subst hji; have hs : ∑ r ∈ d.support, d r = 2 := by
              rw [Finset.sum_subset (Finset.subset_univ _) (fun _ _ hr ↦
                Finsupp.notMem_support_iff.mp hr), ← Finsupp.degree_eq_sum]; exact hdeg
            rw [hi, Finset.sum_singleton] at hs; simp [hs]
          · simpa [hji] using Finsupp.notMem_support_iff.mp (by rw [hi]; simp [hji] : j ∉ d.support)
        · exact TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ _ hdeg
    rw [hpoly, map_sum]; simp
  refine ⟨h1, ?_⟩
  have hz := congrArg (MvPolynomial.aeval x) (sum_topZonalExplicitCoeff_msymm_eq_qPoly n 2)
  rw [map_sum, univ_partition_two, Finset.sum_pair indiscrete_two_ne_bottomPartition_two,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, topZonalExplicitCoeff_indiscrete,
    topZonalExplicitCoeff_bottom, h1, map_smul, smul_eq_mul, aeval_qPoly,
    show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide, show (2 : ℕ).factorial = 2 by decide,
    Nat.cast_ofNat, Nat.cast_ofNat] at hz
  have hq2 : (2 : ℝ) * qSum n 2 x = (∑ i : Fin n, x i) ^ 2 + 2 * ∑ i : Fin n, x i ^ 2 := by
    have he2 := qSum_euler_psum n 2 x; have he1 := qSum_euler_psum n 1 x
    rw [Finset.sum_range_succ, Finset.sum_range_one, qSum_zero] at he2
    rw [Finset.sum_range_one, qSum_zero] at he1
    simp only [Nat.zero_add, pow_zero, pow_one, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_one,
      show 2 - 1 - 0 = 1 by decide] at he2 he1
    linear_combination he2 + (∑ i : Fin n, x i) * he1
  linarith

/-- Degree-`2` trace-power zonal decomposition
`(∑ x_i)² = ((2² * 2!) / 4!) ∑_{κ ⊢ 2} χ_{2κ}(1) Z_κ(x)`. -/
theorem trace_pow_two_eq_sum_zonalPoly (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 =
      (((2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ)) / (((2 * 2).factorial : ℕ) : ℝ)) *
        ∑ κ : (2 : ℕ).Partition, (chi2kOne κ : ℝ) * MvPolynomial.aeval x (zonalPoly n 2 κ) := by
  obtain ⟨hm_top, hm_bot⟩ := aeval_msymm_two_add n x
  have hp_top : (Nat.Partition.indiscrete 2).parts = {2} := rfl
  have hsort_bot : (bottomPartition 2).parts.sort (· ≥ ·) = [1, 1] := by
    have hcoe : (((bottomPartition 2).parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
        Multiset.replicate 2 1 := (Multiset.sort_eq _ _).trans (bottomPartition_parts 2)
    exact (List.eq_replicate_iff (n := 2) (a := 1)).mpr ⟨by simp, fun p hp ↦
      (Multiset.mem_replicate.mp (hcoe ▸ Multiset.mem_coe.mpr hp)).2⟩
  have hf4 : (2 * 2).factorial = 24 := by decide
  have hchi_top : chi2kOne (Nat.Partition.indiscrete 2) = 1 := by
    rw [chi2kOne_def, hp_top, Multiset.sort_singleton, List.map_singleton,
      show hookLengthProd [4] = 24 by decide, hf4]; norm_num
  have hchi_bot : chi2kOne (bottomPartition 2) = 2 := by
    rw [chi2kOne_def, hsort_bot, show ([1, 1].map (2 * ·)) = [2, 2] from rfl,
      show hookLengthProd [2, 2] = 12 by decide, hf4]; norm_num
  have hndom : ¬ (bottomPartition 2).Dominates (Nat.Partition.indiscrete 2) := by
    rw [Nat.Partition.dominates_iff]; push Not; refine ⟨1, ?_⟩
    rw [hp_top, Multiset.sort_singleton, hsort_bot]; decide
  have hdf3 : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
  have hfac2 : (2 : ℕ).factorial = 2 := by decide
  have hz_top : MvPolynomial.aeval x (zonalPoly n 2 (Nat.Partition.indiscrete 2)) =
      (∑ i : Fin n, x i) ^ 2 + 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [zonalPoly_def, map_sum, univ_partition_two,
      Finset.sum_pair indiscrete_two_ne_bottomPartition_two, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, jamesZonalCoeff_indiscrete_self, jamesZonalCoeff_bottom, hdf3, hfac2,
      Nat.cast_ofNat, Nat.cast_ofNat, hm_top, hm_bot]; ring
  have hz_bot : MvPolynomial.aeval x (zonalPoly n 2 (bottomPartition 2)) =
      (∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2 := by
    rw [zonalPoly_def, map_sum, univ_partition_two,
      Finset.sum_pair indiscrete_two_ne_bottomPartition_two, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, jamesZonalCoeff_eq_zero_of_not_dominates hndom, jamesZonalCoeff_bottom, hfac2,
      Nat.cast_ofNat, zero_mul, zero_add, hm_bot]
  rw [univ_partition_two, Finset.sum_pair indiscrete_two_ne_bottomPartition_two,
    hchi_top, hchi_bot, hz_top, hz_bot, hfac2, hf4]; push_cast; ring

/-- Degree-`1` orthogonal conjugation integral
`𝔼_{H ∈ O(n)}[tr(A H B Hᵀ)] = tr(A) tr(B) / Z_κ(I_n)` for `0 < n`. -/
theorem orthHaarExpectation_trace_conj {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℝ) (κ : (1 : ℕ).Partition) :
    orthHaarExpectation n (fun H ↦ Matrix.trace (A * H * B * Hᵀ)) =
      (Matrix.trace A * Matrix.trace B) / zonalAtOne n 1 κ := by
  rw [zonalAtOne_one]
  have hexp : (fun H : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (A * H * B * Hᵀ)) = fun H ↦
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (A p.1 q.1 * B q.2 p.2) * (H q.1 q.2 * H p.1 p.2) :=
    funext fun H ↦ by
      have hrhs : (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
            (A p.1 q.1 * B q.2 p.2) * (H q.1 q.2 * H p.1 p.2)) =
          ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, (A i l * B j k) * (H l j * H i k) :=
        (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _)
      rw [hrhs]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring
  rw [hexp, orthHaarExpectation_sum Finset.univ n _ (fun _ _ ↦ by fun_prop)]
  have hinner : ∀ p : Fin n × Fin n, orthHaarExpectation n (fun H ↦ ∑ q : Fin n × Fin n,
        (A p.1 q.1 * B q.2 p.2) * (H q.1 q.2 * H p.1 p.2)) =
      (A p.1 p.1 * B p.2 p.2) * (1 / (n : ℝ)) := fun p ↦ by
    rw [orthHaarExpectation_sum Finset.univ n _ (fun _ _ ↦ by fun_prop), Finset.sum_eq_single p]
    · rw [orthHaarExpectation_smul, show (fun H : Matrix (Fin n) (Fin n) ℝ ↦
        H p.1 p.2 * H p.1 p.2) = fun H ↦ (H p.1 p.2) ^ 2 by ext; ring,
        orthHaarExpectation_entry_sq hn p.1 p.2]
    · intro q _ hqp
      rw [orthHaarExpectation_smul, orthHaarExpectation_entry_mul_of_ne q.1 q.2 p.1 p.2 hqp,
        mul_zero]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  simp_rw [hinner, ← Finset.sum_mul]
  have htr_ab : (∑ p : Fin n × Fin n, A p.1 p.1 * B p.2 p.2) = Matrix.trace A * Matrix.trace B := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.sum_mul, ← Finset.mul_sum]; rfl
  rw [htr_ab]; ring

/-- Degree-`1` reproductive zonal polynomial integral
`𝔼_{H ∈ O(n)}[Z_κ(D_β H D_l Hᵀ)] = Z_κ(β) Z_κ(l) / Z_κ(I_n)` for `0 < n`. -/
theorem orthHaarExpectation_zonalPoly_one_conj {n : ℕ} (hn : 0 < n) (κ : (1 : ℕ).Partition)
    (β l : Fin n → ℝ) :
    orthHaarExpectation n
        (fun H ↦ MvPolynomial.aeval
          (fun i ↦ (Matrix.diagonal β * H * Matrix.diagonal l * Hᵀ) i i) (zonalPoly n 1 κ)) =
      (MvPolynomial.aeval β (zonalPoly n 1 κ) * MvPolynomial.aeval l (zonalPoly n 1 κ)) /
        zonalAtOne n 1 κ := by
  have haeval : ∀ z : Fin n → ℝ, MvPolynomial.aeval z (zonalPoly n 1 κ) = ∑ i : Fin n, z i :=
    fun z ↦ by rw [zonalPoly_one_eq_psum, MvPolynomial.psum_one, map_sum]; simp
  simp_rw [haeval]
  have htr := orthHaarExpectation_trace_conj hn (Matrix.diagonal β) (Matrix.diagonal l) κ
  have hdiag_tr : ∀ z : Fin n → ℝ, Matrix.trace (Matrix.diagonal z) = ∑ i : Fin n, z i :=
    fun z ↦ by simp [Matrix.trace_diagonal]
  rw [hdiag_tr, hdiag_tr] at htr; exact htr

/-- Dimension `Nat.choose (n + l - 1) l = n(n + 1)⋯(n + l - 1) / l!` of the `l`-th symmetric
Kronecker power space. -/
def symmKronDim (n l : ℕ) : ℕ := Nat.choose (n + l - 1) l

theorem symmKronDim_def (n l : ℕ) : symmKronDim n l = Nat.choose (n + l - 1) l := by rfl

/-- Rising-factorial product identity `symmKronDim n l * l! = ∏_{k < l} (n + k)` for `1 ≤ n`. -/
theorem symmKronDim_mul_factorial {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    symmKronDim n l * l.factorial = ∏ k ∈ Finset.range l, (n + k) := by
  rw [symmKronDim_def]; induction l with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, show n + (m + 1) - 1 = (n + m - 1) + 1 by omega,
      Nat.factorial_succ]
    have h1 := Nat.choose_succ_succ (n + m - 1) m
    have h2 := Nat.choose_succ_right_eq (n + m - 1) m
    rw [show n + m - 1 - m = n - 1 by omega] at h2
    have hmul :
        ((n + m - 1 + 1).choose (m + 1)) * (m + 1) = ((n + m - 1).choose m) * (n + m) := by
      calc ((n + m - 1 + 1).choose (m + 1)) * (m + 1)
          = (n + m - 1).choose m * (m + 1) + (n + m - 1).choose (m + 1) * (m + 1) := by
              rw [h1]; ring
        _ = (n + m - 1).choose m * (m + 1) + (n + m - 1).choose m * (n - 1) := by rw [h2]
        _ = (n + m - 1).choose m * (m + 1 + (n - 1)) := by ring
        _ = (n + m - 1).choose m * (n + m) := by congr 1; omega
    calc ((n + m - 1 + 1).choose (m + 1)) * ((m + 1) * m.factorial)
        = (((n + m - 1 + 1).choose (m + 1)) * (m + 1)) * m.factorial := by ring
      _ = ((n + m - 1).choose m * m.factorial) * (n + m) := by rw [hmul]; ring

/-- Squared Euclidean norm identity `∑_{|l|=f} (f! / ∏ l_i!) (∏ z_i^{l_i})² = (∑ z_i²)^f` for the
symmetric Kronecker basis vector `z^{[l]}`. -/
theorem symmKronVectorNormSq (n f : ℕ) (z : Fin n → ℝ) :
    (∑ l ∈ Finset.piAntidiag Finset.univ f,
      ((Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, z i ^ l i) ^ 2)) =
      (∑ i : Fin n, z i ^ 2) ^ f := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.prod_pow]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring

end IntroductionIdentities

/-! ### Section 5: Genuine-carrier counterexamples for deflation and lower-partition scaling -/

section Section5Errata

private lemma orthMomentPartitionCoeff_two_bottom_bottom :
    orthMomentPartitionCoeff 2 2 (bottomPartition 2) (bottomPartition 2) = 3 / 2 ∧
    orthHaarExpectation 2 (fun Q ↦ (Matrix.trace
      (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * Q *
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * Qᵀ)) ^ 2) = 4 ∧
    zonalCommonDenom 2 2 = 8 ∧
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : ℝ))
      (MvPolynomial.msymm (Fin 2) ℝ (bottomPartition 2)) = 1 := by
  let one2 : Fin 2 → ℝ := fun _ ↦ 1
  have hc22 : zonalCommonDenom 2 2 = 8 := by
    rw [zonalCommonDenom_succ, zonalCommonDenom_succ, zonalCommonDenom_zero]; norm_num
  obtain ⟨hm_top, hm_bot⟩ := aeval_msymm_two_add 2 one2
  have hm_top_val : MvPolynomial.aeval one2
      (MvPolynomial.msymm (Fin 2) ℝ (Nat.Partition.indiscrete 2)) = 2 := by rw [hm_top]; simp [one2]
  have hm_bot_val : MvPolynomial.aeval one2
      (MvPolynomial.msymm (Fin 2) ℝ (bottomPartition 2)) = 1 := by
    have : 2 * MvPolynomial.aeval one2 (MvPolynomial.msymm (Fin 2) ℝ (bottomPartition 2)) = 2 := by
      rw [hm_bot]; simp [one2]; norm_num
    linarith
  have hexp4 : orthHaarExpectation 2
      (fun Q ↦ (Matrix.trace (Matrix.diagonal one2 * Q * Matrix.diagonal one2 * Qᵀ)) ^ 2) = 4 := by
    have hae : ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        (Matrix.trace (Matrix.diagonal one2 * (Q : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.diagonal one2 * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) ^ 2 =
          (fun _ : Matrix (Fin 2) (Fin 2) ℝ ↦ (4 : ℝ)) ↑Q := fun Q ↦ by
      have hd1 : Matrix.diagonal one2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp [one2, Matrix.diagonal, Matrix.one_apply]
      have hqq : (Q : Matrix (Fin 2) (Fin 2) ℝ) * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 Q.2
      rw [hd1, Matrix.one_mul, Matrix.mul_one, hqq]; simp [Matrix.trace]; norm_num
    rw [orthHaarExpectation_def, integral_congr_ae (Filter.Eventually.of_forall hae)]
    exact (orthHaarExpectation_def 2 (fun _ ↦ (4 : ℝ))).symm.trans (orthHaarExpectation_const 2 4)
  refine ⟨?_, hexp4, hc22, hm_bot_val⟩
  have hsum := orthHaarExpectation_trace_pow_eq_sum_msymm 2 2 one2 one2
  rw [hexp4, univ_partition_two, Finset.sum_pair indiscrete_two_ne_bottomPartition_two,
    Finset.sum_pair indiscrete_two_ne_bottomPartition_two,
    Finset.sum_pair indiscrete_two_ne_bottomPartition_two] at hsum
  have ha_tt := orthMomentPartitionCoeff_top (f := 2) (by decide : 0 < 2)
  have ha_tb := orthMomentPartitionCoeff_top_bottom (n := 2) (f := 2) le_rfl
  have ha_bt := orthMomentPartitionCoeff_bottom_top (n := 2) (f := 2) le_rfl
  rw [hc22, show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide, Nat.cast_ofNat] at ha_tt
  rw [hc22, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at ha_tb ha_bt
  rw [hm_top_val, hm_bot_val, ha_tt, ha_tb, ha_bt] at hsum; linarith

/-- At `n = 2, f = 2` and `β = l = (1, 1)`, the Haar trace moment equals `4`, `a_{(1,1);(1,1)}`
equals `3 / 2`, and replacing `deflatedMomentCoeff` by the un-divided expression
`(2f - 1)!! a_{g;h} - b_{(f);g} b_{(f);h}` evaluates to `17 / 6 ≠ 4`. -/
theorem erratum_eq5_5_missing_cn_counterexample :
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let l : Fin 2 → ℝ := fun _ ↦ 1
    orthHaarExpectation 2
      (fun Q ↦ (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ 2) = 4 ∧
    orthMomentPartitionCoeff 2 2 (bottomPartition 2) (bottomPartition 2) = 3 / 2 ∧
    (1 / (Nat.doubleFactorial (2 * 2 - 1) : ℝ)) *
      ((MvPolynomial.aeval β (zonalPoly 2 2 (Nat.Partition.indiscrete 2)) *
          MvPolynomial.aeval l (zonalPoly 2 2 (Nat.Partition.indiscrete 2))) /
          zonalCommonDenom 2 2 +
        ∑ g ∈ Finset.univ.erase (Nat.Partition.indiscrete 2),
          ∑ h ∈ Finset.univ.erase (Nat.Partition.indiscrete 2),
            ((Nat.doubleFactorial (2 * 2 - 1) : ℝ) * orthMomentPartitionCoeff 2 2 g h -
              jamesZonalCoeff (Nat.Partition.indiscrete 2) g *
                jamesZonalCoeff (Nat.Partition.indiscrete 2) h) *
              MvPolynomial.aeval β (MvPolynomial.msymm (Fin 2) ℝ g) *
              MvPolynomial.aeval l (MvPolynomial.msymm (Fin 2) ℝ h)) = 17 / 6 ∧
    (17 / 6 : ℝ) ≠ 4 := by
  intro β l; obtain ⟨ha_bb, hexp4, hc22, hm_bot_val⟩ := orthMomentPartitionCoeff_two_bottom_bottom
  refine ⟨hexp4, ha_bb, ?_, by norm_num⟩
  have herase2 : (Finset.univ : Finset (2 : ℕ).Partition).erase (Nat.Partition.indiscrete 2) =
      {bottomPartition 2} := by
    rw [univ_partition_two]
    exact Finset.erase_insert (by simp [indiscrete_two_ne_bottomPartition_two])
  have hz_one : MvPolynomial.aeval β (zonalPoly 2 2 (Nat.Partition.indiscrete 2)) = 8 := by
    change zonalAtOne 2 2 (Nat.Partition.indiscrete 2) = 8; rw [zonalAtOne_indiscrete, hc22]
  rw [herase2, Finset.sum_singleton, Finset.sum_singleton, show l = β from rfl, hz_one, hc22,
    hm_bot_val, ha_bb, jamesZonalCoeff_bottom,
    show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide, show (2 : ℕ).factorial = 2 by decide]
  norm_num

/-- At `n = 2, f = 2`, the un-deflated product `c_2 * a_{(1,1);(1,1)}` equals `12`, whereas the
lower-partition zonal coefficient `b_{(1,1);(1,1)}` equals `2 ≠ 12`. -/
theorem erratum_thm5_1_lower_partition_counterexample :
    zonalCommonDenom 2 2 *
      orthMomentPartitionCoeff 2 2 (bottomPartition 2) (bottomPartition 2) = 12 ∧
    jamesZonalCoeff (bottomPartition 2) (bottomPartition 2) = 2 ∧
    jamesZonalCoeff (bottomPartition 2) (bottomPartition 2) ≠
      zonalCommonDenom 2 2 *
        orthMomentPartitionCoeff 2 2 (bottomPartition 2) (bottomPartition 2) := by
  obtain ⟨ha_bb, _, hc22, _⟩ := orthMomentPartitionCoeff_two_bottom_bottom
  rw [hc22, ha_bb, jamesZonalCoeff_bottom, show (2 : ℕ).factorial = 2 by decide]; norm_num

end Section5Errata

end Papers.arxiv_2410_13558
