module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveDecomposition
public import Papers.arxiv_2410_13053.EffectiveOMin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Dynamics of Scaling Matrices and Effective Limit Shapes (Section 3.4, Lemmas 12 and 13)

This module formalizes Section 3.4 of Karimov (`arXiv:2410.13053`):

1. **Primary decomposition of scaling matrices (`exists_scaling_primary_decomposition`)**: Every
   scaling matrix `C : Matrix (Fin d) (Fin d) ℝ` has characteristic polynomial splitting completely
   over `ℝ_{≥ 0}`. Letting `0 < ρ_0 < ⋯ < ρ_{m-1}` be its distinct positive eigenvalues, Bézout's
   identity yields commuting idempotent spectral projections `E_0, …, E_m` summing to `1` with
   `(C * E_0)^d = 0` and `((C - ρ_j • 1) * E_{j+1})^d = 0`, giving the closed-form power expansion
   `C^n = ∑_j ρ_j^n • ∑_{r < d} C(n, r) ρ_j^{-r} • ((C - ρ_j • 1)^r * E_{j+1})` for all `n ≥ d`.
2. **Lemma 12 (`thm:defining-Zn`)**: `computeScalingPreimageFormula` and
   `computeScalingPreimageFormula_spec` computably construct `φ ∈ L_or` and representations of
   `ρ_0⁻¹, …, ρ_{m-1}⁻¹` such that `x ∈ C^{-n} · T ↔ φ(x, n, ρ_0^{-n}, …, ρ_{m-1}^{-n})` for all
   `n : ℕ` and `x ∈ ℝ^d`.
3. **Lemma 13 (`thm:scaling-matrices-lim-shape`)**: `computeScalingLimitShape` and
   `computeScalingLimitShape_spec` prove that `(C^{-n} · T)_{n ∈ ℕ}` converges in the Kuratowski
   sense to a semialgebraic limit shape `L` whose `L_or` representation is effectively computable.

## Main definitions

* `Papers.arxiv_2410_13053.scalingPosEigCount`: computable count of distinct positive
  eigenvalues of `C`.
* `Papers.arxiv_2410_13053.extractScalingPosEigInv`: computable `langOR` representation of
  `ρ_j⁻¹`.
* `Papers.arxiv_2410_13053.computeScalingPreimageFormula`: computable `langOR` formula defining
  `C^{-n} · T` in Lemma 12.
* `Papers.arxiv_2410_13053.computeScalingLimitShape`: computable `langOR` representation of the
  limit shape of `(C^{-n} · T)_{n ∈ ℕ}` in Lemma 13.

## Main results

* `Papers.arxiv_2410_13053.exists_scaling_primary_decomposition`: primary spectral
  decomposition of any scaling matrix `C`.
* `Papers.arxiv_2410_13053.scaling_pow_formula`: closed-form formula for `C^n` (`n ≥ d`).
* `Papers.arxiv_2410_13053.computeScalingPreimageFormula_spec`: Lemma 12 (`thm:defining-Zn`).
* `Papers.arxiv_2410_13053.computeScalingLimitShape_spec`: Lemma 13
  (`thm:scaling-matrices-lim-shape`).
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial
open scoped Matrix

public section

/-! ### Real characteristic polynomial and primary decomposition of scaling matrices -/

/-- Evaluation of `C.charpoly` at `x : ℝ` equals `det (x • 1 - C)`. -/
theorem eval_charpoly_eq_det {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    C.charpoly.eval x = (x • (1 : Matrix (Fin d) (Fin d) ℝ) - C).det := by
  have hmap := RingHom.map_det (Polynomial.evalRingHom x) (Matrix.charmatrix C)
  change Polynomial.eval x C.charpoly = _
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, hmap]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [hij, Matrix.charmatrix, Matrix.scalar_apply]

/-- Every complex root of `(C.map Complex.ofReal).charpoly` lies in `spectrum ℂ (C.map ofReal)`. -/
private theorem isRoot_charpoly_mem_spectrum_complex {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    {μ : ℂ} (hμ : (C.map Complex.ofReal).charpoly.IsRoot μ) :
    μ ∈ spectrum ℂ (C.map Complex.ofReal) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap := RingHom.map_det (Polynomial.evalRingHom μ) (Matrix.charmatrix (C.map Complex.ofReal))
  have hev : (C.map Complex.ofReal).charpoly.eval μ = 0 := hμ
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, hmap] at hev
  convert hev using 2
  ext i j
  by_cases hij : i = j <;>
    simp [hij, Matrix.charmatrix, Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one]

/-- Every root of `C.charpoly` for a scaling matrix `C` is nonnegative, and `C.charpoly` splits
completely into real linear factors over `ℝ`. -/
private theorem scaling_charpoly_splits_nonneg {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : IsScalingMatrix C) :
    (∀ r : ℝ, C.charpoly.IsRoot r → 0 ≤ r) ∧
      C.charpoly = (C.charpoly.roots.map fun r ↦ X - Polynomial.C r).prod := by
  have hmap_cp : C.charpoly.map Complex.ofRealHom = (C.map Complex.ofReal).charpoly := by
    change C.charpoly.map Complex.ofRealHom = (Complex.ofRealHom.mapMatrix C).charpoly
    exact (Matrix.charpoly_map C Complex.ofRealHom).symm
  have hroot_nn : ∀ r : ℝ, C.charpoly.IsRoot r → 0 ≤ r := by
    intro r hr
    have hcr : (C.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
      rw [← hmap_cp, Polynomial.IsRoot, Polynomial.eval_map]
      change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom r) C.charpoly = 0
      rw [Polynomial.eval₂_at_apply, hr, map_zero]
    exact (hC (r : ℂ) (isRoot_charpoly_mem_spectrum_complex C hcr)).2
  refine ⟨hroot_nn, ?_⟩
  have hmonicC : (C.map Complex.ofReal).charpoly.Monic := Matrix.charpoly_monic _
  have hsplitC : (C.map Complex.ofReal).charpoly =
      ((C.map Complex.ofReal).charpoly.roots.map fun μ ↦ X - Polynomial.C μ).prod := by
    have hsp := IsAlgClosed.splits (C.map Complex.ofReal).charpoly
    exact hsp.eq_prod_roots_of_monic hmonicC
  have hall_real : ∀ μ ∈ (C.map Complex.ofReal).charpoly.roots, μ.im = 0 := by
    intro μ hμ
    have hrt : (C.map Complex.ofReal).charpoly.IsRoot μ :=
      (Polynomial.mem_roots hmonicC.ne_zero).mp hμ
    exact (hC μ (isRoot_charpoly_mem_spectrum_complex C hrt)).1
  let Rms : Multiset ℝ := (C.map Complex.ofReal).charpoly.roots.map Complex.re
  have hprod_map : ((Rms.map fun r ↦ X - Polynomial.C r).prod).map Complex.ofRealHom =
      (C.map Complex.ofReal).charpoly := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    conv_rhs => rw [hsplitC]
    congr 1
    refine Multiset.map_congr rfl fun μ hμ ↦ ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    apply Complex.ext <;> simp [hall_real μ hμ]
  have hcp_eq : C.charpoly = (Rms.map fun r ↦ X - Polynomial.C r).prod := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [hmap_cp, hprod_map]
  have hroots_eq : C.charpoly.roots = Rms := by
    rw [hcp_eq]
    exact Polynomial.roots_multiset_prod_X_sub_C Rms
  rw [hroots_eq]
  exact hcp_eq

/-- Bézout partition of unity for pairwise coprime polynomials over `ℝ[X]`. -/
private theorem exists_bezout_partition {ι : Type*} (q : ι → ℝ[X])
    (hcop : ∀ i j, i ≠ j → IsCoprime (q i) (q j)) :
    ∀ (s : Finset ι), s.Nonempty →
      ∃ e : ι → ℝ[X], (∑ i ∈ s, e i) = 1 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q j ∣ e i := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨es, hsum, hdvd⟩ := ih hse
      have hcop_prod : IsCoprime (q a) (∏ j ∈ s, q j) :=
        IsCoprime.prod_right fun j hj ↦ hcop a j (fun h ↦ ha (h ▸ hj))
      obtain ⟨u, v, huv⟩ := hcop_prod
      refine ⟨fun i ↦ if i = a then v * ∏ j ∈ s, q j else u * q a * es i, ?_, ?_⟩
      · simp only [Finset.sum_insert ha, ↓reduceIte]
        have hsum_s : (∑ i ∈ s, if i = a then v * ∏ j ∈ s, q j else u * q a * es i) =
            u * q a * ∑ i ∈ s, es i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [hne]
        rw [hsum_s, hsum, mul_one, add_comm]
        exact huv
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [↓reduceIte]
          have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hij.symm
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hjs) v
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simp only [hia, ↓reduceIte]
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact dvd_mul_of_dvd_left (dvd_mul_left (q j) u) _
          · exact dvd_mul_of_dvd_right (hdvd i his j hjs hij) _
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      refine ⟨fun _ ↦ 1, by simp, fun i hi j hj hij ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi hj
      exact absurd (hi.trans hj.symm) hij

/-- **Primary spectral decomposition of a scaling matrix `C`**: Letting `0 < ρ_0 < ⋯ < ρ_{m-1}`
be the distinct positive roots of `C.charpoly`, there exist commuting idempotent projections
`E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ` summing to `1` such that `(C * E 0)^d = 0` and
`((C - ρ j • 1) * E j.succ)^d = 0` for all `j : Fin m`. -/
theorem exists_scaling_primary_decomposition {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : IsScalingMatrix C) :
    ∃ (m : ℕ) (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ),
      m ≤ d ∧ StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
      (∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ) ∧
      (∑ i : Fin (m + 1), E i) = 1 ∧
      (∀ i, E i * E i = E i) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∀ i, C * E i = E i * C) ∧
      (C * E 0) ^ d = 0 ∧
      (∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0) := by
  obtain ⟨hroot_nn, hsplit⟩ := scaling_charpoly_splits_nonneg hC
  let S : Finset ℝ := C.charpoly.roots.toFinset.filter (fun r ↦ 0 < r)
  let m : ℕ := S.card
  let emb : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  let ρ : Fin m → ℝ := fun j ↦ emb j
  have hm_le : m ≤ d := by
    calc m = S.card := rfl
      _ ≤ C.charpoly.roots.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ C.charpoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ C.charpoly.natDegree := Polynomial.card_roots' _
      _ = d := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hρ_strict : StrictMono ρ := emb.strictMono
  have hρ_pos : ∀ j : Fin m, 0 < ρ j := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl j)).2
  have hρ_range : ∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ := by
    intro r
    have hmonic_ne : C.charpoly ≠ 0 := (Matrix.charpoly_monic C).ne_zero
    constructor
    · rintro ⟨hrpos, hrt⟩
      have hmem : r ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic_ne).mpr hrt), hrpos⟩
      have hrange : Set.range emb = (S : Set ℝ) := Finset.range_orderEmbOfFin S rfl
      have : r ∈ Set.range emb := by rw [hrange]; exact hmem
      exact this
    · rintro ⟨j, rfl⟩
      have hmem : ρ j ∈ S := Finset.orderEmbOfFin_mem S rfl j
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hmonic_ne] at hmem
      exact ⟨hmem.2, hmem.1⟩
  let lam : Fin (m + 1) → ℝ := Fin.cons 0 ρ
  have hlam_inj : Function.Injective lam := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [lam, Fin.cons_zero, Fin.cons_succ] at hab
        linarith [hρ_pos b']
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [lam, Fin.cons_zero, Fin.cons_succ] at hab
        linarith [hρ_pos a']
      | succ b' =>
        simp only [lam, Fin.cons_succ] at hab
        exact congrArg Fin.succ (hρ_strict.injective hab)
  let q : Fin (m + 1) → ℝ[X] := fun i ↦ (X - Polynomial.C (lam i)) ^ d
  have hcop : ∀ i j : Fin (m + 1), i ≠ j → IsCoprime (q i) (q j) := by
    intro i j hij
    have hne : lam i ≠ lam j := fun h ↦ hij (hlam_inj h)
    have hlin : IsCoprime (X - Polynomial.C (lam i)) (X - Polynomial.C (lam j)) := by
      refine ⟨Polynomial.C ((lam j - lam i)⁻¹), Polynomial.C (-(lam j - lam i)⁻¹), ?_⟩
      have hsub : lam j - lam i ≠ 0 := sub_ne_zero.mpr hne.symm
      calc Polynomial.C (lam j - lam i)⁻¹ * (X - Polynomial.C (lam i)) +
            Polynomial.C (-(lam j - lam i)⁻¹) * (X - Polynomial.C (lam j))
          = Polynomial.C ((lam j - lam i)⁻¹ * (lam j - lam i)) := by
            simp only [map_neg, map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
    exact hlin.pow
  obtain ⟨e, he_sum, he_dvd⟩ := exists_bezout_partition q hcop Finset.univ Finset.univ_nonempty
  -- Show `C.charpoly ∣ ∏ i, q i`, hence `aeval C (∏ i, q i) = 0`.
  have hcp_dvd : C.charpoly ∣ ∏ i : Fin (m + 1), q i := by
    rw [hsplit]
    have hmem_lam : ∀ r ∈ C.charpoly.roots, ∃ i : Fin (m + 1), lam i = r := by
      intro r hr
      have hrt : C.charpoly.IsRoot r :=
        (Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero).mp hr
      have hnn := hroot_nn r hrt
      rcases eq_or_lt_of_le hnn with rfl | hpos
      · exact ⟨0, rfl⟩
      · obtain ⟨j, rfl⟩ := (hρ_range r).mp ⟨hpos, hrt⟩
        exact ⟨j.succ, rfl⟩
    have hcount_le : ∀ i : Fin (m + 1), Multiset.count (lam i) C.charpoly.roots ≤ d := fun i ↦ by
      calc Multiset.count (lam i) C.charpoly.roots
          ≤ C.charpoly.roots.card := Multiset.count_le_card _ _
        _ ≤ C.charpoly.natDegree := Polynomial.card_roots' _
        _ = d := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hms_le : C.charpoly.roots ≤ ∑ i : Fin (m + 1), Multiset.replicate d (lam i) := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ C.charpoly.roots
      · obtain ⟨i, rfl⟩ := hmem_lam r hr
        have h1 : Multiset.count (lam i) (Multiset.replicate d (lam i)) ≤
            Multiset.count (lam i) (∑ k : Fin (m + 1), Multiset.replicate d (lam k)) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Multiset.count_add]
          omega
        rw [Multiset.count_replicate_self] at h1
        exact (hcount_le i).trans h1
      · simp [Multiset.count_eq_zero.mpr hr]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hms_le
    have hprod_eq : (∏ i : Fin (m + 1), q i) =
        ((∑ i : Fin (m + 1), Multiset.replicate d (lam i)).map
          fun r ↦ X - Polynomial.C r).prod := by
      have hsum_prod : ∀ s : Finset (Fin (m + 1)),
          ((∑ i ∈ s, Multiset.replicate d (lam i)).map fun r ↦ X - Polynomial.C r).prod =
          ∏ i ∈ s, q i := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]
          simp [q, Multiset.map_replicate, Multiset.prod_replicate]
      exact (hsum_prod Finset.univ).symm
    rw [hprod_eq, ht, Multiset.map_add, Multiset.prod_add]
    exact dvd_mul_right _ _
  have hprod_zero : Polynomial.aeval C (∏ i : Fin (m + 1), q i) = 0 := by
    obtain ⟨g, hg⟩ := hcp_dvd
    rw [hg, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  let E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Polynomial.aeval C (e i)
  have hE_sum : (∑ i : Fin (m + 1), E i) = 1 := by
    simp only [E, ← map_sum, he_sum, map_one]
  have hE_orth : ∀ i j : Fin (m + 1), i ≠ j → E i * E j = 0 := by
    intro i j hij
    have hdvd_i : (∏ k ∈ Finset.univ.erase i, q k) ∣ e i := by
      refine Finset.prod_dvd_of_coprime ?_ fun k hk ↦
        he_dvd i (Finset.mem_univ i) k (Finset.mem_univ k) (Finset.ne_of_mem_erase hk).symm
      intro a _ b _ hab
      exact hcop a b hab
    have hdvd_j : q i ∣ e j := he_dvd j (Finset.mem_univ j) i (Finset.mem_univ i) hij.symm
    have hdvd_prod : (∏ k : Fin (m + 1), q k) ∣ e i * e j := by
      rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i), mul_comm (e i) (e j)]
      exact mul_dvd_mul hdvd_j hdvd_i
    obtain ⟨g, hg⟩ := hdvd_prod
    change Polynomial.aeval C (e i) * Polynomial.aeval C (e j) = 0
    rw [← map_mul, hg, map_mul, hprod_zero, zero_mul]
  have hE_idem : ∀ i : Fin (m + 1), E i * E i = E i := by
    intro i
    calc E i * E i = E i * E i + ∑ j ∈ Finset.univ.erase i, E i * E j := by
          rw [Finset.sum_eq_zero fun j hj ↦ hE_orth i j (Finset.ne_of_mem_erase hj).symm, add_zero]
      _ = ∑ j : Fin (m + 1), E i * E j := by
          rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      _ = E i * ∑ j : Fin (m + 1), E j := by rw [Finset.mul_sum]
      _ = E i := by rw [hE_sum, Matrix.mul_one]
  have hE_comm : ∀ i : Fin (m + 1), C * E i = E i * C := fun i ↦
    calc C * E i = Polynomial.aeval C (X : ℝ[X]) * Polynomial.aeval C (e i) := by
          rw [Polynomial.aeval_X]
      _ = Polynomial.aeval C (X * e i) := (map_mul _ _ _).symm
      _ = Polynomial.aeval C (e i * X) := by rw [mul_comm]
      _ = E i * C := by rw [map_mul, Polynomial.aeval_X]
  have hE_nilp : ∀ i : Fin (m + 1),
      ((C - lam i • (1 : Matrix (Fin d) (Fin d) ℝ)) * E i) ^ d = 0 := by
    intro i
    have hcomm_sub : Commute (C - lam i • (1 : Matrix (Fin d) (Fin d) ℝ)) (E i) := by
      unfold Commute SemiconjBy
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hE_comm i]
    rw [hcomm_sub.mul_pow]
    cases d with
    | zero => exact Subsingleton.elim _ _
    | succ d' =>
      have hEp_all : ∀ k : ℕ, E i ^ (k + 1) = E i := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, hE_idem i]
      rw [hEp_all d']
      have hqi : (C - lam i • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) ^ (d' + 1) =
          Polynomial.aeval C (q i) := by
        simp [q, map_pow, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hqi]
      have hdvd_i : (∏ k ∈ Finset.univ.erase i, q k) ∣ e i := by
        refine Finset.prod_dvd_of_coprime ?_ fun k hk ↦
          he_dvd i (Finset.mem_univ i) k (Finset.mem_univ k) (Finset.ne_of_mem_erase hk).symm
        intro a _ b _ hab
        exact hcop a b hab
      have hdvd_prod : (∏ k : Fin (m + 1), q k) ∣ q i * e i := by
        rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
        exact mul_dvd_mul_left (q i) hdvd_i
      obtain ⟨g, hg⟩ := hdvd_prod
      change Polynomial.aeval C (q i) * Polynomial.aeval C (e i) = 0
      rw [← map_mul, hg, map_mul, hprod_zero, zero_mul]
  refine ⟨m, ρ, E, hm_le, hρ_strict, hρ_pos, hρ_range, hE_sum, hE_idem, hE_orth, hE_comm, ?_, ?_⟩
  · simpa [lam] using hE_nilp 0
  · intro j; simpa [lam] using hE_nilp j.succ

/-- Closed-form power formula for `C^n` (`n ≥ d`) from any primary spectral decomposition
`(ρ, E)`. -/
theorem scaling_pow_formula {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j)
    (hsum : (∑ i : Fin (m + 1), E i) = 1)
    (hidem : ∀ i, E i * E i = E i)
    (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (hcomm : ∀ i, C * E i = E i * C)
    (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    {n : ℕ} (hn : d ≤ n) :
    C ^ n = ∑ j : Fin m, (ρ j) ^ n •
      ∑ r ∈ Finset.range d,
        (((Nat.descFactorial n r : ℝ) / (Nat.factorial r : ℝ)) * (ρ j)⁻¹ ^ r) •
          ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r * E j.succ) := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ d' =>
    have hEpow : ∀ (i : Fin (m + 1)) (k : ℕ), 1 ≤ k → E i ^ k = E i := by
      intro i k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' => rw [pow_succ, ih (by omega), hidem i]
    have hCn_decomp : C ^ n = ∑ i : Fin (m + 1), (C * E i) ^ n := by
      have hcomm_n : ∀ i : Fin (m + 1), (C * E i) ^ n = C ^ n * E i := fun i ↦ by
        rw [(show Commute C (E i) from hcomm i).mul_pow, hEpow i n (by omega)]
      simp_rw [hcomm_n, ← Finset.mul_sum, hsum, Matrix.mul_one]
    rw [hCn_decomp, Fin.sum_univ_succ]
    have h0 : (C * E 0) ^ n = 0 := by
      have : n = (d' + 1) + (n - (d' + 1)) := by omega
      rw [this, pow_add, hnilp0, Matrix.zero_mul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let N : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ :=
      (C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) * E j.succ
    have hC_split : C * E j.succ = ρ j • E j.succ + N := by
      simp only [N, sub_mul, Matrix.smul_mul, Matrix.one_mul, add_sub_cancel]
    have hcomm_NE : Commute (ρ j • E j.succ) N := by
      unfold Commute SemiconjBy
      simp only [N, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_assoc, hidem j.succ]
      congr 1
      have h1 : E j.succ * (C * E j.succ) = C * E j.succ := by
        rw [← Matrix.mul_assoc, ← hcomm j.succ, Matrix.mul_assoc, hidem j.succ]
      rw [h1]
    have hNpow : ∀ r : ℕ, 1 ≤ r →
        N ^ r = (C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) ^ r * E j.succ := by
      intro r hr
      have hc : Commute (C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) (E j.succ) := by
        unfold Commute SemiconjBy
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hcomm j.succ]
      rw [hc.mul_pow, hEpow j.succ r hr]
    rw [hC_split, add_comm (ρ j • E j.succ) N, hcomm_NE.symm.add_pow]
    have hsplit_sum :
        (∑ r ∈ Finset.range (n + 1),
          N ^ r * (ρ j • E j.succ) ^ (n - r) *
            (Nat.choose n r : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) =
        ∑ r ∈ Finset.range (d' + 1),
          N ^ r * (ρ j • E j.succ) ^ (n - r) *
            (Nat.choose n r : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_
      have hrge : d' + 1 ≤ r := by
        simp only [Finset.mem_range] at hnot; omega
      have hNr : N ^ r = 0 := by
        have : r = (d' + 1) + (r - (d' + 1)) := by omega
        rw [this, pow_add, hnilp j, Matrix.zero_mul]
      simp [hNr]
    rw [hsplit_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrlt : r < d' + 1 := Finset.mem_range.mp hr
    have hnr_pos : 1 ≤ n - r := by omega
    have hchoose_eq : (Nat.choose n r : ℝ) =
        (Nat.descFactorial n r : ℝ) / (Nat.factorial r : ℝ) := by
      have hf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [eq_div_iff hf]
      exact_mod_cast (mul_comm (Nat.choose n r) (Nat.factorial r)).trans
        (Nat.descFactorial_eq_factorial_mul_choose n r).symm
    have hρ_split : (ρ j) ^ (n - r) = (ρ j) ^ n * (ρ j)⁻¹ ^ r := by
      have hnz : ρ j ≠ 0 := (hρ_pos j).ne'
      symm
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero r hnz), ← pow_add,
        Nat.sub_add_cancel (by omega)]
    have hscal_pow : (ρ j • E j.succ) ^ (n - r) = (ρ j) ^ (n - r) • E j.succ := by
      rw [smul_pow, hEpow j.succ (n - r) hnr_pos]
    have hmul_nat : ∀ (A : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) (c : ℕ),
        A * (c : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) = (c : ℝ) • A := fun A c ↦ by
      rw [← nsmul_eq_mul', Nat.cast_smul_eq_nsmul ℝ]
    rw [hscal_pow, hmul_nat]
    cases r with
    | zero =>
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        Nat.descFactorial_zero, Nat.factorial_zero, div_one, one_mul, one_smul]
    | succ r' =>
      rw [hNpow (r' + 1) (by omega), Matrix.mul_smul, Matrix.mul_assoc, hidem j.succ,
        smul_smul, smul_smul, hchoose_eq, hρ_split]
      congr 1
      ring

/-! ### Computable `langOR` extraction of distinct positive eigenvalues of `C` -/

/-- Term for `charpoly(Cmat)(t) = det (t • 1 - Cmat)`. -/
def orCharpolyEval {d n : ℕ} (Cmat : Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0)))
    (t : langOR.Term (Fin n ⊕ Fin 0)) : langOR.Term (Fin n ⊕ Fin 0) :=
  orMatDet (orMatSub (orMatSmul t (orMatOne d)) Cmat)

private theorem realizeTermOR_orCharpolyEval {d n : ℕ}
    (Cmat : Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0)))
    (t : langOR.Term (Fin n ⊕ Fin 0)) (v : Fin n → ℝ) :
    RealizeTermOR (orCharpolyEval Cmat t) (Sum.elim v default) =
      (realizeMatTerm Cmat v).charpoly.eval (RealizeTermOR t (Sum.elim v default)) := by
  rw [orCharpolyEval, realizeTermOR_orMatDet, realizeMatTerm_orMatSub, realizeMatTerm_orMatSmul,
    realizeMatTerm_orMatOne, eval_charpoly_eq_det]

/-- Formula asserting that `rs : Fin m → Term` are strictly increasing positive roots of
`charpoly(Cmat)` exhausting all positive roots of `charpoly(Cmat)`. -/
def isAllPosRootsFormula {d n : ℕ} (Cmat : Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0)))
    (m : ℕ) (rs : Fin m → langOR.Term (Fin n ⊕ Fin 0)) : langOR.Formula (Fin n) :=
  let hpos := orAndList ((List.finRange m).map fun j ↦ orLt orZero (rs j))
  let hstrict := orAndList ((List.finRange m).map fun i ↦
    orAndList ((List.finRange m).map fun j ↦ if i < j then orLt (rs i) (rs j) else orTop))
  let hroots := orAndList ((List.finRange m).map fun j ↦ orEq (orCharpolyEval Cmat (rs j)) orZero)
  -- Universal exhaustion: `∀ x, 0 < x → charpoly(C)(x) = 0 → ⋁_j x = rs j`.
  let lift : Fin n ⊕ Fin 0 → Fin (n + 1) ⊕ Fin 0 := fun s ↦
    match s with
    | Sum.inl i => Sum.inl i.succ
    | Sum.inr j => Fin.elim0 j
  let Cmat' : Matrix (Fin d) (Fin d) (langOR.Term (Fin (n + 1) ⊕ Fin 0)) :=
    Matrix.of fun i j ↦ (Cmat i j).relabel lift
  let rs' : Fin m → langOR.Term (Fin (n + 1) ⊕ Fin 0) := fun j ↦ (rs j).relabel lift
  let xVar : langOR.Term (Fin (n + 1) ⊕ Fin 0) := orFreeVar 0
  let hall := orForall0 (orImp (orAnd (orLt orZero xVar) (orEq (orCharpolyEval Cmat' xVar) orZero))
    (orOrList ((List.finRange m).map fun j ↦ orEq xVar (rs' j))))
  orAnd (orAnd hpos hstrict) (orAnd hroots hall)

theorem realizeOR_isAllPosRootsFormula {d n : ℕ}
    (Cmat : Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0))) (m : ℕ)
    (rs : Fin m → langOR.Term (Fin n ⊕ Fin 0)) (v : Fin n → ℝ) :
    RealizeOR (isAllPosRootsFormula Cmat m rs) v ↔
      let C := realizeMatTerm Cmat v
      let r : Fin m → ℝ := fun j ↦ RealizeTermOR (rs j) (Sum.elim v default)
      (∀ j, 0 < r j) ∧ StrictMono r ∧
        (∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range r) := by
  simp only [isAllPosRootsFormula, realizeOR_orAnd, realizeOR_orAndList, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orLt,
    realizeOR_orEq, realizeTermOR_orZero, realizeTermOR_orCharpolyEval, realizeOR_orForall0,
    realizeOR_orImp, realizeOR_orOrList, exists_exists_eq_and, realizeTermOR_orFreeVar,
    Fin.cons_zero]
  have hlift_eval : ∀ (a : ℝ) (t : langOR.Term (Fin n ⊕ Fin 0)),
      RealizeTermOR (t.relabel fun s : Fin n ⊕ Fin 0 ↦ match s with
        | Sum.inl i => (Sum.inl i.succ : Fin (n + 1) ⊕ Fin 0)
        | Sum.inr j => Fin.elim0 j) (Sum.elim (Fin.cons a v) default) =
      RealizeTermOR t (Sum.elim v default) := fun a t ↦ by
    rw [realizeTermOR_relabel]
    congr 1
    ext s
    rcases s with i | j
    · simp
    · exact Fin.elim0 j
  have hCmat' : ∀ a : ℝ, realizeMatTerm
      (Matrix.of fun i j ↦ (Cmat i j).relabel fun s : Fin n ⊕ Fin 0 ↦ match s with
        | Sum.inl k => (Sum.inl k.succ : Fin (n + 1) ⊕ Fin 0)
        | Sum.inr k => Fin.elim0 k) (Fin.cons a v) = realizeMatTerm Cmat v := fun a ↦ by
    ext i j
    rw [realizeMatTerm_apply, realizeMatTerm_apply, Matrix.of_apply]
    exact hlift_eval a (Cmat i j)
  simp only [hCmat', hlift_eval]
  have hstrict_iff : (∀ i j : Fin m,
      RealizeOR (if i < j then orLt (rs i) (rs j) else orTop) v) ↔
      StrictMono (fun j ↦ RealizeTermOR (rs j) (Sum.elim v default)) := by
    constructor
    · intro h i j hij
      have := h i j
      simpa [hij] using this
    · intro h i j
      by_cases hij : i < j
      · simpa [hij] using h hij
      · simp [hij]
  rw [hstrict_iff]
  constructor
  · rintro ⟨⟨hpos, hst⟩, ⟨hrts, hall⟩⟩
    refine ⟨hpos, hst, fun x ↦ ⟨fun ⟨hx0, hxrt⟩ ↦ ?_, ?_⟩⟩
    · obtain ⟨j, hj⟩ := hall x ⟨hx0, hxrt⟩
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨hpos j, hrts j⟩
  · rintro ⟨hpos, hst, hiff⟩
    refine ⟨⟨hpos, hst⟩, ⟨fun j ↦ ((hiff _).mpr ⟨j, rfl⟩).2, fun a ⟨ha0, hart⟩ ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := (hiff a).mp ⟨ha0, hart⟩
    exact ⟨j, hj.symm⟩

/-- Computable `langOR` sentence asserting `C` has exactly `m` distinct positive eigenvalues. -/
def hasExactPosEigCountSentence {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) (m : ℕ) :
    langOR.Sentence :=
  let N := d * d + m
  let Cmat := orMatVar (n := N) d 0 (by omega)
  let rs : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨d * d + j.val, by omega⟩
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  formula0ToSentence (orExistsMany N (orAnd (orRelabel embC (bundleMatrixFormula φC))
    (isAllPosRootsFormula Cmat m rs)))

private theorem comp_flattenMatrix_eq_iff {d N : ℕ} (hN : d * d ≤ N)
    (v : Fin N → ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    (v ∘ fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix C ↔
      (Matrix.of fun i j ↦ v ⟨(finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩) = C := by
  constructor
  · intro h; ext i j
    have := congrFun h (finProdFinEquiv (i, j))
    rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
    exact this
  · intro h; ext k
    have hk := congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
    rw [Matrix.of_apply] at hk
    have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
        k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [Function.comp_apply, flattenMatrix_apply]
    refine Eq.trans ?_ hk
    congr 1; apply Fin.ext; dsimp; rw [heq]

private theorem realizeORSentence_hasExactPosEigCountSentence {d : ℕ}
    {φC : Fin d → Fin d → langOR.Formula (Fin 1)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : RepresentsMatrix φC C) (m : ℕ) :
    RealizeORSentence (hasExactPosEigCountSentence φC m) ↔
      ∃ ρ : Fin m → ℝ, (∀ j, 0 < ρ j) ∧ StrictMono ρ ∧
        (∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range ρ) := by
  simp only [hasExactPosEigCountSentence, realizeORSentence_formula0ToSentence,
    realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_bundleMatrixFormula hC, realizeOR_isAllPosRootsFormula]
  have hadd : ∀ w : Fin (d * d + m) → ℝ,
      Fin.addCases (m := d * d + m) (n := 0) (motive := fun _ ↦ ℝ) w Fin.elim0 = w := fun w ↦ by
    ext i
    change Fin.addCases (motive := fun _ ↦ ℝ) w Fin.elim0 (Fin.castAdd 0 i) = w i
    exact Fin.addCases_left (m := d * d + m) (n := 0) (motive := fun _ ↦ ℝ) i
  simp only [hadd]
  have hCmat : ∀ w : Fin (d * d + m) → ℝ,
      realizeMatTerm (orMatVar (n := d * d + m) d 0 (by omega)) w =
        Matrix.of fun i j ↦ w ⟨(finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩ := fun w ↦ by
    ext i j; rw [realizeMatTerm_orMatVar]; simp
  have hCflat : ∀ w : Fin (d * d + m) → ℝ,
      (w ∘ fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin (d * d + m))) = flattenMatrix C ↔
        (Matrix.of fun i j ↦ w ⟨(finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩) = C :=
    fun w ↦ comp_flattenMatrix_eq_iff (by omega) w C
  simp only [hCmat, hCflat, realizeTermOR_orFreeVar]
  constructor
  · rintro ⟨w, hCw, hpos, hst, hall⟩
    rw [hCw] at hall
    exact ⟨_, hpos, hst, hall⟩
  · rintro ⟨ρ, hpos, hst, hall⟩
    let w : Fin (d * d + m) → ℝ := Fin.addCases (flattenMatrix C) ρ
    have hwC : (Matrix.of fun i j ↦ w ⟨(finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩) = C := by
      ext i j
      have hidx : (⟨(finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩ : Fin (d * d + m)) =
          Fin.castAdd m (finProdFinEquiv (i, j)) := rfl
      rw [Matrix.of_apply, hidx]
      simp only [w, Fin.addCases_left, flattenMatrix_finProdFinEquiv]
    have hwρ : (fun j : Fin m ↦ w ⟨d * d + j.val, by omega⟩) = ρ := by
      funext j
      have hidx : (⟨d * d + j.val, by omega⟩ : Fin (d * d + m)) = Fin.natAdd (d * d) j := rfl
      rw [hidx]; simp [w]
    refine ⟨w, hwC, fun j ↦ ?_, ?_, ?_⟩
    · rw [congrFun hwρ j]; exact hpos j
    · rwa [hwρ]
    · rwa [hwC, hwρ]

private def findPosEigCountAux {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if decideThR0 (hasExactPosEigCountSentence φC (k + 1)) then k + 1
    else findPosEigCountAux φC k

/-- Computable number `m ≤ d` of distinct positive eigenvalues of `C` represented by `φC`. -/
def scalingPosEigCount {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) : ℕ :=
  findPosEigCountAux φC d

private theorem findPosEigCountAux_spec {d : ℕ} {φC : Fin d → Fin d → langOR.Formula (Fin 1)}
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : RepresentsMatrix φC C)
    {m₀ : ℕ} (hm₀ : ∃ ρ : Fin m₀ → ℝ, (∀ j, 0 < ρ j) ∧ StrictMono ρ ∧
      (∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range ρ)) :
    ∀ k : ℕ, m₀ ≤ k → findPosEigCountAux φC k = m₀ := by
  have hunique : ∀ m₁ m₂ : ℕ,
      (∃ ρ₁ : Fin m₁ → ℝ, StrictMono ρ₁ ∧
        (∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range ρ₁)) →
      (∃ ρ₂ : Fin m₂ → ℝ, StrictMono ρ₂ ∧
        (∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range ρ₂)) → m₁ = m₂ := by
    rintro m₁ m₂ ⟨ρ₁, hst₁, h₁⟩ ⟨ρ₂, hst₂, h₂⟩
    have hrange : Set.range ρ₁ = Set.range ρ₂ := by
      ext x; rw [← h₁ x, ← h₂ x]
    have hcard : (Finset.univ.image ρ₁).card = (Finset.univ.image ρ₂).card := by
      have hset : ((Finset.univ.image ρ₁ : Finset ℝ) : Set ℝ) = (Finset.univ.image ρ₂ : Set ℝ) := by
        simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hrange
      exact congrArg Finset.card (Finset.coe_injective hset)
    rw [Finset.card_image_of_injective _ hst₁.injective,
      Finset.card_image_of_injective _ hst₂.injective, Finset.card_fin, Finset.card_fin] at hcard
    exact hcard
  intro k
  induction k with
  | zero => intro hk; simp only [findPosEigCountAux]; omega
  | succ k ih =>
    intro hk
    simp only [findPosEigCountAux]
    by_cases hdec : decideThR0 (hasExactPosEigCountSentence φC (k + 1)) = true
    · simp only [hdec, ↓reduceIte]
      rw [decideThR0_eq_true_iff, realizeORSentence_hasExactPosEigCountSentence hC] at hdec
      obtain ⟨ρ₁, _, hst₁, h₁⟩ := hdec
      obtain ⟨ρ₀, _, hst₀, h₀⟩ := hm₀
      exact hunique (k + 1) m₀ ⟨ρ₁, hst₁, h₁⟩ ⟨ρ₀, hst₀, h₀⟩
    · simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hne : m₀ ≠ k + 1 := by
        intro heq; subst heq
        apply hdec
        rw [decideThR0_eq_true_iff, realizeORSentence_hasExactPosEigCountSentence hC]
        exact hm₀
      exact ih (by omega)

/-- Uniqueness of strictly increasing `ρ : Fin m → ℝ` with fixed range. -/
private theorem strictMono_eq_of_range_eq {m : ℕ} {ρ₁ ρ₂ : Fin m → ℝ}
    (h₁ : StrictMono ρ₁) (h₂ : StrictMono ρ₂) (hr : Set.range ρ₁ = Set.range ρ₂) : ρ₁ = ρ₂ := by
  have hfin : Finset.univ.image ρ₁ = Finset.univ.image ρ₂ := by
    apply Finset.coe_injective
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hr
  have hperm : (List.ofFn ρ₁).Perm (List.ofFn ρ₂) := by
    rw [← Multiset.coe_eq_coe]
    have hnodup : ∀ f : Fin m → ℝ, StrictMono f →
        (↑(List.ofFn f) : Multiset ℝ) = (Finset.univ.image f).val := fun f hf ↦ by
      have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf.injective
      have hnd_ms : (↑(List.ofFn f) : Multiset ℝ).Nodup := Multiset.coe_nodup.mpr hnd
      have hsub : ∀ x, x ∈ (↑(List.ofFn f) : Multiset ℝ) ↔ x ∈ (Finset.univ.image f).val := by
        intro x; simp [List.mem_ofFn]
      exact (Multiset.Nodup.ext hnd_ms (Finset.univ.image f).nodup).mpr hsub
    rw [hnodup ρ₁ h₁, hnodup ρ₂ h₂, hfin]
  have hp1 : (List.ofFn ρ₁).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
    exact (h₁ (Fin.mk_lt_mk.mpr hij)).le
  have hp2 : (List.ofFn ρ₂).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
    exact (h₂ (Fin.mk_lt_mk.mpr hij)).le
  have hlist := hperm.eq_of_pairwise (fun _ _ _ _ a b ↦ le_antisymm a b) hp1 hp2
  funext i
  simpa [List.getElem?_ofFn] using congrArg (fun L ↦ L[i.val]?) hlist

/-- Computable `langOR` representation of the inverse `ρ_j⁻¹` of the `j`-th positive eigenvalue
of `C`. -/
def extractScalingPosEigInv {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) (m : ℕ)
    (j : Fin m) : langOR.Formula (Fin 1) :=
  let M := d * d + m
  let N := M + 1
  let Cmat := orMatVar (n := N) d 0 (by omega)
  let rs : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun k ↦ orFreeVar ⟨d * d + k.val, by omega⟩
  let xVar : langOR.Term (Fin N ⊕ Fin 0) := orFreeVar ⟨M, by omega⟩
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  orExistsMany M (orAnd (orRelabel embC (bundleMatrixFormula φC))
    (orAnd (isAllPosRootsFormula Cmat m rs) (orEq (orMul xVar (rs j)) orOne)))

private theorem extractScalingPosEigInv_spec {d m : ℕ}
    {φC : Fin d → Fin d → langOR.Formula (Fin 1)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : RepresentsMatrix φC C) {ρ : Fin m → ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_st : StrictMono ρ)
    (hρ_all : ∀ x : ℝ, (0 < x ∧ C.charpoly.IsRoot x) ↔ x ∈ Set.range ρ) (j : Fin m) :
    RepresentsRealAlg (extractScalingPosEigInv φC m j) (ρ j)⁻¹ := by
  intro x
  let M := d * d + m
  let N := M + 1
  simp only [extractScalingPosEigInv, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_orRelabel, realizeOR_bundleMatrixFormula hC, realizeOR_isAllPosRootsFormula,
    realizeOR_orEq, realizeTermOR_orMul, realizeTermOR_orOne, realizeTermOR_orFreeVar]
  have hCmat : ∀ w : Fin M → ℝ,
      realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w x) =
        Matrix.of fun a b ↦ Fin.addCases w x ⟨(finProdFinEquiv (a, b)).val, by
          have := (finProdFinEquiv (a, b)).isLt; omega⟩ := fun w ↦ by
    ext a b; rw [realizeMatTerm_orMatVar]; simp
  have hCflat : ∀ w : Fin M → ℝ,
      (Fin.addCases w x ∘ fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix C ↔
        (Matrix.of fun a b ↦ Fin.addCases w x ⟨(finProdFinEquiv (a, b)).val, by
          have := (finProdFinEquiv (a, b)).isLt; omega⟩) = C :=
    fun w ↦ comp_flattenMatrix_eq_iff (by omega) (Fin.addCases w x) C
  have hx0 : ∀ w : Fin M → ℝ, Fin.addCases w x ⟨M, by omega⟩ = x 0 := fun w ↦ by
    have hidx : (⟨M, by omega⟩ : Fin N) = Fin.natAdd M (0 : Fin 1) := rfl
    rw [hidx, Fin.addCases_right]
  constructor
  · rintro ⟨w, hCw_flat, ⟨_, hst_w, hall_w⟩, hmul⟩
    rw [hCflat w] at hCw_flat
    rw [hCmat w, hCw_flat] at hall_w
    rw [hx0 w] at hmul
    have hr_eq : (fun k : Fin m ↦ Fin.addCases w x ⟨d * d + k.val, by omega⟩) = ρ := by
      refine strictMono_eq_of_range_eq hst_w hρ_st ?_
      ext y; rw [← hall_w y, ← hρ_all y]
    have hj_eq : Fin.addCases w x ⟨d * d + j.val, by omega⟩ = ρ j := congrFun hr_eq j
    rw [hj_eq] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  · intro hx_eq
    let w : Fin M → ℝ := Fin.addCases (flattenMatrix C) ρ
    have hleft : ∀ (t : ℕ) (ht : t < M), Fin.addCases w x ⟨t, by omega⟩ = w ⟨t, ht⟩ :=
      fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd 1 ⟨t, ht⟩ := rfl
        rw [hidx, Fin.addCases_left]
    have hwC : (Matrix.of fun a b : Fin d ↦ Fin.addCases w x ⟨(finProdFinEquiv (a, b)).val, by
        have := (finProdFinEquiv (a, b)).isLt; omega⟩) = C := by
      ext a b
      have hlt := (finProdFinEquiv (a, b)).isLt
      rw [Matrix.of_apply, hleft _ (by omega)]
      have hidx : (⟨(finProdFinEquiv (a, b)).val, by omega⟩ : Fin M) =
          Fin.castAdd m (finProdFinEquiv (a, b)) := rfl
      rw [hidx]
      simp only [w, Fin.addCases_left, flattenMatrix_finProdFinEquiv]
    have hwρ : (fun k : Fin m ↦ Fin.addCases w x ⟨d * d + k.val, by omega⟩) = ρ := by
      funext k
      rw [hleft _ (by omega)]
      have hidx : (⟨d * d + k.val, by omega⟩ : Fin M) = Fin.natAdd (d * d) k := rfl
      rw [hidx]; simp [w]
    refine ⟨w, (hCflat w).mpr hwC, ⟨fun k ↦ ?_, ?_, ?_⟩, ?_⟩
    · rw [congrFun hwρ k]; exact hρ_pos k
    · rwa [hwρ]
    · rw [hCmat w, hwC, hwρ]; exact hρ_all
    · rw [hx0 w, congrFun hwρ j, hx_eq, inv_mul_cancel₀ (hρ_pos j).ne']

/-! ### Computable `langOR` formula for `C^{-n} · T` (Lemma 12) and Limit Shape (Lemma 13) -/

/-- Falling factorial term `∏_{t < r} (nVar - t)` in `langOR`. -/
def orFallFact {α : Type*} (nVar : langOR.Term α) : ℕ → langOR.Term α
  | 0 => orOne
  | r + 1 => orMul (orFallFact nVar r) (orSub nVar (orNatCast r))

private theorem realizeTermOR_orFallFact {α : Type*} (nVar : langOR.Term α) (r : ℕ)
    (v : α → ℝ) {n : ℕ} (hn : RealizeTermOR nVar v = (n : ℝ)) (hge : r ≤ n) :
    RealizeTermOR (orFallFact nVar r) v = (Nat.descFactorial n r : ℝ) := by
  induction r with
  | zero => simp [orFallFact]
  | succ r ih =>
    simp only [orFallFact, realizeTermOR_orMul, realizeTermOR_orSub, realizeTermOR_orNatCast,
      ih (by omega), hn, Nat.descFactorial_succ]
    have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    rw [Nat.cast_mul, hsub, mul_comm]

/-- Sum of `m` matrices of `langOR` terms. -/
def orMatFinSum {α : Type*} (d m : ℕ)
    (A : Fin m → Matrix (Fin d) (Fin d) (langOR.Term α)) :
    Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ orFinSumTerm m fun k ↦ A k i j

theorem realizeMatTerm_orMatFinSum {α : Type*} (d m : ℕ)
    (A : Fin m → Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeMatTerm (orMatFinSum d m A) v = ∑ k : Fin m, realizeMatTerm (A k) v := by
  ext i j
  rw [realizeMatTerm_apply, orMatFinSum, realizeTermOR_orFinSumTerm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ (realizeMatTerm_apply (A k) v i j).symm

/-- Zero matrix of `langOR` terms. -/
def orMatZero {α : Type*} (d : ℕ) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun _ _ ↦ orZero

theorem realizeMatTerm_orMatZero {α : Type*} (d : ℕ) (v : α → ℝ) :
    realizeMatTerm (orMatZero (α := α ⊕ Fin 0) d) v = 0 := by
  ext i j; rw [realizeMatTerm_apply]; simp [orMatZero]

/-- Formula for `n < d`: `⋁_{k < d} (n = k ∧ C^k x ∈ T)`. -/
def scalingSmallStepsFormula {d m : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1))
    (φT : langOR.Formula (Fin d)) : langOR.Formula (Fin (d + 1 + m)) :=
  let K := d * d + d
  let N := K + (d + 1 + m)
  let Cmat := orMatVar (n := N) d 0 (by omega)
  let uVec := orVecVar (n := N) d (d * d) (by omega)
  let xVec := orVecVar (n := N) d K (by omega)
  let nVar := orFreeVar (n := N) ⟨K + d, by omega⟩
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embU : Fin d → Fin N := fun i ↦ ⟨d * d + i.val, by omega⟩
  let cases := orOrList ((List.finRange d).map fun k ↦
    orAnd (orEq nVar (orNatCast k.val))
      (orVecEq uVec (orMatMulVec (orMatPow Cmat k.val) xVec)))
  orExistsMany K (orAnd (orRelabel embC (bundleMatrixFormula φC))
    (orAnd (orRelabel embU φT) cases))

/-- Formula for `n ≥ d`: primary-decomposition exponential-polynomial formula in
`(x, n, ρ_0^{-n}, …, ρ_{m-1}^{-n})`. -/
def scalingLargeStepsFormula {d m : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1))
    (φT : langOR.Formula (Fin d)) : langOR.Formula (Fin (d + 1 + m)) :=
  -- Existential block layout (total `K` variables):
  --   [0, d*d)                         : C
  --   [d*d, d*d + m)                   : r_0, ..., r_{m-1} (distinct positive roots)
  --   [d*d + m, d*d + 2*m)             : w_0, ..., w_{m-1} (w_j = r_j⁻¹)
  --   [d*d + 2*m, d*d + 3*m)           : z_0, ..., z_{m-1} (z_j = y_j⁻¹ = r_j^n)
  --   [d*d + 3*m, d*d + 3*m + 1)       : cInv (cInv * d! = 1)
  --   [offE, offE + (m+1)*d*d)         : E_0, ..., E_m
  --   [offU, offU + d)                 : u = C^n x
  let offR := d * d
  let offW := offR + m
  let offZ := offW + m
  let offF := offZ + m
  let offE := offF + 1
  let offU := offE + (m + 1) * (d * d)
  let K := offU + d
  let N := K + (d + 1 + m)
  let Cmat := orMatVar (n := N) d 0 (by omega)
  let rs : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨offR + j.val, by omega⟩
  let ws : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨offW + j.val, by omega⟩
  let zs : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨offZ + j.val, by omega⟩
  let cInv : langOR.Term (Fin N ⊕ Fin 0) := orFreeVar ⟨offF, by omega⟩
  let Es : Fin (m + 1) → Matrix (Fin d) (Fin d) (langOR.Term (Fin N ⊕ Fin 0)) := fun i ↦
    orMatVar (n := N) d (offE + i.val * (d * d)) (by
      have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
      have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
      omega)
  let uVec := orVecVar (n := N) d offU (by omega)
  let xVec := orVecVar (n := N) d K (by omega)
  let nVar := orFreeVar (n := N) ⟨K + d, by omega⟩
  let ys : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨K + d + 1 + j.val, by omega⟩
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embU : Fin d → Fin N := fun i ↦ ⟨offU + i.val, by omega⟩
  let hW := orAndList ((List.finRange m).map fun j ↦ orEq (orMul (ws j) (rs j)) orOne)
  let hZ := orAndList ((List.finRange m).map fun j ↦ orEq (orMul (zs j) (ys j)) orOne)
  let hF := orEq (orMul cInv (orNatCast (Nat.factorial d))) orOne
  let hE_sum := orMatEq (orMatFinSum d (m + 1) Es) (orMatOne d)
  let hE_idem := orAndList ((List.finRange (m + 1)).map fun i ↦
    orMatEq (orMatMul (Es i) (Es i)) (Es i))
  let hE_orth := orAndList ((List.finRange (m + 1)).map fun i ↦
    orAndList ((List.finRange (m + 1)).map fun j ↦
      if i = j then orTop else orMatEq (orMatMul (Es i) (Es j)) (orMatZero d)))
  let hE_comm := orAndList ((List.finRange (m + 1)).map fun i ↦
    orMatEq (orMatMul Cmat (Es i)) (orMatMul (Es i) Cmat))
  let hE_nilp0 := orMatEq (orMatPow (orMatMul Cmat (Es 0)) d) (orMatZero d)
  let hE_nilp := orAndList ((List.finRange m).map fun j ↦
    orMatEq (orMatPow (orMatMul (orMatSub Cmat (orMatSmul (rs j) (orMatOne d))) (Es j.succ)) d)
      (orMatZero d))
  let CnMat : Matrix (Fin d) (Fin d) (langOR.Term (Fin N ⊕ Fin 0)) :=
    orMatFinSum d m fun j ↦
      orMatSmul (zs j) (orMatFinSum d d fun r ↦
        let mult := orMul (orMul cInv (orNatCast (Nat.factorial d / Nat.factorial r.val)))
          (orMul (orFallFact nVar r.val) (orPow (ws j) r.val))
        orMatSmul mult (orMatMul (orMatPow (orMatSub Cmat (orMatSmul (rs j) (orMatOne d))) r.val)
          (Es j.succ)))
  orAnd (orLe (orNatCast d) (orFreeVar (n := d + 1 + m) ⟨d, by omega⟩))
    (orExistsMany K
      (orAnd
        (orAnd (orRelabel embC (bundleMatrixFormula φC)) (isAllPosRootsFormula Cmat m rs))
        (orAnd
          (orAnd (orAnd hW hZ) (orAnd hF (orAnd (orAnd hE_sum hE_idem) (orAnd hE_orth hE_comm))))
          (orAnd (orAnd hE_nilp0 hE_nilp)
            (orAnd (orVecEq uVec (orMatMulVec CnMat xVec)) (orRelabel embU φT))))))

/-- **Lemma 12 (`thm:defining-Zn`)**: Computable `langOR` formula defining `C^{-n} · T` in
`(x, n, ρ_0^{-n}, …, ρ_{m-1}^{-n})` for all `n : ℕ`. -/
def computeScalingPreimageFormula {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1))
    (φT : langOR.Formula (Fin d)) : langOR.Formula (Fin (d + 1 + scalingPosEigCount φC)) :=
  orOr (scalingSmallStepsFormula φC φT) (scalingLargeStepsFormula φC φT)

/-- **Lemma 12 (`thm:defining-Zn`)**: For any real algebraic scaling matrix `C` (represented by
`φC`) and semialgebraic `T` (represented by `φT`), letting `m = scalingPosEigCount φC`, there exist
the `m` distinct positive eigenvalues `0 < ρ_0 < ⋯ < ρ_{m-1}` of `C` such that
`extractScalingPosEigInv φC m j` represents `ρ_j⁻¹` and `computeScalingPreimageFormula φC φT`
satisfies `x ∈ C^{-n} · T ↔ φ(x, n, ρ_0^{-n}, …, ρ_{m-1}^{-n})` for all `n : ℕ` and `x ∈ ℝ^d`. -/
theorem computeScalingPreimageFormula_spec {d : ℕ}
    {φC : Fin d → Fin d → langOR.Formula (Fin 1)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : RepresentsMatrix φC C) (hCsc : IsScalingMatrix C)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) :
    ∃ ρ : Fin (scalingPosEigCount φC) → ℝ,
      StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
      (∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ) ∧
      (∀ j, RepresentsRealAlg (extractScalingPosEigInv φC (scalingPosEigCount φC) j) (ρ j)⁻¹) ∧
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ matPreimage (C ^ n) T ↔
          RealizeOR (computeScalingPreimageFormula φC φT)
            (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) := by
  obtain ⟨m₀, ρ₀, E₀, hm₀_le, hρ₀_st, hρ₀_pos, hρ₀_all, hE₀_sum, hE₀_idem, hE₀_orth, hE₀_comm,
    hE₀_nilp0, hE₀_nilp⟩ := exists_scaling_primary_decomposition hCsc
  have hm_eq : scalingPosEigCount φC = m₀ :=
    findPosEigCountAux_spec hC ⟨ρ₀, hρ₀_pos, hρ₀_st, hρ₀_all⟩ d hm₀_le
  let m := scalingPosEigCount φC
  let ρ : Fin m → ℝ := fun j ↦ ρ₀ (finCongr hm_eq j)
  let E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun i ↦ E₀ (finCongr (show m + 1 = m₀ + 1 by omega) i)
  have hρ_st : StrictMono ρ := fun a b hab ↦ hρ₀_st (by simpa [finCongr] using hab)
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦ hρ₀_pos _
  have hρ_all : ∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ := by
    intro r; rw [hρ₀_all r]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨(finCongr hm_eq).symm j, by simp [ρ]⟩
    · rintro ⟨j, rfl⟩; exact ⟨finCongr hm_eq j, rfl⟩
  have hrep_inv : ∀ j,
      RepresentsRealAlg (extractScalingPosEigInv φC m j) (ρ j)⁻¹ :=
    fun j ↦ extractScalingPosEigInv_spec hC hρ_pos hρ_st hρ_all j
  have hE_sum : (∑ i : Fin (m + 1), E i) = 1 := by
    simpa [E] using (Equiv.sum_comp (finCongr (show m + 1 = m₀ + 1 by omega)) E₀).trans hE₀_sum
  have hE_idem : ∀ i, E i * E i = E i := fun i ↦ hE₀_idem _
  have hE_orth : ∀ i j, i ≠ j → E i * E j = 0 := fun i j hij ↦
    hE₀_orth _ _ fun h ↦ hij ((finCongr (show m + 1 = m₀ + 1 by omega)).injective h)
  have hE_comm : ∀ i, C * E i = E i * C := fun i ↦ hE₀_comm _
  have hE_nilp0 : (C * E 0) ^ d = 0 := by simpa [E] using hE₀_nilp0
  have hE_nilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0 := by
    intro j
    have hidx : finCongr (show m + 1 = m₀ + 1 by omega) j.succ = (finCongr hm_eq j).succ := by
      apply Fin.ext; simp
    simpa [E, ρ, hidx] using hE₀_nilp (finCongr hm_eq j)
  refine ⟨ρ, hρ_st, hρ_pos, hρ_all, hrep_inv, fun n x ↦ ?_⟩
  rw [mem_matPreimage, computeScalingPreimageFormula, realizeOR_orOr]
  -- Helper lemmas for `evalExpArg`.
  have harg_x : ∀ i : Fin d, evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹) ⟨i.val, by omega⟩ = x.ofLp i :=
    fun i ↦ evalExpArg_lt _ _ _ i.isLt
  have harg_n : evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹) ⟨d, by omega⟩ = (n : ℝ) :=
    evalExpArg_eq _ _ _ rfl
  have harg_y : ∀ j : Fin m,
      evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹) ⟨d + 1 + j.val, by omega⟩ = (ρ j)⁻¹ ^ n := fun j ↦ by
    rw [evalExpArg_gt _ _ _ (by dsimp; omega)]
    have hidx : (⟨d + 1 + j.val - (d + 1), by omega⟩ : Fin m) = j := by apply Fin.ext; dsimp; omega
    rw [hidx]
  -- Small steps characterization (`scalingSmallStepsFormula`).
  have hsmall : RealizeOR (scalingSmallStepsFormula φC φT)
      (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ↔ n < d ∧ Matrix.toEuclideanLin (C ^ n) x ∈ T := by
    let K := d * d + d
    let N := K + (d + 1 + m)
    simp only [scalingSmallStepsFormula, realizeOR_orExistsMany, realizeOR_orAnd,
      realizeOR_orRelabel, realizeOR_bundleMatrixFormula hC, realizeOR_orOrList, List.mem_map,
      List.mem_finRange, true_and, exists_exists_eq_and, realizeOR_orEq,
      realizeTermOR_orFreeVar, realizeTermOR_orNatCast, realizeOR_orVecEq,
      realizeVecTerm_orMatMulVec, realizeMatTerm_orMatPow]
    have hCmat : ∀ w : Fin K → ℝ,
        realizeMatTerm (orMatVar (n := N) d 0 (by omega))
          (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) =
        Matrix.of fun a b ↦ Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
          ⟨(finProdFinEquiv (a, b)).val, by have := (finProdFinEquiv (a, b)).isLt; omega⟩ :=
      fun w ↦ by ext a b; rw [realizeMatTerm_orMatVar]; simp
    have huVec : ∀ w : Fin K → ℝ,
        realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
          (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) =
        fun i ↦ Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
          ⟨d * d + i.val, by omega⟩ := fun w ↦ by
      ext i; rw [realizeVecTerm_orVecVar]
    have hxVec : ∀ w : Fin K → ℝ,
        realizeVecTerm (orVecVar (n := N) d K (by omega))
          (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) = x.ofLp := fun w ↦ by
      ext i
      rw [realizeVecTerm_orVecVar]
      have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K ⟨i.val, by omega⟩ := rfl
      rw [hidx, Fin.addCases_right]
      exact harg_x i
    have hnVal : ∀ w : Fin K → ℝ,
        Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨K + d, by omega⟩ = (n : ℝ) :=
      fun w ↦ by
        have hidx : (⟨K + d, by omega⟩ : Fin N) = Fin.natAdd K ⟨d, by omega⟩ := rfl
        rw [hidx, Fin.addCases_right]
        exact harg_n
    constructor
    · rintro ⟨w, hCw_flat, huT, k, hnk, hu_eq⟩
      rw [hnVal w] at hnk
      rw [hCmat w, huVec w, hxVec w] at hu_eq
      have hCw : (Matrix.of fun a b ↦ Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
          ⟨(finProdFinEquiv (a, b)).val, by
            have := (finProdFinEquiv (a, b)).isLt; omega⟩) = C := by
        ext a b
        have := congrFun hCw_flat (finProdFinEquiv (a, b))
        rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
        exact this
      have hnk' : n = k.val := Nat.cast_injective hnk
      rw [hCw, ← hnk'] at hu_eq
      refine ⟨by omega, ?_⟩
      have hu_mem : WithLp.toLp 2 (fun i : Fin d ↦
          Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨d * d + i.val, by omega⟩) ∈ T :=
        (hT _).mp huT
      have heq_vec : WithLp.toLp 2 (fun i : Fin d ↦
          Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨d * d + i.val, by omega⟩) =
          Matrix.toEuclideanLin (C ^ n) x := by
        ext i; exact congrFun hu_eq i
      rwa [← heq_vec]
    · rintro ⟨hnd, hmemT⟩
      let w : Fin K → ℝ := Fin.addCases (flattenMatrix C) (Matrix.toEuclideanLin (C ^ n) x).ofLp
      have hleft : ∀ (t : ℕ) (ht : t < K),
          Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨t, by omega⟩ = w ⟨t, ht⟩ :=
        fun t ht ↦ by
          have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (d + 1 + m) ⟨t, ht⟩ := rfl
          rw [hidx, Fin.addCases_left]
      have hwC : (Matrix.of fun a b : Fin d ↦
          Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
            ⟨(finProdFinEquiv (a, b)).val, by
              have := (finProdFinEquiv (a, b)).isLt; omega⟩) = C := by
        ext a b
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [Matrix.of_apply, hleft _ (by omega)]
        have hidx : (⟨(finProdFinEquiv (a, b)).val, by omega⟩ : Fin K) =
            Fin.castAdd d (finProdFinEquiv (a, b)) := rfl
        rw [hidx]
        simp only [w, Fin.addCases_left, flattenMatrix_finProdFinEquiv]
      have hwU : (fun i : Fin d ↦
          Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨d * d + i.val, by omega⟩) =
          (Matrix.toEuclideanLin (C ^ n) x).ofLp := by
        funext i
        rw [hleft _ (by omega)]
        have hidx : (⟨d * d + i.val, by omega⟩ : Fin K) = Fin.natAdd (d * d) i := rfl
        rw [hidx]; simp [w]
      refine ⟨w, ?_, ?_, ⟨n, hnd⟩, hnVal w, ?_⟩
      · exact (comp_flattenMatrix_eq_iff (by omega) _ C).mpr hwC
      · have hre : (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ∘
            fun i : Fin d ↦ (⟨d * d + i.val, by omega⟩ : Fin N)) =
            (Matrix.toEuclideanLin (C ^ n) x).ofLp := hwU
        rw [hre]
        exact (hT _).mpr hmemT
      · rw [hCmat w, huVec w, hxVec w, hwC, hwU]; rfl
  -- Large steps characterization (`scalingLargeStepsFormula`).
  have hlarge : RealizeOR (scalingLargeStepsFormula φC φT)
      (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ↔ d ≤ n ∧ Matrix.toEuclideanLin (C ^ n) x ∈ T := by
    let offR := d * d
    let offW := offR + m
    let offZ := offW + m
    let offF := offZ + m
    let offE := offF + 1
    let offU := offE + (m + 1) * (d * d)
    let K := offU + d
    let N := K + (d + 1 + m)
    simp only [scalingLargeStepsFormula, realizeOR_orAnd, realizeOR_orLe, realizeTermOR_orNatCast,
      realizeTermOR_orFreeVar, harg_n, Nat.cast_le]
    refine and_congr_right fun hdn ↦ ?_
    simp only [realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
      realizeOR_bundleMatrixFormula hC, realizeOR_isAllPosRootsFormula, realizeOR_orAndList,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      realizeOR_orEq, realizeTermOR_orMul, realizeTermOR_orOne, realizeTermOR_orNatCast,
      realizeTermOR_orFreeVar, realizeTermOR_orPow, realizeOR_orMatEq, realizeMatTerm_orMatFinSum,
      realizeMatTerm_orMatOne, realizeMatTerm_orMatMul, realizeMatTerm_orMatPow,
      realizeMatTerm_orMatSub, realizeMatTerm_orMatSmul, realizeMatTerm_orMatZero,
      realizeOR_orVecEq, realizeVecTerm_orMatMulVec]
    have hxVec : ∀ w : Fin K → ℝ,
        realizeVecTerm (orVecVar (n := N) d K (by omega))
          (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) = x.ofLp := fun w ↦ by
      ext i
      rw [realizeVecTerm_orVecVar]
      have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K ⟨i.val, by omega⟩ := rfl
      rw [hidx, Fin.addCases_right]; exact harg_x i
    have hnVal : ∀ w : Fin K → ℝ,
        RealizeTermOR (orFreeVar (n := N) ⟨K + d, by omega⟩)
          (Sum.elim (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) default) = (n : ℝ) :=
      fun w ↦ by
        rw [realizeTermOR_orFreeVar]
        have hidx : (⟨K + d, by omega⟩ : Fin N) = Fin.natAdd K ⟨d, by omega⟩ := rfl
        rw [hidx, Fin.addCases_right]; exact harg_n
    have hyVal : ∀ (w : Fin K → ℝ) (j : Fin m),
        Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ⟨K + d + 1 + j.val, by omega⟩ =
          (ρ j)⁻¹ ^ n := fun w j ↦ by
      have hidx : (⟨K + d + 1 + j.val, by omega⟩ : Fin N) =
          Fin.natAdd K ⟨d + 1 + j.val, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx, Fin.addCases_right]; exact harg_y j
    have hffVal : ∀ (w : Fin K → ℝ) (r : Fin d),
        RealizeTermOR (orFallFact (orFreeVar (n := N) ⟨K + d, by omega⟩) r.val)
          (Sum.elim (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))) default) =
          (Nat.descFactorial n r.val : ℝ) := fun w r ↦
      realizeTermOR_orFallFact _ _ _ (hnVal w) (le_trans r.isLt.le hdn)
    constructor
    · rintro ⟨w, ⟨hCw_flat, _, hst_w, hall_w⟩,
        ⟨⟨hW, hZ⟩, hF, ⟨hEsum_w, hEidem_w⟩, hEorth_w, hEcomm_w⟩,
        ⟨hEnilp0_w, hEnilp_w⟩, hu_eq, huT⟩
      rw [hxVec w] at hu_eq
      let v : Fin N → ℝ := Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
      have hCw : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = C := by
        ext a b
        rw [realizeMatTerm_orMatVar]
        have := congrFun hCw_flat (finProdFinEquiv (a, b))
        rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
        simpa [v] using this
      rw [hCw] at hall_w hEcomm_w hEnilp0_w hEnilp_w hu_eq
      have hr_eq : (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩) = ρ := by
        refine strictMono_eq_of_range_eq hst_w hρ_st ?_
        ext y; rw [← hall_w y, ← hρ_all y]
      have hw_eq : ∀ j : Fin m, v ⟨offW + j.val, by omega⟩ = (ρ j)⁻¹ := fun j ↦ by
        have hWj : v ⟨offW + j.val, by omega⟩ * v ⟨offR + j.val, by omega⟩ = 1 := hW j
        rw [congrFun hr_eq j] at hWj
        exact eq_inv_of_mul_eq_one_left hWj
      have hz_eq : ∀ j : Fin m, v ⟨offZ + j.val, by omega⟩ = (ρ j) ^ n := fun j ↦ by
        have hZj : v ⟨offZ + j.val, by omega⟩ * v ⟨K + d + 1 + j.val, by omega⟩ = 1 := hZ j
        rw [show v ⟨K + d + 1 + j.val, by omega⟩ = (ρ j)⁻¹ ^ n from hyVal w j, inv_pow] at hZj
        exact (eq_inv_of_mul_eq_one_left hZj).trans (inv_inv _)
      have hF_eq : v ⟨offF, by omega⟩ = (Nat.factorial d : ℝ)⁻¹ :=
        eq_inv_of_mul_eq_one_left hF
      let Ew : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ := fun i ↦
        realizeMatTerm (orMatVar (n := N) d (offE + i.val * (d * d)) (by
          have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
          have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
          omega)) v
      have hEw_orth : ∀ i j : Fin (m + 1), i ≠ j → Ew i * Ew j = 0 := fun i j hij ↦ by
        have h := hEorth_w i j
        simp only [hij, ↓reduceIte, realizeOR_orMatEq, realizeMatTerm_orMatMul,
          realizeMatTerm_orMatZero] at h
        exact h
      have hEw_nilp : ∀ j : Fin m,
          ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * Ew j.succ) ^ d = 0 := fun j ↦ by
        have h : ((C - v ⟨offR + j.val, by omega⟩ • 1) * Ew j.succ) ^ d = 0 := hEnilp_w j
        rwa [congrFun hr_eq j] at h
      have hCn := scaling_pow_formula hρ_pos hEsum_w hEidem_w hEw_orth hEcomm_w
        hEnilp0_w hEw_nilp hdn
      have hmat_eq : (∑ j : Fin m, v ⟨offZ + j.val, by omega⟩ • ∑ r : Fin d,
          ((v ⟨offF, by omega⟩ * ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ)) *
            (RealizeTermOR (orFallFact (orFreeVar (n := N) ⟨K + d, by omega⟩) r.val)
              (Sum.elim v default) * (v ⟨offW + j.val, by omega⟩) ^ r.val)) •
          ((C - v ⟨offR + j.val, by omega⟩ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r.val *
            Ew j.succ)) = C ^ n := by
        rw [hCn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hz_eq j, ← Fin.sum_univ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hffVal w r, hF_eq, hw_eq j, congrFun hr_eq j]
        congr 1
        have hdvd : Nat.factorial r.val ∣ Nat.factorial d := Nat.factorial_dvd_factorial r.isLt.le
        have hdiv : ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ) =
            (Nat.factorial d : ℝ) / (Nat.factorial r.val : ℝ) :=
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hfd_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        rw [hdiv]
        field_simp [hfd_ne]
      have hu_vec : realizeVecTerm (orVecVar (n := N) d offU (by omega)) v =
          (Matrix.toEuclideanLin (C ^ n) x).ofLp := by
        change realizeVecTerm (orVecVar (n := N) d offU (by omega)) v = C ^ n *ᵥ x.ofLp
        rw [← hmat_eq]
        exact hu_eq
      have hu_mem : WithLp.toLp 2 (fun i : Fin d ↦ v ⟨offU + i.val, by omega⟩) ∈ T :=
        (hT _).mp huT
      have heq_u : WithLp.toLp 2 (fun i : Fin d ↦ v ⟨offU + i.val, by omega⟩) =
          Matrix.toEuclideanLin (C ^ n) x := by
        ext i
        have := congrFun hu_vec i
        rw [realizeVecTerm_orVecVar] at this
        exact this
      rwa [← heq_u]
    · intro hmemT
      -- Pack `(C, ρ, ρ⁻¹, ρ^n, (d!)⁻¹, E_0..E_m, C^n x)` into `w : Fin K → ℝ`.
      let w : Fin K → ℝ := fun idx ↦
        if h1 : idx.val < offR then flattenMatrix C ⟨idx.val, h1⟩
        else if h2 : idx.val < offW then ρ ⟨idx.val - offR, by omega⟩
        else if h3 : idx.val < offZ then (ρ ⟨idx.val - offW, by omega⟩)⁻¹
        else if h4 : idx.val < offF then (ρ ⟨idx.val - offZ, by omega⟩) ^ n
        else if h5 : idx.val < offE then (Nat.factorial d : ℝ)⁻¹
        else if h6 : idx.val < offU then
          let rel := idx.val - offE
          if hd0 : d * d = 0 then 0
          else
            let blk : ℕ := rel / (d * d)
            let rem : ℕ := rel % (d * d)
            if hblk : blk < m + 1 then
              flattenMatrix (E ⟨blk, hblk⟩) ⟨rem, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)⟩
            else 0
        else (Matrix.toEuclideanLin (C ^ n) x).ofLp ⟨idx.val - offU, by omega⟩
      let v : Fin N → ℝ := Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹))
      have hleft : ∀ (t : ℕ) (ht : t < K), v ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (d + 1 + m) ⟨t, ht⟩ := rfl
        rw [hidx]; exact Fin.addCases_left _
      have hwC : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = C := by
        ext a b
        rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [show (⟨0 + (finProdFinEquiv (a, b)).val, by omega⟩ : Fin N) =
            ⟨(finProdFinEquiv (a, b)).val, by omega⟩ by apply Fin.ext; simp]
        rw [hleft _ (by omega)]
        simp only [w, offR, hlt, ↓reduceDIte]
        have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          rfl
        rw [hfin, flattenMatrix_finProdFinEquiv]
      have hwR : (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩) = ρ := by
        funext j
        rw [hleft _ (by omega)]
        have h1 : ¬(offR + j.val < offR) := by omega
        have h2 : offR + j.val < offW := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwW : ∀ j : Fin m, v ⟨offW + j.val, by omega⟩ = (ρ j)⁻¹ := fun j ↦ by
        rw [hleft _ (by omega)]
        have h1 : ¬(offW + j.val < offR) := by omega
        have h2 : ¬(offW + j.val < offW) := by omega
        have h3 : offW + j.val < offZ := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwZ : ∀ j : Fin m, v ⟨offZ + j.val, by omega⟩ = (ρ j) ^ n := fun j ↦ by
        rw [hleft _ (by omega)]
        have h1 : ¬(offZ + j.val < offR) := by omega
        have h2 : ¬(offZ + j.val < offW) := by omega
        have h3 : ¬(offZ + j.val < offZ) := by omega
        have h4 : offZ + j.val < offF := by omega
        simp only [w, h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwF : v ⟨offF, by omega⟩ = (Nat.factorial d : ℝ)⁻¹ := by
        rw [hleft _ (by omega)]
        have h1 : ¬(offF < offR) := by omega
        have h2 : ¬(offF < offW) := by omega
        have h3 : ¬(offF < offZ) := by omega
        have h4 : ¬(offF < offF) := by omega
        have h5 : offF < offE := by omega
        simp only [w, h1, h2, h3, h4, h5, ↓reduceDIte]
      have hwE : ∀ i : Fin (m + 1),
          realizeMatTerm (orMatVar (n := N) d (offE + i.val * (d * d)) (by
            have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
            have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
            omega)) v = E i := fun i ↦ by
        ext a b
        rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        have hdd_pos : 0 < d * d := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        have hdd_ne : d * d ≠ 0 := hdd_pos.ne'
        have hbound : i.val * (d * d) + (finProdFinEquiv (a, b)).val < (m + 1) * (d * d) := by
          have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
          have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
          omega
        rw [hleft _ (by omega)]
        have h1 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offR) := by omega
        have h2 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offW) := by omega
        have h3 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offZ) := by omega
        have h4 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offF) := by omega
        have h5 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offE) := by omega
        have h6 : offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offU := by omega
        dsimp only [w]
        simp only [h1, h2, h3, h4, h5, h6, hdd_ne, ↓reduceDIte]
        have hrel : offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE =
            (finProdFinEquiv (a, b)).val + d * d * i.val := by ring_nf; omega
        have hdiv : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d) =
            i.val := by
          rw [hrel, Nat.add_mul_div_left _ _ hdd_pos, Nat.div_eq_of_lt hlt, zero_add]
        have hmod : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) % (d * d) =
            (finProdFinEquiv (a, b)).val := by
          rw [hrel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hblk : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d) <
            m + 1 := by rw [hdiv]; exact i.isLt
        simp only [hblk, ↓reduceDIte]
        have hfin_i : (⟨(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d),
            hblk⟩ : Fin (m + 1)) = i := Fin.ext hdiv
        have hfin_k : (⟨(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) % (d * d),
            Nat.mod_lt _ (Nat.pos_of_ne_zero hdd_ne)⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          Fin.ext hmod
        rw [hfin_i, hfin_k, flattenMatrix_finProdFinEquiv]
      have hwU : (fun i : Fin d ↦ v ⟨offU + i.val, by omega⟩) =
          (Matrix.toEuclideanLin (C ^ n) x).ofLp := by
        funext i
        rw [hleft _ (by omega)]
        have h1 : ¬(offU + i.val < offR) := by omega
        have h2 : ¬(offU + i.val < offW) := by omega
        have h3 : ¬(offU + i.val < offZ) := by omega
        have h4 : ¬(offU + i.val < offF) := by omega
        have h5 : ¬(offU + i.val < offE) := by omega
        have h6 : ¬(offU + i.val < offU) := by omega
        simp only [w, h1, h2, h3, h4, h5, h6, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwU_vec : realizeVecTerm (orVecVar (n := N) d offU (by omega)) v = C ^ n *ᵥ x.ofLp := by
        ext i
        rw [realizeVecTerm_orVecVar]
        exact congrFun hwU i
      refine ⟨w, ⟨?_, ?_, ?_, ?_⟩,
        ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_, ⟨?_, fun i ↦ ?_⟩, fun i j ↦ ?_, fun i ↦ ?_⟩,
        ⟨?_, fun j ↦ ?_⟩, ?_, ?_⟩
      · ext k
        have hk := congrFun (congrFun hwC (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
        rw [realizeMatTerm_orMatVar] at hk
        have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
            k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
        rw [Function.comp_apply, flattenMatrix_apply]
        refine Eq.trans ?_ hk
        congr 1; apply Fin.ext; dsimp; omega
      · intro j; change 0 < v ⟨offR + j.val, by omega⟩; rw [congrFun hwR j]; exact hρ_pos j
      · change StrictMono (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩); rw [hwR]; exact hρ_st
      · intro r; change (0 < r ∧ (realizeMatTerm _ v).charpoly.IsRoot r) ↔
          r ∈ Set.range (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩)
        rw [hwC, hwR]; exact hρ_all r
      · change v ⟨offW + j.val, by omega⟩ * v ⟨offR + j.val, by omega⟩ = 1
        rw [hwW j, congrFun hwR j, inv_mul_cancel₀ (hρ_pos j).ne']
      · change v ⟨offZ + j.val, by omega⟩ * v ⟨K + d + 1 + j.val, by omega⟩ = 1
        rw [hwZ j, show v ⟨K + d + 1 + j.val, by omega⟩ = (ρ j)⁻¹ ^ n from hyVal w j,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero n (hρ_pos j).ne')]
      · change v ⟨offF, by omega⟩ * (Nat.factorial d : ℝ) = 1
        rw [hwF, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
      · change (∑ i : Fin (m + 1), realizeMatTerm _ v) = 1
        exact (Finset.sum_congr rfl fun i _ ↦ hwE i).trans hE_sum
      · change realizeMatTerm _ v * realizeMatTerm _ v = realizeMatTerm _ v
        rw [hwE i]; exact hE_idem i
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, realizeOR_orMatEq, realizeMatTerm_orMatMul,
            realizeMatTerm_orMatZero]
          change realizeMatTerm _ v * realizeMatTerm _ v = 0
          rw [hwE i, hwE j]; exact hE_orth i j hij
      · change realizeMatTerm _ v * realizeMatTerm _ v = realizeMatTerm _ v * realizeMatTerm _ v
        rw [hwC, hwE i]; exact hE_comm i
      · change (realizeMatTerm _ v * realizeMatTerm _ v) ^ d = 0
        rw [hwC, hwE 0]; exact hE_nilp0
      · change ((realizeMatTerm _ v - v ⟨offR + j.val, by omega⟩ • 1) * realizeMatTerm _ v) ^ d = 0
        rw [hwC, congrFun hwR j, hwE j.succ]; exact hE_nilp j
      · rw [hxVec w]
        change realizeVecTerm _ v = _
        rw [hwU_vec]
        congr 1
        rw [scaling_pow_formula hρ_pos hE_sum hE_idem hE_orth hE_comm hE_nilp0 hE_nilp hdn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range]
        change _ = v ⟨offZ + j.val, by omega⟩ • ∑ r : Fin d,
          ((v ⟨offF, by omega⟩ * ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ)) *
            (RealizeTermOR (orFallFact (orFreeVar (n := N) ⟨K + d, by omega⟩) r.val)
              (Sum.elim v default) * v ⟨offW + j.val, by omega⟩ ^ r.val)) •
          ((realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v -
              v ⟨offR + j.val, by omega⟩ • 1) ^ r.val *
            realizeMatTerm (orMatVar (n := N) d (offE + j.succ.val * (d * d)) (by
              have h1 : (j.succ.val + 1) * (d * d) ≤ (m + 1) * (d * d) :=
                Nat.mul_le_mul_right _ j.succ.isLt
              have h2 : j.succ.val * (d * d) + d * d = (j.succ.val + 1) * (d * d) := by ring
              omega)) v)
        rw [hwZ j]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hffVal w r, hwF, hwW j, hwC, congrFun hwR j, hwE j.succ]
        congr 1
        have hdvd : Nat.factorial r.val ∣ Nat.factorial d := Nat.factorial_dvd_factorial r.isLt.le
        have hdiv : ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ) =
            (Nat.factorial d : ℝ) / (Nat.factorial r.val : ℝ) :=
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hfd_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        rw [hdiv]
        field_simp [hfd_ne]
      · have hre : (v ∘ fun i : Fin d ↦ (⟨offU + i.val, by omega⟩ : Fin N)) =
            (Matrix.toEuclideanLin (C ^ n) x).ofLp := hwU
        rw [show (Fin.addCases w (evalExpArg x.ofLp n (fun j ↦ (ρ j)⁻¹)) ∘
            fun i : Fin d ↦ (⟨offU + i.val, by omega⟩ : Fin N)) =
            (Matrix.toEuclideanLin (C ^ n) x).ofLp from hre]
        exact (hT _).mpr hmemT
  rw [hsmall, hlarge]
  by_cases hnd : n < d
  · have hnot : ¬(d ≤ n) := by omega
    simp [hnd, hnot]
  · have hdn : d ≤ n := by omega
    simp [hnd, hdn]

/-- **Lemma 13 (`thm:scaling-matrices-lim-shape`)**: Computable `langOR` formula representing the
Kuratowski limit shape of `(C^{-n} · T)_{n ∈ ℕ}`. -/
def computeScalingLimitShape {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1))
    (φT : langOR.Formula (Fin d)) : langOR.Formula (Fin d) :=
  computeLimitShape (computeScalingPreimageFormula φC φT)
    (extractScalingPosEigInv φC (scalingPosEigCount φC))

/-- **Lemma 13 (`thm:scaling-matrices-lim-shape`)**: For any real algebraic scaling matrix `C`
(represented by `φC`) and semialgebraic `T` (represented by `φT`), the sequence
`(C^{-n} · T)_{n ∈ ℕ}` converges in the Kuratowski sense to a semialgebraic limit shape `L`
represented by `computeScalingLimitShape φC φT`. -/
theorem computeScalingLimitShape_spec {d : ℕ}
    {φC : Fin d → Fin d → langOR.Formula (Fin 1)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : RepresentsMatrix φC C) (hCsc : IsScalingMatrix C)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) :
    IsLimitShape (fun n ↦ matPreimage (C ^ n) T)
      (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) ∧
    RepresentsSet (computeScalingLimitShape φC φT)
      (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) := by
  obtain ⟨ρ, _, hρ_pos, _, hrep_inv, hZ⟩ := computeScalingPreimageFormula_spec hC hCsc hT
  exact computeLimitShape_spec hrep_inv (fun j ↦ inv_pos.mpr (hρ_pos j)) hZ

end

end Papers.arxiv_2410_13053
