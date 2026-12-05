module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Papers.arxiv_2402_19130.MatrixLemmas
import Papers.arxiv_2402_19130.SubspaceExtension
/-!
# Algebraic Operators of Degree Two and Triple Jordan Products (Lemma 2.6)

Finite-dimensional subspace extension machinery and case analysis for bounded linear operators
$A \in \mathcal{B}(\mathcal{X})$ of algebraic degree $2$ and rank greater than $1$ on a real or
complex Banach space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$, proving Lemma 2.6 of
Hosseinzadeh and Petek (`arXiv:2402.19130`) with standard Lean axioms.

## Main declarations

- **Technical separation lemma (`lem:tech`, Lemma 2.6)**: `lemma_tech_i`, `lemma_tech_ii`.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Lemma 2.6: `lemma_tech_i` (part (i)), `lemma_tech_ii` (part (ii)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section MatrixLocalDefs

variable {K : Type*} [Field K]

private lemma matCa_def (a : K) : matCa a =
    Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => a | _, _ => 0 :=
  rfl

private lemma matCb_def (b : K) : matCb b = matCa b := rfl

private lemma matA0_def (u : K) : matA0 u =
    Matrix.of fun i j : Fin 3 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => u | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

private lemma matB0_def (v : K) : matB0 v = matA0 v := rfl

private lemma matT12_def (u v : K) : matT12 u v =
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => -2 * u | 1, 0 => 1 | 2, 0 => (2 * (v - u))⁻¹ | 2, 1 => 1 | _, _ => 0 := rfl

private lemma matB125_def : (matB125 : Matrix (Fin 3) (Fin 3) K) =
    Matrix.of fun i j : Fin 3 ↦ match i, j with | 2, 2 => -1 | _, _ => 0 := rfl

private lemma matAab_def (a b : K) : matAab a b =
    Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 1 => b | 1, 0 => 1 | 1, 1 => a | 2, 3 => b | 3, 2 => 1 | 3, 3 => a | _, _ => 0 :=
  rfl

end MatrixLocalDefs

section QuadraticAndLinearHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_sq_eq_add_of_minpoly_natDegree_two {R : Type*} [Ring R] [Algebra 𝕜 R]
    {T : R} (hT_int : IsIntegral 𝕜 T) (hT_deg : (minpoly 𝕜 T).natDegree = 2) :
    ∃ a b : 𝕜, T ^ 2 = a • T + b • (1 : R) ∧ ∀ c : 𝕜, T ≠ c • (1 : R) := by
  set p := minpoly 𝕜 T
  have hp_sum : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    conv_lhs => rw [Polynomial.as_sum_range' p 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hp2 : p.coeff 2 = 1 := by rw [← hT_deg]; exact (minpoly.monic hT_int).leadingCoeff
  have haeval : Polynomial.aeval T p = 0 := minpoly.aeval 𝕜 T
  rw [hp_sum, hp2] at haeval
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    one_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] at haeval
  refine ⟨-(p.coeff 1), -(p.coeff 0), ?_, ?_⟩
  · rw [neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero]
    calc T ^ 2 + (p.coeff 1 • T + p.coeff 0 • (1 : R))
        = p.coeff 0 • 1 + p.coeff 1 • T + T ^ 2 := by abel
      _ = 0 := haeval
  · intro c hc
    have hq : Polynomial.aeval T (Polynomial.X - Polynomial.C c) = 0 := by
      simp [hc, Algebra.algebraMap_eq_smul_one]
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd 𝕜 T hq)
      (Polynomial.monic_X_sub_C c).ne_zero
    rw [Polynomial.natDegree_X_sub_C] at hle; change p.natDegree ≤ 1 at hle; omega

private lemma exists_smul_of_not_linearIndependent_fin2 {u v : X} (hu : u ≠ 0)
    (hdep : ¬ LinearIndependent 𝕜 ![u, v]) : ∃ c : 𝕜, v = c • u := by
  by_contra hnone; push Not at hnone
  refine hdep (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    refine hnone (-(g 1)⁻¹ * g 0) ?_
    have h2 : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hg
    calc v = (g 1)⁻¹ • (g 1 • v) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      _ = (g 1)⁻¹ • -(g 0 • u) := by rw [h2]
      _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right hu
  intro i; fin_cases i <;> assumption

private lemma exists_linearIndependent_self_apply (hX : 3 ≤ Module.rank 𝕜 X)
    {A : X →L[𝕜] X} (hnot_scalar : ∀ c : 𝕜, A ≠ c • (1 : X →L[𝕜] X)) :
    ∃ x : X, LinearIndependent 𝕜 ![x, A x] := by
  by_contra hall; push Not at hall
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hcol : ∀ x : X, ∃ c : 𝕜, A x = c • x := fun x ↦ by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · exact exists_smul_of_not_linearIndependent_fin2 hx (hall x)
  obtain ⟨c₀, hc₀⟩ := hcol x₀
  refine hnot_scalar c₀ (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [smul_apply, one_apply_eq_self]
  by_cases hy : y = 0
  · simp [hy]
  · obtain ⟨cy, hcy⟩ := hcol y
    by_cases hxy : LinearIndependent 𝕜 ![x₀, y]
    · obtain ⟨cxy, hcxy⟩ := hcol (x₀ + y)
      have heq : (cxy - c₀) • x₀ + (cxy - cy) • y = 0 := by
        have h1 : A (x₀ + y) = A x₀ + A y := map_add A x₀ y
        rw [hcxy, hc₀, hcy, smul_add] at h1
        calc (cxy - c₀) • x₀ + (cxy - cy) • y
            = (cxy • x₀ + cxy • y) - (c₀ • x₀ + cy • y) := by simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr h1
      have hc := Fintype.linearIndependent_iff.mp hxy ![cxy - c₀, cxy - cy]
        (by simpa [Fin.sum_univ_two] using heq)
      have h0 : cxy - c₀ = 0 := hc 0
      have h1 : cxy - cy = 0 := hc 1
      rw [hcy, ← sub_eq_zero.mp h1, sub_eq_zero.mp h0]
    · obtain ⟨t, ht⟩ := exists_smul_of_not_linearIndependent_fin2 hx₀ hxy
      rw [ht, map_smul, hc₀, smul_comm]

private lemma exists_linearIndependent_pair_mem {S : Submodule 𝕜 X} (hS : 1 < Module.rank 𝕜 S) :
    ∃ v₀ v₁ : X, v₀ ∈ S ∧ v₁ ∈ S ∧ LinearIndependent 𝕜 ![v₀, v₁] := by
  have hS_nt : Nontrivial S := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_trans zero_lt_one hS)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : S)
  have hv₀_ne : (u₀ : X) ≠ 0 := Subtype.coe_ne_coe.mpr hu₀
  let L : Submodule 𝕜 X := Submodule.span 𝕜 {(u₀ : X)}
  have hL_ne : L ≠ S := fun heq ↦ by
    have hrk : Module.rank 𝕜 S = 1 := by
      rw [← heq, ← Module.finrank_eq_rank]
      exact Nat.cast_eq_one.mpr (finrank_span_singleton hv₀_ne)
    exact not_lt_of_ge (le_of_eq hrk) hS
  obtain ⟨v₁, hv₁S, hv₁L⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u₀.2)) hL_ne)
  refine ⟨(u₀ : X), v₁, u₀.2, hv₁S, ?_⟩
  by_contra hdep
  obtain ⟨c, hc⟩ := exists_smul_of_not_linearIndependent_fin2 hv₀_ne hdep
  exact hv₁L (hc ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private lemma quad_splits_in_dim_three {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : Module.finrank 𝕜 Y = 3) {T : Y →L[𝕜] Y} {a b : 𝕜}
    (hquad : T ^ 2 = a • T + b • (1 : Y →L[𝕜] Y)) (hb : b ≠ 0) :
    ∃ lam₁ lam₂ : 𝕜, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ lam₁ + lam₂ = a ∧ lam₁ * lam₂ = -b ∧
      (T - lam₁ • (1 : Y →L[𝕜] Y)) * (T - lam₂ • (1 : Y →L[𝕜] Y)) = 0 := by
  have hfin : FiniteDimensional 𝕜 Y := Module.finite_of_finrank_eq_succ hY
  have hntY : Nontrivial Y := Module.nontrivial_of_finrank_eq_succ hY
  set f : Module.End 𝕜 Y := (T : Module.End 𝕜 Y)
  have hf_int : IsIntegral 𝕜 f := Algebra.IsIntegral.isIntegral f
  have hf_quad : f ^ 2 = a • f + b • 1 := by ext y; exact DFunLike.congr_fun hquad y
  let p : Polynomial 𝕜 := Polynomial.X * (Polynomial.X - Polynomial.C a) - Polynomial.C b
  have hp_monic : p.Monic := (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C a)).sub_of_left (by
    rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  have hp_deg : p.natDegree = 2 := by
    have hdeg1 : (Polynomial.X * (Polynomial.X - Polynomial.C a)).natDegree = 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C a).ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C, hdeg1]; omega), hdeg1]
  have hp_aeval : Polynomial.aeval f p = 0 := by
    simp only [p, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    ext y
    have hy := LinearMap.congr_fun hf_quad y
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply, sq] at hy ⊢
    change f (f y - a • y) - b • y = 0
    rw [map_sub, map_smul, hy]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    abel
  obtain ⟨d, hd⟩ : ∃ d, (minpoly 𝕜 f).natDegree = d := ⟨_, rfl⟩
  have hdeg_min_le : d ≤ 2 := by
    rw [← hd, ← hp_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd 𝕜 f hp_aeval) hp_monic.ne_zero
  have hdeg_min_pos : 0 < d := hd ▸ minpoly.natDegree_pos hf_int
  have hroot_char : ∃ lam₁ : 𝕜, f.charpoly.IsRoot lam₁ := by
    rcases LinearMap.minpoly_dvd_charpoly f with ⟨q, hq⟩
    by_cases hd1 : d = 1
    · have hmin_deg : (minpoly 𝕜 f).natDegree = 1 := hd.trans hd1
      obtain ⟨lam₁, hlam₁⟩ := Polynomial.exists_root_of_natDegree_eq_one hmin_deg
      exact ⟨lam₁, by rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hlam₁, zero_mul]⟩
    · have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ f.charpoly_monic.ne_zero)
      have hq_deg : q.natDegree = 1 := by
        have h1 : f.charpoly.natDegree = (minpoly 𝕜 f).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (minpoly.ne_zero hf_int) hq_ne]
        rw [f.charpoly_natDegree, hY, hd] at h1
        omega
      obtain ⟨lam₁, hlam₁⟩ := Polynomial.exists_root_of_natDegree_eq_one hq_deg
      exact ⟨lam₁, by rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hlam₁, mul_zero]⟩
  obtain ⟨lam₁, hlam₁⟩ := hroot_char
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f lam₁).mpr hlam₁).exists_hasEigenvector
  have hv_quad : (lam₁ ^ 2 - a * lam₁ - b) • v = 0 := by
    have h1 := LinearMap.congr_fun hf_quad v
    simp only [pow_two, mul_apply_eq_comp, hv.apply_eq_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, smul_smul] at h1
    calc (lam₁ ^ 2 - a * lam₁ - b) • v
        = (lam₁ * lam₁) • v - (a * lam₁) • v - b • v := by simp only [sq, sub_smul]
      _ = 0 := by rw [h1]; abel
  have hroot1 : lam₁ ^ 2 - a * lam₁ - b = 0 := (smul_eq_zero.mp hv_quad).resolve_right hv.2
  refine ⟨lam₁, a - lam₁, ?_, ?_, by ring, by linear_combination -hroot1, ?_⟩
  · intro h0; rw [h0] at hroot1; exact hb (by linear_combination -hroot1)
  · intro h0; rw [sub_eq_zero.mp h0] at hroot1; exact hb (by linear_combination -hroot1)
  · ext y
    have h1 := DFunLike.congr_fun hquad y
    simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, sq, add_apply] at h1 ⊢
    simp only [map_sub, map_smul, smul_sub, smul_smul, h1]
    have hb' : b + lam₁ * (a - lam₁) = 0 := by linear_combination -hroot1
    calc a • T y + b • y - (a - lam₁) • T y - (lam₁ • T y - (lam₁ * (a - lam₁)) • y)
        = (b + lam₁ * (a - lam₁)) • y := by module
      _ = 0 := by rw [hb', zero_smul]

end QuadraticAndLinearHelpers

section CaseAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def matE01 {K : Type*} [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 1 => 1 | _, _ => 0

private def matE22 {K : Type*} [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 2, 2 => 1 | _, _ => 0

private def matE02 {K : Type*} [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 2 => 1 | _, _ => 0

private def matE01E22 {K : Type*} [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 1 => 1 | 2, 2 => 1 | _, _ => 0

private def matE01E12 {K : Type*} [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0

private lemma minpoly_natDegree_three_of_annih {M : Matrix (Fin 3) (Fin 3) 𝕜}
    {p : Polynomial 𝕜} (hp_monic : p.Monic) (hp_deg : p.natDegree = 3)
    (hp_eval : Polynomial.aeval M p = 0)
    (hmin : ∀ q : Polynomial 𝕜, q.natDegree < 3 → Polynomial.aeval M q = 0 → q = 0) :
    (minpoly 𝕜 M).natDegree = 3 := by
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd 𝕜 M hp_eval) hp_monic.ne_zero
  rw [hp_deg] at hle
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral M)
    (hmin (minpoly 𝕜 M) hlt (minpoly.aeval 𝕜 M))

private lemma aeval_lt_three_eq {M : Matrix (Fin 3) (Fin 3) 𝕜} {q : Polynomial 𝕜}
    (hlt : q.natDegree < 3) :
    Polynomial.aeval M q = q.coeff 0 • 1 + q.coeff 1 • M + q.coeff 2 • M ^ 2 := by
  conv_lhs => rw [Polynomial.as_sum_range' q 3 hlt]
  simp [Finset.sum_range_succ, Algebra.algebraMap_eq_smul_one]

private lemma poly_eq_zero_of_lt_three {q : Polynomial 𝕜} (hlt : q.natDegree < 3)
    (hc0 : q.coeff 0 = 0) (hc1 : q.coeff 1 = 0) (hc2 : q.coeff 2 = 0) : q = 0 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> assumption
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)

private lemma minpoly_natDegree_matE01E22 :
    (minpoly 𝕜 (matE01E22 : Matrix (Fin 3) (Fin 3) 𝕜)).natDegree = 3 := by
  have h2 : (matE01E22 : Matrix (Fin 3) (Fin 3) 𝕜) ^ 2 = matE22 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE01E22, matE22, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : (matE01E22 : Matrix (Fin 3) (Fin 3) 𝕜) ^ 3 = matE22 := by
    rw [pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE01E22, matE22, Matrix.mul_apply, Fin.sum_univ_three]
  refine minpoly_natDegree_three_of_annih
    ((Polynomial.monic_X_pow 2).mul (Polynomial.monic_X_sub_C 1))
    (by rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
          (Polynomial.monic_X_sub_C (1 : 𝕜)).ne_zero, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_X_sub_C])
    (by simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, mul_sub, mul_one,
          ← pow_succ, show (2 + 1 : ℕ) = 3 by rfl, h3, h2, sub_self])
    fun q hlt hq_eval ↦ ?_
  rw [aeval_lt_three_eq hlt, h2] at hq_eval
  have hc0 : q.coeff 0 = 0 := by simpa [matE01E22, matE22] using congrFun (congrFun hq_eval 1) 1
  have hc1 : q.coeff 1 = 0 := by
    simpa [matE01E22, matE22, hc0] using congrFun (congrFun hq_eval 0) 1
  have hc2 : q.coeff 2 = 0 := by
    simpa [matE01E22, matE22, hc0, hc1] using congrFun (congrFun hq_eval 2) 2
  exact poly_eq_zero_of_lt_three hlt hc0 hc1 hc2

private lemma minpoly_natDegree_matE01E12 :
    (minpoly 𝕜 (matE01E12 : Matrix (Fin 3) (Fin 3) 𝕜)).natDegree = 3 := by
  have h2 : (matE01E12 : Matrix (Fin 3) (Fin 3) 𝕜) ^ 2 = matE02 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE01E12, matE02, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : (matE01E12 : Matrix (Fin 3) (Fin 3) 𝕜) ^ 3 = 0 := by
    rw [pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE01E12, matE02, Matrix.mul_apply, Fin.sum_univ_three]
  refine minpoly_natDegree_three_of_annih (Polynomial.monic_X_pow 3) (Polynomial.natDegree_X_pow 3)
    (by rw [map_pow, Polynomial.aeval_X, h3]) fun q hlt hq_eval ↦ ?_
  rw [aeval_lt_three_eq hlt, h2] at hq_eval
  have hc0 : q.coeff 0 = 0 := by simpa [matE01E12, matE02] using congrFun (congrFun hq_eval 0) 0
  have hc1 : q.coeff 1 = 0 := by
    simpa [matE01E12, matE02, hc0] using congrFun (congrFun hq_eval 0) 1
  have hc2 : q.coeff 2 = 0 := by
    simpa [matE01E12, matE02, hc0, hc1] using congrFun (congrFun hq_eval 0) 2
  exact poly_eq_zero_of_lt_three hlt hc0 hc1 hc2

private lemma matrixAscent_and_descent_smul_of_sq_zero {c : 𝕜} (hc : c ≠ 0)
    {E : Matrix (Fin 3) (Fin 3) 𝕜} (hE2 : E ^ 2 = 0) (hE1 : E ≠ 0) :
    matrixAscent (c • E) = 2 ∧ matrixDescent (c • E) = 2 := by
  rw [matrixAscent_smul hc, matrixDescent_smul hc]
  have hnc : nilpotencyClass E = 2 := nilpotencyClass_eq_succ_iff.mpr ⟨hE2, by simpa using hE1⟩
  simpa [hnc] using matrixAscent_and_descent_of_isNilpotent ⟨2, hE2⟩

private lemma matrixAscent_and_descent_smul_matE22 {c : 𝕜} (hc : c ≠ 0) :
    matrixAscent (c • (matE22 : Matrix (Fin 3) (Fin 3) 𝕜)) = 1 ∧
      matrixDescent (c • (matE22 : Matrix (Fin 3) (Fin 3) 𝕜)) = 1 := by
  rw [matrixAscent_smul hc, matrixDescent_smul hc]
  have hsq : (matE22 : Matrix (Fin 3) (Fin 3) 𝕜) ^ 2 = matE22 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE22, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have ha1 : (1 : ℕ∞) ≤ matrixAscent (matE22 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    by_contra hlt; push Not at hlt
    have h1 := LinearMap.ker_eq_bot.mpr
      (Module.End.injective_iff_ascent_eq_zero.mpr (Order.lt_one_iff.mp hlt))
    have hv : (fun i : Fin 3 ↦ if i = 0 then (1 : 𝕜) else 0) ∈
        LinearMap.ker (Matrix.toLin' (matE22 : Matrix (Fin 3) (Fin 3) 𝕜)) := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [matE22, Matrix.mulVec, dotProduct]
    rw [h1, Submodule.mem_bot] at hv
    exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa using congrFun hv (0 : Fin 3))
  have hd1 : (1 : ℕ∞) ≤ matrixDescent (matE22 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    by_contra hlt; push Not at hlt
    obtain ⟨v, hv⟩ := (Module.End.surjective_iff_descent_eq_zero.mpr (Order.lt_one_iff.mp hlt))
      (fun i : Fin 3 ↦ if i = 0 then (1 : 𝕜) else 0)
    have h0' := congrFun hv 0; simp [matE22, Matrix.mulVec, dotProduct] at h0'
  have ha_le : matrixAscent (matE22 : Matrix (Fin 3) (Fin 3) 𝕜) ≤ 1 := by
    rw [matrixAscent_def]; exact (Module.End.ascent_le_natCast_iff _ 1).mpr (by
      rw [Module.End.hasAscentAt_iff, pow_one, show (1 + 1 : ℕ) = 2 by rfl, matrixToLin'_pow, hsq])
  have hd_le : matrixDescent (matE22 : Matrix (Fin 3) (Fin 3) 𝕜) ≤ 1 := by
    rw [matrixDescent_def]; exact (Module.End.descent_le_natCast_iff _ 1).mpr (by
      rw [Module.End.hasDescentAt_iff, pow_one, show (1 + 1 : ℕ) = 2 by rfl, matrixToLin'_pow, hsq])
  exact ⟨le_antisymm ha_le ha1, le_antisymm hd_le hd1⟩

private lemma isUnit_matT125_mul_matCa_mul_matT125 {c : 𝕜} (hc : c ≠ 0) :
    IsUnit ((matT125 : Matrix (Fin 3) (Fin 3) 𝕜) * matCa c * matT125) := by
  have hW : (matT125 : Matrix (Fin 3) (Fin 3) 𝕜) * matCa c * matT125 =
      Matrix.of (fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 1
        | 1, 0 => 1 - c | 1, 1 => 1
        | 2, 0 => -1 | 2, 1 => -1 | _, _ => 0) := by
    rw [matT125, matCa_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine Matrix.mulVec_injective_iff_isUnit.mp
    ((injective_iff_map_eq_zero
      ((matT125 : Matrix (Fin 3) (Fin 3) 𝕜) * matCa c * matT125).mulVecLin).mpr fun v hv ↦ ?_)
  have r2 : -v 0 + -v 1 = 0 := by
    simpa [hW, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 2
  have hv1 : v 1 = -v 0 := by linear_combination -r2
  have r1 : (1 - c) * v 0 + v 1 = 0 := by
    simpa [hW, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination -r1 + hv1 : c * v 0 = 0)).resolve_left hc
  have hv1' : v 1 = 0 := by simp [hv1, hv0]
  have r0 : 2 * v 0 + v 1 + v 2 = 0 := by
    simpa [hW, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
  have hv2 : v 2 = 0 := by simpa [hv0, hv1'] using r0
  ext i; fin_cases i <;> assumption

private lemma smul_one_add_smul_matCa_eq_smul_matCb {lam₁ lam₂ w : 𝕜}
    (hlam₁ : lam₁ ≠ 0) (hwl : w + lam₁ ≠ 0) :
    w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₁ • matCa (lam₂ * lam₁⁻¹) =
      (w + lam₁) • matCb ((w + lam₂) * (w + lam₁)⁻¹) := by
  rw [matCb_def, matCa_def, matCa_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
  all_goals first | (
    apply mul_right_cancel₀ (mul_ne_zero hlam₁ hwl)
    have h1 : lam₁ * lam₂ * lam₁⁻¹ * (lam₁ * (w + lam₁)) = lam₁ * lam₂ * (w + lam₁) := by
      calc lam₁ * lam₂ * lam₁⁻¹ * (lam₁ * (w + lam₁))
          = lam₁ * lam₂ * (lam₁⁻¹ * lam₁) * (w + lam₁) := by ring
        _ = lam₁ * lam₂ * (w + lam₁) := by rw [inv_mul_cancel₀ hlam₁, mul_one]
    have h2 : (w + lam₂) * (w + lam₁)⁻¹ * (lam₁ * (w + lam₁)) = (w + lam₂) * lam₁ := by
      calc (w + lam₂) * (w + lam₁)⁻¹ * (lam₁ * (w + lam₁))
          = (w + lam₂) * ((w + lam₁)⁻¹ * (w + lam₁)) * lam₁ := by ring
        _ = (w + lam₂) * lam₁ := by rw [inv_mul_cancel₀ hwl, mul_one]
    linear_combination h1 - (w + lam₁) * h2) | ring

private def TechWitness (A : X →L[𝕜] X) (w : 𝕜) (P : (X →L[𝕜] X) → (X →L[𝕜] X) → Prop) : Prop :=
  let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
  ∃ N : X →L[𝕜] X,
    IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
    FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
    ((operatorAscent (N * A * N) = 3 ∧ operatorDescent (N * A * N) = 3 ∧
        operatorAscent (N * B * N) = 2 ∧ operatorDescent (N * B * N) = 2) ∨
      P N B)

private lemma case_b_eq_zero_a_ne_zero {A : X →L[𝕜] X}
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)))
    (hnot_scalar : ∀ c : 𝕜, A ≠ c • (1 : X →L[𝕜] X))
    {a : 𝕜} (ha : a ≠ 0) (hsq : A ^ 2 = a • A) {w : 𝕜} (hw : w ≠ 0) :
    TechWitness A w fun N B ↦ w + a = 0 ∧
      operatorAscent (A * N * A) = 2 ∧ operatorDescent (A * N * A) = 2 ∧
      operatorAscent (B * N * B) = 1 ∧ operatorDescent (B * N * B) = 1 := by
  dsimp only [TechWitness]
  set P : X →L[𝕜] X := a⁻¹ • A
  have hP2 : P ^ 2 = P := by
    have hAA : A * A = a • A := by rw [← sq, hsq]
    rw [sq, smul_mul_smul_comm, hAA, smul_smul]; congr 1; field_simp [ha]
  have hrng_eq : LinearMap.range (P : Module.End 𝕜 X) = LinearMap.range (A : Module.End 𝕜 X) := by
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨a⁻¹ • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨a • x, ?_⟩⟩
    · change A (a⁻¹ • x) = y; rw [map_smul]; exact hx
    · change a⁻¹ • A (a • x) = y; rw [map_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]; exact hx
  obtain ⟨v₀, v₁, hv₀P, hv₁P, hv₀₁⟩ := exists_linearIndependent_pair_mem (hrng_eq ▸ hA_rk)
  have hPv₀ : P v₀ = v₀ := by
    rcases hv₀P with ⟨x₀, rfl⟩; simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hP2 x₀
  have hPv₁ : P v₁ = v₁ := by
    rcases hv₁P with ⟨x₁, rfl⟩; simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hP2 x₁
  have h1P_ne : (1 - P : X →L[𝕜] X) ≠ 0 := fun h0 ↦ hnot_scalar a (by
    have hA : A = a • P := by simp [P, smul_smul, mul_inv_cancel₀ ha]
    rw [hA, (sub_eq_zero.mp h0).symm])
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : X, (1 - P) x₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact h1P_ne (ContinuousLinearMap.ext hall)
  set v₂ : X := (1 - P) x₂
  have hPv₂ : P v₂ = 0 := by
    simp only [v₂, sub_apply, one_apply_eq_self, map_sub]
    have h := DFunLike.congr_fun hP2 x₂; simp only [sq, mul_apply_eq_comp] at h; rw [h, sub_self]
  have hli : LinearIndependent 𝕜 ![v₀, v₁, v₂] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hg
    have hgP : g 0 • v₀ + g 1 • v₁ = 0 := by
      have h1 := congrArg P hg
      simp only [map_add, map_smul, map_zero, hPv₀, hPv₁, hPv₂, smul_zero, add_zero] at h1; exact h1
    have hc := Fintype.linearIndependent_iff.mp hv₀₁ ![g 0, g 1]
      (by simpa [Fin.sum_univ_two] using hgP)
    have hg0 : g 0 = 0 := hc 0; have hg1 : g 1 = 0 := hc 1
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1, zero_smul, zero_smul, add_zero, zero_add, smul_eq_zero] at hg
      exact hg.resolve_right hx₂
    intro i; fin_cases i <;> assumption
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![v₀, v₁, v₂])
  let b : Module.Basis (Fin 3) 𝕜 Y := spanBasis hli
  have hb (i : Fin 3) : (b i : X) = ![v₀, v₁, v₂] i := spanBasis_coe hli i
  have hAv₀ : A v₀ = a • v₀ := by
    simpa [P, smul_smul, mul_inv_cancel₀ ha] using congrArg (a • ·) hPv₀
  have hAv₁ : A v₁ = a • v₁ := by
    simpa [P, smul_smul, mul_inv_cancel₀ ha] using congrArg (a • ·) hPv₁
  have hAv₂ : A v₂ = 0 := by
    simpa [P, smul_smul, mul_inv_cancel₀ ha] using congrArg (a • ·) hPv₂
  have hcolA : ∀ j : Fin 3, A (b j : X) = ∑ i : Fin 3, (a • matCa (0 : 𝕜)) i j • (b i : X) := by
    rw [matCa_def]; intro j; fin_cases j <;>
      simp [Fin.sum_univ_three, hb, hAv₀, hAv₁, hAv₂]
  have hinvA : ∀ y : Y, A (y : X) ∈ Y := inv_of_col b A _ hcolA
  let f : Fin 3 → StrongDual 𝕜 X := fun i ↦ match i with
    | 0 => (basisExtendDual b 0).comp P
    | 1 => (basisExtendDual b 1).comp P
    | 2 => (basisExtendDual b 2).comp (1 - P)
  have hPb : ∀ j : Fin 3, P (b j : X) = if j = 2 then 0 else (b j : X) := fun j ↦ by
    fin_cases j <;> simp [hb, hPv₀, hPv₁, hPv₂]
  have hf : ∀ i (y : Y), f i (y : X) = b.coord i y :=
    dual_coord_of_basis b fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [f, sub_apply, hPb, basisExtendDual_basis]
  have hMA : LinearMap.toMatrix b b ((restrictOp A hinvA : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) =
      a • matCa (0 : 𝕜) := toMatrix_restrictOp_eq b A hinvA _ hcolA
  let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
  have hinvB : ∀ y : Y, B (y : X) ∈ Y := fun y ↦ Y.add_mem (Y.smul_mem w y.2) (hinvA y)
  have hMB : LinearMap.toMatrix b b ((restrictOp B hinvB : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) =
      w • 1 + a • matCa (0 : 𝕜) := toMatrix_restrictOp_shift_eq b A hinvA _ hcolA w
  by_cases hwa : w + a = 0
  · obtain ⟨hint, hdeg⟩ := liftMat_integral_and_deg_ge b hf matE01E22 minpoly_natDegree_matE01E22.ge
    have hcomplA : ∀ z : complOfDual b f, liftMat b f matE01E22 (A (z : X)) = 0 := fun z ↦ by
      have hfz := dual_eq_zero_of_projOfDual_eq_zero b f ((mem_complOfDual_iff b f z).mp z.2)
      have hP2z := DFunLike.congr_fun hP2 (z : X); simp only [sq, mul_apply_eq_comp] at hP2z
      have hAeq : A (z : X) = a • P (z : X) := by simp [P, smul_smul, mul_inv_cancel₀ ha]
      have hfAz : ∀ i : Fin 3, f i (A (z : X)) = 0 := fun i ↦ by
        rw [hAeq, map_smul]; fin_cases i
        · have h0 : basisExtendDual b 0 (P (P (z : X))) = 0 := by rw [hP2z]; exact hfz 0
          simp only [f, ContinuousLinearMap.comp_apply, h0, smul_zero]
        · have h1 : basisExtendDual b 1 (P (P (z : X))) = 0 := by rw [hP2z]; exact hfz 1
          simp only [f, ContinuousLinearMap.comp_apply, h1, smul_zero]
        · have h2 : basisExtendDual b 2 ((1 - P) (P (z : X))) = 0 := by
            simp only [sub_apply, one_apply_eq_self, hP2z, sub_self, map_zero]
          simp only [f, ContinuousLinearMap.comp_apply, h2, smul_zero]
      have hpAz : projOfDual b f (A (z : X)) = 0 := by
        rw [projOfDual_apply]; simp [hfAz]
      rw [liftMat_apply, hpAz, map_zero]; rfl
    have hcomplB : ∀ z : complOfDual b f, liftMat b f matE01E22 (B (z : X)) = 0 := fun z ↦ by
      simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
        hcomplA z, liftMat_compl, smul_zero, add_zero]
    have hA_mat : (a • matCa (0 : 𝕜)) * matE01E22 * (a • matCa (0 : 𝕜)) = (a ^ 2) • matE01 := by
      rw [matCa_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE01E22, matE01, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hA_nilp := matrixAscent_and_descent_smul_of_sq_zero
      (E := (matE01 : Matrix (Fin 3) (Fin 3) 𝕜)) (pow_ne_zero 2 ha)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE01, sq, Matrix.mul_apply, Fin.sum_univ_three])
      (fun h0 ↦ (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [matE01] using congrFun (congrFun h0 0) 1))
    have hB_mat : (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + a • matCa (0 : 𝕜)) * matE01E22 *
        (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + a • matCa (0 : 𝕜)) = (a ^ 2) • matE22 := by
      have hw_eq : w = -a := eq_neg_of_add_eq_zero_left hwa
      rw [matCa_def, hw_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE01E22, matE22, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hB_idemp := matrixAscent_and_descent_smul_matE22 (pow_ne_zero 2 ha)
    have hadA := ana_ascent_descent_eq b hf A hinvA hMA hcomplA (k := 2) (by decide)
      (hA_mat ▸ hA_nilp.1) (hA_mat ▸ hA_nilp.2)
    have hadB := ana_ascent_descent_eq b hf B hinvB hMB hcomplB (k := 1) (by decide)
      (hB_mat ▸ hB_idemp.1) (hB_mat ▸ hB_idemp.2)
    exact ⟨liftMat b f matE01E22, hint, hdeg, finiteDimensional_range_liftMat b f matE01E22,
      Or.inr ⟨hwa, hadA.1, hadA.2, hadB.1, hadB.2⟩⟩
  · set d : 𝕜 := w * (w + a)⁻¹
    have hd1 : d ≠ 1 := fun h1 ↦ by
      have h2 := congrArg (· * (w + a)) h1; dsimp only [d] at h2
      rw [inv_mul_cancel_right₀ hwa, one_mul] at h2; exact ha (by linear_combination -h2)
    have h0d : (0 : 𝕜) ≠ d := fun h0 ↦ hw ((mul_eq_zero.mp h0.symm).resolve_right (inv_ne_zero hwa))
    obtain ⟨hl1, hl2, hl3, hl4, _, hl6⟩ := lemma_list (K := 𝕜) zero_ne_one hd1 h0d
    obtain ⟨hint, hdeg⟩ := liftMat_integral_and_deg_ge b hf (matTa (0 : 𝕜)) hl6.ge
    have hA_eq : matTa (0 : 𝕜) * (a • matCa (0 : 𝕜)) * matTa (0 : 𝕜) =
        a • (matTa (0 : 𝕜) * matCa (0 : 𝕜) * matTa (0 : 𝕜)) := by
      rw [mul_smul_comm, smul_mul_assoc]
    have hB_mat : w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + a • matCa (0 : 𝕜) = (w + a) • matCb d := by
      simpa [d] using smul_one_add_smul_matCa_eq_smul_matCb (lam₂ := 0) ha hwa
    have hB_eq : matTa (0 : 𝕜) * (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + a • matCa (0 : 𝕜)) *
        matTa (0 : 𝕜) = (w + a) • (matTa (0 : 𝕜) * matCb d * matTa (0 : 𝕜)) := by
      rw [hB_mat, mul_smul_comm, smul_mul_assoc]
    have hadA := nan_ascent_descent_eq b hf A hinvA hMA (k := 3) (by decide)
      (by rw [hA_eq, matrixAscent_smul ha]; exact hl1)
      (by rw [hA_eq, matrixDescent_smul ha]; exact hl2)
    have hadB := nan_ascent_descent_eq b hf B hinvB hMB (k := 2) (by decide)
      (by rw [hB_eq, matrixAscent_smul hwa]; exact hl3)
      (by rw [hB_eq, matrixDescent_smul hwa]; exact hl4)
    exact ⟨liftMat b f (matTa (0 : 𝕜)), hint, hdeg, finiteDimensional_range_liftMat b f _,
      Or.inl ⟨hadA.1, hadA.2, hadB.1, hadB.2⟩⟩

private lemma case_b_eq_zero_a_eq_zero {A : X →L[𝕜] X}
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)))
    (hsq : A ^ 2 = 0) {w : 𝕜} (hw : w ≠ 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      operatorAscent (N * A * N) = 3 ∧ operatorDescent (N * A * N) = 3 ∧
      operatorAscent (N * B * N) ≤ 1 ∧ operatorDescent (N * B * N) ≤ 1 := by
  obtain ⟨y₁, y₃, hy₁, hy₃, hy₁₃⟩ := exists_linearIndependent_pair_mem hA_rk
  rcases hy₁ with ⟨x₀, rfl⟩; rcases hy₃ with ⟨x₂, rfl⟩
  have hA2 : ∀ x : X, A (A x) = 0 := fun x ↦ by
    simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hsq x
  have hli : LinearIndependent 𝕜 ![x₀, A x₀, x₂, A x₂] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hg
    have hgA : g 0 • A x₀ + g 2 • A x₂ = 0 := by
      have h1 := congrArg A hg
      simp only [map_add, map_smul, hA2, smul_zero, add_zero, map_zero] at h1; exact h1
    have hc02 := Fintype.linearIndependent_iff.mp hy₁₃ ![g 0, g 2]
      (by simpa [Fin.sum_univ_two] using hgA)
    have hg0 : g 0 = 0 := hc02 0; have hg2 : g 2 = 0 := hc02 1
    have hc13 := Fintype.linearIndependent_iff.mp hy₁₃ ![g 1, g 3]
      (by simpa [Fin.sum_univ_two, hg0, hg2] using hg)
    have hg1 : g 1 = 0 := hc13 0; have hg3 : g 3 = 0 := hc13 1
    intro i; fin_cases i <;> assumption
  obtain ⟨hl1, hl2, hl3, hl4⟩ := lemma_13_b (K := 𝕜) hw
  obtain ⟨N, hint, hdeg, hfinN, ⟨ha3, hd3⟩, ⟨hb1, hdb1⟩⟩ := exists_nan_of_col_eq
    (PA := fun T ↦ operatorAscent T = 3 ∧ operatorDescent T = 3)
    (PB := fun T ↦ operatorAscent T ≤ 1 ∧ operatorDescent T ≤ 1)
    hli A (matAab (0 : 𝕜) 0) (1 + matNt (0 : 𝕜))
    (fun j ↦ by rw [matAab_def]; fin_cases j <;> simp [Fin.sum_univ_four, hA2])
    w (by rw [hl4]; omega)
    (fun b f hf hinv hMA ↦ nan_ascent_descent_eq b hf A hinv hMA (k := 3) (by norm_num) hl1 hl2)
    (fun b f hf hinv hMB ↦ by
      change IsUnit ((1 + matNt 0) * (w • 1 + matAab 0 0) * (1 + matNt 0)) at hl3
      exact operatorAscent_and_descent_nan_le_one_of_isUnit b hf _ hinv _ (hMB ▸ hl3))
  exact ⟨N, hint, hdeg, hfinN, ha3, hd3, hb1, hdb1⟩

private lemma case_b_ne_zero_dim4 {A : X →L[𝕜] X} {a b : 𝕜}
    (hsq : A ^ 2 = a • A + b • (1 : X →L[𝕜] X)) (hb : b ≠ 0)
    {x y : X} (hli : LinearIndependent 𝕜 ![x, A x, y, A y]) {w : 𝕜} (hw : w ≠ 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      operatorAscent (N * A * N) = 3 ∧ operatorDescent (N * A * N) = 3 ∧
      operatorAscent (N * B * N) = 2 ∧ operatorDescent (N * B * N) = 2 := by
  dsimp only
  have hA2 : ∀ z : X, A (A z) = a • A z + b • z := fun z ↦ by
    simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hsq z
  obtain ⟨t₀, hl1, hl2, hl3, hl4, hl5⟩ := lemma_13_a (K := 𝕜) hw hb
  obtain ⟨N, hint, hdeg, hfinN, ⟨ha3, hd3⟩, ⟨hb2, hdb2⟩⟩ := exists_nan_of_col_eq
    (PA := fun T ↦ operatorAscent T = 3 ∧ operatorDescent T = 3)
    (PB := fun T ↦ operatorAscent T = 2 ∧ operatorDescent T = 2)
    hli A (matAab a b) (matNt t₀)
    (fun j ↦ by rw [matAab_def]; fin_cases j <;> simp [Fin.sum_univ_four, hA2, add_comm])
    w (by rw [hl5]; omega)
    (fun bas f hf hinv hMA ↦ nan_ascent_descent_eq bas hf A hinv hMA (k := 3) (by norm_num) hl1 hl2)
    (fun bas f hf hinv hMB ↦ by
      simpa using nan_ascent_descent_eq bas hf _ hinv hMB (k := 2) (by norm_num) hl3 hl4)
  exact ⟨N, hint, hdeg, hfinN, ha3, hd3, hb2, hdb2⟩

private lemma case_b_ne_zero_dim3_double_ne {A : X →L[𝕜] X}
    {lam₀ w : 𝕜} (hlam₀ : lam₀ ≠ 0) (hw : w ≠ 0) (hwl : w + lam₀ ≠ 0)
    {v₀ v₁ v₂₀ : X} (hv₀_ne : v₀ ≠ 0) (hli_orig : LinearIndependent 𝕜 ![v₀, v₁, v₂₀])
    (hAv₀ : A v₀ = lam₀ • v₀) (hAv₁ : A v₁ = v₀ + lam₀ • v₁) (hAv₂₀ : A v₂₀ = lam₀ • v₂₀)
    (hS2 : (A - lam₀ • (1 : X →L[𝕜] X)) ^ 2 = 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      operatorAscent (A * N * A) = 3 ∧ operatorDescent (A * N * A) = 3 ∧
      operatorAscent (B * N * B) = 2 ∧ operatorDescent (B * N * B) = 2 := by
  dsimp only
  let S : X →L[𝕜] X := A - lam₀ • (1 : X →L[𝕜] X)
  let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
  have hSv₀ : S v₀ = 0 := sub_eq_zero.mpr hAv₀
  have hSv₁ : S v₁ = v₀ := sub_eq_iff_eq_add.mpr hAv₁
  have hSv₂₀ : S v₂₀ = 0 := sub_eq_zero.mpr hAv₂₀
  obtain ⟨g₀, _, hg₀_v₀⟩ := exists_dual_vector 𝕜 v₀ (norm_ne_zero_iff.mpr hv₀_ne)
  let g₁ : StrongDual 𝕜 X := ((‖v₀‖ : 𝕜)⁻¹) • g₀
  have hg₀ : g₁ v₀ = 1 := by
    have hnorm : (‖v₀‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv₀_ne
    simp [g₁, hg₀_v₀, inv_mul_cancel₀ hnorm]
  let f₁ : StrongDual 𝕜 X := g₁.comp S
  let f₀ : StrongDual 𝕜 X := g₁ - g₁ v₁ • f₁
  set v₂ : X := v₂₀ - g₁ v₂₀ • v₀
  have hSv₂ : S v₂ = 0 := by simp [v₂, map_sub, map_smul, hSv₂₀, hSv₀]
  have hli' : LinearIndependent 𝕜 ![v₀, v₁, v₂] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hg
    have hg' : (g 0 - g 2 * g₁ v₂₀) • v₀ + g 1 • v₁ + g 2 • v₂₀ = 0 := by
      calc (g 0 - g 2 * g₁ v₂₀) • v₀ + g 1 • v₁ + g 2 • v₂₀
          = g 0 • v₀ + g 1 • v₁ + g 2 • (v₂₀ - g₁ v₂₀ • v₀) := by
            simp only [sub_smul, smul_sub, smul_smul]; abel
        _ = 0 := hg
    have h012 := Fintype.linearIndependent_iff.mp hli_orig ![g 0 - g 2 * g₁ v₂₀, g 1, g 2]
      (by simpa [Fin.sum_univ_three] using hg')
    intro i; fin_cases i
    · have h0 := h012 0; have h2 : g 2 = 0 := h012 2
      simp only [Matrix.cons_val_zero, h2, zero_mul, sub_zero] at h0; exact h0
    · exact h012 1
    · exact h012 2
  let Y' : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![v₀, v₁, v₂])
  let b : Module.Basis (Fin 3) 𝕜 Y' := spanBasis hli'
  have hb : ∀ i : Fin 3, (b i : X) = ![v₀, v₁, v₂] i := spanBasis_coe hli'
  let f : Fin 3 → StrongDual 𝕜 X := fun i ↦ match i with
    | 0 => f₀
    | 1 => f₁
    | 2 => basisExtendDual b 2
  have hf : ∀ (i : Fin 3) (y : Y'), f i (y : X) = b.coord i y := by
    refine dual_coord_of_basis b fun i j ↦ ?_
    have hg₁v₂ : g₁ v₂ = 0 := by simp [v₂, map_sub, map_smul, hg₀]
    fin_cases i <;> fin_cases j <;> dsimp only [f, f₀, f₁]
    · rw [hb]; simp [hSv₀, hg₀]
    · rw [hb]; simp [hSv₁, hg₀]
    · rw [hb]; simp [hSv₂, hg₁v₂]
    · rw [hb]; simp [hSv₀]
    · rw [hb]; simp [hSv₁, hg₀]
    · rw [hb]; simp [hSv₂]
    · exact basisExtendDual_basis b 2 0
    · exact basisExtendDual_basis b 2 1
    · exact basisExtendDual_basis b 2 2
  have hAv₂ : A v₂ = lam₀ • v₂ := sub_eq_zero.mp hSv₂
  have hcolA : ∀ j : Fin 3, A (b j : X) =
      ∑ i : Fin 3, (lam₀ • matA0 lam₀⁻¹) i j • (b i : X) := by
    rw [matA0_def]; intro j; fin_cases j <;>
      simp [Fin.sum_univ_three, hb, hAv₀, hAv₁, hAv₂, mul_inv_cancel₀ hlam₀]
  have hinvA' : ∀ y : Y', A (y : X) ∈ Y' := inv_of_col b A _ hcolA
  have hMA : LinearMap.toMatrix b b ((restrictOp A hinvA' : Y' →L[𝕜] Y') : Y' →ₗ[𝕜] Y') =
      lam₀ • matA0 lam₀⁻¹ := toMatrix_restrictOp_eq b A hinvA' _ hcolA
  have hinvB' : ∀ y : Y', B (y : X) ∈ Y' := fun y ↦ Y'.add_mem (Y'.smul_mem w y.2) (hinvA' y)
  have hMB : LinearMap.toMatrix b b ((restrictOp B hinvB' : Y' →L[𝕜] Y') : Y' →ₗ[𝕜] Y') =
      w • 1 + lam₀ • matA0 lam₀⁻¹ := toMatrix_restrictOp_shift_eq b A hinvA' _ hcolA w
  generalize hu_def : lam₀⁻¹ = u
  generalize hv_def : (w + lam₀)⁻¹ = v
  rw [hu_def] at hMA hMB
  have hu : u ≠ 0 := hu_def ▸ inv_ne_zero hlam₀
  have huv : u ≠ v := fun heq ↦
    hw (add_right_cancel ((inv_injective (hu_def.trans (heq.trans hv_def.symm))).symm.trans
      (zero_add lam₀).symm))
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := lemma_12 (K := 𝕜) hu huv
  obtain ⟨hint, hdeg⟩ := liftMat_integral_and_deg_ge b hf (matT12 u v) hl5.ge
  have hcompl_S : ∀ z : complOfDual b f,
      liftMat b f (matT12 u v) (S (z : X)) = 0 ∧ liftMat b f (matT12 u v) (z : X) = 0 := by
    intro z; refine ⟨?_, liftMat_compl b f _ z⟩
    have hfz := dual_eq_zero_of_projOfDual_eq_zero b f ((mem_complOfDual_iff b f z).mp z.2)
    have hS2z : S (S (z : X)) = 0 := by
      simpa [S, sq, mul_apply_eq_comp] using DFunLike.congr_fun hS2 (z : X)
    have hf1Sz : f 1 (S (z : X)) = 0 := by
      change g₁ (S (S (z : X))) = 0; rw [hS2z, map_zero]
    have hf0Sz : f 0 (S (z : X)) = 0 := by
      have hf1z : g₁ (S (z : X)) = 0 := hfz 1
      change g₁ (S (z : X)) - g₁ v₁ * g₁ (S (S (z : X))) = 0
      rw [hf1z, hS2z, map_zero, mul_zero, sub_zero]
    have hpSz : projOfDual b f (S (z : X)) = f 2 (S (z : X)) • b 2 := by
      rw [projOfDual_apply, Fin.sum_univ_three]; simp [hf0Sz, hf1Sz]
    have hcol2 : liftMatY b (matT12 u v) (b 2) = 0 := by
      rw [liftMatY_apply_basis, Fin.sum_univ_three, matT12_def]; simp
    rw [liftMat_apply, hpSz, map_smul, hcol2]; simp
  have hcomplA : ∀ z : complOfDual b f, liftMat b f (matT12 u v) (A (z : X)) = 0 := fun z ↦ by
    have hAz : A (z : X) = S (z : X) + lam₀ • (z : X) := by simp [S, sub_add_cancel]
    rw [hAz, map_add, map_smul, (hcompl_S z).1, (hcompl_S z).2, smul_zero, add_zero]
  have hcomplB : ∀ z : complOfDual b f, liftMat b f (matT12 u v) (B (z : X)) = 0 := fun z ↦ by
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      (hcompl_S z).2, smul_zero, zero_add, hcomplA z]
  have hA_eq : (lam₀ • matA0 u) * matT12 u v * (lam₀ • matA0 u) =
      (lam₀ ^ 2) • (matA0 u * matT12 u v * matA0 u) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, sq]
  have hB_mat : w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u =
      (w + lam₀) • matB0 v := by
    have hlu : lam₀ * u = 1 := hu_def ▸ mul_inv_cancel₀ hlam₀
    have hwl_v : (w + lam₀) * v = 1 := hv_def ▸ mul_inv_cancel₀ hwl
    have he01 : lam₀ * u = w * v + lam₀ * v := by rw [hlu, ← add_mul, hwl_v]
    rw [matB0_def, matA0_def, matA0_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, he01] <;>
      ring
  have hB_eq : (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u) * matT12 u v *
      (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u) =
      ((w + lam₀) ^ 2) • (matB0 v * matT12 u v * matB0 v) := by
    rw [hB_mat]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, sq]
  have haA : matrixAscent ((lam₀ • matA0 u) * matT12 u v * (lam₀ • matA0 u)) = 3 := by
    rw [hA_eq]; exact (matrixAscent_smul (pow_ne_zero 2 hlam₀) _).trans hl1
  have hdA : matrixDescent ((lam₀ • matA0 u) * matT12 u v * (lam₀ • matA0 u)) = 3 := by
    rw [hA_eq]; exact (matrixDescent_smul (pow_ne_zero 2 hlam₀) _).trans hl2
  have haB : matrixAscent
      ((w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u) * matT12 u v *
        (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u)) = 2 := by
    rw [hB_eq]; exact (matrixAscent_smul (pow_ne_zero 2 hwl) _).trans hl3
  have hdB : matrixDescent
      ((w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u) * matT12 u v *
        (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 u)) = 2 := by
    rw [hB_eq]; exact (matrixDescent_smul (pow_ne_zero 2 hwl) _).trans hl4
  have hadA := ana_ascent_descent_eq b hf A hinvA' hMA hcomplA (k := 3) (by norm_num) haA hdA
  have hadB := ana_ascent_descent_eq b hf B hinvB' hMB
    hcomplB (k := 2) (by norm_num) haB hdB
  exact ⟨liftMat b f (matT12 u v), hint, hdeg, finiteDimensional_range_liftMat b f _,
    hadA.1, hadA.2, hadB.1, hadB.2⟩

private lemma case_b_ne_zero_dim3_double {A : X →L[𝕜] X}
    {Y : Submodule 𝕜 X} (hY3 : Module.finrank 𝕜 Y = 3)
    (hinvY : ∀ y : Y, A (y : X) ∈ Y)
    (hT_not_scalar : ∀ c : 𝕜, restrictOp A hinvY ≠ c • (1 : Y →L[𝕜] Y))
    {a b : 𝕜} (hsq : A ^ 2 = a • A + b • (1 : X →L[𝕜] X))
    {lam₀ : 𝕜} (hlam₀ : lam₀ ≠ 0) (ha : 2 * lam₀ = a) (hb : lam₀ * lam₀ = -b)
    {w : 𝕜} (hw : w ≠ 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      ((operatorAscent (A * N * A) = 3 ∧ operatorDescent (A * N * A) = 3 ∧
          operatorAscent (B * N * B) = 2 ∧ operatorDescent (B * N * B) = 2) ∨
        (w + lam₀ = 0 ∧ operatorAscent (N * A * N) = 2 ∧ operatorDescent (N * A * N) = 2 ∧
          operatorAscent (N * B * N) = 1 ∧ operatorDescent (N * B * N) = 1)) := by
  dsimp only
  have hfin : FiniteDimensional 𝕜 Y := Module.finite_of_finrank_eq_succ hY3
  set S : X →L[𝕜] X := A - lam₀ • (1 : X →L[𝕜] X)
  have hS2 : S ^ 2 = 0 := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 := DFunLike.congr_fun hsq z
    simp only [S, sq, mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub,
      map_smul, smul_sub, smul_smul, add_apply, zero_apply] at h1 ⊢
    rw [h1]; have ha' : a - lam₀ - lam₀ = 0 := by linear_combination -ha
    have hb' : b + lam₀ * lam₀ = 0 := by linear_combination hb
    calc a • A z + b • z - lam₀ • A z - (lam₀ • A z - (lam₀ * lam₀) • z)
        = (a - lam₀ - lam₀) • A z + (b + lam₀ * lam₀) • z := by module
      _ = 0 := by rw [ha', hb', zero_smul, zero_smul, add_zero]
  set T : Y →L[𝕜] Y := restrictOp A hinvY
  set SY : Y →L[𝕜] Y := T - lam₀ • (1 : Y →L[𝕜] Y)
  have hSY2 : SY ^ 2 = 0 := ContinuousLinearMap.ext fun y ↦ Subtype.ext (by
    have h := DFunLike.congr_fun hS2 (y : X)
    change (T (T y - lam₀ • y) - lam₀ • (T y - lam₀ • y) : X) = 0
    simpa [T, S, sq, mul_apply_eq_comp, restrictOp_apply] using h)
  have hSY_ne : SY ≠ 0 := fun h0 ↦ hT_not_scalar lam₀ (sub_eq_zero.mp h0)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Y, SY u₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hSY_ne (ContinuousLinearMap.ext hall)
  set u₀ : Y := SY u₁
  have hu₀_ker : SY u₀ = 0 := by
    simpa [sq, mul_apply_eq_comp, u₀] using DFunLike.congr_fun hSY2 u₁
  have hle_ker : LinearMap.range (SY : Y →ₗ[𝕜] Y) ≤ LinearMap.ker (SY : Y →ₗ[𝕜] Y) := by
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hSY2 y)
  have hker_ge2 : 2 ≤ Module.finrank 𝕜 (LinearMap.ker (SY : Y →ₗ[𝕜] Y)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (SY : Y →ₗ[𝕜] Y)
    have hle := Submodule.finrank_mono hle_ker; omega
  let L₀ : Submodule 𝕜 Y := Submodule.span 𝕜 {u₀}
  have hL₀_ne : L₀ ≠ LinearMap.ker (SY : Y →ₗ[𝕜] Y) := fun heq ↦ by
    have h1 : Module.finrank 𝕜 L₀ = 1 := finrank_span_singleton hu₁; rw [heq] at h1; omega
  obtain ⟨u₂, hu₂_ker, hu₂_not_L₀⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (LinearMap.mem_ker.mp hu₀_ker))) hL₀_ne)
  set v₀ : X := (u₀ : X); set v₁ : X := (u₁ : X); set v₂₀ : X := (u₂ : X)
  have hv₀_ne : v₀ ≠ 0 := Subtype.coe_ne_coe.mpr hu₁
  have hSv₁ : S v₁ = v₀ := rfl
  have hSv₀ : S v₀ = 0 := congrArg Subtype.val hu₀_ker
  have hSv₂₀ : S v₂₀ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu₂_ker)
  have hli_orig : LinearIndependent 𝕜 ![v₀, v₁, v₂₀] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hg
    have hg1 : g 1 = 0 := by
      have h1 := congrArg S hg
      simp only [map_add, map_smul, hSv₀, hSv₁, hSv₂₀, smul_zero, zero_add, add_zero,
        map_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hv₀_ne
    have hg02 : g 0 • v₀ + g 2 • v₂₀ = 0 := by simpa [hg1] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      refine hu₂_not_L₀ (Submodule.mem_span_singleton.mpr ⟨-(g 2)⁻¹ * g 0, Subtype.ext ?_⟩)
      change (-(g 2)⁻¹ * g 0) • v₀ = v₂₀
      have h3 : g 2 • v₂₀ = -(g 0 • v₀) := eq_neg_of_add_eq_zero_right hg02
      calc (-(g 2)⁻¹ * g 0) • v₀
          = (g 2)⁻¹ • -(g 0 • v₀) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
        _ = v₂₀ := by rw [← h3, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hg0 : g 0 = 0 := by
      rw [hg2, zero_smul, add_zero, smul_eq_zero] at hg02; exact hg02.resolve_right hv₀_ne
    intro i; fin_cases i <;> assumption
  have hAv₀ : A v₀ = lam₀ • v₀ := sub_eq_zero.mp hSv₀
  have hAv₁ : A v₁ = v₀ + lam₀ • v₁ := sub_eq_iff_eq_add.mp hSv₁
  have hAv₂₀ : A v₂₀ = lam₀ • v₂₀ := sub_eq_zero.mp hSv₂₀
  by_cases hwl : w + lam₀ = 0
  · have hA_mat : matE01E12 * (lam₀ • matA0 lam₀⁻¹) * matE01E12 = lam₀ • matE02 := by
      rw [matA0_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE01E12, matE02, Matrix.mul_apply, Fin.sum_univ_three]
    have hA_nilp := matrixAscent_and_descent_smul_of_sq_zero
      (E := (matE02 : Matrix (Fin 3) (Fin 3) 𝕜)) hlam₀
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE02, sq, Matrix.mul_apply, Fin.sum_univ_three])
      (fun h0 ↦ (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [matE02] using congrFun (congrFun h0 0) 2))
    have hB_mat : matE01E12 * (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₀ • matA0 lam₀⁻¹) *
        matE01E12 = 0 := by
      have hw_eq : w = -lam₀ := eq_neg_of_add_eq_zero_left hwl
      rw [matA0_def, hw_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matE01E12, Matrix.mul_apply, Fin.sum_univ_three]
    obtain ⟨N, hint, hdeg, hfinN, ⟨ha2, hd2⟩, ⟨hb1, hdb1⟩⟩ := exists_nan_of_col_eq
      (PA := fun T ↦ operatorAscent T = 2 ∧ operatorDescent T = 2)
      (PB := fun T ↦ operatorAscent T = 1 ∧ operatorDescent T = 1)
      hli_orig A
      (lam₀ • matA0 lam₀⁻¹) matE01E12
      (fun j ↦ by
        rw [matA0_def]; fin_cases j <;>
          simp [Fin.sum_univ_three, hAv₀, hAv₁, hAv₂₀, mul_inv_cancel₀ hlam₀, add_comm])
      w minpoly_natDegree_matE01E12.ge
      (fun b f hf hinv hMA ↦ nan_ascent_descent_eq b hf A hinv hMA (k := 2) (by decide)
        (hA_mat ▸ hA_nilp.1) (hA_mat ▸ hA_nilp.2))
      (fun b f hf hinv hMB ↦ by
        simpa using nan_ascent_descent_eq b hf _ hinv hMB (k := 1) (by decide)
          (by rw [hB_mat, matrixAscent_def, map_zero]; exact Module.End.ascent_zero)
          (by rw [hB_mat, matrixDescent_def, map_zero]; exact Module.End.descent_zero))
    exact ⟨N, hint, hdeg, hfinN, Or.inr ⟨hwl, ha2, hd2, hb1, hdb1⟩⟩
  · obtain ⟨N, hint, hdeg, hfinN, ha3, hd3, hb2, hdb2⟩ :=
      case_b_ne_zero_dim3_double_ne hlam₀ hw hwl hv₀_ne hli_orig hAv₀ hAv₁ hAv₂₀ hS2
    exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨ha3, hd3, hb2, hdb2⟩⟩

private lemma case_b_ne_zero_dim3_distinct_ordered {A : X →L[𝕜] X}
    {Y : Submodule 𝕜 X} (hY3 : Module.finrank 𝕜 Y = 3)
    (hinvY : ∀ y : Y, A (y : X) ∈ Y)
    (hT_not_scalar : ∀ c : 𝕜, restrictOp A hinvY ≠ c • (1 : Y →L[𝕜] Y))
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hne : lam₁ ≠ lam₂)
    (hsplit : (restrictOp A hinvY - lam₁ • (1 : Y →L[𝕜] Y)) *
      (restrictOp A hinvY - lam₂ • (1 : Y →L[𝕜] Y)) = 0)
    (hker1 : 2 ≤ Module.finrank 𝕜
      (LinearMap.ker ((restrictOp A hinvY - lam₁ • (1 : Y →L[𝕜] Y) : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)))
    {w : 𝕜} (hw : w ≠ 0) :
    TechWitness A w fun N _ ↦ w + lam₁ = 0 ∧
      operatorAscent (N * A * N) ≤ 1 ∧ operatorDescent (N * A * N) ≤ 1 ∧
      operatorAscent (N * (w • ContinuousLinearMap.id 𝕜 X + A) * N) = 2 ∧
      operatorDescent (N * (w • ContinuousLinearMap.id 𝕜 X + A) * N) = 2 := by
  dsimp only [TechWitness]
  have hfin : FiniteDimensional 𝕜 Y := Module.finite_of_finrank_eq_succ hY3
  set T : Y →L[𝕜] Y := restrictOp A hinvY
  let K₁ : Submodule 𝕜 Y := LinearMap.ker ((T - lam₁ • (1 : Y →L[𝕜] Y) : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  let K₂ : Submodule 𝕜 Y := LinearMap.ker ((T - lam₂ • (1 : Y →L[𝕜] Y) : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  have hdisj : Disjoint K₁ K₂ := Submodule.disjoint_def.mpr fun y hy₁ hy₂ ↦ by
    have h1 : T y = lam₁ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy₁)
    have h2 : T y = lam₂ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy₂)
    exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
  have hK₂_ne_bot : K₂ ≠ ⊥ := fun hbot ↦
    hT_not_scalar lam₁ (ContinuousLinearMap.ext fun y ↦ by
      have hyK₂ : (T - lam₁ • (1 : Y →L[𝕜] Y)) y ∈ K₂ := by
        rw [LinearMap.mem_ker]
        have h := DFunLike.congr_fun hsplit y
        simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, zero_apply] at h ⊢
        rw [← h]; simp only [map_sub, map_smul, smul_sub, smul_smul]; rw [mul_comm lam₁ lam₂]; abel
      rw [hbot, Submodule.mem_bot] at hyK₂; exact sub_eq_zero.mp hyK₂)
  have hrkK₁ : (1 : Cardinal) < Module.rank 𝕜 K₁ := by
    rw [← Module.finrank_eq_rank]
    have h1 : 1 < Module.finrank 𝕜 K₁ := lt_of_lt_of_le one_lt_two hker1
    exact_mod_cast h1
  obtain ⟨u₀, u₁, hu₀K₁, hu₁K₁, hu₀₁⟩ := exists_linearIndependent_pair_mem hrkK₁
  obtain ⟨u₂, hu₂K₂, hu₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₂_ne_bot
  set v₀ : X := (u₀ : X); set v₁ : X := (u₁ : X); set v₂ : X := (u₂ : X)
  have hv₂_ne : v₂ ≠ 0 := Subtype.coe_ne_coe.mpr hu₂_ne
  have hAv₀ : A v₀ = lam₁ • v₀ := congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hu₀K₁))
  have hAv₁ : A v₁ = lam₁ • v₁ := congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hu₁K₁))
  have hAv₂ : A v₂ = lam₂ • v₂ := congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hu₂K₂))
  have hli : LinearIndependent 𝕜 ![v₀, v₁, v₂] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hg
    let w₁ : Y := g 0 • u₀ + g 1 • u₁
    let w₂ : Y := g 2 • u₂
    have hw_eq : w₁ = -w₂ :=
      Subtype.ext (eq_neg_of_add_eq_zero_left (by simpa [w₁, w₂, add_comm] using hg))
    have hw₂_zero : w₂ = 0 := by
      have hmem : w₂ ∈ K₁ ⊓ K₂ :=
        ⟨by rw [← neg_neg w₂, ← hw_eq]; exact K₁.neg_mem (K₁.add_mem (K₁.smul_mem _ hu₀K₁)
          (K₁.smul_mem _ hu₁K₁)), K₂.smul_mem _ hu₂K₂⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    have hg2 : g 2 = 0 := (smul_eq_zero.mp (congrArg Subtype.val hw₂_zero)).resolve_right hv₂_ne
    have hg01 : g 0 • u₀ + g 1 • u₁ = 0 := Subtype.ext (by simpa [hg2] using hg)
    have hc := Fintype.linearIndependent_iff.mp hu₀₁ ![g 0, g 1]
      (by simpa [Fin.sum_univ_two] using hg01)
    have hg0 : g 0 = 0 := hc 0; have hg1 : g 1 = 0 := hc 1
    intro i; fin_cases i <;> assumption
  set c : 𝕜 := lam₂ * lam₁⁻¹
  have hc1 : c ≠ 1 := fun h1 ↦ by
    have h2 := congrArg (· * lam₁) h1; dsimp only [c] at h2
    rw [inv_mul_cancel_right₀ hlam₁, one_mul] at h2; exact hne h2.symm
  have hc0 : c ≠ 0 := mul_ne_zero hlam₂ (inv_ne_zero hlam₁)
  have hcolA : ∀ j : Fin 3, A (![v₀, v₁, v₂] j) =
      ∑ i : Fin 3, (lam₁ • matCa c) i j • ![v₀, v₁, v₂] i := by
    rw [matCa_def]; intro j; fin_cases j <;>
      simp only [Fin.sum_univ_three, hAv₀, hAv₁, hAv₂,
        Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.smul_apply, Fin.isValue, Matrix.of_apply,
        smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero, zero_add]
    dsimp only [c]; rw [mul_comm lam₂ lam₁⁻¹, ← mul_assoc, mul_inv_cancel₀ hlam₁, one_mul]
  by_cases hwl : w + lam₁ = 0
  · obtain ⟨hl1, _, _, hl4, hl5⟩ := lemma_125 (K := 𝕜)
    have hA_unit : IsUnit ((matT125 : Matrix (Fin 3) (Fin 3) 𝕜) * (lam₁ • matCa c) * matT125) := by
      rw [mul_smul_comm, smul_mul_assoc]
      exact IsUnit.smul (IsUnit.mk0 lam₁ hlam₁).unit (isUnit_matT125_mul_matCa_mul_matT125 hc0)
    have hB_mat : w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₁ • matCa c =
        (lam₁ * (1 - c)) • matB125 := by
      have hw_eq : w = -lam₁ := eq_neg_of_add_eq_zero_left hwl
      rw [matB125_def, matCa_def, hw_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.of_apply, smul_eq_mul]; ring
    have hlam1c : lam₁ * (1 - c) ≠ 0 := mul_ne_zero hlam₁ (sub_ne_zero.mpr hc1.symm)
    have hB_eq : (matT125 : Matrix (Fin 3) (Fin 3) 𝕜) *
        (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₁ • matCa c) * matT125 =
        (lam₁ * (1 - c)) • (matT125 * matB125 * matT125) := by
      rw [hB_mat, mul_smul_comm, smul_mul_assoc]
    obtain ⟨N, hint, hdeg, hfinN, ⟨ha1, hd1⟩, ⟨hb2, hdb2⟩⟩ := exists_nan_of_col_eq
      (PA := fun T ↦ operatorAscent T ≤ 1 ∧ operatorDescent T ≤ 1)
      (PB := fun T ↦ operatorAscent T = 2 ∧ operatorDescent T = 2)
      hli A
      (lam₁ • matCa c) matT125 hcolA w hl1.ge
      (fun b f hf hinv hMA ↦
        operatorAscent_and_descent_nan_le_one_of_isUnit b hf A hinv matT125 (hMA ▸ hA_unit))
      (fun b f hf hinv hMB ↦ by
        simpa using nan_ascent_descent_eq b hf _ hinv hMB (k := 2) (by decide)
          (by rw [hB_eq, matrixAscent_smul hlam1c]; exact hl4)
          (by rw [hB_eq, matrixDescent_smul hlam1c]; exact hl5))
    exact ⟨N, hint, hdeg, hfinN, Or.inr ⟨hwl, ha1, hd1, hb2, hdb2⟩⟩
  · set d : 𝕜 := (w + lam₂) * (w + lam₁)⁻¹
    have hd1 : d ≠ 1 := fun h1 ↦ by
      have h2 := congrArg (· * (w + lam₁)) h1; dsimp only [d] at h2
      rw [inv_mul_cancel_right₀ hwl, one_mul] at h2; exact hne (by linear_combination -h2)
    have hcd : c ≠ d := fun hcd ↦ by
      have h1 := congrArg (fun x : 𝕜 ↦ x * lam₁ * (w + lam₁)) hcd; dsimp only [c, d] at h1
      have hL : lam₂ * lam₁⁻¹ * lam₁ * (w + lam₁) = lam₂ * (w + lam₁) := by
        rw [inv_mul_cancel_right₀ hlam₁]
      have hR : (w + lam₂) * (w + lam₁)⁻¹ * lam₁ * (w + lam₁) = lam₁ * (w + lam₂) := by
        calc (w + lam₂) * (w + lam₁)⁻¹ * lam₁ * (w + lam₁)
            = lam₁ * ((w + lam₂) * (w + lam₁)⁻¹ * (w + lam₁)) := by ring
          _ = lam₁ * (w + lam₂) := by rw [inv_mul_cancel_right₀ hwl]
      rw [hL, hR] at h1
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 :
        w * (lam₁ - lam₂) = 0)).resolve_left hw))
    obtain ⟨hl1, hl2, hl3, hl4, _, hl6⟩ := lemma_list (K := 𝕜) hc1 hd1 hcd
    have hA_eq : matTa c * (lam₁ • matCa c) * matTa c = lam₁ • (matTa c * matCa c * matTa c) := by
      rw [mul_smul_comm, smul_mul_assoc]
    have hB_mat : w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₁ • matCa c = (w + lam₁) • matCb d :=
      smul_one_add_smul_matCa_eq_smul_matCb hlam₁ hwl
    have hB_eq : matTa c * (w • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + lam₁ • matCa c) * matTa c =
        (w + lam₁) • (matTa c * matCb d * matTa c) := by
      rw [hB_mat, mul_smul_comm, smul_mul_assoc]
    obtain ⟨N, hint, hdeg, hfinN, ⟨ha3, hd3⟩, ⟨hb2, hdb2⟩⟩ := exists_nan_of_col_eq
      (PA := fun T ↦ operatorAscent T = 3 ∧ operatorDescent T = 3)
      (PB := fun T ↦ operatorAscent T = 2 ∧ operatorDescent T = 2)
      hli A
      (lam₁ • matCa c) (matTa c) hcolA w hl6.ge
      (fun b f hf hinv hMA ↦ nan_ascent_descent_eq b hf A hinv hMA (k := 3) (by decide)
        (by rw [hA_eq, matrixAscent_smul hlam₁]; exact hl1)
        (by rw [hA_eq, matrixDescent_smul hlam₁]; exact hl2))
      (fun b f hf hinv hMB ↦ by
        simpa using nan_ascent_descent_eq b hf _ hinv hMB (k := 2) (by decide)
          (by rw [hB_eq, matrixAscent_smul hwl]; exact hl3)
          (by rw [hB_eq, matrixDescent_smul hwl]; exact hl4))
    exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨ha3, hd3, hb2, hdb2⟩⟩

private lemma case_b_ne_zero_dim3_distinct {A : X →L[𝕜] X}
    {Y : Submodule 𝕜 X} (hY3 : Module.finrank 𝕜 Y = 3)
    (hinvY : ∀ y : Y, A (y : X) ∈ Y)
    (hT_not_scalar : ∀ c : 𝕜, restrictOp A hinvY ≠ c • (1 : Y →L[𝕜] Y))
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hne : lam₁ ≠ lam₂)
    (hsplit : (restrictOp A hinvY - lam₁ • (1 : Y →L[𝕜] Y)) *
      (restrictOp A hinvY - lam₂ • (1 : Y →L[𝕜] Y)) = 0) :
    ∃ r : 𝕜, ∀ {w : 𝕜}, w ≠ 0 →
      TechWitness A w fun N B ↦ w = r ∧
        operatorAscent (N * A * N) ≤ 1 ∧ operatorDescent (N * A * N) ≤ 1 ∧
        operatorAscent (N * B * N) = 2 ∧ operatorDescent (N * B * N) = 2 := by
  have hfin : FiniteDimensional 𝕜 Y := Module.finite_of_finrank_eq_succ hY3
  set T : Y →L[𝕜] Y := restrictOp A hinvY
  let K₁ : Submodule 𝕜 Y := LinearMap.ker ((T - lam₁ • (1 : Y →L[𝕜] Y) : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  let K₂ : Submodule 𝕜 Y := LinearMap.ker ((T - lam₂ • (1 : Y →L[𝕜] Y) : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  have hsplit' : (T - lam₂ • (1 : Y →L[𝕜] Y)) * (T - lam₁ • (1 : Y →L[𝕜] Y)) = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have h := DFunLike.congr_fun hsplit y
    simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      smul_sub, smul_smul, zero_apply] at h ⊢
    rw [mul_comm lam₂ lam₁] at h
    calc T (T y) - lam₂ • T y - (lam₁ • T y - (lam₁ * lam₂) • y)
        = T (T y) - lam₁ • T y - (lam₂ • T y - (lam₁ * lam₂) • y) := by abel
      _ = 0 := h
  have hcompl : IsCompl K₁ K₂ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun y hy₁ hy₂ ↦ ?_,
      Submodule.codisjoint_iff_exists_add_eq.mpr fun y ↦ ?_⟩
    · have h1 : T y = lam₁ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy₁)
      have h2 : T y = lam₂ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy₂)
      exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_left
        (sub_ne_zero.mpr hne)
    · have hdiff : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdiff' : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨(lam₁ - lam₂)⁻¹ • (T y - lam₂ • y), (lam₂ - lam₁)⁻¹ • (T y - lam₁ • y), ?_, ?_, ?_⟩
      · change (T - lam₁ • (1 : Y →L[𝕜] Y)) ((lam₁ - lam₂)⁻¹ • (T y - lam₂ • y)) = 0
        have h := DFunLike.congr_fun hsplit y
        simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, zero_apply] at h ⊢
        rw [map_smul, smul_comm lam₁, ← smul_sub, h, smul_zero]
      · change (T - lam₂ • (1 : Y →L[𝕜] Y)) ((lam₂ - lam₁)⁻¹ • (T y - lam₁ • y)) = 0
        have h := DFunLike.congr_fun hsplit' y
        simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, zero_apply] at h ⊢
        rw [map_smul, smul_comm lam₂, ← smul_sub, h, smul_zero]
      · simp only [smul_sub, smul_smul]
        have hc1 : (lam₁ - lam₂)⁻¹ + (lam₂ - lam₁)⁻¹ = 0 := by field_simp [hdiff, hdiff']; ring
        have hc2 : -((lam₁ - lam₂)⁻¹ * lam₂) + -((lam₂ - lam₁)⁻¹ * lam₁) = 1 := by
          field_simp [hdiff, hdiff']; ring
        calc (lam₁ - lam₂)⁻¹ • T y - ((lam₁ - lam₂)⁻¹ * lam₂) • y +
              ((lam₂ - lam₁)⁻¹ • T y - ((lam₂ - lam₁)⁻¹ * lam₁) • y)
            = ((lam₁ - lam₂)⁻¹ + (lam₂ - lam₁)⁻¹) • T y +
                (-((lam₁ - lam₂)⁻¹ * lam₂) + -((lam₂ - lam₁)⁻¹ * lam₁)) • y := by module
          _ = y := by rw [hc1, hc2, zero_smul, one_smul, zero_add]
  have hsum_dim : Module.finrank 𝕜 K₁ + Module.finrank 𝕜 K₂ = 3 := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, hY3]
  by_cases hker1 : 2 ≤ Module.finrank 𝕜 K₁
  · refine ⟨-lam₁, fun hw ↦ ?_⟩
    obtain ⟨N, hint, hdeg, hfinN, hsep⟩ := case_b_ne_zero_dim3_distinct_ordered hY3 hinvY
      hT_not_scalar hlam₁ hlam₂ hne hsplit hker1 hw
    exact ⟨N, hint, hdeg, hfinN,
      hsep.imp_right fun ⟨hwl, hrest⟩ ↦ ⟨eq_neg_of_add_eq_zero_left hwl, hrest⟩⟩
  · have hker2 : 2 ≤ Module.finrank 𝕜 K₂ := by omega
    refine ⟨-lam₂, fun hw ↦ ?_⟩
    obtain ⟨N, hint, hdeg, hfinN, hsep⟩ := case_b_ne_zero_dim3_distinct_ordered hY3 hinvY
      hT_not_scalar hlam₂ hlam₁ hne.symm hsplit' hker2 hw
    exact ⟨N, hint, hdeg, hfinN,
      hsep.imp_right fun ⟨hwl, hrest⟩ ↦ ⟨eq_neg_of_add_eq_zero_left hwl, hrest⟩⟩

private lemma lemma_tech_core (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X}
    (hA_int : IsIntegral 𝕜 A) (hA_deg : (minpoly 𝕜 A).natDegree = 2)
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X))) :
    ∃ r : 𝕜, ∀ {w : 𝕜}, w ≠ 0 →
      let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
      ∃ N : X →L[𝕜] X,
        IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
        FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
        ((operatorAscent (N * A * N) ≠ operatorAscent (N * B * N) ∧
            operatorDescent (N * A * N) ≠ operatorDescent (N * B * N)) ∨
          (operatorAscent (A * N * A) ≠ operatorAscent (B * N * B) ∧
            operatorDescent (A * N * A) ≠ operatorDescent (B * N * B))) ∧
        (w ≠ r →
          (operatorAscent (N * A * N) = 3 ∧ operatorDescent (N * A * N) = 3) ∨
          (operatorAscent (A * N * A) = 3 ∧ operatorDescent (A * N * A) = 3)) := by
  obtain ⟨a, b, hsq, hnot_scalar⟩ := exists_sq_eq_add_of_minpoly_natDegree_two hA_int hA_deg
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at hsq
    by_cases ha : a = 0
    · rw [ha, zero_smul] at hsq
      refine ⟨0, fun hw ↦ ?_⟩
      obtain ⟨N, hint, hdeg, hfinN, ha3, hd3, hb1, hdb1⟩ := case_b_eq_zero_a_eq_zero hA_rk hsq hw
      exact ⟨N, hint, hdeg, hfinN,
        Or.inl ⟨fun h ↦ by rw [← h, ha3] at hb1; exact absurd hb1 (by decide),
          fun h ↦ by rw [← h, hd3] at hdb1; exact absurd hdb1 (by decide)⟩,
        fun _ ↦ Or.inl ⟨ha3, hd3⟩⟩
    · refine ⟨-a, fun hw ↦ ?_⟩
      obtain ⟨N, hint, hdeg, hfinN, hsep⟩ := case_b_eq_zero_a_ne_zero hA_rk hnot_scalar ha hsq hw
      rcases hsep with ⟨ha3, hd3, hb2, hdb2⟩ | ⟨hwa, ha2, hd2, hb1, hdb1⟩
      · exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨by rw [ha3, hb2]; decide, by rw [hd3, hdb2]; decide⟩,
          fun _ ↦ Or.inl ⟨ha3, hd3⟩⟩
      · exact ⟨N, hint, hdeg, hfinN, Or.inr ⟨by rw [ha2, hb1]; decide, by rw [hd2, hdb1]; decide⟩,
          fun hne ↦ absurd (eq_neg_of_add_eq_zero_left hwa) hne⟩
  · obtain ⟨x, hx_li⟩ := exists_linearIndependent_self_apply hX hnot_scalar
    by_cases h4 : ∃ y : X, LinearIndependent 𝕜 ![x, A x, y, A y]
    · obtain ⟨y, hli4⟩ := h4
      refine ⟨0, fun hw ↦ ?_⟩
      obtain ⟨N, hint, hdeg, hfinN, ha3, hd3, hb2, hdb2⟩ := case_b_ne_zero_dim4 hsq hb hli4 hw
      exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨by rw [ha3, hb2]; decide, by rw [hd3, hdb2]; decide⟩,
        fun _ ↦ Or.inl ⟨ha3, hd3⟩⟩
    · push Not at h4
      let W₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![x, A x])
      have hfinW₀ : FiniteDimensional 𝕜 W₀ := Module.Finite.of_basis (spanBasis hx_li)
      have hW₀_rk : Module.rank 𝕜 W₀ = 2 := by
        rw [← Module.finrank_eq_rank, finrank_span_eq_card hx_li, Fintype.card_fin]; norm_num
      have hW₀_ne : W₀ ≠ ⊤ := fun htop ↦ by
        have h1 : Module.rank 𝕜 X = 2 := by rw [← rank_top (R := 𝕜) (M := X), ← htop, hW₀_rk]
        rw [h1] at hX; exact not_lt_of_ge hX (by norm_num)
      obtain ⟨y, _, hy_not_W₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hW₀_ne)
      have hli3 : LinearIndependent 𝕜 ![x, A x, y] := by
        refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two] at hg
        have hg2 : g 2 = 0 := by
          by_contra h2; refine hy_not_W₀ ?_
          have hy_eq : y = -(g 2)⁻¹ • (g 0 • x + g 1 • A x) := by
            have h3 : g 2 • y = -(g 0 • x + g 1 • A x) := eq_neg_of_add_eq_zero_right hg
            calc y = (g 2)⁻¹ • (g 2 • y) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
              _ = -(g 2)⁻¹ • (g 0 • x + g 1 • A x) := by rw [h3, smul_neg, neg_smul]
          rw [hy_eq]; exact W₀.smul_mem _ (W₀.add_mem
            (W₀.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (W₀.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
        have hc := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1]
          (by simpa [Fin.sum_univ_two, hg2] using hg)
        have hg0 : g 0 = 0 := hc 0; have hg1 : g 1 = 0 := hc 1
        intro i; fin_cases i <;> assumption
      let Y : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![x, A x, y])
      have hY3 : Module.finrank 𝕜 Y = 3 := by rw [finrank_span_eq_card hli3, Fintype.card_fin]
      have hAy_mem : A y ∈ Y := by
        have hdep4 := h4 y; rw [Fintype.linearIndependent_iff] at hdep4; push Not at hdep4
        obtain ⟨g, hg, i₀, hi₀⟩ := hdep4
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three] at hg
        have hg3 : g 3 ≠ 0 := fun h3 ↦ by
          have hc := Fintype.linearIndependent_iff.mp hli3 (fun i : Fin 3 ↦ g i.castSucc)
            (by simpa [Fin.sum_univ_three, h3] using hg)
          fin_cases i₀ <;> exact hi₀ (by first | exact hc 0 | exact hc 1 | exact hc 2 | exact h3)
        have hAy_eq : A y = -(g 3)⁻¹ • (g 0 • x + g 1 • A x + g 2 • y) := by
          have h5 : g 3 • A y = -(g 0 • x + g 1 • A x + g 2 • y) := eq_neg_of_add_eq_zero_right hg
          calc A y = (g 3)⁻¹ • (g 3 • A y) := by rw [smul_smul, inv_mul_cancel₀ hg3, one_smul]
            _ = -(g 3)⁻¹ • (g 0 • x + g 1 • A x + g 2 • y) := by rw [h5, smul_neg, neg_smul]
        rw [hAy_eq]; exact Y.smul_mem _ (Y.add_mem (Y.add_mem
          (Y.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (Y.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Y.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩)))
      let bY : Module.Basis (Fin 3) 𝕜 Y := spanBasis hli3
      have hbY (i : Fin 3) : (bY i : X) = ![x, A x, y] i := spanBasis_coe hli3 i
      have hinvY : ∀ z : Y, A (z : X) ∈ Y := by
        intro z; rw [← bY.sum_repr z, Submodule.coe_sum, map_sum]
        refine Submodule.sum_mem Y fun j _ ↦ ?_
        rw [Submodule.coe_smul, map_smul]; refine Submodule.smul_mem Y _ ?_
        have hAAx : A (A x) = a • A x + b • x := by
          simpa [sq, mul_apply_eq_comp] using DFunLike.congr_fun hsq x
        fin_cases j
        · rw [hbY ⟨0, by decide⟩]
          exact Submodule.subset_span (Set.mem_range_self (1 : Fin 3))
        · rw [hbY ⟨1, by decide⟩]; change A (A x) ∈ Y; rw [hAAx]
          exact Y.add_mem (Y.smul_mem _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 3))))
            (Y.smul_mem _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 3))))
        · rw [hbY ⟨2, by decide⟩]
          exact hAy_mem
      have hT_not_scalar : ∀ c : 𝕜, restrictOp A hinvY ≠ c • (1 : Y →L[𝕜] Y) := fun c hc ↦ by
        have h0 := congrArg Subtype.val (DFunLike.congr_fun hc (bY 0))
        simp only [restrictOp_apply, smul_apply, one_apply_eq_self, Submodule.coe_smul,
          hbY, Matrix.cons_val_zero] at h0
        have hlin := Fintype.linearIndependent_iff.mp hx_li ![c, -1]
          (by simp [Fin.sum_univ_two, h0])
        exact one_ne_zero (neg_eq_zero.mp (hlin 1))
      have hT_quad : (restrictOp A hinvY) ^ 2 = a • restrictOp A hinvY + b • (1 : Y →L[𝕜] Y) :=
        ContinuousLinearMap.ext fun z ↦ Subtype.ext (by
          simpa [sq, mul_apply_eq_comp, restrictOp_apply] using DFunLike.congr_fun hsq (z : X))
      obtain ⟨lam₁, lam₂, hlam₁, hlam₂, hsum, hprod, hsplit⟩ :=
        quad_splits_in_dim_three hY3 hT_quad hb
      by_cases hl12 : lam₁ = lam₂
      · refine ⟨-lam₁, fun hw ↦ ?_⟩
        have h2l : 2 * lam₁ = a := by rw [← hl12] at hsum; linear_combination hsum
        obtain ⟨N, hint, hdeg, hfinN, hsep⟩ := case_b_ne_zero_dim3_double hY3 hinvY hT_not_scalar
          hsq hlam₁ h2l (by simpa [hl12] using hprod) hw
        rcases hsep with ⟨ha3, hd3, hb2, hdb2⟩ | ⟨hwl, ha2, hd2, hb1, hdb1⟩
        · exact ⟨N, hint, hdeg, hfinN, Or.inr ⟨by rw [ha3, hb2]; decide, by rw [hd3, hdb2]; decide⟩,
            fun _ ↦ Or.inr ⟨ha3, hd3⟩⟩
        · exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨by rw [ha2, hb1]; decide, by rw [hd2, hdb1]; decide⟩,
            fun hne ↦ absurd (eq_neg_of_add_eq_zero_left hwl) hne⟩
      · obtain ⟨r, hdist⟩ := case_b_ne_zero_dim3_distinct hY3 hinvY hT_not_scalar
          hlam₁ hlam₂ hl12 hsplit
        refine ⟨r, fun hw ↦ ?_⟩
        obtain ⟨N, hint, hdeg, hfinN, hsep⟩ := hdist hw
        rcases hsep with ⟨ha3, hd3, hb2, hdb2⟩ | ⟨hwr, ha1, hd1, hb2, hdb2⟩
        · exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨by rw [ha3, hb2]; decide, by rw [hd3, hdb2]; decide⟩,
            fun _ ↦ Or.inl ⟨ha3, hd3⟩⟩
        · exact ⟨N, hint, hdeg, hfinN, Or.inl ⟨fun h ↦ by
              rw [h.trans hb2] at ha1; exact absurd ha1 (by decide),
            fun h ↦ by
              rw [h.trans hdb2] at hd1; exact absurd hd1 (by decide)⟩,
            fun hne ↦ absurd hwr hne⟩

end CaseAnalysis

section PublicTheorems

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Lemma 2.6(i)**: if $A \in \mathcal{B}(\mathcal{X})$ is algebraic of
degree $2$ and of rank greater than $1$ on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, then there exists $N \in \mathcal{B}(\mathcal{X})$ such that
$\alpha(NAN) = \delta(NAN) \notin \{1, 2\}$ or $\alpha(ANA) = \delta(ANA) \notin \{1, 2\}$. -/
theorem lemma_tech_i (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X}
    (hA_int : IsIntegral 𝕜 A) (hA_deg : (minpoly 𝕜 A).natDegree = 2)
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X))) :
    ∃ N : X →L[𝕜] X,
      (operatorAscent (N * A * N) = operatorDescent (N * A * N) ∧
        operatorAscent (N * A * N) ≠ 1 ∧ operatorAscent (N * A * N) ≠ 2) ∨
      (operatorAscent (A * N * A) = operatorDescent (A * N * A) ∧
        operatorAscent (A * N * A) ≠ 1 ∧ operatorAscent (A * N * A) ≠ 2) := by
  obtain ⟨r, hcore⟩ := lemma_tech_core hX hA_int hA_deg hA_rk
  let w : 𝕜 := if r = 1 then 2 else 1
  have hw : w ≠ 0 := by dsimp only [w]; split_ifs <;> norm_num
  have hwr : w ≠ r := by dsimp only [w]; split_ifs with h <;> intro heq <;> simp_all
  obtain ⟨N, _, _, _, _, h3⟩ := hcore hw
  rcases h3 hwr with ⟨ha3, hd3⟩ | ⟨ha3, hd3⟩
  · exact ⟨N, Or.inl ⟨ha3.trans hd3.symm, by rw [ha3]; decide, by rw [ha3]; decide⟩⟩
  · exact ⟨N, Or.inr ⟨ha3.trans hd3.symm, by rw [ha3]; decide, by rw [ha3]; decide⟩⟩

/-- **Lemma 2.6(ii)**: if $A \in \mathcal{B}(\mathcal{X})$ is algebraic of
degree $2$ and of rank greater than $1$ on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, and $B = wI + A$ with $w \ne 0$, then there exists an algebraic
operator $N \in \mathcal{B}(\mathcal{X})$ of degree at least $3$ that separates $A$ and $B$ in
ascent and descent under either $N(\cdot)N$ or $(\cdot)N(\cdot)$. -/
theorem lemma_tech_ii (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X}
    (hA_int : IsIntegral 𝕜 A) (hA_deg : (minpoly 𝕜 A).natDegree = 2)
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)))
    {w : 𝕜} (hw : w ≠ 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      ((operatorAscent (N * A * N) ≠ operatorAscent (N * B * N) ∧
          operatorDescent (N * A * N) ≠ operatorDescent (N * B * N)) ∨
        (operatorAscent (A * N * A) ≠ operatorAscent (B * N * B) ∧
          operatorDescent (A * N * A) ≠ operatorDescent (B * N * B))) := by
  obtain ⟨_, hcore⟩ := lemma_tech_core hX hA_int hA_deg hA_rk
  obtain ⟨N, hint, hdeg, _, hsep, _⟩ := hcore hw
  exact ⟨N, hint, hdeg, hsep⟩

/-- Finite-rank refinement of `lemma_tech_ii`: the separating operator $N$ has finite-dimensional
range. -/
theorem lemma_tech_ii_finiteRank (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X}
    (hA_int : IsIntegral 𝕜 A) (hA_deg : (minpoly 𝕜 A).natDegree = 2)
    (hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)))
    {w : 𝕜} (hw : w ≠ 0) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      ((operatorAscent (N * A * N) ≠ operatorAscent (N * B * N) ∧
          operatorDescent (N * A * N) ≠ operatorDescent (N * B * N)) ∨
        (operatorAscent (A * N * A) ≠ operatorAscent (B * N * B) ∧
          operatorDescent (A * N * A) ≠ operatorDescent (B * N * B))) := by
  obtain ⟨_, hcore⟩ := lemma_tech_core hX hA_int hA_deg hA_rk
  obtain ⟨N, hint, hdeg, hfinN, hsep, _⟩ := hcore hw
  exact ⟨N, hint, hdeg, hfinN, hsep⟩

end PublicTheorems

end Papers.arxiv_2402_19130
