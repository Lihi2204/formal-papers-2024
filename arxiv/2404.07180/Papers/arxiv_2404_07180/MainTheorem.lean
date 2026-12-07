module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.DensityIncrement
public import Papers.arxiv_2404_07180.KelleyMeka1D

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval

/-!
# Main Theorems: Behrend-Shape Bounds for Skew-Corner-Free and Six-Point-Free Sets

This module completes the formalization of Luka Milićević's paper *Good bounds for sets lacking skew
corners* (`arXiv:2404.07180v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`skewCornerFree_zmod_bound`**: iterates `density_increment_sub` from `BohrSet.univBohr N` on
   any nonempty skew-corner-free set `A ⊆ ZMod N × ZMod N`, establishing
   `Real.log N ≤ C_sc * (Real.log (2 * α⁻¹)) ^ (6 * densIncConstNat + 3)` when smallness fails.
2. **`mainthm`** (Theorem 1, `main.tex` lines 185–187): embeds `[1, n] × [1, n]` via a `3 × 3`
   pigeonhole partition into `ZMod (3 * M) × ZMod (3 * M)` with Freiman-2 modular preservation
   (`IsSkewCornerFree.image_of_add_eq_add_on`), deducing
   `(#A : ℝ) ≤ Real.exp (-c * (Real.log n) ^ c) * n ^ 2` for an absolute constant `c > 0`.
3. **`nonbinsys` and `nonbinsys_all`** (Corollary 2, `main.tex` lines 266–273): combines
   `mainthm` with the 1D Kelley–Meka Roth theorem (`roth_kelley_meka_bound`,
   `roth_kelley_meka_bound_all`) via Varnavides supersaturation (`cor2_of_skew_corner_and_roth`,
   `cor2_two_mul_of_skew_corner_and_roth`) for sets lacking
   `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)`.
4. **Joint non-vacuity examples (`skewCornerFree_witness_n3`, `sixPointFree_witness_n4`)**:
   concrete nontrivial domain witnesses certifying consistency of the hypotheses of `mainthm` and
   `nonbinsys`.

## Main declarations

* `Papers.arxiv_2404_07180.skewCornerFree_zmod_bound`
* `Papers.arxiv_2404_07180.mainthm`
* `Papers.arxiv_2404_07180.nonbinsys`
* `Papers.arxiv_2404_07180.nonbinsys_all`

## Source correspondence

* Section 1, Theorem 1 (`main.tex` lines 185–187) and Section 3, proof of Theorem 1
  (`main.tex` lines 448–464): `skewCornerFree_zmod_bound`, `mainthm`.
* Section 1, Corollary 2 (`main.tex` lines 266–273): `nonbinsys`, `nonbinsys_all`.

## Formalization Notes

* See `README.md#formalization-notes` for statement boundary conditions verified during
  formalization (`n ∉ {2, 3}` or prefactor `2` in Corollary 2, `B.radius ≤ 2` in Proposition 11).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Cyclic Group Iteration and `skewCornerFree_zmod_bound` -/

section ZModIteration

private lemma zmod_skewCornerFree_density_le {N : ℕ} (hN2 : 2 ≤ N)
    (A : Finset (ZMod N × ZMod N)) (hA_ne : A.Nonempty)
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N))) :
    let α : ℝ := (#A : ℝ) / ((N : ℝ) ^ 2)
    α ≤ 2 / 3 ∧ 1 < Real.log (2 * α⁻¹) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let col : ZMod N → Finset (ZMod N) := fun x ↦ (A.filter (·.1 = x)).image Prod.snd
  have hcol_card : ∀ x : ZMod N, #(col x) = #(A.filter (·.1 = x)) := fun x ↦
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦
      Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
  have hsum_A : ∑ x : ZMod N, #(col x) = #A := by
    simp_rw [hcol_card]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  let S_ne : Finset (ZMod N) := Finset.univ.filter fun x ↦ (col x).Nonempty
  have hS_ne : S_ne.Nonempty := by
    obtain ⟨p, hpA⟩ := hA_ne
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpA, rfl⟩, rfl⟩⟩⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image S_ne (fun x ↦ #(col x)) hS_ne
  obtain ⟨y₀, hy₀⟩ := (Finset.mem_filter.mp hx₀_mem).2
  let M : ℕ := #(col x₀)
  have hM1 : 1 ≤ M := Finset.card_pos.mpr ⟨y₀, hy₀⟩
  have hcol_le : ∀ x : ZMod N, #(col x) ≤ M := fun x ↦ by
    by_cases hx : x ∈ S_ne
    · exact hx₀_max x hx
    · have hce : col x = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hce]
  let bad : Finset (ZMod N) := ((col x₀).erase y₀).image fun y ↦ x₀ + (y - y₀)
  have hinj : Function.Injective fun y : ZMod N ↦ x₀ + (y - y₀) := fun y₁ y₂ h ↦
    eq_of_sub_eq_zero (by linear_combination h)
  have hbad_card : #bad = M - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hy₀]
  have hdisj : Disjoint bad S_ne := by
    rw [Finset.disjoint_left]
    intro z hz_bad hz_S
    obtain ⟨y, hy_er, rfl⟩ := Finset.mem_image.mp hz_bad
    have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy_er).1
    have hy_col : y ∈ col x₀ := (Finset.mem_erase.mp hy_er).2
    obtain ⟨p₀, hp₀, hp₀_snd⟩ := Finset.mem_image.mp hy₀
    obtain ⟨p₁, hp₁, hp₁_snd⟩ := Finset.mem_image.mp hy_col
    obtain ⟨hp₀A, hp₀_fst⟩ := Finset.mem_filter.mp hp₀
    obtain ⟨hp₁A, hp₁_fst⟩ := Finset.mem_filter.mp hp₁
    have hmem₀ : (x₀, y₀) ∈ A := by
      rw [← hp₀_fst, ← hp₀_snd]; exact hp₀A
    have hmem₁ : (x₀, y₀ + (y - y₀)) ∈ A := by
      have hyeq : y₀ + (y - y₀) = y := by abel
      rw [hyeq, ← hp₁_fst, ← hp₁_snd]; exact hp₁A
    obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hz_S).2
    obtain ⟨p₂, hp₂, hp₂_snd⟩ := Finset.mem_image.mp hy'
    obtain ⟨hp₂A, hp₂_fst⟩ := Finset.mem_filter.mp hp₂
    have hmem₂ : (x₀ + (y - y₀), y') ∈ A := by
      rw [← hp₂_fst, ← hp₂_snd]; exact hp₂A
    have ha0 := isSkewCornerFree_iff.mp hA_free x₀ y₀ y' (y - y₀) hmem₀ hmem₁ hmem₂
    exact hy_ne (sub_eq_zero.mp ha0)
  have hS_ub : #S_ne ≤ N + 1 - M := by
    have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
    rw [ZMod.card, hbad_card] at hle
    omega
  have hA_le_prod : #A ≤ (N + 1 - M) * M := by
    have hsum_S : ∑ x ∈ S_ne, #(col x) = #A := by
      rw [← hsum_A]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
      have hce : col x = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hce]
    have h1 : ∑ x ∈ S_ne, #(col x) ≤ #S_ne * M := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul S_ne (fun x ↦ #(col x)) M
        fun x _ ↦ hcol_le x
    exact hsum_S.symm.trans_le (h1.trans (Nat.mul_le_mul_right M hS_ub))
  have hA_Z : 4 * (#A : ℤ) ≤ ((N : ℤ) + 1) ^ 2 := by
    have hM_le : M ≤ N := (hcol_le x₀).trans (by
      simpa [ZMod.card] using Finset.card_le_univ (col x₀))
    have h1 : (#A : ℤ) ≤ ((N : ℤ) + 1 - (M : ℤ)) * (M : ℤ) := by
      have hle : ((#A : ℕ) : ℤ) ≤ (((N + 1 - M) * M : ℕ) : ℤ) := Nat.cast_le.mpr hA_le_prod
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hle
    nlinarith [sq_nonneg ((N : ℤ) + 1 - 2 * (M : ℤ))]
  have hN_Z : 3 * ((N : ℤ) + 1) ^ 2 ≤ 8 * (N : ℤ) ^ 2 := by
    have hN2Z : (2 : ℤ) ≤ N := by exact_mod_cast hN2
    nlinarith
  have hA_two_thirds : 3 * (#A : ℤ) ≤ 2 * (N : ℤ) ^ 2 := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hα_ub : (#A : ℝ) / ((N : ℝ) ^ 2) ≤ 2 / 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]
    have hR : (3 : ℝ) * (#A : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hA_two_thirds
    linarith
  refine ⟨hα_ub, ?_⟩
  have hα_pos : 0 < (#A : ℝ) / ((N : ℝ) ^ 2) :=
    div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (sq_pos_of_pos hN_pos)
  have h3 : 3 ≤ 2 * ((#A : ℝ) / ((N : ℝ) ^ 2))⁻¹ := by
    rw [inv_eq_one_div, mul_one_div, le_div_iff₀ hα_pos]; linarith
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private noncomputable def scCDelta : ℝ := 1 + (2 : ℝ) ^ 222 * (220 + densIncConst)
private lemma scCDelta_def : scCDelta = 1 + (2 : ℝ) ^ 222 * (220 + densIncConst) := rfl

private noncomputable def scCStep : ℝ := densIncConst * scCDelta ^ densIncConstNat + 2
private lemma scCStep_def : scCStep = densIncConst * scCDelta ^ densIncConstNat + 2 := rfl

private noncomputable def scCD : ℝ := (2 : ℝ) ^ 224 * scCStep
private lemma scCD_def : scCD = (2 : ℝ) ^ 224 * scCStep := rfl

private noncomputable def scCLogD : ℝ := scCD + 3 * (densIncConstNat : ℝ) + 1
private lemma scCLogD_def : scCLogD = scCD + 3 * (densIncConstNat : ℝ) + 1 := rfl

private noncomputable def scCRad : ℝ := (2 : ℝ) ^ 222 * scCStep * (1 + scCLogD)
private lemma scCRad_def : scCRad = (2 : ℝ) ^ 222 * scCStep * (1 + scCLogD) := rfl

private noncomputable def scCMu : ℝ := densIncConst * scCDelta ^ 2 * (1 + scCDelta + scCLogD)
private lemma scCMu_def : scCMu = densIncConst * scCDelta ^ 2 * (1 + scCDelta + scCLogD) := rfl

private noncomputable def scConst : ℝ :=
  max 1 (11 + 2 * scCDelta + scCD * (8 + scCRad + scCMu))
private lemma scConst_def :
    scConst = max 1 (11 + 2 * scCDelta + scCD * (8 + scCRad + scCMu)) := rfl

private lemma one_le_scCDelta : 1 ≤ scCDelta := by
  rw [scCDelta_def]
  have h0 : 0 ≤ (2 : ℝ) ^ 222 * (220 + densIncConst) := by
    have := densIncConst_pos; positivity
  linarith only [h0]

private lemma two_le_scCStep : 2 ≤ scCStep := by
  rw [scCStep_def]
  have h0 : 0 ≤ densIncConst * scCDelta ^ densIncConstNat :=
    mul_nonneg densIncConst_pos.le (pow_nonneg (zero_le_one.trans one_le_scCDelta) _)
  linarith only [h0]

private lemma scCD_pos : 0 < scCD := by
  rw [scCD_def]; exact mul_pos (by positivity) (by linarith only [two_le_scCStep])

private lemma scCLogD_nonneg : 0 ≤ scCLogD := by
  rw [scCLogD_def]; have h := scCD_pos.le; positivity

private lemma scCRad_nonneg : 0 ≤ scCRad := by
  rw [scCRad_def]
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith only [two_le_scCStep]))
    (by linarith only [scCLogD_nonneg])

private lemma scCMu_nonneg : 0 ≤ scCMu := by
  rw [scCMu_def]
  exact mul_nonneg (mul_nonneg densIncConst_pos.le (sq_nonneg _))
    (by linarith only [one_le_scCDelta, scCLogD_nonneg])

private lemma one_le_scConst : 1 ≤ scConst := by
  rw [scConst_def]; exact le_max_left _ _

private lemma sc_log_one_add_inv_ge : (2 : ℝ) ^ (-221 : ℤ) ≤ Real.log (1 + densIncConst⁻¹) := by
  have hc₂_eq : densIncConst⁻¹ = (2 : ℝ) ^ (-220 : ℤ) := by rw [densIncConst_def]; norm_num
  have h1 := Real.log_le_sub_one_of_pos
    (by rw [hc₂_eq]; norm_num : (0 : ℝ) < (1 + densIncConst⁻¹)⁻¹)
  have hc : (2 : ℝ) ^ (-221 : ℤ) ≤ 1 - (1 + densIncConst⁻¹)⁻¹ := by rw [hc₂_eq]; norm_num
  rw [Real.log_inv] at h1
  exact hc.trans (by linarith only [h1])

private lemma sc_Mmax_ub {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL1 : 1 < Real.log (2 * α⁻¹)) :
    ((⌈Real.log (α⁻¹) / Real.log (1 + densIncConst⁻¹)⌉₊ + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 222 * Real.log (2 * α⁻¹) := by
  set L : ℝ := Real.log (2 * α⁻¹)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL1
  have hlog_c2 := sc_log_one_add_inv_ge
  have hlog_c2_pos : 0 < Real.log (1 + densIncConst⁻¹) := lt_of_lt_of_le (by norm_num) hlog_c2
  have hlog_inv : Real.log (α⁻¹) ≤ L :=
    Real.log_le_log (inv_pos.mpr hα0) (by linarith only [inv_pos.mpr hα0])
  have hlog_inv_nn : 0 ≤ Real.log (α⁻¹) := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
  have hdiv : Real.log (α⁻¹) / Real.log (1 + densIncConst⁻¹) ≤ (2 : ℝ) ^ 221 * L :=
    (div_le_iff₀ hlog_c2_pos).mpr (hlog_inv.trans
      ((by norm_num; ring : L = ((2 : ℝ) ^ 221 * L) * (2 : ℝ) ^ (-221 : ℤ)).trans_le
        (mul_le_mul_of_nonneg_left hlog_c2 (by positivity))))
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hlog_inv_nn hlog_c2_pos.le)).le
  have h2 : (2 : ℝ) ≤ 2 * L := by linarith only [hL1]
  have h222 : (2 : ℝ) ^ 221 * L + 2 * L ≤ (2 : ℝ) ^ 222 * L := by
    have hc : (2 : ℝ) ^ 221 + 2 ≤ (2 : ℝ) ^ 222 := by norm_num
    linarith only [mul_le_mul_of_nonneg_right hc hL_pos.le]
  push_cast
  linarith only [hdiv, hceil, h2, h222]

private lemma densIncConstNat_cast : (densIncConstNat : ℝ) = densIncConst := by
  rw [densIncConstNat_def, densIncConst_def, Nat.cast_pow, Nat.cast_ofNat]

private lemma sc_log_delta_ub {α δ_i : ℝ} {i M_max : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ_i0 : 0 < δ_i)
    (hδ_lb : (densIncConst⁻¹ * α ^ densIncConstNat) ^ i ≤ δ_i)
    (hi_le : i ≤ M_max)
    (hM_ub : (M_max : ℝ) ≤ (2 : ℝ) ^ 222 * Real.log (2 * α⁻¹))
    (hL1 : 1 < Real.log (2 * α⁻¹)) :
    Real.log (2 * δ_i⁻¹) ≤ scCDelta * (Real.log (2 * α⁻¹)) ^ 2 := by
  set L : ℝ := Real.log (2 * α⁻¹)
  have hC_pos : 0 < densIncConst := densIncConst_pos
  have hC_ge1 : 1 ≤ densIncConst := one_le_densIncConst
  have hbase_ge1 : 1 ≤ densIncConst * α⁻¹ ^ densIncConstNat :=
    one_le_mul_of_one_le_of_one_le hC_ge1 (one_le_pow₀ ((one_le_inv₀ hα0).mpr hα1))
  have hbase_inv :
      ((densIncConst⁻¹ * α ^ densIncConstNat) ^ i)⁻¹ =
        (densIncConst * α⁻¹ ^ densIncConstNat) ^ i := by
    rw [← inv_pow]
    congr 1
    rw [mul_inv_rev, inv_inv, ← inv_pow, mul_comm]
  have hδ_inv_le : δ_i⁻¹ ≤ (densIncConst * α⁻¹ ^ densIncConstNat) ^ M_max := by
    have hinv_le := (inv_anti₀ (pow_pos (by positivity) i) hδ_lb).trans_eq hbase_inv
    exact hinv_le.trans (pow_le_pow_right₀ hbase_ge1 hi_le)
  have h2δ_le : 2 * δ_i⁻¹ ≤ 2 * (densIncConst * α⁻¹ ^ densIncConstNat) ^ M_max := by
    linarith only [hδ_inv_le]
  have hlog := (Real.log_le_log (by positivity) h2δ_le).trans_eq (by
    rw [Real.log_mul zero_lt_two.ne' (by positivity), Real.log_pow,
      Real.log_mul hC_pos.ne' (pow_ne_zero _ (inv_ne_zero hα0.ne')), Real.log_pow])
  have hlog2_le : Real.log 2 ≤ L :=
    Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hα0).mpr (by linarith only [hα1]))
  have hlogC_le : Real.log densIncConst ≤ 220 * L := by
    rw [densIncConst_def, Real.log_pow]
    push_cast
    linarith only [hlog2_le]
  have hlog_inv : Real.log (α⁻¹) ≤ L :=
    Real.log_le_log (inv_pos.mpr hα0) (by linarith only [inv_pos.mpr hα0])
  have hlog_inv_nn : 0 ≤ Real.log (α⁻¹) := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
  have hprod_M : (M_max : ℝ) * (Real.log densIncConst +
      (densIncConstNat : ℝ) * Real.log (α⁻¹)) ≤
      (2 : ℝ) ^ 222 * (220 + densIncConst) * L ^ 2 := by
    have hsum : Real.log densIncConst + (densIncConstNat : ℝ) * Real.log (α⁻¹) ≤
        (220 + densIncConst) * L := by
      have hm := mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg densIncConstNat)
      rw [densIncConstNat_cast] at hm ⊢
      linarith only [hlogC_le, hm]
    exact (mul_le_mul hM_ub hsum (add_nonneg (Real.log_nonneg hC_ge1)
      (mul_nonneg (Nat.cast_nonneg _) hlog_inv_nn)) (by positivity)).trans_eq (by ring)
  have hL_le_sq : L ≤ L ^ 2 :=
    (one_mul L).symm.trans_le
      ((mul_le_mul_of_nonneg_right hL1.le (zero_le_one.trans hL1.le)).trans_eq (sq L).symm)
  rw [scCDelta_def]
  linarith only [hlog, hlog2_le, hprod_M, hL_le_sq]

private lemma skewCornerFree_zmod_final_log_bound {N : ℕ} [NeZero N]
    {α α_i δ_i rad_B μ₀_i : ℝ} {i M_max D_step D_max rank_B d_i : ℕ}
    (hα0 : 0 < α) (hα_i_le1 : α_i ≤ 1) (hα_le_i : α ≤ α_i)
    (hδ_i0 : 0 < δ_i) (hδ_i_le1 : δ_i ≤ 1)
    (hδ_i_lb : (densIncConst⁻¹ * α ^ densIncConstNat) ^ i ≤ δ_i)
    (hL1 : 1 < Real.log (2 * α⁻¹))
    (hM_def : M_max = ⌈Real.log (α⁻¹) / Real.log (1 + densIncConst⁻¹)⌉₊ + 1)
    (hD_step : D_step = ⌈(densIncConst * scCDelta ^ densIncConstNat) *
      (Real.log (2 * α⁻¹)) ^ (3 * densIncConstNat)⌉₊ + 1)
    (hD_max : D_max = 1 + M_max * D_step)
    (hi_le : i ≤ M_max) (hd_i : d_i = 1 + i * D_step)
    (hrank_le : rank_B ≤ d_i) (hrad_le2 : rad_B ≤ 2)
    (hrad_lb : (Real.exp (-(D_step : ℝ)) / (2 * (D_max : ℝ)) ^ D_step) ^ i ≤ rad_B)
    (hμ₀_eq : μ₀_i = (α_i * δ_i / (2 * (d_i : ℝ))) ^
      (densIncConst * (Real.log (2 * δ_i⁻¹)) ^ 2))
    (hcard_lt : ((rad_B * μ₀_i / (2 * Real.pi)) ^ rank_B) * (N : ℝ) <
      9 * α_i⁻¹ ^ 2 * δ_i⁻¹ ^ 2) :
    Real.log (N : ℝ) ≤ scConst * (Real.log (2 * α⁻¹)) ^ (6 * densIncConstNat + 3) := by
  set L : ℝ := Real.log (2 * α⁻¹)
  have hC_pos : 0 < densIncConst := densIncConst_pos
  have hα_i_pos : 0 < α_i := lt_of_lt_of_le hα0 hα_le_i
  have hα1 : α ≤ 1 := hα_le_i.trans hα_i_le1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL1
  have hCδ_ge1 : 1 ≤ scCDelta := one_le_scCDelta
  have hCstep_ge2 : 2 ≤ scCStep := two_le_scCStep
  have hCD_pos : 0 < scCD := scCD_pos
  have hClogD_nn : 0 ≤ scCLogD := scCLogD_nonneg
  have hCrad_nn : 0 ≤ scCRad := scCRad_nonneg
  have hCmu_nn : 0 ≤ scCMu := scCMu_nonneg
  have hlog_inv : Real.log (α⁻¹) ≤ L :=
    Real.log_le_log (inv_pos.mpr hα0) (by linarith only [inv_pos.mpr hα0])
  have hM_ub : (M_max : ℝ) ≤ (2 : ℝ) ^ 222 * L := by
    rw [hM_def]; exact sc_Mmax_ub hα0 hα1 hL1
  have hlog_δ_ub : Real.log (2 * δ_i⁻¹) ≤ scCDelta * L ^ 2 :=
    sc_log_delta_ub hα0 hα1 hδ_i0 hδ_i_lb hi_le hM_ub hL1
  have hlog_δ_nn : 0 ≤ Real.log (2 * δ_i⁻¹) :=
    Real.log_nonneg ((le_mul_inv_iff₀ hδ_i0).mpr (by linarith only [hδ_i_le1]))
  have hDstep_ub : (D_step : ℝ) ≤ scCStep * L ^ (3 * densIncConstNat) := by
    have hLpow : 1 ≤ L ^ (3 * densIncConstNat) := one_le_pow₀ hL1.le
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hC_pos.le
      (pow_nonneg (zero_le_one.trans hCδ_ge1) densIncConstNat))
      (pow_nonneg hL_pos.le (3 * densIncConstNat)))).le
    have h2L : 2 ≤ 2 * L ^ (3 * densIncConstNat) := by linarith only [hLpow]
    rw [hD_step]; push_cast
    calc (⌈densIncConst * scCDelta ^ densIncConstNat * L ^ (3 * densIncConstNat)⌉₊ : ℝ) + 1
        ≤ densIncConst * scCDelta ^ densIncConstNat * L ^ (3 * densIncConstNat) + 2 := by
          linarith only [hceil]
      _ ≤ densIncConst * scCDelta ^ densIncConstNat * L ^ (3 * densIncConstNat) +
            2 * L ^ (3 * densIncConstNat) := by linarith only [h2L]
      _ = scCStep * L ^ (3 * densIncConstNat) := by rw [scCStep_def]; ring
  have hDmax_pos : 1 ≤ D_max := by rw [hD_max]; omega
  have hDmax1 : (1 : ℝ) ≤ D_max := Nat.one_le_cast.mpr hDmax_pos
  have hDmax_ub : 2 * (D_max : ℝ) ≤ scCD * L ^ (3 * densIncConstNat + 1) := by
    have hprod : (M_max : ℝ) * (D_step : ℝ) ≤
        (2 : ℝ) ^ 222 * scCStep * L ^ (3 * densIncConstNat + 1) :=
      (mul_le_mul hM_ub hDstep_ub (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [pow_succ']; ring)
    have hLpow : 1 ≤ L ^ (3 * densIncConstNat + 1) := one_le_pow₀ hL1.le
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ 223 * scCStep * L ^ (3 * densIncConstNat + 1) := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ 223 * scCStep := by linarith only [hCstep_ge2]
      exact h1.trans (le_mul_of_one_le_right (by positivity) hLpow)
    rw [hD_max]; push_cast
    calc 2 * (1 + (M_max : ℝ) * (D_step : ℝ))
        = 2 + 2 * ((M_max : ℝ) * (D_step : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 223 * scCStep * L ^ (3 * densIncConstNat + 1) +
            2 * ((2 : ℝ) ^ 222 * scCStep * L ^ (3 * densIncConstNat + 1)) := by
          linarith only [h2_le, hprod]
      _ = scCD * L ^ (3 * densIncConstNat + 1) := by
          rw [scCD_def, show (2 : ℝ) ^ 224 = (2 : ℝ) ^ 223 + 2 * (2 : ℝ) ^ 222 by norm_num]
          ring
  have hlogD_ub : Real.log (2 * (D_max : ℝ)) ≤ scCLogD * L := by
    have h1 := Real.log_le_log (by positivity) hDmax_ub
    rw [Real.log_mul hCD_pos.ne' (pow_ne_zero (3 * densIncConstNat + 1) hL_pos.ne'),
      Real.log_pow] at h1
    have hlog_CD : Real.log scCD ≤ scCD := (Real.log_le_sub_one_of_pos hCD_pos).trans
      (by linarith only [hCD_pos])
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans
      (by linarith only [hL_pos])
    have hmul := mul_le_mul_of_nonneg_left hlog_L
      (by positivity : (0 : ℝ) ≤ 3 * (densIncConstNat : ℝ) + 1)
    have hCD_L : scCD ≤ scCD * L := le_mul_of_one_le_right hCD_pos.le hL1.le
    push_cast at h1
    rw [scCLogD_def]
    calc Real.log (2 * (D_max : ℝ))
        ≤ Real.log scCD + (3 * (densIncConstNat : ℝ) + 1) * Real.log L := by linarith only [h1]
      _ ≤ scCD + (3 * (densIncConstNat : ℝ) + 1) * L := by linarith only [hlog_CD, hmul]
      _ ≤ scCD * L + (3 * (densIncConstNat : ℝ) + 1) * L := by linarith only [hCD_L]
      _ = (scCD + 3 * (densIncConstNat : ℝ) + 1) * L := by ring
  have hd_i1 : 1 ≤ d_i := by rw [hd_i]; omega
  have hd_i_le : d_i ≤ D_max := by
    rw [hd_i, hD_max]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) 1
  have hrank_D : rank_B ≤ D_max := hrank_le.trans hd_i_le
  have hrad_pos : 0 < rad_B := lt_of_lt_of_le (by positivity) hrad_lb
  have hμ₀_pos : 0 < μ₀_i := by rw [hμ₀_eq]; positivity
  have hμ₀_le1 : μ₀_i ≤ 1 := by
    rw [hμ₀_eq]
    exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by
      have hm : α_i * δ_i ≤ 1 := (mul_le_of_le_one_left hδ_i0.le hα_i_le1).trans hδ_i_le1
      have hd1 : (1 : ℝ) ≤ d_i := Nat.one_le_cast.mpr hd_i1
      linarith only [hm, hd1])) (mul_nonneg hC_pos.le (sq_nonneg _))
  have h8_le : rad_B * μ₀_i / 8 ≤ rad_B * μ₀_i / (2 * Real.pi) :=
    div_le_div_of_nonneg_left (by positivity) Real.two_pi_pos (by linarith only [Real.pi_lt_d2])
  have h8_le1 : rad_B * μ₀_i / 8 ≤ 1 :=
    (div_le_one (by norm_num)).mpr
      (((mul_le_of_le_one_right hrad_pos.le hμ₀_le1).trans hrad_le2).trans (by norm_num))
  have hN_bound : (N : ℝ) ≤ 9 * α⁻¹ ^ 2 * δ_i⁻¹ ^ 2 * (8 / (rad_B * μ₀_i)) ^ D_max := by
    have hpow_le : (rad_B * μ₀_i / 8) ^ D_max ≤ (rad_B * μ₀_i / (2 * Real.pi)) ^ rank_B :=
      (pow_le_pow_of_le_one (by positivity) h8_le1 hrank_D).trans
        (pow_le_pow_left₀ (by positivity) h8_le rank_B)
    have hN1 : (rad_B * μ₀_i / 8) ^ D_max * (N : ℝ) ≤ 9 * α⁻¹ ^ 2 * δ_i⁻¹ ^ 2 := by
      have hα_inv : α_i⁻¹ ≤ α⁻¹ := inv_anti₀ hα0 hα_le_i
      have hmul := (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg N)).trans hcard_lt.le
      exact hmul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hα_inv 2) (by norm_num)) (by positivity))
    have hinv_eq : (8 / (rad_B * μ₀_i)) ^ D_max = ((rad_B * μ₀_i / 8) ^ D_max)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith only [hN1, mul_comm (N : ℝ) ((rad_B * μ₀_i / 8) ^ D_max)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlogN := Real.log_le_log hN_pos hN_bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div (by norm_num) (by positivity), Real.log_mul hrad_pos.ne' hμ₀_pos.ne'] at hlogN
  have hrad_log : -Real.log rad_B ≤ scCRad * L ^ (3 * densIncConstNat + 2) := by
    have h1 := Real.log_le_log (by positivity) hrad_lb
    rw [Real.log_pow, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at h1
    have hneg : -Real.log rad_B ≤
        (i : ℝ) * ((D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ))) := by
      linarith only [h1]
    have hi_real : (i : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr hi_le
    have hsub : (D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ)) ≤
        scCStep * L ^ (3 * densIncConstNat) * ((1 + scCLogD) * L) := by
      have hS_nn : 0 ≤ scCStep * L ^ (3 * densIncConstNat) :=
        mul_nonneg (by linarith only [hCstep_ge2]) (pow_nonneg hL_pos.le _)
      have h1_le_L : 1 + scCLogD * L ≤ (1 + scCLogD) * L := by
        nlinarith only [hL1, hClogD_nn]
      calc (D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ))
          = (D_step : ℝ) * (1 + Real.log (2 * (D_max : ℝ))) := by ring
        _ ≤ (scCStep * L ^ (3 * densIncConstNat)) * (1 + scCLogD * L) :=
            mul_le_mul hDstep_ub (by linarith only [hlogD_ub])
              (add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hDmax1]))) hS_nn
        _ ≤ (scCStep * L ^ (3 * densIncConstNat)) * ((1 + scCLogD) * L) :=
            mul_le_mul_of_nonneg_left h1_le_L hS_nn
    have hprod := mul_le_mul (hi_real.trans hM_ub) hsub
      (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hDmax1]))))
      (mul_nonneg (by norm_num) hL_pos.le)
    exact hneg.trans (hprod.trans_eq (by
      rw [scCRad_def, show 3 * densIncConstNat + 2 = 3 * densIncConstNat + 1 + 1 by omega,
        pow_add, pow_one]
      ring))
  have hμ₀_log : -Real.log μ₀_i ≤ scCMu * L ^ 6 := by
    have hb_le : α * δ_i / (2 * (D_max : ℝ)) ≤ α_i * δ_i / (2 * (d_i : ℝ)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hα_le_i hδ_i0.le) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_i_le) zero_le_two)
    have h1 := Real.log_le_log (by positivity)
      ((Real.rpow_le_rpow (by positivity) hb_le
        (mul_nonneg hC_pos.le (sq_nonneg _))).trans_eq hμ₀_eq.symm)
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul hα0.ne' hδ_i0.ne'] at h1
    have hδ_inv_log : Real.log (δ_i⁻¹) ≤ scCDelta * L ^ 2 :=
      (Real.log_le_log (inv_pos.mpr hδ_i0) (by linarith only [inv_pos.mpr hδ_i0])).trans
        hlog_δ_ub
    have hLsq : L ≤ L ^ 2 :=
      (one_mul L).symm.trans_le
        ((mul_le_mul_of_nonneg_right hL1.le hL_pos.le).trans_eq (sq L).symm)
    have hsum_log : Real.log (α⁻¹) + Real.log (δ_i⁻¹) + Real.log (2 * (D_max : ℝ)) ≤
        (1 + scCDelta + scCLogD) * L ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hLsq hClogD_nn
      have hm2 := mul_le_mul_of_nonneg_left hLsq zero_le_one
      nlinarith only [hlog_inv, hδ_inv_log, hlogD_ub, hm1, hm2]
    have hneg : -Real.log μ₀_i ≤ (densIncConst * (Real.log (2 * δ_i⁻¹)) ^ 2) *
        (Real.log (α⁻¹) + Real.log (δ_i⁻¹) + Real.log (2 * (D_max : ℝ))) := by
      rw [Real.log_inv, Real.log_inv] at hsum_log ⊢
      linarith only [h1]
    have hexp_ub : densIncConst * (Real.log (2 * δ_i⁻¹)) ^ 2 ≤
        densIncConst * scCDelta ^ 2 * L ^ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_δ_nn hlog_δ_ub 2) hC_pos.le).trans_eq
        (by ring)
    have hsum_nn : 0 ≤ Real.log (α⁻¹) + Real.log (δ_i⁻¹) + Real.log (2 * (D_max : ℝ)) := by
      have h1a := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
      have h1b := Real.log_nonneg ((one_le_inv₀ hδ_i0).mpr hδ_i_le1)
      have h1c := Real.log_nonneg (by linarith only [hDmax1] : (1 : ℝ) ≤ 2 * (D_max : ℝ))
      linarith only [h1a, h1b, h1c]
    exact hneg.trans ((mul_le_mul hexp_ub hsum_log hsum_nn
      (mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg _)) (pow_nonneg hL_pos.le 4))).trans_eq
      (by rw [scCMu_def]; ring))
  have hlog9 : Real.log 9 ≤ 9 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog8 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hL_pow : ∀ k ≤ 6 * densIncConstNat + 3, L ^ k ≤ L ^ (6 * densIncConstNat + 3) :=
    fun k hk ↦ pow_le_pow_right₀ hL1.le hk
  have hterm1 : Real.log 9 + 2 * Real.log (α⁻¹) + 2 * Real.log (δ_i⁻¹) ≤
      (11 + 2 * scCDelta) * L ^ (6 * densIncConstNat + 3) := by
    have h1 : 1 ≤ L ^ (6 * densIncConstNat + 3) := one_le_pow₀ hL1.le
    have hL1p : L ≤ L ^ (6 * densIncConstNat + 3) :=
      (pow_one L).symm.trans_le (hL_pow 1 (by omega))
    have hL2p : L ^ 2 ≤ L ^ (6 * densIncConstNat + 3) := hL_pow 2 (by omega)
    have hδ_inv_log : Real.log (δ_i⁻¹) ≤ scCDelta * L ^ 2 :=
      (Real.log_le_log (inv_pos.mpr hδ_i0) (by linarith only [inv_pos.mpr hδ_i0])).trans
        hlog_δ_ub
    have hm := mul_le_mul_of_nonneg_left hL2p (by linarith only [hCδ_ge1] : 0 ≤ 2 * scCDelta)
    nlinarith only [hlog9, h1, hlog_inv, hL1p, hδ_inv_log, hm]
  have hterm2 : (D_max : ℝ) * (Real.log 8 - (Real.log rad_B + Real.log μ₀_i)) ≤
      scCD * (8 + scCRad + scCMu) * L ^ (6 * densIncConstNat + 3) := by
    have hD_le : (D_max : ℝ) ≤ scCD * L ^ (3 * densIncConstNat + 1) := by
      linarith only [hDmax_ub, hDmax1]
    have hbr_nn : 0 ≤ Real.log 8 - (Real.log rad_B + Real.log μ₀_i) := by
      have hrad_le_two : Real.log rad_B ≤ Real.log 2 := Real.log_le_log hrad_pos hrad_le2
      have hμ₀_le_zero : Real.log μ₀_i ≤ 0 := Real.log_nonpos hμ₀_pos.le hμ₀_le1
      have hr28 : Real.log 2 ≤ Real.log 8 := Real.log_le_log zero_lt_two (by norm_num)
      linarith only [hrad_le_two, hμ₀_le_zero, hr28]
    have h6_le : 6 ≤ 3 * densIncConstNat + 2 := by
      have hCN2 : 2 ≤ densIncConstNat := by rw [densIncConstNat_def]; omega
      omega
    have hbr : Real.log 8 - (Real.log rad_B + Real.log μ₀_i) ≤
        (8 + scCRad + scCMu) * L ^ (3 * densIncConstNat + 2) := by
      have h1 : (1 : ℝ) ≤ L ^ (3 * densIncConstNat + 2) := one_le_pow₀ hL1.le
      have h2 : L ^ 6 ≤ L ^ (3 * densIncConstNat + 2) := pow_le_pow_right₀ hL1.le h6_le
      have h8 : Real.log 8 ≤ 8 * L ^ (3 * densIncConstNat + 2) := by linarith only [hlog8, h1]
      have hmu2 : -Real.log μ₀_i ≤ scCMu * L ^ (3 * densIncConstNat + 2) :=
        hμ₀_log.trans (mul_le_mul_of_nonneg_left h2 hCmu_nn)
      linarith only [h8, hrad_log, hmu2]
    have hmul := mul_le_mul hD_le hbr hbr_nn
      (mul_nonneg hCD_pos.le (pow_nonneg hL_pos.le (3 * densIncConstNat + 1)))
    exact hmul.trans_eq (by
      rw [mul_assoc, mul_left_comm (L ^ (3 * densIncConstNat + 1)), ← pow_add,
        show (3 * densIncConstNat + 1) + (3 * densIncConstNat + 2) =
          6 * densIncConstNat + 3 by omega]
      ring)
  have hCsc_ge : 11 + 2 * scCDelta + scCD * (8 + scCRad + scCMu) ≤ scConst := by
    rw [scConst_def]; exact le_max_right _ _
  calc Real.log (N : ℝ)
      ≤ Real.log 9 + 2 * Real.log (α⁻¹) + 2 * Real.log (δ_i⁻¹) +
          (D_max : ℝ) * (Real.log 8 - (Real.log rad_B + Real.log μ₀_i)) := by
        linarith only [hlogN]
    _ ≤ (11 + 2 * scCDelta + scCD * (8 + scCRad + scCMu)) * L ^ (6 * densIncConstNat + 3) := by
        linarith only [hterm1, hterm2]
    _ ≤ scConst * L ^ (6 * densIncConstNat + 3) :=
        mul_le_mul_of_nonneg_right hCsc_ge (pow_nonneg hL_pos.le (6 * densIncConstNat + 3))

/-- **Skew-corner-free density bound in `ZMod N`**: iterates `density_increment_sub` from
`BohrSet.univBohr N` until the Bohr-dilate smallness condition fails, proving
`Real.log N ≤ C_sc * (Real.log (2 * α⁻¹)) ^ (6 * densIncConstNat + 3)`. -/
theorem skewCornerFree_zmod_bound :
    ∃ C_sc : ℝ, 1 ≤ C_sc ∧
      ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N × ZMod N)),
        A.Nonempty → IsSkewCornerFree (A : Set (ZMod N × ZMod N)) →
        let α : ℝ := (#A : ℝ) / ((N : ℝ) ^ 2)
        Real.log (N : ℝ) ≤ C_sc * (Real.log (2 * α⁻¹)) ^ (6 * densIncConstNat + 3) := by
  classical
  refine ⟨scConst, one_le_scConst, fun N _ A hA_ne hA_free ↦ ?_⟩
  dsimp only
  set α : ℝ := (#A : ℝ) / ((N : ℝ) ^ 2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (sq_pos_of_pos hN_pos)
  have hα1 : α ≤ 1 := (div_le_one (sq_pos_of_pos hN_pos)).mpr (by
    have hc : #A ≤ N ^ 2 := (Finset.card_le_univ A).trans_eq (by
      rw [Fintype.card_prod, ZMod.card, sq])
    exact_mod_cast hc)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos N)) with hN1 | hN_gt1
  · subst hN1
    rw [Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log (2 * α⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1 |>.trans (by linarith only [inv_pos.mpr hα0]))
    exact mul_nonneg (zero_le_one.trans one_le_scConst) (pow_nonneg hlog_nn _)
  have hN2 : 2 ≤ N := hN_gt1
  obtain ⟨_, hL1⟩ := zmod_skewCornerFree_density_le hN2 A hA_ne hA_free
  set L : ℝ := Real.log (2 * α⁻¹)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL1
  obtain ⟨M_max, hM_def⟩ : ∃ m : ℕ,
      m = ⌈Real.log (α⁻¹) / Real.log (1 + densIncConst⁻¹)⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨D_step, hD_step⟩ : ∃ m : ℕ,
      m = ⌈(densIncConst * scCDelta ^ densIncConstNat) * L ^ (3 * densIncConstNat)⌉₊ + 1 :=
    ⟨_, rfl⟩
  obtain ⟨D_max, hD_max⟩ : ∃ m : ℕ, m = 1 + M_max * D_step := ⟨_, rfl⟩
  obtain ⟨ρ_step, hρ_step⟩ : ∃ x : ℝ,
      x = Real.exp (-(D_step : ℝ)) / (2 * (D_max : ℝ)) ^ D_step := ⟨_, rfl⟩
  let A_tr : Finset (ZMod N) → Finset (ZMod N) → ZMod N → ZMod N → Finset (ZMod N × ZMod N) :=
    fun X_i B_car x_i y_i ↦ (A.image (fun p ↦ (p.1 - x_i, p.2 - y_i))) ∩ (X_i ×ˢ B_car)
  let Good : ℕ → Prop := fun i ↦ ∃ (B_i : BohrSet N) (X_i : Finset (ZMod N)) (x_i y_i : ZMod N),
    B_i.IsRegular ∧ B_i.rank ≤ 1 + i * D_step ∧ B_i.radius ≤ 2 ∧
    ρ_step ^ i ≤ B_i.radius ∧ X_i ⊆ B_i.carrier ∧ X_i.Nonempty ∧
    (densIncConst⁻¹ * α ^ densIncConstNat) ^ i ≤ (#X_i : ℝ) / (#B_i.carrier : ℝ) ∧
    (1 + densIncConst⁻¹) ^ i * α * (#X_i : ℝ) * (#B_i.carrier : ℝ) ≤
      (#(A_tr X_i B_i.carrier x_i y_i) : ℝ)
  have hC_pos : 0 < densIncConst := densIncConst_pos
  have hlog_c2_pos : 0 < Real.log (1 + densIncConst⁻¹) :=
    Real.log_pos (by linarith only [inv_pos.mpr hC_pos])
  have hi_lt_M : ∀ i : ℕ, Good i → i < M_max := by
    rintro i ⟨B_i, X_i, x_i, y_i, _, _, _, _, _, hX_ne, _, hinc⟩
    have hX_pos : (0 : ℝ) < #X_i := Nat.cast_pos.mpr hX_ne.card_pos
    have hB_pos : (0 : ℝ) < #B_i.carrier := Nat.cast_pos.mpr B_i.card_carrier_pos
    have hle1 : (1 + densIncConst⁻¹) ^ i * α ≤ 1 := by
      have hc : (#(A_tr X_i B_i.carrier x_i y_i) : ℝ) ≤ (#X_i : ℝ) * (#B_i.carrier : ℝ) := by
        have h1 : #(A_tr X_i B_i.carrier x_i y_i) ≤ #(X_i ×ˢ B_i.carrier) :=
          Finset.card_le_card Finset.inter_subset_right
        rw [Finset.card_product] at h1; exact_mod_cast h1
      exact le_of_mul_le_mul_right ((by linarith only [hinc] :
        ((1 + densIncConst⁻¹) ^ i * α) * ((#X_i : ℝ) * (#B_i.carrier : ℝ)) ≤ _).trans hc
        |>.trans_eq (one_mul _).symm) (mul_pos hX_pos hB_pos)
    have hpow : (1 + densIncConst⁻¹) ^ i ≤ α⁻¹ := by
      rw [inv_eq_one_div α, le_div_iff₀ hα0]; linarith only [hle1]
    have hlog_le := Real.log_le_log (pow_pos (by linarith only [inv_pos.mpr hC_pos]) i) hpow
    rw [Real.log_pow] at hlog_le
    have hi_ceil : i ≤ ⌈Real.log (α⁻¹) / Real.log (1 + densIncConst⁻¹)⌉₊ :=
      Nat.cast_le.mp (((le_div_iff₀ hlog_c2_pos).mpr hlog_le).trans (Nat.le_ceil _))
    rw [hM_def]; omega
  have h0_good : Good 0 := by
    refine ⟨BohrSet.univBohr N, Finset.univ, 0, 0, BohrSet.isRegular_univBohr N, by simp,
      by norm_num, by norm_num, by simp, Finset.univ_nonempty, ?_, ?_⟩
    · rw [pow_zero, BohrSet.carrier_univBohr, div_self (Nat.cast_pos.mpr
        (Finset.univ_nonempty (α := ZMod N)).card_pos).ne']
    · have hA0 : A_tr Finset.univ (BohrSet.univBohr N).carrier 0 0 = A := by
        dsimp only [A_tr]; rw [BohrSet.carrier_univBohr, Finset.univ_product_univ]
        ext p; simp
      rw [hA0, pow_zero, one_mul, BohrSet.carrier_univBohr, Finset.card_univ, ZMod.card,
        mul_assoc, ← sq, show α * (N : ℝ) ^ 2 = (#A : ℝ) from
          div_mul_cancel₀ _ (sq_pos_of_pos hN_pos).ne']
  let I : Finset ℕ := (Finset.range (M_max + 1)).filter Good
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_good⟩⟩
  obtain ⟨i, hi_I, hi_max⟩ : ∃ i ∈ I, ∀ j ∈ I, j ≤ i :=
    ⟨I.max' hI_ne, Finset.max'_mem I hI_ne, fun j hj ↦ Finset.le_max' I j hj⟩
  obtain ⟨_, B_i, X_i, x_i, y_i, hB_reg, hB_rank, hB_rad, hB_rad_lb, hX_sub, hX_ne_i,
      hδ_lb_i, hinc_i⟩ := Finset.mem_filter.mp hi_I
  have hi_lt : i < M_max := hi_lt_M i ⟨B_i, X_i, x_i, y_i, hB_reg, hB_rank, hB_rad, hB_rad_lb,
    hX_sub, hX_ne_i, hδ_lb_i, hinc_i⟩
  obtain ⟨d_i, hd_i_eq⟩ : ∃ n : ℕ, n = 1 + i * D_step := ⟨_, rfl⟩
  let A_i := A_tr X_i B_i.carrier x_i y_i
  obtain ⟨δ_i, hδ_i_eq⟩ : ∃ x : ℝ, x = (#X_i : ℝ) / (#B_i.carrier : ℝ) := ⟨_, rfl⟩
  obtain ⟨α_i, hα_i_eq⟩ : ∃ x : ℝ, x = (#A_i : ℝ) / ((#X_i : ℝ) * (#B_i.carrier : ℝ)) := ⟨_, rfl⟩
  obtain ⟨μ₀_i, hμ₀_eq⟩ : ∃ x : ℝ,
      x = (α_i * δ_i / (2 * (d_i : ℝ))) ^ (densIncConst * (Real.log (2 * δ_i⁻¹)) ^ 2) :=
    ⟨_, rfl⟩
  have hB_i_pos : (0 : ℝ) < #B_i.carrier := Nat.cast_pos.mpr B_i.card_carrier_pos
  have hX_i_pos : (0 : ℝ) < #X_i := Nat.cast_pos.mpr hX_ne_i.card_pos
  have hδ_i0 : 0 < δ_i := by rw [hδ_i_eq]; exact div_pos hX_i_pos hB_i_pos
  have hδ_i1 : δ_i ≤ 1 := by
    rw [hδ_i_eq]; exact (div_le_one hB_i_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hX_sub))
  have hα_le_i : α ≤ α_i := by
    have h1 : α ≤ (1 + densIncConst⁻¹) ^ i * α :=
      le_mul_of_one_le_left hα0.le (one_le_pow₀ (by linarith only [inv_pos.mpr hC_pos]))
    rw [hα_i_eq]
    exact h1.trans ((le_div_iff₀ (mul_pos hX_i_pos hB_i_pos)).mpr (by linarith only [hinc_i]))
  have hα_i0 : 0 < α_i := lt_of_lt_of_le hα0 hα_le_i
  have hA_i_sub : A_i ⊆ X_i ×ˢ B_i.carrier := Finset.inter_subset_right
  have hα_i1 : α_i ≤ 1 := by
    rw [hα_i_eq]
    exact (div_le_one (mul_pos hX_i_pos hB_i_pos)).mpr (by
      have hc := Finset.card_le_card hA_i_sub; rw [Finset.card_product] at hc; exact_mod_cast hc)
  have hA_ne_i : A_i.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos (pow_pos (by positivity) i) hα0) hX_i_pos) hB_i_pos) hinc_i))
  have hA_free_i : IsSkewCornerFree (A_i : Set (ZMod N × ZMod N)) := by
    refine (hA_free.image_add_left (-x_i, -y_i)).mono ?_
    intro p hp
    obtain ⟨q, hqA, hqp⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hp)).1
    exact ⟨q, hqA, Prod.ext
      (by simpa [sub_eq_add_neg, add_comm] using congrArg Prod.fst hqp)
      (by simpa [sub_eq_add_neg, add_comm] using congrArg Prod.snd hqp)⟩
  have hnot_small : (#(B_i.dilate μ₀_i).carrier : ℝ) < 9 * α_i⁻¹ ^ 2 * δ_i⁻¹ ^ 2 := by
    by_contra hsmall
    push Not at hsmall
    have hsmall' : 9 * ((#A_i : ℝ) / ((#X_i : ℝ) * (#B_i.carrier : ℝ)))⁻¹ ^ 2 *
          ((#X_i : ℝ) / (#B_i.carrier : ℝ))⁻¹ ^ 2 ≤
        (#(B_i.dilate (((#A_i : ℝ) / ((#X_i : ℝ) * (#B_i.carrier : ℝ)) *
          ((#X_i : ℝ) / (#B_i.carrier : ℝ)) / (2 * (d_i : ℝ))) ^
          (densIncConst * (Real.log (2 * ((#X_i : ℝ) / (#B_i.carrier : ℝ))⁻¹)) ^ 2))).carrier :
          ℝ) := by
      simpa only [← hα_i_eq, ← hδ_i_eq, ← hμ₀_eq] using hsmall
    obtain ⟨B', d', x', y', X', hB'_reg, _, hB'_rad2, _, hd'_ub, hB'_rank, hB'_rad_lb, hX'_sub,
        hX'_inc, hX'_lb⟩ :=
      density_increment_sub (by rw [hd_i_eq]; omega : 1 ≤ d_i) B_i hB_reg
        (hB_rank.trans_eq hd_i_eq.symm) hB_rad hX_sub hX_ne_i hA_i_sub hA_ne_i hsmall' hA_free_i
    simp only [← hα_i_eq, ← hδ_i_eq] at hd'_ub hX'_inc hX'_lb
    have hL_i_le : Real.log (2 * α_i⁻¹) ≤ L := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hα0 hα_le_i) zero_le_two)
    have hL_i_nn : 0 ≤ Real.log (2 * α_i⁻¹) := Real.log_nonneg
      ((one_le_inv₀ hα_i0).mpr hα_i1 |>.trans (by linarith only [inv_pos.mpr hα_i0]))
    have hM_ub : (M_max : ℝ) ≤ (2 : ℝ) ^ 222 * L := by
      rw [hM_def]; exact sc_Mmax_ub hα0 hα1 hL1
    have hLδ_ub : Real.log (2 * δ_i⁻¹) ≤ scCDelta * L ^ 2 :=
      sc_log_delta_ub hα0 hα1 hδ_i0 (hδ_i_eq ▸ hδ_lb_i) hi_lt.le hM_ub hL1
    have hLδ_nn : 0 ≤ Real.log (2 * δ_i⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hδ_i0).mpr hδ_i1 |>.trans
        (by linarith only [inv_pos.mpr hδ_i0]))
    have hd'_le_step : d' ≤ D_step := by
      have hpow1 : (Real.log (2 * α_i⁻¹)) ^ densIncConst ≤ L ^ densIncConstNat :=
        (Real.rpow_le_rpow hL_i_nn hL_i_le hC_pos.le).trans_eq
          (by rw [← densIncConstNat_cast, Real.rpow_natCast])
      have hpow2 : (Real.log (2 * δ_i⁻¹)) ^ densIncConst ≤ (scCDelta * L ^ 2) ^ densIncConstNat :=
        (Real.rpow_le_rpow hLδ_nn hLδ_ub hC_pos.le).trans_eq
          (by rw [← densIncConstNat_cast, Real.rpow_natCast])
      have h1 : (d' : ℝ) ≤ (densIncConst * scCDelta ^ densIncConstNat) *
          L ^ (3 * densIncConstNat) := by
        refine hd'_ub.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hC_pos.le) hpow2
          (Real.rpow_nonneg hLδ_nn _) (by positivity)).trans_eq ?_)
        rw [mul_pow, ← pow_mul, mul_assoc, mul_left_comm (L ^ densIncConstNat), ← pow_add,
          show densIncConstNat + 2 * densIncConstNat = 3 * densIncConstNat by omega]
        ring
      have h2 : (densIncConst * scCDelta ^ densIncConstNat) * L ^ (3 * densIncConstNat) <
          (D_step : ℝ) := by
        rw [hD_step]; push_cast
        linarith only [Nat.le_ceil
          ((densIncConst * scCDelta ^ densIncConstNat) * L ^ (3 * densIncConstNat))]
      exact_mod_cast (h1.trans_lt h2).le
    have hd_i_le : d_i ≤ D_max := by
      rw [hd_i_eq, hD_max]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_lt.le) 1
    have hρ_le : ρ_step ≤ Real.exp (-(d' : ℝ)) / (2 * (d_i : ℝ)) ^ d' := by
      have hexp : Real.exp (-(D_step : ℝ)) ≤ Real.exp (-(d' : ℝ)) :=
        Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hd'_le_step))
      have hbase : 2 * (d_i : ℝ) ≤ 2 * (D_max : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_i_le) zero_le_two
      have hd_i1 : (1 : ℝ) ≤ 2 * (d_i : ℝ) := by
        have : 1 ≤ d_i := by rw [hd_i_eq]; omega
        exact_mod_cast (by omega : 1 ≤ 2 * d_i)
      have hpow : (2 * (d_i : ℝ)) ^ d' ≤ (2 * (D_max : ℝ)) ^ D_step :=
        (pow_le_pow_left₀ (by positivity) hbase d').trans
          (pow_le_pow_right₀ (hd_i1.trans hbase) hd'_le_step)
      rw [hρ_step]
      exact div_le_div₀ (by positivity) hexp (by positivity) hpow
    have hρ_nn : 0 ≤ ρ_step := by rw [hρ_step]; positivity
    have hB'_rad_step : ρ_step ^ (i + 1) ≤ B'.radius := by
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right hB_rad_lb hρ_nn
      exact (h1.trans (mul_le_mul_of_nonneg_left hρ_le B_i.radius_nonneg)).trans
        ((le_of_eq (by ring)).trans hB'_rad_lb)
    let X_next := X'.image (· - x')
    have hX_next_sub : X_next ⊆ B'.carrier := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, hz_sh⟩ := Finset.mem_inter.mp (hX'_sub hz)
      obtain ⟨_, hx', b, hb, rfl⟩ := Finset.mem_add.mp hz_sh
      rw [Finset.mem_singleton] at hx'; subst hx'
      simpa [add_sub_cancel_left] using hb
    have hX_next_card : #X_next = #X' :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_injective h)
    have hB'_pos : (0 : ℝ) < #B'.carrier := Nat.cast_pos.mpr B'.card_carrier_pos
    have hX'_pos : (0 : ℝ) < #X' := (mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_pos)
      (Real.rpow_pos_of_pos hα_i0 _)) hδ_i0) hB'_pos).trans_le hX'_lb
    have hX_next_ne : X_next.Nonempty := Finset.card_pos.mp (hX_next_card ▸
      Nat.cast_pos.mp hX'_pos)
    have hδ_next_lb : (densIncConst⁻¹ * α ^ densIncConstNat) ^ (i + 1) ≤
        (#X_next : ℝ) / (#B'.carrier : ℝ) := by
      rw [pow_succ, hX_next_card]
      have hα_pow : α ^ densIncConstNat ≤ α_i ^ densIncConst :=
        (by rw [← densIncConstNat_cast, Real.rpow_natCast] :
          α ^ densIncConstNat = α ^ densIncConst).trans_le
          (Real.rpow_le_rpow hα0.le hα_le_i hC_pos.le)
      have h1 : (densIncConst⁻¹ * α ^ densIncConstNat) ^ i *
          (densIncConst⁻¹ * α ^ densIncConstNat) ≤
          (densIncConst⁻¹ * α_i ^ densIncConst) * δ_i := by
        rw [mul_comm (densIncConst⁻¹ * α_i ^ densIncConst) δ_i]
        exact mul_le_mul (hδ_i_eq ▸ hδ_lb_i)
          (mul_le_mul_of_nonneg_left hα_pow (inv_nonneg.mpr hC_pos.le))
          (by positivity) hδ_i0.le
      exact h1.trans ((le_div_iff₀ hB'_pos).mpr (by linarith only [hX'_lb]))
    have hinc_next : (1 + densIncConst⁻¹) ^ (i + 1) * α * (#X_next : ℝ) * (#B'.carrier : ℝ) ≤
        (#(A_tr X_next B'.carrier (x_i + x') (y_i + y')) : ℝ) := by
      have hcard_le : #(A_i ∩ (X' ×ˢ ({y'} + B'.carrier))) ≤
          #(A_tr X_next B'.carrier (x_i + x') (y_i + y')) := by
        refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 - x', p.2 - y')) (fun p hp ↦ ?_)
          (fun _ _ _ _ h ↦ Prod.ext (sub_left_injective (Prod.mk.inj h).1)
            (sub_left_injective (Prod.mk.inj h).2))
        obtain ⟨hpA_i, hpP⟩ := Finset.mem_inter.mp hp
        obtain ⟨hpX', hpy⟩ := Finset.mem_product.mp hpP
        obtain ⟨q, hqA, hq_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hpA_i).1
        obtain ⟨_, hy', b, hb, hb_eq⟩ := Finset.mem_add.mp hpy
        rw [Finset.mem_singleton] at hy'; subst hy'
        refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨q, hqA, ?_⟩,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpX', ?_⟩⟩
        · ext <;> [have h := (Prod.mk.inj hq_eq).1; have h := (Prod.mk.inj hq_eq).2] <;>
            [dsimp; dsimp] <;> rw [← h] <;> abel
        · dsimp; rw [← hb_eq, add_sub_cancel_left]; exact hb
      have hy'_card : #({y'} + B'.carrier : Finset (ZMod N)) = #B'.carrier := by
        have hs : ({y'} + B'.carrier : Finset (ZMod N)) = B'.carrier.image (y' + ·) := by
          ext z
          rw [Finset.mem_add, Finset.mem_image]
          exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, by rwa [Finset.mem_singleton.mp ha] at hab⟩,
            fun ⟨b, hb, hbz⟩ ↦ ⟨y', Finset.mem_singleton.mpr rfl, b, hb, hbz⟩⟩
        rw [hs, Finset.card_image_of_injective _ (add_right_injective y')]
      rw [hX_next_card]
      have h1 : (1 + densIncConst⁻¹) ^ (i + 1) * α * (#X' : ℝ) * (#B'.carrier : ℝ) ≤
          (1 + densIncConst⁻¹) * α_i * (#X' : ℝ) * (#({y'} + B'.carrier) : ℝ) := by
        rw [hy'_card]
        have h2 : (1 + densIncConst⁻¹) ^ i * α ≤ α_i := by
          rw [hα_i_eq]
          exact (le_div_iff₀ (mul_pos hX_i_pos hB_i_pos)).mpr (by linarith only [hinc_i])
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ 1 + densIncConst⁻¹))
          (mul_nonneg (Nat.cast_nonneg #X') (Nat.cast_nonneg #B'.carrier))
        rw [pow_succ']
        linarith only [hm2]
      exact h1.trans (hX'_inc.trans (Nat.cast_le.mpr hcard_le))
    have hsucc_good : Good (i + 1) := ⟨B', X_next, x_i + x', y_i + y', hB'_reg,
      hB'_rank.trans (by rw [hd_i_eq, Nat.add_mul, one_mul]; omega),
      hB'_rad2, hB'_rad_step, hX_next_sub, hX_next_ne, hδ_next_lb, hinc_next⟩
    have hle_max := hi_max (i + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_good⟩)
    omega
  have hd_i1 : 1 ≤ d_i := by rw [hd_i_eq]; omega
  have hden_pos : 0 < 2 * (d_i : ℝ) := by
    have : (1 : ℝ) ≤ d_i := Nat.one_le_cast.mpr hd_i1
    linarith only [this]
  have hμ₀_pos : 0 ≤ μ₀_i := by
    rw [hμ₀_eq]
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg hα_i0.le hδ_i0.le) hden_pos.le) _
  have hμ₀_le1 : μ₀_i ≤ 1 := by
    rw [hμ₀_eq]
    have hm : α_i * δ_i ≤ 1 := (mul_le_of_le_one_left hδ_i0.le hα_i1).trans hδ_i1
    have hd1 : (1 : ℝ) ≤ d_i := Nat.one_le_cast.mpr hd_i1
    exact Real.rpow_le_one (div_nonneg (mul_nonneg hα_i0.le hδ_i0.le) hden_pos.le)
      ((div_le_one hden_pos).mpr (by linarith only [hm, hd1]))
      (mul_nonneg hC_pos.le (sq_nonneg _))
  have hdil_rad : (B_i.dilate μ₀_i).radius ≤ 2 * Real.pi := by
    rw [B_i.radius_dilate_of_nonneg hμ₀_pos]
    have h2 : μ₀_i * B_i.radius ≤ 2 :=
      (mul_le_of_le_one_left B_i.radius_nonneg hμ₀_le1).trans hB_rad
    linarith only [h2, Real.pi_gt_d2]
  have hcard_ge := (B_i.dilate μ₀_i).card_carrier_ge hdil_rad
  rw [B_i.radius_dilate_of_nonneg hμ₀_pos, B_i.rank_dilate] at hcard_ge
  exact skewCornerFree_zmod_final_log_bound hα0 hα_i1 hα_le_i hδ_i0 hδ_i1
    (hδ_i_eq ▸ hδ_lb_i) hL1 hM_def hD_step hD_max hi_lt.le hd_i_eq
    (hB_rank.trans_eq hd_i_eq.symm) hB_rad (hρ_step ▸ hB_rad_lb) hμ₀_eq (by
      rw [mul_comm μ₀_i B_i.radius] at hcard_ge
      exact hcard_ge.trans_lt hnot_small)

end ZModIteration

/-! ### 2. Main Theorem (`mainthm`) and Corollary 2 (`nonbinsys`) -/

section MainTheorems

private lemma card_skewCornerFree_Icc_two {A : Finset (ℤ × ℤ)}
    (hA_sub : A ⊆ Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (1 : ℤ) 2)
    (hA_free : IsSkewCornerFree (A : Set (ℤ × ℤ))) : #A ≤ 2 := by
  let C₁ := A.filter (·.1 = 1)
  let C₂ := A.filter (·.1 = 2)
  have hpart : A ⊆ C₁ ∪ C₂ := fun p hp ↦ by
    have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hA_sub hp)).1)
    by_cases h1 : p.1 = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hC₁_sub : C₁ ⊆ ({1} ×ˢ Finset.Icc (1 : ℤ) 2) := fun p hp ↦ by
    obtain ⟨hpA, hp1⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp1,
      (Finset.mem_product.mp (hA_sub hpA)).2⟩
  have hC₂_sub : C₂ ⊆ ({2} ×ˢ Finset.Icc (1 : ℤ) 2) := fun p hp ↦ by
    obtain ⟨hpA, hp2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp2,
      (Finset.mem_product.mp (hA_sub hpA)).2⟩
  have hC₁_ub : #C₁ ≤ 2 := (Finset.card_le_card hC₁_sub).trans (by decide)
  have hC₂_ub : #C₂ ≤ 2 := (Finset.card_le_card hC₂_sub).trans (by decide)
  by_cases h12 : #C₁ = 2
  · have hC₁_eq : C₁ = ({1} ×ˢ Finset.Icc (1 : ℤ) 2) :=
      Finset.eq_of_subset_of_card_le hC₁_sub (by rw [h12]; decide)
    have hC₂_emp : C₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hp2 : p.1 = 2 := (Finset.mem_filter.mp hp).2
      have h11 : (1, 1) ∈ A :=
        (Finset.mem_filter.mp (by rw [hC₁_eq]; decide : (1, 1) ∈ C₁)).1
      have h12' : (1, 1 + 1) ∈ A :=
        (Finset.mem_filter.mp (by rw [hC₁_eq]; decide : (1, 2) ∈ C₁)).1
      have hpA : (1 + 1, p.2) ∈ A := by
        convert (Finset.mem_filter.mp hp).1 using 1; ext <;> simp [hp2]
      exact (by decide : (1 : ℤ) ≠ 0) (isSkewCornerFree_iff.mp hA_free 1 1 p.2 1 h11 h12' hpA)
    exact (Finset.card_le_card hpart).trans (Finset.card_union_le _ _ |>.trans (by
      rw [hC₂_emp, Finset.card_empty, add_zero]; exact hC₁_ub))
  · by_cases h22 : #C₂ = 2
    · have hC₂_eq : C₂ = ({2} ×ˢ Finset.Icc (1 : ℤ) 2) :=
        Finset.eq_of_subset_of_card_le hC₂_sub (by rw [h22]; decide)
      have hC₁_emp : C₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hp1 : p.1 = 1 := (Finset.mem_filter.mp hp).2
        have h22' : (2, 2) ∈ A :=
          (Finset.mem_filter.mp (by rw [hC₂_eq]; decide : (2, 2) ∈ C₂)).1
        have h21 : (2, 2 + (-1)) ∈ A :=
          (Finset.mem_filter.mp (by rw [hC₂_eq]; decide : (2, 1) ∈ C₂)).1
        have hpA : (2 + (-1), p.2) ∈ A := by
          convert (Finset.mem_filter.mp hp).1 using 1; ext <;> simp [hp1]
        exact (by decide : (-1 : ℤ) ≠ 0)
          (isSkewCornerFree_iff.mp hA_free 2 2 p.2 (-1) h22' h21 hpA)
      exact (Finset.card_le_card hpart).trans (Finset.card_union_le _ _ |>.trans (by
        rw [hC₁_emp, Finset.card_empty, zero_add]; exact hC₂_ub))
    · exact (Finset.card_le_card hpart).trans (Finset.card_union_le _ _ |>.trans (by omega))

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (by norm_num : (4 : ℝ) = 2 * 2).trans_le
    ((mul_le_mul h1 h1 zero_le_two (by positivity)).trans_eq (by rw [← Real.exp_add]; norm_num))

/-- **Theorem 1 (`main.tex` lines 185–187)**: there exists an absolute constant `c > 0` such that
every skew-corner-free subset `A ⊆ [1, n] × [1, n]` satisfies
`(#A : ℝ) ≤ Real.exp (-c * (Real.log n) ^ c) * n ^ 2`. -/
theorem mainthm :
    ∃ c > 0, ∀ (n : ℕ) (A : Finset (ℤ × ℤ)),
      A ⊆ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n →
      IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨C_sc, hCsc_ge1, hzmod⟩ := skewCornerFree_zmod_bound
  let K : ℕ := 6 * densIncConstNat + 3
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hCsc_pos : 0 < C_sc := zero_lt_one.trans_le hCsc_ge1
  let c₁ : ℝ := min (1 / (K : ℝ)) (C_sc ^ (-(1 / (K : ℝ))))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (Real.rpow_pos_of_pos hCsc_pos _)
  have hc₁_le1 : c₁ ≤ 1 := (min_le_left _ _).trans ((div_le_one hK_pos).mpr
    (Nat.one_le_cast.mpr hK1))
  let L₀ : ℝ := max 2 (((2 * Real.log 72) / c₁) ^ (1 / c₁))
  have hL₀2 : 2 ≤ L₀ := le_max_left _ _
  have h1_N₀_pos : 0 < 1 - 1 / Real.exp (2 * L₀) := by
    rw [sub_pos, div_lt_one (Real.exp_pos _)]
    have hexp4 : (4 : ℝ) < Real.exp (2 * L₀) := by
      have h4 := four_le_exp_two
      have hlt : Real.exp 2 < Real.exp (2 * L₀) := Real.exp_lt_exp.mpr (by linarith [hL₀2])
      linarith
    linarith
  let δ₀ : ℝ := -Real.log (1 - 1 / Real.exp (2 * L₀))
  have hδ₀_pos : 0 < δ₀ := neg_pos.mpr (Real.log_neg h1_N₀_pos (sub_lt_self 1 (by positivity)))
  let c : ℝ := min (1 / 2) (min (c₁ / 2) (δ₀ / L₀))
  have hc_pos : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_c1 : c ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_δ₀ : c ≤ δ₀ / L₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, fun n A hA_sub hA_free ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hA_emp : A = ∅ := Finset.subset_empty.mp (hA_sub.trans (by decide))
    simp [hA_emp]
  rcases eq_or_ne n 1 with rfl | hn1
  · have hA_le : #A ≤ 1 := (Finset.card_le_card hA_sub).trans (by decide)
    rw [Nat.cast_one, Real.log_one, Real.zero_rpow hc_pos.ne', mul_zero, Real.exp_zero, one_mul,
      one_pow]
    exact_mod_cast hA_le
  rcases eq_or_ne n 2 with rfl | hn2
  · have hA_le : (#A : ℝ) ≤ 2 := by exact_mod_cast card_skewCornerFree_Icc_two hA_sub hA_free
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrpow_le : (Real.log 2) ^ c ≤ 1 :=
      Real.rpow_le_one hlog2_pos.le (by linarith [Real.log_two_lt_d9]) hc_pos.le
    have hle_log2 : c * (Real.log 2) ^ c ≤ Real.log 2 := by
      have h1 : c * (Real.log 2) ^ c ≤ 1 / 2 := by nlinarith [hc_pos, hc_half, hrpow_le]
      linarith [Real.log_two_gt_d9]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-c * (Real.log ((2 : ℕ) : ℝ)) ^ c) := by
      have h := Real.exp_le_exp.mpr (by linarith : -Real.log 2 ≤ -c * (Real.log 2) ^ c)
      rw [Real.exp_neg, Real.exp_log zero_lt_two, ← one_div] at h
      simpa using h
    have hmul := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ 2)
    rw [Nat.cast_ofNat] at hmul ⊢
    linarith only [hA_le, hmul]
  have hn3 : 3 ≤ n := by omega
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : 1 < Real.log (n : ℝ) := by
    have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  rcases lt_or_ge (Real.log (n : ℝ)) L₀ with hLn_lt | hLn_ge
  · have hA_lt : #A < n ^ 2 := by
      have hcard_Icc : #(Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) = n ^ 2 := by
        rw [Finset.card_product, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast, sq]
      refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, ?_⟩)).trans_eq
        hcard_Icc
      rintro rfl
      have h11 : (1, 1) ∈ (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have h12 : (1, 1 + 1) ∈ (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have h21 : (1 + 1, 1) ∈ (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have heq := isSkewCornerFree_iff.mp hA_free 1 1 1 1 h11 h12 h21
      omega
    have hcA : (#A : ℝ) ≤ (1 - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
      rw [sub_mul, one_mul, one_div_mul_cancel (sq_pos_of_pos hn_pos).ne']
      linarith [show (#A : ℝ) + 1 ≤ (n : ℝ) ^ 2 by exact_mod_cast hA_lt]
    have h1_exp : 1 - 1 / (n : ℝ) ^ 2 ≤ Real.exp (-δ₀) := by
      rw [show Real.exp (-δ₀) = 1 - 1 / Real.exp (2 * L₀) by
        dsimp only [δ₀]; rw [neg_neg, Real.exp_log h1_N₀_pos]]
      have hnsq_le : (n : ℝ) ^ 2 ≤ Real.exp (2 * L₀) := by
        rw [show (2 : ℝ) * L₀ = (2 : ℕ) * L₀ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ hn_pos.le
          ((Real.exp_log hn_pos).symm.trans_le (Real.exp_le_exp.mpr hLn_lt.le)) 2
      linarith [one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) hnsq_le]
    have hc_Ln : c * (Real.log (n : ℝ)) ^ c ≤ δ₀ := by
      have hpow1 : (Real.log (n : ℝ)) ^ c ≤ Real.log (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (hc_half.trans (by norm_num))).trans_eq
          (Real.rpow_one _)
      exact (mul_le_mul hc_δ₀ (hpow1.trans hLn_lt.le) (by positivity) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by linarith [hL₀2]))
    exact hcA.trans (mul_le_mul_of_nonneg_right
      (h1_exp.trans (Real.exp_le_exp.mpr (by linarith))) (sq_nonneg _))
  · let M : ℕ := (n + 2) / 3
    have hM_pos : 1 ≤ M := by dsimp only [M]; omega
    have h3M_ge : n ≤ 3 * M := by dsimp only [M]; omega
    have h3M_le : 3 * M ≤ 2 * n := by dsimp only [M]; omega
    let N : ℕ := 3 * M
    have : NeZero N := ⟨by omega⟩
    let blk : Fin 3 → Finset ℤ := fun k ↦
      Finset.Icc (1 + (k : ℤ) * (M : ℤ)) ((k : ℤ) * (M : ℤ) + (M : ℤ))
    have hcover : Finset.Icc (1 : ℤ) n ⊆ Finset.univ.biUnion blk := fun x hx ↦ by
      obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
      have hx3M : x - 1 < 3 * (M : ℤ) := by
        have : (n : ℤ) ≤ 3 * (M : ℤ) := by exact_mod_cast h3M_ge
        omega
      have hq_nn : 0 ≤ (x - 1) / (M : ℤ) := Int.ediv_nonneg (by omega) (by positivity)
      have hq_lt : (x - 1) / (M : ℤ) < 3 :=
        (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by linarith only [hx3M])
      let k : Fin 3 := ⟨((x - 1) / (M : ℤ)).toNat, by omega⟩
      have hk_eq : (k : ℤ) = (x - 1) / (M : ℤ) := Int.toNat_of_nonneg hq_nn
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have h1 := Int.ediv_mul_le (x - 1) (by positivity : (M : ℤ) ≠ 0)
        rw [← hk_eq, mul_comm] at h1; linarith only [h1]
      · have h2 := Int.lt_ediv_add_one_mul_self (x - 1) (by positivity : 0 < (M : ℤ))
        rw [← hk_eq, add_mul, one_mul] at h2; omega
    have hA_cov : A ⊆ (Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)).biUnion
        (fun ij ↦ A ∩ (blk ij.1 ×ˢ blk ij.2)) := fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (hA_sub hp)
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcover hp1)
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hcover hp2)
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, Finset.mem_inter.mpr ⟨hp, Finset.mem_product.mpr ⟨hi, hj⟩⟩⟩
    have hex_blk : ∃ ij : Fin 3 × Fin 3, #A ≤ 9 * #(A ∩ (blk ij.1 ×ˢ blk ij.2)) := by
      let U : Finset (Fin 3 × Fin 3) := Finset.univ ×ˢ Finset.univ
      have hU_card : #U = 9 := by decide
      have htot : #A ≤ ∑ ij ∈ U, #(A ∩ (blk ij.1 ×ˢ blk ij.2)) :=
        (Finset.card_le_card hA_cov).trans Finset.card_biUnion_le
      by_contra! hlt
      have h9sum : 9 * (∑ ij ∈ U, #(A ∩ (blk ij.1 ×ˢ blk ij.2))) < 9 * #A := by
        have hlt_sum : ∑ ij ∈ U, 9 * #(A ∩ (blk ij.1 ×ˢ blk ij.2)) < ∑ _ij ∈ U, #A :=
          Finset.sum_lt_sum_of_nonempty ⟨(0, 0), Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩ fun ij _ ↦ hlt ij
        rwa [← Finset.mul_sum, Finset.sum_const, hU_card, smul_eq_mul] at hlt_sum
      omega
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hex_blk
    let A_ij := A ∩ (blk i₀ ×ˢ blk j₀)
    let p₀ : ℤ × ℤ := (-(1 + (i₀ : ℤ) * (M : ℤ)), -(1 + (j₀ : ℤ) * (M : ℤ)))
    let A_sh := A_ij.image (p₀ + ·)
    have hA_sh_card : #A_sh = #A_ij := Finset.card_image_of_injective _ (add_right_injective p₀)
    have hA_sh_sub :
        A_sh ⊆ Finset.Icc (0 : ℤ) ((M : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((M : ℤ) - 1) := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hr).2
      obtain ⟨hr1a, hr1b⟩ := Finset.mem_Icc.mp hr1
      obtain ⟨hr2a, hr2b⟩ := Finset.mem_Icc.mp hr2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [p₀]; omega, by dsimp [p₀]; omega⟩,
        Finset.mem_Icc.mpr ⟨by dsimp [p₀]; omega, by dsimp [p₀]; omega⟩⟩
    have hA_sh_free : IsSkewCornerFree (A_sh : Set (ℤ × ℤ)) := by
      rw [Finset.coe_image]
      exact (hA_free.mono (Finset.coe_subset.mpr Finset.inter_subset_left)).image_add_left p₀
    let φ : ℤ →+ ZMod N := Int.castAddHom (ZMod N)
    have hfreiman : ∀ ⦃u v w z : ℤ⦄,
        u ∈ (Finset.Icc (0 : ℤ) ((M : ℤ) - 1) : Set ℤ) →
        v ∈ (Finset.Icc (0 : ℤ) ((M : ℤ) - 1) : Set ℤ) →
        w ∈ (Finset.Icc (0 : ℤ) ((M : ℤ) - 1) : Set ℤ) →
        z ∈ (Finset.Icc (0 : ℤ) ((M : ℤ) - 1) : Set ℤ) →
        φ u + φ z = φ v + φ w → u + z = v + w := by
      intro u v w z hu hv hw hz h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hu hv hw hz
      have hmod : (((u + z).toNat : ℕ) : ZMod N) = (((v + w).toNat : ℕ) : ZMod N) := by
        have huv1 : ((u + z).toNat : ℤ) = u + z := Int.toNat_of_nonneg (by omega)
        have huv2 : ((v + w).toNat : ℤ) = v + w := Int.toNat_of_nonneg (by omega)
        have h1 : (((u + z).toNat : ℕ) : ZMod N) = φ u + φ z := by
          rw [← Int.cast_natCast, huv1]; exact map_add φ u z
        have h2 : (((v + w).toNat : ℕ) : ZMod N) = φ v + φ w := by
          rw [← Int.cast_natCast, huv2]; exact map_add φ v w
        rw [h1, h2, h]
      have hl1 : (u + z).toNat < N := by dsimp [N]; omega
      have hl2 : (v + w).toNat < N := by dsimp [N]; omega
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt hl1, ZMod.val_natCast_of_lt hl2] at hval
      omega
    let A_mod := A_sh.image (Prod.map φ φ)
    have hA_mod_card : #A_mod = #A_sh := Finset.card_image_of_injOn fun p hp q hq hpq ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (hA_sh_sub hp)
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (hA_sh_sub hq)
      have h0 : (0 : ℤ) ∈ (Finset.Icc (0 : ℤ) ((M : ℤ) - 1) : Set ℤ) :=
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hx := hfreiman (Finset.mem_coe.mpr hp1) (Finset.mem_coe.mpr hq1) h0 h0
        (by simpa [map_zero, add_zero] using (Prod.mk.inj hpq).1)
      have hy := hfreiman (Finset.mem_coe.mpr hp2) (Finset.mem_coe.mpr hq2) h0 h0
        (by simpa [map_zero, add_zero] using (Prod.mk.inj hpq).2)
      exact Prod.ext (by omega) (by omega)
    have hA_mod_free : IsSkewCornerFree (A_mod : Set (ZMod N × ZMod N)) := by
      rw [Finset.coe_image]
      exact hA_sh_free.image_of_add_eq_add_on
        (by simpa only [Finset.coe_product] using Finset.coe_subset.mpr hA_sh_sub) φ hfreiman
    have hA_mod_ne : A_mod.Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < #A := hA_ne.card_pos
      have hle : #A ≤ 9 * #A_mod := hij₀.trans (by rw [hA_mod_card, hA_sh_card])
      omega)
    have hlogN := hzmod N A_mod hA_mod_ne hA_mod_free
    dsimp only at hlogN
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hA_posR : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_ne.card_pos
    have hAmod_posR : (0 : ℝ) < #A_mod := Nat.cast_pos.mpr hA_mod_ne.card_pos
    have hA_le_9mod : (#A : ℝ) ≤ 9 * (#A_mod : ℝ) := by
      exact_mod_cast hij₀.trans (by rw [hA_mod_card, hA_sh_card])
    have hα_mod_le : 2 * ((#A_mod : ℝ) / (N : ℝ) ^ 2)⁻¹ ≤ 72 * (n : ℝ) ^ 2 / (#A : ℝ) := by
      rw [inv_div]
      have hN2n : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h3M_le
      have h1 : 2 * ((N : ℝ) ^ 2 / (#A_mod : ℝ)) ≤ 2 * ((2 * (n : ℝ)) ^ 2 / ((#A : ℝ) / 9)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
          (pow_le_pow_left₀ hN_posR.le hN2n 2) (by positivity) (by linarith)) zero_le_two
      exact h1.trans_eq (by ring)
    have hlogn_le_N : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast h3M_ge)
    have hlog_mod_nn : 0 ≤ Real.log (2 * ((#A_mod : ℝ) / (N : ℝ) ^ 2)⁻¹) := by
      have hmod1 : (#A_mod : ℝ) / (N : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hN_posR)).mpr (by
        have hc : #A_mod ≤ N ^ 2 := (Finset.card_le_univ A_mod).trans_eq (by
          rw [Fintype.card_prod, ZMod.card, sq])
        exact_mod_cast hc)
      have hα_pos : 0 < (#A_mod : ℝ) / (N : ℝ) ^ 2 :=
        div_pos hAmod_posR (sq_pos_of_pos hN_posR)
      exact Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hmod1 |>.trans
        (by linarith [inv_pos.mpr hα_pos]))
    have hrpow_le : (Real.log (n : ℝ) / C_sc) ^ (1 / (K : ℝ)) ≤
        Real.log (72 * (n : ℝ) ^ 2 / (#A : ℝ)) := by
      have h1 : Real.log (n : ℝ) / C_sc ≤ Real.log (2 * ((#A_mod : ℝ) / (N : ℝ) ^ 2)⁻¹) ^ K :=
        (div_le_iff₀' hCsc_pos).mpr (hlogn_le_N.trans hlogN)
      have h2 := Real.rpow_le_rpow (div_nonneg (zero_le_one.trans hn_gt1.le) hCsc_pos.le) h1
        (by positivity : 0 ≤ 1 / (K : ℝ))
      rw [← Real.rpow_natCast _ K, ← Real.rpow_mul hlog_mod_nn,
        mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h2
      exact h2.trans (Real.log_le_log (by positivity) hα_mod_le)
    have hc₁_rpow : c₁ * (Real.log (n : ℝ)) ^ c₁ ≤ Real.log (72 * (n : ℝ) ^ 2 / (#A : ℝ)) := by
      have hpow_c1 : (Real.log (n : ℝ)) ^ c₁ ≤ (Real.log (n : ℝ)) ^ (1 / (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (min_le_left _ _)
      have hc_inv : c₁ ≤ (1 / C_sc) ^ (1 / (K : ℝ)) := by
        rw [one_div C_sc, Real.inv_rpow hCsc_pos.le, ← Real.rpow_neg hCsc_pos.le]
        exact min_le_right _ _
      calc c₁ * (Real.log (n : ℝ)) ^ c₁
          ≤ (1 / C_sc) ^ (1 / (K : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (K : ℝ)) :=
            mul_le_mul hc_inv hpow_c1 (by positivity) (by positivity)
        _ = (Real.log (n : ℝ) / C_sc) ^ (1 / (K : ℝ)) := by
            rw [← Real.mul_rpow (by positivity) (zero_le_one.trans hn_gt1.le),
              one_div C_sc, mul_comm C_sc⁻¹, ← div_eq_mul_inv]
        _ ≤ Real.log (72 * (n : ℝ) ^ 2 / (#A : ℝ)) := hrpow_le
    have hA_72 : (#A : ℝ) ≤ 72 * (n : ℝ) ^ 2 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ c₁) := by
      have hexp := Real.exp_le_exp.mpr hc₁_rpow
      rw [Real.exp_log (div_pos (by positivity) hA_posR), le_div_iff₀ hA_posR] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp
        (Real.exp_nonneg (-c₁ * (Real.log (n : ℝ)) ^ c₁))
      rw [mul_right_comm _ (#A : ℝ), ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
        one_mul, ← neg_mul] at hmul
      exact hmul
    have h72_le : 72 ≤ Real.exp ((c₁ / 2) * (Real.log (n : ℝ)) ^ c₁) := by
      have h1 : ((2 * Real.log 72) / c₁) ^ (1 / c₁) ≤ Real.log (n : ℝ) :=
        (le_max_right 2 _).trans hLn_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 hc₁_pos.le
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        hc₁_pos.le), one_div_mul_cancel hc₁_pos.ne', Real.rpow_one, div_le_iff₀ hc₁_pos] at h2
      have hlog72 : Real.log 72 ≤ (c₁ / 2) * (Real.log (n : ℝ)) ^ c₁ := by linarith
      exact (Real.exp_log (by norm_num : (0 : ℝ) < 72)).symm.trans_le (Real.exp_le_exp.mpr hlog72)
    have hexp_comb : 72 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ c₁) ≤
        Real.exp (-c * (Real.log (n : ℝ)) ^ c) := by
      have h1 := (mul_le_mul_of_nonneg_right h72_le
        (Real.exp_nonneg (-c₁ * (Real.log (n : ℝ)) ^ c₁))).trans_eq (Real.exp_add _ _).symm
      have h2 : c * (Real.log (n : ℝ)) ^ c ≤ (c₁ / 2) * (Real.log (n : ℝ)) ^ c₁ :=
        mul_le_mul hc_c1 (Real.rpow_le_rpow_of_exponent_le hn_gt1.le
          (hc_c1.trans (by linarith [hc₁_le1]))) (by positivity) (by positivity)
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    calc (#A : ℝ)
        ≤ (72 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ c₁)) * (n : ℝ) ^ 2 := by linarith [hA_72]
      _ ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_comb (sq_nonneg _)

/-- **Corollary 2 (`main.tex` lines 266–273, sharp `n ∉ {2, 3}` form)**: there exists an absolute
constant `c' > 0` such that for every `n ∉ {2, 3}` and every `B ⊆ [1, n]` lacking non-trivial
six-point configurations `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)`,
`(#B : ℝ) ≤ Real.exp (-c' * (Real.log n) ^ c') * n`. (See `not_cor2_bound_n_eq_two` and
`not_cor2_bound_n_eq_three` for why `[1, n]` exceeds `exp (-c' * (log n) ^ c') * n` at
`n ∈ {2, 3}`.) -/
theorem nonbinsys :
    ∃ c' > 0, ∀ ⦃n : ℕ⦄, n ≠ 2 → n ≠ 3 → ∀ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n →
      IsSixPointConfigFree (B : Set ℤ) →
      (#B : ℝ) ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) :=
  cor2_of_skew_corner_and_roth mainthm roth_kelley_meka_bound

/-- **Corollary 2 (`main.tex` lines 266–273, all-`n` prefactored form)**: there exists an absolute
constant `c' > 0` such that for all `n : ℕ` and every `B ⊆ [1, n]` lacking non-trivial six-point
configurations `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)`,
`(#B : ℝ) ≤ 2 * Real.exp (-c' * (Real.log n) ^ c') * n`. -/
theorem nonbinsys_all :
    ∃ c' > 0, ∀ (n : ℕ) (B : Finset ℤ), B ⊆ Finset.Icc (1 : ℤ) n →
      IsSixPointConfigFree (B : Set ℤ) →
      (#B : ℝ) ≤ 2 * Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) :=
  cor2_two_mul_of_skew_corner_and_roth mainthm ⟨2, zero_lt_two, roth_kelley_meka_bound_all⟩

end MainTheorems

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-empty skew-corner-free witness `{(1, 1), (1, 3), (2, 1), (2, 3)} ⊆ [1, 3] × [1, 3]`
jointly satisfying the hypotheses of `mainthm` on a non-degenerate domain object. -/
theorem skewCornerFree_witness_n3 :
    let A : Finset (ℤ × ℤ) := {(1, 1), (1, 3), (2, 1), (2, 3)}
    A.Nonempty ∧ A ⊆ Finset.Icc (1 : ℤ) 3 ×ˢ Finset.Icc (1 : ℤ) 3 ∧
      IsSkewCornerFree (A : Set (ℤ × ℤ)) := by
  refine ⟨by simp, by decide, ?_⟩
  rw [isSkewCornerFree_iff]
  rintro x y y' a h1 h2 h3
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2 h3
  omega

/-- Non-empty six-point-configuration-free witness `{1, 2, 4} ⊆ [1, 4]` jointly satisfying the
hypotheses of `nonbinsys` on a non-degenerate domain object (`n = 4 ∉ {2, 3}`). -/
theorem sixPointFree_witness_n4 :
    let B : Finset ℤ := {1, 2, 4}
    B.Nonempty ∧ B ⊆ Finset.Icc (1 : ℤ) 4 ∧ IsSixPointConfigFree (B : Set ℤ) := by
  refine ⟨by simp, by decide, ?_⟩
  rw [isSixPointConfigFree_iff]
  rintro x y a h1 h2 h3 _ _ _
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, two_smul] at h1 h2 h3
  omega

end NonVacuity

end Papers.arxiv_2404_07180
