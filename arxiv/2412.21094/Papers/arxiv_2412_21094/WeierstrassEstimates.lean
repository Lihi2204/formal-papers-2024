module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.WeierstrassProduct

import TauCeti.Analysis.Normed.Ring.InfiniteProd

/-!
# Gaussian-Weighted Estimates for the Cylindrical Weierstrass Product (Lemma 5)

Formalization of Lemma 5 (`\label{estimatesg}`, `L1074`–`L1245`) from Section 3.2 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`), including
uniform-in-sequence versions for sequences uniformly close to `(i π / α) ℤ`:
1. Gaussian-weighted upper bound (`exists_uniform_cylinderWeierstrassProd_upper`,
   `norm_cylinderWeierstrassProd_mul_exp_le`).
2. Distance-weighted Gaussian lower bound (`exists_uniform_cylinderWeierstrassProd_lower`,
   `norm_cylinderWeierstrassProd_mul_exp_ge`).
3. Derivative lower bound at separated nodes (`exists_uniform_deriv_cylinderWeierstrassProd_lower`,
   `norm_deriv_cylinderWeierstrassProd_mul_exp_ge`).

## Main declarations

- `exists_uniform_cylinderWeierstrassProd_upper`, `norm_cylinderWeierstrassProd_mul_exp_le`
- `exists_uniform_cylinderWeierstrassProd_lower`, `norm_cylinderWeierstrassProd_mul_exp_ge`
- `exists_uniform_deriv_cylinderWeierstrassProd_lower`,
  `norm_deriv_cylinderWeierstrassProd_mul_exp_ge`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lemma 5 (`\label{estimatesg}`, `L1074`–`L1245`): `norm_cylinderWeierstrassProd_mul_exp_le`,
  `norm_cylinderWeierstrassProd_mul_exp_ge`, `norm_deriv_cylinderWeierstrassProd_mul_exp_ge`.

## Formalization notes

None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### Gaussian-Weighted Estimates for the Cylindrical Weierstrass Product (Lemma 5) -/

private lemma norm_cexp_half_sq_mul_exp_neg (α : ℝ) (z : ℂ) :
    ‖Complex.exp ((α / 2 : ℂ) * z ^ 2)‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      Real.exp (-α * z.im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1
  have hre : ((α / 2 : ℂ) * z ^ 2).re = (α / 2) * (z.re ^ 2 - z.im ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, sq]; ring
  rw [hre, Complex.sq_norm, Complex.normSq_apply]; ring

private def cylinderWeierstrassReflSeq (zSeq : ℤ → ℂ) (k : ℤ) : ℂ := -zSeq (-k - 1)

private lemma cylinderWeierstrassProd_reflSeq_neg (α : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) :
    cylinderWeierstrassProd α (cylinderWeierstrassReflSeq zSeq) (-z) =
      cylinderWeierstrassProd α zSeq z := by
  have hpos : ∀ n : ℕ, cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) n =
      cylinderWeierstrassNegTerm zSeq z n := fun n ↦ by
    rw [cylinderWeierstrassPosTerm_def, cylinderWeierstrassNegTerm_def]
    dsimp [cylinderWeierstrassReflSeq]; congr 2; ring_nf
  have hneg : ∀ n : ℕ, cylinderWeierstrassNegTerm (cylinderWeierstrassReflSeq zSeq) (-z) n =
      cylinderWeierstrassPosTerm zSeq z n := fun n ↦ by
    rw [cylinderWeierstrassNegTerm_def, cylinderWeierstrassPosTerm_def]
    dsimp [cylinderWeierstrassReflSeq]; congr 2
    rw [show -(-(n + 1 : ℤ)) - 1 = (n : ℤ) by ring]; ring
  simp only [cylinderWeierstrassProd_eq_def, neg_sq, hpos, hneg]; ring

private lemma infDist_neg_cylinderLift_reflSeq (zSeq : ℤ → ℂ) (z : ℂ) :
    Metric.infDist (-z) (cylinderLift (Set.range (cylinderWeierstrassReflSeq zSeq))) =
      Metric.infDist z (cylinderLift (Set.range zSeq)) := by
  have hne1 : (cylinderLift (Set.range (cylinderWeierstrassReflSeq zSeq))).Nonempty :=
    ⟨cylinderWeierstrassReflSeq zSeq 0,
      mem_cylinderLift_iff.mpr
        ⟨cylinderWeierstrassReflSeq zSeq 0, Set.mem_range_self 0, 0, by simp⟩⟩
  have hne2 : (cylinderLift (Set.range zSeq)).Nonempty :=
    ⟨zSeq 0, mem_cylinderLift_iff.mpr ⟨zSeq 0, Set.mem_range_self 0, 0, by simp⟩⟩
  refine le_antisymm ((Metric.le_infDist hne2).mpr fun u hu ↦ ?_)
    ((Metric.le_infDist hne1).mpr fun u hu ↦ ?_)
  · obtain ⟨_, ⟨k, rfl⟩, m, rfl⟩ := mem_cylinderLift_iff.mp hu
    have hk : cylinderWeierstrassReflSeq zSeq (-k - 1) = -zSeq k := by
      dsimp [cylinderWeierstrassReflSeq]; rw [show -(-k - 1) - 1 = k by omega]
    have hmem : (-zSeq k : ℂ) + ((-m : ℤ) : ℂ) ∈
        cylinderLift (Set.range (cylinderWeierstrassReflSeq zSeq)) :=
      mem_cylinderLift_iff.mpr ⟨(-zSeq k : ℂ), ⟨-k - 1, hk⟩, -m, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq
      (by rw [← dist_neg_neg z]; congr 1; push_cast; ring)
  · obtain ⟨_, ⟨k, rfl⟩, m, rfl⟩ := mem_cylinderLift_iff.mp hu
    have hmem : zSeq (-k - 1) + ((-m : ℤ) : ℂ) ∈ cylinderLift (Set.range zSeq) :=
      mem_cylinderLift_iff.mpr ⟨zSeq (-k - 1), Set.mem_range_self _, -m, rfl⟩
    have heq : -(zSeq (-k - 1) + ((-m : ℤ) : ℂ)) =
        cylinderWeierstrassReflSeq zSeq k + (m : ℂ) := by
      dsimp [cylinderWeierstrassReflSeq]; push_cast; ring
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by rw [← dist_neg_neg z, heq])

private lemma norm_tprod_one_add_bounds_of_tsum_le {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun n : ι ↦ ‖f n‖)) (hsum : (∑' n : ι, ‖f n‖) ≤ 1 / 4) :
    2 / 3 ≤ ‖∏' n : ι, (1 + f n)‖ ∧ ‖∏' n : ι, (1 + f n)‖ ≤ 4 / 3 := by
  have hexp_le : Real.exp (∑' n : ι, ‖f n‖) ≤ 4 / 3 := by
    have h1 : Real.exp (∑' n : ι, ‖f n‖) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hsum
    have h2 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h3 : Real.exp (1 / 4) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    have h4 : (Real.exp (-(1 / 4 : ℝ)))⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have hsub := (TauCeti.norm_tprod_one_add_sub_one_le hf).trans (sub_le_sub_right hexp_le 1)
  have htri : 1 - ‖(∏' n : ι, (1 + f n)) - 1‖ ≤ ‖∏' n : ι, (1 + f n)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (∏' n : ι, (1 + f n))
    rw [norm_one, norm_sub_rev] at this; linarith
  exact ⟨by linarith, (TauCeti.norm_tprod_one_add_le_exp_tsum hf).trans hexp_le⟩

private def weierstrassR (α : ℝ) : ℝ := Real.exp (-(2 * Real.pi ^ 2 / α))

private lemma weierstrassR_lt_one {α : ℝ} (hα : 0 < α) : weierstrassR α < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [div_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hα])

private def weierstrassM1 (α : ℝ) : ℝ :=
  max 1 (Real.log (4 / (1 - weierstrassR α)) / (2 * Real.pi) + 1)

private lemma weierstrassM1_exp_le {α : ℝ} (hα : 0 < α) :
    Real.exp (-2 * Real.pi * weierstrassM1 α) / (1 - weierstrassR α) ≤ 1 / 4 := by
  have hr_lt := weierstrassR_lt_one hα
  have hlog : Real.log (4 / (1 - weierstrassR α)) ≤ 2 * Real.pi * weierstrassM1 α := by
    have h1 : Real.log (4 / (1 - weierstrassR α)) / (2 * Real.pi) ≤ weierstrassM1 α :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h2
  rw [div_le_iff₀ (sub_pos.mpr hr_lt)]
  have hexp_log : 4 / (1 - weierstrassR α) ≤ Real.exp (2 * Real.pi * weierstrassM1 α) := by
    calc 4 / (1 - weierstrassR α) = Real.exp (Real.log (4 / (1 - weierstrassR α))) :=
          (Real.exp_log (div_pos (by norm_num) (sub_pos.mpr hr_lt))).symm
      _ ≤ Real.exp (2 * Real.pi * weierstrassM1 α) := Real.exp_le_exp.mpr hlog
  have h2 : Real.exp (-2 * Real.pi * weierstrassM1 α) ≤ (4 / (1 - weierstrassR α))⁻¹ := by
    rw [show -2 * Real.pi * weierstrassM1 α = -(2 * Real.pi * weierstrassM1 α) by ring,
      Real.exp_neg]
    exact inv_anti₀ (div_pos (by norm_num) (sub_pos.mpr hr_lt)) hexp_log
  have hinv : (4 / (1 - weierstrassR α))⁻¹ = (1 - weierstrassR α) / 4 := by field_simp
  linarith

private lemma weierstrass_pos_tail_le_exp_div {α Q : ℝ} (hα : 0 < α)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    (z : ℂ) (K : ℕ) :
    (∑' n : {n : ℕ // n ∉ Finset.range K}, ‖cylinderWeierstrassPosTerm zSeq z n.1‖) ≤
      Real.exp (2 * Real.pi * (z.im + Q)) * weierstrassR α ^ K / (1 - weierstrassR α) := by
  have hr_pos : 0 < weierstrassR α := Real.exp_pos _; have hr_lt := weierstrassR_lt_one hα
  let e : ℕ ≃ {n : ℕ // n ∉ Finset.range K} :=
    ⟨fun m ↦ ⟨K + m, by simp⟩, fun x ↦ x.1 - K, fun m ↦ by dsimp; omega,
      fun x ↦ Subtype.ext (Nat.add_sub_of_le (not_lt.mp (Finset.mem_range.not.mp x.2)))⟩
  rw [← e.tsum_eq (fun x : {n : ℕ // n ∉ Finset.range K} ↦ ‖cylinderWeierstrassPosTerm zSeq z x.1‖)]
  calc (∑' m : ℕ, ‖cylinderWeierstrassPosTerm zSeq z (K + m)‖)
      ≤ ∑' m : ℕ, (Real.exp (2 * Real.pi * (z.im + Q)) * weierstrassR α ^ K) * weierstrassR α ^ m :=
        Summable.tsum_le_tsum
          (fun m ↦ (norm_cylinderWeierstrassPosTerm_le hα hIm z (K + m)).trans_eq
            (by dsimp [weierstrassR]; rw [pow_add]; ring))
          ((e.summable_iff (f := fun x : {n : ℕ // n ∉ Finset.range K} ↦
            ‖cylinderWeierstrassPosTerm zSeq z x.1‖)).mpr
            ((summable_norm_cylinderWeierstrassPosTerm hα hIm z).subtype _))
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _)
    _ = Real.exp (2 * Real.pi * (z.im + Q)) * weierstrassR α ^ K / (1 - weierstrassR α) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]

private lemma weierstrass_pos_tail_le_quarter {α Q : ℝ} (hα : 0 < α)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    (z : ℂ) (K : ℕ) (hK : (α / Real.pi) * (z.im + Q + weierstrassM1 α) ≤ (K : ℝ)) :
    (∑' n : {n : ℕ // n ∉ Finset.range K}, ‖cylinderWeierstrassPosTerm zSeq z n.1‖) ≤ 1 / 4 := by
  have hr_lt := weierstrassR_lt_one hα
  have hpiK : z.im + Q + weierstrassM1 α ≤ (Real.pi / α) * (K : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hK (show 0 ≤ Real.pi / α by positivity)
    rwa [show (Real.pi / α) * ((α / Real.pi) * (z.im + Q + weierstrassM1 α)) =
      z.im + Q + weierstrassM1 α by field_simp [hα.ne', Real.pi_pos.ne']] at h1
  refine (weierstrass_pos_tail_le_exp_div hα hIm z K).trans
    ((div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr_lt).le).trans (weierstrassM1_exp_le hα))
  dsimp [weierstrassR]; rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hrat : (K : ℝ) * -(2 * Real.pi ^ 2 / α) = -2 * Real.pi * ((Real.pi / α) * (K : ℝ)) := by
    field_simp [hα.ne']
  have h1 := mul_le_mul_of_nonneg_left hpiK (by positivity : 0 ≤ 2 * Real.pi); linarith

private lemma weierstrassReflSeq_im_bound {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (k : ℤ) :
    |(cylinderWeierstrassReflSeq zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q + Real.pi / α := by
  rw [cylinderWeierstrassReflSeq, Complex.neg_im]; have h1 := hIm (-k - 1)
  have hcast : ((-k - 1 : ℤ) : ℝ) = -(k : ℝ) - 1 := by push_cast; ring
  have him_eq : -(zSeq (-k - 1)).im - (Real.pi / α) * (k : ℝ) =
      -((zSeq (-k - 1)).im - (Real.pi / α) * ((-k - 1 : ℤ) : ℝ)) + Real.pi / α := by
    rw [hcast]; ring
  rw [him_eq]
  exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos (div_pos Real.pi_pos hα)]; linarith)

private lemma weierstrass_neg_comp_tail_le_quarter {α Q : ℝ} (hα : 0 < α)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    (z : ℂ) (K : ℕ)
    (hK : (α / Real.pi) * (-z.im + (Q + Real.pi / α) + weierstrassM1 α) ≤ (K : ℝ)) :
    (∑' n : {n : ℕ // n ∉ Finset.range K}, ‖cylinderWeierstrassNegTerm zSeq z n.1‖) ≤ 1 / 4 := by
  simp_rw [fun n : ℕ ↦ show cylinderWeierstrassNegTerm zSeq z n =
      cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) n by
    rw [cylinderWeierstrassNegTerm_def, cylinderWeierstrassPosTerm_def]
    dsimp [cylinderWeierstrassReflSeq]; congr 2; ring_nf]
  exact weierstrass_pos_tail_le_quarter hα (weierstrassReflSeq_im_bound hα hIm) (-z) K
    (by simpa using hK)

private lemma weierstrass_neg_full_le_quarter {α Q : ℝ} (hα : 0 < α)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    {z : ℂ} (hz : Q + Real.pi / α + weierstrassM1 α ≤ z.im) :
    (∑' n : ℕ, ‖cylinderWeierstrassNegTerm zSeq z n‖) ≤ 1 / 4 := by
  have hneg_nonpos : -z.im + (Q + Real.pi / α) + weierstrassM1 α ≤ 0 := by linarith
  let e : ℕ ≃ {n : ℕ // n ∉ Finset.range 0} :=
    ⟨fun n ↦ ⟨n, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc (∑' n : ℕ, ‖cylinderWeierstrassNegTerm zSeq z n‖)
      = ∑' x : {n : ℕ // n ∉ Finset.range 0}, ‖cylinderWeierstrassNegTerm zSeq z x.1‖ :=
        e.tsum_eq (fun x : {n : ℕ // n ∉ Finset.range 0} ↦ ‖cylinderWeierstrassNegTerm zSeq z x.1‖)
    _ ≤ 1 / 4 := weierstrass_neg_comp_tail_le_quarter hα hIm z 0
        ((mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.le Real.pi_pos.le) hneg_nonpos).trans_eq
          Nat.cast_zero.symm)

private lemma sum_range_weierstrass_quad {α : ℝ} (hα : 0 < α) (y : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range K, (2 * Real.pi * y - (2 * Real.pi ^ 2 / α) * (n : ℝ)) =
      α * y ^ 2 + (Real.pi ^ 2 / α) * (K : ℝ) -
        (Real.pi ^ 2 / α) * ((K : ℝ) - (α / Real.pi) * y) ^ 2 := by
  have hsum_nat : (∑ n ∈ Finset.range K, (n : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    have h2 : (∑ n ∈ Finset.range K, (n : ℝ)) * 2 = (K : ℝ) * ((K : ℝ) - 1) := by
      have h2' : ((∑ n ∈ Finset.range K, n) * 2 : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two K
      rcases Nat.eq_zero_or_pos K with rfl | hposK
      · simp
      · push_cast at h2'; rwa [Nat.cast_sub (Nat.succ_le_of_lt hposK), Nat.cast_one] at h2'
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    hsum_nat, nsmul_eq_mul]; field_simp [hα.ne', Real.pi_pos.ne']; ring

private lemma weierstrass_Ico_card_le {α Q M₁ y : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hM₁ : 0 ≤ M₁)
    (hy : 2 * Q + 1 ≤ y) :
    (Finset.Ico (Nat.ceil ((α / Real.pi) * (y - 2 * Q - 1)))
      (Nat.floor ((α / Real.pi) * (y + 2 * Q + M₁)) + 1)).card ≤
      Nat.ceil ((α / Real.pi) * (4 * Q + M₁ + 1)) + 2 := by
  rw [Nat.card_Ico]
  have hcf := Nat.ceil_le_floor_add_one ((α / Real.pi) * (y + 2 * Q + M₁))
  have hcm := Nat.ceil_mono (mul_le_mul_of_nonneg_left (show y - 2 * Q - 1 ≤ y + 2 * Q + M₁ by
    linarith) (show 0 ≤ α / Real.pi by positivity))
  have hle : Nat.ceil ((α / Real.pi) * (y - 2 * Q - 1)) ≤
      Nat.floor ((α / Real.pi) * (y + 2 * Q + M₁)) + 1 := by omega
  have hfl := Nat.floor_le (mul_nonneg (show 0 ≤ α / Real.pi by positivity)
    (show 0 ≤ y + 2 * Q + M₁ by linarith))
  have hhi : ((Nat.floor ((α / Real.pi) * (y + 2 * Q + M₁)) + 1 : ℕ) : ℝ) ≤
      (α / Real.pi) * (y + 2 * Q + M₁) + 1 := by rw [Nat.cast_add, Nat.cast_one]; linarith
  have hlo := Nat.le_ceil ((α / Real.pi) * (y - 2 * Q - 1))
  have hceil := Nat.le_ceil ((α / Real.pi) * (4 * Q + M₁ + 1))
  suffices (((Nat.floor ((α / Real.pi) * (y + 2 * Q + M₁)) + 1 -
      Nat.ceil ((α / Real.pi) * (y - 2 * Q - 1)) : ℕ) : ℝ)) ≤
      ((Nat.ceil ((α / Real.pi) * (4 * Q + M₁ + 1)) + 2 : ℕ) : ℝ) from Nat.cast_le.mp this
  rw [Nat.cast_sub hle]; simp only [Nat.cast_add, Nat.cast_ofNat]; linarith

private lemma weierstrass_H3_factor_bounds {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) {z : ℂ} {n : ℕ}
    (hn : n ∈ Finset.range (Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1)))) :
    1 ≤ Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi * (z.im - (zSeq n).im)) := by
  have hQ_nn : 0 ≤ Q := (abs_nonneg _).trans (hIm 0)
  have hn_lt : (n : ℝ) < (α / Real.pi) * (z.im - 2 * Q - 1) :=
    Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  have hpin : (Real.pi / α) * (n : ℝ) < z.im - 2 * Q - 1 := by
    have := mul_lt_mul_of_pos_left hn_lt (show 0 < Real.pi / α by positivity)
    rwa [show (Real.pi / α) * ((α / Real.pi) * (z.im - 2 * Q - 1)) = z.im - 2 * Q - 1 by
      field_simp [hα.ne', Real.pi_pos.ne']] at this
  have hIm_n : (zSeq n).im - (Real.pi / α) * (n : ℝ) ≤ Q := by
    simpa only [Int.cast_natCast] using (abs_le.mp (hIm n)).2
  have him : 1 ≤ z.im - (zSeq n).im := by linarith
  rw [← Real.exp_add]; refine Real.one_le_exp ?_
  have := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * Real.pi); linarith

private lemma weierstrass_H3_sum_bounds {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (y : ℝ) (K : ℕ) :
    α * y ^ 2 - (Real.pi ^ 2 / α) * ((K : ℝ) - (α / Real.pi) * y) ^ 2 -
        2 * Real.pi * Q * (K : ℝ) ≤
      (∑ n ∈ Finset.range K, 2 * Real.pi * (y - (zSeq n).im)) ∧
    (∑ n ∈ Finset.range K, 2 * Real.pi * (y - (zSeq n).im)) ≤
      α * y ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) * (K : ℝ) := by
  have hconst : 2 * Real.pi * Q * (K : ℝ) = ∑ _n ∈ Finset.range K, (2 * Real.pi * Q) := by
    simp; ring
  have hrat : ∀ n : ℕ, 2 * Real.pi * ((Real.pi / α) * (n : ℝ)) =
      (2 * Real.pi ^ 2 / α) * (n : ℝ) := fun n ↦ by field_simp [hα.ne']
  have hlo : (∑ n ∈ Finset.range K, (2 * Real.pi * y - (2 * Real.pi ^ 2 / α) * (n : ℝ))) -
      2 * Real.pi * Q * (K : ℝ) ≤ ∑ n ∈ Finset.range K, 2 * Real.pi * (y - (zSeq n).im) := by
    rw [hconst, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
    have hIm_n : (zSeq n).im - (Real.pi / α) * (n : ℝ) ≤ Q := by
      simpa only [Int.cast_natCast] using (abs_le.mp (hIm n)).2
    have h1 := mul_le_mul_of_nonneg_left hIm_n (by positivity : 0 ≤ 2 * Real.pi)
    have := hrat n; linarith
  have hhi : (∑ n ∈ Finset.range K, 2 * Real.pi * (y - (zSeq n).im)) ≤
      (∑ n ∈ Finset.range K, (2 * Real.pi * y - (2 * Real.pi ^ 2 / α) * (n : ℝ))) +
        2 * Real.pi * Q * (K : ℝ) := by
    rw [hconst, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
    have hIm_n : -Q ≤ (zSeq n).im - (Real.pi / α) * (n : ℝ) := by
      simpa only [Int.cast_natCast] using (abs_le.mp (hIm n)).1
    have h1 := mul_le_mul_of_nonneg_left hIm_n (by positivity : 0 ≤ 2 * Real.pi)
    have := hrat n; linarith
  rw [sum_range_weierstrass_quad hα y K] at hlo hhi
  have hK_nn : 0 ≤ (Real.pi ^ 2 / α) * (K : ℝ) := by positivity
  have hsq_nn : 0 ≤ (Real.pi ^ 2 / α) * ((K : ℝ) - (α / Real.pi) * y) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma weierstrass_halfPlane_split_bounds {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) {z : ℂ}
    (hz : 2 * Q + Real.pi / α + weierstrassM1 α + 2 ≤ z.im) :
    let M₁ := weierstrassM1 α
    let K_hi := Nat.floor ((α / Real.pi) * (z.im + 2 * Q + M₁)) + 1
    let K_lo := Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1))
    0 < K_lo ∧ (K_lo : ℝ) ≤ (α / Real.pi) * z.im + 1 ∧
      (Finset.Ico K_lo K_hi).card ≤ Nat.ceil ((α / Real.pi) * (4 * Q + M₁ + 1)) + 2 ∧
      ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
        Real.exp (-α * z.im ^ 2) *
          (‖∏ n ∈ Finset.range K_lo, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ *
            ‖∏ n ∈ Finset.Ico K_lo K_hi, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ *
            ‖∏' k : ℕ, (1 + cylinderWeierstrassPosTerm zSeq z (k + K_hi))‖) *
          ‖∏' n : ℕ, (1 + cylinderWeierstrassNegTerm zSeq z n)‖ ∧
      (2 / 3 ≤ ‖∏' k : ℕ, (1 + cylinderWeierstrassPosTerm zSeq z (k + K_hi))‖ ∧
       ‖∏' k : ℕ, (1 + cylinderWeierstrassPosTerm zSeq z (k + K_hi))‖ ≤ 4 / 3) ∧
      (2 / 3 ≤ ‖∏' n : ℕ, (1 + cylinderWeierstrassNegTerm zSeq z n)‖ ∧
       ‖∏' n : ℕ, (1 + cylinderWeierstrassNegTerm zSeq z n)‖ ≤ 4 / 3) := by
  intro M₁ K_hi K_lo
  have hM₁_nn : 0 ≤ weierstrassM1 α := le_trans zero_le_one (le_max_left _ _)
  have hpi_nn : 0 ≤ Real.pi / α := by positivity
  have hcf := Nat.ceil_le_floor_add_one ((α / Real.pi) * (z.im + 2 * Q + M₁))
  have hcm := Nat.ceil_mono (mul_le_mul_of_nonneg_left (show z.im - 2 * Q - 1 ≤ z.im + 2 * Q + M₁ by
    linarith) (show 0 ≤ α / Real.pi by positivity))
  have hK_lo_le_hi : K_lo ≤ K_hi := by dsimp [K_lo, K_hi]; omega
  have hKhi_ge : (α / Real.pi) * (z.im + Q + M₁) ≤ (K_hi : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (show z.im + Q + M₁ ≤ z.im + 2 * Q + M₁ by linarith)
      (show 0 ≤ α / Real.pi by positivity)
    dsimp [K_hi]; push_cast; linarith [Nat.lt_floor_add_one ((α / Real.pi) * (z.im + 2 * Q + M₁))]
  have hpos_sum := summable_norm_cylinderWeierstrassPosTerm hα hIm z
  have hz_sub_pos : 0 < z.im - 2 * Q - 1 := by linarith [hQ, hM₁_nn, hpi_nn]
  have harg_pos : 0 < (α / Real.pi) * (z.im - 2 * Q - 1) := mul_pos (by positivity) hz_sub_pos
  let e_hi : ℕ ≃ {n : ℕ // n ∉ Finset.range K_hi} :=
    ⟨fun k ↦ ⟨k + K_hi, by simp⟩, fun x ↦ x.1 - K_hi, fun k ↦ Nat.add_sub_cancel k K_hi,
      fun x ↦ Subtype.ext (Nat.sub_add_cancel (not_lt.mp (Finset.mem_range.not.mp x.2)))⟩
  have htail_pos_eq :
      (∑' k : ℕ, ‖cylinderWeierstrassPosTerm zSeq z (k + K_hi)‖) =
        ∑' n : {n : ℕ // n ∉ Finset.range K_hi}, ‖cylinderWeierstrassPosTerm zSeq z n.1‖ :=
    e_hi.tsum_eq fun x : {n : ℕ // n ∉ Finset.range K_hi} ↦ ‖cylinderWeierstrassPosTerm zSeq z x.1‖
  refine ⟨Nat.ceil_pos.mpr harg_pos, ?_, weierstrass_Ico_card_le hα hQ hM₁_nn (by linarith),
    ?_, norm_tprod_one_add_bounds_of_tsum_le
      (hpos_sum.comp_injective (add_left_injective K_hi))
      (htail_pos_eq ▸ weierstrass_pos_tail_le_quarter hα hIm z K_hi hKhi_ge),
    norm_tprod_one_add_bounds_of_tsum_le
      (summable_norm_cylinderWeierstrassNegTerm hα hIm z)
      (weierstrass_neg_full_le_quarter hα hIm (by linarith))⟩
  · have h1 : (K_lo : ℝ) < (α / Real.pi) * (z.im - 2 * Q - 1) + 1 := Nat.ceil_lt_add_one harg_pos.le
    have h2 : 0 ≤ (α / Real.pi) * (2 * Q + 1) := mul_nonneg (by positivity) (by linarith)
    have h3 : (α / Real.pi) * (z.im - 2 * Q - 1) =
        (α / Real.pi) * z.im - (α / Real.pi) * (2 * Q + 1) := by ring
    linarith
  · rw [cylinderWeierstrassProd_eq_def, norm_mul, norm_mul, mul_right_comm _ _ (Real.exp _),
      mul_right_comm _ _ (Real.exp _), norm_cexp_half_sq_mul_exp_neg,
      tprod_one_add_eq_prod_range_mul_tprod_add hpos_sum K_hi,
      ← Finset.prod_range_mul_prod_Ico _ hK_lo_le_hi, norm_mul, norm_mul]

private lemma weierstrass_H2_upper_bound {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (z : ℂ)
    {K_lo K_hi N_mid : ℕ} (hK_lo : K_lo = Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1)))
    (hcard : (Finset.Ico K_lo K_hi).card ≤ N_mid) :
    ‖∏ n ∈ Finset.Ico K_lo K_hi, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ ≤
      (1 + Real.exp (2 * Real.pi * (3 * Q + Real.pi / α + 1))) ^ N_mid := by
  let B : ℝ := 3 * Q + Real.pi / α + 1
  calc ‖∏ n ∈ Finset.Ico K_lo K_hi, (1 + cylinderWeierstrassPosTerm zSeq z n)‖
      ≤ ∏ n ∈ Finset.Ico K_lo K_hi, ‖1 + cylinderWeierstrassPosTerm zSeq z n‖ :=
        Finset.norm_prod_le _ _
    _ ≤ ∏ _n ∈ Finset.Ico K_lo K_hi, (1 + Real.exp (2 * Real.pi * B)) := by
        refine finset_prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, cylinderWeierstrassPosTerm_def, norm_neg, norm_cexp_two_pi_I_mul, sub_im]
        refine add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
        have hlo := mul_le_mul_of_nonneg_left
          ((hK_lo ▸ Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1))
          (show 0 ≤ Real.pi / α by positivity)
        rw [show (Real.pi / α) * ((α / Real.pi) * (z.im - 2 * Q - 1)) = z.im - 2 * Q - 1 by
          field_simp [hα.ne', Real.pi_pos.ne']] at hlo
        have h1 := mul_le_mul_of_nonneg_left (show z.im - (zSeq n).im ≤ B by
          have hIm_n := (abs_le.mp (hIm n)).1; simp only [Int.cast_natCast] at hIm_n
          dsimp [B]; linarith [div_nonneg Real.pi_pos.le hα.le]) (by positivity : 0 ≤ 2 * Real.pi)
        linarith
    _ ≤ (1 + Real.exp (2 * Real.pi * B)) ^ N_mid := (Finset.prod_const _).le.trans
        (pow_le_pow_right₀ (by linarith [Real.exp_pos (2 * Real.pi * B)]) hcard)

private lemma weierstrass_H3_upper_bound {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (z : ℂ)
    {K_lo : ℕ} (hK_lo : K_lo = Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1)))
    (hK_le : (K_lo : ℝ) ≤ (α / Real.pi) * z.im + 1) :
    let C₃ : ℝ := 1 + Real.exp (-2 * Real.pi)
    ‖∏ n ∈ Finset.range K_lo, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ ≤
      C₃ * Real.exp ((Real.log C₃ * (α / Real.pi)) * z.im) *
        Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) *
          ((α / Real.pi) * z.im + 1)) := by
  intro C₃
  have hQ_nn : 0 ≤ Q := (abs_nonneg _).trans (hIm 0)
  have hC3_pos : 0 < C₃ := by dsimp [C₃]; positivity
  have hC3_gt1 : 1 < C₃ := by dsimp [C₃]; linarith [Real.exp_pos (-2 * Real.pi)]
  have hbd : ‖∏ n ∈ Finset.range K_lo, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ ≤
      C₃ ^ K_lo * Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) * (K_lo : ℝ)) := by
    calc ‖∏ n ∈ Finset.range K_lo, (1 + cylinderWeierstrassPosTerm zSeq z n)‖
        ≤ ∏ n ∈ Finset.range K_lo, ‖1 + cylinderWeierstrassPosTerm zSeq z n‖ :=
          Finset.norm_prod_le _ _
      _ ≤ ∏ n ∈ Finset.range K_lo, (C₃ * Real.exp (2 * Real.pi * (z.im - (zSeq n).im))) := by
          refine finset_prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ ?_
          have h1 := weierstrass_H3_factor_bounds hα hIm (hK_lo ▸ hn)
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, cylinderWeierstrassPosTerm_def, norm_neg, norm_cexp_two_pi_I_mul, sub_im]
          dsimp [C₃]
          have hexp_eq : Real.exp (-2 * Real.pi * ((zSeq (n : ℤ)).im - z.im)) =
              Real.exp (2 * Real.pi * (z.im - (zSeq n).im)) := by congr 1; ring
          rw [hexp_eq]; linarith [Real.exp_pos (2 * Real.pi * (z.im - (zSeq n).im))]
      _ ≤ C₃ ^ K_lo * Real.exp (α * z.im ^ 2 +
            (Real.pi ^ 2 / α + 2 * Real.pi * Q) * (K_lo : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (weierstrass_H3_sum_bounds hα hIm z.im K_lo).2) (by positivity)
  have hpow : C₃ ^ K_lo ≤ C₃ * Real.exp ((Real.log C₃ * (α / Real.pi)) * z.im) := by
    rw [← Real.rpow_natCast C₃ K_lo, Real.rpow_def_of_pos hC3_pos, ← Real.exp_log hC3_pos, ←
      Real.exp_add, Real.log_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hK_le (Real.log_pos hC3_gt1).le
    linarith [show Real.log C₃ * ((α / Real.pi) * z.im + 1) =
      Real.log C₃ + Real.log C₃ * (α / Real.pi) * z.im by ring]
  have hexp2 : Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) * (K_lo : ℝ)) ≤
      Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) *
        ((α / Real.pi) * z.im + 1)) :=
    Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hK_le
      (show 0 ≤ Real.pi ^ 2 / α + 2 * Real.pi * Q by positivity)) _)
  exact hbd.trans (mul_le_mul hpow hexp2 (Real.exp_pos _).le (by positivity))

private lemma exists_halfPlane_weierstrass_upper_bound {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) :
    ∃ (Y₀ C_hi γ_hi : ℝ), 2 ≤ Y₀ ∧ 0 < C_hi ∧ 0 < γ_hi ∧
      ∀ (zSeq : ℤ → ℂ), (∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) →
        ∀ z : ℂ, Y₀ ≤ z.im →
          ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
            C_hi * Real.exp (γ_hi * z.im) := by
  let M₁ : ℝ := weierstrassM1 α; let Y₀ : ℝ := max (2 * Q + Real.pi / α + M₁ + 2) 2
  let N_mid : ℕ := Nat.ceil ((α / Real.pi) * (4 * Q + M₁ + 1)) + 2
  let C₃ : ℝ := 1 + Real.exp (-2 * Real.pi)
  have hlogC3 : 0 < Real.log C₃ :=
    Real.log_pos (by dsimp [C₃]; linarith [Real.exp_pos (-2 * Real.pi)])
  let C_mid : ℝ := (1 + Real.exp (2 * Real.pi * (3 * Q + Real.pi / α + 1))) ^ N_mid
  let C_hi : ℝ := (4 / 3) * (4 / 3) * C_mid * C₃ * Real.exp ((Real.pi ^ 2 / α) + 2 * Real.pi * Q)
  let γ_hi : ℝ :=
    Real.log C₃ * (α / Real.pi) + (Real.pi ^ 2 / α + 2 * Real.pi * Q) * (α / Real.pi) + 1
  refine ⟨Y₀, C_hi, γ_hi, le_max_right _ _, by dsimp [C_hi, C_mid, C₃]; positivity,
    by dsimp [γ_hi]; positivity, fun zSeq hIm z hz ↦ ?_⟩
  obtain ⟨_, hK_lo_le, hcard_le, hsplit, hH1_bd, hneg_bd⟩ :=
    weierstrass_halfPlane_split_bounds hα hQ hIm ((le_max_left _ _).trans hz)
  have hH2 := weierstrass_H2_upper_bound hα hIm z rfl hcard_le
  have hH3 := weierstrass_H3_upper_bound hα hIm z rfl hK_lo_le
  have hCmid_nn : 0 ≤ (1 + Real.exp (2 * Real.pi * (3 * Q + Real.pi / α + 1))) ^ N_mid := by
    positivity
  rw [hsplit]; simp only [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hH3 (mul_le_mul hH2
    (mul_le_mul hH1_bd.2 hneg_bd.2 (by positivity) (by positivity))
    (by positivity) hCmid_nn)
    (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
  have hexp_all :
      Real.exp (-α * z.im ^ 2) *
        (Real.exp ((Real.log C₃ * (α / Real.pi)) * z.im) *
          Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) *
            ((α / Real.pi) * z.im + 1))) ≤
      Real.exp ((Real.pi ^ 2 / α) + 2 * Real.pi * Q) * Real.exp (γ_hi * z.im) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hz_nn : 0 ≤ z.im := (le_trans (by norm_num) (le_max_right _ _)).trans hz
    have hid : -α * z.im ^ 2 + ((Real.log C₃ * (α / Real.pi)) * z.im +
        (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) * ((α / Real.pi) * z.im + 1))) + z.im =
        ((Real.pi ^ 2 / α) + 2 * Real.pi * Q) + γ_hi * z.im := by dsimp [γ_hi]; ring
    linarith
  calc Real.exp (-α * z.im ^ 2) *
        (C₃ * Real.exp ((Real.log C₃ * (α / Real.pi)) * z.im) *
          Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) *
            ((α / Real.pi) * z.im + 1)) *
          ((1 + Real.exp (2 * Real.pi * (3 * Q + Real.pi / α + 1))) ^ N_mid * (4 / 3 * (4 / 3))))
      = ((4 / 3) * (4 / 3) * C_mid * C₃) *
          (Real.exp (-α * z.im ^ 2) *
            (Real.exp ((Real.log C₃ * (α / Real.pi)) * z.im) *
              Real.exp (α * z.im ^ 2 + (Real.pi ^ 2 / α + 2 * Real.pi * Q) *
                ((α / Real.pi) * z.im + 1)))) := by dsimp [C_mid]; ring
    _ ≤ ((4 / 3) * (4 / 3) * C_mid * C₃) *
          (Real.exp ((Real.pi ^ 2 / α) + 2 * Real.pi * Q) * Real.exp (γ_hi * z.im)) :=
        mul_le_mul_of_nonneg_left hexp_all (by dsimp [C_mid, C₃]; positivity)
    _ = C_hi * Real.exp (γ_hi * z.im) := by dsimp [C_hi]; ring

/-- Uniform Gaussian-weighted upper bound across all sequences `zSeq` with imaginary-part deviation
`|Im(zSeq k) - (π / α) k| ≤ Q`. -/
lemma exists_uniform_cylinderWeierstrassProd_upper {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) :
    ∃ C₁ > 0, ∃ γ_plus > 0, ∀ {zSeq : ℤ → ℂ},
      (∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) →
      ∀ z : ℂ, ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        C₁ * Real.exp (γ_plus * |z.im|) := by
  let Q' : ℝ := Q + Real.pi / α
  obtain ⟨Y₀, C_hi, γ_hi, _, hC_hi, hγ_hi, hupper⟩ :=
    exists_halfPlane_weierstrass_upper_bound hα (show 0 ≤ Q' by dsimp [Q']; positivity)
  let B₀ : ℝ := Real.exp (2 * Real.pi * (Y₀ + Q')) / (1 - weierstrassR α)
  refine ⟨max C_hi (Real.exp B₀ * Real.exp B₀), lt_of_lt_of_le hC_hi (le_max_left _ _),
    γ_hi, hγ_hi, fun {zSeq} hIm z ↦ ?_⟩
  have hIm' : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q' := fun k ↦
    (hIm k).trans (le_add_of_nonneg_right (by positivity))
  by_cases hz_pos : Y₀ ≤ z.im
  · have h1 := hupper zSeq hIm' z hz_pos; rw [← abs_of_nonneg (show 0 ≤ z.im by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C_hi _) (Real.exp_pos _).le)
  · by_cases hz_neg : Y₀ ≤ (-z).im
    · have h1 := hupper (cylinderWeierstrassReflSeq zSeq) (weierstrassReflSeq_im_bound hα hIm)
        (-z) hz_neg
      rw [cylinderWeierstrassProd_reflSeq_neg, norm_neg,
        show (-z).im = |z.im| by rw [neg_im, abs_of_neg (by simp at hz_neg; linarith)]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C_hi _) (Real.exp_pos _).le)
    · push Not at hz_pos hz_neg; simp only [neg_im] at hz_neg
      have hr_lt := weierstrassR_lt_one hα
      let e0 : ℕ ≃ {n : ℕ // n ∉ Finset.range 0} :=
        ⟨fun n ↦ ⟨n, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hpos_sum : (∑' n : ℕ, ‖cylinderWeierstrassPosTerm zSeq z n‖) ≤ B₀ := by
        calc (∑' n : ℕ, ‖cylinderWeierstrassPosTerm zSeq z n‖)
            = ∑' x : {n : ℕ // n ∉ Finset.range 0}, ‖cylinderWeierstrassPosTerm zSeq z x.1‖ :=
              e0.tsum_eq fun x ↦ ‖cylinderWeierstrassPosTerm zSeq z x.1‖
          _ ≤ Real.exp (2 * Real.pi * (z.im + Q)) * weierstrassR α ^ 0 / (1 - weierstrassR α) :=
              weierstrass_pos_tail_le_exp_div hα hIm z 0
          _ ≤ B₀ := by
              rw [pow_zero, mul_one]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by
                  dsimp [Q']; linarith [show 0 ≤ Real.pi / α by positivity])
                  (by positivity))) (sub_pos.mpr hr_lt).le
      have hneg_sum : (∑' n : ℕ, ‖cylinderWeierstrassNegTerm zSeq z n‖) ≤ B₀ := by
        simp_rw [fun n : ℕ ↦ show cylinderWeierstrassNegTerm zSeq z n =
            cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) n by
          rw [cylinderWeierstrassNegTerm_def, cylinderWeierstrassPosTerm_def]
          dsimp [cylinderWeierstrassReflSeq]; congr 2; ring_nf]
        calc (∑' n : ℕ, ‖cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) n‖)
            = ∑' x : {n : ℕ // n ∉ Finset.range 0},
                ‖cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) x.1‖ :=
              e0.tsum_eq fun x ↦
                ‖cylinderWeierstrassPosTerm (cylinderWeierstrassReflSeq zSeq) (-z) x.1‖
          _ ≤ Real.exp (2 * Real.pi * ((-z).im + (Q + Real.pi / α))) * weierstrassR α ^ 0 /
                (1 - weierstrassR α) :=
              weierstrass_pos_tail_le_exp_div hα (weierstrassReflSeq_im_bound hα hIm) (-z) 0
          _ ≤ B₀ := by
              rw [pow_zero, mul_one, neg_im]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by dsimp [Q']; linarith) (by positivity)))
                (sub_pos.mpr hr_lt).le
      rw [cylinderWeierstrassProd_eq_def, norm_mul, norm_mul, mul_right_comm _ _ (Real.exp _),
        mul_right_comm _ _ (Real.exp _), norm_cexp_half_sq_mul_exp_neg]
      refine (mul_le_mul (mul_le_mul (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg z.im)))
        ((TauCeti.norm_tprod_one_add_le_exp_tsum
          (summable_norm_cylinderWeierstrassPosTerm hα hIm z)).trans (Real.exp_le_exp.mpr hpos_sum))
        (norm_nonneg _) zero_le_one)
        ((TauCeti.norm_tprod_one_add_le_exp_tsum
          (summable_norm_cylinderWeierstrassNegTerm hα hIm z)).trans (Real.exp_le_exp.mpr hneg_sum))
        (norm_nonneg _) (by positivity)).trans ?_
      rw [one_mul, ← Real.exp_add]
      exact (le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg hγ_hi.le (abs_nonneg z.im)))).trans
        (mul_le_mul_of_nonneg_right (le_max_right C_hi (Real.exp (B₀ + B₀))) (Real.exp_pos _).le)

/-- **Lemma 5 (upper bound, `\label{estimatesg}`, `L1078`–`L1080`)**: Gaussian-weighted upper
bound `‖G z‖ exp (-(α/2) ‖z‖²) ≤ C₁ exp (γ⁺ |Im z|)`. -/
theorem norm_cylinderWeierstrassProd_mul_exp_le {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) :
    ∃ C₁ > 0, ∃ γ_plus > 0, ∀ z : ℂ,
      ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        C₁ * Real.exp (γ_plus * |z.im|) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  obtain ⟨C₁, hC₁, γ_plus, hγ, hbound⟩ := exists_uniform_cylinderWeierstrassProd_upper hZ'.1 hZ'.2.1
  exact ⟨C₁, hC₁, γ_plus, hγ, hbound (fun k ↦ (hZ'.2.2 k).2)⟩

private lemma infDist_cylinderLift_le_half_add_abs_im (zSeq : ℤ → ℂ) (k₀ : ℤ) (z : ℂ) :
    Metric.infDist z (cylinderLift (Set.range zSeq)) ≤ 1 / 2 + |(zSeq k₀).im - z.im| := by
  let m₀ : ℤ := round (zSeq k₀ - z).re
  calc Metric.infDist z (cylinderLift (Set.range zSeq))
      ≤ dist z (zSeq k₀ + ((-m₀ : ℤ) : ℂ)) := Metric.infDist_le_dist_of_mem
        (mem_cylinderLift_iff.mpr ⟨zSeq k₀, Set.mem_range_self k₀, -m₀, rfl⟩)
    _ ≤ |((zSeq k₀ - z) - (m₀ : ℂ)).re| + |((zSeq k₀ - z) - (m₀ : ℤ) : ℂ).im| := by
        rw [dist_comm, dist_eq_norm, show zSeq k₀ + ((-m₀ : ℤ) : ℂ) - z =
          (zSeq k₀ - z) - (m₀ : ℂ) by push_cast; ring]; exact Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / 2 + |(zSeq k₀).im - z.im| := by
        have hre : |((zSeq k₀ - z) - (m₀ : ℂ)).re| ≤ 1 / 2 := by
          simp only [sub_re, intCast_re, m₀]; exact abs_sub_round _
        simp only [sub_im, intCast_im, sub_zero]; linarith

private lemma finset_prod_min_cexp_pos_le (s : Finset ℕ) (zSeq : ℤ → ℂ) (z : ℂ) :
    (∏ n ∈ s, min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq n - z))‖
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq n))‖) ≤
      ‖∏ n ∈ s, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ := by
  rw [norm_prod]
  refine finset_prod_le_prod_nonneg s (fun _ _ ↦ le_min (norm_nonneg _) (norm_nonneg _))
    fun n _ ↦ ?_
  rw [cylinderWeierstrassPosTerm_def, ← sub_eq_add_neg]; exact min_le_left _ _

private lemma finset_prod_min_cexp_neg_le (s : Finset ℕ) (zSeq : ℤ → ℂ) (z : ℂ) :
    (∏ n ∈ s, min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq (-(n + 1 : ℤ)) - z))‖
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq (-(n + 1 : ℤ))))‖) ≤
      ‖∏ n ∈ s, (1 + cylinderWeierstrassNegTerm zSeq z n)‖ := by
  rw [norm_prod]
  refine finset_prod_le_prod_nonneg s (fun _ _ ↦ le_min (norm_nonneg _) (norm_nonneg _))
    fun n _ ↦ ?_
  rw [cylinderWeierstrassNegTerm_def, ← sub_eq_add_neg]; exact min_le_right _ _

private lemma finite_weierstrass_prod_lower_bound {c₀ δ D_max : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hcexp : ∀ u : ℂ,
      c₀ * min 1 ‖u - (round u.re : ℂ)‖ ≤ ‖1 - Complex.exp (2 * Real.pi * Complex.I * u)‖)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hD : 1 ≤ D_max) {zSeq : ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range zSeq)))
    (hmod1 : ∀ k₁ k₂ : ℤ, ∀ m : ℤ, zSeq k₁ - zSeq k₂ = (m : ℂ) → k₁ = k₂)
    (s : Finset ℤ) (z : ℂ) (hd_le : Metric.infDist z (cylinderLift (Set.range zSeq)) ≤ D_max) :
    ((c₀ * (δ / 4)) ^ (s.card + 1) / D_max) *
      Metric.infDist z (cylinderLift (Set.range zSeq)) ≤
      ∏ k ∈ s, min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq k))‖ := by
  have hsep_pair := Metric.isUniformlyDiscreteWith_iff.mp hsep
  let d : ℝ := Metric.infDist z (cylinderLift (Set.range zSeq)); let ρ : ℝ := c₀ * (δ / 4)
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg (x := z) (s := cylinderLift (Set.range zSeq))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]; exact (mul_le_of_le_one_left (by positivity) hc₀1).trans (by linarith)
  have hcexp_min : ∀ k : ℤ, c₀ * min 1 ‖(zSeq k - z) - (round (zSeq k - z).re : ℂ)‖ ≤
      min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq k))‖ := fun k ↦ by
    refine le_min (hcexp (zSeq k - z)) ?_
    have h1 := hcexp (z - zSeq k)
    have hnorm_le : ‖(zSeq k - z) - (round (zSeq k - z).re : ℂ)‖ ≤
        ‖(z - zSeq k) - (round (z - zSeq k).re : ℂ)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, intCast_re, intCast_im, sub_zero]
      have hre_le : |(zSeq k - z).re - (round (zSeq k - z).re : ℝ)| ≤
          |(z - zSeq k).re - (round (z - zSeq k).re : ℝ)| :=
        (round_le (zSeq k - z).re (-round (z - zSeq k).re)).trans_eq
          (by rw [← abs_neg]; congr 1; simp [sub_re]; ring)
      have hre_sq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hre_le
      simp only [sub_re, sq] at hre_sq
      have him_sq : ((zSeq k).im - z.im) * ((zSeq k).im - z.im) =
          (z.im - (zSeq k).im) * (z.im - (zSeq k).im) := by ring
      nlinarith [abs_nonneg ((zSeq k).re - z.re - (round ((zSeq k).re - z.re) : ℝ)),
        abs_nonneg (z.re - (zSeq k).re - (round (z.re - (zSeq k).re) : ℝ)),
        abs_mul_abs_self ((zSeq k).re - z.re - (round ((zSeq k).re - z.re) : ℝ)),
        abs_mul_abs_self (z.re - (zSeq k).re - (round (z.re - (zSeq k).re) : ℝ))]
    exact (mul_le_mul_of_nonneg_left (min_le_min_left 1 hnorm_le) hc₀.le).trans h1
  let pt : ℤ → ℂ := fun k ↦ zSeq k + ((-round (zSeq k - z).re : ℤ) : ℂ)
  have hpt_mem : ∀ k : ℤ, pt k ∈ cylinderLift (Set.range zSeq) := fun k ↦
    mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, -round (zSeq k - z).re, rfl⟩
  have hpt_dist : ∀ k : ℤ, dist z (pt k) = ‖(zSeq k - z) - (round (zSeq k - z).re : ℂ)‖ :=
    fun k ↦ by rw [dist_comm, dist_eq_norm]; congr 1; dsimp [pt]; push_cast; ring
  have hd_le_pt : ∀ k : ℤ, d ≤ ‖(zSeq k - z) - (round (zSeq k - z).re : ℂ)‖ := fun k ↦
    (hpt_dist k) ▸ Metric.infDist_le_dist_of_mem (hpt_mem k)
  have hfac_half : ∀ k : ℤ, δ / 2 ≤ ‖(zSeq k - z) - (round (zSeq k - z).re : ℂ)‖ →
      ρ ≤ min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq k))‖ := fun k hk ↦
    (mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith)) hc₀.le).trans (hcexp_min k)
  have htail_step : ρ ^ (s.card + 1) / D_max * d ≤ ρ ^ s.card := by
    calc ρ ^ (s.card + 1) / D_max * d = ρ ^ s.card * (ρ * (d / D_max)) := by rw [pow_succ]; ring
      _ ≤ ρ ^ s.card := mul_le_of_le_one_right (pow_nonneg hρ_pos.le _)
          ((mul_le_of_le_one_left (div_nonneg hd_nn (by linarith)) hρ_le1).trans
            ((div_le_one (by linarith)).mpr hd_le))
  let f : ℤ → ℝ := fun k ↦ min ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq k))‖
  change ρ ^ (s.card + 1) / D_max * d ≤ ∏ k ∈ s, f k
  by_cases hex : ∃ k₀ ∈ s, ‖(zSeq k₀ - z) - (round (zSeq k₀ - z).re : ℂ)‖ < δ / 2
  · obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hex
    have hfac_k₀ : ρ * d ≤ f k₀ := by
      have h1 : d ≤ min 1 ‖(zSeq k₀ - z) - (round (zSeq k₀ - z).re : ℂ)‖ :=
        le_min ((hd_le_pt k₀).trans (hk₀_lt.le.trans (by linarith))) (hd_le_pt k₀)
      have hρ_le : ρ ≤ c₀ := by dsimp [ρ]; exact mul_le_of_le_one_right hc₀.le (by linarith)
      exact (mul_le_mul hρ_le h1 hd_nn hc₀.le).trans (hcexp_min k₀)
    have hfac_other : ∀ k ∈ s.erase k₀, ρ ≤ f k := fun k hk ↦ by
      refine hfac_half k ?_
      have hne_pt : pt k ≠ pt k₀ := fun heq ↦ (Finset.mem_erase.mp hk).1 (hmod1 k k₀
        (-round (zSeq k₀ - z).re - -round (zSeq k - z).re) (by
          dsimp [pt] at heq; push_cast at heq ⊢; linear_combination heq))
      have hsep_pt := hsep_pair.2 (pt k) (hpt_mem k) (pt k₀) (hpt_mem k₀) hne_pt
      have htri := dist_triangle (pt k) z (pt k₀)
      rw [dist_comm (pt k) z, hpt_dist k, hpt_dist k₀] at htri; linarith
    have hprod_other : ρ ^ (s.erase k₀).card ≤ ∏ k ∈ s.erase k₀, f k := by
      rw [← Finset.prod_const]
      exact finset_prod_le_prod_nonneg _ (fun _ _ ↦ hρ_pos.le) hfac_other
    calc ρ ^ (s.card + 1) / D_max * d = (ρ * d) * ρ ^ s.card * (1 / D_max) := by rw [pow_succ]; ring
      _ ≤ (ρ * d) * ρ ^ (s.erase k₀).card * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ_le1 Finset.card_erase_le)
            (mul_nonneg hρ_pos.le hd_nn))
          ((div_le_one (by linarith)).mpr hD) (by positivity)
          (mul_nonneg (mul_nonneg hρ_pos.le hd_nn) (pow_nonneg hρ_pos.le _))
      _ ≤ f k₀ * ∏ k ∈ s.erase k₀, f k := by
          rw [mul_one]; exact mul_le_mul hfac_k₀ hprod_other (pow_nonneg hρ_pos.le _)
            (le_min (norm_nonneg _) (norm_nonneg _))
      _ = ∏ k ∈ s, f k := Finset.mul_prod_erase s f hk₀_mem
  · push Not at hex
    refine htail_step.trans ((Finset.prod_const _).symm.trans_le ?_)
    exact finset_prod_le_prod_nonneg s (fun _ _ ↦ hρ_pos.le) (fun k hk ↦ hfac_half k (hex k hk))

private lemma weierstrass_H3_lower_bound {α Q : ℝ} (hα : 0 < α) {zSeq : ℤ → ℂ}
    (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (z : ℂ)
    {K_lo : ℕ} (hK_lo : K_lo = Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1)))
    (hK_le : (K_lo : ℝ) ≤ (α / Real.pi) * z.im + 1)
    (_harg_nn : 0 ≤ (α / Real.pi) * (z.im - 2 * Q - 1)) :
    let c₃ : ℝ := 1 - Real.exp (-2 * Real.pi)
    let C_quad : ℝ := (Real.pi ^ 2 / α) * ((α / Real.pi) * (2 * Q + 1) + 1) ^ 2
    c₃ * Real.exp (-|Real.log c₃| * ((α / Real.pi) * z.im)) *
      Real.exp (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1)) ≤
      ‖∏ n ∈ Finset.range K_lo, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ := by
  intro c₃ C_quad
  have hc₃_pos : 0 < c₃ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hc₃_le1 : c₃ ≤ 1 := by dsimp [c₃]; linarith [Real.exp_pos (-2 * Real.pi)]
  have hQ_nn : 0 ≤ Q := (abs_nonneg _).trans (hIm 0)
  have hc3_pow : c₃ * Real.exp (-|Real.log c₃| * ((α / Real.pi) * z.im)) ≤ c₃ ^ K_lo := by
    rw [← Real.rpow_natCast c₃ K_lo, Real.rpow_def_of_pos hc₃_pos, ← Real.exp_log hc₃_pos,
      ← Real.exp_add, Real.log_exp]
    refine Real.exp_le_exp.mpr ?_
    have habs_log : Real.log c₃ = -|Real.log c₃| := by
      rw [abs_of_nonpos (Real.log_nonpos hc₃_pos.le hc₃_le1), neg_neg]
    have h1 := mul_le_mul_of_nonpos_left hK_le (neg_nonpos.mpr (abs_nonneg (Real.log c₃)))
    have h2 : Real.log c₃ * (K_lo : ℝ) = -|Real.log c₃| * (K_lo : ℝ) :=
      congrArg (· * (K_lo : ℝ)) habs_log
    linarith [show -|Real.log c₃| * ((α / Real.pi) * z.im + 1) =
      -|Real.log c₃| + -|Real.log c₃| * ((α / Real.pi) * z.im) by ring]
  have hdiff_abs : |(K_lo : ℝ) - (α / Real.pi) * z.im| ≤ (α / Real.pi) * (2 * Q + 1) + 1 := by
    have hceil_ge : (α / Real.pi) * z.im - (α / Real.pi) * (2 * Q + 1) ≤ (K_lo : ℝ) := by
      have := hK_lo ▸ Nat.le_ceil ((α / Real.pi) * (z.im - 2 * Q - 1))
      linarith [show (α / Real.pi) * (z.im - 2 * Q - 1) =
        (α / Real.pi) * z.im - (α / Real.pi) * (2 * Q + 1) by ring]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hsub : -((α / Real.pi) * (2 * Q + 1) + 1) = -((α / Real.pi) * (2 * Q + 1)) - 1 := by ring
      linarith [hsub]
    · linarith [show 0 ≤ (α / Real.pi) * (2 * Q + 1) by positivity]
  have hsq_le : (Real.pi ^ 2 / α) * ((K_lo : ℝ) - (α / Real.pi) * z.im) ^ 2 ≤ C_quad := by
    dsimp [C_quad]
    have h1 : |(K_lo : ℝ) - (α / Real.pi) * z.im| ^ 2 ≤ ((α / Real.pi) * (2 * Q + 1) + 1) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff_abs
    rw [sq_abs] at h1; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hexp_le : Real.exp (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1)) ≤
      Real.exp (∑ n ∈ Finset.range K_lo, 2 * Real.pi * (z.im - (zSeq n).im)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hK_le (show 0 ≤ 2 * Real.pi * Q by positivity)
    linarith [(weierstrass_H3_sum_bounds hα hIm z.im K_lo).1]
  refine (mul_le_mul hc3_pow hexp_le (Real.exp_pos _).le (pow_nonneg hc₃_pos.le _)).trans ?_
  rw [Real.exp_sum]; nth_rw 1 [← Finset.card_range K_lo]; rw [← Finset.prod_const]
  refine (Finset.prod_mul_distrib.symm.trans_le ?_).trans_eq (norm_prod _ _).symm
  refine finset_prod_le_prod_nonneg _ (fun _ _ ↦ mul_nonneg hc₃_pos.le (Real.exp_nonneg _))
    fun n hn ↦ ?_
  have h1 := weierstrass_H3_factor_bounds hα hIm (hK_lo ▸ hn)
  have htri := norm_sub_norm_le (cylinderWeierstrassPosTerm zSeq z n) (-1)
  rw [sub_neg_eq_add, add_comm, norm_neg, norm_one] at htri
  rw [cylinderWeierstrassPosTerm_def, norm_neg, norm_cexp_two_pi_I_mul, sub_im] at htri
  have h2 : -2 * Real.pi * ((zSeq n).im - z.im) = 2 * Real.pi * (z.im - (zSeq n).im) := by ring
  rw [h2] at htri
  calc c₃ * Real.exp (2 * Real.pi * (z.im - (zSeq n).im))
      = Real.exp (2 * Real.pi * (z.im - (zSeq n).im)) -
          Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi * (z.im - (zSeq n).im)) := by
        dsimp [c₃]; ring
    _ ≤ Real.exp (2 * Real.pi * (z.im - (zSeq n).im)) - 1 := sub_le_sub_left h1 _
    _ ≤ ‖1 + cylinderWeierstrassPosTerm zSeq z n‖ := by
        simpa [cylinderWeierstrassPosTerm_def] using htri

private lemma exists_halfPlane_weierstrass_lower_bound {α Q δ : ℝ}
    (hα : 0 < α) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (Y₀ c_lo γ_lo : ℝ), 2 ≤ Y₀ ∧ 0 < c_lo ∧ 0 < γ_lo ∧
      ∀ (zSeq : ℤ → ℂ), (∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) →
        Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range zSeq)) →
        (∀ k₁ k₂ : ℤ, ∀ m : ℤ, zSeq k₁ - zSeq k₂ = (m : ℂ) → k₁ = k₂) →
        ∀ z : ℂ, Y₀ ≤ z.im →
          c_lo * Real.exp (-γ_lo * z.im) * Metric.infDist z (cylinderLift (Set.range zSeq)) ≤
            ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  obtain ⟨c₀, hc₀, hc₀1, hcexp⟩ := norm_one_sub_cexp_two_pi_I_ge
  let M₁ : ℝ := weierstrassM1 α; let Y₀ : ℝ := max (2 * Q + Real.pi / α + M₁ + 2) 2
  let N_mid : ℕ := Nat.ceil ((α / Real.pi) * (4 * Q + M₁ + 1)) + 2
  let D_mid : ℝ := 3 * Q + M₁ + Real.pi / α + 2
  have hD_pos : 0 < D_mid := by dsimp [D_mid, M₁, weierstrassM1]; positivity
  let c₃ : ℝ := 1 - Real.exp (-2 * Real.pi)
  have hc₃_pos : 0 < c₃ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  let C_quad : ℝ := (Real.pi ^ 2 / α) * ((α / Real.pi) * (2 * Q + 1) + 1) ^ 2
  let c_H2 : ℝ := (c₀ * (δ / 4)) ^ (N_mid + 1) / D_mid
  have hc_H2 : 0 < c_H2 := div_pos (pow_pos (by positivity) _) hD_pos
  let c_lo : ℝ := (2 / 3) * (2 / 3) * c_H2 * c₃ * Real.exp (-C_quad - 2 * Real.pi * Q)
  let γ_lo : ℝ := |Real.log c₃| * (α / Real.pi) + 2 * Real.pi * Q * (α / Real.pi) + 1
  refine ⟨Y₀, c_lo, γ_lo, le_max_right _ _, by dsimp [c_lo]; positivity, by positivity, ?_⟩
  intro zSeq hIm hsep hmod1 z hz
  have hz_ge : 2 * Q + Real.pi / α + M₁ + 2 ≤ z.im := (le_max_left _ _).trans hz
  obtain ⟨hK_lo_pos, hK_lo_le, hcard_le, hsplit, hH1_bd, hneg_bd⟩ :=
    weierstrass_halfPlane_split_bounds hα hQ hIm hz_ge
  let K_hi : ℕ := Nat.floor ((α / Real.pi) * (z.im + 2 * Q + M₁)) + 1
  let K_lo : ℕ := Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1))
  have hM1_ge : 1 ≤ M₁ := le_max_left _ _
  have hz_im_ge : 2 * Q + Real.pi / α + M₁ + 2 ≤ z.im := hz_ge
  have harg_nn : 0 ≤ (α / Real.pi) * (z.im - 2 * Q - 1) :=
    mul_nonneg (by positivity) (by linarith [show 0 ≤ Real.pi / α by positivity])
  have hd_le_D : Metric.infDist z (cylinderLift (Set.range zSeq)) ≤ D_mid := by
    let n₀ : ℕ := K_lo - 1
    have hn₀_lt : (n₀ : ℝ) < (α / Real.pi) * (z.im - 2 * Q - 1) :=
      Nat.lt_ceil.mp (Nat.sub_lt hK_lo_pos zero_lt_one)
    have hn₀_ge : (α / Real.pi) * (z.im - 2 * Q - 1) - 1 ≤ (n₀ : ℝ) := by
      have h1 : (α / Real.pi) * (z.im - 2 * Q - 1) ≤ (K_lo : ℝ) := Nat.le_ceil _
      have h3 : (n₀ : ℝ) = (K_lo : ℝ) - 1 := by
        dsimp [n₀]; rw [Nat.cast_sub hK_lo_pos, Nat.cast_one]
      linarith
    have hrat : (Real.pi / α) * ((α / Real.pi) * (z.im - 2 * Q - 1)) = z.im - 2 * Q - 1 := by
      field_simp [hα.ne', Real.pi_pos.ne']
    have him_n₀ := abs_le.mp (hIm (n₀ : ℤ)); simp only [Int.cast_natCast] at him_n₀
    have hlo_pi := mul_le_mul_of_nonneg_left hn₀_ge (show 0 ≤ Real.pi / α by positivity)
    have hhi_pi := mul_le_mul_of_nonneg_left hn₀_lt.le (show 0 ≤ Real.pi / α by positivity)
    rw [show (Real.pi / α) * ((α / Real.pi) * (z.im - 2 * Q - 1) - 1) =
      z.im - 2 * Q - 1 - Real.pi / α by linear_combination hrat] at hlo_pi
    rw [hrat] at hhi_pi
    have habs_im : |(zSeq (n₀ : ℤ)).im - z.im| ≤ 3 * Q + 1 + Real.pi / α :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (infDist_cylinderLift_le_half_add_abs_im zSeq (n₀ : ℤ) z).trans
      (by dsimp [D_mid]; linarith)
  have hH2_lo : c_H2 * Metric.infDist z (cylinderLift (Set.range zSeq)) ≤
      ‖∏ n ∈ Finset.Ico K_lo K_hi, (1 + cylinderWeierstrassPosTerm zSeq z n)‖ := by
    let sZ : Finset ℤ := (Finset.Ico K_lo K_hi).image (fun n : ℕ ↦ (n : ℤ))
    have hfin_lo := finite_weierstrass_prod_lower_bound hc₀ hc₀1 hcexp hδ hδ1
      (by dsimp [D_mid]; linarith [div_pos Real.pi_pos hα]) hsep hmod1 sZ z hd_le_D
    rw [Finset.prod_image (fun a _ b _ h ↦ Nat.cast_injective h)] at hfin_lo
    have hpow_le : (c₀ * (δ / 4)) ^ (N_mid + 1) ≤ (c₀ * (δ / 4)) ^ (sZ.card + 1) :=
      pow_le_pow_of_le_one (by positivity)
        ((mul_le_of_le_one_left (by positivity) hc₀1).trans (by linarith))
        (Nat.add_le_add_right (Finset.card_image_le.trans hcard_le) 1)
    exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hD_pos.le)
      Metric.infDist_nonneg).trans hfin_lo).trans (finset_prod_min_cexp_pos_le _ zSeq z)
  have hH3_exp := weierstrass_H3_lower_bound hα hIm z rfl hK_lo_le harg_nn
  dsimp only at hH3_exp
  have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  rw [hsplit]
  have hexp_le : Real.exp (-C_quad - 2 * Real.pi * Q +
      -(|Real.log c₃| * (α / Real.pi) + 2 * Real.pi * Q * (α / Real.pi) + 1) * z.im) ≤
      Real.exp (-α * z.im ^ 2 + (-|Real.log c₃| * ((α / Real.pi) * z.im) +
        (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hid : -C_quad - 2 * Real.pi * Q +
        -(|Real.log c₃| * (α / Real.pi) + 2 * Real.pi * Q * (α / Real.pi) + 1) * z.im =
        -α * z.im ^ 2 + (-|Real.log c₃| * ((α / Real.pi) * z.im) +
          (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1))) - z.im := by ring
    linarith [show (2 : ℝ) ≤ Y₀ from le_max_right _ _]
  calc c_lo * Real.exp (-γ_lo * z.im) * Metric.infDist z (cylinderLift (Set.range zSeq))
      = ((2 / 3) * (2 / 3) * c_H2 * c₃) *
          Real.exp (-C_quad - 2 * Real.pi * Q +
            -(|Real.log c₃| * (α / Real.pi) + 2 * Real.pi * Q * (α / Real.pi) + 1) * z.im) *
          Metric.infDist z (cylinderLift (Set.range zSeq)) := by
            dsimp [c_lo, γ_lo]; rw [Real.exp_add]; ring
    _ ≤ Real.exp (-α * z.im ^ 2) *
          ((c₃ * Real.exp (-|Real.log c₃| * ((α / Real.pi) * z.im)) *
            Real.exp (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1))) *
            (c_H2 * Metric.infDist z (cylinderLift (Set.range zSeq))) * (2 / 3)) * (2 / 3) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (2 / 3) * (2 / 3) * c_H2 * c₃))
          (Metric.infDist_nonneg (x := z) (s := cylinderLift (Set.range zSeq)))
        refine hstep.trans_eq ?_
        simp only [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
        dsimp only [K_hi, K_lo, M₁] at hH1_bd hH2_lo hH3_exp ⊢
        have hprod12 :
            (c₃ * Real.exp (-|Real.log c₃| * ((α / Real.pi) * z.im)) *
              Real.exp (α * z.im ^ 2 - C_quad - 2 * Real.pi * Q * ((α / Real.pi) * z.im + 1))) *
              (c_H2 * Metric.infDist z (cylinderLift (Set.range zSeq))) ≤
            ‖∏ n ∈ Finset.range (Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1))),
              (1 + cylinderWeierstrassPosTerm zSeq z n)‖ *
            ‖∏ n ∈ Finset.Ico (Nat.ceil ((α / Real.pi) * (z.im - 2 * Q - 1)))
              (Nat.floor ((α / Real.pi) * (z.im + 2 * Q + weierstrassM1 α)) + 1),
              (1 + cylinderWeierstrassPosTerm zSeq z n)‖ :=
          mul_le_mul hH3_exp hH2_lo (mul_nonneg hc_H2.le Metric.infDist_nonneg) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hprod12 hH1_bd.1
          (by positivity) (by positivity)) (Real.exp_pos _).le) hneg_bd.1 h23 (by positivity)

/-- Uniform distance-weighted Gaussian lower bound across `δ`-separated sequences `zSeq`
satisfying `|Im(zSeq k) - (π / α) k| ≤ Q` and `zSeq k₁ - zSeq k₂ = m → k₁ = k₂`. -/
lemma exists_uniform_cylinderWeierstrassProd_lower {α Q δ : ℝ}
    (hα : 0 < α) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c₁ > 0, ∃ γ_minus > 0, ∀ {zSeq : ℤ → ℂ},
      (∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range zSeq)) →
      (∀ k₁ k₂ : ℤ, ∀ m : ℤ, zSeq k₁ - zSeq k₂ = (m : ℂ) → k₁ = k₂) →
      ∀ z : ℂ,
        c₁ * Real.exp (-γ_minus * |z.im|) * Metric.infDist z (cylinderLift (Set.range zSeq)) ≤
          ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  obtain ⟨c₀, hc₀, hc₀1, hcexp⟩ := norm_one_sub_cexp_two_pi_I_ge
  let Q' : ℝ := Q + Real.pi / α
  obtain ⟨Y₀, c_hi, γ_hi, hY₀2, hc_hi, hγ_hi, hlower⟩ :=
    exists_halfPlane_weierstrass_lower_bound hα (show 0 ≤ Q' by dsimp [Q']; positivity) hδ hδ1
  let M₁ : ℝ := weierstrassM1 α; let N_K : ℕ := Nat.ceil ((α / Real.pi) * (Y₀ + Q' + M₁)) + 1
  let D_K : ℝ := 2 + Y₀ + Q; have hDK_pos : 0 < D_K := by dsimp [D_K]; linarith
  let c_band : ℝ :=
    Real.exp (-α * Y₀ ^ 2) * (2 / 3) * (2 / 3) * ((c₀ * (δ / 4)) ^ (2 * N_K + 1) / D_K)
  refine ⟨min c_hi c_band, lt_min hc_hi (by dsimp [c_band]; positivity), γ_hi, hγ_hi, ?_⟩
  intro zSeq hIm hsep hmod1 z
  have hIm' : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q' := fun k ↦
    (hIm k).trans (le_add_of_nonneg_right (by positivity))
  by_cases hz_pos : Y₀ ≤ z.im
  · have h1 := hlower zSeq hIm' hsep hmod1 z hz_pos
    rw [← abs_of_nonneg (show 0 ≤ z.im by linarith)] at h1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.exp_pos _).le) Metric.infDist_nonneg).trans h1
  · by_cases hz_neg : Y₀ ≤ (-z).im
    · have hsep_refl : Metric.IsUniformlyDiscreteWith δ
          (cylinderLift (Set.range (cylinderWeierstrassReflSeq zSeq))) := by
        rw [Metric.isUniformlyDiscreteWith_iff] at hsep ⊢
        refine ⟨hsep.1, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
        obtain ⟨_, ⟨k₁, rfl⟩, m₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
        obtain ⟨_, ⟨k₂, rfl⟩, m₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
        dsimp [cylinderWeierstrassReflSeq] at hne ⊢
        have h1 := hsep.2 _ (mem_cylinderLift_iff.mpr
            ⟨zSeq (-k₁ - 1), Set.mem_range_self _, -m₁, rfl⟩)
          _ (mem_cylinderLift_iff.mpr ⟨zSeq (-k₂ - 1), Set.mem_range_self _, -m₂, rfl⟩)
          (fun h ↦ hne (by push_cast at h ⊢; linear_combination -h))
        rw [dist_eq_norm, ← norm_neg (zSeq (-k₁ - 1) + ((-m₁ : ℤ) : ℂ) - _)] at h1
        rwa [dist_eq_norm, show -zSeq (-k₁ - 1) + (m₁ : ℂ) - (-zSeq (-k₂ - 1) + (m₂ : ℂ)) =
          -(zSeq (-k₁ - 1) + ((-m₁ : ℤ) : ℂ) - (zSeq (-k₂ - 1) + ((-m₂ : ℤ) : ℂ))) by
            push_cast; ring]
      have hmod_refl : ∀ k₁ k₂ : ℤ, ∀ m : ℤ,
          cylinderWeierstrassReflSeq zSeq k₁ - cylinderWeierstrassReflSeq zSeq k₂ = (m : ℂ) →
            k₁ = k₂ := fun k₁ k₂ m hm ↦ by
        dsimp [cylinderWeierstrassReflSeq] at hm
        have := hmod1 (-k₂ - 1) (-k₁ - 1) m (by linear_combination hm); omega
      have h1 := hlower (cylinderWeierstrassReflSeq zSeq) (weierstrassReflSeq_im_bound hα hIm)
        hsep_refl hmod_refl (-z) hz_neg
      rw [cylinderWeierstrassProd_reflSeq_neg, infDist_neg_cylinderLift_reflSeq, norm_neg,
        show (-z).im = |z.im| by rw [neg_im, abs_of_neg (by simp at hz_neg; linarith)]] at h1
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.exp_pos _).le) Metric.infDist_nonneg).trans h1
    · push Not at hz_pos hz_neg; simp only [neg_im] at hz_neg
      let m_z : ℤ := ⌊z.re⌋; let z' : ℂ := z - (m_z : ℂ)
      have hz'_im : z'.im = z.im := by simp [z']
      have hprod_eq : ‖cylinderWeierstrassProd α zSeq z'‖ * Real.exp (-(α / 2) * ‖z'‖ ^ 2) =
          ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
        simpa [z'] using (norm_mul_exp_add_int_of_isCylinderQuasiPeriodic
          (isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw α zSeq) z' m_z).symm
      have hinf_eq : Metric.infDist z' (cylinderLift (Set.range zSeq)) =
          Metric.infDist z (cylinderLift (Set.range zSeq)) := by
        have hne_lift : (cylinderLift (Set.range zSeq)).Nonempty :=
          ⟨zSeq 0, mem_cylinderLift_iff.mpr ⟨zSeq 0, Set.mem_range_self 0, 0, by simp⟩⟩
        refine le_antisymm ((Metric.le_infDist hne_lift).mpr fun u hu ↦ ?_)
          ((Metric.le_infDist hne_lift).mpr fun u hu ↦ ?_)
        · obtain ⟨w, hw, m, rfl⟩ := mem_cylinderLift_iff.mp hu
          exact (Metric.infDist_le_dist_of_mem
            (mem_cylinderLift_iff.mpr ⟨w, hw, m - m_z, rfl⟩)).trans_eq
            (by simp only [dist_eq_norm, z']; congr 1; push_cast; ring)
        · obtain ⟨w, hw, m, rfl⟩ := mem_cylinderLift_iff.mp hu
          exact (Metric.infDist_le_dist_of_mem
            (mem_cylinderLift_iff.mpr ⟨w, hw, m + m_z, rfl⟩)).trans_eq
            (by simp only [dist_eq_norm, z']; congr 1; push_cast; ring)
      rw [← hprod_eq, ← hinf_eq]
      have hd_le_DK : Metric.infDist z' (cylinderLift (Set.range zSeq)) ≤ D_K := by
        have hz0_im : |(zSeq 0).im| ≤ Q := by simpa using hIm 0
        have hz'_abs_im : |z'.im| ≤ Y₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (infDist_cylinderLift_le_half_add_abs_im zSeq 0 z').trans
          (by dsimp [D_K]; linarith [abs_sub (zSeq 0).im z'.im])
      have hpos_sum := summable_norm_cylinderWeierstrassPosTerm hα hIm z'
      have hneg_sum := summable_norm_cylinderWeierstrassNegTerm hα hIm z'
      have hNK_gt : (α / Real.pi) * (Y₀ + Q' + M₁) ≤ (N_K : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [N_K]; push_cast; linarith)
      let e_nk : ℕ ≃ {n : ℕ // n ∉ Finset.range N_K} :=
        ⟨fun k ↦ ⟨k + N_K, by simp⟩, fun x ↦ x.1 - N_K, fun k ↦ Nat.add_sub_cancel k N_K,
          fun x ↦ Subtype.ext (by
            have := not_lt.mp (Finset.mem_range.not.mp x.2); dsimp; omega)⟩
      have hpos_tail := (norm_tprod_one_add_bounds_of_tsum_le
        (hpos_sum.comp_injective (add_left_injective N_K))
        ((e_nk.tsum_eq (fun x : {n : ℕ // n ∉ Finset.range N_K} ↦
          ‖cylinderWeierstrassPosTerm zSeq z' x.1‖)).trans_le
          (weierstrass_pos_tail_le_quarter hα hIm z' N_K
            ((mul_le_mul_of_nonneg_left (by
              dsimp [Q', M₁]; linarith [hz_pos, show 0 ≤ Real.pi / α by positivity])
              (by positivity)).trans hNK_gt)))).1
      have hneg_tail := (norm_tprod_one_add_bounds_of_tsum_le
        (hneg_sum.comp_injective (add_left_injective N_K))
        ((e_nk.tsum_eq (fun x : {n : ℕ // n ∉ Finset.range N_K} ↦
          ‖cylinderWeierstrassNegTerm zSeq z' x.1‖)).trans_le
          (weierstrass_neg_comp_tail_le_quarter hα hIm z' N_K
            ((mul_le_mul_of_nonneg_left (by
              dsimp [Q', M₁]; linarith [hz_neg, show 0 ≤ Real.pi / α by positivity])
              (by positivity)).trans hNK_gt)))).1
      let s_pos : Finset ℤ := (Finset.range N_K).image (fun n : ℕ ↦ (n : ℤ))
      let s_neg : Finset ℤ := (Finset.range N_K).image (fun n : ℕ ↦ -(n + 1 : ℤ))
      have hdisj : Disjoint s_pos s_neg := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp hk1
        obtain ⟨n₂, _, h2⟩ := Finset.mem_image.mp hk2; omega
      have hfin := finite_weierstrass_prod_lower_bound hc₀ hc₀1 hcexp hδ hδ1
        (by dsimp [D_K]; linarith) hsep hmod1 (s_pos ∪ s_neg) z' hd_le_DK
      rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ Nat.cast_injective h),
        Finset.prod_image (fun a _ b _ h ↦ by omega)] at hfin
      have hcard_all : (s_pos ∪ s_neg).card ≤ 2 * N_K := (Finset.card_union_le _ _).trans
        ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp; omega))
      have hpow_le : (c₀ * (δ / 4)) ^ (2 * N_K + 1) ≤ (c₀ * (δ / 4)) ^ ((s_pos ∪ s_neg).card + 1) :=
        pow_le_pow_of_le_one (by positivity)
          ((mul_le_of_le_one_left (by positivity) hc₀1).trans (by linarith))
          (Nat.add_le_add_right hcard_all 1)
      have hfin_both : ((c₀ * (δ / 4)) ^ (2 * N_K + 1) / D_K) *
            Metric.infDist z' (cylinderLift (Set.range zSeq)) ≤
          ‖∏ n ∈ Finset.range N_K, (1 + cylinderWeierstrassPosTerm zSeq z' n)‖ *
          ‖∏ n ∈ Finset.range N_K, (1 + cylinderWeierstrassNegTerm zSeq z' n)‖ :=
        ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hDK_pos.le)
          Metric.infDist_nonneg).trans hfin).trans
          (mul_le_mul (finset_prod_min_cexp_pos_le _ zSeq z')
            (finset_prod_min_cexp_neg_le _ zSeq z')
            (Finset.prod_nonneg fun _ _ ↦ le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      rw [cylinderWeierstrassProd_eq_def, norm_mul, norm_mul, mul_right_comm _ _ (Real.exp _),
        mul_right_comm _ _ (Real.exp _), norm_cexp_half_sq_mul_exp_neg,
        tprod_one_add_eq_prod_range_mul_tprod_add hpos_sum N_K,
        tprod_one_add_eq_prod_range_mul_tprod_add hneg_sum N_K, norm_mul, norm_mul, ← hz'_im]
      have hexp_band : Real.exp (-α * Y₀ ^ 2) ≤ Real.exp (-α * z'.im ^ 2) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
        rw [← sq_abs z'.im]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
        (Real.exp_pos _).le (by positivity)) Metric.infDist_nonneg).trans ?_
      rw [mul_one, show c_band * Metric.infDist z' (cylinderLift (Set.range zSeq)) =
        Real.exp (-α * Y₀ ^ 2) * (((c₀ * (δ / 4)) ^ (2 * N_K + 1) / D_K) *
          Metric.infDist z' (cylinderLift (Set.range zSeq))) * ((2 / 3) * (2 / 3)) by
            dsimp [c_band]; ring]
      refine (mul_le_mul (mul_le_mul hexp_band hfin_both
        (mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) hDK_pos.le) Metric.infDist_nonneg)
        (Real.exp_pos _).le) (mul_le_mul hpos_tail hneg_tail (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)

/-- **Lemma 5 (lower bound, `\label{estimatesg}`, `L1082`–`L1085`)**: Gaussian-weighted lower
bound `c₁ exp (-γ⁻ |Im z|) infDist z (cylinderLift (range zSeq)) ≤ ‖G z‖ exp (-(α/2) ‖z‖²)`. -/
theorem norm_cylinderWeierstrassProd_mul_exp_ge {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq) :
    ∃ c₁ > 0, ∃ γ_minus > 0, ∀ z : ℂ,
      c₁ * Real.exp (-γ_minus * |z.im|) * Metric.infDist z (cylinderLift (Set.range zSeq)) ≤
        ‖cylinderWeierstrassProd α zSeq z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  obtain ⟨_, δ, hδ_ud⟩ := (isCylinderSeparated_def _).mp hsep
  have hδ := (Metric.isUniformlyDiscreteWith_iff.mp hδ_ud).1
  have hδ'_ud : Metric.IsUniformlyDiscreteWith (min δ 1) (cylinderLift (Set.range zSeq)) :=
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨lt_min hδ zero_lt_one, fun u hu v hv hne ↦
      (min_le_left δ 1).trans ((Metric.isUniformlyDiscreteWith_iff.mp hδ_ud).2 u hu v hv hne)⟩
  have hmod1 : ∀ k₁ k₂ : ℤ, ∀ m : ℤ, zSeq k₁ - zSeq k₂ = (m : ℂ) → k₁ = k₂ := fun k₁ k₂ m hm ↦ by
    have h1 := (hZ'.2.2 k₁).1; have h2 := (hZ'.2.2 k₂).1
    have hm0 : m = 0 := by
      have hre : (m : ℝ) = (zSeq k₁).re - (zSeq k₂).re := by simpa using congrArg Complex.re hm.symm
      have : (-1 : ℤ) < m ∧ m < (1 : ℤ) :=
        ⟨by exact_mod_cast (by linarith [h1.1, h2.2] : (-1 : ℝ) < m),
         by exact_mod_cast (by linarith [h1.2, h2.1] : (m : ℝ) < 1)⟩; omega
    subst hm0; simp only [Int.cast_zero, sub_eq_zero] at hm; exact hinj hm
  obtain ⟨c₁, hc₁, γ_minus, hγ, hbound⟩ := exists_uniform_cylinderWeierstrassProd_lower
    hZ'.1 hZ'.2.1 (lt_min hδ zero_lt_one) (min_le_right δ 1)
  exact ⟨c₁, hc₁, γ_minus, hγ, hbound (fun k ↦ (hZ'.2.2 k).2) hδ'_ud hmod1⟩

/-- Uniform Gaussian-weighted derivative lower bound across `δ`-separated sequences `zSeq`
satisfying `IsUniformlyCloseToStripLattice α Q zSeq`. -/
lemma exists_uniform_deriv_cylinderWeierstrassProd_lower {α Q δ : ℝ}
    (hα : 0 < α) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c₁ > 0, ∃ γ_minus > 0, ∀ {zSeq : ℤ → ℂ},
      IsUniformlyCloseToStripLattice α Q zSeq →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range zSeq)) →
      Function.Injective zSeq →
      ∀ n : ℤ, c₁ * Real.exp (-γ_minus * |(zSeq n).im|) ≤
        ‖deriv (cylinderWeierstrassProd α zSeq) (zSeq n)‖ *
          Real.exp (-(α / 2) * ‖zSeq n‖ ^ 2) := by
  obtain ⟨c₁, hc₁, γ_minus, hγ, hbound⟩ := exists_uniform_cylinderWeierstrassProd_lower hα hQ hδ hδ1
  refine ⟨c₁, hc₁, γ_minus, hγ, fun {zSeq} hZ hδ_ud hinj n ↦ ?_⟩
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  have hsep_pair := Metric.isUniformlyDiscreteWith_iff.mp hδ_ud
  have hmod1 : ∀ k₁ k₂ : ℤ, ∀ m : ℤ, zSeq k₁ - zSeq k₂ = (m : ℂ) → k₁ = k₂ := fun k₁ k₂ m hm ↦ by
    have h1 := (hZ'.2.2 k₁).1; have h2 := (hZ'.2.2 k₂).1
    have hm0 : m = 0 := by
      have hre : (m : ℝ) = (zSeq k₁).re - (zSeq k₂).re := by simpa using congrArg Complex.re hm.symm
      have : (-1 : ℤ) < m ∧ m < (1 : ℤ) :=
        ⟨by exact_mod_cast (by linarith [h1.1, h2.2] : (-1 : ℝ) < m),
         by exact_mod_cast (by linarith [h1.2, h2.1] : (m : ℝ) < 1)⟩; omega
    subst hm0; simp only [Int.cast_zero, sub_eq_zero] at hm; exact hinj hm
  have hlower := hbound (fun k ↦ (hZ'.2.2 k).2) hδ_ud hmod1
  have hG_diff := differentiable_cylinderWeierstrassProd hZ
  have hzn_mem : zSeq n ∈ cylinderLift (Set.range zSeq) :=
    mem_cylinderLift_iff.mpr ⟨zSeq n, Set.mem_range_self n, 0, by simp⟩
  have hG_zero : cylinderWeierstrassProd α zSeq (zSeq n) = 0 :=
    (cylinderWeierstrassProd_eq_zero_iff hZ (zSeq n)).mpr hzn_mem
  have hd : Tendsto (fun w : ℂ ↦ ‖cylinderWeierstrassProd α zSeq w‖ * ‖w - zSeq n‖⁻¹)
      (𝓝[≠] (zSeq n)) (𝓝 ‖deriv (cylinderWeierstrassProd α zSeq) (zSeq n)‖) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hG_diff (zSeq n)).hasDerivAt).norm).congr fun w ↦ by
      rw [slope_def_field, hG_zero, sub_zero, norm_div, div_eq_mul_inv]
  have hexp : Tendsto (fun w : ℂ ↦ Real.exp (-(α / 2) * ‖w‖ ^ 2))
      (𝓝[≠] (zSeq n)) (𝓝 (Real.exp (-(α / 2) * ‖zSeq n‖ ^ 2))) :=
    ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((continuous_norm.tendsto _).pow 2))).mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto (fun w : ℂ ↦ c₁ * Real.exp (-γ_minus * |w.im|))
      (𝓝[≠] (zSeq n)) (𝓝 (c₁ * Real.exp (-γ_minus * |(zSeq n).im|))) :=
    (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((continuous_abs.tendsto _).comp
        (Complex.continuous_im.tendsto _))))).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs ((hd.mul hexp).congr fun w ↦ mul_right_comm _ _ _) ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (zSeq n) (half_pos hsep_pair.1))
    {zSeq n}] with w ⟨hw_ball, hw_ne⟩
  have hinf_eq : Metric.infDist w (cylinderLift (Set.range zSeq)) = ‖w - zSeq n‖ := by
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hzn_mem).trans_eq (dist_eq_norm _ _))
      ((Metric.le_infDist ⟨zSeq n, hzn_mem⟩).mpr fun u hu ↦ ?_)
    by_cases hun : u = zSeq n
    · subst hun; rw [dist_eq_norm]
    · have h1 := hsep_pair.2 u hu (zSeq n) hzn_mem hun
      have h2 := dist_triangle u w (zSeq n)
      rw [dist_comm u w] at h2; rw [mem_ball] at hw_ball
      simp only [dist_eq_norm] at h1 h2 hw_ball ⊢; linarith
  have h1 := hlower w; rw [hinf_eq] at h1
  exact (le_mul_inv_iff₀ (norm_sub_pos_iff.mpr hw_ne)).mpr h1

/-- **Lemma 5 (derivative lower bound, `\label{estimatesg}`, `L1087`–`L1091`)**: Gaussian-weighted
lower bound on `‖deriv (cylinderWeierstrassProd α zSeq) (zSeq n)‖` at separated nodes. -/
theorem norm_deriv_cylinderWeierstrassProd_mul_exp_ge {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq) :
    ∃ c₁ > 0, ∃ γ_minus > 0, ∀ n : ℤ,
      c₁ * Real.exp (-γ_minus * |(zSeq n).im|) ≤
        ‖deriv (cylinderWeierstrassProd α zSeq) (zSeq n)‖ *
          Real.exp (-(α / 2) * ‖zSeq n‖ ^ 2) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  obtain ⟨_, δ, hδ_ud⟩ := (isCylinderSeparated_def _).mp hsep
  have hδ := (Metric.isUniformlyDiscreteWith_iff.mp hδ_ud).1
  have hδ'_ud : Metric.IsUniformlyDiscreteWith (min δ 1) (cylinderLift (Set.range zSeq)) :=
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨lt_min hδ zero_lt_one, fun u hu v hv hne ↦
      (min_le_left δ 1).trans ((Metric.isUniformlyDiscreteWith_iff.mp hδ_ud).2 u hu v hv hne)⟩
  obtain ⟨c₁, hc₁, γ_minus, hγ, hbound⟩ := exists_uniform_deriv_cylinderWeierstrassProd_lower
    hZ'.1 hZ'.2.1 (lt_min hδ zero_lt_one) (min_le_right δ 1)
  exact ⟨c₁, hc₁, γ_minus, hγ, hbound hZ hδ'_ud hinj⟩

end Papers.arxiv_2412_21094
