module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04000.Foundations
public import Papers.arxiv_2411_04000.OperatorCoefficientBounds
public import Papers.arxiv_2411_04000.WeightSequences
public import Papers.arxiv_2411_04000.ShiftedDiskBohr

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Applications of Refined Weighted Bohr Inequalities on Shifted Disks

This module formalizes in Lean under standard Lean axioms Applications (i)–(iii) from Subsection
3.1 (`main.tex` lines 970–1002) of Ahammed and Ahamed (`arXiv:2411.04000v1`), together with the
corrected parameter regimes, closed-form remainders, sharpness theorems, and counterexamples
documenting printed oversights.

## Main declarations

* Application (i): `refined_bohr_shiftedDisk_p_one`, `exists_refined_bohr_shiftedDisk_p_one_gt`,
  `exists_counterexample_app1_p_two_mu_one_finTwo`, `refined_bohr_shiftedDisk_p_two`,
  `bohr_shiftedDisk_p_two_mu_zero`, `exists_refined_bohr_shiftedDisk_p_two_gt`.
* Application (ii): `refinedBohrTerm_zero_evenGeomWeightSeq`,
  `exists_refinedBohrTerm_zero_evenGeomWeightSeq_gt`, `tsum_norm_mul_evenGeomWeightSeq_eq`,
  `exists_counterexample_app2_unconstrained_mu`, `refined_bohr_shiftedDisk_evenGeom`,
  `bohr_shiftedDisk_evenGeom_mu_zero`, `exists_refined_bohr_shiftedDisk_evenGeom_gt`,
  `refined_bohr_shiftedDisk_evenPower`, `bohr_shiftedDisk_evenPower_mu_zero`,
  `exists_refined_bohr_shiftedDisk_evenPower_gt`.
* Application (iii): `oddShiftedBohrRadius`, `printedOddShiftedBohrRadius_lt`,
  `refinedBohrTerm_zero_oddGeomWeightSeq`, `refinedBohrTerm_zero_oddPowerWeightSeq`,
  `tsum_norm_mul_oddGeomWeightSeq_eq`, `exists_counterexample_app3_unconstrained_mu`,
  `refined_bohr_shiftedDisk_oddGeom`, `bohr_shiftedDisk_oddGeom_mu_zero`,
  `exists_refined_bohr_shiftedDisk_oddGeom_gt`, `refined_bohr_shiftedDisk_oddPower`,
  `bohr_shiftedDisk_oddPower_mu_zero`, `exists_refined_bohr_shiftedDisk_oddPower_gt`,
  `refined_bohr_shiftedDisk_holds_between_printed_and_actual_odd_radius`.
-/

public section

namespace Papers.arxiv_2411_04000

open Filter Finset Metric Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace Real

section Helpers

private lemma tsum_geom_eq (f : ℕ → ℝ) {c q S : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ k, f k = c * q ^ k) (hS : c / (1 - q) = S) : Summable f ∧ ∑' k, f k = S := by
  have h : f = fun k ↦ c * q ^ k := funext hf
  subst h
  exact ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left c, by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv, hS]⟩

private lemma evenGeom_even (n : ℕ) (r : ℝ) : evenGeomWeightSeq (2 * n) r = r ^ (2 * n) := by
  simp [evenGeomWeightSeq_def]

private lemma oddGeom_even_succ (n : ℕ) (r : ℝ) : oddGeomWeightSeq (2 * (n + 1)) r = 0 := by
  simp [oddGeomWeightSeq_def, show ¬ Odd (2 * (n + 1)) by rintro ⟨_, h⟩; omega]

private lemma oddGeom_odd (n : ℕ) (r : ℝ) : oddGeomWeightSeq (2 * n + 1) r = r ^ (2 * n + 1) := by
  simp [oddGeomWeightSeq_def, show Odd (2 * n + 1) from ⟨n, rfl⟩]

private lemma tsum_parity_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) {φ : ℕ → ℝ → ℝ} {r : ℝ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hout : ∀ k ∉ Set.range g, φ (1 + k) r = 0) :
    ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * φ (1 + k) r =
      ∑' n : ℕ, ‖maclaurinCoeff f (1 + g n)‖ * φ (1 + g n) r :=
  (hg.tsum_eq (Function.support_subset_iff'.mpr fun k hk ↦ by rw [hout k hk, mul_zero])).symm

private lemma weightTailSum_parity_geom {φ : ℕ → ℝ → ℝ} {N : ℕ} {c r : ℝ} (hr2 : r ^ 2 < 1)
    {g : ℕ → ℕ} (hg : Function.Injective g) (hout : ∀ k ∉ Set.range g, φ (N + k) r = 0)
    (hin : ∀ j, φ (N + g j) r = c * (r ^ 2) ^ j) :
    weightTailSum φ N r = c / (1 - r ^ 2) := by
  have hgeom : HasSum (fun j : ℕ ↦ c * (r ^ 2) ^ j) (c / (1 - r ^ 2)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left c
  exact ((hg.hasSum_iff hout).mp (hgeom.congr_fun fun j ↦ hin j)).tsum_eq

private lemma refined_shiftedDisk_m_zero_of_root {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    (hφ0 : ∀ t, φ 0 t = 1) {T : ℝ → ℝ} (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, weightTailSum φ 1 t = T t)
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hposT : ∀ t ∈ Set.Ico (0 : ℝ) R, (2 / (p * (1 + γ))) * T t ≤ 1)
    (hrootT : 1 = (2 / (p * (1 + γ))) * T R)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) R) (hμ_nn : 0 ≤ μ r) {S : ℝ}
    (hS : Summable (fun k : ℕ ↦ φ (2 * (k + 1)) r + 2 * weightTailSum φ (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (φ (2 * (k + 1)) r + 2 * weightTailSum φ (2 * (k + 1) + 1) r) = S)
    (hμ_cond : μ r = 0 ∨
      μ r / (1 + γ) ^ 2 * S ≤ (p / 2 - T r / (1 + γ)) + p * (2 - p) / 4) :
    ‖maclaurinCoeff f 0‖ ^ p + (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * φ (1 + k) r) +
        μ r * refinedBohrTerm f 0 φ r ≤ 1 := by
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hR.2⟩
  have hmain := refined_weighted_bohr_shiftedDisk_le_of_root hγ0 hγ1 hp hφ hR
    (fun t ht ↦ by rw [zero_add, hT t ⟨ht.1, ht.2.trans hR.2⟩, hφ0 t]; exact hposT t ht)
    (by rw [zero_add, hT R ⟨hR.1.le, hR.2⟩, hφ0 R]; exact hrootT)
    hf (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) ha₀ hr hμ_nn <| hμ_cond.imp_right fun hle ↦ by
      refine ⟨by simpa only [zero_add, add_comm 1] using hS.1, ?_⟩
      rw [show ∑' k : ℕ, (φ (2 * (0 + 1 + k)) r + 2 * weightTailSum φ (2 * (0 + 1 + k) + 1) r) =
          S from by simpa only [zero_add, add_comm 1] using hS.2, zero_add, hT r hr_Ico, hφ0 r]
      simpa only [mul_one, one_div_mul_eq_div] using hle
  simpa only [hφ0 r, one_mul, zero_add] using hmain

private lemma exists_refined_shiftedDisk_m_zero_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hφ0 : φ 0 r = 1) (hμ_nn : 0 ≤ μ r)
    (hgt : 1 + γ < (2 / p) * weightTailSum φ 1 r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p + (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * φ (1 + k) r) +
        μ r * refinedBohrTerm f 0 φ r := by
  obtain ⟨f, a₀, hf, _, ha0_lt, ha0_eq, hviol⟩ :=
    exists_refined_weighted_bohr_shiftedDisk_gt (H := H) (μ := μ) hγ0 hγ1 hp (Or.inl rfl)
      hφ hr hμ_nn (by rwa [hφ0, mul_one, zero_add])
  rw [hφ0, one_mul, zero_add] at hviol
  exact ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩

private lemma shiftedMoebius_props {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnitBallHolomorphicOn (shiftedDisk γ) (shiftedMoebiusOp (H := ℂ) γ γ) ∧
      shiftedMoebiusOp (H := ℂ) γ γ 0 = 0 ∧
      maclaurinCoeff (shiftedMoebiusOp (H := ℂ) γ γ) 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      ‖maclaurinCoeff (shiftedMoebiusOp (H := ℂ) γ γ) 1‖ = 1 / (1 + γ) := by
  let f : ℂ → ℂ →L[ℂ] ℂ := shiftedMoebiusOp γ γ
  have hγ_abs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ1⟩
  have hf := isUnitBallHolomorphicOn_shiftedMoebiusOp (H := ℂ) hγ1 hγ_abs
  have hf0 : maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [show f = shiftedMoebiusOp γ γ from rfl, maclaurinCoeff_shiftedMoebiusOp_zero,
      sub_self, zero_div, Complex.ofReal_zero]
  have hf0_val : f 0 = 0 := by rw [← maclaurinCoeff_zero f, hf0, zero_smul ℂ]
  have h1γ : 0 < 1 + γ := by linarith
  have h1mγ : 1 - γ ≠ 0 := by linarith
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith
  have hc1 : ‖maclaurinCoeff f 1‖ = 1 / (1 + γ) := by
    rw [show maclaurinCoeff f 1 = _ from maclaurinCoeff_shiftedMoebiusOp_succ hγ0 hγ1 hγ_abs 0,
      pow_zero, mul_one, norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
      ContinuousLinearMap.norm_id, mul_one, norm_neg,
      Complex.norm_of_nonneg (div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (sq_nonneg _)),
      ← sq]
    field_simp [h1γ.ne', h1mγ, h1γ2]; ring
  exact ⟨hf, hf0_val, hf0, hc1⟩

private lemma pos_tsum_maclaurin {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ →L[ℂ] ℂ} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) (idx exp : ℕ → ℕ)
    (c : ℝ) {q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℕ → ℝ)
    (hw : ∀ n, w n = c * q ^ n) (h0 : 0 < ‖maclaurinCoeff f (idx 0)‖ ^ exp 0 * w 0) :
    0 < ∑' n : ℕ, ‖maclaurinCoeff f (idx n)‖ ^ exp n * w n := by
  have hs : Summable (fun n : ℕ ↦ ‖maclaurinCoeff f (idx n)‖ ^ exp n * w n) :=
    Summable.of_nonneg_of_le (fun n ↦ by rw [hw n]; positivity)
      (fun n ↦ by
        rw [hw n]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _)
          (hf.norm_maclaurinCoeff_le_one (ball_zero_one_subset_shiftedDisk hγ0 hγ1) _)))
      ((summable_geometric_of_lt_one hq0 hq1).mul_left c)
  exact h0.trans_le (hs.le_tsum 0 fun k _ ↦ by rw [hw k]; positivity)

private lemma exists_mu_const_gt_pair {p a b lin : ℝ} (ha : 0 < a) (hb : 0 < b) (hlin : 0 ≤ lin) :
    ∃ μ : ℝ → ℝ, ContinuousOn μ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ t) ∧
      ∀ r, 1 < (0 : ℝ) ^ p + lin + μ r * a ∧ 1 < (0 : ℝ) ^ p + lin + μ r * b := by
  let M : ℝ := min a b
  have hM : 0 < M := lt_min ha hb
  refine ⟨fun _ ↦ 2 / M, continuousOn_const, fun _ _ ↦ div_nonneg zero_le_two hM.le, fun _ ↦ ?_⟩
  have ha2 : 2 ≤ (2 / M) * a := (div_mul_cancel₀ 2 hM.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg zero_le_two hM.le))
  have hb2 : 2 ≤ (2 / M) * b := (div_mul_cancel₀ 2 hM.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg zero_le_two hM.le))
  have h0p : 0 ≤ (0 : ℝ) ^ p := Real.rpow_nonneg le_rfl p
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Section 1: Application (i) (`φ_n(r) = r^n`, `m = 0`) -/

section ApplicationI

private lemma geom_mu_series_sum {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦
        geomWeightSeq (2 * (k + 1)) r + 2 * weightTailSum geomWeightSeq (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (geomWeightSeq (2 * (k + 1)) r +
          2 * weightTailSum geomWeightSeq (2 * (k + 1) + 1) r) = r ^ 2 / (1 - r) ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 1 - r ≠ 0 := by linarith [hr.2]
  have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
  refine tsum_geom_eq _ (sq_nonneg r) hr2 (c := r ^ 2 * (1 + r) / (1 - r)) (fun k ↦ ?_) ?_
  · rw [weightTailSum_geomWeightSeq _ hr, geomWeightSeq_apply, pow_succ,
      show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]; field_simp [h1r]; ring
  · rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; field_simp [h1r, h1pr]

private lemma geom_root_cond {γ p : ℝ} (hγ0 : 0 ≤ γ) (hp : 0 < p) :
    let R := p * (1 + γ) / (2 + p * (1 + γ))
    R ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) R, (2 / (p * (1 + γ))) * (t / (1 - t)) ≤ 1) ∧
      (1 : ℝ) = (2 / (p * (1 + γ))) * (R / (1 - R)) := by
  intro R
  have hnum : 0 < p * (1 + γ) := mul_pos hp (by linarith)
  have hden : 0 < 2 + p * (1 + γ) := by linarith
  have hR1 : R < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨⟨div_pos hnum hden, hR1⟩, fun t ht ↦ ?_, ?_⟩
  · rw [div_mul_div_comm, div_le_one (mul_pos hnum (sub_pos.mpr (ht.2.trans hR1)))]
    linarith [(le_div_iff₀ hden).mp ht.2.le]
  · have h1R : 1 - R ≠ 0 := (sub_pos.mpr hR1).ne'
    dsimp [R] at h1R ⊢; field_simp [hnum.ne', hden.ne', h1R]; ring

/-- **Application (i), `p = 1`, `μ = 1`**: for `0 ≤ γ < 1` and unit-ball holomorphic `f` on
`shiftedDisk γ` with `maclaurinCoeff f 0 = a₀ • 1`, `opBohrMajorant f r + refinedBohrTerm f 0
geomWeightSeq r ≤ 1` holds for `0 ≤ r ≤ (1 + γ) / (3 + γ)`. -/
theorem refined_bohr_shiftedDisk_p_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (3 + γ)) :
    opBohrMajorant f r + refinedBohrTerm f 0 geomWeightSeq r ≤ 1 := by
  have hr_eq : (1 + γ) / (3 + γ) = 1 * (1 + γ) / (2 + 1 * (1 + γ)) := by ring
  obtain ⟨hR, hposT, hrootT⟩ := geom_root_cond hγ0 zero_lt_one
  rw [← hr_eq] at hR hposT hrootT
  have hr1 : r < 1 := hr.trans_lt hR.2
  have h1γ : 0 < 1 + γ := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let u : ℝ := r / ((1 + γ) * (1 - r))
  have hr_mul : r * (3 + γ) ≤ 1 + γ := (le_div_iff₀ (by linarith : 0 < 3 + γ)).mp hr
  have hu_le : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ (mul_pos h1γ h1r)]; linarith
  have hμ_cond : (1 : ℝ) = 0 ∨ (1 : ℝ) / (1 + γ) ^ 2 * (r ^ 2 / (1 - r) ^ 2) ≤
      (1 / 2 - (r / (1 - r)) / (1 + γ)) + 1 * (2 - 1) / 4 := Or.inr <| by
    rw [show (1 : ℝ) / (1 + γ) ^ 2 * (r ^ 2 / (1 - r) ^ 2) = u ^ 2 by
        dsimp [u]; field_simp [h1γ.ne', h1r.ne'],
      show (1 / 2 - (r / (1 - r)) / (1 + γ)) + 1 * (2 - 1) / 4 = 3 / 4 - u by
        dsimp [u]; field_simp [h1γ.ne', h1r.ne']; ring]
    nlinarith [sq_nonneg (1 / 2 - u), div_nonneg hr0 (mul_pos h1γ h1r).le]
  have hmain := refined_shiftedDisk_m_zero_of_root (μ := fun _ ↦ 1) hγ0 hγ1
    ⟨zero_lt_one, one_le_two⟩ isBohrWeightSeq_geomWeightSeq (fun _ ↦ by simp)
    (fun t ht ↦ weightTailSum_geomWeightSeq 1 ht |>.trans (by rw [pow_one])) hR hposT hrootT hf
    ha₀ ⟨hr0, hr⟩ zero_le_one (geom_mu_series_sum ⟨hr0, hr1⟩) hμ_cond
  have hf1 := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf1 hr0 hr1,
    show (∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1)) =
      ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (1 + k) from tsum_congr fun k ↦ by rw [add_comm]]
  simpa only [geomWeightSeq_apply, Real.rpow_one, maclaurinCoeff_zero, one_mul] using hmain

/-- **Sharpness of Application (i) for `p = 1`**: on any nontrivial Hilbert space `H`, for
`(1 + γ) / (3 + γ) < r < 1`, a contraction on `shiftedDisk γ` violates the `p = 1` bound. -/
theorem exists_refined_bohr_shiftedDisk_p_one_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ r : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr1 : (1 + γ) / (3 + γ) < r) (hr2 : r < 1) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < opBohrMajorant f r + refinedBohrTerm f 0 geomWeightSeq r := by
  have hr_pos : 0 < r := (div_pos (by linarith) (by linarith) : 0 < (1 + γ) / (3 + γ)).trans hr1
  have hgt : 1 + γ < (2 / 1) * weightTailSum geomWeightSeq 1 r := by
    rw [weightTailSum_geomWeightSeq 1 ⟨hr_pos.le, hr2⟩, pow_one, div_one, mul_div_assoc',
      lt_div_iff₀ (sub_pos.mpr hr2)]
    linarith [(div_lt_iff₀ (by linarith : 0 < 3 + γ)).mp hr1]
  obtain ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩ := exists_refined_shiftedDisk_m_zero_gt (H := H)
    (μ := fun _ ↦ 1) hγ0 hγ1 ⟨zero_lt_one, one_le_two⟩ isBohrWeightSeq_geomWeightSeq
    ⟨hr_pos, hr2⟩ (by simp) zero_le_one hgt
  refine ⟨f, a₀, hf, ha0_lt, ha0_eq, ?_⟩
  have hf1 := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf1 hr_pos.le hr2,
    show (∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1)) =
      ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (1 + k) from tsum_congr fun k ↦ by rw [add_comm]]
  simpa only [geomWeightSeq_apply, Real.rpow_one, maclaurinCoeff_zero, one_mul] using hviol

/-- **Disproof of the printed `p = 2, μ = 1` claim in Application (i)**: at `γ = 0` and
`r = 1 / 2`, `f z = z • P₀ + z ^ 2 • P₁` on `EuclideanSpace ℂ (Fin 2)` has scalar `A₀ = 0 • 1`
yet yields refined Bohr sum `11 / 8 > 1`. -/
theorem exists_counterexample_app1_p_two_mu_one_finTwo :
    ∃ f : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUnitBallHolomorphicOn (shiftedDisk 0) f ∧
      maclaurinCoeff f 0 = (0 : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) ((1 + 0) / (2 + 0)) ∧
      ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) +
          (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * (1 / 2 : ℝ) ^ (1 + k)) +
          1 * refinedBohrTerm f 0 geomWeightSeq (1 / 2) = 11 / 8 ∧
      1 < ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) +
          (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * (1 / 2 : ℝ) ^ (1 + k)) +
          1 * refinedBohrTerm f 0 geomWeightSeq (1 / 2) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e : Fin 2 → H := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  let P : Fin 2 → H →L[ℂ] H := fun i ↦ (innerSL ℂ (e i)).smulRight (e i)
  have hP_app : ∀ i x, P i x = x.ofLp i • e i := fun i x ↦ by
    dsimp only [P, e]
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul]
  have hP_norm : ∀ i, ‖P i‖ = 1 := fun i ↦ le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hP_app, norm_smul, horth.1 i, mul_one,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _))
    (by
      have h1 := (P i).le_opNorm (e i)
      rw [hP_app, show (e i).ofLp i = 1 from by simp [e], one_smul, horth.1 i, mul_one] at h1
      exact h1)
  let f : ℂ → H →L[ℂ] H := fun z ↦ z • P 0 + (z ^ 2) • P 1
  have hf_bd : ∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1 := fun z hz ↦ by
    rw [shiftedDisk_zero, mem_ball_zero_iff] at hz
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hfx : f z x = (z * x.ofLp 0) • e 0 + (z ^ 2 * x.ofLp 1) • e 1 := by
      simp [f, hP_app, smul_smul]
    have h01 : RCLike.re ⟪(z * x.ofLp 0) • e 0, (z ^ 2 * x.ofLp 1) • e 1⟫_ℂ = 0 := by
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right, horth.2 (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, mul_zero, map_zero]
    rw [hfx, norm_add_sq (𝕜 := ℂ), h01, mul_zero, add_zero, norm_smul, norm_smul, horth.1 0,
      horth.1 1, mul_one, mul_one, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    calc ‖z‖ ^ 2 * ‖x.ofLp 0‖ ^ 2 + (‖z‖ ^ 2) ^ 2 * ‖x.ofLp 1‖ ^ 2
        ≤ 1 ^ 2 * ‖x.ofLp 0‖ ^ 2 + (1 ^ 2) ^ 2 * ‖x.ofLp 1‖ ^ 2 := by gcongr
      _ = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by ring
  have hf : IsUnitBallHolomorphicOn (shiftedDisk 0) f :=
    ⟨(differentiableOn_id.smul_const (P 0)).add ((differentiableOn_id.pow 2).smul_const (P 1)),
      hf_bd⟩
  have hf0_val : f 0 = 0 := by ext x; simp [f]
  have hf0 : maclaurinCoeff f 0 = (0 : ℂ) • (1 : H →L[ℂ] H) := by
    rw [maclaurinCoeff_zero, hf0_val, zero_smul ℂ]
  have hhas : ∀ z ∈ ball (0 : ℂ) 1, HasSum
      (fun n : ℕ ↦ z ^ n • if n = 1 then P 0 else if n = 2 then P 1 else 0) (f z) := fun z _ ↦ by
    have hfin : (∑ n ∈ Finset.range 3,
        z ^ n • (if n = 1 then P 0 else if n = 2 then P 1 else 0)) = f z := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [f]
    exact hfin ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      simp [show n ≠ 1 by omega, show n ≠ 2 by omega]
  have hnorm_k : ∀ k : ℕ,
      ‖maclaurinCoeff f (1 + k)‖ = if k = 0 then 1 else if k = 1 then 1 else 0 := fun k ↦ by
    rw [maclaurinCoeff_eq_of_hasSum_ball hhas (1 + k)]
    rcases k with _ | _ | m
    · simp [hP_norm 0]
    · simp [hP_norm 1]
    · simp [show 1 + (m + 1 + 1) ≠ 2 by omega]
  have hsum1 : (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * (1 / 2 : ℝ) ^ (1 + k)) = 3 / 4 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      rw [hnorm_k k, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), zero_mul],
      Finset.sum_range_succ, Finset.sum_range_one, hnorm_k 0, hnorm_k 1]; norm_num
  have hsum2 : refinedBohrTerm f 0 geomWeightSeq (1 / 2) = 5 / 8 := by
    rw [refinedBohrTerm_zero_geomWeightSeq f ⟨by norm_num, by norm_num⟩,
      tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        rw [← maclaurinCoeff_def, add_comm k 1, hnorm_k k,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          zero_pow (by omega), zero_mul],
      Finset.sum_range_succ, Finset.sum_range_one, ← maclaurinCoeff_def, ← maclaurinCoeff_def,
      show (0 : ℕ) + 1 = 1 + 0 by rfl, show (1 : ℕ) + 1 = 1 + 1 by rfl,
      hnorm_k 0, hnorm_k 1, hf0_val, norm_zero]; norm_num
  have hf0n : ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) = 0 := by simp [hf0_val]
  refine ⟨f, hf, hf0, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    rw [hf0n, hsum1, hsum2] <;> norm_num

/-- **Application (i), `p = 2` with `μ`-bound**: for `0 ≤ γ < 1`, `0 ≤ r ≤ (1 + γ) / (2 + γ)`, and
`μ r = 0 ∨ μ r * (r / ((1 + γ) * (1 - r))) ^ 2 ≤ 1 - r / ((1 + γ) * (1 - r))`, the `p = 2` refined
Bohr inequality holds on `shiftedDisk γ`. -/
theorem refined_bohr_shiftedDisk_p_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {μ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (2 + γ)) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      μ r * (r / ((1 + γ) * (1 - r))) ^ 2 ≤ 1 - r / ((1 + γ) * (1 - r))) :
    ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (1 + k)) +
        μ r * refinedBohrTerm f 0 geomWeightSeq r ≤ 1 := by
  have hr_eq : (1 + γ) / (2 + γ) = 2 * (1 + γ) / (2 + 2 * (1 + γ)) := by
    have : 2 + γ ≠ 0 := by linarith
    have : 2 + 2 * (1 + γ) ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨hR, hposT, hrootT⟩ := geom_root_cond hγ0 zero_lt_two
  rw [← hr_eq] at hR hposT hrootT
  have hr1 : r < 1 := hr.trans_lt hR.2
  have h1γ : (1 + γ) ≠ 0 := by linarith
  have h1r : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
  have hμ' : μ r = 0 ∨ μ r / (1 + γ) ^ 2 * (r ^ 2 / (1 - r) ^ 2) ≤
      ((2 : ℝ) / 2 - (r / (1 - r)) / (1 + γ)) + 2 * (2 - 2) / 4 :=
    hμ_cond.imp_right fun h ↦ by
      rw [show μ r / (1 + γ) ^ 2 * (r ^ 2 / (1 - r) ^ 2) = μ r * (r / ((1 + γ) * (1 - r))) ^ 2
          from by field_simp [h1γ, h1r],
        show ((2 : ℝ) / 2 - (r / (1 - r)) / (1 + γ)) + 2 * (2 - 2) / 4 =
            1 - r / ((1 + γ) * (1 - r))
          from by field_simp [h1γ, h1r]; ring]
      exact h
  simpa only [geomWeightSeq_apply] using refined_shiftedDisk_m_zero_of_root hγ0 hγ1
    ⟨by norm_num, le_rfl⟩ isBohrWeightSeq_geomWeightSeq (fun _ ↦ by simp)
    (fun t ht ↦ weightTailSum_geomWeightSeq 1 ht |>.trans (by rw [pow_one])) hR hposT hrootT hf
    ha₀ ⟨hr0, hr⟩ hμ_nn (geom_mu_series_sum ⟨hr0, hr1⟩) hμ'

/-- **Application (i), `p = 2` at `μ = 0`**: for `0 ≤ γ < 1` and `0 ≤ r ≤ (1 + γ) / (2 + γ)`,
the `p = 2` Bohr inequality holds unconditionally on `shiftedDisk γ`. -/
theorem bohr_shiftedDisk_p_two_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (2 + γ)) :
    ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (1 + k)) ≤ 1 := by
  simpa using refined_bohr_shiftedDisk_p_two (μ := fun _ ↦ 0) hγ0 hγ1 hf ha₀ hr0 hr le_rfl
    (Or.inl rfl)

/-- **Sharpness of Application (i) for `p = 2`**: on nontrivial `H`, for `(1 + γ)/(2 + γ) < r < 1`
and `0 ≤ μ r`, a contraction on `shiftedDisk γ` violates the `p = 2` refined Bohr inequality. -/
theorem exists_refined_bohr_shiftedDisk_p_two_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {μ : ℝ → ℝ} {r : ℝ} (hr1 : (1 + γ) / (2 + γ) < r) (hr2 : r < 1)
    (hμ_nn : 0 ≤ μ r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ (2 : ℝ) +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (1 + k)) +
        μ r * refinedBohrTerm f 0 geomWeightSeq r := by
  have hr_pos : 0 < r := (div_pos (by linarith) (by linarith) : 0 < (1 + γ) / (2 + γ)).trans hr1
  have hgt : 1 + γ < (2 / 2) * weightTailSum geomWeightSeq 1 r := by
    rw [weightTailSum_geomWeightSeq 1 ⟨hr_pos.le, hr2⟩, pow_one, div_self two_ne_zero, one_mul,
      lt_div_iff₀ (sub_pos.mpr hr2)]
    linarith [(div_lt_iff₀ (by linarith : 0 < 2 + γ)).mp hr1]
  simpa only [geomWeightSeq_apply] using exists_refined_shiftedDisk_m_zero_gt (H := H) (μ := μ)
    hγ0 hγ1 ⟨by norm_num, le_rfl⟩ isBohrWeightSeq_geomWeightSeq ⟨hr_pos, hr2⟩ (by simp)
    hμ_nn hgt

end ApplicationI

/-! ### Section 2: Application (ii) (`evenGeomWeightSeq` and `evenPowerWeightSeq`) -/

section ApplicationII

private lemma weightTailSum_evenGeom_odd (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum evenGeomWeightSeq (2 * (n + 1) + 1) r = r ^ (2 * (n + 2)) / (1 - r ^ 2) :=
  weightTailSum_parity_geom (by nlinarith [hr.1, hr.2]) (g := fun j ↦ 2 * j + 1)
    (fun _ _ h ↦ by dsimp at h; omega)
    (fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · simp [evenGeomWeightSeq_def, show ¬ Even (2 * (n + 1) + 1 + 2 * j) by rintro ⟨_, h⟩; omega]
      · exact absurd ⟨j, rfl⟩ hk)
    (fun j ↦ by
      rw [show 2 * (n + 1) + 1 + (2 * j + 1) = 2 * (n + 2 + j) by omega, evenGeom_even]
      rw [show 2 * (n + 2 + j) = 2 * (n + 2) + 2 * j by omega, pow_add, pow_mul r 2 j])

/-- Closed form of `refinedBohrTerm f 0 evenGeomWeightSeq r` for `r ∈ [0, 1)`. -/
theorem refinedBohrTerm_zero_evenGeomWeightSeq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    refinedBohrTerm f 0 evenGeomWeightSeq r =
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) *
        (r ^ (2 * (n + 1)) / (1 + ‖f 0‖) + r ^ (2 * (n + 2)) / (1 - r ^ 2)) := by
  rw [refinedBohrTerm_def]
  exact tsum_congr fun n ↦ by
    rw [zero_add, add_comm 1 n, ← maclaurinCoeff_def, ← maclaurinCoeff_def, maclaurinCoeff_zero,
      evenGeom_even, weightTailSum_evenGeom_odd n hr]

/-- Strict undercounting of the printed `main.tex` L985 expression for `evenGeomWeightSeq` whenever
`r ∈ (0, 1)`, witnessed by `diskMoebiusOp 0`. -/
theorem exists_refinedBohrTerm_zero_evenGeomWeightSeq_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : ℂ → H →L[ℂ] H, IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f ∧ f 0 = 0 ∧
      (1 / (1 + ‖f 0‖)) *
          ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1)) <
        refinedBohrTerm f 0 evenGeomWeightSeq r := by
  let f : ℂ → H →L[ℂ] H := diskMoebiusOp 0
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f :=
    isUnitBallHolomorphicOn_diskMoebiusOp (by norm_num)
  have hf0 : f 0 = 0 := by simp [f]
  have hnorm_succ : ∀ n : ℕ, ‖maclaurinCoeff f (n + 1)‖ = if n = 0 then 1 else 0 := fun n ↦ by
    rw [show maclaurinCoeff f (n + 1) = _ from maclaurinCoeff_diskMoebiusOp_succ (by norm_num) n]
    cases n <;> simp
  have hnorm0 : ‖f 0‖ = 0 := by rw [hf0, norm_zero]
  have h1 : ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1)) = r ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 1) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      rw [hnorm_succ n, ite_eq_right_iff.mpr (by omega), zero_pow (by omega), zero_mul],
      Finset.sum_range_one, hnorm_succ 0]; norm_num
  have h2 : refinedBohrTerm f 0 evenGeomWeightSeq r = r ^ 2 + r ^ 4 / (1 - r ^ 2) := by
    rw [refinedBohrTerm_zero_evenGeomWeightSeq f ⟨hr.1.le, hr.2⟩,
      tsum_eq_sum (s := Finset.range 1) fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn
        rw [hnorm_succ n, ite_eq_right_iff.mpr (by omega), zero_pow (by omega), zero_mul],
      Finset.sum_range_one, hnorm_succ 0, hnorm0]; norm_num
  refine ⟨f, hf, hf0, ?_⟩
  rw [hnorm0, h1, h2]
  linarith [div_pos (pow_pos hr.1 4) (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2)]

/-- Parity collapse for the `evenGeomWeightSeq` linear Bohr majorant tail. -/
theorem tsum_norm_mul_evenGeomWeightSeq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) :
    ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * evenGeomWeightSeq (1 + k) r =
      ∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1)) := by
  rw [tsum_parity_subseq f (g := fun n ↦ 2 * n + 1) (fun _ _ h ↦ by dsimp at h; omega) fun k hk ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simp [evenGeomWeightSeq_def, show ¬ Even (1 + 2 * j) by rintro ⟨_, h⟩; omega]
    · exact absurd ⟨j, rfl⟩ hk]
  exact tsum_congr fun n ↦ by rw [show 1 + (2 * n + 1) = 2 * (n + 1) by omega, evenGeom_even]

/-- **Unconstrained-`μ` counterexample for Application (ii)**: for `0 ≤ γ < 1` and `p ∈ (0, 2]`,
at `r = R / 2 < R = Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))` on `H = ℂ`, continuous `μ ≥ 0`
and unit-ball holomorphic `f` with `f 0 = 0` violate both the `refinedBohrTerm` inequality and
the printed `main.tex` L989 inequality. -/
theorem exists_counterexample_app2_unconstrained_mu {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) :
    let R := Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))
    let r := R / 2
    ∃ (μ : ℝ → ℝ) (f : ℂ → ℂ →L[ℂ] ℂ),
      ContinuousOn μ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ t) ∧
      r ∈ Set.Ioo 0 R ∧ IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ f 0 = 0 ∧
      maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1))) +
        μ r * refinedBohrTerm f 0 evenGeomWeightSeq r ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1))) +
        (μ r / (1 + ‖f 0‖)) *
          ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1)) := by
  intro R r
  have hp_pos : 0 < p := hp.1
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hden : 0 < 2 + p * (1 + γ) := by nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (mul_pos hp_pos h1γ_pos) hden)
  have hR_lt1 : R < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one hden]; linarith)
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, (half_lt_self hR_pos).trans hR_lt1⟩
  have hr2 : r ^ 2 < 1 := by nlinarith [hr_Ico.1, hr_Ico.2]
  have h1r2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  let f : ℂ → ℂ →L[ℂ] ℂ := shiftedMoebiusOp γ γ
  obtain ⟨hf, hf0_val, hf0, hc1⟩ := shiftedMoebius_props hγ0 hγ1
  have hA : 0 < ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1)) :=
    pos_tsum_maclaurin hγ0 hγ1 hf (· + 1) (fun n ↦ 2 * (n + 1)) (r ^ 2) (sq_nonneg r)
      (sq_nonneg r) hr2 (fun n ↦ r ^ (2 * (n + 1)))
      (fun n ↦ by rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul])
      (by rw [zero_add, mul_one, hc1]; positivity)
  let S_pr : ℝ := (1 / (1 + ‖f 0‖)) *
    ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1))
  have href : 0 < refinedBohrTerm f 0 evenGeomWeightSeq r := by
    rw [refinedBohrTerm_zero_evenGeomWeightSeq f hr_Ico]
    exact pos_tsum_maclaurin hγ0 hγ1 hf (· + 1) (fun n ↦ 2 * (n + 1))
      (r ^ 2 / (1 + ‖f 0‖) + r ^ 4 / (1 - r ^ 2)) (by positivity) (sq_nonneg r) hr2
      (fun n ↦ r ^ (2 * (n + 1)) / (1 + ‖f 0‖) + r ^ (2 * (n + 2)) / (1 - r ^ 2))
      (fun n ↦ by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, show 2 * (n + 2) = 4 + 2 * n by omega,
          pow_add, pow_add, pow_mul]; ring)
      (by
        dsimp only [f]
        rw [zero_add, mul_one, hc1, hf0_val, norm_zero, add_zero, div_one]; positivity)
  have hS_pr : 0 < S_pr := mul_pos (by positivity) hA
  have hlin : 0 ≤ ∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1)) :=
    tsum_nonneg fun _ ↦ by positivity
  obtain ⟨μ, hμc, hμnn, hμgt⟩ :=
    exists_mu_const_gt_pair (p := p) (b := S_pr) href hS_pr hlin
  refine ⟨μ, f, hμc, hμnn, ⟨hr_pos, half_lt_self hR_pos⟩, hf, hf0_val, hf0, ?_⟩
  have h0 : ‖maclaurinCoeff f 0‖ = 0 := by rw [hf0, zero_smul, norm_zero]
  have hS_pr_eq : (μ r / (1 + ‖f 0‖)) *
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1)) =
      μ r * S_pr := by dsimp [S_pr]; ring
  simpa only [h0, hS_pr_eq] using hμgt r

private lemma evenGeom_mu_series_sum {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ evenGeomWeightSeq (2 * (k + 1)) r +
        2 * weightTailSum evenGeomWeightSeq (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (evenGeomWeightSeq (2 * (k + 1)) r +
          2 * weightTailSum evenGeomWeightSeq (2 * (k + 1) + 1) r) =
        r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r2 : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr hr2).ne'
  refine tsum_geom_eq _ (sq_nonneg r) hr2 (c := r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2))
    (fun k ↦ ?_) (by rw [div_div, ← sq])
  rw [weightTailSum_evenGeom_odd k hr, evenGeom_even, show 2 * (k + 1) = 2 + 2 * k by omega,
    show 2 * (k + 2) = 2 + 2 * k + 2 by omega, pow_add, pow_add, pow_mul]
  field_simp [h1r2]; ring

private lemma evenPower_mu_series_sum {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ evenPowerWeightSeq (2 * (k + 1)) r +
        2 * weightTailSum evenPowerWeightSeq (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (evenPowerWeightSeq (2 * (k + 1)) r +
          2 * weightTailSum evenPowerWeightSeq (2 * (k + 1) + 1) r) =
        r ^ 4 / (1 - r ^ 2) ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr4 : r ^ 4 < 1 := by nlinarith [hr2, sq_nonneg r]
  have h1r2 : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have h1pr2 : 1 + r ^ 2 ≠ 0 := by positivity
  refine tsum_geom_eq _ (by positivity) hr4 (c := r ^ 4 * (1 + r ^ 2) / (1 - r ^ 2))
    (fun k ↦ ?_) ?_
  · have hwt : weightTailSum evenPowerWeightSeq (2 * (k + 1) + 1) r =
        r ^ (4 * k + 6) / (1 - r ^ 2) := (tsum_geom_eq _ (sq_nonneg r) hr2 (c := r ^ (4 * k + 6))
      (fun j ↦ by
        rw [evenPowerWeightSeq_apply, show 2 * (2 * (k + 1) + 1 + j) = 4 * k + 6 + 2 * j by omega,
          pow_add, pow_mul r 2 j]) rfl).2
    rw [hwt, evenPowerWeightSeq_apply, show 2 * (2 * (k + 1)) = 4 + 4 * k by omega,
      show 4 * k + 6 = 4 + 4 * k + 2 by omega, pow_add, pow_add, pow_mul]
    field_simp [h1r2]; ring
  · rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]; field_simp [h1r2, h1pr2]

private lemma even_root_mem_and_cond {γ p : ℝ} (hγ0 : 0 ≤ γ) (hp : 0 < p) :
    let R := Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))
    R ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) R, (2 / (p * (1 + γ))) * (t ^ 2 / (1 - t ^ 2)) ≤ 1) ∧
      (1 : ℝ) = (2 / (p * (1 + γ))) * (R ^ 2 / (1 - R ^ 2)) := by
  intro R
  have hnum : 0 < p * (1 + γ) := mul_pos hp (by linarith)
  have hden : 0 < 2 + p * (1 + γ) := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hR1 : R < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one hden]; linarith)
  have hR_sq : R ^ 2 = p * (1 + γ) / (2 + p * (1 + γ)) := Real.sq_sqrt (div_pos hnum hden).le
  refine ⟨⟨hR_pos, hR1⟩, fun t ht ↦ ?_, ?_⟩
  · have hmul : t ^ 2 * (2 + p * (1 + γ)) ≤ p * (1 + γ) :=
      (le_div_iff₀ hden).mp ((pow_le_pow_left₀ ht.1 ht.2.le 2).trans_eq hR_sq)
    rw [div_mul_div_comm, div_le_one (mul_pos hnum (by nlinarith [ht.1, ht.2.trans hR1]))]; linarith
  · have h1R2 : 1 - R ^ 2 ≠ 0 := by nlinarith [hR_pos, hR1]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hnum.ne' h1R2), one_mul, hR_sq]
    field_simp [hden.ne']; ring

private lemma even_gt_cond {γ p r : ℝ} (hγ0 : 0 ≤ γ) (hp : 0 < p)
    (hr1 : Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ))) < r) (hr2 : r < 1) :
    1 + γ < (2 / p) * (r ^ 2 / (1 - r ^ 2)) := by
  have hr_pos : 0 < r := (Real.sqrt_nonneg _).trans_lt hr1
  have hden : 0 < 2 + p * (1 + γ) := by nlinarith
  have hsq : Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ))) ^ 2 = p * (1 + γ) / (2 + p * (1 + γ)) :=
    Real.sq_sqrt (div_nonneg (by nlinarith) hden.le)
  have hr_sq : p * (1 + γ) / (2 + p * (1 + γ)) < r ^ 2 := by
    nlinarith [Real.sqrt_nonneg (p * (1 + γ) / (2 + p * (1 + γ))), hr1]
  have hdiv := mul_lt_mul_of_pos_left
    (by linarith [(div_lt_iff₀ hden).mp hr_sq] : p * (1 + γ) * (1 - r ^ 2) < 2 * r ^ 2)
    (inv_pos.mpr hp)
  rw [← mul_assoc, inv_mul_cancel_left₀ hp.ne', inv_mul_eq_div] at hdiv
  rw [mul_div_assoc', lt_div_iff₀ (by nlinarith [hr_pos, hr2])]
  linarith [show 2 * r ^ 2 / p = 2 / p * r ^ 2 from by ring]

/-- **Application (ii) for `evenGeomWeightSeq`**: for `0 ≤ γ < 1`, `p ∈ (0, 2]`,
`0 ≤ r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))`, and `μ r = 0` or the sharp `μ`-bound,
the even-index refined Bohr inequality holds on `shiftedDisk γ`. -/
theorem refined_bohr_shiftedDisk_evenGeom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      μ r / (1 + γ) ^ 2 * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2) ≤
        (p / 2 - r ^ 2 / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1))) +
        μ r * refinedBohrTerm f 0 evenGeomWeightSeq r ≤ 1 := by
  obtain ⟨hR, hposT, hrootT⟩ := even_root_mem_and_cond hγ0 hp.1
  have hmain := refined_shiftedDisk_m_zero_of_root hγ0 hγ1 hp isBohrWeightSeq_evenGeomWeightSeq
    evenGeomWeightSeq_zero (fun _ ht ↦ weightTailSum_evenGeomWeightSeq_one ht) hR hposT hrootT hf
    ha₀ ⟨hr0, hr⟩ hμ_nn (evenGeom_mu_series_sum ⟨hr0, hr.trans_lt hR.2⟩)
    (hμ_cond.imp_right fun h ↦ by simpa only [div_div, mul_comm (1 - r ^ 2) (1 + γ)] using h)
  rwa [tsum_norm_mul_evenGeomWeightSeq_eq] at hmain

/-- **Application (ii) for `evenGeomWeightSeq` at `μ = 0`**. -/
theorem bohr_shiftedDisk_evenGeom_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1))) ≤ 1 := by
  simpa using refined_bohr_shiftedDisk_evenGeom (μ := fun _ ↦ 0) hγ0 hγ1 hp hf ha₀ hr0 hr
    le_rfl (Or.inl rfl)

/-- **Sharpness of Application (ii) for `evenGeomWeightSeq`**. -/
theorem exists_refined_bohr_shiftedDisk_evenGeom_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {μ : ℝ → ℝ} {r : ℝ}
    (hr1 : Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ))) < r) (hr2 : r < 1) (hμ_nn : 0 ≤ μ r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * (n + 1))‖ * r ^ (2 * (n + 1))) +
        μ r * refinedBohrTerm f 0 evenGeomWeightSeq r := by
  have hr_pos : 0 < r := (Real.sqrt_nonneg _).trans_lt hr1
  have hgt : 1 + γ < (2 / p) * weightTailSum evenGeomWeightSeq 1 r := by
    rw [weightTailSum_evenGeomWeightSeq_one ⟨hr_pos.le, hr2⟩]; exact even_gt_cond hγ0 hp.1 hr1 hr2
  obtain ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩ := exists_refined_shiftedDisk_m_zero_gt (H := H)
    (μ := μ) hγ0 hγ1 hp isBohrWeightSeq_evenGeomWeightSeq ⟨hr_pos, hr2⟩
    (evenGeomWeightSeq_zero r) hμ_nn hgt
  rw [tsum_norm_mul_evenGeomWeightSeq_eq] at hviol
  exact ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩

/-- **Application (ii) for `evenPowerWeightSeq`**: for `0 ≤ γ < 1`, `p ∈ (0, 2]`,
`0 ≤ r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))`, and `μ r = 0` or the sharp `μ`-bound,
the full-sequence `r^{2(1+k)}` refined Bohr inequality holds on `shiftedDisk γ`. -/
theorem refined_bohr_shiftedDisk_evenPower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      μ r / (1 + γ) ^ 2 * (r ^ 4 / (1 - r ^ 2) ^ 2) ≤
        (p / 2 - r ^ 2 / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (2 * (1 + k))) +
        μ r * refinedBohrTerm f 0 evenPowerWeightSeq r ≤ 1 := by
  obtain ⟨hR, hposT, hrootT⟩ := even_root_mem_and_cond hγ0 hp.1
  simpa only [evenPowerWeightSeq_apply] using refined_shiftedDisk_m_zero_of_root hγ0 hγ1 hp
    isBohrWeightSeq_evenPowerWeightSeq (fun _ ↦ by simp)
    (fun _ ht ↦ weightTailSum_evenPowerWeightSeq_one ht) hR hposT hrootT hf ha₀ ⟨hr0, hr⟩ hμ_nn
    (evenPower_mu_series_sum ⟨hr0, hr.trans_lt hR.2⟩)
    (hμ_cond.imp_right fun h ↦ by simpa only [div_div, mul_comm (1 - r ^ 2) (1 + γ)] using h)

/-- **Application (ii) for `evenPowerWeightSeq` at `μ = 0`**. -/
theorem bohr_shiftedDisk_evenPower_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ)))) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (2 * (1 + k))) ≤ 1 := by
  simpa using refined_bohr_shiftedDisk_evenPower (μ := fun _ ↦ 0) hγ0 hγ1 hp hf ha₀ hr0 hr
    le_rfl (Or.inl rfl)

/-- **Sharpness of Application (ii) for `evenPowerWeightSeq`**. -/
theorem exists_refined_bohr_shiftedDisk_evenPower_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {μ : ℝ → ℝ} {r : ℝ}
    (hr1 : Real.sqrt (p * (1 + γ) / (2 + p * (1 + γ))) < r) (hr2 : r < 1) (hμ_nn : 0 ≤ μ r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * r ^ (2 * (1 + k))) +
        μ r * refinedBohrTerm f 0 evenPowerWeightSeq r := by
  have hr_pos : 0 < r := (Real.sqrt_nonneg _).trans_lt hr1
  have hgt : 1 + γ < (2 / p) * weightTailSum evenPowerWeightSeq 1 r := by
    rw [weightTailSum_evenPowerWeightSeq_one ⟨hr_pos.le, hr2⟩]; exact even_gt_cond hγ0 hp.1 hr1 hr2
  simpa only [evenPowerWeightSeq_apply] using exists_refined_shiftedDisk_m_zero_gt (H := H) (μ := μ)
    hγ0 hγ1 hp isBohrWeightSeq_evenPowerWeightSeq ⟨hr_pos, hr2⟩ (by simp) hμ_nn hgt

end ApplicationII

/-! ### Section 3: Application (iii) (`oddGeomWeightSeq` and `oddPowerWeightSeq`) -/

section ApplicationIII

/-- The sharp Bohr radius `R = (√(1 + p^2 (1 + γ)^2) - 1) / (p (1 + γ))` for Application (iii),
solving `R / (1 - R^2) = p (1 + γ) / 2`. -/
noncomputable def oddShiftedBohrRadius (p γ : ℝ) : ℝ :=
  (Real.sqrt (1 + p ^ 2 * (1 + γ) ^ 2) - 1) / (p * (1 + γ))

/-- Definitional unfolding of `oddShiftedBohrRadius`. -/
theorem oddShiftedBohrRadius_def (p γ : ℝ) :
    oddShiftedBohrRadius p γ =
      (Real.sqrt (1 + p ^ 2 * (1 + γ) ^ 2) - 1) / (p * (1 + γ)) := by rfl

/-- Positivity of `oddShiftedBohrRadius p γ` for `0 < p` and `0 < 1 + γ`. -/
theorem oddShiftedBohrRadius_pos {p γ : ℝ} (hp : 0 < p) (h1γ : 0 < 1 + γ) :
    0 < oddShiftedBohrRadius p γ := by
  have hx : 0 < p * (1 + γ) := mul_pos hp h1γ
  have hsq : 1 < Real.sqrt (1 + p ^ 2 * (1 + γ) ^ 2) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]; nlinarith [sq_pos_of_pos hx]
  exact div_pos (sub_pos.mpr hsq) hx

/-- Upper bound `oddShiftedBohrRadius p γ < 1` for `0 < p` and `0 < 1 + γ`. -/
theorem oddShiftedBohrRadius_lt_one {p γ : ℝ} (hp : 0 < p) (h1γ : 0 < 1 + γ) :
    oddShiftedBohrRadius p γ < 1 := by
  have hx : 0 < p * (1 + γ) := mul_pos hp h1γ
  have hsq : Real.sqrt (1 + p ^ 2 * (1 + γ) ^ 2) < 1 + p * (1 + γ) :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [sq_pos_of_pos hx])
  exact (div_lt_one hx).mpr (by linarith)

/-- Exact root equation `R / (1 - R^2) = p (1 + γ) / 2` for `R = oddShiftedBohrRadius p γ`. -/
theorem oddShiftedBohrRadius_eq_root {p γ : ℝ} (hp : 0 < p) (h1γ : 0 < 1 + γ) :
    oddShiftedBohrRadius p γ / (1 - oddShiftedBohrRadius p γ ^ 2) = p * (1 + γ) / 2 := by
  set R := oddShiftedBohrRadius p γ
  have hR_pos : 0 < R := oddShiftedBohrRadius_pos hp h1γ
  have hx : p * (1 + γ) ≠ 0 := (mul_pos hp h1γ).ne'
  set s := Real.sqrt (1 + p ^ 2 * (1 + γ) ^ 2)
  have hs2 : s ^ 2 = 1 + p ^ 2 * (1 + γ) ^ 2 := Real.sq_sqrt (by positivity)
  have hid : 1 - R ^ 2 = 2 * R / (p * (1 + γ)) := by
    rw [show R = (s - 1) / (p * (1 + γ)) from oddShiftedBohrRadius_def p γ]
    field_simp [hx]; nlinarith [hs2]
  rw [hid]; field_simp [hR_pos.ne', hx]

/-- When `0 < γ` and `0 < p`, the radius `(√(1 + p^2(1 + γ)) - 1) / (p(1 + γ))` printed in
`main.tex` line 1001 is strictly smaller than `oddShiftedBohrRadius p γ`. -/
theorem printedOddShiftedBohrRadius_lt {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) :
    (Real.sqrt (1 + p ^ 2 * (1 + γ)) - 1) / (p * (1 + γ)) < oddShiftedBohrRadius p γ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hlt : 1 + p ^ 2 * (1 + γ) < 1 + p ^ 2 * (1 + γ) ^ 2 := by
    nlinarith [sq_pos_of_pos hp, show 1 + γ < (1 + γ) ^ 2 by nlinarith]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.sqrt_lt_sqrt (by positivity) hlt) 1) (mul_pos hp h1γ)

private lemma weightTailSum_oddGeom_even (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum oddGeomWeightSeq (2 * (n + 1) + 1) r = r ^ (2 * n + 3) / (1 - r ^ 2) :=
  weightTailSum_parity_geom (by nlinarith [hr.1, hr.2]) (g := fun j ↦ 2 * j)
    (fun _ _ h ↦ by dsimp at h; omega)
    (fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact absurd ⟨j, rfl⟩ hk
      · simp [oddGeomWeightSeq_def,
          show ¬ Odd (2 * (n + 1) + 1 + (2 * j + 1)) by rintro ⟨_, h⟩; omega])
    (fun j ↦ by
      rw [show 2 * (n + 1) + 1 + 2 * j = 2 * (n + 1 + j) + 1 by omega, oddGeom_odd,
        show 2 * (n + 1 + j) + 1 = 2 * n + 3 + 2 * j by omega, pow_add, pow_mul])

private lemma weightTailSum_oddPower_succ (k : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum oddPowerWeightSeq (2 * (k + 1) + 1) r = r ^ (4 * k + 5) / (1 - r ^ 2) :=
  (tsum_geom_eq _ (sq_nonneg r) (by nlinarith [hr.1, hr.2]) (c := r ^ (4 * k + 5)) (fun j ↦ by
    rw [show 2 * (k + 1) + 1 + j = (2 * k + 2 + j) + 1 by omega, oddPowerWeightSeq_succ,
      show 2 * (2 * k + 2 + j) + 1 = (4 * k + 5) + 2 * j by omega, pow_add, pow_mul r 2 j]) rfl).2

/-- Closed form of `refinedBohrTerm f 0 oddGeomWeightSeq r` for `r ∈ [0, 1)`. -/
theorem refinedBohrTerm_zero_oddGeomWeightSeq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    refinedBohrTerm f 0 oddGeomWeightSeq r =
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * (r ^ (2 * n + 3) / (1 - r ^ 2)) := by
  rw [refinedBohrTerm_def]
  exact tsum_congr fun n ↦ by
    rw [zero_add, add_comm 1 n, ← maclaurinCoeff_def, oddGeom_even_succ, zero_div, zero_add,
      weightTailSum_oddGeom_even n hr]

/-- Closed form of `refinedBohrTerm f 0 oddPowerWeightSeq r` for `r ∈ [0, 1)`. -/
theorem refinedBohrTerm_zero_oddPowerWeightSeq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    refinedBohrTerm f 0 oddPowerWeightSeq r =
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) *
        (r ^ (4 * n + 3) / (1 + ‖f 0‖) + r ^ (4 * n + 5) / (1 - r ^ 2)) := by
  rw [refinedBohrTerm_def]
  exact tsum_congr fun n ↦ by
    have hev : oddPowerWeightSeq (2 * (n + 1)) r = r ^ (4 * n + 3) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, oddPowerWeightSeq_succ,
        show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega]
    rw [zero_add, add_comm 1 n, ← maclaurinCoeff_def, ← maclaurinCoeff_def, maclaurinCoeff_zero,
      hev, weightTailSum_oddPower_succ n hr]

/-- Parity collapse for the `oddGeomWeightSeq` linear Bohr majorant tail. -/
theorem tsum_norm_mul_oddGeomWeightSeq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) :
    ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * oddGeomWeightSeq (1 + k) r =
      ∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1) := by
  rw [tsum_parity_subseq f (g := fun n ↦ 2 * n) (fun _ _ h ↦ by dsimp at h; omega) fun k hk ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact absurd ⟨j, rfl⟩ hk
    · simp [oddGeomWeightSeq_def, show ¬ Odd (1 + (2 * j + 1)) by rintro ⟨_, h⟩; omega]]
  exact tsum_congr fun n ↦ by rw [show 1 + 2 * n = 2 * n + 1 by omega, oddGeom_odd]

/-- **Unconstrained-`μ` counterexample for Application (iii)**: for `0 ≤ γ < 1` and `p ∈ (0, 2]`,
at `r = R_print / 2 < R_print = (√(1 + p^2 (1 + γ)) - 1) / (p (1 + γ))` on `H = ℂ`, continuous
`μ ≥ 0` and unit-ball holomorphic `f` with `f 0 = 0` violate both the `oddGeomWeightSeq`
`refinedBohrTerm` inequality and the printed `main.tex` L999 inequality. -/
theorem exists_counterexample_app3_unconstrained_mu {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) :
    let R_print := (Real.sqrt (1 + p ^ 2 * (1 + γ)) - 1) / (p * (1 + γ))
    let r := R_print / 2
    ∃ (μ : ℝ → ℝ) (f : ℂ → ℂ →L[ℂ] ℂ),
      ContinuousOn μ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ t) ∧
      r ∈ Set.Ioo 0 R_print ∧ IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ f 0 = 0 ∧
      maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) +
        μ r * refinedBohrTerm f 0 oddGeomWeightSeq r ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) +
        μ r * ∑' n : ℕ,
          ‖maclaurinCoeff f (2 * n + 1)‖ ^ (2 * (2 * n + 1)) * (r ^ (4 * n + 5) / (1 - r ^ 2)) := by
  intro R_print r
  have hp_pos : 0 < p := hp.1
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hx_pos : 0 < p * (1 + γ) := mul_pos hp_pos h1γ_pos
  have hRp_pos : 0 < R_print := by
    have hsq : 1 < Real.sqrt (1 + p ^ 2 * (1 + γ)) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]; nlinarith [sq_pos_of_pos hp_pos]
    exact div_pos (sub_pos.mpr hsq) hx_pos
  have hRp_lt1 : R_print < 1 := by
    have hle : R_print ≤ oddShiftedBohrRadius p γ := div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg p, show 1 + γ ≤ (1 + γ) ^ 2 by nlinarith])) 1)
      hx_pos.le
    exact hle.trans_lt (oddShiftedBohrRadius_lt_one hp_pos h1γ_pos)
  have hr_pos : 0 < r := half_pos hRp_pos
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, (half_lt_self hRp_pos).trans hRp_lt1⟩
  have hr2 : r ^ 2 < 1 := by nlinarith [hr_Ico.1, hr_Ico.2]
  have hr4 : r ^ 4 < 1 := by nlinarith [hr2, sq_nonneg r]
  have h1r2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  let f : ℂ → ℂ →L[ℂ] ℂ := shiftedMoebiusOp γ γ
  obtain ⟨hf, hf0_val, hf0, hc1⟩ := shiftedMoebius_props hγ0 hγ1
  have hS : 0 < ∑' n : ℕ,
      ‖maclaurinCoeff f (2 * n + 1)‖ ^ (2 * (2 * n + 1)) * (r ^ (4 * n + 5) / (1 - r ^ 2)) :=
    pos_tsum_maclaurin hγ0 hγ1 hf (fun n ↦ 2 * n + 1) (fun n ↦ 2 * (2 * n + 1))
      (r ^ 5 / (1 - r ^ 2)) (div_nonneg (pow_nonneg hr_pos.le 5) h1r2_pos.le) (by positivity) hr4
      (fun n ↦ r ^ (4 * n + 5) / (1 - r ^ 2))
      (fun n ↦ by rw [add_comm (4 * n) 5, pow_add, pow_mul]; ring)
      (by rw [mul_zero, zero_add, mul_one, hc1]; positivity)
  have href : 0 < refinedBohrTerm f 0 oddGeomWeightSeq r := by
    rw [refinedBohrTerm_zero_oddGeomWeightSeq f hr_Ico]
    exact pos_tsum_maclaurin hγ0 hγ1 hf (· + 1) (fun n ↦ 2 * (n + 1)) (r ^ 3 / (1 - r ^ 2))
      (div_nonneg (pow_nonneg hr_pos.le 3) h1r2_pos.le) (sq_nonneg r) hr2
      (fun n ↦ r ^ (2 * n + 3) / (1 - r ^ 2))
      (fun n ↦ by rw [add_comm (2 * n) 3, pow_add, pow_mul]; ring)
      (by rw [zero_add, mul_one, mul_zero, hc1]; positivity)
  have hlin : 0 ≤ ∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  obtain ⟨μ, hμc, hμnn, hμgt⟩ := exists_mu_const_gt_pair (p := p) href hS hlin
  refine ⟨μ, f, hμc, hμnn, ⟨hr_pos, half_lt_self hRp_pos⟩, hf, hf0_val, hf0, ?_⟩
  have h0 : ‖maclaurinCoeff f 0‖ = 0 := by rw [hf0, zero_smul, norm_zero]
  simpa only [h0] using hμgt r

private lemma oddGeom_mu_series_sum {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ oddGeomWeightSeq (2 * (k + 1)) r +
        2 * weightTailSum oddGeomWeightSeq (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (oddGeomWeightSeq (2 * (k + 1)) r +
          2 * weightTailSum oddGeomWeightSeq (2 * (k + 1) + 1) r) =
        2 * r ^ 3 / (1 - r ^ 2) ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r2 : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr hr2).ne'
  refine tsum_geom_eq _ (sq_nonneg r) hr2 (c := 2 * r ^ 3 / (1 - r ^ 2)) (fun k ↦ ?_)
    (by rw [div_div, ← sq])
  rw [oddGeom_even_succ, zero_add, weightTailSum_oddGeom_even k hr, add_comm (2 * k) 3, pow_add,
    pow_mul]; field_simp [h1r2]

private lemma oddPower_mu_series_sum {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ oddPowerWeightSeq (2 * (k + 1)) r +
        2 * weightTailSum oddPowerWeightSeq (2 * (k + 1) + 1) r) ∧
      ∑' k : ℕ, (oddPowerWeightSeq (2 * (k + 1)) r +
          2 * weightTailSum oddPowerWeightSeq (2 * (k + 1) + 1) r) =
        r ^ 3 / (1 - r ^ 2) ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr4 : r ^ 4 < 1 := by nlinarith [hr2, sq_nonneg r]
  have h1r2 : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have h1pr2 : 1 + r ^ 2 ≠ 0 := by positivity
  refine tsum_geom_eq _ (by positivity) hr4 (c := r ^ 3 * (1 + r ^ 2) / (1 - r ^ 2))
    (fun k ↦ ?_) ?_
  · rw [weightTailSum_oddPower_succ k hr, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      oddPowerWeightSeq_succ, show 2 * (2 * k + 1) + 1 = 3 + 4 * k by omega,
      show 4 * k + 5 = 3 + 4 * k + 2 by omega, pow_add, pow_add, pow_mul]
    field_simp [h1r2]; ring
  · rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]; field_simp [h1r2, h1pr2]

private lemma odd_root_mem_and_cond {γ p : ℝ} (hγ0 : 0 ≤ γ) (hp : 0 < p) :
    let R := oddShiftedBohrRadius p γ
    R ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) R, (2 / (p * (1 + γ))) * (t / (1 - t ^ 2)) ≤ 1) ∧
      (1 : ℝ) = (2 / (p * (1 + γ))) * (R / (1 - R ^ 2)) := by
  intro R
  have h1γ : 0 < 1 + γ := by linarith
  have hR_pos : 0 < R := oddShiftedBohrRadius_pos hp h1γ
  have hR1 : R < 1 := oddShiftedBohrRadius_lt_one hp h1γ
  have hroot : R / (1 - R ^ 2) = p * (1 + γ) / 2 := oddShiftedBohrRadius_eq_root hp h1γ
  have hx : 0 < p * (1 + γ) := mul_pos hp h1γ
  refine ⟨⟨hR_pos, hR1⟩, fun t ht ↦ ?_, by rw [hroot]; field_simp [hx.ne']⟩
  have hmono : t / (1 - t ^ 2) ≤ R / (1 - R ^ 2) := by
    rw [div_le_div_iff₀ (by nlinarith [ht.1, ht.2.trans hR1]) (by nlinarith [hR_pos, hR1])]
    nlinarith [ht.1, ht.2, hR_pos, hR1, mul_nonneg (sub_nonneg.mpr ht.2.le)
      (add_nonneg zero_le_one (mul_nonneg ht.1 hR_pos.le))]
  have hle := mul_le_mul_of_nonneg_left (hmono.trans_eq hroot) (div_nonneg zero_le_two hx.le)
  rwa [show 2 / (p * (1 + γ)) * (p * (1 + γ) / 2) = 1 from by field_simp [hx.ne']] at hle

private lemma odd_gt_cond {γ p r : ℝ} (hγ0 : 0 ≤ γ) (hp : 0 < p)
    (hr1 : oddShiftedBohrRadius p γ < r) (hr2 : r < 1) :
    1 + γ < (2 / p) * (r / (1 - r ^ 2)) := by
  have h1γ : 0 < 1 + γ := by linarith
  let R := oddShiftedBohrRadius p γ
  have hR_pos : 0 < R := oddShiftedBohrRadius_pos hp h1γ
  have hR1 : R < 1 := oddShiftedBohrRadius_lt_one hp h1γ
  have hroot : R / (1 - R ^ 2) = p * (1 + γ) / 2 := oddShiftedBohrRadius_eq_root hp h1γ
  have hr_pos : 0 < r := hR_pos.trans hr1
  have hstrict : p * (1 + γ) / 2 < r / (1 - r ^ 2) := by
    rw [← hroot, div_lt_div_iff₀ (by nlinarith [hR_pos, hR1]) (by nlinarith [hr_pos, hr2])]
    nlinarith [sub_pos.mpr hr1, mul_pos (sub_pos.mpr hr1) (add_pos one_pos (mul_pos hr_pos hR_pos))]
  have hmul := mul_lt_mul_of_pos_left hstrict (div_pos two_pos hp)
  rwa [show 2 / p * (p * (1 + γ) / 2) = 1 + γ from by field_simp [hp.ne']] at hmul

/-- **Application (iii) for `oddGeomWeightSeq`**: for `0 ≤ γ < 1`, `p ∈ (0, 2]`,
`0 ≤ r ≤ oddShiftedBohrRadius p γ`, and `μ r = 0` or the sharp `μ`-bound, the odd-index refined
Bohr inequality holds on `shiftedDisk γ`. -/
theorem refined_bohr_shiftedDisk_oddGeom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ oddShiftedBohrRadius p γ) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      μ r / (1 + γ) ^ 2 * (2 * r ^ 3 / (1 - r ^ 2) ^ 2) ≤
        (p / 2 - r / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) +
        μ r * refinedBohrTerm f 0 oddGeomWeightSeq r ≤ 1 := by
  obtain ⟨hR, hposT, hrootT⟩ := odd_root_mem_and_cond hγ0 hp.1
  have hmain := refined_shiftedDisk_m_zero_of_root hγ0 hγ1 hp isBohrWeightSeq_oddGeomWeightSeq
    oddGeomWeightSeq_zero (fun _ ht ↦ weightTailSum_oddGeomWeightSeq_one ht) hR hposT hrootT hf
    ha₀ ⟨hr0, hr⟩ hμ_nn (oddGeom_mu_series_sum ⟨hr0, hr.trans_lt hR.2⟩)
    (hμ_cond.imp_right fun h ↦ by simpa only [div_div, mul_comm (1 - r ^ 2) (1 + γ)] using h)
  rwa [tsum_norm_mul_oddGeomWeightSeq_eq] at hmain

/-- **Application (iii) for `oddGeomWeightSeq` at `μ = 0`**. -/
theorem bohr_shiftedDisk_oddGeom_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ oddShiftedBohrRadius p γ) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) ≤ 1 := by
  simpa using refined_bohr_shiftedDisk_oddGeom (μ := fun _ ↦ 0) hγ0 hγ1 hp hf ha₀ hr0 hr le_rfl
    (Or.inl rfl)

/-- **Sharpness of Application (iii) for `oddGeomWeightSeq`**. -/
theorem exists_refined_bohr_shiftedDisk_oddGeom_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {μ : ℝ → ℝ} {r : ℝ}
    (hr1 : oddShiftedBohrRadius p γ < r) (hr2 : r < 1) (hμ_nn : 0 ≤ μ r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) +
        μ r * refinedBohrTerm f 0 oddGeomWeightSeq r := by
  have hr_pos : 0 < r := (oddShiftedBohrRadius_pos hp.1 (by linarith)).trans hr1
  have hgt : 1 + γ < (2 / p) * weightTailSum oddGeomWeightSeq 1 r := by
    rw [weightTailSum_oddGeomWeightSeq_one ⟨hr_pos.le, hr2⟩]; exact odd_gt_cond hγ0 hp.1 hr1 hr2
  obtain ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩ := exists_refined_shiftedDisk_m_zero_gt (H := H)
    (μ := μ) hγ0 hγ1 hp isBohrWeightSeq_oddGeomWeightSeq ⟨hr_pos, hr2⟩
    (oddGeomWeightSeq_zero r) hμ_nn hgt
  rw [tsum_norm_mul_oddGeomWeightSeq_eq] at hviol
  exact ⟨f, a₀, hf, ha0_lt, ha0_eq, hviol⟩

/-- **Application (iii) for `oddPowerWeightSeq`**: for `0 ≤ γ < 1`, `p ∈ (0, 2]`,
`0 ≤ r ≤ oddShiftedBohrRadius p γ`, and `μ r = 0` or the sharp `μ`-bound, the full-sequence
`r^{2n+1}` refined Bohr inequality holds on `shiftedDisk γ`. -/
theorem refined_bohr_shiftedDisk_oddPower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ oddShiftedBohrRadius p γ) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      μ r / (1 + γ) ^ 2 * (r ^ 3 / (1 - r ^ 2) ^ 2) ≤
        (p / 2 - r / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (1 + n)‖ * r ^ (2 * n + 1)) +
        μ r * refinedBohrTerm f 0 oddPowerWeightSeq r ≤ 1 := by
  obtain ⟨hR, hposT, hrootT⟩ := odd_root_mem_and_cond hγ0 hp.1
  simpa only [add_comm 1, oddPowerWeightSeq_succ] using refined_shiftedDisk_m_zero_of_root hγ0 hγ1
    hp isBohrWeightSeq_oddPowerWeightSeq oddPowerWeightSeq_zero
    (fun _ ht ↦ weightTailSum_oddPowerWeightSeq_one ht) hR hposT hrootT hf ha₀ ⟨hr0, hr⟩ hμ_nn
    (oddPower_mu_series_sum ⟨hr0, hr.trans_lt hR.2⟩)
    (hμ_cond.imp_right fun h ↦ by simpa only [div_div, mul_comm (1 - r ^ 2) (1 + γ)] using h)

/-- **Application (iii) for `oddPowerWeightSeq` at `μ = 0`**. -/
theorem bohr_shiftedDisk_oddPower_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ oddShiftedBohrRadius p γ) :
    ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (1 + n)‖ * r ^ (2 * n + 1)) ≤ 1 := by
  simpa using refined_bohr_shiftedDisk_oddPower (μ := fun _ ↦ 0) hγ0 hγ1 hp hf ha₀ hr0 hr le_rfl
    (Or.inl rfl)

/-- **Sharpness of Application (iii) for `oddPowerWeightSeq`**. -/
theorem exists_refined_bohr_shiftedDisk_oddPower_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {μ : ℝ → ℝ} {r : ℝ}
    (hr1 : oddShiftedBohrRadius p γ < r) (hr2 : r < 1) (hμ_nn : 0 ≤ μ r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < ‖maclaurinCoeff f 0‖ ^ p +
        (∑' n : ℕ, ‖maclaurinCoeff f (1 + n)‖ * r ^ (2 * n + 1)) +
        μ r * refinedBohrTerm f 0 oddPowerWeightSeq r := by
  have hr_pos : 0 < r := (oddShiftedBohrRadius_pos hp.1 (by linarith)).trans hr1
  have hgt : 1 + γ < (2 / p) * weightTailSum oddPowerWeightSeq 1 r := by
    rw [weightTailSum_oddPowerWeightSeq_one ⟨hr_pos.le, hr2⟩]; exact odd_gt_cond hγ0 hp.1 hr1 hr2
  simpa only [add_comm 1, oddPowerWeightSeq_succ] using exists_refined_shiftedDisk_m_zero_gt
    (H := H) (μ := μ) hγ0 hγ1 hp isBohrWeightSeq_oddPowerWeightSeq ⟨hr_pos, hr2⟩
    (oddPowerWeightSeq_zero r) hμ_nn hgt

/-- **Non-sharpness of the printed Application (iii) radius when `γ > 0`**: for `0 < γ < 1` and
`p ∈ (0, 2]`, `(√(1 + p^2 (1 + γ)) - 1) / (p (1 + γ))` lies strictly below
`oddShiftedBohrRadius p γ`, and both odd refined Bohr inequalities hold throughout
`(R_print, oddShiftedBohrRadius p γ]`. -/
theorem refined_bohr_shiftedDisk_holds_between_printed_and_actual_odd_radius
    {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) :
    let R_print := (Real.sqrt (1 + p ^ 2 * (1 + γ)) - 1) / (p * (1 + γ))
    R_print < oddShiftedBohrRadius p γ ∧
      ∀ r ∈ Set.Ioc R_print (oddShiftedBohrRadius p γ),
        ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
          IsUnitBallHolomorphicOn (shiftedDisk γ) f →
          maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) →
          (∀ (μ : ℝ → ℝ), 0 ≤ μ r →
            (μ r = 0 ∨
              μ r / (1 + γ) ^ 2 * (2 * r ^ 3 / (1 - r ^ 2) ^ 2) ≤
                (p / 2 - r / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) →
            ‖maclaurinCoeff f 0‖ ^ p +
                (∑' n : ℕ, ‖maclaurinCoeff f (2 * n + 1)‖ * r ^ (2 * n + 1)) +
                μ r * refinedBohrTerm f 0 oddGeomWeightSeq r ≤ 1) ∧
          (∀ (μ : ℝ → ℝ), 0 ≤ μ r →
            (μ r = 0 ∨
              μ r / (1 + γ) ^ 2 * (r ^ 3 / (1 - r ^ 2) ^ 2) ≤
                (p / 2 - r / ((1 + γ) * (1 - r ^ 2))) + p * (2 - p) / 4) →
            ‖maclaurinCoeff f 0‖ ^ p +
                (∑' n : ℕ, ‖maclaurinCoeff f (1 + n)‖ * r ^ (2 * n + 1)) +
                μ r * refinedBohrTerm f 0 oddPowerWeightSeq r ≤ 1) := by
  intro R_print
  refine ⟨printedOddShiftedBohrRadius_lt hp.1 hγ0, fun r hr H _ _ _ f a₀ hf ha₀ ↦ ?_⟩
  have hRp_nn : 0 ≤ R_print := div_nonneg (sub_nonneg.mpr
    (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p]))) (mul_nonneg hp.1.le (by linarith))
  have hr0 : 0 ≤ r := hRp_nn.trans hr.1.le
  exact ⟨fun μ hμ_nn hμ_c ↦
      refined_bohr_shiftedDisk_oddGeom hγ0.le hγ1 hp hf ha₀ hr0 hr.2 hμ_nn hμ_c,
    fun μ hμ_nn hμ_c ↦
      refined_bohr_shiftedDisk_oddPower hγ0.le hγ1 hp hf ha₀ hr0 hr.2 hμ_nn hμ_c⟩

end ApplicationIII

end Papers.arxiv_2411_04000
