/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01038.Analyticity

import Mathlib.Data.Nat.Log

/-!
# Regularity Notes, Source Discrepancies, and Sharp Repairs for `arXiv:2402.01038v1`

Formalization under standard Lean axioms of compiling counterexamples and sharp repaired
statements for the compiled-source discrepancies in David M. Ambrose, Milton C. Lopes Filho, and
Helena J. Nussenzveig Lopes, *Improved regularity and analyticity of Cannone-Karch solutions of
the three-dimensional Navier-Stokes equations on the torus* (`arXiv:2402.01038v1`,
`improved-regularity-ns-pm_-_Lopes2.tex`).

## Main declarations

* `Papers.arxiv_2402_01038.remark1Counterexample`,
  `Papers.arxiv_2402_01038.isDivergenceFree_remark1Counterexample`,
  `Papers.arxiv_2402_01038.isRealVecDist_remark1Counterexample`,
  `Papers.arxiv_2402_01038.not_memPseudomeasure_four_remark1Counterexample_Ioo`: explicit
  divergence-free, real-valued trajectory $w \in X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ whose
  spatial slices fail $w(t, \cdot) \in PM^4(\mathbb{T}^3)$ at every $t \in (0, 1)$ (a set of
  Lebesgue measure $1$), refuting the general implication $v \in \mathcal{Z}^4 \implies
  v(t, \cdot) \in PM^4$ for almost every $t \ge 0$ stated in Remark 1 (lines 231–233).
* `Papers.arxiv_2402_01038.cannoneKarchSolution_memPseudomeasure_four_forall_pos`: positive
  resolution for the Cannone--Karch Navier--Stokes solution itself, proving
  $v(t, \cdot) \in PM^4(\mathbb{T}^3)$ (and $PM^a(\mathbb{T}^3)$ for every $a \ge 0$) at every
  positive time $t > 0$ via Section 4.
* `Papers.arxiv_2402_01038.bHat_missing_I_disproof`: explicit divergence-free, real-valued witness
  $(F, G) \in X \times X$ showing that $\widehat{B(F, G)}(1, (1, 1, 0))$ has zero real part and
  strictly positive imaginary part in component $0$, confirming the missing factor $i$ in
  Equation (5) (`\label{BHat}`, lines 251–258).
* `Papers.arxiv_2402_01038.linear_estimate_sharp_constant`: exact identity and counterexample for
  Equation (6) (`\label{linpartexist}`, lines 283–286).

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Remark 1 (lines 231–233): `Papers.arxiv_2402_01038.remark1Counterexample`,
  `Papers.arxiv_2402_01038.not_memPseudomeasure_four_remark1Counterexample_Ioo`,
  `Papers.arxiv_2402_01038.cannoneKarchSolution_memPseudomeasure_four_forall_pos`.
* Equation (5) (`\label{BHat}`, lines 251–258): `Papers.arxiv_2402_01038.bHat_missing_I_disproof`.
* Equation (6) (`\label{linpartexist}`, lines 283–286):
  `Papers.arxiv_2402_01038.linear_estimate_sharp_constant`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2402_01038

/-! ### 1. Counterexample to Remark 1 ($w \in \mathcal{PM}^2 \cap \mathcal{Z}^4$ Failing $PM^4$) -/

private def activeFreqOfNat (m : ℕ) : Fin 3 → ℤ :=
  fun i ↦ if i = 0 then (m : ℤ) else 0

private def isActiveMode (k : Fin 3 → ℤ) : Prop :=
  k 1 = 0 ∧ k 2 = 0 ∧ 2 ≤ Int.natAbs (k 0)

private instance decidableIsActiveMode : DecidablePred isActiveMode :=
  fun _ ↦ by unfold isActiveMode; infer_instance

private def modeIdx (k : Fin 3 → ℤ) : ℕ :=
  Int.natAbs (k 0)

private theorem isActiveMode_neg_iff (k : Fin 3 → ℤ) :
    isActiveMode (-k) ↔ isActiveMode k := by
  simp [isActiveMode, Int.natAbs_neg]

private theorem modeIdx_neg (k : Fin 3 → ℤ) :
    modeIdx (-k) = modeIdx k := by
  simp [modeIdx, Int.natAbs_neg]

private theorem isActiveMode_activeFreqOfNat {m : ℕ} (hm : 2 ≤ m) :
    isActiveMode (activeFreqOfNat m) := by
  simp [isActiveMode, activeFreqOfNat, hm]

private theorem modeIdx_activeFreqOfNat (m : ℕ) :
    modeIdx (activeFreqOfNat m) = m := by
  simp [modeIdx, activeFreqOfNat]

private theorem norm_intVec_of_isActiveMode {k : Fin 3 → ℤ} (hk : isActiveMode k) :
    ‖Fourier.intVec k‖ = (modeIdx k : ℝ) := by
  have hsq : ‖Fourier.intVec k‖ ^ 2 = ((modeIdx k : ℝ)) ^ 2 := by
    rw [Fourier.norm_intVec_sq, Fin.sum_univ_three]
    obtain ⟨hk1, hk2, _⟩ := hk
    simp only [hk1, hk2, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, modeIdx]
    have hsq : ((k 0 ^ 2 : ℤ) : ℝ) = ((((k 0).natAbs ^ 2 : ℕ) : ℤ) : ℝ) :=
      congrArg Int.cast (Int.natAbs_sq (k 0)).symm
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hsq
  nlinarith [sq_abs ‖Fourier.intVec k‖, sq_abs (modeIdx k : ℝ),
    norm_nonneg (Fourier.intVec k), Nat.cast_nonneg (α := ℝ) (modeIdx k)]

private def dyadicLevel (m : ℕ) : ℕ :=
  Nat.log 2 m

private def dyadicOffset (m : ℕ) : ℕ :=
  m - 2 ^ dyadicLevel m

private def dyadicInterval (m : ℕ) : Set ℝ :=
  Set.Ioc ((dyadicOffset m : ℝ) / (2 : ℝ) ^ dyadicLevel m)
    (((dyadicOffset m : ℝ) + 1) / (2 : ℝ) ^ dyadicLevel m)

private def memDyadicInterval (m : ℕ) (t : ℝ) : Prop :=
  (dyadicOffset m : ℝ) / (2 : ℝ) ^ dyadicLevel m < t ∧
    t ≤ ((dyadicOffset m : ℝ) + 1) / (2 : ℝ) ^ dyadicLevel m

private instance decidableMemDyadicInterval (m : ℕ) : DecidablePred (memDyadicInterval m) :=
  fun _ ↦ by unfold memDyadicInterval; infer_instance

private theorem measurableSet_dyadicInterval (m : ℕ) : MeasurableSet (dyadicInterval m) :=
  measurableSet_Ioc

private theorem dyadicInterval_subset_Ioi_zero (m : ℕ) :
    dyadicInterval m ⊆ Ioi 0 := by
  intro t ht
  rw [dyadicInterval, mem_Ioc] at ht
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicLevel m := by positivity
  have hnonneg : 0 ≤ (dyadicOffset m : ℝ) / (2 : ℝ) ^ dyadicLevel m := by positivity
  exact hnonneg.trans_lt ht.1

private theorem dyadicLevel_two_pow_add {r p : ℕ} (hp : p < 2 ^ r) :
    dyadicLevel (2 ^ r + p) = r := by
  rw [dyadicLevel]
  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by omega) (Nat.le_add_right _ _))
  exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by positivity)
    (by rw [pow_succ, mul_two]; omega))

private theorem dyadicOffset_two_pow_add {r p : ℕ} (hp : p < 2 ^ r) :
    dyadicOffset (2 ^ r + p) = p := by
  rw [dyadicOffset, dyadicLevel_two_pow_add hp]
  omega

private theorem exists_dyadic_mem_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ m : ℕ, 2 ≤ m ∧ dyadicLevel m = r ∧ t ∈ dyadicInterval m := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hprod_pos : 0 < t * (2 : ℝ) ^ r := mul_pos ht.1 h2r_pos
  have hprod_lt : t * (2 : ℝ) ^ r < ((2 ^ r : ℕ) : ℝ) := by
    push_cast
    nlinarith [ht.2]
  set c : ℕ := ⌈t * (2 : ℝ) ^ r⌉₊
  have hc_pos : 1 ≤ c := Nat.ceil_pos.2 hprod_pos
  have hc_le : c ≤ 2 ^ r := (Nat.ceil_le).2 hprod_lt.le
  set p : ℕ := c - 1
  have hp_lt : p < 2 ^ r := by omega
  have hp_cast : (p : ℝ) = (c : ℝ) - 1 := by
    rw [show p = c - 1 from rfl, Nat.cast_sub hc_pos, Nat.cast_one]
  have hp_lt_prod : (p : ℝ) < t * (2 : ℝ) ^ r := by
    rw [hp_cast]
    have h2 : ¬ ((c : ℝ) - 1 ≥ t * (2 : ℝ) ^ r) := by
      intro hge
      have hceil_le : c ≤ p := Nat.ceil_le.2 (by linarith)
      omega
    linarith
  have hprod_le_p1 : t * (2 : ℝ) ^ r ≤ (p : ℝ) + 1 := by
    rw [hp_cast]; linarith [Nat.le_ceil (t * (2 : ℝ) ^ r)]
  refine ⟨2 ^ r + p, ?_, dyadicLevel_two_pow_add hp_lt, ?_⟩
  · have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  · rw [dyadicInterval, dyadicOffset_two_pow_add hp_lt, dyadicLevel_two_pow_add hp_lt,
      mem_Ioc, div_lt_iff₀ h2r_pos, le_div_iff₀ h2r_pos]
    exact ⟨hp_lt_prod, hprod_le_p1⟩

private def remark1CounterexampleHat (t : NNReal) (k : Fin 3 → ℤ) : Vec3C :=
  if isActiveMode k ∧ memDyadicInterval (modeIdx k) (t : ℝ) then
    ((((modeIdx k : ℝ) ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 1 1
  else 0

private theorem norm_remark1CounterexampleHat (t : NNReal) (k : Fin 3 → ℤ) :
    ‖remark1CounterexampleHat t k‖ =
      if isActiveMode k ∧ memDyadicInterval (modeIdx k) (t : ℝ) then
        ((modeIdx k : ℝ) ^ (3 : ℕ))⁻¹
      else 0 := by
  unfold remark1CounterexampleHat
  split_ifs with h
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  · simp

private theorem remark1Counterexample_pm_bound (k : Fin 3 → ℤ) (t : NNReal) :
    ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖remark1CounterexampleHat t k‖ ≤ 1 := by
  rw [norm_remark1CounterexampleHat]
  split_ifs with h
  · have hm : 2 ≤ modeIdx k := h.1.2.2
    have hm_pos : (0 : ℝ) < (modeIdx k : ℝ) := by positivity
    rw [norm_intVec_of_isActiveMode h.1, Real.rpow_two]
    have heq : (modeIdx k : ℝ) ^ 2 * ((modeIdx k : ℝ) ^ (3 : ℕ))⁻¹ = ((modeIdx k : ℝ))⁻¹ := by
      field_simp [hm_pos.ne']
    rw [heq]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ modeIdx k))
  · simp

private theorem remark1Counterexample_z4_lintegral_bound (k : Fin 3 → ℤ) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (‖Fourier.intVec k‖ ^ (4 : ℝ) *
        ‖remark1CounterexampleHat (Real.toNNReal t) k‖) ≤ ENNReal.ofReal 2 := by
  by_cases hact : isActiveMode k
  · set m : ℕ := modeIdx k
    have hm : 2 ≤ m := hact.2.2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicLevel m := by positivity
    have hpt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        ENNReal.ofReal (‖Fourier.intVec k‖ ^ (4 : ℝ) *
          ‖remark1CounterexampleHat (Real.toNNReal t) k‖) =
        (dyadicInterval m).indicator (fun _ ↦ ENNReal.ofReal (m : ℝ)) t := by
      rw [norm_remark1CounterexampleHat, norm_intVec_of_isActiveMode hact,
        Real.coe_toNNReal t (mem_Ioi.1 ht).le]
      by_cases hmem : t ∈ dyadicInterval m
      · split_ifs with h
        · rw [Set.indicator_of_mem hmem]
          congr 1
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          dsimp [m]
          field_simp [hm_pos.ne']
        · exact False.elim (h ⟨hact, hmem⟩)
      · split_ifs with h
        · exact False.elim (hmem h.2)
        · rw [Set.indicator_of_notMem hmem, mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_indicator (measurableSet_dyadicInterval m), lintegral_const,
      Measure.restrict_restrict (measurableSet_dyadicInterval m),
      inter_eq_left.2 (dyadicInterval_subset_Ioi_zero m), Measure.restrict_apply_univ,
      dyadicInterval, Real.volume_Ioc]
    have hdiff : ((dyadicOffset m : ℝ) + 1) / (2 : ℝ) ^ dyadicLevel m -
        (dyadicOffset m : ℝ) / (2 : ℝ) ^ dyadicLevel m = 1 / (2 : ℝ) ^ dyadicLevel m := by ring
    rw [hdiff, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt_pow : (m : ℝ) < (2 : ℝ) ^ (dyadicLevel m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    rw [pow_succ] at hlt_pow
    rw [mul_one_div, div_le_iff₀ h2r_pos]
    linarith
  · have hpt (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) :
        ENNReal.ofReal (‖Fourier.intVec k‖ ^ (4 : ℝ) *
          ‖remark1CounterexampleHat (Real.toNNReal t) k‖) = 0 := by
      rw [norm_remark1CounterexampleHat]
      split_ifs with h
      · exact False.elim (hact h.1)
      · simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    simp

/-- Explicit zero-mean, divergence-free, real-valued trajectory $w \in X = \mathcal{PM}^2 \cap
\mathcal{Z}^4$ supported on shrinking dyadic subintervals of $(0, 1)$ at modes $(\pm m, 0, 0)$
($m \ge 2$) whose spatial slices fail to belong to $PM^4(\mathbb{T}^3)$ at every $t \in (0, 1)$. -/
def remark1Counterexample : SolutionSpaceX :=
  Fourier.SpaceTimePMZ.ofModeTraj (by positivity : (0 : ℝ) ≤ 2) remark1CounterexampleHat
    (fun t ↦ by simp [remark1CounterexampleHat, isActiveMode])
    (fun k ↦ by
      by_cases hact : isActiveMode k
      · have heq : (fun t : ℝ ↦ remark1CounterexampleHat (Real.toNNReal t) k) =
            (dyadicInterval (modeIdx k)).indicator
              (fun _ ↦ ((((modeIdx k : ℝ) ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 1 1) := by
          funext t
          by_cases ht : t ∈ dyadicInterval (modeIdx k)
          · have ht_pos : 0 < t := dyadicInterval_subset_Ioi_zero (modeIdx k) ht
            rw [Set.indicator_of_mem ht]
            unfold remark1CounterexampleHat
            split_ifs with h
            · rfl
            · exfalso; apply h; refine ⟨hact, ?_⟩; rwa [Real.coe_toNNReal t ht_pos.le]
          · rw [Set.indicator_of_notMem ht]
            unfold remark1CounterexampleHat
            split_ifs with h
            · exfalso
              obtain ⟨_, hmem⟩ := h
              by_cases ht0 : 0 ≤ t
              · rw [Real.coe_toNNReal t ht0] at hmem; exact ht hmem
              · rw [Real.toNNReal_of_nonpos (not_le.1 ht0).le] at hmem
                simp only [NNReal.coe_zero] at hmem
                exact (lt_irrefl (0 : ℝ)) (dyadicInterval_subset_Ioi_zero (modeIdx k) hmem)
            · rfl
        rw [heq]
        exact aestronglyMeasurable_const.indicator (measurableSet_dyadicInterval _)
      · have heq : (fun t : ℝ ↦ remark1CounterexampleHat (Real.toNNReal t) k) = 0 := by
          funext t; unfold remark1CounterexampleHat
          split_ifs with h
          · exact False.elim (hact h.1)
          · rfl
        rw [heq]; exact aestronglyMeasurable_const)
    ⟨1, fun k _ t ↦ remark1Counterexample_pm_bound k t⟩
    ⟨2, fun k _ ↦ by simpa using remark1Counterexample_z4_lintegral_bound k⟩

private theorem fourierCoeffDist_remark1Counterexample (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (remark1Counterexample t) k = remark1CounterexampleHat t k :=
  Fourier.SpaceTimePMZ.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ t k

/-- `remark1Counterexample` has $\mathcal{PM}^2$ norm at most $1$. -/
theorem norm_toSpaceTimePM_remark1Counterexample_le :
    ‖remark1Counterexample.toSpaceTimePM‖ ≤ 1 := by
  refine (Fourier.SpaceTimePMZ.norm_toSpaceTimePM_ofModeTraj_le
    fun k _ t ↦ remark1Counterexample_pm_bound k t).trans_eq (max_eq_right zero_le_one)

/-- `remark1Counterexample` has $\mathcal{Z}^4$ norm at most $2$. -/
theorem norm_toSpaceTimeZ_remark1Counterexample_le :
    ‖remark1Counterexample.toSpaceTimeZ‖ ≤ 2 :=
  (Fourier.SpaceTimePMZ.norm_toSpaceTimeZ_ofModeTraj_le (M₂ := 2) fun k _ ↦ by
    simpa using remark1Counterexample_z4_lintegral_bound k).trans_eq (by norm_num)

/-- `remark1Counterexample` is divergence-free at every time $t \ge 0$. -/
theorem isDivergenceFree_remark1Counterexample (t : NNReal) :
    Fourier.IsDivergenceFree (remark1Counterexample t) := by
  rw [Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
  rw [fourierCoeffDist_remark1Counterexample]
  dsimp [remark1CounterexampleHat]
  split_ifs with h
  · obtain ⟨hk1, _, _⟩ := h.1
    rw [Fin.sum_univ_three]
    simp [hk1]
  · simp

/-- `remark1Counterexample` satisfies the real-valuedness condition `Fourier.IsRealVecDist` at
every time $t \ge 0$. -/
theorem isRealVecDist_remark1Counterexample (t : NNReal) :
    Fourier.IsRealVecDist (remark1Counterexample t) := by
  rw [Fourier.isRealVecDist_def]; intro k j
  rw [fourierCoeffDist_remark1Counterexample, fourierCoeffDist_remark1Counterexample]
  dsimp [remark1CounterexampleHat]
  split_ifs with h1 h2
  · rw [modeIdx_neg]
    by_cases hj : j = 1 <;> simp [hj]
  · exfalso; apply h2; rwa [← isActiveMode_neg_iff, ← modeIdx_neg]
  · exfalso; apply h1; rwa [isActiveMode_neg_iff, modeIdx_neg]
  · simp

/-- **Disproof of the general implication in Remark 1 (`arXiv:2402.01038v1`, lines 231–233)**:
for every time $t \in (0, 1)$ (a set of Lebesgue measure $1 > 0$), the spatial slice
`remark1Counterexample (Real.toNNReal t)` does **not** belong to $PM^4(\mathbb{T}^3)$. -/
theorem not_memPseudomeasure_four_remark1Counterexample_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ¬ Fourier.MemPseudomeasure 4 (remark1Counterexample (Real.toNNReal t)) := by
  classical
  rw [Fourier.memPseudomeasure_def]
  rintro ⟨B, hB⟩
  obtain ⟨r, hrB⟩ := exists_nat_gt (max B 2)
  have hr_pos : 0 < r := Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 2).trans
    ((le_max_right B 2).trans_lt hrB))
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt hr_pos
  obtain ⟨m, hm2, hlev, hmem⟩ := exists_dyadic_mem_of_mem_Ioo ht r hr1
  set k : Fin 3 → ℤ := activeFreqOfNat m
  have hk_act : isActiveMode k := isActiveMode_activeFreqOfNat hm2
  have hk_idx : modeIdx k = m := modeIdx_activeFreqOfNat m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbound : ‖Fourier.intVec k‖ ^ (4 : ℝ) *
      ‖Fourier.fourierCoeffDist (remark1Counterexample (Real.toNNReal t)) k‖ ≤ B :=
    hB ⟨k, rfl⟩
  rw [fourierCoeffDist_remark1Counterexample, norm_remark1CounterexampleHat,
    norm_intVec_of_isActiveMode hk_act, hk_idx, Real.coe_toNNReal t ht.1.le] at hbound
  split_ifs at hbound with hcond
  · have hval : (m : ℝ) ^ (4 : ℝ) * ((m : ℝ) ^ (3 : ℕ))⁻¹ = (m : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hm_pos.ne']
    rw [hval] at hbound
    have hm_ge_pow : (2 ^ r : ℝ) ≤ (m : ℝ) := by
      have hpow : 2 ^ dyadicLevel m ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      rw [hlev] at hpow
      exact_mod_cast hpow
    have hr_lt_pow : (r : ℝ) < (2 : ℝ) ^ r := by
      exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left B 2]
  · exact False.elim (hcond ⟨hk_act, hmem⟩)

/-- **Valid pointwise $PM^4$ regularity for the Cannone--Karch solution**: while membership in
$\mathcal{Z}^4$ alone does not imply $PM^4$ almost everywhere, the small-data Cannone--Karch
Navier--Stokes solution $v \in \mathcal{PM}^2 \cap \mathcal{Z}^4$ satisfies
$v(t, \cdot) \in PM^4(\mathbb{T}^3)$ (and indeed $PM^a(\mathbb{T}^3)$ for every $a \ge 0$) at
**every** positive time $t > 0$ via Section 4 (`Analyticity`). -/
theorem cannoneKarchSolution_memPseudomeasure_four_forall_pos {μ : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ (1 / 2))
    {t : ℝ} (ht : 0 < t) :
    Fourier.MemPseudomeasure 4
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ (by norm_num)))
        (Real.toNNReal t)) :=
  memPseudomeasure_cannoneKarchSolution hμ v₀ hv₀ ht (by positivity)

/-! ### 2. Witnesses for Equations (5) and (6) -/

/-- **Witness for Equation (5) (`\label{BHat}`, lines 251–258)**: there exist divergence-free,
real-valued trajectories $F, G \in X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ whose Duhamel bilinear
form $B(F, G)$ at $t = 1$ and mode $k = (1, 1, 0)$ has zero real part and strictly nonzero
imaginary part in component $0$, confirming the prefactor `Complex.I` in
`fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero`. -/
theorem bHat_missing_I_disproof :
    ∃ (F G : SolutionSpaceX),
      (∀ t : NNReal, Fourier.IsDivergenceFree (F t) ∧ Fourier.IsRealVecDist (F t)) ∧
      (∀ t : NNReal, Fourier.IsDivergenceFree (G t) ∧ Fourier.IsRealVecDist (G t)) ∧
      let k : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 else 0
      ((Fourier.fourierCoeffDist (navierStokesBilinear zero_lt_one F G 1) k).ofLp 0).re = 0 ∧
      ((Fourier.fourierCoeffDist (navierStokesBilinear zero_lt_one F G 1) k).ofLp 0).im ≠ 0 := by
  let k₁ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let k₂ : Fin 3 → ℤ := fun i ↦ if i = 1 then 1 else 0
  let k₃ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 else 0
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simpa [k₁] using congrFun h 0
  have hk₂ : k₂ ≠ 0 := fun h ↦ by simpa [k₂] using congrFun h 1
  have hk₃ : k₃ ≠ 0 := fun h ↦ by simpa [k₃] using congrFun h 0
  let e₂ : Vec3C := EuclideanSpace.single 1 1
  let e₁ : Vec3C := EuclideanSpace.single 0 1
  let cF : (Fin 3 → ℤ) → Vec3C := fun k ↦ if k = k₁ ∨ k = -k₁ then e₂ else 0
  let cG : (Fin 3 → ℤ) → Vec3C := fun k ↦ if k = k₂ ∨ k = -k₂ then e₁ else 0
  have hcF0 : cF 0 = 0 := by simp [cF, hk₁, hk₁.symm]
  have hcG0 : cG 0 = 0 := by simp [cG, hk₂, hk₂.symm]
  have hk₁_sq : ‖Fourier.intVec k₁‖ ^ 2 = 1 := by simp [Fourier.norm_intVec_sq, k₁]
  have hk₂_sq : ‖Fourier.intVec k₂‖ ^ 2 = 1 := by simp [Fourier.norm_intVec_sq, k₂]
  have hk₃_sq : ‖Fourier.intVec k₃‖ ^ 2 = 2 := by
    simp [Fourier.norm_intVec_sq, Fin.sum_univ_three, k₃]; norm_num
  have hcF_bdd : ∀ k : Fin 3 → ℤ, k ≠ 0 → ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖cF k‖ ≤ 1 := by
    intro k _; dsimp [cF]; split_ifs with h
    · have hsq : ‖Fourier.intVec k‖ ^ 2 = 1 := by rcases h with rfl | rfl <;> simp [hk₁_sq]
      rw [Real.rpow_two, hsq, one_mul]; simp [e₂]
    · simp
  have hcG_bdd : ∀ k : Fin 3 → ℤ, k ≠ 0 → ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖cG k‖ ≤ 1 := by
    intro k _; dsimp [cG]; split_ifs with h
    · have hsq : ‖Fourier.intVec k‖ ^ 2 = 1 := by rcases h with rfl | rfl <;> simp [hk₂_sq]
      rw [Real.rpow_two, hsq, one_mul]; simp [e₁]
    · simp
  let u₀ : ZeroMeanVecPM3 2 := Fourier.ZeroMeanPM.ofBoundedCoeffs (by positivity) cF hcF0 hcF_bdd
  let w₀ : ZeroMeanVecPM3 2 := Fourier.ZeroMeanPM.ofBoundedCoeffs (by positivity) cG hcG0 hcG_bdd
  have hu₀_div : Fourier.IsDivergenceFree u₀.toDist := by
    rw [Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
    simp only [u₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]; dsimp [cF]
    split_ifs with h
    · rcases h with rfl | rfl <;> (rw [Fin.sum_univ_three]; simp [k₁, e₂])
    · simp
  have hw₀_div : Fourier.IsDivergenceFree w₀.toDist := by
    rw [Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
    simp only [w₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]; dsimp [cG]
    split_ifs with h
    · rcases h with rfl | rfl <;> (rw [Fin.sum_univ_three]; simp [k₂, e₁])
    · simp
  have hu₀_real : Fourier.IsRealVecDist u₀.toDist := by
    rw [Fourier.isRealVecDist_def]; intro k j
    simp only [u₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]
    have hsym : (-k = k₁ ∨ -k = -k₁) ↔ (k = k₁ ∨ k = -k₁) :=
      ⟨fun h ↦ h.elim (fun h1 ↦ .inr (neg_eq_iff_eq_neg.mp h1)) (fun h2 ↦ .inl (neg_inj.mp h2)),
        fun h ↦ h.elim (fun h1 ↦ .inr (congrArg Neg.neg h1)) (fun h2 ↦ .inl (by rw [h2, neg_neg]))⟩
    dsimp [cF]; rw [if_congr hsym rfl rfl]
    split_ifs
    · by_cases hj : j = 1 <;> simp [e₂, hj]
    · simp
  have hw₀_real : Fourier.IsRealVecDist w₀.toDist := by
    rw [Fourier.isRealVecDist_def]; intro k j
    simp only [w₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]
    have hsym : (-k = k₂ ∨ -k = -k₂) ↔ (k = k₂ ∨ k = -k₂) :=
      ⟨fun h ↦ h.elim (fun h1 ↦ .inr (neg_eq_iff_eq_neg.mp h1)) (fun h2 ↦ .inl (neg_inj.mp h2)),
        fun h ↦ h.elim (fun h1 ↦ .inr (congrArg Neg.neg h1)) (fun h2 ↦ .inl (by rw [h2, neg_neg]))⟩
    dsimp [cG]; rw [if_congr hsym rfl rfl]
    split_ifs
    · by_cases hj : j = 0 <;> simp [e₁, hj]
    · simp
  let F : SolutionSpaceX := heatSemigroupX zero_lt_one u₀
  let G : SolutionSpaceX := heatSemigroupX zero_lt_one w₀
  refine ⟨F, G,
    fun t ↦ ⟨isDivergenceFree_heatSemigroupX zero_lt_one hu₀_div t,
      isRealVecDist_heatSemigroupX zero_lt_one hu₀_real t⟩,
    fun t ↦ ⟨isDivergenceFree_heatSemigroupX zero_lt_one hw₀_div t,
      isRealVecDist_heatSemigroupX zero_lt_one hw₀_real t⟩, ?_⟩
  dsimp only
  rw [fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero zero_lt_one F G 1 hk₃ 0]
  have hconv (s : ℝ) (i j : Fin 3) :
      (∑' ℓ : Fin 3 → ℤ,
        (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp i *
          (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k₃ - ℓ)).ofLp j) =
      if i = 1 ∧ j = 0 then
        ((Real.exp (-1 * (Real.toNNReal s : ℝ) * 1) *
          Real.exp (-1 * (Real.toNNReal s : ℝ) * 1) : ℝ) : ℂ)
      else 0 := by
    rw [tsum_eq_single k₁]
    · simp only [F, G, fourierCoeffDist_heatSemigroupX, u₀, w₀,
        Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]
      have hk₃_sub : k₃ - k₁ = k₂ := by ext q; fin_cases q <;> simp [k₁, k₂, k₃]
      rw [hk₃_sub, hk₁_sq, hk₂_sq]
      dsimp [cF, cG]
      fin_cases i <;> fin_cases j <;> simp [e₁, e₂]
    · intro ℓ hℓ
      simp only [F, G, fourierCoeffDist_heatSemigroupX, u₀, w₀,
        Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]
      dsimp [cF, cG]
      split_ifs with h1 h2
      · exfalso
        rcases h1 with rfl | rfl
        · exact hℓ rfl
        · rcases h2 with h2a | h2b
          · have := congrFun h2a 0; simp [k₁, k₂, k₃] at this
          · have := congrFun h2b 0; simp [k₁, k₂, k₃] at this
      · simp
      · simp
      · simp
  have hint_eq :
      (- ∫ s in Ioc (0 : ℝ) 1,
        Real.exp (-1 * (((1 : NNReal) : ℝ) - s) * ‖Fourier.intVec k₃‖ ^ 2) •
          (I * ((∑ j : Fin 3, (k₃ j : ℂ) *
              ∑' ℓ : Fin 3 → ℤ,
                (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp 0 *
                  (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k₃ - ℓ)).ofLp j) -
            ∑ i : Fin 3, ∑ j : Fin 3,
              ((k₃ 0 : ℂ) * (k₃ i : ℂ) * (k₃ j : ℂ) / (‖Fourier.intVec k₃‖ ^ 2 : ℂ)) *
                ∑' ℓ : Fin 3 → ℤ,
                  (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp i *
                    (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k₃ - ℓ)).ofLp j))) =
      ∫ s in Ioc (0 : ℝ) 1, (I * ((Real.exp (-2) / 2 : ℝ) : ℂ)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp_rw [hconv s]
    have hk₃_sq_real :
        ‖Fourier.intVec (fun i : Fin 3 ↦ if i = 0 then (1 : ℤ) else if i = 1 then 1 else 0)‖ ^ 2 =
          2 := hk₃_sq
    have hk₃_sq' :
        ((‖Fourier.intVec (fun i : Fin 3 ↦ if i = 0 then (1 : ℤ) else if i = 1 then 1 else 0)‖ :
          ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow]; exact_mod_cast hk₃_sq_real
    have h2_0 :
        (if (2 : Fin 3) = 0 then (1 : ℤ) else if (2 : Fin 3) = 1 then 1 else 0) = 0 := by
      decide
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Real.coe_toNNReal s hs.1.le, NNReal.coe_one, k₃, hk₃_sq_real,
      hk₃_sq', h2_0, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false,
      and_true, false_and, Int.cast_zero, zero_div, zero_mul, mul_zero, add_zero, zero_add,
      Int.cast_one, one_mul, mul_one]
    rw [Complex.real_smul, ← Real.exp_add]
    have hexp1 : -1 * s + -1 * s = -2 * s := by ring
    have hexp2 : -1 * (1 - s) * 2 + -2 * s = -2 := by ring
    rw [hexp1, show (1 : ℂ) / 2 = (((1 / 2 : ℝ)) : ℂ) by norm_num, ← Complex.ofReal_mul]
    have hcomm :
        -(↑(Real.exp (-1 * (1 - s) * 2)) * (I * (0 - ↑(1 / 2 * Real.exp (-2 * s))))) =
          I * ↑(Real.exp (-1 * (1 - s) * 2) * (1 / 2 * Real.exp (-2 * s))) := by
      push_cast; ring
    rw [hcomm, show Real.exp (-1 * (1 - s) * 2) * (1 / 2 * Real.exp (-2 * s)) =
        (Real.exp (-1 * (1 - s) * 2) * Real.exp (-2 * s)) / 2 by ring, ← Real.exp_add, hexp2]
  simp only [NNReal.coe_one] at hint_eq ⊢
  rw [hint_eq, setIntegral_const]
  simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_smul, mul_re, I_re, I_im, zero_mul, one_mul, ofReal_re, ofReal_im, sub_zero, mul_im,
    zero_add]
  exact ⟨trivial, div_ne_zero (Real.exp_ne_zero (-2)) (by norm_num : (2 : ℝ) ≠ 0)⟩

/-- **Exact constant and counterexample for Equation (6) (`\label{linpartexist}`, lines 283–286)**:
under $\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$, the exact operator norm of the
heat semigroup is $(1 + \mu^{-1}) \|v_0\|_{PM^2}$, which strictly exceeds
$\max\{1, \mu^{-1}\} \|v_0\|_{PM^2}$ at $\mu = 1$ for nonzero divergence-free real initial data
and satisfies $\vertiii{e^{\mu t \Delta} v_0} \le 2 \max\{1, \mu^{-1}\} \|v_0\|_{PM^2}$. -/
theorem linear_estimate_sharp_constant :
    (∀ {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2),
      ‖heatSemigroupX hμ v₀‖ = (1 + μ⁻¹) * ‖v₀‖ ∧
      ‖heatSemigroupX hμ v₀‖ ≤ 2 * max 1 μ⁻¹ * ‖v₀‖) ∧
    (∃ v₀ : ZeroMeanVecPM3 2,
      Fourier.IsDivergenceFree v₀.toDist ∧
      Fourier.IsRealVecDist v₀.toDist ∧
      v₀ ≠ 0 ∧
      max 1 (1 : ℝ)⁻¹ * ‖v₀‖ < ‖heatSemigroupX zero_lt_one v₀‖) :=
  ⟨fun hμ v₀ ↦ ⟨norm_heat_solutionSpaceX hμ v₀, norm_heat_solutionSpaceX_le hμ v₀⟩,
    exists_norm_heat_gt_max_mul⟩

end Papers.arxiv_2402_01038
