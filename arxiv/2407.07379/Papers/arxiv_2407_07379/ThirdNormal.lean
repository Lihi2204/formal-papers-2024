module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07379.ThirdAbnormal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Third Lorentzian Problem on the Heisenberg Group: Normal PMP and Geodesics

Normal case (`ν = -1`) of Pontryagin's Maximum Principle for the third left-invariant Lorentzian
problem on the three-dimensional Heisenberg group `ℝ × ℝ × ℝ`:

* Complete four-region maximization classification of `pontryagin3Norm h` over `controlSet3`
  (`bddAbove_pontryagin3Norm_iff` and Region 1–4 theorems).
* Normal Hamiltonian `hamiltonian3`, canonical-to-left-invariant Hamiltonian ODE equivalence
  `hamiltonian3_canonical_ode_iff`, and conservation `hasDerivAt_hamiltonian3_zero`.
* Explicit polynomial unit-speed timelike normal geodesics (`normConstC3`, `normCovec3`,
  `normControl3`, `normTraj3`, `normCanonCovec3`) achieving Lorentzian length `t₁` on `[0, t₁]`,
  full PMP condition `normTraj3_pmp_extremal`, and ODE uniqueness (`eq_normCovec3_of_ode`,
  `eq_normTraj3_of_ode`).

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `not_bddAbove_pontryagin3Norm_of_fst_nonneg`, `not_bddAbove_pontryagin3Norm_case2`,
  `not_bddAbove_pontryagin3Norm_case3`, `not_bddAbove_pontryagin3Norm_case4_lt_one`,
  `isGreatest_pontryagin3Norm_case4_gt_one`, `isGreatest_pontryagin3Norm_case4_eq_one`,
  `pontryagin3Norm_eq_zero_iff_case4_eq_one`, `pontryagin3Norm_eq_zero_unit_iff_case4_eq_one`,
  `bddAbove_pontryagin3Norm_iff`.
* `hamiltonian3`, `hamiltonian3_eq_lorentzQuad23`, `hamiltonian3_eq_neg_half_and_region_iff`,
  `partial_hamiltonian3_leftInvHam3`, `hamiltonian3_canonical_ode_iff`,
  `hasDerivAt_hamiltonian3_zero`.
* `normConstC3`, `normCovec3`, `normControl3`, `normTraj3`, `normCanonCovec3`,
  `hasDerivAt_normTraj3`, `hasDerivAt_normCovec3`, `hasDerivAt_normCanonCovec3`,
  `isGreatest_pontryagin3Norm_normCovec3`, `isAdmissible3_normTraj3`, `lorentzianLength3_normTraj3`,
  `hasDerivAt_normTraj3_coords`, `normTraj3_pmp_extremal`, `eq_normCovec3_of_ode`,
  `eq_normTraj3_of_ode`, `normTraj3_z_sub_zero_witness`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08, Subsection 4.3,
  lines 741–791).

## Formalization Notes

* Subsection 4.3, line 777 (`arXiv:2407.07379`, 2025-07-08): in `z = h₃ t - c h₂₀ t² - c³ t³ / 3`,
  the linear coefficient written `h₃` omits the subscript `0` and denotes `h₃₀` rather than
  `h₃(t) = h₃₀ - 2 c h₂₀ t - 2 c³ t²` (`normTraj3_z_sub_zero_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07379

open Filter MeasureTheory Set Topology Heisenberg

/-! ### Normal Case of Pontryagin's Maximum Principle (`ν = -1`) -/

section NormalPMP

/-- Normal Region 1 (`0 ≤ h₁`): `pontryagin3Norm h` is unbounded above on `controlSet3`. -/
theorem not_bddAbove_pontryagin3Norm_of_fst_nonneg {h : ℝ × ℝ × ℝ} (hh1 : 0 ≤ h.1) :
    ¬ BddAbove ((pontryagin3Norm h) '' controlSet3) := by
  refine not_bddAbove_image_of_ray_third (u := fun k ↦ (k, 0, 0)) (c := h.1 + 1) (k₀ := 0)
    (fun k hk ↦ by rw [mem_controlSet3_iff]; exact ⟨by nlinarith, hk⟩) (by linarith) fun k hk ↦ ?_
  rw [pontryagin3Norm_eq, show k ^ 2 - (0 : ℝ) ^ 2 - 0 ^ 2 = k ^ 2 by ring, Real.sqrt_sq hk]
  linarith

/-- Normal Region 2 (`0 < h₂² + h₃² - h₁²`): `pontryagin3Norm h` is unbounded above on
`controlSet3`. -/
theorem not_bddAbove_pontryagin3Norm_case2 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    ¬ BddAbove ((pontryagin3Norm h) '' controlSet3) := by
  obtain ⟨hmem, htend⟩ := tendsto_pontryagin3Abn_case3 hh
  refine not_bddAbove_of_tendsto_ray_third hmem (htend.congr fun k ↦ ?_)
  rw [pontryagin3Norm_eq, pontryagin3Abn_def, show (k * √(h.2.1 ^ 2 + h.2.2 ^ 2)) ^ 2 -
    (k * h.2.1) ^ 2 - (k * h.2.2) ^ 2 = 0 by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
    Real.sqrt_zero, add_zero]

/-- Normal Region 3 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): `pontryagin3Norm h` is unbounded above on
`controlSet3`. -/
theorem not_bddAbove_pontryagin3Norm_case3 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) :
    ¬ BddAbove ((pontryagin3Norm h) '' controlSet3) := by
  let R := -h.1
  have hR : 0 < R := neg_pos.mpr hh1
  let u : ℝ → ℝ × ℝ × ℝ := fun k ↦ (k * √(k ^ 2 * R ^ 2 + 1), k ^ 2 * h.2.1, k ^ 2 * h.2.2)
  have hu_quad : ∀ k : ℝ, (u k).1 ^ 2 - (u k).2.1 ^ 2 - (u k).2.2 ^ 2 = k ^ 2 := fun k ↦ by
    dsimp [u, R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination -(k ^ 4) * hh
  rintro ⟨M, hM⟩
  let k := max M 0 + 2
  have hk_pos : 0 < k := by positivity
  have hne : k * R ≠ 0 := mul_ne_zero hk_pos.ne' hR.ne'
  have hu_mem : u k ∈ controlSet3 := by
    rw [mem_controlSet3_iff]
    exact ⟨by linarith [hu_quad k, sq_nonneg k], mul_nonneg hk_pos.le (Real.sqrt_nonneg _)⟩
  have hinv : (k * R) * (1 / (2 * (k * R))) = 1 / 2 := by
    rw [mul_one_div, mul_comm 2 (k * R), div_mul_eq_div_div, div_self hne]
  have hsqrt_le : √(k ^ 2 * R ^ 2 + 1) ≤ k * R + 1 / (2 * (k * R)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hexp : (k * R + 1 / (2 * (k * R))) ^ 2 =
        k ^ 2 * R ^ 2 + 1 + (1 / (2 * (k * R))) ^ 2 := by linear_combination 2 * hinv
    linarith [sq_nonneg (1 / (2 * (k * R)))]
  have hmul_le : k * R * √(k ^ 2 * R ^ 2 + 1) ≤ k ^ 2 * R ^ 2 + 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (mul_pos hk_pos hR).le
    have h2 : k * R * (k * R + 1 / (2 * (k * R))) = k ^ 2 * R ^ 2 + 1 / 2 := by
      linear_combination hinv
    linarith
  have hval : k - 1 / 2 ≤ pontryagin3Norm h (u k) := by
    rw [pontryagin3Norm_eq, hu_quad k, Real.sqrt_sq hk_pos.le]; dsimp [u]
    have hR2 : k ^ 2 * h.2.1 * h.2.1 + k ^ 2 * h.2.2 * h.2.2 = k ^ 2 * R ^ 2 := by
      dsimp [R]; linear_combination k ^ 2 * hh
    have h1 : k * √(k ^ 2 * R ^ 2 + 1) * h.1 = -(k * R * √(k ^ 2 * R ^ 2 + 1)) := by dsimp [R]; ring
    linarith
  linarith [hM ⟨u k, hu_mem, rfl⟩, show M + 2 ≤ k by dsimp [k]; linarith [le_max_left M 0]]

private lemma normal_region4_upper_bound_third {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0) (hu : u ∈ controlSet3) :
    u.2.1 * h.2.1 + u.2.2 * h.2.2 ≤ √(u.2.1 ^ 2 + u.2.2 ^ 2) * √(h.2.1 ^ 2 + h.2.2 ^ 2) ∧
      √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) * √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) +
          √(u.2.1 ^ 2 + u.2.2 ^ 2) * √(h.2.1 ^ 2 + h.2.2 ^ 2) ≤ -u.1 * h.1 ∧
      pontryagin3Norm h u ≤
        √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) * (1 - √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)) := by
  rcases mem_controlSet3_iff.mp hu with ⟨huq, hu1⟩
  let ρ := √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
  let R := √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)
  let a := √(u.2.1 ^ 2 + u.2.2 ^ 2)
  let b := √(h.2.1 ^ 2 + h.2.2 ^ 2)
  have hρ_sq : ρ ^ 2 = u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 := Real.sq_sqrt huq
  have hR_sq : R ^ 2 = h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := Real.sq_sqrt (by linarith)
  have ha_sq : a ^ 2 = u.2.1 ^ 2 + u.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : u.2.1 * h.2.1 + u.2.2 * h.2.2 ≤ a * b := by
    refine le_of_sq_le_sq_nonneg_third ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hid : (a * b) ^ 2 - (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 =
        (u.2.1 * h.2.2 - u.2.2 * h.2.1) ^ 2 := by rw [mul_pow, ha_sq, hb_sq]; ring
    linarith [sq_nonneg (u.2.1 * h.2.2 - u.2.2 * h.2.1)]
  have hcs2 : ρ * R + a * b ≤ -u.1 * h.1 := by
    refine le_of_sq_le_sq_nonneg_third ?_ (by nlinarith)
    have hu1_sq : u.1 ^ 2 = ρ ^ 2 + a ^ 2 := by linarith
    have hh1_sq : h.1 ^ 2 = R ^ 2 + b ^ 2 := by linarith
    have hid : (-u.1 * h.1) ^ 2 - (ρ * R + a * b) ^ 2 = (ρ * b - a * R) ^ 2 := by
      calc (-u.1 * h.1) ^ 2 - (ρ * R + a * b) ^ 2
          = u.1 ^ 2 * h.1 ^ 2 - (ρ * R + a * b) ^ 2 := by ring
        _ = (ρ ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2) - (ρ * R + a * b) ^ 2 := by rw [hu1_sq, hh1_sq]
        _ = (ρ * b - a * R) ^ 2 := by ring
    linarith [sq_nonneg (ρ * b - a * R)]
  refine ⟨hcs1, hcs2, ?_⟩
  rw [pontryagin3Norm_eq]
  change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ ≤ ρ * (1 - R)
  linarith

/-- Normal Region 4a (`h₂² + h₃² - h₁² < 0`, `h₁ < 0`, `√(h₁² - h₂² - h₃²) < 1`):
`pontryagin3Norm h` is unbounded above on `controlSet3`. -/
theorem not_bddAbove_pontryagin3Norm_case4_lt_one {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0)
    (hR : √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) < 1) :
    ¬ BddAbove ((pontryagin3Norm h) '' controlSet3) := by
  let R := √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := Real.sq_sqrt (by linarith)
  refine not_bddAbove_image_of_ray_third (u := fun k ↦ (-k * h.1, k * h.2.1, k * h.2.2))
    (c := R * (1 - R)) (k₀ := 0) (fun k hk ↦ ?_) (mul_pos hR_pos (by linarith)) fun k hk ↦ ?_
  · rw [mem_controlSet3_iff]
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 by
      linarith)], by nlinarith⟩
  · rw [pontryagin3Norm_eq, show (-k * h.1) ^ 2 - (k * h.2.1) ^ 2 - (k * h.2.2) ^ 2 =
      (k * R) ^ 2 by linear_combination -(k ^ 2) * hR_sq, Real.sqrt_sq (mul_nonneg hk hR_pos.le)]
    have hkR : k * R ^ 2 = k * h.1 ^ 2 - k * h.2.1 ^ 2 - k * h.2.2 ^ 2 := by rw [hR_sq]; ring
    linarith

/-- Normal Region 4b (`h₁ < 0` and `1 < √(h₁² - h₂² - h₃²)`): `pontryagin3Norm h` has maximum `0`
on `controlSet3`, attained uniquely at `u = 0`. -/
theorem isGreatest_pontryagin3Norm_case4_gt_one {h : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : 1 < √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)) :
    IsGreatest ((pontryagin3Norm h) '' controlSet3) 0 ∧
      ∀ u ∈ controlSet3, pontryagin3Norm h u = 0 ↔ u = 0 := by
  have hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0 := by
    linarith [Real.sqrt_pos.mp (lt_trans zero_lt_one hR)]
  refine ⟨⟨⟨0, zero_mem_controlSet3, pontryagin3Norm_zero_right h⟩, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, hub⟩ := normal_region4_upper_bound_third hh hh1 hu
    nlinarith [Real.sqrt_nonneg (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)]
  · intro u hu; refine ⟨fun heq ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    obtain ⟨_, _, hub⟩ := normal_region4_upper_bound_third hh hh1 hu
    have hρ_zero : √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) = 0 := by
      nlinarith [Real.sqrt_nonneg (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)]
    rw [pontryagin3Norm_eq, hρ_zero, add_zero, ← pontryagin3Abn_def] at heq
    by_contra hne; exact (pontryagin3Abn_neg_of_case2 hh hh1 hu hne).ne heq

/-- Normal Region 4c (`h₁ < 0` and `h₁² - h₂² - h₃² = 1`): `pontryagin3Norm h` has maximum `0` on
`controlSet3`. -/
theorem isGreatest_pontryagin3Norm_case4_eq_one {h : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) :
    IsGreatest ((pontryagin3Norm h) '' controlSet3) 0 := by
  refine ⟨⟨0, zero_mem_controlSet3, pontryagin3Norm_zero_right h⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨_, _, hub⟩ := normal_region4_upper_bound_third (by linarith) hh1 hu
  rwa [hR, Real.sqrt_one, sub_self, mul_zero] at hub

/-- Normal Region 4c (`h₁ < 0` and `h₁² - h₂² - h₃² = 1`): on `controlSet3`,
`pontryagin3Norm h u = 0` holds if and only if `u = (-ρ h₁, ρ h₂, ρ h₃)` for some `ρ ≥ 0`. -/
theorem pontryagin3Norm_eq_zero_iff_case4_eq_one {h u : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) (hu : u ∈ controlSet3) :
    pontryagin3Norm h u = 0 ↔ ∃ ρ ≥ 0, u = (-ρ * h.1, ρ * h.2.1, ρ * h.2.2) := by
  constructor
  · intro hp
    rcases mem_controlSet3_iff.mp hu with ⟨huq, hu1⟩
    obtain ⟨hcs1, hcs2, _⟩ := normal_region4_upper_bound_third (by linarith) hh1 hu
    rw [hR, Real.sqrt_one, mul_one] at hcs2
    let ρ := √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
    let a := √(u.2.1 ^ 2 + u.2.2 ^ 2)
    let b := √(h.2.1 ^ 2 + h.2.2 ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_sq : ρ ^ 2 = u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 := Real.sq_sqrt huq
    have ha_sq : a ^ 2 = u.2.1 ^ 2 + u.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [pontryagin3Norm_eq] at hp
    change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ = 0 at hp
    have heq_cs2 : ρ + a * b = -u.1 * h.1 := by linarith
    have hu1_sq : u.1 ^ 2 = ρ ^ 2 + a ^ 2 := by linarith
    have hh1_sq : h.1 ^ 2 = 1 + b ^ 2 := by linarith
    have hab_eq : (ρ * b - a) ^ 2 = 0 := by
      have hid : (-u.1 * h.1) ^ 2 - (ρ + a * b) ^ 2 = (ρ * b - a) ^ 2 := by
        calc (-u.1 * h.1) ^ 2 - (ρ + a * b) ^ 2
            = u.1 ^ 2 * h.1 ^ 2 - (ρ + a * b) ^ 2 := by ring
          _ = (ρ ^ 2 + a ^ 2) * (1 + b ^ 2) - (ρ + a * b) ^ 2 := by rw [hu1_sq, hh1_sq]
          _ = (ρ * b - a) ^ 2 := by ring
      rw [← hid, heq_cs2, sub_self]
    have ha_eq : a = ρ * b := by linarith [sq_eq_zero_iff.mp hab_eq]
    have hu1_sq_eq : u.1 ^ 2 = (-ρ * h.1) ^ 2 := by
      rw [hu1_sq, ha_eq]
      calc ρ ^ 2 + (ρ * b) ^ 2 = ρ ^ 2 * (1 + b ^ 2) := by ring
        _ = ρ ^ 2 * h.1 ^ 2 := by rw [← hh1_sq]
        _ = (-ρ * h.1) ^ 2 := by ring
    have hu1_eq : u.1 = -ρ * h.1 := le_antisymm
      (le_of_sq_le_sq_nonneg_third hu1_sq_eq.le (by nlinarith))
      (le_of_sq_le_sq_nonneg_third hu1_sq_eq.symm.le hu1)
    have hz : u.1 + ρ * h.1 = 0 := by linarith
    have hrem : (u.2.1 - ρ * h.2.1) ^ 2 + (u.2.2 - ρ * h.2.2) ^ 2 = 0 := by
      have hid : (u.2.1 - ρ * h.2.1) ^ 2 + (u.2.2 - ρ * h.2.2) ^ 2 =
          (u.1 + ρ * h.1) ^ 2 + (ρ ^ 2 - (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) -
            2 * ρ * (u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ) -
            ρ ^ 2 * (h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 - 1) := by ring
      rw [hid, hz, hp, hρ_sq, hR]; ring
    have hu2 : u.2.1 = ρ * h.2.1 := by
      nlinarith [sq_nonneg (u.2.1 - ρ * h.2.1), sq_nonneg (u.2.2 - ρ * h.2.2)]
    have hu3 : u.2.2 = ρ * h.2.2 := by
      nlinarith [sq_nonneg (u.2.1 - ρ * h.2.1), sq_nonneg (u.2.2 - ρ * h.2.2)]
    exact ⟨ρ, hρ_nn, Prod.ext hu1_eq (Prod.ext hu2 hu3)⟩
  · rintro ⟨ρ, hρ, rfl⟩
    rw [pontryagin3Norm_eq, show (-ρ * h.1) ^ 2 - (ρ * h.2.1) ^ 2 - (ρ * h.2.2) ^ 2 = ρ ^ 2 by
      linear_combination ρ ^ 2 * hR, Real.sqrt_sq hρ]
    linear_combination -ρ * hR

/-- Normal Region 4c with unit-speed normalization `u₁² - u₂² - u₃² = 1`: `pontryagin3Norm h u = 0`
holds on `controlSet3` if and only if `u = (-h₁, h₂, h₃)`. -/
theorem pontryagin3Norm_eq_zero_unit_iff_case4_eq_one {h u : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1)
    (hu : u ∈ controlSet3) (hunit : u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 = 1) :
    pontryagin3Norm h u = 0 ↔ u = (-h.1, h.2.1, h.2.2) := by
  rw [pontryagin3Norm_eq_zero_iff_case4_eq_one hh1 hR hu]
  refine ⟨?_, fun h0 ↦ ⟨1, zero_le_one, by rw [h0]; ext <;> simp⟩⟩
  rintro ⟨ρ, hρ, rfl⟩
  have hρ2 : ρ ^ 2 = 1 ^ 2 := by linear_combination hunit - ρ ^ 2 * hR
  have hρ1 : ρ = 1 := le_antisymm (le_of_sq_le_sq_nonneg_third hρ2.le zero_le_one)
    (le_of_sq_le_sq_nonneg_third hρ2.symm.le hρ)
  rw [hρ1]; ext <;> simp

/-- Global boundedness characterization across all covectors `h : ℝ × ℝ × ℝ`:
`pontryagin3Norm h` is bounded above on `controlSet3` if and only if `h₁ < 0` and
`1 ≤ √(h₁² - h₂² - h₃²)`. -/
theorem bddAbove_pontryagin3Norm_iff (h : ℝ × ℝ × ℝ) :
    BddAbove ((pontryagin3Norm h) '' controlSet3) ↔
      h.1 < 0 ∧ 1 ≤ √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) := by
  constructor
  · intro hbdd
    rcases covector_quad_trichotomy3 h with ⟨_, hh1⟩ | ⟨hh, hh1⟩ | hh | ⟨hh, hh1⟩
    · exact absurd hbdd (not_bddAbove_pontryagin3Norm_of_fst_nonneg hh1)
    · refine ⟨hh1, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_bddAbove_pontryagin3Norm_case4_lt_one hh hh1 hlt hbdd
    · exact absurd hbdd (not_bddAbove_pontryagin3Norm_case2 hh)
    · exact absurd hbdd (not_bddAbove_pontryagin3Norm_case3 hh hh1)
  · rintro ⟨hh1, hR⟩
    rcases eq_or_lt_of_le hR with heq | hgt
    · have hnn : 0 ≤ h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := by
        by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at heq; norm_num at heq
      have hsq := congrArg (· ^ 2) heq.symm
      rw [Real.sq_sqrt hnn, one_pow] at hsq
      exact (isGreatest_pontryagin3Norm_case4_eq_one hh1 hsq).bddAbove
    · exact (isGreatest_pontryagin3Norm_case4_gt_one hh1 hgt).1.bddAbove

/-! #### Normal Hamiltonian System and Explicit Polynomial Geodesic Family -/

/-- Left-invariant normal Hamiltonian `hamiltonian3 h = (-h₁² + h₂² + h₃²) / 2` for the third
Lorentzian problem (Subsection 4.3, line 743). -/
def hamiltonian3 (h : ℝ × ℝ × ℝ) : ℝ := (-h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) / 2

lemma hamiltonian3_def (h : ℝ × ℝ × ℝ) :
    hamiltonian3 h = (-h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) / 2 := by rfl

/-- `hamiltonian3 h = lorentzQuad23 h / 2`. -/
theorem hamiltonian3_eq_lorentzQuad23 (h : ℝ × ℝ × ℝ) : hamiltonian3 h = lorentzQuad23 h / 2 := by
  rw [hamiltonian3_def, lorentzQuad23_def]

/-- Characterization of the normal covector domain `h₁ < -√(h₂² + h₃²)` and unit level
`hamiltonian3 h = -1 / 2` (line 743). -/
theorem hamiltonian3_eq_neg_half_and_region_iff (h : ℝ × ℝ × ℝ) :
    (hamiltonian3 h = -1 / 2 ∧ h.1 < -√(h.2.1 ^ 2 + h.2.2 ^ 2)) ↔
      (h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1 ∧ h.1 < 0) := by
  rw [hamiltonian3_def]
  constructor
  · rintro ⟨hH, hlt⟩
    exact ⟨by linarith, lt_of_lt_of_le hlt (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩
  · rintro ⟨hq, hh1⟩
    refine ⟨by linarith, ?_⟩
    have hlt_sq : √(h.2.1 ^ 2 + h.2.2 ^ 2) ^ 2 < (-h.1) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    linarith [lt_of_sq_lt_sq_nonneg_third hlt_sq (by linarith)]

private lemma hasDerivAt_quad_half_third (α β γ x : ℝ) :
    HasDerivAt (fun s ↦ α * (β + γ * s) ^ 2 / 2) (α * γ * (β + γ * x)) x :=
  (((((hasDerivAt_id x).const_mul γ).const_add β).pow 2).const_mul α
    |>.div_const 2).congr_deriv (by dsimp; ring)

private lemma hasDerivAt_sum3_quad_half (β₁ γ₁ β₂ γ₂ β₃ γ₃ x : ℝ) :
    HasDerivAt (fun s ↦ (-(β₁ + γ₁ * s) ^ 2 + (β₂ + γ₂ * s) ^ 2 + (β₃ + γ₃ * s) ^ 2) / 2)
      (-γ₁ * (β₁ + γ₁ * x) + γ₂ * (β₂ + γ₂ * x) + γ₃ * (β₃ + γ₃ * x)) x := by
  have h1 := hasDerivAt_quad_half_third (-1) β₁ γ₁ x
  have h2 := hasDerivAt_quad_half_third 1 β₂ γ₂ x
  have h3 := hasDerivAt_quad_half_third 1 β₃ γ₃ x
  exact (((h1.add h2).add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)

/-- Partial derivatives of the canonical normal Hamiltonian
`H(q, p) = hamiltonian3 (leftInvHam3 q p)` with respect to `p = (a, b, c)` and `q = (x, y, z)`,
matching lines 747–757 (`q' = ∂H / ∂p`, `p' = -∂H / ∂q`). -/
theorem partial_hamiltonian3_leftInvHam3 (q p : ℝ × ℝ × ℝ) :
    let h := leftInvHam3 q p
    HasDerivAt (fun a ↦ hamiltonian3 (leftInvHam3 q (a, p.2.1, p.2.2))) (-h.1 + h.2.1 - h.2.2) p.1 ∧
    HasDerivAt (fun b ↦ hamiltonian3 (leftInvHam3 q (p.1, b, p.2.2))) (-h.1 - h.2.1 - h.2.2) p.2.1 ∧
    HasDerivAt (fun c ↦ hamiltonian3 (leftInvHam3 q (p.1, p.2.1, c)))
      ((-q.1 + q.2.1) * h.1 / 2 - (q.1 + q.2.1) * h.2.1 / 2 +
        (2 - q.1 + q.2.1) * h.2.2 / 2) p.2.2 ∧
    HasDerivAt (fun x ↦ hamiltonian3 (leftInvHam3 (x, q.2.1, q.2.2) p))
      (-(h.1 + h.2.1 + h.2.2) * p.2.2 / 2) q.1 ∧
    HasDerivAt (fun y ↦ hamiltonian3 (leftInvHam3 (q.1, y, q.2.2) p))
      (-(-h.1 + h.2.1 - h.2.2) * p.2.2 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ hamiltonian3 (leftInvHam3 (q.1, q.2.1, z) p)) 0 q.2.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_sum3_quad_half (p.2.1 + p.2.2 * (q.1 - q.2.1) / 2) 1
      (-p.2.1 - p.2.2 * (q.1 + q.2.1) / 2) 1 (-p.2.1 + p.2.2 * (2 - q.1 + q.2.1) / 2) (-1) p.1)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
        dsimp; rw [hamiltonian3_def, leftInvHam3_def]; ring)).congr_deriv
      (by rw [leftInvHam3_def]; ring)
  · exact ((hasDerivAt_sum3_quad_half (p.1 + p.2.2 * (q.1 - q.2.1) / 2) 1
      (p.1 - p.2.2 * (q.1 + q.2.1) / 2) (-1) (-p.1 + p.2.2 * (2 - q.1 + q.2.1) / 2) (-1) p.2.1)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
        dsimp; rw [hamiltonian3_def, leftInvHam3_def]; ring)).congr_deriv
      (by rw [leftInvHam3_def]; ring)
  · exact ((hasDerivAt_sum3_quad_half (p.1 + p.2.1) ((q.1 - q.2.1) / 2) (p.1 - p.2.1)
      (-(q.1 + q.2.1) / 2) (-p.1 - p.2.1) ((2 - q.1 + q.2.1) / 2) p.2.2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun c ↦ by
        dsimp; rw [hamiltonian3_def, leftInvHam3_def]; ring)).congr_deriv
      (by rw [leftInvHam3_def]; ring)
  · exact ((hasDerivAt_sum3_quad_half (p.1 + p.2.1 - p.2.2 * q.2.1 / 2) (p.2.2 / 2)
      (p.1 - p.2.1 - p.2.2 * q.2.1 / 2) (-p.2.2 / 2)
      (-p.1 - p.2.1 + p.2.2 * (2 + q.2.1) / 2) (-p.2.2 / 2) q.1)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        dsimp; rw [hamiltonian3_def, leftInvHam3_def]; ring)).congr_deriv
      (by rw [leftInvHam3_def]; ring)
  · exact ((hasDerivAt_sum3_quad_half (p.1 + p.2.1 + p.2.2 * q.1 / 2) (-p.2.2 / 2)
      (p.1 - p.2.1 - p.2.2 * q.1 / 2) (-p.2.2 / 2)
      (-p.1 - p.2.1 + p.2.2 * (2 - q.1) / 2) (p.2.2 / 2) q.2.1)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp; rw [hamiltonian3_def, leftInvHam3_def]; ring)).congr_deriv
      (by rw [leftInvHam3_def]; ring)
  · exact (hasDerivAt_const q.2.2 (hamiltonian3 (leftInvHam3 q p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [hamiltonian3_def, leftInvHam3_def])

/-- Equivalence between the canonical normal ODE system (lines 747–757) and the left-invariant
normal ODE `q' = frameEquiv3 q (-h₁, h₂, h₃)`, `h₁' = 2 c h₂`, `h₂' = 2 c (h₁ + h₃)`,
`h₃' = -2 c h₂` (`c = h₁ + h₃`) for `h(s) = leftInvHam3 (q s) (p s)`. -/
theorem hamiltonian3_canonical_ode_iff {q p : ℝ → ℝ × ℝ × ℝ} {t : ℝ} :
    (let h := leftInvHam3 (q t) (p t);
      HasDerivAt q (-h.1 + h.2.1 - h.2.2, -h.1 - h.2.1 - h.2.2,
        (-(q t).1 + (q t).2.1) * h.1 / 2 - ((q t).1 + (q t).2.1) * h.2.1 / 2 +
          (2 - (q t).1 + (q t).2.1) * h.2.2 / 2) t ∧
        HasDerivAt p ((h.1 + h.2.1 + h.2.2) * (p t).2.2 / 2,
          (-h.1 + h.2.1 - h.2.2) * (p t).2.2 / 2, 0) t) ↔
      (let h := fun s ↦ leftInvHam3 (q s) (p s);
        let c := (h t).1 + (h t).2.2;
        HasDerivAt q (frameEquiv3 (q t) (-(h t).1, (h t).2.1, (h t).2.2)) t ∧
          HasDerivAt h (2 * c * (h t).2.1, 2 * c ^ 2, -2 * c * (h t).2.1) t) := by
  dsimp only
  let u : ℝ → ℝ × ℝ × ℝ := fun s ↦
    (-(leftInvHam3 (q s) (p s)).1, (leftInvHam3 (q s) (p s)).2.1, (leftInvHam3 (q s) (p s)).2.2)
  have hframe : (-(leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.1 -
      (leftInvHam3 (q t) (p t)).2.2,
      -(leftInvHam3 (q t) (p t)).1 - (leftInvHam3 (q t) (p t)).2.1 -
        (leftInvHam3 (q t) (p t)).2.2,
      (-(q t).1 + (q t).2.1) * (leftInvHam3 (q t) (p t)).1 / 2 -
        ((q t).1 + (q t).2.1) * (leftInvHam3 (q t) (p t)).2.1 / 2 +
        (2 - (q t).1 + (q t).2.1) * (leftInvHam3 (q t) (p t)).2.2 / 2) =
      frameEquiv3 (q t) (u t) := by rw [frameEquiv3_def]; dsimp [u]; ext <;> ring
  rw [hframe]; refine and_congr_right fun hq ↦ ?_
  have hp_eq : (((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.1 +
      (leftInvHam3 (q t) (p t)).2.2) * (p t).2.2 / 2,
      (-(leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.1 -
        (leftInvHam3 (q t) (p t)).2.2) * (p t).2.2 / 2, (0 : ℝ)) =
      ((-(u t).1 + (u t).2.1 + (u t).2.2) * (p t).2.2 / 2,
        ((u t).1 + (u t).2.1 - (u t).2.2) * (p t).2.2 / 2, 0) := by dsimp [u]; ext <;> ring
  have hh_eq : (2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) *
      (leftInvHam3 (q t) (p t)).2.1,
      2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) ^ 2,
      -2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) *
        (leftInvHam3 (q t) (p t)).2.1) =
      (2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) * (u t).2.1,
        2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) * (-(u t).1 + (u t).2.2),
        -2 * ((leftInvHam3 (q t) (p t)).1 + (leftInvHam3 (q t) (p t)).2.2) * (u t).2.1) := by
    dsimp [u]; ext <;> ring
  rw [hp_eq, hh_eq, (hasDerivAt_leftInvHam3_iff_canonAdjoint3 hq).symm]

/-- Conservation of `hamiltonian3` along any solution of the normal covector ODE
`h₁' = 2 c h₂`, `h₂' = 2 c²`, `h₃' = -2 c h₂` (`c = h₁ + h₃`). -/
theorem hasDerivAt_hamiltonian3_zero {h : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hh : let c := (h t).1 + (h t).2.2
      HasDerivAt h (2 * c * (h t).2.1, 2 * c ^ 2, -2 * c * (h t).2.1) t) :
    HasDerivAt (fun s ↦ hamiltonian3 (h s)) 0 t := by
  obtain ⟨hh1, hh2, hh3⟩ := hasDerivAt_coord_third hh
  have hd := ((((hh1.pow 2).neg).add (hh2.pow 2)).add (hh3.pow 2)).div_const 2
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp; ring)

/-- Conserved Casimir sum `normConstC3 h₂₀ h₃₀ = -√(1 + h₂₀² + h₃₀²) + h₃₀` for the normal geodesic
family of the third problem (line 772). -/
def normConstC3 (h₂₀ h₃₀ : ℝ) : ℝ := -√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) + h₃₀

lemma normConstC3_def (h₂₀ h₃₀ : ℝ) : normConstC3 h₂₀ h₃₀ = -√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) + h₃₀ := by
  rfl

/-- Left-invariant covector curve `normCovec3 h₂₀ h₃₀ t` for the normal geodesic family of the
third problem. -/
def normCovec3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  let h₁₀ := -√(1 + h₂₀ ^ 2 + h₃₀ ^ 2)
  let c := normConstC3 h₂₀ h₃₀
  (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2, h₂₀ + 2 * c ^ 2 * t,
    h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2)

lemma normCovec3_def (h₂₀ h₃₀ t : ℝ) :
    normCovec3 h₂₀ h₃₀ t =
      let h₁₀ := -√(1 + h₂₀ ^ 2 + h₃₀ ^ 2)
      let c := normConstC3 h₂₀ h₃₀
      (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2, h₂₀ + 2 * c ^ 2 * t,
        h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2) := by rfl

/-- Normal control `normControl3 h₂₀ h₃₀ t = (-h₁(t), h₂(t), h₃(t))` along `normCovec3`. -/
def normControl3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (-(normCovec3 h₂₀ h₃₀ t).1, (normCovec3 h₂₀ h₃₀ t).2.1, (normCovec3 h₂₀ h₃₀ t).2.2)

lemma normControl3_def (h₂₀ h₃₀ t : ℝ) :
    normControl3 h₂₀ h₃₀ t =
      (-(normCovec3 h₂₀ h₃₀ t).1, (normCovec3 h₂₀ h₃₀ t).2.1, (normCovec3 h₂₀ h₃₀ t).2.2) := by rfl

/-- Explicit polynomial normal geodesic trajectory `normTraj3 h₂₀ h₃₀ t` starting at `(0, 0, 0)`
(lines 772–779). -/
def normTraj3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  let c := normConstC3 h₂₀ h₃₀
  ((h₂₀ - h₃₀ + √(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) * t + (√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
    (-h₂₀ - h₃₀ + √(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) * t - (√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
    h₃₀ * t - c * h₂₀ * t ^ 2 - c ^ 3 * t ^ 3 / 3)

lemma normTraj3_def (h₂₀ h₃₀ t : ℝ) :
    normTraj3 h₂₀ h₃₀ t =
      let c := normConstC3 h₂₀ h₃₀
      ((h₂₀ - h₃₀ + √(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) * t +
          (√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
        (-h₂₀ - h₃₀ + √(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) * t -
          (√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
        h₃₀ * t - c * h₂₀ * t ^ 2 - c ^ 3 * t ^ 3 / 3) := by rfl

/-- Canonical covector curve `normCanonCovec3 h₂₀ h₃₀ t = canonCovec3 (normTraj3 h₂₀ h₃₀ t)
(normCovec3 h₂₀ h₃₀ t)` solving lines 753–757. -/
def normCanonCovec3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  canonCovec3 (normTraj3 h₂₀ h₃₀ t) (normCovec3 h₂₀ h₃₀ t)

lemma normCanonCovec3_def (h₂₀ h₃₀ t : ℝ) :
    normCanonCovec3 h₂₀ h₃₀ t = canonCovec3 (normTraj3 h₂₀ h₃₀ t) (normCovec3 h₂₀ h₃₀ t) := by rfl

@[simp, grind =] theorem leftInvHam3_normCanonCovec3 (h₂₀ h₃₀ t : ℝ) :
    leftInvHam3 (normTraj3 h₂₀ h₃₀ t) (normCanonCovec3 h₂₀ h₃₀ t) = normCovec3 h₂₀ h₃₀ t :=
  leftInvHam3_canonCovec3 _ _

/-- Initial condition `normTraj3 h₂₀ h₃₀ 0 = (0, 0, 0)`. -/
@[simp, grind =] theorem normTraj3_zero (h₂₀ h₃₀ : ℝ) : normTraj3 h₂₀ h₃₀ 0 = (0, 0, 0) := by
  rw [normTraj3_def]; ext <;> simp

/-- Initial condition `normCovec3 h₂₀ h₃₀ 0 = (-√(1 + h₂₀² + h₃₀²), h₂₀, h₃₀)`. -/
@[simp, grind =] theorem normCovec3_zero (h₂₀ h₃₀ : ℝ) :
    normCovec3 h₂₀ h₃₀ 0 = (-√(1 + h₂₀ ^ 2 + h₃₀ ^ 2), h₂₀, h₃₀) := by
  rw [normCovec3_def]; ext <;> simp

/-- Conservation `h₁(t) + h₃(t) = normConstC3 h₂₀ h₃₀` along `normCovec3`. -/
@[simp, grind =] theorem normCovec3_sum_eq (h₂₀ h₃₀ t : ℝ) :
    (normCovec3 h₂₀ h₃₀ t).1 + (normCovec3 h₂₀ h₃₀ t).2.2 = normConstC3 h₂₀ h₃₀ := by
  rw [normCovec3_def, normConstC3_def]; dsimp; ring

/-- `normTraj3 h₂₀ h₃₀` satisfies `q' = frameEquiv3 q (normControl3 h₂₀ h₃₀ t)` (lines 747–751)
for all `h₂₀, h₃₀, t : ℝ`. -/
theorem hasDerivAt_normTraj3 (h₂₀ h₃₀ t : ℝ) :
    HasDerivAt (normTraj3 h₂₀ h₃₀)
      (frameEquiv3 (normTraj3 h₂₀ h₃₀ t) (normControl3 h₂₀ h₃₀ t)) t :=
  (hasDerivAt_poly_traj3 √(1 + h₂₀ ^ 2 + h₃₀ ^ 2) h₂₀ h₃₀ t).1

/-- `normCovec3 h₂₀ h₃₀` satisfies the left-invariant normal covector ODE
`h₁' = 2 c h₂`, `h₂' = 2 c²`, `h₃' = -2 c h₂` (`c = normConstC3 h₂₀ h₃₀`). -/
theorem hasDerivAt_normCovec3 (h₂₀ h₃₀ t : ℝ) :
    let c := normConstC3 h₂₀ h₃₀
    HasDerivAt (normCovec3 h₂₀ h₃₀)
      (2 * c * (normCovec3 h₂₀ h₃₀ t).2.1, 2 * c ^ 2, -2 * c * (normCovec3 h₂₀ h₃₀ t).2.1) t := by
  refine (hasDerivAt_poly_covec3 (-√(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) h₂₀ h₃₀ t).congr_deriv ?_
  rw [normCovec3_def, normConstC3_def]; ext <;> dsimp; ring

/-- `(normTraj3 h₂₀ h₃₀, normCanonCovec3 h₂₀ h₃₀)` solves the full canonical normal ODE system
(lines 747–757). -/
theorem hasDerivAt_normCanonCovec3 (h₂₀ h₃₀ t : ℝ) :
    let q := normTraj3 h₂₀ h₃₀
    let p := normCanonCovec3 h₂₀ h₃₀
    let h := normCovec3 h₂₀ h₃₀ t
    HasDerivAt q (-h.1 + h.2.1 - h.2.2, -h.1 - h.2.1 - h.2.2,
        (-(q t).1 + (q t).2.1) * h.1 / 2 - ((q t).1 + (q t).2.1) * h.2.1 / 2 +
          (2 - (q t).1 + (q t).2.1) * h.2.2 / 2) t ∧
      HasDerivAt p ((h.1 + h.2.1 + h.2.2) * (p t).2.2 / 2,
        (-h.1 + h.2.1 - h.2.2) * (p t).2.2 / 2, 0) t := by
  have hiff := hamiltonian3_canonical_ode_iff (q := normTraj3 h₂₀ h₃₀)
    (p := normCanonCovec3 h₂₀ h₃₀) (t := t)
  dsimp only at hiff ⊢
  simp only [leftInvHam3_normCanonCovec3] at hiff
  refine hiff.mpr ⟨hasDerivAt_normTraj3 h₂₀ h₃₀ t, ?_⟩
  rw [normCovec3_sum_eq]
  exact hasDerivAt_normCovec3 h₂₀ h₃₀ t

/-- Unit hyperboloid identity `h₁(t)² - h₂(t)² - h₃(t)² = 1` along `normCovec3`. -/
theorem normCovec3_quad_eq_one (h₂₀ h₃₀ t : ℝ) :
    (normCovec3 h₂₀ h₃₀ t).1 ^ 2 - (normCovec3 h₂₀ h₃₀ t).2.1 ^ 2 -
      (normCovec3 h₂₀ h₃₀ t).2.2 ^ 2 = 1 := by
  have hinv := poly_covec_quad_invariant_third (-√(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) h₂₀ h₃₀ t
  rw [normCovec3_def, normConstC3_def]; dsimp only at hinv ⊢
  rw [neg_sq, Real.sq_sqrt (by positivity)] at hinv
  linarith

/-- Constant Hamiltonian level `hamiltonian3 (normCovec3 h₂₀ h₃₀ t) = -1 / 2` along `normCovec3`. -/
@[simp, grind =] theorem hamiltonian3_normCovec3 (h₂₀ h₃₀ t : ℝ) :
    hamiltonian3 (normCovec3 h₂₀ h₃₀ t) = -1 / 2 := by
  rw [hamiltonian3_def]; linarith [normCovec3_quad_eq_one h₂₀ h₃₀ t]

/-- Domain condition `h₁(t) < -√(h₂(t)² + h₃(t)²)` (and in particular `h₁(t) < 0`) along
`normCovec3` (line 743). -/
theorem normCovec3_fst_lt_neg_sqrt (h₂₀ h₃₀ t : ℝ) :
    (normCovec3 h₂₀ h₃₀ t).1 <
      -√((normCovec3 h₂₀ h₃₀ t).2.1 ^ 2 + (normCovec3 h₂₀ h₃₀ t).2.2 ^ 2) := by
  have hh₁₀ : -√(1 + h₂₀ ^ 2 + h₃₀ ^ 2) < 0 :=
    neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))
  have hq : -(-√(1 + h₂₀ ^ 2 + h₃₀ ^ 2)) ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2 ≤ 0 := by
    rw [neg_sq, Real.sq_sqrt (by positivity)]; linarith
  have hneg : (normCovec3 h₂₀ h₃₀ t).1 < 0 := poly_covec_fst_neg_third hq hh₁₀ t
  exact ((hamiltonian3_eq_neg_half_and_region_iff (normCovec3 h₂₀ h₃₀ t)).mpr
    ⟨normCovec3_quad_eq_one h₂₀ h₃₀ t, hneg⟩).2

/-- `normControl3 h₂₀ h₃₀ t` belongs to `controlSet3` for all `h₂₀, h₃₀, t : ℝ`. -/
theorem normControl3_mem_controlSet3 (h₂₀ h₃₀ t : ℝ) :
    normControl3 h₂₀ h₃₀ t ∈ controlSet3 := by
  rw [normControl3_def, mem_controlSet3_iff]
  have hlt := lt_of_lt_of_le (normCovec3_fst_lt_neg_sqrt h₂₀ h₃₀ t)
    (neg_nonpos.mpr (Real.sqrt_nonneg _))
  exact ⟨by linarith [normCovec3_quad_eq_one h₂₀ h₃₀ t], by linarith⟩

/-- Pointwise PMP maximization for normal geodesics: `normControl3 h₂₀ h₃₀ t` maximizes
`pontryagin3Norm (normCovec3 h₂₀ h₃₀ t)` over `controlSet3` with maximum value `0`. -/
theorem isGreatest_pontryagin3Norm_normCovec3 (h₂₀ h₃₀ t : ℝ) :
    IsGreatest ((pontryagin3Norm (normCovec3 h₂₀ h₃₀ t)) '' controlSet3)
      (pontryagin3Norm (normCovec3 h₂₀ h₃₀ t) (normControl3 h₂₀ h₃₀ t)) := by
  have hq := normCovec3_quad_eq_one h₂₀ h₃₀ t
  have hn : (normCovec3 h₂₀ h₃₀ t).1 < 0 := lt_of_lt_of_le (normCovec3_fst_lt_neg_sqrt h₂₀ h₃₀ t)
    (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hval : pontryagin3Norm (normCovec3 h₂₀ h₃₀ t) (normControl3 h₂₀ h₃₀ t) = 0 :=
    (pontryagin3Norm_eq_zero_iff_case4_eq_one hn hq (normControl3_mem_controlSet3 h₂₀ h₃₀ t)).mpr
      ⟨1, zero_le_one, by rw [normControl3_def]; ext <;> simp⟩
  rw [hval]; exact isGreatest_pontryagin3Norm_case4_eq_one hn hq

/-- Unit-speed timelike condition `lorentzMetric3(q', q') = -1` along `normTraj3`. -/
theorem lorentzMetric3_deriv_normTraj3 (h₂₀ h₃₀ t : ℝ) :
    lorentzMetric3 (normTraj3 h₂₀ h₃₀ t) (deriv (normTraj3 h₂₀ h₃₀) t)
      (deriv (normTraj3 h₂₀ h₃₀) t) = -1 := by
  rw [lorentzMetric3_of_hasDerivAt (hasDerivAt_normTraj3 h₂₀ h₃₀ t),
    lorentzQuad23_def, normControl3_def]
  dsimp only; linarith [normCovec3_quad_eq_one h₂₀ h₃₀ t]

private lemma continuous_normControl3 (h₂₀ h₃₀ : ℝ) : Continuous (normControl3 h₂₀ h₃₀) := by
  have hc : Continuous (normCovec3 h₂₀ h₃₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_normCovec3 h₂₀ h₃₀ t).continuousAt
  exact hc.fst.neg.prodMk (hc.snd.fst.prodMk hc.snd.snd)

/-- For all `h₂₀, h₃₀ : ℝ` and `0 ≤ t₁`, `normTraj3 h₂₀ h₃₀` is an admissible trajectory for the
third problem from `(0, 0, 0)` to `normTraj3 h₂₀ h₃₀ t₁` on `[0, t₁]`. -/
theorem isAdmissible3_normTraj3 (h₂₀ h₃₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible3 (normTraj3 h₂₀ h₃₀) (0, 0, 0) (normTraj3 h₂₀ h₃₀ t₁) t₁ :=
  (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv3 ht₁ (normTraj3_zero h₂₀ h₃₀) rfl
    (continuous_normControl3 h₂₀ h₃₀).continuousOn
    (fun t _ ↦ normControl3_mem_controlSet3 h₂₀ h₃₀ t)
    (fun t _ ↦ hasDerivAt_normTraj3 h₂₀ h₃₀ t)).1

/-- For all `h₂₀, h₃₀ : ℝ` and `0 ≤ t₁`, `normTraj3 h₂₀ h₃₀` has Lorentzian length `t₁` on
`[0, t₁]`. -/
theorem lorentzianLength3_normTraj3 (h₂₀ h₃₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength3 (normTraj3 h₂₀ h₃₀) t₁ = t₁ :=
  lorentzianLength_eq_of_arcLength lorentzMetric3 ht₁
    (Eventually.of_forall fun t ↦ lorentzMetric3_deriv_normTraj3 h₂₀ h₃₀ t)

/-- Notation discrepancy witness for Subsection 4.3, line 777: at `h₂₀ = 0`, `h₃₀ = 0`, `t = 1`
(`c = -1`), `(normCovec3 0 0 1).2.2 = 2 ≠ 0`, and using the time-varying `h₃(1)` in place of `h₃₀`
in `z = h₃ t - c h₂₀ t² - c³ t³ / 3` disagrees with `normTraj3`. -/
theorem normTraj3_z_sub_zero_witness :
    let c := normConstC3 0 0
    c = -1 ∧ (normCovec3 0 0 1).2.2 ≠ 0 ∧
      (normCovec3 0 0 1).2.2 * 1 - c * 0 * 1 ^ 2 - c ^ 3 * 1 ^ 3 / 3 ≠
        (normTraj3 0 0 1).2.2 := by
  have hc : normConstC3 0 0 = -1 := by
    rw [normConstC3_def]
    have hs : √(1 + (0 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
    rw [hs]; norm_num
  refine ⟨hc, ?_, ?_⟩
  · rw [normCovec3_def]; dsimp only; rw [hc]; norm_num
  · rw [normCovec3_def, normTraj3_def]; dsimp only; rw [hc]; norm_num

/-- Explicit coordinate derivatives of `normTraj3 h₂₀ h₃₀` matching lines 713–715 and 775–777. -/
theorem hasDerivAt_normTraj3_coords (h₂₀ h₃₀ t : ℝ) : let c := normConstC3 h₂₀ h₃₀
    HasDerivAt (fun s ↦ (normTraj3 h₂₀ h₃₀ s).1) (-c + 2 * c ^ 2 * t + h₂₀) t ∧
      HasDerivAt (fun s ↦ (normTraj3 h₂₀ h₃₀ s).2.1) (-c - 2 * c ^ 2 * t - h₂₀) t ∧
      HasDerivAt (fun s ↦ (normTraj3 h₂₀ h₃₀ s).2.2) (h₃₀ - 2 * c * h₂₀ * t - c ^ 3 * t ^ 2) t :=
  let p := hasDerivAt_poly_traj3 √(1 + h₂₀ ^ 2 + h₃₀ ^ 2) h₂₀ h₃₀ t
  ⟨p.2.1, p.2.2, (hasDerivAt_coord_third (hasDerivAt_normTraj3 h₂₀ h₃₀ t)).2.2.congr_deriv (by
    rw [frameEquiv3_snd_snd, normTraj3_def, normControl3_def, normCovec3_def, normConstC3_def]
    dsimp; ring)⟩

/-- Full normal PMP condition along `(normTraj3 h₂₀ h₃₀, normCanonCovec3 h₂₀ h₃₀)`. -/
theorem normTraj3_pmp_extremal (h₂₀ h₃₀ t : ℝ) :
    normCovec3 h₂₀ h₃₀ t ≠ 0 ∧ normCanonCovec3 h₂₀ h₃₀ t ≠ 0 ∧
      IsGreatest ((pontryagin3Norm (normCovec3 h₂₀ h₃₀ t)) '' controlSet3)
        (pontryagin3Norm (normCovec3 h₂₀ h₃₀ t) (normControl3 h₂₀ h₃₀ t)) :=
  have h0 := fun h ↦ absurd (normCovec3_fst_lt_neg_sqrt h₂₀ h₃₀ t) (by simp [h])
  ⟨h0, fun hp ↦ h0 (by rw [← leftInvHam3_normCanonCovec3 h₂₀ h₃₀ t, hp, leftInvHam3_zero_right]),
    isGreatest_pontryagin3Norm_normCovec3 h₂₀ h₃₀ t⟩

/-- Uniqueness for the normal covector ODE starting at `(-√(1 + h₂₀² + h₃₀²), h₂₀, h₃₀)`. -/
theorem eq_normCovec3_of_ode {h : ℝ → _} {h₂₀ h₃₀ : ℝ} (hh : ∀ t, let c := (h t).1 + (h t).2.2;
    HasDerivAt h (2 * c * (h t).2.1, 2 * c ^ 2, -2 * c * (h t).2.1) t) (h0 : h 0 = (-√(1 + h₂₀ ^ 2 +
    h₃₀ ^ 2), h₂₀, h₃₀)) (t : ℝ) : h t = normCovec3 h₂₀ h₃₀ t := eq_poly_covec3_of_ode hh h0 t

/-- Uniqueness for the normal state ODE `q' = frameEquiv3 q (normControl3 h₂₀ h₃₀ t)`. -/
theorem eq_normTraj3_of_ode {q : ℝ → _} {h₂₀ h₃₀ : ℝ} (hq : ∀ t, HasDerivAt q (frameEquiv3 (q t)
    (normControl3 h₂₀ h₃₀ t)) t) (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = normTraj3 h₂₀ h₃₀ t :=
  eq_traj3_of_ode (hasDerivAt_normTraj3 h₂₀ h₃₀) (normTraj3_zero h₂₀ h₃₀) hq h0 t

end NormalPMP

end Papers.arxiv_2407_07379

end
