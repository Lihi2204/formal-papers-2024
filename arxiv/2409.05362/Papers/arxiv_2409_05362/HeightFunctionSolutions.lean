module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.DifferenceFunction
public import Papers.arxiv_2409_05362.SingularPoints
public import Papers.arxiv_2409_05362.DifferenceLimits
public import Papers.arxiv_2409_05362.HeightFunctionLimits
public import Papers.arxiv_2409_05362.CollapseAndExtra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Height Function Solutions, Diagonal Collapse Derivative, and Monotonicity Erratum

This module formalizes Sections 5.1 and 5.5 of Imoto and Deguchi (`arXiv:2409.05362v1`):

- Global Bethe quantum number bounds (`abs_bqn_le_of_satisfiesLogBAE1`,
  `abs_bqn_le_of_satisfiesLogBAE`, `sec:h_func`).
- Bridge lemmas from `heightFn` and `heightFnCont` to `SatisfiesLogBAE` and `SatisfiesMultBAE`
  (`satisfiesLogBAE_of_heightFn_eq`, `satisfiesMultBAE_of_heightFnCont_eq`).
- Existence of real solutions for distinct interior and top Bethe quantum numbers (`J₁ ≠ J₂`,
  `eq:finite_bqn_set`, `eq:J1J2_equation`): `exists_heightFnCont_root_of_pos`,
  `exists_real_logBAE_top_pair`, `exists_real_sol_of_distinct_interior_bqn`.
- Section 5.5 (`J₁ = J₂`): diagonal anchor `diagAnchor`, general derivative
  `hasDerivAt_heightFnCont`, anchor derivative `hasDerivAt_heightFn_diagAnchor`, equivalence with
  the Section 2 collapse threshold (`diagAnchor_deriv_pos_iff_lt_collapseThreshold`), emergence
  of three diagonal roots and nontrivial diagonal BAE solutions
  (`exists_three_diagonal_roots_of_lt_collapseThreshold`,
  `exists_nontrivial_diagonal_BAE_of_lt_collapseThreshold`), explicit counterexample refuting
  global monotonicity of `heightFn` (`erratum_heightFn_not_antitone`), and joint XXZ non-vacuity
  witness (`nonvacuity_xxz_sector_and_logBAE`).
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma sinh_pos_of_pos' {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  have h2 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  linarith

private lemma sin_sq_add_tanh_sq_mul_cos_sq_pos' {ζ : ℝ} (hζ : 0 < ζ) (A : ℝ) :
    0 < Real.sin A ^ 2 + Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by
  have ht : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have h1 : Real.sin A ^ 2 + Real.cos A ^ 2 = 1 := Real.sin_sq_add_cos_sq A
  by_cases hc : Real.cos A = 0
  · have hs : Real.sin A ^ 2 = 1 := by rw [hc] at h1; linarith
    have hnn : 0 ≤ Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by positivity
    linarith
  · have hpos : 0 < Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by positivity
    linarith [sq_nonneg (Real.sin A)]

private lemma complex_sin_shift_ratio_eq_neg_exp' (x y : ℝ) (hy : 0 < y)
    (hcos : Real.cos x ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) /
      Complex.sin ((x : ℂ) - Complex.I * (y : ℂ)) =
      -Complex.exp (-2 * Complex.I * (Real.arctan (Real.tan x / Real.tanh y) : ℂ)) := by
  have hsh : Real.sinh y ≠ 0 := (sinh_pos_of_pos' hy).ne'
  have hcosC : Complex.cos (x : ℂ) ≠ 0 := Complex.ofReal_cos x ▸ Complex.ofReal_ne_zero.mpr hcos
  have hchC : Complex.cosh (y : ℂ) ≠ 0 :=
    Complex.ofReal_cosh y ▸ Complex.ofReal_ne_zero.mpr (Real.cosh_pos y).ne'
  have hshC : Complex.sinh (y : ℂ) ≠ 0 := Complex.ofReal_sinh y ▸ Complex.ofReal_ne_zero.mpr hsh
  set u : ℝ := Real.tan x / Real.tanh y
  have hnum : Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.sinh y : ℝ) : ℂ) * ((u : ℂ) + Complex.I) := by
    rw [Complex.sin_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [u, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
    push_cast; field_simp [hcosC, hchC, hshC]
  have hden : Complex.sin ((x : ℂ) - Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.sinh y : ℝ) : ℂ) * ((u : ℂ) - Complex.I) := by
    rw [Complex.sin_sub, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [u, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
    push_cast; field_simp [hcosC, hchC, hshC]
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hcos hsh))]
  set θ : ℝ := Real.arctan u
  have hpos_exp : Complex.cos θ + Complex.I * Complex.sin θ = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  have hneg_exp : Complex.cos θ - Complex.I * Complex.sin θ = Complex.exp (-(θ * Complex.I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [show Complex.exp (-2 * Complex.I * (θ : ℂ)) = (Complex.cos θ - Complex.I * Complex.sin θ) /
      (Complex.cos θ + Complex.I * Complex.sin θ) by
    rw [hpos_exp, hneg_exp, ← Complex.exp_sub]; congr 1; ring]
  have hden_ne : (u : ℂ) - Complex.I ≠ 0 := fun h ↦ by simpa using congr_arg Complex.im h
  have hden2_ne : (Complex.cos θ + Complex.I * Complex.sin θ) ≠ 0 :=
    hpos_exp ▸ Complex.exp_ne_zero _
  have hu_eq : (u : ℂ) = Complex.sin θ / Complex.cos θ := by
    rw [← Real.tan_arctan u, Real.tan_eq_sin_div_cos]; push_cast; rfl
  have hc_ne : (Complex.cos θ : ℂ) ≠ 0 :=
    Complex.ofReal_cos θ ▸ Complex.ofReal_ne_zero.mpr (Real.cos_arctan_pos u).ne'
  rw [div_eq_iff hden_ne, ← neg_div, div_mul_eq_mul_div, eq_comm, div_eq_iff hden2_ne, hu_eq]
  field_simp [hc_ne]; ring_nf; simp [Complex.I_sq]

/-- Swapping `(l₁, l₂)` preserves `SatisfiesMultBAE`. -/
theorem satisfiesMultBAE_swap {N : ℕ} {ζ : ℝ} {l₁ l₂ : ℂ}
    (h : SatisfiesMultBAE N ζ l₁ l₂) :
    SatisfiesMultBAE N ζ l₂ l₁ := by
  rw [satisfiesMultBAE_iff] at h ⊢; exact ⟨h.2, h.1⟩

/-- Negating rapidities `(l₁, l₂) ↦ (-l₁, -l₂)` preserves `SatisfiesMultBAE`. -/
theorem satisfiesMultBAE_neg {N : ℕ} {ζ : ℝ} {l₁ l₂ : ℂ}
    (h : SatisfiesMultBAE N ζ l₁ l₂) :
    SatisfiesMultBAE N ζ (-l₁) (-l₂) := by
  rw [satisfiesMultBAE_iff] at h ⊢
  have haux : ∀ a b : ℂ,
      (Complex.sin (a + Complex.I * (ζ / 2 : ℂ)) /
          Complex.sin (a - Complex.I * (ζ / 2 : ℂ))) ^ N =
        Complex.sin (a - b + Complex.I * (ζ : ℂ)) /
          Complex.sin (a - b - Complex.I * (ζ : ℂ)) →
      (Complex.sin (-a + Complex.I * (ζ / 2 : ℂ)) /
          Complex.sin (-a - Complex.I * (ζ / 2 : ℂ))) ^ N =
        Complex.sin (-a - -b + Complex.I * (ζ : ℂ)) /
          Complex.sin (-a - -b - Complex.I * (ζ : ℂ)) := by
    intro a b hab
    rw [show -a + Complex.I * (ζ / 2 : ℂ) = -(a - Complex.I * (ζ / 2 : ℂ)) by ring,
      show -a - Complex.I * (ζ / 2 : ℂ) = -(a + Complex.I * (ζ / 2 : ℂ)) by ring,
      show -a - -b + Complex.I * (ζ : ℂ) = -(a - b - Complex.I * (ζ : ℂ)) by ring,
      show -a - -b - Complex.I * (ζ : ℂ) = -(a - b + Complex.I * (ζ : ℂ)) by ring]
    simp only [Complex.sin_neg, neg_div_neg_eq]
    rw [← inv_div, inv_pow, hab, inv_div]
  exact ⟨haux l₁ l₂ h.1, haux l₂ l₁ h.2⟩

private lemma isValidBQN_neg {N : ℕ} (hN : Even N) {J : ℝ} (hJ : IsValidBQN N J) :
    IsValidBQN N (-J) := by
  rcases (isValidBQN_even_iff hN J).mp hJ with ⟨m, rfl⟩
  exact (isValidBQN_even_iff hN _).mpr ⟨-m - 1, by push_cast; ring⟩

/-! ## Global Bethe Quantum Number Bounds -/

/-- Global bound $|J_1| \le (N - 1)/2$ for any solution of `SatisfiesLogBAE1` in
$(-\pi/2, \pi/2)^2$ (`sec:h_func`). -/
theorem abs_bqn_le_of_satisfiesLogBAE1 {N : ℕ} (hN : 2 ≤ N) {ζ J₁ l₁ l₂ : ℝ} (hζ : 0 < ζ)
    (hJ₁ : IsValidBQN N J₁) (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (h : SatisfiesLogBAE1 N ζ J₁ l₁ l₂) :
    |J₁| ≤ ((N : ℝ) - 1) / 2 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have ht2 := tanh_half_mem_Ioo hζ
  rw [satisfiesLogBAE1_iff] at h
  set u : ℝ := (N : ℝ) / Real.pi * Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2))
  set v : ℝ := 1 / Real.pi * Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) +
    (gaussFloor (l₁ - l₂) : ℝ)
  have hJ_eq : J₁ = u - v := by
    have hmul := congr_arg (fun x ↦ (N : ℝ) / (2 * Real.pi) * x) h
    dsimp [u, v]; field_simp [hNpos.ne', Real.pi_ne_zero] at hmul ⊢; linarith
  have hcN := div_pos hNpos Real.pi_pos
  have hu_lo : -(N : ℝ) / 2 < u := by
    simpa [u, show (N : ℝ) / Real.pi * -(Real.pi / 2) = -(N : ℝ) / 2 by
      field_simp [Real.pi_ne_zero]] using
      mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (Real.tan l₁ / Real.tanh (ζ / 2))) hcN
  have hu_hi : u < (N : ℝ) / 2 := by
    simpa [u, show (N : ℝ) / Real.pi * (Real.pi / 2) = (N : ℝ) / 2 by
      field_simp [Real.pi_ne_zero]] using
      mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (Real.tan l₁ / Real.tanh (ζ / 2))) hcN
  have htail_bd : |1 / Real.pi * Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hlt := mul_lt_mul_of_pos_left (abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan (Real.tan (l₁ - l₂) / Real.tanh ζ),
       Real.arctan_lt_pi_div_two (Real.tan (l₁ - l₂) / Real.tanh ζ)⟩)
      (one_div_pos.mpr Real.pi_pos)
    rwa [show 1 / Real.pi * (Real.pi / 2) = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero]] at hlt
  have htail_lr := abs_lt.mp htail_bd
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hJ_hi : J₁ < ((N : ℝ) + 1) / 2 := by
    by_cases hlt : l₁ - l₂ < -Real.pi / 2
    · have htn : Real.tan l₁ < 0 := by
        have hp := tan_pos_Ioo (neg_pos.mpr (by linarith [hl₂.2] : l₁ < 0)) (by linarith [hl₁.1])
        linarith [Real.tan_neg l₁]
      have hu_neg : u < 0 :=
        mul_neg_of_pos_of_neg hcN (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos htn ht2.1))
      have hg : gaussFloor (l₁ - l₂) = -1 :=
        gaussFloor_eq_neg_one (by linarith [hl₁.1, hl₂.2, Real.pi_pos]) hlt
      rw [hJ_eq]; dsimp [v]; rw [hg, Int.cast_neg, Int.cast_one]; linarith
    · push Not at hlt
      have hg : (0 : ℝ) ≤ (gaussFloor (l₁ - l₂) : ℝ) := by
        rw [gaussFloor_def]
        exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (by linarith) hpi2.le)
      rw [hJ_eq]; dsimp [v]; linarith
  have hJ_lo : -((N : ℝ) + 1) / 2 < J₁ := by
    by_cases hlt : l₁ - l₂ < Real.pi / 2
    · have hg : (gaussFloor (l₁ - l₂) : ℝ) ≤ 0 := by
        rw [gaussFloor_def]
        have hlt1 : (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) < ((1 : ℤ) : ℝ) := by
          push_cast; rw [div_lt_one hpi2]; linarith
        exact_mod_cast Int.le_sub_one_of_lt (Int.floor_lt.mpr hlt1)
      rw [hJ_eq]; dsimp [v]; linarith
    · push Not at hlt
      have hu_pos : 0 < u := mul_pos hcN (Real.arctan_pos.mpr
        (div_pos (tan_pos_Ioo (by linarith [hl₂.1]) hl₁.2) ht2.1))
      have hg : (gaussFloor (l₁ - l₂) : ℝ) ≤ 1 := by
        rw [gaussFloor_def]
        have hlt2 : (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) < ((2 : ℤ) : ℝ) := by
          push_cast; rw [div_lt_iff₀ hpi2]; linarith [hl₁.2, hl₂.1, Real.pi_pos]
        exact_mod_cast Int.le_sub_one_of_lt (Int.floor_lt.mpr hlt2)
      rw [hJ_eq]; dsimp [v]; linarith
  rcases (isValidBQN_iff N J₁).mp hJ₁ with ⟨k, rfl⟩
  have hk_lt : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk_gt : -((N : ℤ)) < k := by exact_mod_cast (by linarith : -((N : ℝ)) < (k : ℝ))
  have h1 : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hk_lt
  have h2 : 1 - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 - (N : ℤ) ≤ k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global bound $|J_1| \le (N - 1)/2$ and $|J_2| \le (N - 1)/2$ for any solution of
`SatisfiesLogBAE` in $(-\pi/2, \pi/2)^2$. -/
theorem abs_bqn_le_of_satisfiesLogBAE {N : ℕ} (hN : 2 ≤ N) {ζ J₁ J₂ l₁ l₂ : ℝ} (hζ : 0 < ζ)
    (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂)
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) :
    |J₁| ≤ ((N : ℝ) - 1) / 2 ∧ |J₂| ≤ ((N : ℝ) - 1) / 2 := by
  have hswap := satisfiesLogBAE_swap h
  rw [satisfiesLogBAE_iff] at h hswap
  exact ⟨abs_bqn_le_of_satisfiesLogBAE1 hN hζ hJ₁ hl₁ hl₂ h.1,
    abs_bqn_le_of_satisfiesLogBAE1 hN hζ hJ₂ hl₂ hl₁ hswap.1⟩

/-! ## Bridge from Height Function Roots to Log and Multiplicative BAE -/

private lemma branch_mem_Ioo_pos {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {l₁ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) :
    0 < l₁ ∧ l₁ < Real.pi / 2 := by
  have hsub := singularK_interval_Ioo_subset hN hNeven hζ hm hmN hl₁
  have hlo : 0 ≤ singularK N ζ ((m : ℝ) + 1 / 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · rw [Int.cast_zero, zero_add, singularK_one_half hN hζ]
    · exact (singularK_mem_Ioo hN hζ hm1 hmN).2.1.le
  exact ⟨lt_of_le_of_lt hlo hl₁.1, hsub.2⟩

private lemma phaseA_lambdaStar_half {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    phaseA N ζ (lambdaStar N ζ ((m : ℝ) + 1 / 2)) = ((m : ℝ) + 1) * Real.pi := by
  have hNreal : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < Real.pi / N * ((m : ℝ) + 1 / 2 + 1 / 2) := by positivity
  have hhi : Real.pi / N * ((m : ℝ) + 1 / 2 + 1 / 2) < Real.pi / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNreal two_pos]; nlinarith [Real.pi_pos]
  linarith [phaseA_lambdaStar hN hζ (by linarith [Real.pi_pos]) hhi (J₁ := (m : ℝ) + 1 / 2)]

private lemma top_branch_eq {r : ℕ} {ζ : ℝ} {m : ℤ}
    (hmN : (m : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2)
    (hnot : ¬ ((m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2)) :
    (m : ℝ) + 1 / 2 = (((r + r : ℕ) : ℝ) - 1) / 2 ∧
      (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) = Real.pi / 2 :=
  ⟨by push_cast at hmN hnot ⊢; linarith, ite_eq_right_iff.mpr fun h ↦ absurd h hnot⟩

private lemma phaseA_gt_m_mul_pi_of_mem {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {l₁ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) :
    (m : ℝ) * Real.pi < phaseA N ζ l₁ := by
  have hNpos : 0 < N := by omega
  have hl_pos := branch_mem_Ioo_pos hN hNeven hζ hm hmN hl₁
  have hl_in : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl_pos.1], hl_pos.2⟩
  rcases eq_or_lt_of_le hm with rfl | hm1
  · rw [Int.cast_zero, zero_mul, ← phaseA_zero N ζ]
    exact strictMonoOn_phaseA hNpos hζ ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩
      hl_in hl_pos.1
  · have hK_spec := singularK_spec hN hζ hm1 hmN
    have hm1' : 0 ≤ m - 1 := by omega
    have htop' : ((m - 1 : ℤ) : ℝ) + 1 < (N : ℝ) / 2 := by push_cast at hmN ⊢; linarith
    have hA_lo := phaseA_lambdaStar_half hNpos hζ hm1' htop'
    rw [show ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 1 / 2 - 1 by push_cast; ring,
      show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] at hA_lo
    have hlt := strictMonoOn_phaseA hNpos hζ
      ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hl_in
      (lt_trans hK_spec.1.1 hl₁.1)
    linarith

/-- Any point `l₁` in the `m`-th inter-singular interval with `diffP N ζ l₁ ≠ -π/2` and
`heightFn N ζ l₁ = J₂` yields a solution `(l₁, mu2 N ζ l₁)` of `SatisfiesLogBAE`. -/
theorem satisfiesLogBAE_of_heightFn_eq {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2)
    {l₁ J₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    (hne : diffP N ζ l₁ ≠ -Real.pi / 2) (hh : heightFn N ζ l₁ = J₂) :
    mu2 N ζ l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Real.cos (l₁ - mu2 N ζ l₁) ≠ 0 ∧
      SatisfiesLogBAE N ζ ((m : ℝ) + 1 / 2) J₂ l₁ (mu2 N ζ l₁) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := by positivity
  have hl_pos := branch_mem_Ioo_pos hN hNeven hζ hm hmN hl₁
  have hl₁_in : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl_pos.1], hl_pos.2⟩
  set l₂ : ℝ := mu2 N ζ l₁
  have hl₂_in : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := mu2_mem_Ioo N ζ l₁
  have hdiff_ne : l₁ - l₂ ≠ Real.pi / 2 := fun heq ↦
    hne (by rw [diffP_def]; dsimp [l₂] at heq; linarith)
  have hcd : Real.cos (l₁ - l₂) ≠ 0 := by
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · exact (cos_pos_Ioo (by linarith [hl_pos.1, hl₂_in.2]) hlt).ne'
    · have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
        (by linarith [hl_pos.2, hl₂_in.1, Real.pi_pos])
      rw [Real.sin_sub_pi_div_two] at hs; exact neg_ne_zero.mp hs.ne'
  have hvalid : IsValidBQN N ((m : ℝ) + 1 / 2) := (isValidBQN_even_iff hNeven _).mpr ⟨m, rfl⟩
  have hden := (mu2TanDen_ne_zero_on_Ioo hN hNeven hζ hm hmN hl₁).2
  have hA_lo := phaseA_gt_m_mul_pi_of_mem hN hNeven hζ hm hmN hl₁
  have hphase_in :
      -Real.pi / 2 < phaseA N ζ l₁ - Real.pi * ((m : ℝ) + 1 / 2) -
        Real.pi * (gaussFloor (l₁ - l₂) : ℝ) ∧
      phaseA N ζ l₁ - Real.pi * ((m : ℝ) + 1 / 2) -
        Real.pi * (gaussFloor (l₁ - l₂) : ℝ) < Real.pi / 2 := by
    by_cases htop : (m : ℝ) + 1 < (N : ℝ) / 2
    · have hl₁_top : l₁ < singularK N ζ ((m : ℝ) + 3 / 2) := by
        simpa [ite_eq_left_iff.mpr fun h ↦ absurd htop h] using hl₁.2
      have hne_star : l₁ ≠ lambdaStar N ζ ((m : ℝ) + 1 / 2) := fun heq ↦
        hne (by rw [heq]; exact (diffP_lambdaStar hNpos hζ hm htop).2.2.2)
      have hA_star := phaseA_lambdaStar_half hNpos hζ hm htop
      rcases lt_or_gt_of_ne hne_star with hlt | hgt
      · have hP := diffP_gt_neg_pi_div_two_of_mem hN hNeven hζ hm htop ⟨hl₁.1, hlt⟩
        rw [diffP_def] at hP
        have hltA := strictMonoOn_phaseA hNpos hζ hl₁_in
          ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hlt
        rw [gaussFloor_eq_zero (by linarith [hl_pos.1, hl₂_in.2]) (by linarith),
          Int.cast_zero, mul_zero, sub_zero]
        exact ⟨by linarith, by linarith⟩
      · have hP := diffP_lt_neg_pi_div_two_of_mem hN hNeven hζ hm htop ⟨hgt, hl₁_top⟩
        rw [diffP_def] at hP
        have hltA := strictMonoOn_phaseA hNpos hζ
          ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hl₁_in hgt
        have hm1N : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by
          rcases hNeven with ⟨r, rfl⟩
          have hm_lt : m + 1 < r := by
            exact_mod_cast (by push_cast at htop; linarith : (m : ℝ) + 1 < r)
          have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
          push_cast; linarith
        have hlt_K1 : l₁ < Real.arctan (Real.tanh (ζ / 2) *
            Real.tan (Real.pi * ((m : ℝ) + 3 / 2) / N)) := by
          have h1 := (singularK_spec hN hζ (by omega : 1 ≤ m + 1) hm1N).1.2
          rw [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring] at h1
          exact lt_trans hl₁_top h1
        have hθ3_lo : -Real.pi / 2 < Real.pi * ((m : ℝ) + 3 / 2) / N := by
          have : (0 : ℝ) ≤ m := by exact_mod_cast hm
          linarith [show 0 < Real.pi * ((m : ℝ) + 3 / 2) / N by positivity, Real.pi_pos]
        have hθ3_hi : Real.pi * ((m : ℝ) + 3 / 2) / N < Real.pi / 2 := by
          rw [div_lt_div_iff₀ hNreal two_pos]; push_cast at hm1N; nlinarith [Real.pi_pos]
        have hA_mid := phaseA_arctan_tanh_mul_tan (N := N) hζ hθ3_lo hθ3_hi
        have hltA' := strictMonoOn_phaseA hNpos hζ hl₁_in
          ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _,
            Real.arctan_lt_pi_div_two _⟩ hlt_K1
        have hEq : (N : ℝ) * (Real.pi * ((m : ℝ) + 3 / 2) / N) =
            ((m : ℝ) + 1) * Real.pi + Real.pi / 2 := by field_simp [hNreal.ne']; ring
        rw [gaussFloor_eq_one (by linarith) (by linarith [hl_pos.2, hl₂_in.1, Real.pi_pos]),
          Int.cast_one, mul_one]
        exact ⟨by linarith, by linarith⟩
    · rcases hNeven with ⟨r, rfl⟩
      obtain ⟨h1, h2⟩ := top_branch_eq hmN htop
      have hl₁_top : l₁ ∈ Set.Ioo (singularK (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2))
          (Real.pi / 2) := by rwa [h1, h2] at hl₁
      have hP := diffP_gt_neg_pi_div_two_top hN ⟨r, rfl⟩ hζ hl₁_top
      rw [diffP_def] at hP
      have hA_hi : phaseA (r + r) ζ l₁ < ((m : ℝ) + 1) * Real.pi := by
        rw [phaseA_def]
        have hlt := mul_lt_mul_of_pos_left
          (Real.arctan_lt_pi_div_two (Real.tan l₁ / Real.tanh (ζ / 2))) hNreal
        have hEq : ((r + r : ℕ) : ℝ) * (Real.pi / 2) = ((m : ℝ) + 1) * Real.pi := by
          rw [show (m : ℝ) + 1 = ((m : ℝ) + 1 / 2) + 1 / 2 by ring, h1]; ring
        linarith
      rw [gaussFloor_eq_zero (by linarith [hl_pos.1, hl₂_in.2]) (by linarith),
        Int.cast_zero, mul_zero, sub_zero]
      exact ⟨by linarith, by linarith⟩
  have hbae1 : SatisfiesLogBAE1 N ζ ((m : ℝ) + 1 / 2) l₁ l₂ :=
    (satisfiesLogBAE1_iff_mu2 hNpos hNeven hζ hvalid hl₁_in hl₂_in hcd hden).mpr
      ⟨rfl, hphase_in.1, hphase_in.2⟩
  have hbae2 : SatisfiesLogBAE2 N ζ J₂ l₁ l₂ := by
    rw [satisfiesLogBAE2_iff]; rw [heightFn_def] at hh
    have hmul := congr_arg (fun x ↦ 2 * Real.pi / (N : ℝ) * x) hh
    change 2 * Real.pi / (N : ℝ) * _ = 2 * Real.pi / (N : ℝ) * J₂ at hmul
    dsimp [l₂] at hbae1 ⊢; field_simp [hNreal.ne', Real.pi_ne_zero] at hmul ⊢; linarith
  rw [satisfiesLogBAE_iff]; exact ⟨hl₂_in, hcd, ⟨hbae1, hbae2⟩⟩

/-- Even at the singular difference point $\lambda_1^{*J_1}$ (where $P(\mu_1) = -\pi/2$, so
$\cos(\mu_1 - \mu_2) = 0$), `heightFnCont N ζ l₁ = J₂` with `IsValidBQN N J₂` implies
`SatisfiesMultBAE N ζ (l₁ : ℂ) (mu2 N ζ l₁ : ℂ)`. -/
theorem satisfiesMultBAE_of_heightFnCont_eq {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2)
    {l₁ J₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    (hJ₂ : IsValidBQN N J₂) (hh : heightFnCont N ζ l₁ = J₂) :
    SatisfiesMultBAE N ζ (l₁ : ℂ) (mu2 N ζ l₁ : ℂ) := by
  have hNpos : 0 < N := by omega
  by_cases hne : diffP N ζ l₁ = -Real.pi / 2
  · have htop : (m : ℝ) + 1 < (N : ℝ) / 2 := by
      by_contra hnot
      rcases hNeven with ⟨r, rfl⟩
      obtain ⟨h1, h2⟩ := top_branch_eq hmN hnot
      have hl₁_top : l₁ ∈ Set.Ioo (singularK (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2))
          (Real.pi / 2) := by rwa [h1, h2] at hl₁
      linarith [diffP_gt_neg_pi_div_two_top hN ⟨r, rfl⟩ hζ hl₁_top]
    have hl₁_top : l₁ < singularK N ζ ((m : ℝ) + 3 / 2) := by
      simpa [ite_eq_left_iff.mpr fun h ↦ absurd htop h] using hl₁.2
    have hstar : l₁ = lambdaStar N ζ ((m : ℝ) + 1 / 2) := by
      rcases lt_trichotomy l₁ (lambdaStar N ζ ((m : ℝ) + 1 / 2)) with hlt | heq | hgt
      · linarith [diffP_gt_neg_pi_div_two_of_mem hN hNeven hζ hm htop ⟨hl₁.1, hlt⟩]
      · exact heq
      · linarith [diffP_lt_neg_pi_div_two_of_mem hN hNeven hζ hm htop ⟨hgt, hl₁_top⟩]
    set l₂ : ℝ := mu2 N ζ l₁
    have hdiff_eq : l₁ - l₂ = Real.pi / 2 := by rw [diffP_def] at hne; dsimp [l₂]; linarith
    have hl₁_pos := branch_mem_Ioo_pos hN hNeven hζ hm hmN hl₁
    have hl₂_in := mu2_mem_Ioo N ζ l₁
    have hc1 : Real.cos l₁ ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos]) hl₁_pos.2).ne'
    have hc2 : Real.cos l₂ ≠ 0 := (cos_pos_Ioo hl₂_in.1 hl₂_in.2).ne'
    have hA : phaseA N ζ l₁ = ((m + 1 : ℤ) : ℝ) * Real.pi := by
      rw [hstar, phaseA_lambdaStar_half hNpos hζ hm htop]; push_cast; ring
    have hcont_eq : (N : ℝ) / Real.pi * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2)) + 1 / 2 =
        J₂ := by rw [← hh, heightFnCont_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    rcases (isValidBQN_even_iff hNeven J₂).mp hJ₂ with ⟨k, rfl⟩
    have hL2 : (N : ℝ) * (2 * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2))) =
        2 * Real.pi * (k : ℝ) := by
      have hmul := congr_arg (fun x ↦ 2 * Real.pi * x) hcont_eq
      field_simp [Real.pi_ne_zero] at hmul ⊢; linarith
    have hL1C := complex_sin_shift_ratio_eq_neg_exp' l₁ (ζ / 2) (half_pos hζ) hc1
    have hL2C := complex_sin_shift_ratio_eq_neg_exp' l₂ (ζ / 2) (half_pos hζ) hc2
    push_cast at hL1C hL2C
    have hpow1 : (-1 : ℂ) ^ N = 1 := hNeven.neg_one_pow
    have hchC : Complex.cos (Complex.I * (ζ : ℂ)) ≠ 0 := by
      rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos ζ).ne'
    have hdiffC : (l₁ : ℂ) - (l₂ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by exact_mod_cast hdiff_eq
    have hsin_p : Complex.sin ((l₁ : ℂ) - (l₂ : ℂ) + Complex.I * (ζ : ℂ)) =
        Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [hdiffC, add_comm]
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.sin_add_pi_div_two _
    have hsin_m : Complex.sin ((l₁ : ℂ) - (l₂ : ℂ) - Complex.I * (ζ : ℂ)) =
        Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [hdiffC, sub_eq_neg_add]
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_neg] using
        Complex.sin_add_pi_div_two (-(Complex.I * (ζ : ℂ)))
    rw [satisfiesMultBAE_iff]
    constructor
    · rw [hL1C, neg_pow, hpow1, one_mul, ← Complex.exp_nat_mul, hsin_p, hsin_m, div_self hchC]
      have hAC : ((N : ℝ) * Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2)) : ℂ) =
          ((((m + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast (by rw [← phaseA_def]; exact hA)
      push_cast at hAC
      rw [show (N : ℂ) * (-2 * Complex.I *
          (Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2)) : ℂ)) =
          ((-(m + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; linear_combination -2 * Complex.I * hAC, Complex.exp_int_mul_two_pi_mul_I]
    · rw [show (l₂ : ℂ) - (l₁ : ℂ) + Complex.I * (ζ : ℂ) =
          -((l₁ : ℂ) - (l₂ : ℂ) - Complex.I * (ζ : ℂ)) by ring,
        show (l₂ : ℂ) - (l₁ : ℂ) - Complex.I * (ζ : ℂ) =
          -((l₁ : ℂ) - (l₂ : ℂ) + Complex.I * (ζ : ℂ)) by ring,
        Complex.sin_neg, Complex.sin_neg, neg_div_neg_eq, hsin_p, hsin_m, div_self hchC,
        hL2C, neg_pow, hpow1, one_mul, ← Complex.exp_nat_mul]
      have hL2C' : ((N : ℝ) * (2 * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2))) : ℂ) =
          ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by exact_mod_cast hL2
      push_cast at hL2C'
      rw [show (N : ℂ) * (-2 * Complex.I *
          (Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2)) : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; linear_combination -Complex.I * hL2C', Complex.exp_int_mul_two_pi_mul_I]
  · have hh' : heightFn N ζ l₁ = J₂ := by rwa [← heightFnCont_eq_heightFn_of_ne hne]
    obtain ⟨hl₂_in, hcd, hbae⟩ := satisfiesLogBAE_of_heightFn_eq hN hNeven hζ hm hmN hl₁ hne hh'
    have hl₁_pos := branch_mem_Ioo_pos hN hNeven hζ hm hmN hl₁
    exact satisfiesMultBAE_of_satisfiesLogBAE hNpos hζ
      ((isValidBQN_even_iff hNeven _).mpr ⟨m, rfl⟩) hJ₂
      (cos_pos_Ioo (by linarith [Real.pi_pos]) hl₁_pos.2).ne'
      (cos_pos_Ioo hl₂_in.1 hl₂_in.2).ne' hcd hbae

/-! ## Section 5.1: Existence of Real Solutions for $J_1 \ne J_2$ -/

private lemma exists_root_Ioo_of_tendsto {f : ℝ → ℝ} {a b J : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Ioo a b)) {La Lb : ℝ}
    (hta : Tendsto f (𝓝[>] a) (𝓝 La)) (htb : Tendsto f (𝓝[<] b) (𝓝 Lb))
    (hJa : J < La) (hJb : Lb < J) : ∃ μ ∈ Set.Ioo a b, f μ = J := by
  have hx_ev : ∀ᶠ x in 𝓝[>] a, x ∈ Set.Ioo a b ∧ J < f x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab),
      hta (Ioi_mem_nhds hJa)] with x hx1 hx2 hx3
    exact ⟨⟨hx1, hx2⟩, hx3⟩
  rcases hx_ev.exists with ⟨x, hxIoo, hfx⟩
  have hy_ev : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Ioo x b ∧ f y < J := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxIoo.2), self_mem_nhdsWithin,
      htb (Iio_mem_nhds hJb)] with y hy1 hy2 hy3
    exact ⟨⟨hy1, hy2⟩, hy3⟩
  rcases hy_ev.exists with ⟨y, hyIoo, hfy⟩
  have hsub : Set.Icc x y ⊆ Set.Ioo a b := fun z hz ↦
    ⟨lt_of_lt_of_le hxIoo.1 hz.1, lt_of_le_of_lt hz.2 hyIoo.2⟩
  obtain ⟨μ, hμ_in, hμ_eq⟩ :=
    intermediate_value_Icc' hyIoo.1.le (hcont.mono hsub) ⟨hfy.le, hfx.le⟩
  exact ⟨μ, hsub hμ_in, hμ_eq⟩

private lemma bqn_ne_of_satisfiesLogBAE_eq {N : ℕ} (hN : 0 < N) {ζ J₁ J₂ l : ℝ}
    (h : SatisfiesLogBAE N ζ J₁ J₂ l l) : J₁ = J₂ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [satisfiesLogBAE_iff, satisfiesLogBAE1_iff, satisfiesLogBAE2_iff] at h
  have hsub : 2 * Real.pi / (N : ℝ) * J₁ = 2 * Real.pi / (N : ℝ) * J₂ := by
    simpa [sub_self] using h.1.symm.trans h.2
  have hc : 2 * Real.pi / (N : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hNne
  exact mul_left_cancel₀ hc hsub

private lemma ne_of_satisfiesLogBAE_of_ne {N : ℕ} (hN : 0 < N) {ζ J₁ J₂ l₁ l₂ : ℝ}
    (hJ : J₁ ≠ J₂) (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) : l₁ ≠ l₂ := fun heq ↦
  hJ (bqn_ne_of_satisfiesLogBAE_eq hN (heq ▸ h))

/-- Existence of a root `l₁ ∈ (K^{J₁}, K^{J₁ + 1})` of `heightFnCont N ζ l₁ = J₂` (and hence a
solution of `SatisfiesMultBAE`, and of `SatisfiesLogBAE` whenever `diffP N ζ l₁ ≠ -π/2`) for
even $N \ge 4$, $J_1 = m + 1/2$ ($0 \le m$, $m + 1 < N/2$), and valid $J_2$ satisfying
$-(N-3)/2 \le J_2$ and either $J_2 \le (N-3)/2$ or ($1 \le m$ and $J_2 = (N-1)/2$). -/
theorem exists_heightFnCont_root_of_pos {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) {J₂ : ℝ}
    (hJ₂ : IsValidBQN N J₂) (hJ₂_lo : -(((N : ℝ) - 3) / 2) ≤ J₂)
    (hJ₂_hi : J₂ ≤ ((N : ℝ) - 3) / 2 ∨ (1 ≤ m ∧ J₂ = ((N : ℝ) - 1) / 2)) :
    ∃ l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2)) (singularK N ζ ((m : ℝ) + 3 / 2)),
      heightFnCont N ζ l₁ = J₂ ∧
        (diffP N ζ l₁ ≠ -Real.pi / 2 →
          SatisfiesLogBAE N ζ ((m : ℝ) + 1 / 2) J₂ l₁ (mu2 N ζ l₁)) ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (mu2 N ζ l₁ : ℂ) := by
  have hN2 : 2 ≤ N := by omega
  have hmN' : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by linarith
  have hm1N : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by
    rcases hNeven with ⟨r, rfl⟩
    have hm_lt : m + 1 < r := by
      exact_mod_cast (by push_cast at hmN; linarith : (m : ℝ) + 1 < r)
    have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
    push_cast; linarith
  set a : ℝ := singularK N ζ ((m : ℝ) + 1 / 2)
  set b : ℝ := singularK N ζ ((m : ℝ) + 3 / 2)
  have hlt_star := singularK_lt_lambdaStar_lt_singularK hN2 hNeven hζ hm hmN
  have hab : a < b := lt_trans hlt_star.1 hlt_star.2
  have hite : (if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) = b :=
    ite_eq_left_iff.mpr fun h ↦ absurd hmN h
  have hcont : ContinuousOn (heightFnCont N ζ) (Set.Ioo a b) := by
    have h := continuousOn_heightFnCont_Ioo hN2 hNeven hζ hm hmN'
    rwa [hite] at h
  have hta : ∃ La, Tendsto (heightFnCont N ζ) (𝓝[>] a) (𝓝 La) ∧ J₂ < La := by
    have hcongr : ∀ᶠ μ in 𝓝[>] a, heightFn N ζ μ = heightFnCont N ζ μ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt_star.1)]
        with μ h1 h2
      exact (heightFnCont_eq_heightFn_of_ne
        (diffP_gt_neg_pi_div_two_of_mem hN2 hNeven hζ hm hmN ⟨h1, h2⟩).ne').symm
    rcases eq_or_lt_of_le hm with rfl | hm1
    · have ha0 : a = 0 := by dsimp [a]; rw [Int.cast_zero, zero_add, singularK_one_half hN2 hζ]
      have hJ2_lt : J₂ < ((N : ℝ) - 1) / 2 := by
        rcases hJ₂_hi with hle | ⟨hm1, _⟩ <;> [linarith; omega]
      refine ⟨((N : ℝ) - 1) / 2, ?_, hJ2_lt⟩
      have h0 := tendsto_heightFn_zero_right hN2 hζ
      rw [← ha0] at h0
      exact h0.congr' hcongr
    · obtain ⟨ht, hgt, _⟩ := tendsto_heightFn_singularK_right hN2 hζ hm1 hmN'
      refine ⟨_, ht.congr' hcongr, ?_⟩
      rcases hJ₂_hi with hle | ⟨_, heq⟩ <;> linarith
  have htb : ∃ Lb, Tendsto (heightFnCont N ζ) (𝓝[<] b) (𝓝 Lb) ∧ Lb < J₂ := by
    have hcongr : ∀ᶠ μ in 𝓝[<] b, heightFn N ζ μ = heightFnCont N ζ μ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_star.2), self_mem_nhdsWithin]
        with μ h1 h2
      exact (heightFnCont_eq_heightFn_of_ne
        (diffP_lt_neg_pi_div_two_of_mem hN2 hNeven hζ hm hmN ⟨h1, h2⟩).ne).symm
    obtain ⟨ht, _, hlt⟩ := tendsto_heightFn_singularK_left hN2 hζ (by omega : 1 ≤ m + 1) hm1N
    rw [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring] at ht hlt
    exact ⟨_, ht.congr' hcongr, by linarith⟩
  rcases hta with ⟨La, hLa, hJLa⟩
  rcases htb with ⟨Lb, hLb, hLbJ⟩
  obtain ⟨l₁, hl₁_in, hl₁_eq⟩ := exists_root_Ioo_of_tendsto (J := J₂) hab hcont hLa hLb hJLa hLbJ
  have hl₁_branch : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
    rwa [hite]
  refine ⟨l₁, hl₁_in, hl₁_eq, fun hne ↦ ?_,
      satisfiesMultBAE_of_heightFnCont_eq hN2 hNeven hζ hm hmN' hl₁_branch hJ₂ hl₁_eq⟩
  exact (satisfiesLogBAE_of_heightFn_eq hN2 hNeven hζ hm hmN' hl₁_branch hne
    (heightFnCont_eq_heightFn_of_ne hne ▸ hl₁_eq)).2.2

/-- Existence of a real logarithmic and multiplicative BAE solution `(l₁, l₂)` in `(-π/2, π/2)²`
with `cos (l₁ - l₂) ≠ 0` and `l₁ ≠ l₂` for every top pair `(J₁, (N - 1)/2)` with
`3/2 ≤ J₁ ≤ (N - 3)/2` (`eq:J1J2_equation`). -/
theorem exists_real_logBAE_top_pair {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ J₁ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hlo : 3 / 2 ≤ J₁) (hhi : J₁ ≤ ((N : ℝ) - 3) / 2) :
    ∃ l₁ l₂ : ℝ, l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ Real.cos (l₁ - l₂) ≠ 0 ∧ l₁ ≠ l₂ ∧
      SatisfiesLogBAE N ζ J₁ (((N : ℝ) - 1) / 2) l₁ l₂ ∧
      SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : 0 < N := by omega
  rcases hNeven with ⟨r, rfl⟩
  have hr : 2 ≤ r := by omega
  set m : ℤ := (r : ℤ) - 1
  have hm : 0 ≤ m := by dsimp [m]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hJ_eq : (m : ℝ) + 1 / 2 = (((r + r : ℕ) : ℝ) - 1) / 2 := by dsimp [m]; push_cast; ring
  have hmN : (m : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by linarith
  have hnot : ¬ ((m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2) := by dsimp [m]; push_cast; linarith
  have hite : (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
      then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) = Real.pi / 2 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  set a : ℝ := singularK (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2)
  have hK_mem := singularK_mem_Ioo hN2 hζ hm1 hmN
  rw [hJ_eq] at hK_mem
  have hab : a < Real.pi / 2 := hK_mem.2.2
  have hcont : ContinuousOn (heightFnCont (r + r) ζ) (Set.Ioo a (Real.pi / 2)) := by
    have h := continuousOn_heightFnCont_Ioo hN2 ⟨r, rfl⟩ hζ hm hmN
    rwa [hJ_eq, hite] at h
  have hcongr : ∀ᶠ μ in 𝓝[>] a, heightFn (r + r) ζ μ = heightFnCont (r + r) ζ μ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with μ h1 h2
    exact (heightFnCont_eq_heightFn_of_ne
      (diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ ⟨h1, h2⟩).ne').symm
  obtain ⟨ht_a, hgt_a, _⟩ := tendsto_heightFn_singularK_right hN2 hζ hm1 hmN
  rw [hJ_eq] at ht_a hgt_a
  have htb : Tendsto (heightFnCont (r + r) ζ) (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
    have hcongr_b : ∀ᶠ μ in 𝓝[<] (Real.pi / 2),
        heightFn (r + r) ζ μ = heightFnCont (r + r) ζ μ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with μ h1 h2
      exact (heightFnCont_eq_heightFn_of_ne
        (diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ ⟨h1, h2⟩).ne').symm
    exact (tendsto_heightFn_pi_div_two_left hNpos ⟨r, rfl⟩ hζ).congr' hcongr_b
  obtain ⟨μ, hμ_in, hμ_eq⟩ := exists_root_Ioo_of_tendsto (J := J₁) hab hcont
    (ht_a.congr' hcongr) htb (by linarith) (by linarith)
  have hμ_branch : μ ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
    rwa [hJ_eq, hite]
  have hμ_top : μ ∈ Set.Ioo (singularK (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2)) (Real.pi / 2) :=
    hμ_in
  have hne := (diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ hμ_top).ne'
  have hfn_eq : heightFn (r + r) ζ μ = J₁ := (heightFnCont_eq_heightFn_of_ne hne) ▸ hμ_eq
  obtain ⟨hl₂_in, hcd, hbae⟩ := satisfiesLogBAE_of_heightFn_eq hN2 ⟨r, rfl⟩ hζ hm hmN
    hμ_branch hne hfn_eq
  rw [hJ_eq] at hbae
  have hswap := satisfiesLogBAE_swap hbae
  have hμ_mem : μ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hK_mem.2.1, hμ_top.1, Real.pi_pos], hμ_top.2⟩
  have hcd' : Real.cos (mu2 (r + r) ζ μ - μ) ≠ 0 := by
    rwa [show mu2 (r + r) ζ μ - μ = -(μ - mu2 (r + r) ζ μ) by ring, Real.cos_neg]
  have hvalid_top : IsValidBQN (r + r) ((((r + r : ℕ) : ℝ) - 1) / 2) :=
    (isValidBQN_even_iff ⟨r, rfl⟩ _).mpr ⟨m, hJ_eq.symm⟩
  have hc1 : Real.cos (mu2 (r + r) ζ μ) ≠ 0 := (cos_pos_Ioo hl₂_in.1 hl₂_in.2).ne'
  have hc2 : Real.cos μ ≠ 0 := (cos_pos_Ioo hμ_mem.1 hμ_mem.2).ne'
  have hne_l : mu2 (r + r) ζ μ ≠ μ :=
    ne_of_satisfiesLogBAE_of_ne hNpos (by linarith) hswap
  exact ⟨mu2 (r + r) ζ μ, μ, hl₂_in, hμ_mem, hcd', hne_l, hswap,
    satisfiesMultBAE_of_satisfiesLogBAE hNpos hζ hJ₁ hvalid_top hc1 hc2 hcd' hswap⟩

private lemma interior_root_pair_of_pos {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) {J₂ : ℝ}
    (hJ₂ : IsValidBQN N J₂) (hJ₂_lo : -(((N : ℝ) - 3) / 2) ≤ J₂)
    (hJ₂_hi : J₂ ≤ ((N : ℝ) - 3) / 2) (hneJ : (m : ℝ) + 1 / 2 ≠ J₂) :
    ∃ μ₁ μ₂ : ℝ, μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ μ₁ ≠ μ₂ ∧
      heightFnCont N ζ μ₁ = J₂ ∧ μ₂ = mu2 N ζ μ₁ ∧
      SatisfiesMultBAE N ζ (μ₁ : ℂ) (μ₂ : ℂ) ∧
      (diffP N ζ μ₁ ≠ -Real.pi / 2 →
        Real.cos (μ₁ - μ₂) ≠ 0 ∧ SatisfiesLogBAE N ζ ((m : ℝ) + 1 / 2) J₂ μ₁ μ₂) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hmN' : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by linarith
  obtain ⟨μ₁, hμ₁_in, hμ₁_eq, hμ₁_log, hμ₁_mult⟩ :=
    exists_heightFnCont_root_of_pos hN hNeven hζ hm hmN hJ₂ hJ₂_lo (Or.inl hJ₂_hi)
  have hμ₁_br : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmN h]; exact hμ₁_in
  have hμ₁_pos := branch_mem_Ioo_pos hN2 hNeven hζ hm hmN' hμ₁_br
  have hμ₁_mem : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hμ₁_pos.1], hμ₁_pos.2⟩
  set μ₂ : ℝ := mu2 N ζ μ₁
  have hμ₂_mem : μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := mu2_mem_Ioo N ζ μ₁
  refine ⟨μ₁, μ₂, hμ₁_mem, hμ₂_mem, ?_, hμ₁_eq, rfl, hμ₁_mult, fun hP ↦ ?_⟩
  · by_cases hP : diffP N ζ μ₁ = -Real.pi / 2
    · intro heq
      have hP' : μ₂ - μ₁ = -Real.pi / 2 := by rw [← diffP_def]; exact hP
      linarith [Real.pi_pos]
    · exact ne_of_satisfiesLogBAE_of_ne hNpos hneJ (hμ₁_log hP)
  · exact ⟨(satisfiesLogBAE_of_heightFn_eq hN2 hNeven hζ hm hmN' hμ₁_br hP
      (heightFnCont_eq_heightFn_of_ne hP ▸ hμ₁_eq)).2.1, hμ₁_log hP⟩

/-- Existence of real solutions `(l₁, l₂) ∈ (-π/2, π/2)²` (`l₁ ≠ l₂`) for every distinct
interior Bethe quantum number pair `-(N - 1)/2 < J₁ < J₂ < (N - 1)/2` (`eq:finite_bqn_set`). -/
theorem exists_real_sol_of_distinct_interior_bqn {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    {ζ J₁ J₂ : ℝ} (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂)
    (hlo : -(((N : ℝ) - 1) / 2) < J₁) (hmid : J₁ < J₂) (hhi : J₂ < ((N : ℝ) - 1) / 2) :
    ∃ l₁ l₂ : ℝ, l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ l₁ ≠ l₂ ∧
      SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
      ((Real.cos (l₁ - l₂) ≠ 0 ∧ SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) ∨
        (|l₁ - l₂| = Real.pi / 2 ∧
          (heightFnCont N ζ l₁ = J₂ ∨ heightFnCont N ζ l₂ = J₁ ∨
            heightFnCont N ζ (-l₁) = -J₂))) := by
  rcases hNeven with ⟨r, rfl⟩
  have hbd : ∀ {J : ℝ}, IsValidBQN (r + r) J →
      -((((r + r : ℕ) : ℝ) - 1) / 2) < J → J < (((r + r : ℕ) : ℝ) - 1) / 2 →
      -((((r + r : ℕ) : ℝ) - 3) / 2) ≤ J ∧ J ≤ (((r + r : ℕ) : ℝ) - 3) / 2 := by
    intro J hJ hJlo hJhi
    rcases (isValidBQN_even_iff ⟨r, rfl⟩ J).mp hJ with ⟨m, rfl⟩
    have hm_gt : -(r : ℤ) < m := by
      exact_mod_cast (by push_cast at hJlo; linarith : -((r : ℝ)) < (m : ℝ))
    have hm_lt : m < (r : ℤ) - 1 := by
      exact_mod_cast (by push_cast at hJhi; linarith : (m : ℝ) < (r : ℝ) - 1)
    have h1 : (-((r : ℤ) - 1) : ℝ) ≤ m := by exact_mod_cast (by omega : -((r : ℤ) - 1) ≤ m)
    have h2 : (m : ℝ) ≤ ((r : ℤ) - 2 : ℝ) := by exact_mod_cast (by omega : m ≤ (r : ℤ) - 2)
    push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  have hJ1_bd := hbd hJ₁ hlo (lt_trans hmid hhi)
  have hJ2_bd := hbd hJ₂ (lt_trans hlo hmid) hhi
  have hm_of : ∀ {J : ℝ}, IsValidBQN (r + r) J → 0 < J → J ≤ (((r + r : ℕ) : ℝ) - 3) / 2 →
      ∃ m : ℤ, 0 ≤ m ∧ (m : ℝ) + 1 / 2 = J ∧ (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2 := by
    intro J hJ hJpos hJhi
    obtain ⟨m, hm_eq⟩ := (isValidBQN_even_iff ⟨r, rfl⟩ J).mp hJ
    have : (-1 : ℤ) < 2 * m := by
      exact_mod_cast (by rw [hm_eq] at hJpos; linarith : (-1 : ℝ) < 2 * (m : ℝ))
    exact ⟨m, by omega, hm_eq.symm, by linarith⟩
  have hne0 : ∀ {J : ℝ}, IsValidBQN (r + r) J → J ≠ 0 := fun hJ h0 ↦ by
    rcases (isValidBQN_even_iff ⟨r, rfl⟩ _).mp hJ with ⟨m, hm_eq⟩
    have : 2 * m + 1 = 0 := by exact_mod_cast (by linarith : 2 * (m : ℝ) + 1 = 0)
    omega
  rcases lt_or_gt_of_ne (hne0 hJ₁) with hJ1_neg | hJ1_pos
  · rcases lt_or_gt_of_ne (hne0 hJ₂) with hJ2_neg | hJ2_pos
    · obtain ⟨m, hm, hm_eq, hmN⟩ := hm_of (isValidBQN_neg ⟨r, rfl⟩ hJ₁) (by linarith)
        (by linarith [hJ1_bd.1])
      obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hfn, hmu2, hmult, hlog_of⟩ :=
        interior_root_pair_of_pos hN ⟨r, rfl⟩ hζ hm hmN (isValidBQN_neg ⟨r, rfl⟩ hJ₂)
          (by linarith [hJ2_bd.2]) (by linarith [hJ2_bd.1]) (by linarith)
      refine ⟨-μ₁, -μ₂, ⟨by linarith [hμ₁.2], by linarith [hμ₁.1]⟩,
        ⟨by linarith [hμ₂.2], by linarith [hμ₂.1]⟩, fun heq ↦ hne (by linarith),
        by simpa [Complex.ofReal_neg] using satisfiesMultBAE_neg hmult, ?_⟩
      by_cases hP : diffP (r + r) ζ μ₁ = -Real.pi / 2
      · right
        have hP' : μ₂ - μ₁ = -Real.pi / 2 := by rw [hmu2, ← diffP_def]; exact hP
        exact ⟨by rw [show -μ₁ - -μ₂ = μ₂ - μ₁ by ring, hP', neg_div, abs_neg,
          abs_of_pos Real.pi_div_two_pos], Or.inr (Or.inr (by rwa [neg_neg]))⟩
      · left
        obtain ⟨hcd, hlog⟩ := hlog_of hP
        rw [hm_eq] at hlog
        have hdiff_ne_int : ∀ k : ℤ, (2 * (μ₁ - μ₂) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
          intro k hk
          have hkeq := (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hk
          have h1 : (-1 : ℤ) < 2 * k := by
            exact_mod_cast (by nlinarith [hμ₁.1, hμ₂.2, Real.pi_pos, hkeq] :
              (-1 : ℝ) < 2 * (k : ℝ))
          have h2 : 2 * k < (3 : ℤ) := by
            exact_mod_cast (by nlinarith [hμ₁.2, hμ₂.1, Real.pi_pos, hkeq] : 2 * (k : ℝ) < 3)
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · exact hcd (by simp at hkeq; rw [show μ₁ - μ₂ = -Real.pi / 2 by linarith, neg_div,
              Real.cos_neg, Real.cos_pi_div_two])
          · exact hcd (by simp at hkeq; rw [show μ₁ - μ₂ = Real.pi / 2 by linarith,
              Real.cos_pi_div_two])
        have hneg := satisfiesLogBAE_neg hdiff_ne_int hlog
        rw [neg_neg, neg_neg] at hneg
        exact ⟨by rwa [show -μ₁ - -μ₂ = -(μ₁ - μ₂) by ring, Real.cos_neg], hneg⟩
    · obtain ⟨m, hm, hm_eq, hmN⟩ := hm_of hJ₂ hJ2_pos hJ2_bd.2
      obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hfn, hmu2, hmult, hlog_of⟩ :=
        interior_root_pair_of_pos hN ⟨r, rfl⟩ hζ hm hmN hJ₁ hJ1_bd.1 hJ1_bd.2
          (by rw [hm_eq]; exact hmid.ne')
      refine ⟨μ₂, μ₁, hμ₂, hμ₁, hne.symm, satisfiesMultBAE_swap hmult, ?_⟩
      by_cases hP : diffP (r + r) ζ μ₁ = -Real.pi / 2
      · right
        have hP' : μ₂ - μ₁ = -Real.pi / 2 := by rw [hmu2, ← diffP_def]; exact hP
        exact ⟨by rw [hP', neg_div, abs_neg, abs_of_pos Real.pi_div_two_pos], Or.inr (Or.inl hfn)⟩
      · left
        obtain ⟨hcd, hlog⟩ := hlog_of hP
        rw [hm_eq] at hlog
        exact ⟨by rwa [show μ₂ - μ₁ = -(μ₁ - μ₂) by ring, Real.cos_neg],
          satisfiesLogBAE_swap hlog⟩
  · obtain ⟨m, hm, hm_eq, hmN⟩ := hm_of hJ₁ hJ1_pos hJ1_bd.2
    obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hfn, hmu2, hmult, hlog_of⟩ :=
      interior_root_pair_of_pos hN ⟨r, rfl⟩ hζ hm hmN hJ₂ hJ2_bd.1 hJ2_bd.2
        (by rw [hm_eq]; exact hmid.ne)
    refine ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hmult, ?_⟩
    by_cases hP : diffP (r + r) ζ μ₁ = -Real.pi / 2
    · right
      have hP' : μ₂ - μ₁ = -Real.pi / 2 := by rw [hmu2, ← diffP_def]; exact hP
      exact ⟨by rw [show μ₁ - μ₂ = Real.pi / 2 by linarith, abs_of_pos Real.pi_div_two_pos],
        Or.inl hfn⟩
    · left
      obtain ⟨hcd, hlog⟩ := hlog_of hP
      rw [hm_eq] at hlog
      exact ⟨hcd, hlog⟩

/-! ## Section 5.5: Diagonal Solutions ($J_1 = J_2$), Derivatives, and Monotonicity Erratum -/

/-- Diagonal anchor rapidity $\mu_0(N, \zeta, J_1) = \arctan(\tanh(\zeta/2)\tan(\pi J_1 / N))$
where $\mu_2(\mu_0) = \mu_0$ and $h(\zeta, \mu_0) = J_1$. -/
noncomputable def diagAnchor (N : ℕ) (ζ J₁ : ℝ) : ℝ :=
  Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))

/-- Definitional expansion of `diagAnchor`. -/
lemma diagAnchor_def (N : ℕ) (ζ J₁ : ℝ) :
    diagAnchor N ζ J₁ = Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N)) := by
  rfl

private lemma diagAnchor_branch_props {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    let μ₀ := diagAnchor N ζ J₁
    μ₀ ∈ Set.Ioo (singularK N ζ J₁)
        (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) ∧
      μ₀ ∈ Set.Ioo 0 (Real.pi / 2) ∧ phaseA N ζ μ₀ = Real.pi * J₁ ∧
      Real.sin (phaseA N ζ μ₀) = (-1 : ℝ) ^ m ∧ Real.cos (phaseA N ζ μ₀) = 0 ∧
      mu2TanDen N ζ μ₀ = (-1 : ℝ) ^ m := by
  intro J₁ μ₀
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ1_pos : 0 < J₁ := by dsimp [J₁]; linarith
  have hθ_pos : 0 < Real.pi * J₁ / N := by positivity
  have hθ_lt : Real.pi * J₁ / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNreal two_pos]; dsimp [J₁]; nlinarith [Real.pi_pos]
  have hμ₀_pos : 0 < μ₀ := by
    dsimp [μ₀]; rw [diagAnchor_def]
    exact Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1 (tan_pos_Ioo hθ_pos hθ_lt))
  have hμ₀_lt : μ₀ < Real.pi / 2 := by
    dsimp [μ₀]; rw [diagAnchor_def]; exact Real.arctan_lt_pi_div_two _
  have hlo : singularK N ζ J₁ < μ₀ := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · dsimp [J₁]; rwa [Int.cast_zero, zero_add, singularK_one_half hN hζ]
    · exact (singularK_spec hN hζ hm1 hmN).1.2
  have hhi : μ₀ < if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2 := by
    split_ifs with htop
    · have hlt_star : μ₀ < lambdaStar N ζ J₁ := by
        dsimp [μ₀]; rw [diagAnchor_def, lambdaStar_def]
        refine Real.arctan_strictMono (mul_lt_mul_of_pos_left ?_ (tanh_half_mem_Ioo hζ).1)
        have hθ1_lo : 0 < Real.pi / N * (J₁ + 1 / 2) := by
          have : 0 < J₁ + 1 / 2 := by linarith
          positivity
        have hθ1_hi : Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNreal two_pos]
          dsimp [J₁]; nlinarith [Real.pi_pos]
        refine Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hθ_pos], hθ_lt⟩
          ⟨by linarith [Real.pi_pos, hθ1_lo], hθ1_hi⟩ ?_
        rw [div_mul_eq_mul_div]
        exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hNreal
      exact lt_trans hlt_star (singularK_lt_lambdaStar_lt_singularK hN hNeven hζ hm htop).2
    · exact hμ₀_lt
  have hA : phaseA N ζ μ₀ = Real.pi * J₁ := by
    have h := phaseA_arctan_tanh_mul_tan (N := N) hζ
      (by linarith [Real.pi_pos, hθ_pos]) hθ_lt
    dsimp [μ₀]; rw [diagAnchor_def, h]; field_simp [hNreal.ne']
  have hA_eq : phaseA N ζ μ₀ = Real.pi / 2 + (m : ℝ) * Real.pi := by
    rw [hA]; dsimp [J₁]; ring
  have hsinA : Real.sin (phaseA N ζ μ₀) = (-1 : ℝ) ^ m := by
    rw [hA_eq, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  have hcosA : Real.cos (phaseA N ζ μ₀) = 0 := by
    rw [hA_eq, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  exact ⟨⟨hlo, hhi⟩, ⟨hμ₀_pos, hμ₀_lt⟩, hA, hsinA, hcosA,
    by rw [mu2TanDen_def, hsinA, hcosA, mul_zero, sub_zero]⟩

/-- At the diagonal anchor $\mu_0 = \mathrm{diagAnchor}(N, \zeta, J_1)$,
$\mu_2(\mu_0) = \mu_0$. -/
theorem mu2_diagAnchor {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ J₁ : ℝ} (hζ : 0 < ζ)
    (hJ₁ : IsValidBQN N J₁) (hJ₁_pos : 0 < J₁) (hJ₁_le : J₁ ≤ ((N : ℝ) - 1) / 2) :
    mu2 N ζ (diagAnchor N ζ J₁) = diagAnchor N ζ J₁ := by
  rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, rfl⟩
  have hm : 0 ≤ m := by
    have : (-1 : ℤ) < 2 * m := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (m : ℝ))
    omega
  obtain ⟨_, hmem, _, hsinA, hcosA, _⟩ := diagAnchor_branch_props hN hNeven hζ hm hJ₁_le
  have hsign : (-1 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
  rw [mu2_def, mu2Tan_def, hsinA, hcosA, mul_zero, add_zero, mul_zero, sub_zero,
    mul_div_cancel_right₀ _ hsign, Real.arctan_tan (by linarith [Real.pi_pos, hmem.1]) hmem.2]

/-- At the diagonal anchor $\mu_0 = \mathrm{diagAnchor}(N, \zeta, J_1)$, $P(\mu_0) = 0$ and
$h(\zeta, \mu_0) = J_1$, and $(\mu_0, \mu_0)$ solves `SatisfiesLogBAE`. -/
theorem heightFn_diagAnchor {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ J₁ : ℝ} (hζ : 0 < ζ)
    (hJ₁ : IsValidBQN N J₁) (hJ₁_pos : 0 < J₁) (hJ₁_le : J₁ ≤ ((N : ℝ) - 1) / 2) :
    let μ₀ := diagAnchor N ζ J₁
    diffP N ζ μ₀ = 0 ∧ heightFn N ζ μ₀ = J₁ ∧ SatisfiesLogBAE N ζ J₁ J₁ μ₀ μ₀ := by
  intro μ₀
  rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, rfl⟩
  have hm : 0 ≤ m := by
    have : (-1 : ℤ) < 2 * m := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (m : ℝ))
    omega
  obtain ⟨hbr, _, hA, _, _, _⟩ := diagAnchor_branch_props hN hNeven hζ hm hJ₁_le
  have hmu2 : mu2 N ζ μ₀ = μ₀ := mu2_diagAnchor hN hNeven hζ hJ₁ hJ₁_pos hJ₁_le
  have hdiff : diffP N ζ μ₀ = 0 := by rw [diffP_def, hmu2, sub_self]
  have hh : heightFn N ζ μ₀ = (m : ℝ) + 1 / 2 := by
    have hgf : gaussFloor 0 = 0 :=
      gaussFloor_eq_zero (by linarith [Real.pi_pos]) Real.pi_div_two_pos
    rw [heightFn_def, hmu2, sub_self, Real.tan_zero, zero_div, Real.arctan_zero, mul_zero,
      sub_zero, hgf, Int.cast_zero, sub_zero, show (N : ℝ) / Real.pi *
        Real.arctan (Real.tan μ₀ / Real.tanh (ζ / 2)) = phaseA N ζ μ₀ / Real.pi by
        rw [phaseA_def]; ring, hA]
    field_simp [Real.pi_ne_zero]
  have hne : diffP N ζ μ₀ ≠ -Real.pi / 2 := by rw [hdiff]; linarith [Real.pi_pos]
  have hbae := (satisfiesLogBAE_of_heightFn_eq hN hNeven hζ hm hJ₁_le hbr hne hh).2.2
  rw [hmu2] at hbae
  exact ⟨hdiff, hh, hbae⟩

/-- Alias matching the task-spec name `satisfiesLogBAE_diagAnchor`. -/
theorem satisfiesLogBAE_diagAnchor {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ J₁ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hJ₁_pos : 0 < J₁) (hJ₁_le : J₁ ≤ ((N : ℝ) - 1) / 2) :
    SatisfiesLogBAE N ζ J₁ J₁ (diagAnchor N ζ J₁) (diagAnchor N ζ J₁) :=
  (heightFn_diagAnchor hN hNeven hζ hJ₁ hJ₁_pos hJ₁_le).2.2

private lemma heightTail_eq_cot_formula {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    (if θ = -Real.pi / 2 then (1 / 2 : ℝ) else
      -1 / Real.pi * Real.arctan (Real.tan θ / Real.tanh ζ) - (gaussFloor θ : ℝ)) =
      1 / 2 + 1 / Real.pi * Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ) := by
  have htz := (tanh_mem_Ioo hζ).1
  have hsin : Real.sin θ < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2] : 0 < -θ) (by linarith [hθ.1])
    rwa [Real.sin_neg, neg_pos] at h
  have hcot : (Real.tan θ / Real.tanh ζ)⁻¹ = Real.tanh ζ * Real.cos θ / Real.sin θ := by
    rw [inv_div, Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_comm (Real.tanh ζ)]
  split_ifs with hmid
  · rw [hmid, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div, Real.arctan_zero,
      mul_zero, add_zero]
  · rcases lt_or_gt_of_ne hmid with hlt | hgt
    · have hc := cos_pos_Ioo (by linarith [hθ.1, Real.pi_pos])
        (by linarith : θ + Real.pi < Real.pi / 2)
      rw [Real.cos_add_pi] at hc
      have harc := Real.arctan_inv_of_pos (div_pos (Real.tan_eq_sin_div_cos θ ▸
        div_pos_of_neg_of_neg hsin (by linarith)) htz)
      rw [gaussFloor_eq_neg_one (by linarith [hθ.1, Real.pi_pos]) hlt, Int.cast_neg, Int.cast_one,
        show Real.arctan (Real.tan θ / Real.tanh ζ) = Real.pi / 2 -
          Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ) by linarith [hcot ▸ harc]]
      field_simp [Real.pi_ne_zero]; ring
    · have harc := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (Real.tan_eq_sin_div_cos θ ▸
        div_neg_of_neg_of_pos hsin (cos_pos_Ioo hgt (by linarith [hθ.2, Real.pi_pos]))) htz)
      rw [gaussFloor_eq_zero hgt (by linarith [hθ.2, Real.pi_pos]), Int.cast_zero, sub_zero,
        show Real.arctan (Real.tan θ / Real.tanh ζ) = -(Real.pi / 2) -
          Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ) by linarith [hcot ▸ harc]]
      field_simp [Real.pi_ne_zero]; ring

/-- General derivative formula for `heightFnCont N ζ` wherever $\cos \mu_1 \ne 0$,
`mu2TanDen N ζ μ₁ ≠ 0`, and $P(\mu_1) \in (-\pi, \pi/2)$. -/
theorem hasDerivAt_heightFnCont {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ₁ ≠ 0)
    (hden : mu2TanDen N ζ μ₁ ≠ 0)
    (hdiff : diffP N ζ μ₁ ∈ Set.Ioo (-Real.pi) (Real.pi / 2)) :
    HasDerivAt (heightFnCont N ζ)
      (phaseADeriv N ζ (mu2 N ζ μ₁) / Real.pi *
          (1 - Real.tanh ζ * phaseADeriv N ζ μ₁ /
            (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)) +
        Real.tanh ζ ^ 2 * phaseADeriv N ζ μ₁ /
          (Real.pi *
            (Real.sin (diffP N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (diffP N ζ μ₁) ^ 2) *
            (Real.sin (phaseA N ζ μ₁) ^ 2 +
              Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2))) μ₁ := by
  have hm2 := mu2_mem_Ioo N ζ μ₁
  have hc_u : Real.cos (mu2 N ζ μ₁) ≠ 0 := (cos_pos_Ioo hm2.1 hm2.2).ne'
  have hmu2 := hasDerivAt_mu2 (N := N) hζ hcos hden
  have hdiff_d := hasDerivAt_diffP (N := N) hζ hcos hden
  have hA_u : HasDerivAt (fun y ↦ 1 / Real.pi * phaseA N ζ y)
      (phaseADeriv N ζ (mu2 N ζ μ₁) / Real.pi) (mu2 N ζ μ₁) := by
    have hA : HasDerivAt (phaseA N ζ) (phaseADeriv N ζ (mu2 N ζ μ₁)) (mu2 N ζ μ₁) := by
      simpa [phaseADeriv_def] using hasDerivAt_phaseA (N := N) hζ hc_u
    exact (hA.const_mul (1 / Real.pi)).congr_deriv (by ring)
  have hlead : HasDerivAt
      (fun x ↦ (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ x) / Real.tanh (ζ / 2)))
      (phaseADeriv N ζ (mu2 N ζ μ₁) / Real.pi *
        (1 - Real.tanh ζ * phaseADeriv N ζ μ₁ /
          (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)))
      μ₁ :=
    (hA_u.comp μ₁ hmu2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]; rw [phaseA_def]; ring)
  have hD_A_pos := sin_sq_add_tanh_sq_mul_cos_sq_pos' hζ (phaseA N ζ μ₁)
  have hD_th_pos := sin_sq_add_tanh_sq_mul_cos_sq_pos' hζ (diffP N ζ μ₁)
  set θ := diffP N ζ μ₁
  by_cases hneg : θ < 0
  · have hsin_ne : Real.sin θ ≠ 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [hdiff.1])
      rw [Real.sin_neg, neg_pos] at h; exact h.ne
    have hq_d : HasDerivAt (fun t ↦ Real.tanh ζ * Real.cos t / Real.sin t)
        ((-Real.tanh ζ) / Real.sin θ ^ 2) θ := by
      refine (((Real.hasDerivAt_cos θ).const_mul (Real.tanh ζ)).div
        (Real.hasDerivAt_sin θ) hsin_ne).congr_deriv ?_
      have h1 := Real.sin_sq_add_cos_sq θ
      field_simp [hsin_ne]; linear_combination -Real.tanh ζ * h1
    have harc_d : HasDerivAt
        (fun t ↦ 1 / 2 + 1 / Real.pi * Real.arctan (Real.tanh ζ * Real.cos t / Real.sin t))
        (-Real.tanh ζ / (Real.pi * (Real.sin θ ^ 2 + Real.tanh ζ ^ 2 * Real.cos θ ^ 2))) θ := by
      refine (((Real.hasDerivAt_arctan _).comp θ hq_d).const_mul (1 / Real.pi)).const_add
        (1 / 2) |>.congr_deriv ?_
      have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
      have hden_ne : (1 + (Real.tanh ζ * Real.cos θ / Real.sin θ) ^ 2) ≠ 0 := by positivity
      field_simp [hsin2, hden_ne, Real.pi_ne_zero, hD_th_pos.ne']
    have htail_d : HasDerivAt
        (fun x ↦ 1 / 2 + 1 / Real.pi *
          Real.arctan (Real.tanh ζ * Real.cos (diffP N ζ x) / Real.sin (diffP N ζ x)))
        (Real.tanh ζ ^ 2 * phaseADeriv N ζ μ₁ /
          (Real.pi * (Real.sin θ ^ 2 + Real.tanh ζ ^ 2 * Real.cos θ ^ 2) *
            (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)))
        μ₁ := by
      refine (harc_d.comp μ₁ hdiff_d).congr_deriv ?_
      field_simp [Real.pi_ne_zero, hD_th_pos.ne', hD_A_pos.ne']
    refine (hlead.add htail_d).congr_of_eventuallyEq ?_
    filter_upwards [hdiff_d.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := -Real.pi) (b := 0) hdiff.1 hneg)] with x hx
    simp only [Pi.add_apply]
    rw [heightFnCont_def, ← heightTail_eq_cot_formula hζ hx]
    split_ifs <;> [rfl; (rw [heightFn_def, ← diffP_def N ζ x]; ring)]
  · push Not at hneg
    have hcos_th : Real.cos θ ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos]) hdiff.2).ne'
    have hq_d : HasDerivAt (fun t ↦ Real.tan t / Real.tanh ζ)
        (1 / (Real.cos θ ^ 2 * Real.tanh ζ)) θ :=
      ((Real.hasDerivAt_tan hcos_th).div_const (Real.tanh ζ)).congr_deriv (by ring)
    have harc_d : HasDerivAt (fun t ↦ -1 / Real.pi * Real.arctan (Real.tan t / Real.tanh ζ))
        (-Real.tanh ζ / (Real.pi * (Real.sin θ ^ 2 + Real.tanh ζ ^ 2 * Real.cos θ ^ 2))) θ := by
      refine (((Real.hasDerivAt_arctan _).comp θ hq_d).const_mul (-1 / Real.pi)).congr_deriv ?_
      have htz := (tanh_mem_Ioo hζ).1.ne'
      have hcos2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos_th
      have htan_eq : (1 + (Real.tan θ / Real.tanh ζ) ^ 2) =
          (Real.sin θ ^ 2 + Real.tanh ζ ^ 2 * Real.cos θ ^ 2) /
            (Real.cos θ ^ 2 * Real.tanh ζ ^ 2) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_th, htz]; ring
      rw [htan_eq]; field_simp [hcos2, htz, Real.pi_ne_zero, hD_th_pos.ne']
    have htail_d : HasDerivAt
        (fun x ↦ -1 / Real.pi * Real.arctan (Real.tan (diffP N ζ x) / Real.tanh ζ))
        (Real.tanh ζ ^ 2 * phaseADeriv N ζ μ₁ /
          (Real.pi * (Real.sin θ ^ 2 + Real.tanh ζ ^ 2 * Real.cos θ ^ 2) *
            (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)))
        μ₁ := by
      refine (harc_d.comp μ₁ hdiff_d).congr_deriv ?_
      field_simp [Real.pi_ne_zero, hD_th_pos.ne', hD_A_pos.ne']
    refine (hlead.add htail_d).congr_of_eventuallyEq ?_
    filter_upwards [hdiff_d.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := -Real.pi / 2) (b := Real.pi / 2) (by linarith [Real.pi_pos]) hdiff.2)]
      with x hx
    simp only [Pi.add_apply]
    rw [heightFnCont_eq_heightFn_of_ne (ne_of_gt hx.1), heightFn_def, ← diffP_def N ζ x,
      gaussFloor_eq_zero hx.1 hx.2, Int.cast_zero, sub_zero]
    ring

private lemma neg_one_zpow_sq_real (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]; norm_num

/-- Derivative of `heightFnCont` and `heightFn` at the diagonal anchor $\mu_0$. -/
theorem hasDerivAt_heightFn_diagAnchor {N m : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    (hmN : 1 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ) :
    let J₁ : ℝ := ((N : ℝ) - 1 - 2 * (m : ℝ)) / 2
    let μ₀ : ℝ := diagAnchor N ζ J₁
    HasDerivAt (heightFnCont N ζ)
        (phaseADeriv N ζ μ₀ / Real.pi * (2 - Real.tanh ζ * phaseADeriv N ζ μ₀)) μ₀ ∧
      HasDerivAt (heightFn N ζ)
        (phaseADeriv N ζ μ₀ / Real.pi * (2 - Real.tanh ζ * phaseADeriv N ζ μ₀)) μ₀ := by
  intro J₁ μ₀
  rcases hNeven with ⟨r, rfl⟩
  set m' : ℤ := (r : ℤ) - 1 - (m : ℤ)
  have hm' : 0 ≤ m' := by dsimp [m']; omega
  have hJ_eq : (m' : ℝ) + 1 / 2 = J₁ := by dsimp [m', J₁]; push_cast; ring
  have hm'N : (m' : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by
    dsimp [m']; push_cast; linarith
  have hvalid : IsValidBQN (r + r) J₁ := (isValidBQN_even_iff ⟨r, rfl⟩ J₁).mpr ⟨m', hJ_eq.symm⟩
  have hJ_pos : 0 < J₁ := by
    have : (1 + 2 * (m : ℝ)) < ((r + r : ℕ) : ℝ) := by exact_mod_cast hmN
    dsimp [J₁]; linarith
  have hJ_le : J₁ ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by rw [← hJ_eq]; exact hm'N
  obtain ⟨_, hmem, _, hsinA, hcosA, hden⟩ := diagAnchor_branch_props (by omega : 2 ≤ r + r)
    ⟨r, rfl⟩ hζ hm' hm'N
  rw [hJ_eq] at hmem hsinA hcosA hden
  have hcos : Real.cos μ₀ ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos, hmem.1]) hmem.2).ne'
  have hden_ne : mu2TanDen (r + r) ζ μ₀ ≠ 0 := by rw [hden]; exact zpow_ne_zero m' (by norm_num)
  have hmu2 := mu2_diagAnchor (by omega : 2 ≤ r + r) ⟨r, rfl⟩ hζ hvalid hJ_pos hJ_le
  have hdiff0 : diffP (r + r) ζ μ₀ = 0 := by rw [diffP_def, hmu2, sub_self]
  have hd_cont := hasDerivAt_heightFnCont (N := r + r) hζ hcos hden_ne
    (by rw [hdiff0]; exact ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩)
  have hD_A : Real.sin (phaseA (r + r) ζ μ₀) ^ 2 +
      Real.tanh ζ ^ 2 * Real.cos (phaseA (r + r) ζ μ₀) ^ 2 = 1 := by
    rw [hsinA, hcosA, neg_one_zpow_sq_real]; ring
  have hd_c : HasDerivAt (heightFnCont (r + r) ζ)
      (phaseADeriv (r + r) ζ μ₀ / Real.pi *
        (2 - Real.tanh ζ * phaseADeriv (r + r) ζ μ₀)) μ₀ := by
    refine hd_cont.congr_deriv ?_
    rw [hmu2, hD_A, hdiff0, Real.sin_zero, Real.cos_zero]
    have htz := (tanh_mem_Ioo hζ).1.ne'
    field_simp [htz, Real.pi_ne_zero]; ring
  have hev_eq : heightFn (r + r) ζ =ᶠ[𝓝 μ₀] heightFnCont (r + r) ζ := by
    have hcont_diff := (hasDerivAt_diffP (N := r + r) hζ hcos hden_ne).continuousAt
    have hne_0 : (0 : ℝ) ≠ -Real.pi / 2 := by linarith [Real.pi_pos]
    filter_upwards [hcont_diff.eventually_ne (by rw [hdiff0]; exact hne_0)] with x hx
    exact (heightFnCont_eq_heightFn_of_ne hx).symm
  exact ⟨hd_c, hd_c.congr_of_eventuallyEq hev_eq⟩

/-- Whenever $2 + 4m < N$ and $N \ge 2$, $\tan^2((1 + 2m)\pi / (2N)) < 1 \le N - 1$. -/
lemma collapse_tan_sq_lt_of_quarter_lt {N m : ℕ} (hN : 2 ≤ N) (hm : 2 + 4 * m < N) :
    Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1 := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have h24 : (2 + 4 * (m : ℝ)) < N := by exact_mod_cast hm
  have hθ_pos : 0 < (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hθ_lt : (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ)) < Real.pi / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have htan_pos := tan_pos_Ioo hθ_pos (by linarith [Real.pi_pos])
  have htan_lt :
      Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) < Real.tan (Real.pi / 4) :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt
  rw [Real.tan_pi_div_four] at htan_lt
  have hsq : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < 1 := by nlinarith
  linarith

/-- Positivity of the height function derivative at `diagAnchor N ζ J₁` is equivalent to the
Section 2 collapse threshold inequality $\tanh^2(\zeta/2) < \mathrm{collapseThreshold}(N, m)$. -/
theorem diagAnchor_deriv_pos_iff_lt_collapseThreshold {N m : ℕ} (hN : 2 ≤ N)
    (hmN : 1 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    let J₁ : ℝ := ((N : ℝ) - 1 - 2 * (m : ℝ)) / 2
    let μ₀ : ℝ := diagAnchor N ζ J₁
    0 < phaseADeriv N ζ μ₀ / Real.pi * (2 - Real.tanh ζ * phaseADeriv N ζ μ₀) ↔
      Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m := by
  intro J₁ μ₀
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := by positivity
  have hmN_r : (1 + 2 * (m : ℝ)) < N := by exact_mod_cast hmN
  set t : ℝ := Real.tanh (ζ / 2)
  set θ : ℝ := (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))
  have ht := tanh_half_mem_Ioo hζ
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have htanθ_pos : 0 < Real.tan θ := tan_pos_Ioo (by positivity) hθ_lt
  have hangle : Real.pi * J₁ / N = Real.pi / 2 - θ := by
    dsimp [J₁, θ]; field_simp [hNreal.ne']; ring
  have htanμ₀ : Real.tan μ₀ = t / Real.tan θ := by
    dsimp [μ₀]; rw [diagAnchor_def, Real.tan_arctan, hangle, Real.tan_pi_div_two_sub]; ring
  set u : ℝ := Real.tan θ ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos htanθ_pos
  have hu1 : u + 1 ≠ 0 := by positivity
  have hA'_eq : phaseADeriv N ζ μ₀ = (N : ℝ) * (u + t ^ 2) / (t * (u + 1)) := by
    rw [phaseADeriv_def, htanμ₀]
    change (N : ℝ) * (t * (1 + (t / Real.tan θ) ^ 2) / (t ^ 2 + (t / Real.tan θ) ^ 2)) = _
    have hden_ne : t ^ 2 + (t / Real.tan θ) ^ 2 ≠ 0 := by positivity
    rw [div_pow, show Real.tan θ ^ 2 = u from rfl]
    field_simp [ht_ne, hu_pos.ne', hu1, hden_ne]
  have htwo_sub : 2 - Real.tanh ζ * phaseADeriv N ζ μ₀ =
      2 * ((1 - ((N : ℝ) - 1) * u) - ((N : ℝ) - 1 - u) * t ^ 2) / ((1 + t ^ 2) * (u + 1)) := by
    rw [tanh_eq_two_tanh_half ζ]
    change 2 - (2 * t / (1 + t ^ 2)) * phaseADeriv N ζ μ₀ = _
    rw [hA'_eq]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [ht_ne, h1t, hu1]; ring
  have hlead_pos : 0 < phaseADeriv N ζ μ₀ / Real.pi :=
    div_pos (phaseADeriv_pos hNpos hζ μ₀) Real.pi_pos
  have hden_pos : 0 < (1 + t ^ 2) * (u + 1) := by positivity
  have hsub_u : 0 < (N : ℝ) - 1 - u := sub_pos.mpr htan_lt
  rw [mul_pos_iff_of_pos_left hlead_pos, htwo_sub, div_pos_iff_of_pos_right hden_pos,
    mul_pos_iff_of_pos_left two_pos, collapseThreshold_def]
  change 0 < (1 - ((N : ℝ) - 1) * u) - ((N : ℝ) - 1 - u) * t ^ 2 ↔
    t ^ 2 < (1 - ((N : ℝ) - 1) * u) / ((N : ℝ) - 1 - u)
  rw [lt_div_iff₀ hsub_u]
  constructor <;> intro h <;> linarith

private lemma exists_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {d a μ₀ : ℝ}
    (ha : a < μ₀) (hd : HasDerivAt f d μ₀) (hd_pos : 0 < d) :
    ∃ x ∈ Set.Ioo a μ₀, f x < f μ₀ := by
  have hslope : ∀ᶠ x in 𝓝[≠] μ₀, 0 < slope f μ₀ x :=
    (hasDerivAt_iff_tendsto_slope.mp hd) (Ioi_mem_nhds hd_pos)
  have hev : ∀ᶠ x in 𝓝[<] μ₀, x ∈ Set.Ioo a μ₀ ∧ f x < f μ₀ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha), self_mem_nhdsWithin,
      Filter.Eventually.filter_mono (nhdsWithin_mono μ₀ fun _ h ↦ ne_of_lt h) hslope]
      with x hx1 hx2 hsl
    rw [slope_def_field] at hsl
    have hx_sub : x - μ₀ < 0 := sub_neg.mpr hx2
    have hmul := mul_neg_of_pos_of_neg hsl hx_sub
    rw [div_mul_cancel₀ _ hx_sub.ne] at hmul
    exact ⟨⟨hx1, hx2⟩, by linarith⟩
  exact hev.exists

private lemma exists_gt_right_of_hasDerivAt_pos {f : ℝ → ℝ} {d μ₀ b : ℝ}
    (hb : μ₀ < b) (hd : HasDerivAt f d μ₀) (hd_pos : 0 < d) :
    ∃ y ∈ Set.Ioo μ₀ b, f μ₀ < f y := by
  have hslope : ∀ᶠ y in 𝓝[≠] μ₀, 0 < slope f μ₀ y :=
    (hasDerivAt_iff_tendsto_slope.mp hd) (Ioi_mem_nhds hd_pos)
  have hev : ∀ᶠ y in 𝓝[>] μ₀, y ∈ Set.Ioo μ₀ b ∧ f μ₀ < f y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb),
      Filter.Eventually.filter_mono (nhdsWithin_mono μ₀ fun _ h ↦ ne_of_gt h) hslope]
      with y hy1 hy2 hsl
    rw [slope_def_field] at hsl
    have hy_sub : 0 < y - μ₀ := sub_pos.mpr hy1
    have hmul := mul_pos hsl hy_sub
    rw [div_mul_cancel₀ _ hy_sub.ne'] at hmul
    exact ⟨⟨hy1, hy2⟩, by linarith⟩
  exact hev.exists

private lemma diag_branch_setup {r m : ℕ} (hN : 4 ≤ r + r) (hmN : 2 + 2 * m < r + r) {ζ : ℝ}
    (hζ : 0 < ζ) :
    let m' : ℤ := (r : ℤ) - 1 - (m : ℤ)
    let J₁ : ℝ := (((r + r : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) / 2
    let b : ℝ := if m = 0 then Real.pi / 2 else singularK (r + r) ζ (J₁ + 1)
    0 ≤ m' ∧ 1 ≤ m' ∧ (m' : ℝ) + 1 / 2 = J₁ ∧
      (m' : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 ∧
      IsValidBQN (r + r) J₁ ∧ 3 / 2 ≤ J₁ ∧ J₁ ≤ (((r + r : ℕ) : ℝ) - 1) / 2 ∧
      diagAnchor (r + r) ζ J₁ ∈ Set.Ioo (singularK (r + r) ζ J₁) b ∧
      (if (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m' : ℝ) + 3 / 2) else Real.pi / 2) = b := by
  intro m' J₁ b
  have hN2 : 2 ≤ r + r := by omega
  have hm'1 : 1 ≤ m' := by dsimp [m']; omega
  have hm'0 : 0 ≤ m' := by omega
  have hJ_eq : (m' : ℝ) + 1 / 2 = J₁ := by dsimp [m', J₁]; push_cast; ring
  have hm'N : (m' : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by
    dsimp [m']; push_cast; linarith
  have hvalid : IsValidBQN (r + r) J₁ := (isValidBQN_even_iff ⟨r, rfl⟩ J₁).mpr ⟨m', hJ_eq.symm⟩
  have hJ_ge : 3 / 2 ≤ J₁ := by
    have : 2 + 2 * (m : ℝ) + 2 ≤ ((r + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 + 2 * m + 2 ≤ r + r)
    dsimp [J₁]; linarith
  have hJ_le : J₁ ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by rw [← hJ_eq]; exact hm'N
  obtain ⟨hμ₀_br, _, _, _, _, _⟩ := diagAnchor_branch_props hN2 ⟨r, rfl⟩ hζ hm'0 hm'N
  rw [hJ_eq] at hμ₀_br
  have hb_eq : (if (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
      then singularK (r + r) ζ ((m' : ℝ) + 3 / 2) else Real.pi / 2) = b := by
    rw [show (m' : ℝ) + 3 / 2 = J₁ + 1 by rw [← hJ_eq]; ring]
    by_cases hm0 : m = 0
    · have hnot : ¬ ((m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2) := by
        dsimp [m']; rw [hm0]; push_cast; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hm0 h).symm
    · have hm1_r : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
      have hlt : (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2 := by dsimp [m']; push_cast; linarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm0).symm
  rw [hb_eq] at hμ₀_br
  exact ⟨hm'0, hm'1, hJ_eq, hm'N, hvalid, hJ_ge, hJ_le, hμ₀_br, hb_eq⟩

/-- Below the collapse threshold (including $m = 0$ for extra two-string emergence), the branch
for $J_1 = (N - 1 - 2m)/2$ admits three distinct roots $\tilde\lambda_1 < \mu_0 < \tilde\lambda_2$
of `heightFnCont N ζ μ₁ = J₁`. -/
theorem exists_three_diagonal_roots_of_lt_collapseThreshold {N m : ℕ} (hN : 4 ≤ N)
    (hNeven : Even N) (hmN : 2 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ)
    (hcol : Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    let J₁ : ℝ := ((N : ℝ) - 1 - 2 * (m : ℝ)) / 2
    let μ₀ : ℝ := diagAnchor N ζ J₁
    let b : ℝ := if m = 0 then Real.pi / 2 else singularK N ζ (J₁ + 1)
    ∃ l₁ l₂ : ℝ, l₁ ∈ Set.Ioo (singularK N ζ J₁) μ₀ ∧ l₂ ∈ Set.Ioo μ₀ b ∧
      μ₀ ∈ Set.Ioo (singularK N ζ J₁) b ∧
      heightFnCont N ζ l₁ = J₁ ∧ heightFnCont N ζ μ₀ = J₁ ∧ heightFnCont N ζ l₂ = J₁ := by
  intro J₁ μ₀ b
  rcases hNeven with ⟨r, rfl⟩
  have hN2 : 2 ≤ r + r := by omega
  have hNpos : 0 < r + r := by omega
  have hN4_r : (4 : ℝ) ≤ ((r + r : ℕ) : ℝ) := by exact_mod_cast hN
  set m' : ℤ := (r : ℤ) - 1 - (m : ℤ)
  obtain ⟨hm'0, hm'1, hJ_eq, hm'N, hvalid, hJ_ge, hJ_le, hμ₀_br, hb_eq⟩ :=
    diag_branch_setup hN hmN hζ
  set a : ℝ := singularK (r + r) ζ J₁
  have hab : a < b := lt_trans hμ₀_br.1 hμ₀_br.2
  have hcont : ContinuousOn (heightFnCont (r + r) ζ) (Set.Ioo a b) := by
    have h := continuousOn_heightFnCont_Ioo hN2 ⟨r, rfl⟩ hζ hm'0 hm'N
    rwa [hJ_eq, hb_eq] at h
  have hdiag := heightFn_diagAnchor hN2 ⟨r, rfl⟩ hζ hvalid (by linarith) hJ_le
  have hμ₀_val : heightFnCont (r + r) ζ μ₀ = J₁ := by
    rw [heightFnCont_eq_heightFn_of_ne (by rw [hdiag.1]; linarith [Real.pi_pos])]
    exact hdiag.2.1
  obtain ⟨hd, _⟩ := hasDerivAt_heightFn_diagAnchor hN ⟨r, rfl⟩ (by omega : 1 + 2 * m < r + r) hζ
  have hd_pos : 0 < phaseADeriv (r + r) ζ μ₀ / Real.pi *
      (2 - Real.tanh ζ * phaseADeriv (r + r) ζ μ₀) :=
    (diagAnchor_deriv_pos_iff_lt_collapseThreshold hN2 (by omega : 1 + 2 * m < r + r) hζ
      htan_lt).mpr hcol
  obtain ⟨x₁, hx1_in, hfx1⟩ := exists_lt_left_of_hasDerivAt_pos hμ₀_br.1 hd hd_pos
  obtain ⟨y₀, hy0_in, hfy0⟩ := exists_gt_right_of_hasDerivAt_pos hμ₀_br.2 hd hd_pos
  rw [hμ₀_val] at hfx1 hfy0
  have hends : (∃ La, Tendsto (heightFnCont (r + r) ζ) (𝓝[>] a) (𝓝 La) ∧ J₁ < La) ∧
      (∃ Lb, Tendsto (heightFnCont (r + r) ζ) (𝓝[<] b) (𝓝 Lb) ∧ Lb < J₁) := by
    obtain ⟨ht_a, hgt_a, _⟩ := tendsto_heightFn_singularK_right hN2 hζ hm'1 hm'N
    rw [hJ_eq] at ht_a hgt_a
    by_cases hm0 : m = 0
    · have hJtop : J₁ = (((r + r : ℕ) : ℝ) - 1) / 2 := by dsimp [J₁]; rw [hm0]; ring
      have hb_pi : b = Real.pi / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hm0 h
      have htop_eq : ∀ μ ∈ Set.Ioo a b, heightFn (r + r) ζ μ = heightFnCont (r + r) ζ μ :=
        fun μ hμ ↦ (heightFnCont_eq_heightFn_of_ne (diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ
          ⟨by rw [← hJtop]; exact hμ.1, by rw [← hb_pi]; exact hμ.2⟩).ne').symm
      have h0 := tendsto_heightFn_pi_div_two_left hNpos ⟨r, rfl⟩ hζ
      rw [← hb_pi] at h0
      refine ⟨⟨_, ht_a.congr' ?_, by linarith⟩, ⟨1 / 2, h0.congr' ?_, by linarith⟩⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with μ h1 h2
        exact htop_eq μ ⟨h1, h2⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with μ h1 h2
        exact htop_eq μ ⟨h1, h2⟩
    · have hb_K : b = singularK (r + r) ζ (J₁ + 1) := ite_eq_right_iff.mpr fun h ↦ absurd h hm0
      have hm1_r : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
      have hlt : (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2 := by dsimp [m']; push_cast; linarith
      have hm1N : ((m' + 1 : ℤ) : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by
        dsimp [m']; push_cast; linarith
      have hJ_plus : (m' : ℝ) + 3 / 2 = J₁ + 1 := by dsimp [m', J₁]; push_cast; ring
      have hJ_plus' : ((m' + 1 : ℤ) : ℝ) + 1 / 2 = J₁ + 1 := by dsimp [m', J₁]; push_cast; ring
      have hstar := singularK_lt_lambdaStar_lt_singularK hN2 ⟨r, rfl⟩ hζ hm'0 hlt
      rw [hJ_eq, hJ_plus] at hstar
      obtain ⟨ht_b, _, hlt_b⟩ :=
        tendsto_heightFn_singularK_left hN2 hζ (by omega : 1 ≤ m' + 1) hm1N
      rw [hJ_plus', ← hb_K] at ht_b hlt_b
      refine ⟨⟨_, ht_a.congr' ?_, by linarith⟩,
          ⟨_, ht_b.congr' ?_, by dsimp [J₁] at hJ_ge ⊢; linarith⟩⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hstar.1)]
          with μ h1 h2
        exact (heightFnCont_eq_heightFn_of_ne (diffP_gt_neg_pi_div_two_of_mem hN2 ⟨r, rfl⟩ hζ hm'0
          hlt ⟨by rwa [hJ_eq], by rwa [hJ_eq]⟩).ne').symm
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hb_K ▸ hstar.2)), self_mem_nhdsWithin]
          with μ h1 h2
        exact (heightFnCont_eq_heightFn_of_ne (diffP_lt_neg_pi_div_two_of_mem hN2 ⟨r, rfl⟩ hζ hm'0
          hlt ⟨by rwa [hJ_eq], by rwa [hJ_plus, ← hb_K]⟩).ne).symm
  rcases hends with ⟨⟨La, htLa, hJLa⟩, ⟨Lb, htLb, hLbJ⟩⟩
  have hx1_cont : Tendsto (heightFnCont (r + r) ζ) (𝓝[<] x₁)
      (𝓝 (heightFnCont (r + r) ζ x₁)) :=
    (hcont.continuousAt (Ioo_mem_nhds hx1_in.1
      (lt_trans hx1_in.2 hμ₀_br.2))).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨l₁, hl₁_in, hl₁_eq⟩ := exists_root_Ioo_of_tendsto (J := J₁) hx1_in.1
    (hcont.mono fun z hz ↦ ⟨hz.1, lt_trans hz.2 (lt_trans hx1_in.2 hμ₀_br.2)⟩)
    htLa hx1_cont hJLa hfx1
  have hy0_cont : Tendsto (heightFnCont (r + r) ζ) (𝓝[>] y₀)
      (𝓝 (heightFnCont (r + r) ζ y₀)) :=
    (hcont.continuousAt (Ioo_mem_nhds (lt_trans hμ₀_br.1 hy0_in.1)
      hy0_in.2)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨l₂, hl₂_in, hl₂_eq⟩ := exists_root_Ioo_of_tendsto (J := J₁) hy0_in.2
    (hcont.mono fun z hz ↦ ⟨lt_trans (lt_trans hμ₀_br.1 hy0_in.1) hz.1, hz.2⟩)
    hy0_cont htLb hfy0 hLbJ
  exact ⟨l₁, l₂, ⟨hl₁_in.1, lt_trans hl₁_in.2 hx1_in.2⟩,
    ⟨lt_trans hy0_in.1 hl₂_in.1, hl₂_in.2⟩, hμ₀_br, hl₁_eq, hμ₀_val, hl₂_eq⟩

/-- Below the collapse threshold, the left root $\tilde\lambda_1 < \mu_0$ yields a nontrivial
diagonal BAE solution $(\tilde\lambda_1, \mu_2(\tilde\lambda_1))$ with
$\tilde\lambda_1 < \mu_2(\tilde\lambda_1)$, $\cos(\tilde\lambda_1 - \mu_2) \ne 0$,
`SatisfiesLogBAE N ζ J₁ J₁ l₁ (mu2 N ζ l₁)`, and `SatisfiesMultBAE N ζ l₁ (mu2 N ζ l₁)`. -/
theorem exists_nontrivial_diagonal_BAE_of_lt_collapseThreshold {N m : ℕ} (hN : 4 ≤ N)
    (hNeven : Even N) (hmN : 2 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ)
    (hcol : Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    let J₁ : ℝ := ((N : ℝ) - 1 - 2 * (m : ℝ)) / 2
    ∃ l₁ ∈ Set.Ioo (singularK N ζ J₁) (diagAnchor N ζ J₁),
      l₁ < mu2 N ζ l₁ ∧ Real.cos (l₁ - mu2 N ζ l₁) ≠ 0 ∧
      SatisfiesLogBAE N ζ J₁ J₁ l₁ (mu2 N ζ l₁) ∧
      SatisfiesMultBAE N ζ (l₁ : ℂ) (mu2 N ζ l₁ : ℂ) := by
  intro J₁
  obtain ⟨l₁, _, hl₁_in, _, _, hl₁_eq, _, _⟩ :=
    exists_three_diagonal_roots_of_lt_collapseThreshold hN hNeven hmN hζ hcol htan_lt
  rcases hNeven with ⟨r, rfl⟩
  have hN2 : 2 ≤ r + r := by omega
  have hNpos : 0 < r + r := by omega
  set m' : ℤ := (r : ℤ) - 1 - (m : ℤ)
  obtain ⟨hm'0, _, hJ_eq, hm'N, hvalid, hJ_ge, hJ_le, hμ₀_br, hb_eq⟩ :=
    diag_branch_setup hN hmN hζ
  have hl₁_br : l₁ ∈ Set.Ioo (singularK (r + r) ζ ((m' : ℝ) + 1 / 2))
      (if (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m' : ℝ) + 3 / 2) else Real.pi / 2) := by
    rw [hJ_eq, hb_eq]
    exact ⟨hl₁_in.1, lt_trans hl₁_in.2 hμ₀_br.2⟩
  have hμ₀_br' : diagAnchor (r + r) ζ J₁ ∈ Set.Ioo (singularK (r + r) ζ ((m' : ℝ) + 1 / 2))
      (if (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m' : ℝ) + 3 / 2) else Real.pi / 2) := by
    rwa [hJ_eq, hb_eq]
  have hsub := singularK_interval_Ioo_subset hN2 ⟨r, rfl⟩ hζ hm'0 hm'N
  have hden : ∀ μ ∈ Set.Ioo (singularK (r + r) ζ ((m' : ℝ) + 1 / 2))
      (if (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m' : ℝ) + 3 / 2) else Real.pi / 2),
      mu2TanDen (r + r) ζ μ ≠ 0 :=
    fun μ hμ ↦ (mu2TanDen_ne_zero_on_Ioo hN2 ⟨r, rfl⟩ hζ hm'0 hm'N hμ).2
  have hdiff_gt : diffP (r + r) ζ (diagAnchor (r + r) ζ J₁) < diffP (r + r) ζ l₁ :=
    strictAntiOn_diffP hNpos hζ hsub hden hl₁_br hμ₀_br' hl₁_in.2
  have hdiff0 := (heightFn_diagAnchor hN2 ⟨r, rfl⟩ hζ hvalid (by linarith) hJ_le).1
  have hP_pos : 0 < diffP (r + r) ζ l₁ := by linarith
  have hne : diffP (r + r) ζ l₁ ≠ -Real.pi / 2 := by linarith [Real.pi_pos]
  have hfn_eq : heightFn (r + r) ζ l₁ = J₁ := (heightFnCont_eq_heightFn_of_ne hne) ▸ hl₁_eq
  obtain ⟨_, hcd, hbae⟩ := satisfiesLogBAE_of_heightFn_eq hN2 ⟨r, rfl⟩ hζ hm'0 hm'N
    hl₁_br hne hfn_eq
  rw [hJ_eq] at hbae
  have hmult := satisfiesMultBAE_of_heightFnCont_eq hN2 ⟨r, rfl⟩ hζ hm'0 hm'N
    hl₁_br hvalid hl₁_eq
  exact ⟨l₁, hl₁_in, by rw [diffP_def] at hP_pos; linarith, hcd, hbae, hmult⟩

/-- Explicit counterexample refuting the global monotonicity claim for $h(\zeta, \mu_1)$ on the
top interval $(K^{3/2}, \pi/2)$ (`arxiv_ver1.tex:626`, `arxiv_ver1.tex:1978`) at
$N = 4, \zeta = 1/5$: `diagAnchor 4 (1/5) (3/2)` has strictly positive derivative, yielding
`a < b` in $(K^{3/2}, \pi/2)$ with `heightFn 4 (1/5) a < heightFn 4 (1/5) b`. -/
theorem erratum_heightFn_not_antitone :
    ¬ AntitoneOn (heightFn 4 (1 / 5)) (Set.Ioo (singularK 4 (1 / 5) (3 / 2)) (Real.pi / 2)) ∧
      ∃ a ∈ Set.Ioo (singularK 4 (1 / 5) (3 / 2)) (Real.pi / 2),
        ∃ b ∈ Set.Ioo (singularK 4 (1 / 5) (3 / 2)) (Real.pi / 2),
          a < b ∧ heightFn 4 (1 / 5) a < heightFn 4 (1 / 5) b := by
  have hζ : (0 : ℝ) < 1 / 5 := by norm_num
  set μ₀ : ℝ := diagAnchor 4 (1 / 5) (3 / 2)
  have hμ₀_br : μ₀ ∈ Set.Ioo (singularK 4 (1 / 5) (3 / 2)) (Real.pi / 2) := by
    have h := (diagAnchor_branch_props (N := 4) (by norm_num) ⟨2, rfl⟩ hζ (m := 1) zero_le_one
      (by norm_num)).1
    norm_num at h; exact h
  have htan_sq_lt :
      Real.tan ((1 + 2 * ((0 : ℕ) : ℝ)) * Real.pi / (2 * ((4 : ℕ) : ℝ))) ^ 2 <
        ((4 : ℕ) : ℝ) - 1 := by
    simpa using extraTwoString_tan_sq_lt (N := 4) (by norm_num)
  have hcol : Real.tanh ((1 / 5 : ℝ) / 2) ^ 2 < collapseThreshold 4 0 := by
    set t : ℝ := Real.tan (Real.pi / 8)
    have ht_pos : 0 < t := tan_pos_Ioo (by positivity) (by linarith [Real.pi_pos])
    have hc8 : Real.cos (Real.pi / 8) ≠ 0 :=
      (cos_pos_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    have hsin_cos : Real.sin (2 * (Real.pi / 8)) = Real.cos (2 * (Real.pi / 8)) := by
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
    rw [Real.sin_two_mul, Real.cos_two_mul] at hsin_cos
    have hquad : t ^ 2 + 2 * t = 1 := by
      dsimp [t]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hc8]; linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    have hu_lt : t ^ 2 < 1 / 4 := by
      have ht_lt : t < 1 / 2 := by by_contra hge; push Not at hge; nlinarith
      nlinarith
    have hthr : (1 / 12 : ℝ) < collapseThreshold 4 0 := by
      rw [collapseThreshold_def]; norm_num
      rw [show Real.tan (Real.pi / 8) = t from rfl, lt_div_iff₀ (by linarith)]; linarith
    have hexp_pos : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      rw [show (1 / 5 : ℝ) = -(-1 / 5) by ring, Real.exp_neg, ← one_div,
        div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have htanh_le : Real.tanh ((1 / 5 : ℝ) / 2) ≤ 1 / 9 := by
      have hp : Real.exp (1 / 10 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : Real.exp (1 / 10 : ℝ) ^ 2 = Real.exp (1 / 5) := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
        Real.cosh_eq, show Real.exp (-(1 / 10 : ℝ)) = (Real.exp (1 / 10))⁻¹ from Real.exp_neg _,
        show ((Real.exp (1 / 10) - (Real.exp (1 / 10))⁻¹) / 2) /
          ((Real.exp (1 / 10) + (Real.exp (1 / 10))⁻¹) / 2) =
          (Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1) by field_simp [hp]; rw [h2]; ring,
        div_le_iff₀ (by positivity)]
      linarith
    have htanh_pos : 0 < Real.tanh ((1 / 5 : ℝ) / 2) := (tanh_half_mem_Ioo hζ).1
    nlinarith
  have hd := (hasDerivAt_heightFn_diagAnchor (N := 4) (m := 0) (by norm_num) ⟨2, rfl⟩
    (by norm_num) hζ).2
  have hd_pos : 0 < phaseADeriv 4 (1 / 5) μ₀ / Real.pi *
      (2 - Real.tanh (1 / 5) * phaseADeriv 4 (1 / 5) μ₀) := by
    have hiff := diagAnchor_deriv_pos_iff_lt_collapseThreshold (N := 4) (m := 0) (by norm_num)
      (by norm_num) hζ htan_sq_lt
    norm_num at hiff hcol ⊢
    exact hiff.mpr hcol
  norm_num at hd hd_pos
  obtain ⟨b, hb_mem, hfn_lt⟩ := exists_gt_right_of_hasDerivAt_pos hμ₀_br.2 hd hd_pos
  have hb_in : b ∈ Set.Ioo (singularK 4 (1 / 5) (3 / 2)) (Real.pi / 2) :=
    ⟨lt_trans hμ₀_br.1 hb_mem.1, hb_mem.2⟩
  exact ⟨fun hanti ↦ absurd (hanti hμ₀_br hb_in hb_mem.1.le) (not_le.mpr hfn_lt),
    ⟨μ₀, hμ₀_br, b, hb_in, hb_mem.1, hfn_lt⟩⟩

/-- Joint non-vacuity witness on $N = 4, \zeta = 1$ inhabiting `QubitSpace 4`, a nonzero state
$\psi \in \mathrm{downSpinSector}\ 4\ 2$ preserved by `xxzHamiltonian 4 (Real.cosh 1)`, valid
Bethe quantum numbers $-1/2$ and $1/2$, and an interior real solution `(l₁, l₂)` of
`SatisfiesMultBAE` via `heightFnCont 4 1`. -/
theorem nonvacuity_xxz_sector_and_logBAE :
    ∃ ψ : QuantumInformation.QubitSpace 4, ψ ≠ 0 ∧
      ψ ∈ downSpinSector 4 2 ∧
      xxzHamiltonian 4 (Real.cosh 1) ψ ∈ downSpinSector 4 2 ∧
      IsValidBQN 4 (-1 / 2) ∧ IsValidBQN 4 (1 / 2) ∧
      ∃ l₁ l₂ : ℝ, l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ l₁ ≠ l₂ ∧
        heightFnCont 4 1 l₁ = -1 / 2 ∧ l₂ = mu2 4 1 l₁ ∧
        SatisfiesMultBAE 4 1 (l₁ : ℂ) (l₂ : ℂ) := by
  let x : Fin 4 → Bool := fun i ↦ decide (i.val < 2)
  have hx : downSpinCount x = 2 := by rw [downSpinCount_def]; decide
  let ψ : QuantumInformation.QubitSpace 4 := QuantumInformation.ket x
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    simpa [ψ] using congr_arg (fun v : QuantumInformation.QubitSpace 4 ↦ v.ofLp x) h0
  have hψ_mem : ψ ∈ downSpinSector 4 2 := by
    rw [mem_downSpinSector_iff]; intro y hy
    rw [show ψ = QuantumInformation.ket x from rfl, QuantumInformation.ket_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx) hy
  have hJ1 : IsValidBQN 4 (-1 / 2) := (isValidBQN_even_iff ⟨2, rfl⟩ _).mpr ⟨-1, by norm_num⟩
  have hJ2 : IsValidBQN 4 (1 / 2) := (isValidBQN_even_iff ⟨2, rfl⟩ _).mpr ⟨0, by norm_num⟩
  obtain ⟨l₁, hl₁_in, hl₁_eq, hl₁_log, hl₁_mult⟩ :=
    exists_heightFnCont_root_of_pos (N := 4) (by norm_num) ⟨2, rfl⟩ (ζ := 1) one_pos
      (m := 0) le_rfl (by norm_num) hJ1 (by norm_num) (Or.inl (by norm_num))
  have hl₁_br : l₁ ∈ Set.Ioo (singularK 4 1 ((0 : ℤ) + 1 / 2))
      (if ((0 : ℤ) : ℝ) + 1 < (4 : ℝ) / 2
        then singularK 4 1 ((0 : ℤ) + 3 / 2) else Real.pi / 2) := by
    rw [ite_eq_left_iff.mpr (by norm_num)]; norm_num at hl₁_in ⊢; exact hl₁_in
  have hl₁_pos := branch_mem_Ioo_pos (N := 4) (by norm_num) ⟨2, rfl⟩ (ζ := 1) one_pos
    (m := 0) le_rfl (by norm_num) hl₁_br
  have hne_l : l₁ ≠ mu2 4 1 l₁ := by
    by_cases hP : diffP 4 1 l₁ = -Real.pi / 2
    · intro heq; have hP' : mu2 4 1 l₁ - l₁ = -Real.pi / 2 := by rw [← diffP_def]; exact hP
      linarith [Real.pi_pos]
    · exact ne_of_satisfiesLogBAE_of_ne (by norm_num) (by norm_num) (hl₁_log hP)
  exact ⟨ψ, hψ_ne, hψ_mem, xxzHamiltonian_mem_downSpinSector (by norm_num) (Real.cosh 1) hψ_mem,
    hJ1, hJ2, l₁, mu2 4 1 l₁, ⟨by linarith [Real.pi_pos, hl₁_pos.1], hl₁_pos.2⟩,
    mu2_mem_Ioo 4 1 l₁, hne_l, hl₁_eq, rfl, hl₁_mult⟩

end Papers.arxiv_2409_05362
