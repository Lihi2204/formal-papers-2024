module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.SignVariation
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Basic

/-!
# Extremal Sign Variations $\sigma_m, \sigma_M$ and Nonzero Sign Completions

This module formalizes the lower and upper sign-variation functionals $\sigma_m$ and $\sigma_M$
from Section 3 of Gao–Zhou (`main.tex` L392–400):

1. **Lower and upper sign-variation functionals**:
   `sigmaMin` ($\sigma_m$) and `sigmaMax` ($\sigma_M$), local attainment on arbitrary small balls
   `exists_ball_sigmaMin_sigmaMax`, oddness and bounds `1 ≤ sigmaMin x ≤ sigmaMax x ≤ tildeN n`,
   lower/upper semicontinuity `sigmaMin_le_sigmaMin_of_mem_ball`, and symmetries under negation,
   nonzero scaling, and `reversePerm`.
2. **Nonzero sign completions and `lambdaSet` equivalence**:
   `nonzeroIndices`, `PreservesNonzeroSigns`, `sigmaMin_eq_sInf_preservesNonzeroSigns`,
   `sigmaMax_eq_sSup_preservesNonzeroSigns`, and the exact equality characterization
   `mem_lambdaSet_iff_sigmaMin_eq_sigmaMax`.

## Main declarations

- `Papers.arxiv_2401_08137.sigmaMin`, `Papers.arxiv_2401_08137.sigmaMax`,
  `Papers.arxiv_2401_08137.sigmaMin_le_sigmaMax`,
  `Papers.arxiv_2401_08137.sigmaMin_le_sigmaMin_of_mem_ball`.
- `Papers.arxiv_2401_08137.PreservesNonzeroSigns`,
  `Papers.arxiv_2401_08137.sigmaMin_eq_sInf_preservesNonzeroSigns`,
  `Papers.arxiv_2401_08137.sigmaMax_eq_sSup_preservesNonzeroSigns`,
  `Papers.arxiv_2401_08137.mem_lambdaSet_iff_sigmaMin_eq_sigmaMax`.

## Source correspondence

Corresponds to `main.tex` (Section 3, Definition 3.2, L392–400):
`sigmaMin`, `sigmaMax`, and `mem_lambdaSet_iff_sigmaMin_eq_sigmaMax`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section SigmaExtrema

variable {n : ℕ} [NeZero n]

private lemma nonempty_lambdaSet_ball (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    (Metric.ball x r ∩ lambdaSet).Nonempty := by
  obtain ⟨y, hy_ball, hy_lam⟩ := Metric.dense_iff.mp dense_lambdaSet x r hr
  exact ⟨y, hy_ball, hy_lam⟩

/-- Local minimum sign-variation value $\sigma_m(x)$: the supremum over `m : ℕ` of lower
bounds of `sigma` on small lambda neighborhoods `B_r(x) ∩ Λ`. -/
noncomputable def sigmaMin (x : Fin n → ℝ) : ℕ :=
  sSup {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, m ≤ sigma y}

/-- Defining equality for `sigmaMin`. -/
theorem sigmaMin_def (x : Fin n → ℝ) :
    sigmaMin x =
      sSup {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, m ≤ sigma y} := (rfl)

/-- Local maximum sign-variation value $\sigma_M(x)$: the infimum over `M : ℕ` of upper
bounds of `sigma` on small lambda neighborhoods `B_r(x) ∩ Λ`. -/
noncomputable def sigmaMax (x : Fin n → ℝ) : ℕ :=
  sInf {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, sigma y ≤ M}

/-- Defining equality for `sigmaMax`. -/
theorem sigmaMax_def (x : Fin n → ℝ) :
    sigmaMax x =
      sInf {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, sigma y ≤ M} := (rfl)

private lemma sigmaMin_set_bddAbove (x : Fin n → ℝ) :
    BddAbove {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, m ≤ sigma y} := by
  refine ⟨tildeN n, ?_⟩
  rintro m ⟨r, hr, hm⟩
  obtain ⟨y, hy⟩ := nonempty_lambdaSet_ball x hr
  exact (hm y hy).trans (sigma_le_tildeN_of_mem_lambdaSet hy.2)

private lemma sigmaMin_set_nonempty (x : Fin n → ℝ) :
    {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, m ≤ sigma y}.Nonempty :=
  ⟨0, 1, one_pos, fun _ _ ↦ Nat.zero_le _⟩

private lemma sigmaMax_set_nonempty (x : Fin n → ℝ) :
    {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, sigma y ≤ M}.Nonempty :=
  ⟨tildeN n, 1, one_pos, fun _ hy ↦ sigma_le_tildeN_of_mem_lambdaSet hy.2⟩

/-- There exists `r₀ > 0` such that `sigmaMin x ≤ sigma y ≤ sigmaMax x` on `B_{r₀}(x) ∩ Λ`,
and both extrema are attained on every ball `B_r(x) ∩ Λ` (`r > 0`). -/
theorem exists_ball_sigmaMin_sigmaMax (x : Fin n → ℝ) :
    ∃ r₀ > 0,
      (∀ y ∈ Metric.ball x r₀ ∩ lambdaSet, sigmaMin x ≤ sigma y ∧ sigma y ≤ sigmaMax x) ∧
      (∀ r > 0, (∃ y₁ ∈ Metric.ball x r ∩ lambdaSet, sigma y₁ = sigmaMin x) ∧
        (∃ y₂ ∈ Metric.ball x r ∩ lambdaSet, sigma y₂ = sigmaMax x)) := by
  have hmin_mem :
      sigmaMin x ∈ {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, m ≤ sigma y} :=
    Nat.sSup_mem (sigmaMin_set_nonempty x) (sigmaMin_set_bddAbove x)
  have hmax_mem :
      sigmaMax x ∈ {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSet, sigma y ≤ M} :=
    Nat.sInf_mem (sigmaMax_set_nonempty x)
  rcases hmin_mem with ⟨r₁, hr₁, hmin_bound⟩
  rcases hmax_mem with ⟨r₂, hr₂, hmax_bound⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_⟩
  · intro y ⟨hy_ball, hy_lam⟩
    refine ⟨hmin_bound y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_ball, hy_lam⟩,
      hmax_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_ball, hy_lam⟩⟩
  · intro r hr
    constructor
    · by_contra hno
      push Not at hno
      have hm_lt : sigmaMin x + 1 ∈
          {m : ℕ | ∃ r' : ℝ, 0 < r' ∧ ∀ y ∈ Metric.ball x r' ∩ lambdaSet, m ≤ sigma y} := by
        refine ⟨min r r₁, lt_min hr hr₁, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
        have hle := hmin_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_l⟩
        have hne := hno y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_l⟩
        omega
      have hle := le_csSup (sigmaMin_set_bddAbove x) hm_lt
      change sigmaMin x + 1 ≤ sigmaMin x at hle
      omega
    · by_contra hno
      push Not at hno
      have hpos_M : 0 < sigmaMax x := by
        obtain ⟨y, hy⟩ := nonempty_lambdaSet_ball x hr₂
        have h1 := one_le_sigma_of_mem_lambdaSet hy.2
        have h2 := hmax_bound y hy
        omega
      have hM_sub : sigmaMax x - 1 ∈
          {M : ℕ | ∃ r' : ℝ, 0 < r' ∧ ∀ y ∈ Metric.ball x r' ∩ lambdaSet, sigma y ≤ M} := by
        refine ⟨min r r₂, lt_min hr hr₂, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
        have hle := hmax_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_l⟩
        have hne := hno y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_l⟩
        omega
      have hle := Nat.sInf_le hM_sub
      change sigmaMax x ≤ sigmaMax x - 1 at hle
      omega

theorem sigmaMin_le_sigmaMax (x : Fin n → ℝ) : sigmaMin x ≤ sigmaMax x := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨y, hy⟩ := nonempty_lambdaSet_ball x hr₀
  exact (hbounds y hy).1.trans (hbounds y hy).2

theorem odd_sigmaMin (x : Fin n → ℝ) : Odd (sigmaMin x) := by
  obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨y, hy, heq⟩ := (hatt r₀ hr₀).1
  exact heq ▸ odd_sigma_of_mem_lambdaSet hy.2

theorem odd_sigmaMax (x : Fin n → ℝ) : Odd (sigmaMax x) := by
  obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨y, hy, heq⟩ := (hatt r₀ hr₀).2
  exact heq ▸ odd_sigma_of_mem_lambdaSet hy.2

theorem one_le_sigmaMin (x : Fin n → ℝ) : 1 ≤ sigmaMin x :=
  Nat.pos_of_ne_zero (odd_sigmaMin x).pos.ne'

theorem one_le_sigmaMax (x : Fin n → ℝ) : 1 ≤ sigmaMax x :=
  (one_le_sigmaMin x).trans (sigmaMin_le_sigmaMax x)

theorem sigmaMin_le_tildeN (x : Fin n → ℝ) : sigmaMin x ≤ tildeN n := by
  obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨y, hy, heq⟩ := (hatt r₀ hr₀).1
  exact heq ▸ sigma_le_tildeN_of_mem_lambdaSet hy.2

theorem sigmaMax_le_tildeN (x : Fin n → ℝ) : sigmaMax x ≤ tildeN n := by
  obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨y, hy, heq⟩ := (hatt r₀ hr₀).2
  exact heq ▸ sigma_le_tildeN_of_mem_lambdaSet hy.2

theorem sigmaMin_eq_sigma_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) :
    sigmaMin x = sigma x := by
  obtain ⟨U, hU_open, hxU, _, hU_const⟩ := locally_constant_sigma_on_lambdaSet hx
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  obtain ⟨y, hy, hy_eq⟩ := ((exists_ball_sigmaMin_sigmaMax x).choose_spec.2.2 r hr).1
  rw [← hy_eq, hU_const y (hr_sub hy.1)]

theorem sigmaMax_eq_sigma_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) :
    sigmaMax x = sigma x := by
  obtain ⟨U, hU_open, hxU, _, hU_const⟩ := locally_constant_sigma_on_lambdaSet hx
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  obtain ⟨y, hy, hy_eq⟩ := ((exists_ball_sigmaMin_sigmaMax x).choose_spec.2.2 r hr).2
  rw [← hy_eq, hU_const y (hr_sub hy.1)]

/-- Every `x` has an open ball `B_{r₀}(x)` on which `sigmaMin x ≤ sigmaMin y` and
`sigmaMax y ≤ sigmaMax x`. -/
theorem sigmaMin_le_sigmaMin_of_mem_ball (x : Fin n → ℝ) :
    ∃ r₀ > 0, ∀ y ∈ Metric.ball x r₀,
      sigmaMin x ≤ sigmaMin y ∧ sigmaMax y ≤ sigmaMax x := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMin_sigmaMax x
  refine ⟨r₀, hr₀, fun y hy ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  obtain ⟨r₁, hr₁, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax y
  obtain ⟨z₁, hz₁, hz₁_eq⟩ := (hatt (min δ r₁) (lt_min hδ hr₁)).1
  obtain ⟨z₂, hz₂, hz₂_eq⟩ := (hatt (min δ r₁) (lt_min hδ hr₁)).2
  have hz₁_x : z₁ ∈ Metric.ball x r₀ ∩ lambdaSet :=
    ⟨hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hz₁.1), hz₁.2⟩
  have hz₂_x : z₂ ∈ Metric.ball x r₀ ∩ lambdaSet :=
    ⟨hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hz₂.1), hz₂.2⟩
  exact ⟨hz₁_eq ▸ (hbounds z₁ hz₁_x).1, hz₂_eq ▸ (hbounds z₂ hz₂_x).2⟩

private lemma sigmaMin_max_congr_scale (e : (Fin n → ℝ) ≃ (Fin n → ℝ)) {a : ℝ} (ha : 0 < a)
    (hdist : ∀ u v, dist (e u) (e v) = a * dist u v)
    (hlam : ∀ y, e y ∈ lambdaSet ↔ y ∈ lambdaSet)
    (hsig : ∀ y, sigma (e y) = sigma y) (x : Fin n → ℝ) :
    sigmaMin (e x) = sigmaMin x ∧ sigmaMax (e x) = sigmaMax x := by
  have hrel : ∀ p : ℕ → Prop,
      (∃ r > 0, ∀ y ∈ Metric.ball (e x) r ∩ lambdaSet, p (sigma y)) ↔
      (∃ r > 0, ∀ y ∈ Metric.ball x r ∩ lambdaSet, p (sigma y)) := by
    intro p; constructor <;> rintro ⟨r, hr, hp⟩
    · refine ⟨r / a, div_pos hr ha, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
      have hy_b' : e y ∈ Metric.ball (e x) r := by
        rw [Metric.mem_ball, hdist]; exact (lt_div_iff₀' ha).mp (Metric.mem_ball.mp hy_b)
      simpa [hsig y] using hp (e y) ⟨hy_b', (hlam y).mpr hy_l⟩
    · refine ⟨a * r, mul_pos ha hr, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
      have hy_b' : e.symm y ∈ Metric.ball x r := by
        rw [Metric.mem_ball]
        have h1 : dist (e (e.symm y)) (e x) < a * r := by
          simpa [e.apply_symm_apply y] using Metric.mem_ball.mp hy_b
        rw [hdist] at h1; exact lt_of_mul_lt_mul_left h1 ha.le
      have hy_l' : e.symm y ∈ lambdaSet := (hlam _).mp (by simpa using hy_l)
      have hps := hp (e.symm y) ⟨hy_b', hy_l'⟩
      have heq : sigma (e.symm y) = sigma y := by
        rw [← hsig (e.symm y), e.apply_symm_apply]
      rwa [heq] at hps
  constructor
  · rw [sigmaMin_def, sigmaMin_def]; congr 1; ext m; exact hrel (fun k ↦ m ≤ k)
  · rw [sigmaMax_def, sigmaMax_def]; congr 1; ext M; exact hrel (fun k ↦ k ≤ M)

private lemma sigmaMin_max_neg (x : Fin n → ℝ) :
    sigmaMin (-x) = sigmaMin x ∧ sigmaMax (-x) = sigmaMax x :=
  sigmaMin_max_congr_scale (Equiv.neg (Fin n → ℝ)) one_pos
    (fun u v ↦ by simp [dist_neg_neg]) (fun y ↦ mem_lambdaSet_neg_iff) sigma_neg x

theorem sigmaMin_neg (x : Fin n → ℝ) : sigmaMin (-x) = sigmaMin x :=
  (sigmaMin_max_neg x).1

theorem sigmaMax_neg (x : Fin n → ℝ) : sigmaMax (-x) = sigmaMax x :=
  (sigmaMin_max_neg x).2

private lemma sigmaMin_max_smul {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    sigmaMin (c • x) = sigmaMin x ∧ sigmaMax (c • x) = sigmaMax x :=
  sigmaMin_max_congr_scale
    { toFun := fun y ↦ c • y, invFun := fun y ↦ c⁻¹ • y,
      left_inv := fun y ↦ inv_smul_smul₀ hc y, right_inv := fun y ↦ smul_inv_smul₀ hc y }
    (abs_pos.mpr hc)
    (fun u v ↦ by
      dsimp; simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs])
    (fun y ↦ mem_lambdaSet_smul_iff hc) (fun y ↦ sigma_smul hc y) x

theorem sigmaMin_smul {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) : sigmaMin (c • x) = sigmaMin x :=
  (sigmaMin_max_smul hc x).1

theorem sigmaMax_smul {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) : sigmaMax (c • x) = sigmaMax x :=
  (sigmaMin_max_smul hc x).2

private lemma sigmaMin_max_comp_reversePerm (x : Fin n → ℝ) :
    sigmaMin (x ∘ reversePerm n) = sigmaMin x ∧
    sigmaMax (x ∘ reversePerm n) = sigmaMax x := by
  have hdist : ∀ u v : Fin n → ℝ, dist (u ∘ reversePerm n) (v ∘ reversePerm n) = dist u v := by
    intro u v
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v _)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_)
    simpa using dist_le_pi_dist (u ∘ reversePerm n) (v ∘ reversePerm n) (reversePerm n i)
  exact sigmaMin_max_congr_scale
    { toFun := fun y ↦ y ∘ reversePerm n, invFun := fun y ↦ y ∘ reversePerm n,
      left_inv := fun y ↦ by ext i; simp, right_inv := fun y ↦ by ext i; simp }
    one_pos (fun u v ↦ by dsimp; simp [hdist]) (fun y ↦ mem_lambdaSet_comp_reversePerm_iff)
    sigma_comp_reversePerm x

theorem sigmaMin_comp_reversePerm (x : Fin n → ℝ) :
    sigmaMin (x ∘ reversePerm n) = sigmaMin x :=
  (sigmaMin_max_comp_reversePerm x).1

theorem sigmaMax_comp_reversePerm (x : Fin n → ℝ) :
    sigmaMax (x ∘ reversePerm n) = sigmaMax x :=
  (sigmaMin_max_comp_reversePerm x).2

end SigmaExtrema

section NonzeroSignCompletions

/-- The finite set of cyclic indices at which `x` is nonzero. -/
noncomputable def nonzeroIndices {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i ≠ 0

@[simp, grind =]
theorem mem_nonzeroIndices {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ nonzeroIndices x ↔ x i ≠ 0 := by
  simp [nonzeroIndices]

/-- A vector `y : Fin n → ℝ` preserves the nonzero signs of `x` if `0 < x j * y j` whenever
`x j ≠ 0`. -/
def PreservesNonzeroSigns {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j

/-- Defining equality for `PreservesNonzeroSigns`. -/
theorem preservesNonzeroSigns_def {n : ℕ} (x y : Fin n → ℝ) :
    PreservesNonzeroSigns x y = (∀ j : Fin n, x j ≠ 0 → 0 < x j * y j) := (rfl)

@[simp, grind =]
theorem preservesNonzeroSigns_iff {n : ℕ} {x y : Fin n → ℝ} :
    PreservesNonzeroSigns x y ↔ ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j := Iff.rfl

theorem PreservesNonzeroSigns.apply {n : ℕ} {x y : Fin n → ℝ}
    (h : PreservesNonzeroSigns x y) {j : Fin n} (hj : x j ≠ 0) : 0 < x j * y j :=
  h j hj

/-- Preserving nonzero signs is an open condition in `y`, realized by an explicit positive
radius `r > 0` around `x`. -/
theorem exists_ball_preservesNonzeroSigns {n : ℕ} (x : Fin n → ℝ) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, PreservesNonzeroSigns x y := by
  classical
  by_cases hne : (nonzeroIndices x).Nonempty
  · let r := (nonzeroIndices x).inf' hne fun j ↦ |x j|
    have hr : 0 < r :=
      (Finset.lt_inf'_iff hne).mpr fun j hj ↦ abs_pos.mpr (mem_nonzeroIndices.mp hj)
    refine ⟨r, hr, fun y hy j hj ↦ ?_⟩
    have hle : r ≤ |x j| := Finset.inf'_le (fun j ↦ |x j|) (mem_nonzeroIndices.mpr hj)
    have hdist : |y j - x j| < |x j| := lt_of_lt_of_le (by
      simpa [Real.dist_eq] using (dist_le_pi_dist y x j).trans_lt (Metric.mem_ball.mp hy)) hle
    have hcases := abs_lt.mp hdist
    rcases lt_or_gt_of_ne hj with hx_neg | hx_pos
    · rw [abs_of_neg hx_neg] at hcases; nlinarith
    · rw [abs_of_pos hx_pos] at hcases; nlinarith
  · refine ⟨1, one_pos, fun _ _ j hj ↦ absurd (mem_nonzeroIndices.mpr hj) (fun h ↦ hne ⟨j, h⟩)⟩

variable {n : ℕ} [NeZero n]

private lemma exists_ball_approx_sigma {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {y : Fin n → ℝ} (hy_O : y ∈ nonZeroSet) (hy_pres : PreservesNonzeroSigns x y) :
    ∃ c ∈ Metric.ball x r ∩ lambdaSet, sigma c = sigma y := by
  let c : Fin n → ℝ := fun i ↦ if x i = 0 then (r / 2) * (if 0 < y i then 1 else -1) else x i
  have hc_nz : ∀ i : Fin n, c i ≠ 0 := fun i ↦ by
    dsimp [c]; split_ifs with h1 h2
    · exact mul_ne_zero (half_pos hr).ne' one_ne_zero
    · exact mul_ne_zero (half_pos hr).ne' (by norm_num)
    · exact h1
  have hc_ball : c ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; dsimp [c]; rw [Real.dist_eq]
    split_ifs with h1 h2
    · rw [h1, sub_zero, abs_mul, abs_one, mul_one, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [h1, sub_zero, abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [sub_self, abs_zero]; exact hr
  have hc_agree : ∀ j : Fin n, y j ≠ 0 → 0 < y j * c j := fun j _ ↦ by
    dsimp [c]; split_ifs with h1 h2
    · exact mul_pos h2 (mul_pos (half_pos hr) one_pos)
    · have hyj_neg : y j < 0 := lt_of_le_of_ne (not_lt.mp h2) (mem_nonZeroSet_iff.mp hy_O j)
      nlinarith [half_pos hr]
    · rw [mul_comm]; exact hy_pres j h1
  exact ⟨c, ⟨hc_ball, nonZeroSet_subset_lambdaSet (mem_nonZeroSet_iff.mpr hc_nz)⟩,
    sigma_eq_of_lambdaSet_sign_agree (nonZeroSet_subset_lambdaSet hy_O)
      (nonZeroSet_subset_lambdaSet (mem_nonZeroSet_iff.mpr hc_nz)) hc_agree⟩

private lemma perturbToO_ball_preserves {x z : Fin n → ℝ} {r : ℝ} (hz_b : z ∈ Metric.ball x r)
    (hz_lam : z ∈ lambdaSet) (hpres : ∀ y ∈ Metric.ball x r, PreservesNonzeroSigns x y) :
    ∃ y₀ ∈ nonZeroSet, PreservesNonzeroSigns x y₀ ∧ sigma y₀ = sigma z := by
  let ε := min ((r - dist z x) / 2) 1
  have hdz : dist z x < r := Metric.mem_ball.mp hz_b
  have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hdz)) one_pos
  have hε_le : ε ≤ (r - dist z x) / 2 := min_le_left _ _
  have htri : dist (perturbToO z ε) x ≤ dist (perturbToO z ε) z + dist z x := dist_triangle _ _ _
  have hpert : dist (perturbToO z ε) z ≤ ε := by
    calc dist (perturbToO z ε) z ≤ |ε| := dist_perturbToO_le _ _
      _ = ε := abs_of_pos hε
  have hball : perturbToO z ε ∈ Metric.ball x r := by rw [Metric.mem_ball]; linarith
  exact ⟨perturbToO z ε, mem_nonZeroSet_perturbToO z hε.ne', hpres _ hball,
    sigma_perturbToO_eq hz_lam hε.ne'⟩

theorem sigmaMin_eq_sInf_preservesNonzeroSigns (x : Fin n → ℝ) :
    sigmaMin x = sInf ((fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y}) := by
  obtain ⟨r₀, hr₀, hbounds, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨r₁, hr₁, hpres⟩ := exists_ball_preservesNonzeroSigns x
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨y_min, hy_min_mem, hy_min_eq⟩ := (hatt r hr).1
  obtain ⟨y₀, hy₀_O, hy₀_pres, hy₀_sig⟩ :=
    perturbToO_ball_preserves hy_min_mem.1 hy_min_mem.2
      (fun y hy ↦ hpres y (Metric.ball_subset_ball (min_le_right _ _) hy))
  rw [hy_min_eq] at hy₀_sig
  have hS_ne : ((fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y}).Nonempty :=
    ⟨sigma y₀, y₀, ⟨hy₀_O, hy₀_pres⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨y, ⟨hy_O, hy_pres⟩, rfl⟩
    obtain ⟨c, hc_mem, hc_sig⟩ := exists_ball_approx_sigma hr hy_O hy_pres
    dsimp only; rw [← hc_sig]
    exact (hbounds c ⟨Metric.ball_subset_ball (min_le_left _ _) hc_mem.1, hc_mem.2⟩).1
  · rw [← hy₀_sig]; exact Nat.sInf_le ⟨y₀, ⟨hy₀_O, hy₀_pres⟩, rfl⟩

theorem sigmaMax_eq_sSup_preservesNonzeroSigns (x : Fin n → ℝ) :
    sigmaMax x = sSup ((fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y}) := by
  obtain ⟨r₀, hr₀, hbounds, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
  obtain ⟨r₁, hr₁, hpres⟩ := exists_ball_preservesNonzeroSigns x
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨y_max, hy_max_mem, hy_max_eq⟩ := (hatt r hr).2
  obtain ⟨y₀, hy₀_O, hy₀_pres, hy₀_sig⟩ :=
    perturbToO_ball_preserves hy_max_mem.1 hy_max_mem.2
      (fun y hy ↦ hpres y (Metric.ball_subset_ball (min_le_right _ _) hy))
  rw [hy_max_eq] at hy₀_sig
  have hS_bdd : BddAbove ((fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y}) := by
    refine ⟨tildeN n, ?_⟩
    rintro _ ⟨y, ⟨hy_O, _⟩, rfl⟩
    exact sigma_le_tildeN_of_mem_nonZeroSet hy_O
  refine le_antisymm ?_ ?_
  · rw [← hy₀_sig]; exact le_csSup hS_bdd ⟨y₀, ⟨hy₀_O, hy₀_pres⟩, rfl⟩
  · refine csSup_le ⟨sigma y₀, y₀, ⟨hy₀_O, hy₀_pres⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hy_O, hy_pres⟩, rfl⟩
    obtain ⟨c, hc_mem, hc_sig⟩ := exists_ball_approx_sigma hr hy_O hy_pres
    dsimp only; rw [← hc_sig]
    exact (hbounds c ⟨Metric.ball_subset_ball (min_le_left _ _) hc_mem.1, hc_mem.2⟩).2

theorem sigmaMin_le_sigma_of_preservesNonzeroSigns {x y : Fin n → ℝ}
    (hy : y ∈ nonZeroSet) (hpres : PreservesNonzeroSigns x y) :
    sigmaMin x ≤ sigma y := by
  rw [sigmaMin_eq_sInf_preservesNonzeroSigns]
  exact Nat.sInf_le ⟨y, ⟨hy, hpres⟩, rfl⟩

theorem sigma_le_sigmaMax_of_preservesNonzeroSigns {x y : Fin n → ℝ}
    (hy : y ∈ nonZeroSet) (hpres : PreservesNonzeroSigns x y) :
    sigma y ≤ sigmaMax x := by
  rw [sigmaMax_eq_sSup_preservesNonzeroSigns]
  refine le_csSup ⟨tildeN n, ?_⟩ ⟨y, ⟨hy, hpres⟩, rfl⟩
  rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact sigma_le_tildeN_of_mem_nonZeroSet hz

private lemma cyclic_flip_strict_lt {y₁ y₂ : Fin n → ℝ} {k : Fin n}
    (hy₁_O : y₁ ∈ nonZeroSet) (hy₂_O : y₂ ∈ nonZeroSet)
    (hy₂_def : ∀ j : Fin n, y₂ j = if j = k then -y₁ k else y₁ j)
    (he1_k : ¬ feedbackSign k * y₁ k * y₁ (ODE.cyclicPrev k) < 0)
    (he1_nk : ¬ feedbackSign (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0)
    (he2_k : feedbackSign k * y₂ k * y₂ (ODE.cyclicPrev k) < 0) :
    sigma y₁ < sigma y₂ := by
  rw [sigma_def, sigma_def]
  have hz1 : Finset.univ.filter (fun j : Fin n ↦ y₁ j = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ mem_nonZeroSet_iff.mp hy₁_O j
  have hz2 : Finset.univ.filter (fun j : Fin n ↦ y₂ j = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ mem_nonZeroSet_iff.mp hy₂_O j
  rw [hz1, hz2, Finset.card_empty, add_zero, add_zero]
  have he1_nk' : ¬ feedbackSign (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) *
      y₁ (ODE.cyclicPrev (ODE.cyclicNext k)) < 0 := by rwa [ODE.cyclicPrev_cyclicNext]
  have hsub : Finset.univ.filter (fun j : Fin n ↦
      feedbackSign j * y₁ j * y₁ (ODE.cyclicPrev j) < 0) ⊂
      Finset.univ.filter (fun j : Fin n ↦
        feedbackSign j * y₂ j * y₂ (ODE.cyclicPrev j) < 0) := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjk : j ≠ k := fun h ↦ he1_k (h ▸ hj)
      have hjnk : j ≠ ODE.cyclicNext k := fun h ↦ he1_nk' (h ▸ hj)
      have hj_prev_k : ODE.cyclicPrev j ≠ k := fun h ↦
        hjnk (by have := congrArg ODE.cyclicNext h; rwa [ODE.cyclicNext_cyclicPrev] at this)
      rw [hy₂_def j, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
        hy₂_def (ODE.cyclicPrev j), ite_eq_right_iff.mpr fun h ↦ absurd h hj_prev_k]
      exact hj
    · intro heq_f
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n ↦
          feedbackSign j * y₁ j * y₁ (ODE.cyclicPrev j) < 0) := by
        rw [heq_f]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, he2_k⟩
      exact he1_k (Finset.mem_filter.mp hk_mem).2
  exact Finset.card_lt_card hsub

private lemma exists_gap_completions {x : Fin n → ℝ} {k : Fin n}
    (hk0 : x k = 0) (hkprev : x (ODE.cyclicPrev k) ≠ 0)
    (hbad : x (ODE.cyclicNext k) = 0 ∨
      0 ≤ feedbackSign k * feedbackSign (ODE.cyclicNext k) *
        x (ODE.cyclicNext k) * x (ODE.cyclicPrev k)) :
    ∃ y₁ y₂ : Fin n → ℝ,
      y₁ ∈ nonZeroSet ∧ PreservesNonzeroSigns x y₁ ∧
      y₂ ∈ nonZeroSet ∧ PreservesNonzeroSigns x y₂ ∧ sigma y₁ < sigma y₂ := by
  have hne_pk : ODE.cyclicPrev k ≠ k := by
    intro h; rw [h] at hkprev; exact hkprev hk0
  have hne_nk : ODE.cyclicNext k ≠ k := fun h ↦ by
    have := congrArg ODE.cyclicPrev h; rw [ODE.cyclicPrev_cyclicNext] at this
    exact hne_pk this.symm
  by_cases hkn : x (ODE.cyclicNext k) = 0
  · let y₁ : Fin n → ℝ := fun j ↦
      if x j ≠ 0 then x j
      else if j = k then feedbackSign k * x (ODE.cyclicPrev k)
      else if j = ODE.cyclicNext k then
        feedbackSign (ODE.cyclicNext k) * (feedbackSign k * x (ODE.cyclicPrev k))
      else 1
    let y₂ : Fin n → ℝ := fun j ↦ if j = k then -y₁ k else y₁ j
    have hy₁_O : y₁ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
      dsimp [y₁]; by_cases h1 : x j ≠ 0
      · simp [h1]
      · simp only [h1, ↓reduceIte]; by_cases h2 : j = k
        · simp [h2, mul_ne_zero (feedbackSign_ne_zero k) hkprev]
        · simp only [h2, ↓reduceIte]; by_cases h3 : j = ODE.cyclicNext k
          · simp [h3, mul_ne_zero (feedbackSign_ne_zero _)
              (mul_ne_zero (feedbackSign_ne_zero k) hkprev)]
          · simp [h3]
    have hy₂_O : y₂ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
      dsimp [y₂]; split_ifs with h
      · exact neg_ne_zero.mpr (mem_nonZeroSet_iff.mp hy₁_O k)
      · exact mem_nonZeroSet_iff.mp hy₁_O j
    have hy₁_pres : PreservesNonzeroSigns x y₁ := fun j hj ↦ by
      dsimp [y₁]; simp only [hj, not_false_eq_true, ↓reduceIte]; exact mul_self_pos.mpr hj
    have hy₂_pres : PreservesNonzeroSigns x y₂ := fun j hj ↦ by
      have hjk : j ≠ k := fun h ↦ hj (h ▸ hk0)
      dsimp [y₂]; simp only [hjk, ↓reduceIte]; exact hy₁_pres j hj
    have hy₁_prev_eq : y₁ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hkprev]
    have hy₁_k_eq : y₁ k = feedbackSign k * x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hk0]
    have hy₁_next_eq : y₁ (ODE.cyclicNext k) =
        feedbackSign (ODE.cyclicNext k) * (feedbackSign k * x (ODE.cyclicPrev k)) := by
      dsimp [y₁]; simp [hkn, hne_nk]
    have he1_k : ¬ feedbackSign k * y₁ k * y₁ (ODE.cyclicPrev k) < 0 := by
      rw [hy₁_k_eq, hy₁_prev_eq, feedbackSign_mul_self_sq_eq]
      exact not_lt.mpr (sq_nonneg _)
    have he1_nk : ¬ feedbackSign (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0 := by
      rw [hy₁_next_eq, hy₁_k_eq, feedbackSign_mul_self_sq_eq]
      exact not_lt.mpr (sq_nonneg _)
    have he2_k : feedbackSign k * y₂ k * y₂ (ODE.cyclicPrev k) < 0 := by
      have hp2 : y₂ (ODE.cyclicPrev k) = y₁ (ODE.cyclicPrev k) := by dsimp [y₂]; simp [hne_pk]
      have hk2 : y₂ k = -y₁ k := by dsimp [y₂]; simp
      rw [hk2, hp2, hy₁_k_eq, hy₁_prev_eq, mul_neg, neg_mul, feedbackSign_mul_self_sq_eq]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero hkprev)
    exact ⟨y₁, y₂, hy₁_O, hy₁_pres, hy₂_O, hy₂_pres,
      cyclic_flip_strict_lt hy₁_O hy₂_O (fun _ ↦ rfl) he1_k he1_nk he2_k⟩
  · have hsign : 0 < feedbackSign k * feedbackSign (ODE.cyclicNext k) *
        x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) := by
      have hne0 : feedbackSign k * feedbackSign (ODE.cyclicNext k) *
          x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero k)
          (feedbackSign_ne_zero _)) hkn) hkprev
      exact lt_of_le_of_ne (hbad.resolve_left hkn) hne0.symm
    have hne_np : ODE.cyclicNext k ≠ ODE.cyclicPrev k := by
      intro h
      have hn_lt : ¬ 3 ≤ n := fun hn3 ↦ cyclicNext_ne_cyclicPrev hn3 k h
      have hn12 : n = 1 ∨ n = 2 := by have := NeZero.pos n; omega
      rcases hn12 with rfl | hn2
      · have heq : ODE.cyclicPrev k = k := Fin.ext (by have := k.isLt; omega)
        rw [heq] at hkprev; exact hkprev hk0
      · have hsgn := feedbackSign_mul_feedbackSign_next_two hn2 k
        have hrew : feedbackSign k * feedbackSign (ODE.cyclicNext k) *
            x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) =
            (feedbackSign k * feedbackSign (ODE.cyclicNext k)) * x (ODE.cyclicPrev k) ^ 2 := by
          rw [h]; ring
        rw [hrew, hsgn] at hsign
        nlinarith [sq_pos_of_ne_zero hkprev]
    let y₁ : Fin n → ℝ := fun j ↦
      if x j ≠ 0 then x j else if j = k then feedbackSign k * x (ODE.cyclicPrev k) else 1
    let y₂ : Fin n → ℝ := fun j ↦ if j = k then -y₁ k else y₁ j
    have hy₁_O : y₁ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
      dsimp [y₁]; by_cases h1 : x j ≠ 0
      · simp [h1]
      · simp only [h1, ↓reduceIte]; by_cases h2 : j = k
        · simp [h2, mul_ne_zero (feedbackSign_ne_zero k) hkprev]
        · simp [h2]
    have hy₂_O : y₂ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
      dsimp [y₂]; split_ifs with h
      · exact neg_ne_zero.mpr (mem_nonZeroSet_iff.mp hy₁_O k)
      · exact mem_nonZeroSet_iff.mp hy₁_O j
    have hy₁_pres : PreservesNonzeroSigns x y₁ := fun j hj ↦ by
      dsimp [y₁]; simp only [hj, not_false_eq_true, ↓reduceIte]; exact mul_self_pos.mpr hj
    have hy₂_pres : PreservesNonzeroSigns x y₂ := fun j hj ↦ by
      have hjk : j ≠ k := fun h ↦ hj (h ▸ hk0)
      dsimp [y₂]; simp only [hjk, ↓reduceIte]; exact hy₁_pres j hj
    have hy₁_prev_eq : y₁ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hkprev]
    have hy₁_k_eq : y₁ k = feedbackSign k * x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hk0]
    have hy₁_next_eq : y₁ (ODE.cyclicNext k) = x (ODE.cyclicNext k) := by dsimp [y₁]; simp [hkn]
    have he1_k : ¬ feedbackSign k * y₁ k * y₁ (ODE.cyclicPrev k) < 0 := by
      rw [hy₁_k_eq, hy₁_prev_eq, feedbackSign_mul_self_sq_eq]
      exact not_lt.mpr (sq_nonneg _)
    have he1_nk : ¬ feedbackSign (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0 := by
      rw [hy₁_next_eq, hy₁_k_eq]
      have heq : feedbackSign (ODE.cyclicNext k) * x (ODE.cyclicNext k) *
          (feedbackSign k * x (ODE.cyclicPrev k)) =
          feedbackSign k * feedbackSign (ODE.cyclicNext k) *
            x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) := by ring
      rw [heq]; exact not_lt.mpr hsign.le
    have he2_k : feedbackSign k * y₂ k * y₂ (ODE.cyclicPrev k) < 0 := by
      have hp2 : y₂ (ODE.cyclicPrev k) = y₁ (ODE.cyclicPrev k) := by dsimp [y₂]; simp [hne_pk]
      have hk2 : y₂ k = -y₁ k := by dsimp [y₂]; simp
      rw [hk2, hp2, hy₁_k_eq, hy₁_prev_eq, mul_neg, neg_mul, feedbackSign_mul_self_sq_eq]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero hkprev)
    exact ⟨y₁, y₂, hy₁_O, hy₁_pres, hy₂_O, hy₂_pres,
      cyclic_flip_strict_lt hy₁_O hy₂_O (fun _ ↦ rfl) he1_k he1_nk he2_k⟩

/-- Characterization of `lambdaSet`: for any nonzero vector `x ≠ 0`, `x ∈ lambdaSet` if and
only if `sigmaMin x = sigmaMax x`. -/
theorem mem_lambdaSet_iff_sigmaMin_eq_sigmaMax {x : Fin n → ℝ} (hx : x ≠ 0) :
    x ∈ lambdaSet ↔ sigmaMin x = sigmaMax x := by
  constructor
  · intro hlam
    rw [sigmaMin_eq_sigma_of_mem_lambdaSet hlam, sigmaMax_eq_sigma_of_mem_lambdaSet hlam]
  · intro heq
    by_contra hnot
    rw [mem_lambdaSet_iff] at hnot
    push Not at hnot
    obtain ⟨i₀, hi₀_zero, hi₀_nonneg⟩ := hnot
    obtain ⟨j₀, hj₀_nz⟩ := Function.ne_iff.mp hx
    have hk_ex : ∃ k : Fin n, x k = 0 ∧ x (ODE.cyclicPrev k) ≠ 0 ∧
        (x (ODE.cyclicNext k) = 0 ∨
          0 ≤ feedbackSign k * feedbackSign (ODE.cyclicNext k) *
            x (ODE.cyclicNext k) * x (ODE.cyclicPrev k)) := by
      by_cases hp : x (ODE.cyclicPrev i₀) = 0
      · obtain ⟨m₀, hm₀⟩ := exists_iterate_cyclicPrev i₀ j₀
        let P : ℕ → Prop := fun m ↦ x (ODE.cyclicPrev^[m] i₀) ≠ 0
        classical
        have hex_m : ∃ m : ℕ, P m := ⟨m₀, by dsimp [P]; rw [hm₀]; exact hj₀_nz⟩
        let m_min := Nat.find hex_m
        have hm_pos : 2 ≤ m_min := by
          by_contra hlt2
          have h01 : m_min = 0 ∨ m_min = 1 := by omega
          rcases h01 with h0 | h1
          · have hspec : P m_min := Nat.find_spec hex_m; rw [h0] at hspec; exact hspec hi₀_zero
          · have hspec : P m_min := Nat.find_spec hex_m; rw [h1] at hspec; exact hspec hp
        have hm1_zero : x (ODE.cyclicPrev^[m_min - 1] i₀) = 0 := by
          by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 1 < m_min) hnz
        have hm2_zero : x (ODE.cyclicPrev^[m_min - 2] i₀) = 0 := by
          by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 2 < m_min) hnz
        let k := ODE.cyclicPrev^[m_min - 1] i₀
        have hk_prev : ODE.cyclicPrev k = ODE.cyclicPrev^[m_min] i₀ := by
          dsimp [k]; rw [← Function.iterate_succ_apply' ODE.cyclicPrev (m_min - 1) i₀]
          congr 1; omega
        have hk_next : ODE.cyclicNext k = ODE.cyclicPrev^[m_min - 2] i₀ := by
          dsimp [k]; have hstep : m_min - 1 = (m_min - 2) + 1 := by omega
          rw [hstep, Function.iterate_succ_apply', ODE.cyclicNext_cyclicPrev]
        exact ⟨k, hm1_zero, hk_prev ▸ Nat.find_spec hex_m, Or.inl (hk_next ▸ hm2_zero)⟩
      · exact ⟨i₀, hi₀_zero, hp, Or.inr hi₀_nonneg⟩
    obtain ⟨k, hk0, hkprev, hbad⟩ := hk_ex
    obtain ⟨y₁, y₂, hy₁_O, hy₁_pres, hy₂_O, hy₂_pres, hsig_lt⟩ :=
      exists_gap_completions hk0 hkprev hbad
    have h1 := sigmaMin_le_sigma_of_preservesNonzeroSigns hy₁_O hy₁_pres
    have h2 := sigma_le_sigmaMax_of_preservesNonzeroSigns hy₂_O hy₂_pres
    omega

end NonzeroSignCompletions

end Papers.arxiv_2401_08137
