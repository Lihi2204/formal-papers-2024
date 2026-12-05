module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.Defs

/-!
# Univariate Total Variation Denoising and Fused Lasso (`arXiv:2410.03041v4`)

Existence, uniqueness, interval averaging identity, and exact pointwise minmax/maxmin formula for
univariate Total Variation Denoising / Fused Lasso (`intro.tex`, `tvd_newproof.tex`), verified
under standard Lean axioms.

## Main declarations

- **Existence and uniqueness**: `existsUnique_isTvdMinimizer`, `tvdMinimizer`,
  `isTvdMinimizer_tvdMinimizer`, `eq_tvdMinimizer_of_isTvdMinimizer`, `tvdMinimizer_neg`.
- **Interval averaging identity (`\label{lem:interval-identity}`)**: `exists_interval_identity`.
- **Pointwise formula (`\label{thm:ptwiseformula}`, `\label{eq:fldefn}`)**:
  `minmaxIntervalTerm_zero_eq`, `minmaxInnerMax_zero_eq`, `minmaxInnerMin_zero_eq`,
  `minmaxLower_eq_neg_minmaxUpper_neg`, `isTvdMinimizer_le_local_max`,
  `isTvdMinimizer_le_minmaxUpper`, `minmaxUpper_le_isTvdMinimizer`,
  `tvdMinimizer_eq_minmaxUpper_zero`, `minmaxLower_zero_eq_tvdMinimizer`, `thm_ptwiseformula`,
  `tvdMinimizer_pointwise_formula`, `isMinmaxTrendFilter_zero_of_isTvdMinimizer`,
  `isMinmaxTrendFilter_zero_tvdMinimizer`.

## Source correspondence

`intro.tex` (`\label{eq:tvd}`, `\label{thm:ptwiseformula}`, `\label{eq:fldefn}`), `tvd.tex`
(`\label{sec:unitvd}`), and `tvd_newproof.tex` (`\label{sec:ptwiseformulaproof}`,
`\label{lem:interval-identity}`) of `arXiv:2410.03041v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators

/-! ### 1. Existence and Uniqueness of Univariate TVD Minimizers -/

section ExistenceUniqueness

private lemma strictConvexOn_half_sq_sub {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (y i - θ i) ^ 2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hid : ∀ i : Fin n, (y i - (a • θ₁ + b • θ₂) i) ^ 2 =
      a * (y i - θ₁ i) ^ 2 + b * (y i - θ₂ i) ^ 2 - a * b * (θ₁ i - θ₂ i) ^ 2 := fun i ↦ by
    have hlin : y i - (a • θ₁ + b • θ₂) i = a * (y i - θ₁ i) + b * (y i - θ₂ i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [show y i = (a + b) * y i by rw [hab, one_mul]]
    rw [hlin, show (a * (y i - θ₁ i) + b * (y i - θ₂ i)) ^ 2 = (a + b) * (a * (y i - θ₁ i) ^ 2 +
      b * (y i - θ₂ i) ^ 2) - a * b * (θ₁ i - θ₂ i) ^ 2 by ring, hab, one_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, θ₁ i₀ ≠ θ₂ i₀ := by
    by_contra h; push Not at h; exact hne (PiLp.ext h)
  have hsum_pos : 0 < ∑ i : Fin n, a * b * (θ₁ i - θ₂ i) ^ 2 := Finset.sum_pos'
    (fun _ _ ↦ by positivity)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))⟩
  have hsum_eq : (1 / 2 : ℝ) * ∑ i : Fin n, (y i - (a • θ₁ + b • θ₂) i) ^ 2 =
      a * ((1 / 2 : ℝ) * ∑ i : Fin n, (y i - θ₁ i) ^ 2) + b * ((1 / 2 : ℝ) * ∑ i : Fin n,
        (y i - θ₂ i) ^ 2) - (1 / 2 : ℝ) * ∑ i : Fin n, a * b * (θ₁ i - θ₂ i) ^ 2 := by
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp only [smul_eq_mul]; linarith

private lemma convexOn_tv {n : ℕ} : ConvexOn ℝ Set.univ (tv (n := n)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb _ ↦ ?_⟩
  simp only [tv_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [show a * θ₁ ⟨k.val + 1, by omega⟩ + b * θ₂ ⟨k.val + 1, by omega⟩ -
      (a * θ₁ ⟨k.val, by omega⟩ + b * θ₂ ⟨k.val, by omega⟩) =
      a * (θ₁ ⟨k.val + 1, by omega⟩ - θ₁ ⟨k.val, by omega⟩) +
      b * (θ₂ ⟨k.val + 1, by omega⟩ - θ₂ ⟨k.val, by omega⟩) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma continuous_tv {n : ℕ} : Continuous (tv (n := n)) := by
  have hev := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ)
  rw [show (tv (n := n)) = fun θ ↦ ∑ k : Fin (n - 1),
    |θ ⟨k.val + 1, by omega⟩ - θ ⟨k.val, by omega⟩| from funext tv_def]; fun_prop

private lemma continuous_half_sq_sub {m : ℕ} (y₀ : EuclideanSpace ℝ (Fin m)) :
    Continuous fun θ : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (y₀ i - θ i) ^ 2 := by
  have hev := PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ); fun_prop

private lemma norm_sq_sub_eq_sum {m : ℕ} (y θ : EuclideanSpace ℝ (Fin m)) :
    ‖y - θ‖ ^ 2 = ∑ i : Fin m, (y i - θ i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply]

private lemma existsUnique_min_of_strictConvexOn {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (hcont : Continuous f) (hsc : StrictConvexOn ℝ Set.univ f)
    (hlb : ∀ θ, (1 / 2 : ℝ) * ‖y₀ - θ‖ ^ 2 ≤ f θ) : ∃! θhat, ∀ θ, f θhat ≤ f θ := by
  let R : ℝ := ‖y₀‖ + Real.sqrt (2 * max (f y₀) 0) + 1
  have hy₀ : y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [Real.sqrt_nonneg (2 * max (f y₀) 0)]
  obtain ⟨θhat, _, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_isMinOn
    ⟨y₀, hy₀⟩ hcont.continuousOn
  have hglobal : ∀ θ, f θhat ≤ f θ := fun θ ↦ by
    by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
    · exact hmin hθ
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hθ
      have hlt : Real.sqrt (2 * max (f y₀) 0) < ‖y₀ - θ‖ := by
        linarith [norm_sub_norm_le θ y₀, norm_sub_rev θ y₀, Real.sqrt_nonneg (2 * max (f y₀) 0)]
      have h1 : Real.sqrt (2 * max (f y₀) 0) ^ 2 < ‖y₀ - θ‖ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * max (f y₀) 0)]) hlt
      rw [Real.sq_sqrt (by positivity)] at h1
      exact (hmin hy₀).trans (by linarith [hlb θ, le_max_left (f y₀) 0])
  exact ⟨θhat, hglobal, fun θ' hmin' ↦ hsc.eq_of_isMinOn
    (fun θ _ ↦ hmin' θ) (fun θ _ ↦ hglobal θ) (Set.mem_univ θ') (Set.mem_univ θhat)⟩

/-- Existence and uniqueness of the global univariate TVD / Fused Lasso minimizer for `0 ≤ lam`. -/
theorem existsUnique_isTvdMinimizer {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) : ∃! θhat, IsTvdMinimizer y lam θhat := by
  simp_rw [isTvdMinimizer_def]
  have heq : tvdObjective y lam = (fun θ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (y i - θ i) ^ 2) +
      (fun θ ↦ lam * tv θ) := funext (tvdObjective_def y lam)
  refine existsUnique_min_of_strictConvexOn (tvdObjective y lam) y
    (heq ▸ (continuous_half_sq_sub y).add (continuous_tv.const_mul lam))
    (heq ▸ (strictConvexOn_half_sq_sub y).add_convexOn (convexOn_tv.smul hlam)) fun θ ↦ ?_
  rw [tvdObjective_def, norm_sq_sub_eq_sum]; linarith [mul_nonneg hlam (tv_nonneg θ)]

/-- The unique univariate TVD / Fused Lasso minimizer for data `y` and parameter `lam ≥ 0`. -/
noncomputable def tvdMinimizer {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if h : 0 ≤ lam then Classical.choose (existsUnique_isTvdMinimizer y h).exists else 0

/-- `tvdMinimizer y lam` minimizes `tvdObjective y lam` whenever `0 ≤ lam`. -/
theorem isTvdMinimizer_tvdMinimizer {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) : IsTvdMinimizer y lam (tvdMinimizer y lam) := by
  rw [tvdMinimizer, dite_eq_left hlam]
  exact Classical.choose_spec (existsUnique_isTvdMinimizer y hlam).exists

/-- Any minimizer of `tvdObjective y lam` equals `tvdMinimizer y lam` when `0 ≤ lam`. -/
theorem eq_tvdMinimizer_of_isTvdMinimizer {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hlam : 0 ≤ lam) (h : IsTvdMinimizer y lam θhat) : θhat = tvdMinimizer y lam := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isTvdMinimizer y hlam
  exact (huniq θhat h).trans (huniq (tvdMinimizer y lam) (isTvdMinimizer_tvdMinimizer y hlam)).symm

/-- Negating the data vector negates the TVD minimizer (`0 ≤ lam`). -/
@[simp]
theorem tvdMinimizer_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    tvdMinimizer (-y) lam = -tvdMinimizer y lam :=
  (eq_tvdMinimizer_of_isTvdMinimizer hlam (isTvdMinimizer_tvdMinimizer y hlam).neg).symm

end ExistenceUniqueness

/-! ### 2. Interval Averaging Identity (`lem:interval-identity`) -/

section IntervalIdentity

private lemma nonneg_of_linear_add_sq_nonneg {A B δ : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → 0 ≤ A * ε + B * ε ^ 2) : 0 ≤ A := by
  by_contra hA; rw [not_le] at hA
  let ε : ℝ := min δ ((-A) / (2 * B))
  have hε_pos : 0 < ε := lt_min hδ (div_pos (neg_pos.mpr hA) (by positivity))
  have hlin : 0 ≤ A + B * ε :=
    nonneg_of_mul_nonneg_right (by linarith [h ε hε_pos (min_le_left _ _)]) hε_pos
  have hBε : B * ε ≤ -A / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le).trans_eq (by field_simp [hB.ne'])
  linarith

private lemma sum_sub_eq_zero_of_isTvdMinimizer {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hmin : IsTvdMinimizer y lam θhat) :
    ∑ j : Fin n, (y j - θhat j) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hquad : ∀ c : ℝ, 0 ≤ -(∑ j : Fin n, (y j - θhat j)) * c + (n : ℝ) / 2 * c ^ 2 := fun c ↦ by
    let θtilde : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ θhat j + c
    have hθt : ∀ j : Fin n, θtilde j = θhat j + c := fun _ ↦ rfl
    have htv : tv θtilde = tv θhat := by
      rw [tv_def, tv_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hθt, hθt, add_sub_add_right_eq_sub]
    have hsq : (1 / 2 : ℝ) * ∑ j : Fin n, (y j - θtilde j) ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin n, (y j - θhat j) ^ 2 =
        -(∑ j : Fin n, (y j - θhat j)) * c + (n : ℝ) / 2 * c ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ show
        (y j - θtilde j) ^ 2 - (y j - θhat j) ^ 2 = -2 * (y j - θhat j) * c + c ^ 2 from by
          rw [hθt]; ring]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hopt := (isTvdMinimizer_def y lam θhat).mp hmin θtilde
    rw [tvdObjective_def, tvdObjective_def, htv] at hopt
    linarith
  have hB : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hle : 0 ≤ -(∑ j : Fin n, (y j - θhat j)) :=
    nonneg_of_linear_add_sq_nonneg one_pos hB fun ε _ _ ↦ hquad ε
  have hge : 0 ≤ ∑ j : Fin n, (y j - θhat j) :=
    nonneg_of_linear_add_sq_nonneg one_pos hB fun ε _ _ ↦ by
      have := hquad (-ε)
      linarith [show (-ε) ^ 2 = ε ^ 2 by ring]
  linarith

private lemma tv_prefix_perturbation {n : ℕ} (θhat : EuclideanSpace ℝ (Fin n)) (k : Fin (n - 1))
    (ε : ℝ) :
    tv (WithLp.toLp 2 fun j : Fin n ↦ if j.val ≤ k.val then θhat j + ε else θhat j) - tv θhat =
      |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩ - ε| -
        |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩| := by
  let θtilde : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if j.val ≤ k.val then θhat j + ε else θhat j
  have hθt : ∀ j : Fin n, θtilde j = if j.val ≤ k.val then θhat j + ε else θhat j := fun _ ↦ rfl
  rw [tv_def, tv_def, ← Finset.sum_sub_distrib]
  have hedge : ∀ p : Fin (n - 1),
      |θtilde ⟨p.val + 1, by omega⟩ - θtilde ⟨p.val, by omega⟩| -
        |θhat ⟨p.val + 1, by omega⟩ - θhat ⟨p.val, by omega⟩| =
        if p = k then
          |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩ - ε| -
            |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩|
        else 0 := fun p ↦ by
    rw [hθt, hθt]; dsimp only
    by_cases hp1 : p.val + 1 ≤ k.val
    · have hp0 : p.val ≤ k.val := by omega
      have hne : p ≠ k := fun h ↦ by subst h; omega
      rw [ite_eq_left hp1, ite_eq_left hp0, ite_eq_right hne, add_sub_add_right_eq_sub, sub_self]
    · by_cases hp0 : p.val ≤ k.val
      · have hpk : p = k := Fin.ext (by omega)
        subst hpk
        rw [ite_eq_right hp1, ite_eq_left hp0, ite_eq_left rfl, sub_add_eq_sub_sub]
      · have hne : p ≠ k := fun h ↦ by subst h; exact hp0 le_rfl
        rw [ite_eq_right hp1, ite_eq_right hp0, ite_eq_right hne, sub_self]
  rw [Finset.sum_congr rfl fun p _ ↦ hedge p, Finset.sum_ite_eq' Finset.univ k,
    ite_eq_left (Finset.mem_univ k)]

private lemma tvd_prefix_ineq {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hmin : IsTvdMinimizer y lam θhat) (k : Fin (n - 1)) (ε : ℝ) :
    0 ≤ -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1), (y j - θhat j)) * ε +
        ((Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card : ℝ) / 2 * ε ^ 2 +
        lam * (|θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩ - ε| -
          |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩|) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)
  let θtilde : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if j.val ≤ k.val then θhat j + ε else θhat j
  have hθt : ∀ j : Fin n, θtilde j = if j ∈ S then θhat j + ε else θhat j := fun j ↦ by
    have hmem : j ∈ S ↔ j.val ≤ k.val := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [show θtilde j = if j.val ≤ k.val then θhat j + ε else θhat j from rfl]; simp only [hmem]
  have hsq : (1 / 2 : ℝ) * ∑ j : Fin n, (y j - θtilde j) ^ 2 -
      (1 / 2 : ℝ) * ∑ j : Fin n, (y j - θhat j) ^ 2 =
      -(∑ j ∈ S, (y j - θhat j)) * ε + (S.card : ℝ) / 2 * ε ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ show
      (y j - θtilde j) ^ 2 - (y j - θhat j) ^ 2 =
        if j ∈ S then -2 * (y j - θhat j) * ε + ε ^ 2 else 0 from by
      rw [hθt j]; split_ifs <;> ring]
    simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have htv := tv_prefix_perturbation θhat k ε
  have hopt := (isTvdMinimizer_def y lam θhat).mp hmin θtilde
  rw [tvdObjective_def, tvdObjective_def] at hopt
  have hmul : lam * (tv θtilde - tv θhat) = lam * (|θhat ⟨k.val + 1, by omega⟩ -
      θhat ⟨k.val, by omega⟩ - ε| - |θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩|) := by
    rw [htv]
  linarith

/-- Lemma `lem:interval-identity`: for any univariate TVD minimizer `θhat` (`0 ≤ lam`), there
exists a dual vector `z : Fin (n + 1) → ℝ` pinned to `0` at both endpoints, bounded in
`[-lam, lam]` with saturation on jumps, satisfying the interval averaging identity. -/
theorem exists_interval_identity {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hlam : 0 ≤ lam) (hmin : IsTvdMinimizer y lam θhat) :
    ∃ z : Fin (n + 1) → ℝ,
      z 0 = 0 ∧
      z ⟨n, Nat.lt_succ_self n⟩ = 0 ∧
      (∀ k : Fin (n - 1),
        |z ⟨k.val + 1, by omega⟩| ≤ lam ∧
        (θhat ⟨k.val + 1, by omega⟩ < θhat ⟨k.val, by omega⟩ →
          z ⟨k.val + 1, by omega⟩ = lam) ∧
        (θhat ⟨k.val, by omega⟩ < θhat ⟨k.val + 1, by omega⟩ →
          z ⟨k.val + 1, by omega⟩ = -lam)) ∧
      (∀ a b : Fin n, a ≤ b →
        ∑ j ∈ Finset.Icc a b, θhat j =
          ∑ j ∈ Finset.Icc a b, y j - (z ⟨b.val + 1, by omega⟩ - z ⟨a.val, by omega⟩)) := by
  let z : Fin (n + 1) → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), (y j - θhat j)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · simp [z]
  · have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ j.isLt
    simp only [z, hfilt]
    exact sum_sub_eq_zero_of_isTvdMinimizer hmin
  · intro k
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)
    have hzk : z ⟨k.val + 1, by omega⟩ = ∑ j ∈ S, (y j - θhat j) := rfl
    have hB : (0 : ℝ) < (S.card : ℝ) / 2 := by
      have h0 : (⟨0, by have := k.isLt; omega⟩ : Fin n) ∈ S := by
        simp [S]
      exact div_pos (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨_, h0⟩)) two_pos
    let d : ℝ := θhat ⟨k.val + 1, by omega⟩ - θhat ⟨k.val, by omega⟩
    have hup : z ⟨k.val + 1, by omega⟩ ≤ lam := by
      suffices h : 0 ≤ lam - z ⟨k.val + 1, by omega⟩ by linarith
      refine nonneg_of_linear_add_sq_nonneg one_pos hB fun ε hε _ ↦ ?_
      have hineq := tvd_prefix_ineq hmin k ε
      have habs : |d - ε| - |d| ≤ ε := by
        have htri : |d| - |ε| ≤ |d - ε| := abs_sub_abs_le_abs_sub d ε
        have htri2 : |d - ε| ≤ |d| + |ε| := abs_sub d ε
        rw [abs_of_nonneg hε.le] at htri2
        linarith
      have hlam_mul := mul_le_mul_of_nonneg_left habs hlam
      change 0 ≤ -z ⟨k.val + 1, by omega⟩ * ε + (S.card : ℝ) / 2 * ε ^ 2 +
        lam * (|d - ε| - |d|) at hineq
      linarith
    have hlo : -lam ≤ z ⟨k.val + 1, by omega⟩ := by
      suffices h : 0 ≤ lam + z ⟨k.val + 1, by omega⟩ by linarith
      refine nonneg_of_linear_add_sq_nonneg one_pos hB fun ε hε _ ↦ ?_
      have hineq := tvd_prefix_ineq hmin k (-ε)
      have habs : |d - -ε| - |d| ≤ ε := by
        rw [sub_neg_eq_add]
        have htri : |d + ε| ≤ |d| + |ε| := abs_add_le d ε
        rw [abs_of_nonneg hε.le] at htri
        linarith
      have hlam_mul := mul_le_mul_of_nonneg_left habs hlam
      change 0 ≤ -z ⟨k.val + 1, by omega⟩ * (-ε) + (S.card : ℝ) / 2 * (-ε) ^ 2 +
        lam * (|d - -ε| - |d|) at hineq
      linarith [show (-ε) ^ 2 = ε ^ 2 by ring]
    refine ⟨abs_le.mpr ⟨hlo, hup⟩, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hd_neg : d < 0 := sub_neg.mpr hlt
      have hge : lam ≤ z ⟨k.val + 1, by omega⟩ := by
        suffices h : 0 ≤ z ⟨k.val + 1, by omega⟩ - lam by linarith
        refine nonneg_of_linear_add_sq_nonneg (neg_pos.mpr hd_neg) hB fun ε hε hεδ ↦ ?_
        have hineq := tvd_prefix_ineq hmin k (-ε)
        have habs : |d - -ε| - |d| = -ε := by
          rw [sub_neg_eq_add, abs_of_nonpos (by linarith), abs_of_neg hd_neg]; ring
        change 0 ≤ -z ⟨k.val + 1, by omega⟩ * (-ε) + (S.card : ℝ) / 2 * (-ε) ^ 2 +
          lam * (|d - -ε| - |d|) at hineq
        rw [habs] at hineq
        linarith [show (-ε) ^ 2 = ε ^ 2 by ring]
      exact le_antisymm hup hge
    · have hd_pos : 0 < d := sub_pos.mpr hlt
      have hle : z ⟨k.val + 1, by omega⟩ ≤ -lam := by
        suffices h : 0 ≤ -lam - z ⟨k.val + 1, by omega⟩ by linarith
        refine nonneg_of_linear_add_sq_nonneg hd_pos hB fun ε hε hεδ ↦ ?_
        have hineq := tvd_prefix_ineq hmin k ε
        have habs : |d - ε| - |d| = -ε := by
          rw [abs_of_nonneg (by linarith), abs_of_pos hd_pos]; ring
        change 0 ≤ -z ⟨k.val + 1, by omega⟩ * ε + (S.card : ℝ) / 2 * ε ^ 2 +
          lam * (|d - ε| - |d|) at hineq
        rw [habs] at hineq
        linarith
      exact le_antisymm hle hlo
  · intro a b hab
    let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < b.val + 1)
    have hsplit := Finset.sum_filter_add_sum_filter_not B (fun j : Fin n ↦ j.val < a.val)
      (fun j ↦ y j - θhat j)
    have hab_val : a.val ≤ b.val := hab
    have hleft : B.filter (fun j : Fin n ↦ j.val < a.val) =
        Finset.univ.filter (fun j : Fin n ↦ j.val < a.val) := by
      ext j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hright : B.filter (fun j : Fin n ↦ ¬ j.val < a.val) = Finset.Icc a b := by
      ext j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
      omega
    rw [hleft, hright] at hsplit
    have hsub : ∑ j ∈ Finset.Icc a b, (y j - θhat j) =
        ∑ j ∈ Finset.Icc a b, y j - ∑ j ∈ Finset.Icc a b, θhat j := by
      rw [Finset.sum_sub_distrib]
    change z ⟨a.val, by omega⟩ + ∑ j ∈ Finset.Icc a b, (y j - θhat j) =
      z ⟨b.val + 1, by omega⟩ at hsplit
    linarith

end IntervalIdentity

/-! ### 3. Pointwise Minmax / Maxmin Formula (`thm:ptwiseformula`) -/

section PointwiseFormula

private lemma neg_sup'_eq_inf'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    -(s.sup' hs fun x ↦ -f x) = s.inf' hs f :=
  le_antisymm (Finset.le_inf' hs f fun _ hx ↦ by linarith [Finset.le_sup' (fun x ↦ -f x) hx])
    (le_neg.mpr (Finset.sup'_le hs (fun x ↦ -f x) fun _ hx ↦ neg_le_neg (Finset.inf'_le f hx)))

private lemma neg_inf'_eq_sup'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    -(s.inf' hs fun x ↦ -f x) = s.sup' hs f := by
  have := neg_sup'_eq_inf'_neg s hs (fun x ↦ -f x); simp only [neg_neg] at this; linarith

private lemma min'_Icc_fin {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).min' (Finset.nonempty_Icc.mpr hab) = a :=
  le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    (Finset.mem_Icc.mp (Finset.min'_mem _ (Finset.nonempty_Icc.mpr hab))).1

private lemma max'_Icc_fin {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).max' (Finset.nonempty_Icc.mpr hab) = b :=
  le_antisymm (Finset.mem_Icc.mp (Finset.max'_mem _ (Finset.nonempty_Icc.mpr hab))).2
    (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))

/-- At polynomial degree `r = 0`, `minmaxIntervalTerm` simplifies to `localMean`. -/
theorem minmaxIntervalTerm_zero_eq {n : ℕ} (lam sgn : ℝ) (y : EuclideanSpace ℝ (Fin n))
    {i : Fin n} {I : Finset (Fin n)} (hi : i ∈ I) (J : Finset (Fin n)) :
    minmaxIntervalTerm 0 lam sgn y i I J =
      localMean I y + sgn * (2 * lam) * intervalCoeff I J / (I.card : ℝ) := by
  rw [minmaxIntervalTerm_def, localPolyProj_zero_eq_localMean ⟨i, hi⟩ y hi]

/-- At degree `r = 0` and parameter `lam`, `minmaxInnerMax` equals the supremum of penalized
local averages. -/
theorem minmaxInnerMax_zero_eq {n : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    {i : Fin n} {J : Finset (Fin n)} (hi : i ∈ J) :
    minmaxInnerMax 0 lam y i J =
      (subintervalsContaining i J).sup' (subintervalsContaining_nonempty hi)
        fun I ↦ localMean I y - 2 * lam * intervalCoeff I J / (I.card : ℝ) := by
  rw [minmaxInnerMax_def, dite_eq_left hi]
  refine Finset.sup'_congr (subintervalsContaining_nonempty hi) rfl fun I hI ↦ ?_
  rw [minmaxIntervalTerm_zero_eq lam (-1) y (mem_subintervalsContaining.mp hI).2.1 J]; ring

/-- At degree `r = 0` and parameter `lam`, `minmaxInnerMin` equals the infimum of penalized
local averages. -/
theorem minmaxInnerMin_zero_eq {n : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    {i : Fin n} {J : Finset (Fin n)} (hi : i ∈ J) :
    minmaxInnerMin 0 lam y i J =
      (subintervalsContaining i J).inf' (subintervalsContaining_nonempty hi)
        fun I ↦ localMean I y + 2 * lam * intervalCoeff I J / (I.card : ℝ) := by
  rw [minmaxInnerMin_def, dite_eq_left hi]
  refine Finset.inf'_congr (subintervalsContaining_nonempty hi) rfl fun I hI ↦ ?_
  rw [minmaxIntervalTerm_zero_eq lam 1 y (mem_subintervalsContaining.mp hI).2.1 J]; ring

/-- Symmetry between `minmaxLower` and `minmaxUpper` under negating the data vector `y`. -/
theorem minmaxLower_eq_neg_minmaxUpper_neg {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxLower r lam y i = -minmaxUpper r lam (-y) i := by
  rw [minmaxLower_def, minmaxUpper_def, ← neg_inf'_eq_sup'_neg]
  refine congrArg Neg.neg (Finset.inf'_congr (intervalsContaining_nonempty i) rfl fun J hJ ↦ ?_)
  have hi : i ∈ J := (mem_intervalsContaining.mp hJ).2
  rw [minmaxInnerMin_def, minmaxInnerMax_def, dite_eq_left hi, dite_eq_left hi,
    ← neg_sup'_eq_inf'_neg, neg_neg]
  refine Finset.sup'_congr (subintervalsContaining_nonempty hi) rfl fun I _ ↦ ?_
  rw [minmaxIntervalTerm_def, minmaxIntervalTerm_def, localPolyProj_neg]; ring

/-- Localization upper bound on any TVD minimizer over an interval `J` containing `i`. -/
theorem isTvdMinimizer_le_local_max {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : 0 ≤ lam) (hmin : IsTvdMinimizer y lam θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ discreteIntervals n) (hi : i ∈ J) :
    θhat i ≤ (subintervalsContaining i J).sup' (subintervalsContaining_nonempty hi)
      fun I ↦ localMean I y - 2 * lam * intervalCoeff I J / (I.card : ℝ) := by
  classical
  obtain ⟨z, hz0, hzn, hz_edge, hz_sum⟩ := exists_interval_identity hlam hmin
  have hJne := nonempty_of_mem_discreteIntervals hJ
  let a : Fin n := J.min' hJne
  let b : Fin n := J.max' hJne
  have ha_le : a ≤ i := Finset.min'_le J i hi
  have hb_ge : i ≤ b := Finset.le_max' J i hi
  let SL := J.filter fun v : Fin n ↦ v ≤ i ∧ ∀ u, v ≤ u → u ≤ i → θhat i ≤ θhat u
  let SR := J.filter fun v : Fin n ↦ i ≤ v ∧ ∀ u, i ≤ u → u ≤ v → θhat i ≤ θhat u
  have hiL : i ∈ SL :=
    mem_filter.mpr ⟨hi, le_rfl, fun _ h1 h2 ↦ (le_antisymm h2 h1) ▸ le_rfl⟩
  have hiR : i ∈ SR :=
    mem_filter.mpr ⟨hi, le_rfl, fun _ h1 h2 ↦ (le_antisymm h1 h2) ▸ le_rfl⟩
  let c : Fin n := SL.min' ⟨i, hiL⟩
  let d : Fin n := SR.max' ⟨i, hiR⟩
  have hc_mem := mem_filter.mp (SL.min'_mem ⟨i, hiL⟩)
  have hd_mem := mem_filter.mp (SR.max'_mem ⟨i, hiR⟩)
  have hc_le_i : c ≤ i := hc_mem.2.1
  have hi_le_d : i ≤ d := hd_mem.2.1
  have hcd : c ≤ d := hc_le_i.trans hi_le_d
  have hac : a ≤ c := Finset.min'_le J c hc_mem.1
  have hdb : d ≤ b := Finset.le_max' J d hd_mem.1
  let I : Finset (Fin n) := Finset.Icc c d
  have hI_int : I ∈ discreteIntervals n := Icc_mem_discreteIntervals hcd
  have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨hc_le_i, hi_le_d⟩
  have hIJ : I ⊆ J := fun u hu ↦ mem_of_mem_discreteIntervals hJ hc_mem.1 hd_mem.1
    (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2
  have hI_sub : I ∈ subintervalsContaining i J :=
    mem_subintervalsContaining.mpr ⟨hI_int, hiI, hIJ⟩
  have hzL : z ⟨c.val, by omega⟩ ≤
      if a ∉ I then -lam else if a.val = 0 then 0 else lam := by
    by_cases haI : a ∈ I
    · have hca : c = a := le_antisymm (Finset.mem_Icc.mp haI).1 hac
      rw [ite_eq_right (not_not.mpr haI)]
      split_ifs with ha0
      · have hcz : (⟨c.val, by omega⟩ : Fin (n + 1)) = 0 :=
          Fin.ext (by dsimp [Fin.val_zero]; rw [hca]; exact ha0)
        rw [hcz, hz0]
      · have hc_pos : 0 < c.val := by rw [hca]; exact Nat.pos_of_ne_zero ha0
        have hc_lt : c.val < n := c.isLt
        have hk := (hz_edge ⟨c.val - 1, by omega⟩).1
        rw [show (⟨(⟨c.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin (n + 1)) =
            ⟨c.val, by omega⟩ from Fin.ext (by dsimp; omega)] at hk
        exact (abs_le.mp hk).2
    · rw [ite_eq_left haI]
      have hac_lt : a < c := lt_of_le_of_ne hac (fun h ↦ haI (Finset.mem_Icc.mpr ⟨h.symm ▸ le_rfl,
        h.symm ▸ hcd⟩))
      have hc_pos : 0 < c.val := lt_of_le_of_lt (Nat.zero_le a.val) hac_lt
      have hc_lt : c.val < n := c.isLt
      let cp : Fin n := ⟨c.val - 1, by omega⟩
      have hcp_lt : cp < c := Fin.mk_lt_mk.mpr (Nat.sub_lt hc_pos Nat.one_pos)
      have hac_val : a.val < c.val := hac_lt
      have hacp : a ≤ cp := Fin.le_def.mpr (by dsimp [cp]; omega)
      have hcpJ : cp ∈ J := mem_of_mem_discreteIntervals hJ (Finset.min'_mem J hJne) hc_mem.1
        hacp hcp_lt.le
      have hcp_not : cp ∉ SL := fun hm ↦ not_lt.mpr (SL.min'_le cp hm) hcp_lt
      rw [mem_filter] at hcp_not; push Not at hcp_not
      obtain ⟨u, hcpu, hui, hlt⟩ := hcp_not hcpJ (hcp_lt.le.trans hc_le_i)
      have hu_lt : u.val < c.val :=
        by_contra fun hge ↦ hlt.not_ge (hc_mem.2.2 u (not_lt.mp hge) hui)
      have hu_eq : u = cp := le_antisymm (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hu_lt)) hcpu
      have hgap : θhat ⟨(⟨c.val - 1, by omega⟩ : Fin (n - 1)).val, by omega⟩ <
          θhat ⟨(⟨c.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ := by
        have hcp_lt_c : θhat cp < θhat c :=
          (hu_eq ▸ hlt).trans_le (hc_mem.2.2 c le_rfl hc_le_i)
        convert hcp_lt_c using 2; exact Fin.ext (by dsimp; omega)
      have hzeq := (hz_edge ⟨c.val - 1, by omega⟩).2.2 hgap
      rw [show (⟨(⟨c.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin (n + 1)) =
          ⟨c.val, by omega⟩ from Fin.ext (by dsimp; omega)] at hzeq
      rw [hzeq]
  have hzR : -z ⟨d.val + 1, by omega⟩ ≤
      if b ∉ I then -lam else if b.val = n - 1 then 0 else lam := by
    by_cases hbI : b ∈ I
    · have hdb_eq : d = b := le_antisymm hdb (Finset.mem_Icc.mp hbI).2
      rw [ite_eq_right (not_not.mpr hbI)]
      split_ifs with hbn
      · have hdz : (⟨d.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; have hb_lt := b.isLt; rw [hdb_eq, hbn]; omega
        rw [hdz, hzn, neg_zero]
      · have hd_lt : d.val < n - 1 := by
          have hb_lt := b.isLt; rw [hdb_eq]; omega
        have hk := (hz_edge ⟨d.val, hd_lt⟩).1
        exact neg_le.mpr (by linarith [(abs_le.mp hk).1])
    · rw [ite_eq_left hbI]
      have hdb_lt : d < b := lt_of_le_of_ne hdb (fun h ↦ hbI (Finset.mem_Icc.mpr ⟨h ▸ hcd,
        h ▸ le_rfl⟩))
      have hb_lt := b.isLt
      have hd1_lt : d.val + 1 < n := lt_of_le_of_lt hdb_lt hb_lt
      let dn : Fin n := ⟨d.val + 1, hd1_lt⟩
      have hdn_gt : d < dn := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hdb_val : d.val < b.val := hdb_lt
      have hdnb : dn ≤ b := Fin.le_def.mpr (by dsimp [dn]; omega)
      have hdnJ : dn ∈ J := mem_of_mem_discreteIntervals hJ hd_mem.1 (Finset.max'_mem J hJne)
        hdn_gt.le hdnb
      have hdn_not : dn ∉ SR := fun hm ↦ not_lt.mpr (SR.le_max' dn hm) hdn_gt
      rw [mem_filter] at hdn_not; push Not at hdn_not
      obtain ⟨u, hiu, hudn, hlt⟩ := hdn_not hdnJ (hi_le_d.trans hdn_gt.le)
      have hu_gt : d.val < u.val :=
        by_contra fun hle ↦ hlt.not_ge (hd_mem.2.2 u hiu (not_lt.mp hle))
      have hu_eq : u = dn := le_antisymm hudn (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hu_gt))
      have hgap : θhat ⟨(⟨d.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ <
          θhat ⟨(⟨d.val, by omega⟩ : Fin (n - 1)).val, by omega⟩ := by
        have hdn_lt_d : θhat dn < θhat d :=
          (hu_eq ▸ hlt).trans_le (hd_mem.2.2 d hi_le_d le_rfl)
        exact hdn_lt_d
      have hzeq := (hz_edge ⟨d.val, by omega⟩).2.1 hgap
      rw [show (⟨(⟨d.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin (n + 1)) =
          ⟨d.val + 1, by omega⟩ from Fin.ext rfl] at hzeq
      rw [hzeq]
  have hcoeff := intervalCoeff_eq_endpoint_sum hI_int hJ hIJ hJne
  have hbound : z ⟨c.val, by omega⟩ - z ⟨d.val + 1, by omega⟩ ≤
      -(2 * lam) * intervalCoeff I J := by
    rw [hcoeff]
    have hL : (if a ∉ I then -lam else if a.val = 0 then 0 else lam) =
        -(2 * lam) * (if a ∉ I then (1 / 2 : ℝ) else if a.val = 0 then 0 else -1 / 2) := by
      split_ifs <;> ring
    have hR : (if b ∉ I then -lam else if b.val = n - 1 then 0 else lam) =
        -(2 * lam) * (if b ∉ I then (1 / 2 : ℝ) else if b.val = n - 1 then 0 else -1 / 2) := by
      split_ifs <;> ring
    change z ⟨c.val, by omega⟩ ≤ _ at hzL
    change -z ⟨d.val + 1, by omega⟩ ≤ _ at hzR
    linarith
  have hsum_theta : (I.card : ℝ) * θhat i ≤ ∑ u ∈ I, θhat u := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hmem := Finset.mem_Icc.mp hu
    exact (le_total u i).elim (hc_mem.2.2 u hmem.1) (fun h ↦ hd_mem.2.2 u h hmem.2)
  have hident := hz_sum c d hcd
  have hle_mean : θhat i ≤ localMean I y - 2 * lam * intervalCoeff I J / (I.card : ℝ) := by
    have hcard_pos : (0 : ℝ) < (I.card : ℝ) :=
      Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI_int)
    rw [localMean_def, ← sub_div, le_div_iff₀ hcard_pos]
    change ∑ u ∈ I, θhat u = ∑ u ∈ I, y u - (z ⟨d.val + 1, by omega⟩ - z ⟨c.val, by omega⟩)
      at hident
    linarith
  exact hle_mean.trans (Finset.le_sup'
    (fun K ↦ localMean K y - 2 * lam * intervalCoeff K J / (K.card : ℝ)) hI_sub)

/-- Upper bound half of Theorem `thm:ptwiseformula` (`\label{thm:ptwiseformula}`): any univariate
TVD minimizer is bounded pointwise above by `minmaxUpper 0 lam y i` (`0 ≤ lam`). -/
theorem isTvdMinimizer_le_minmaxUpper {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hlam : 0 ≤ lam) (hmin : IsTvdMinimizer y lam θhat) (i : Fin n) :
    θhat i ≤ minmaxUpper 0 lam y i := by
  rw [minmaxUpper_def]
  refine Finset.le_inf' (intervalsContaining_nonempty i) _ fun J hJ ↦ ?_
  obtain ⟨hJd, hiJ⟩ := mem_intervalsContaining.mp hJ
  rw [minmaxInnerMax_zero_eq lam y hiJ]
  exact isTvdMinimizer_le_local_max hlam hmin hJd hiJ

/-- Equality half of Theorem `thm:ptwiseformula` (`\label{thm:ptwiseformula}`): for any
univariate TVD minimizer, `minmaxUpper 0 lam y i ≤ θhat i` (`0 ≤ lam`). -/
theorem minmaxUpper_le_isTvdMinimizer {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hlam : 0 ≤ lam) (hmin : IsTvdMinimizer y lam θhat) (i : Fin n) :
    minmaxUpper 0 lam y i ≤ θhat i := by
  classical
  obtain ⟨z, hz0, hzn, hz_edge, hz_sum⟩ := exists_interval_identity hlam hmin
  let VL := Finset.univ.filter fun v : Fin n ↦ v ≤ i ∧ ∀ u, v ≤ u → u ≤ i → θhat u ≤ θhat i
  let VR := Finset.univ.filter fun v : Fin n ↦ i ≤ v ∧ ∀ u, i ≤ u → u ≤ v → θhat u ≤ θhat i
  have hiL : i ∈ VL :=
    mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ h1 h2 ↦ (le_antisymm h2 h1) ▸ le_rfl⟩
  have hiR : i ∈ VR :=
    mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ h1 h2 ↦ (le_antisymm h1 h2) ▸ le_rfl⟩
  let a : Fin n := VL.min' ⟨i, hiL⟩
  let b : Fin n := VR.max' ⟨i, hiR⟩
  have ha_mem := (mem_filter.mp (VL.min'_mem ⟨i, hiL⟩)).2
  have hb_mem := (mem_filter.mp (VR.max'_mem ⟨i, hiR⟩)).2
  have ha_le_i : a ≤ i := ha_mem.1
  have hi_le_b : i ≤ b := hb_mem.1
  have hab : a ≤ b := ha_le_i.trans hi_le_b
  let J : Finset (Fin n) := Finset.Icc a b
  have hJ_int : J ∈ discreteIntervals n := Icc_mem_discreteIntervals hab
  have hiJ : i ∈ J := Finset.mem_Icc.mpr ⟨ha_le_i, hi_le_b⟩
  have hJ_mem : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ_int, hiJ⟩
  have hJne : J.Nonempty := ⟨i, hiJ⟩
  have hJ_min : J.min' hJne = a := min'_Icc_fin hab
  have hJ_max : J.max' hJne = b := max'_Icc_fin hab
  have ha_sat : 0 < a.val → z ⟨a.val, by omega⟩ = lam := fun ha_pos ↦ by
    let ap : Fin n := ⟨a.val - 1, by omega⟩
    have hap_lt : ap < a := Fin.mk_lt_mk.mpr (Nat.sub_lt ha_pos Nat.one_pos)
    have hap_not : ap ∉ VL := fun hm ↦ not_lt.mpr (VL.min'_le ap hm) hap_lt
    rw [mem_filter] at hap_not; push Not at hap_not
    obtain ⟨u, hapu, hui, hlt⟩ := hap_not (Finset.mem_univ _) (hap_lt.le.trans ha_le_i)
    have hu_lt : u.val < a.val :=
      by_contra fun hge ↦ hlt.not_ge (ha_mem.2 u (not_lt.mp hge) hui)
    have hu_eq : u = ap := le_antisymm (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hu_lt)) hapu
    have hgap : θhat ⟨(⟨a.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ <
        θhat ⟨(⟨a.val - 1, by omega⟩ : Fin (n - 1)).val, by omega⟩ := by
      have ha_lt_ap : θhat a < θhat ap := (ha_mem.2 a le_rfl ha_le_i).trans_lt (hu_eq ▸ hlt)
      convert ha_lt_ap using 2; exact Fin.ext (by dsimp; omega)
    have hzeq := (hz_edge ⟨a.val - 1, by omega⟩).2.1 hgap
    rwa [show (⟨(⟨a.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin (n + 1)) =
        ⟨a.val, by omega⟩ from Fin.ext (by dsimp; omega)] at hzeq
  have hb_sat : b.val + 1 < n → z ⟨b.val + 1, by omega⟩ = -lam := fun hb_lt ↦ by
    let bn : Fin n := ⟨b.val + 1, hb_lt⟩
    have hbn_gt : b < bn := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    have hbn_not : bn ∉ VR := fun hm ↦ not_lt.mpr (VR.le_max' bn hm) hbn_gt
    rw [mem_filter] at hbn_not; push Not at hbn_not
    obtain ⟨u, hiu, hubn, hlt⟩ := hbn_not (Finset.mem_univ _) (hi_le_b.trans hbn_gt.le)
    have hu_gt : b.val < u.val :=
      by_contra fun hle ↦ hlt.not_ge (hb_mem.2 u hiu (not_lt.mp hle))
    have hu_eq : u = bn := le_antisymm hubn (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hu_gt))
    have hgap : θhat ⟨(⟨b.val, by omega⟩ : Fin (n - 1)).val, by omega⟩ <
        θhat ⟨(⟨b.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
      (hb_mem.2 b hi_le_b le_rfl).trans_lt (hu_eq ▸ hlt)
    exact (hz_edge ⟨b.val, by omega⟩).2.2 hgap
  rw [minmaxUpper_def]
  refine (Finset.inf'_le _ hJ_mem).trans ?_
  rw [minmaxInnerMax_zero_eq lam y hiJ]
  refine Finset.sup'_le (subintervalsContaining_nonempty hiJ) _ fun I hI ↦ ?_
  obtain ⟨hI_int, _, hIJ⟩ := mem_subintervalsContaining.mp hI
  have hIne := nonempty_of_mem_discreteIntervals hI_int
  let c : Fin n := I.min' hIne
  let d : Fin n := I.max' hIne
  have hcd : c ≤ d := Finset.min'_le I d (Finset.max'_mem I hIne)
  have hI_eq : I = Finset.Icc c d := eq_Icc_min'_max' hI_int
  have hac : a ≤ c := (Finset.mem_Icc.mp (hIJ (Finset.min'_mem I hIne))).1
  have hdb : d ≤ b := (Finset.mem_Icc.mp (hIJ (Finset.max'_mem I hIne))).2
  have hzL : (if J.min' hJne ∉ I then -lam else if (J.min' hJne).val = 0 then 0 else lam) ≤
      z ⟨c.val, by omega⟩ := by
    rw [hJ_min]
    by_cases haI : a ∈ I
    · have hca : c = a := le_antisymm (Finset.min'_le I a haI) hac
      rw [ite_eq_right (not_not.mpr haI)]
      split_ifs with ha0
      · have hcz : (⟨c.val, by omega⟩ : Fin (n + 1)) = 0 :=
          Fin.ext (by dsimp [Fin.val_zero]; rw [hca]; exact ha0)
        rw [hcz, hz0]
      · rw [show (⟨c.val, by omega⟩ : Fin (n + 1)) = ⟨a.val, by omega⟩ from
            Fin.ext (by dsimp; rw [hca]),
          ha_sat (Nat.pos_of_ne_zero ha0)]
    · rw [ite_eq_left haI]
      have hac_lt : a < c := lt_of_le_of_ne hac (fun h ↦ haI (h ▸ Finset.min'_mem I hIne))
      have hc_pos : 0 < c.val := lt_of_le_of_lt (Nat.zero_le a.val) hac_lt
      have hc_lt : c.val < n := c.isLt
      have hk := (hz_edge ⟨c.val - 1, by omega⟩).1
      rw [show (⟨(⟨c.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin (n + 1)) =
          ⟨c.val, by omega⟩ from Fin.ext (by dsimp; omega)] at hk
      exact (abs_le.mp hk).1
  have hzR : (if J.max' hJne ∉ I then -lam else if (J.max' hJne).val = n - 1 then 0 else lam) ≤
      -z ⟨d.val + 1, by omega⟩ := by
    rw [hJ_max]
    by_cases hbI : b ∈ I
    · have hdb_eq : d = b := le_antisymm hdb (Finset.le_max' I b hbI)
      rw [ite_eq_right (not_not.mpr hbI)]
      split_ifs with hbn
      · have hdz : (⟨d.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; have hb_lt := b.isLt; rw [hdb_eq, hbn]; omega
        rw [hdz, hzn, neg_zero]
      · have hb_lt : b.val + 1 < n := by have := b.isLt; omega
        rw [show (⟨d.val + 1, by omega⟩ : Fin (n + 1)) = ⟨b.val + 1, by omega⟩ from
            Fin.ext (by dsimp; rw [hdb_eq]),
          hb_sat hb_lt, neg_neg]
    · rw [ite_eq_left hbI]
      have hdb_lt : d < b := lt_of_le_of_ne hdb (fun h ↦ hbI (h ▸ Finset.max'_mem I hIne))
      have hd_lt : d.val < n - 1 := by
        have hb_lt := b.isLt; change d.val < b.val at hdb_lt; omega
      have hk := (hz_edge ⟨d.val, hd_lt⟩).1
      exact le_neg.mpr (by linarith [(abs_le.mp hk).2])
  have hcoeff := intervalCoeff_eq_endpoint_sum hI_int hJ_int hIJ hJne
  have hbound : -(2 * lam) * intervalCoeff I J ≤
      z ⟨c.val, by omega⟩ - z ⟨d.val + 1, by omega⟩ := by
    rw [hcoeff]
    have hL : (if J.min' hJne ∉ I then -lam else if (J.min' hJne).val = 0 then 0 else lam) =
        -(2 * lam) * (if J.min' hJne ∉ I then (1 / 2 : ℝ) else
          if (J.min' hJne).val = 0 then 0 else -1 / 2) := by
      split_ifs <;> ring
    have hR : (if J.max' hJne ∉ I then -lam else if (J.max' hJne).val = n - 1 then 0 else lam) =
        -(2 * lam) * (if J.max' hJne ∉ I then (1 / 2 : ℝ) else
          if (J.max' hJne).val = n - 1 then 0 else -1 / 2) := by
      split_ifs <;> ring
    linarith
  have hsum_theta : ∑ u ∈ I, θhat u ≤ (I.card : ℝ) * θhat i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hmem := Finset.mem_Icc.mp (hIJ hu)
    exact (le_total u i).elim (ha_mem.2 u hmem.1) (fun h ↦ hb_mem.2 u h hmem.2)
  have hident := hz_sum c d hcd
  rw [← hI_eq] at hident
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI_int)
  rw [localMean_def, ← sub_div, div_le_iff₀ hcard_pos]
  linarith

/-- Min-max representation of `tvdMinimizer y lam` (`0 ≤ lam`). -/
theorem tvdMinimizer_eq_minmaxUpper_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin n) : minmaxUpper 0 lam y i = tvdMinimizer y lam i :=
  le_antisymm
    (minmaxUpper_le_isTvdMinimizer hlam (isTvdMinimizer_tvdMinimizer y hlam) i)
    (isTvdMinimizer_le_minmaxUpper hlam (isTvdMinimizer_tvdMinimizer y hlam) i)

/-- Max-min representation of `tvdMinimizer y lam` (`0 ≤ lam`), via negation symmetry. -/
theorem minmaxLower_zero_eq_tvdMinimizer {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin n) : minmaxLower 0 lam y i = tvdMinimizer y lam i := by
  rw [minmaxLower_eq_neg_minmaxUpper_neg, tvdMinimizer_eq_minmaxUpper_zero (-y) hlam i,
    tvdMinimizer_neg y hlam, PiLp.neg_apply, neg_neg]

/-- Theorem `thm:ptwiseformula` (`\label{thm:ptwiseformula}`): exact pointwise max-min and
min-max representation of the univariate TVD estimator `tvdMinimizer y lam` (`0 ≤ lam`). -/
theorem thm_ptwiseformula {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ i : Fin n, minmaxLower 0 lam y i = tvdMinimizer y lam i ∧
      tvdMinimizer y lam i = minmaxUpper 0 lam y i :=
  fun i ↦ ⟨minmaxLower_zero_eq_tvdMinimizer y hlam i,
    (tvdMinimizer_eq_minmaxUpper_zero y hlam i).symm⟩

/-- Explicit local-average form (`\eqref{eq:fldefn}`) of Theorem `thm:ptwiseformula` for
`tvdMinimizer y lam` (`0 ≤ lam`). -/
theorem tvdMinimizer_pointwise_formula {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin n) :
    (intervalsContaining i).sup' (intervalsContaining_nonempty i)
        (fun J ↦ if h : i ∈ J then
          (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
            fun I ↦ localMean I y + 2 * lam * intervalCoeff I J / (I.card : ℝ)
        else 0) = tvdMinimizer y lam i ∧
      tvdMinimizer y lam i =
        (intervalsContaining i).inf' (intervalsContaining_nonempty i)
          (fun J ↦ if h : i ∈ J then
            (subintervalsContaining i J).sup' (subintervalsContaining_nonempty h)
              fun I ↦ localMean I y - 2 * lam * intervalCoeff I J / (I.card : ℝ)
          else 0) := by
  obtain ⟨hlo, hhi⟩ := thm_ptwiseformula y hlam i
  rw [minmaxLower_def] at hlo
  rw [minmaxUpper_def] at hhi
  refine ⟨(Finset.sup'_congr (intervalsContaining_nonempty i) rfl fun J hJ ↦ by
      have hi := (mem_intervalsContaining.mp hJ).2
      rw [dite_eq_left hi, minmaxInnerMin_zero_eq lam y hi]).symm.trans hlo,
    hhi.trans (Finset.inf'_congr (intervalsContaining_nonempty i) rfl fun J hJ ↦ by
      have hi := (mem_intervalsContaining.mp hJ).2
      rw [dite_eq_left hi, minmaxInnerMax_zero_eq lam y hi])⟩

/-- Any univariate TVD minimizer with parameter `lam ≥ 0` satisfies `IsMinmaxTrendFilter 0 lam`. -/
theorem isMinmaxTrendFilter_zero_of_isTvdMinimizer {n : ℕ}
    {y θhat : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : IsTvdMinimizer y lam θhat) : IsMinmaxTrendFilter 0 lam y θhat := by
  rw [isMinmaxTrendFilter_iff]
  intro i
  rw [eq_tvdMinimizer_of_isTvdMinimizer hlam hmin]
  obtain ⟨hlo, hhi⟩ := thm_ptwiseformula y hlam i
  exact ⟨hlo.le, hhi.le⟩

/-- `tvdMinimizer y lam` satisfies `IsMinmaxTrendFilter 0 lam y` when `0 ≤ lam`. -/
theorem isMinmaxTrendFilter_zero_tvdMinimizer {n : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinmaxTrendFilter 0 lam y (tvdMinimizer y lam) :=
  isMinmaxTrendFilter_zero_of_isTvdMinimizer hlam (isTvdMinimizer_tvdMinimizer y hlam)

end PointwiseFormula

end Papers.arxiv_2410_03041

end
