module

/- Source paper attribution (adapted work):
   Adapted from: Heinz H. Bauschke and Yuan Gao,
   "On a result by Baillon, Bruck, and Reich", arXiv:2404.04402 (2024-04-05),
   https://arxiv.org/abs/2404.04402. Copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0). Modifications:
   AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_04402.Basic

/-!
# Section 2 and Section 1 Main Convergence Theorem (`arxiv-2404.04402`)

This module formalizes Section 2 (`\label{s:main}`) and Theorem `\label{t:main}` of
Heinz H. Bauschke and Yuan Gao, *"On a result by Baillon, Bruck, and Reich"* (`arXiv:2404.04402`,
2024-04-05):

- **Pointwise optimal step size (`\label{p:1228}`)**: `pointwiseOptimalStep R x := ⟪x, x - R x⟫_ℝ /
  ‖x - R x‖ ^ 2`, its lower bound `1 / 2 ≤ pointwiseOptimalStep R x` for `x ∉ Fix R`, the interval
  inclusion `[ε, 1 - ε] ⊆ [ε, 2 * λ_x - ε]`, and the norm ordering
  `‖T_{λ_x} x‖ ≤ ‖T_λ x‖ ≤ ‖T_ε x‖` (`proposition_2_1`, holding for all `ε ≤ 1 / 2`).
- **Critical upper parameter (`\label{e:olam}`)** and **Corollary (`\label{c:1228}`)**:
  `criticalParam R := sInf (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R))`,
  `one_half_le_criticalParam`, and `norm_relaxedOp_le_of_mem_Icc` (`‖T_λ x‖ ≤ ‖T_μ x‖` for
  `μ ≤ 1 / 2`, `λ ∈ [μ, 2 * \overline{λ} - μ]`, `x : X`), combined in `corollary_2_2`.
- **Commutativity (`\label{l:1228}`)** and **composed-operator monotonicity (`\label{p:1229}`)**:
  `relaxedOp_comp_comm`, `relaxedOpComp`, and `norm_relaxedOpComp_sub_le`
  (`‖T_{λ_n} ... T_{λ_0} x₀ - y‖ ≤ ‖T_{μ_n} ... T_{μ_0} x₀ - y‖`).
- **Main theorem (`\label{t:mainagain}`, `\label{t:main}`)**:
  - `main_theorem_ne_id` (`\label{t:mainagain}`, `R ≠ id`),
  - `main_theorem` and `main_theorem_linear` (`\label{t:main}`, for *every* linear nonexpansive
    `R`, handling `R = id` directly and `R ≠ id` via `main_theorem_ne_id`).

## Main declarations

- `pointwiseOptimalStep`, `pointwiseOptimalStep_def`, `one_half_le_pointwiseOptimalStep`,
  `proposition_2_1`
- `criticalParam`, `criticalParam_def`, `one_half_le_criticalParam`, `criticalParam_le_of_notMem`,
  `norm_relaxedOp_le_of_mem_Icc`, `corollary_2_2`
- `relaxedOp_comp_comm`, `relaxedOpComp`, `relaxedOpComp_def`, `relaxedOpComp_zero`,
  `relaxedOpComp_succ`, `relaxedSeq_succ_eq_relaxedOpComp`, `norm_relaxedOpComp_sub_le`
- `main_theorem_ne_id`, `main_theorem`, `main_theorem_linear`

## Source correspondence

Anchored to `short.tex`:
- Proposition 2.1: `pointwiseOptimalStep`, `one_half_le_pointwiseOptimalStep`, `proposition_2_1`
- Equation (15): `criticalParam`
- Corollary 2.2: `one_half_le_criticalParam`, `norm_relaxedOp_le_of_mem_Icc`, `corollary_2_2`
- Lemma 2.3: `relaxedOp_comp_comm`
- Proposition 2.4: `norm_relaxedOpComp_sub_le`
- Theorem 2.5: `main_theorem_ne_id`
- Theorem 1.3: `main_theorem`, `main_theorem_linear`
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_04402

section PointwiseStepAndCriticalParam

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pointwise optimal relaxation step size `⟪x, x - R x⟫_ℝ / ‖x - R x‖ ^ 2`
in a real inner product space (`\label{p:1228}`). Returns `0` when `x - R x = 0`
(`x ∈ Function.fixedPoints R`); theorems using `pointwiseOptimalStep` assume
`x ∉ Function.fixedPoints R` (so `‖x - R x‖ ^ 2 > 0`). -/
noncomputable def pointwiseOptimalStep (R : X → X) (x : X) : ℝ :=
  ⟪x, x - R x⟫_ℝ / ‖x - R x‖ ^ 2

/-- Definitional equality for `pointwiseOptimalStep`. -/
theorem pointwiseOptimalStep_def (R : X → X) (x : X) :
    pointwiseOptimalStep R x = ⟪x, x - R x⟫_ℝ / ‖x - R x‖ ^ 2 := rfl

/-- Quadratic norm identity for `relaxedOp R lam x` in a real inner product space when
`x ∉ Function.fixedPoints R`, completing the square around `pointwiseOptimalStep R x`. -/
theorem norm_sq_relaxedOp_eq {R : X → X} {x : X} (hx : x ∉ Function.fixedPoints R) (lam : ℝ) :
    ‖relaxedOp R lam x‖ ^ 2 =
      ‖x - R x‖ ^ 2 * (lam - pointwiseOptimalStep R x) ^ 2 +
        (‖x‖ ^ 2 - ⟪x, x - R x⟫_ℝ ^ 2 / ‖x - R x‖ ^ 2) := by
  have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
  have hnorm_pos : 0 < ‖x - R x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hnorm_ne : ‖x - R x‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  have hT : relaxedOp R lam x = x - lam • (x - R x) := by
    rw [relaxedOp_apply, sub_smul, one_smul, smul_sub]
    abel
  rw [hT, norm_sub_sq_real x (lam • (x - R x)), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [pointwiseOptimalStep_def]
  field_simp [hnorm_ne]
  ring

/-- In a real inner product space, for a linear nonexpansive map `R : X → X` and
`x ∉ Function.fixedPoints R`, `1 / 2 ≤ pointwiseOptimalStep R x`. -/
theorem one_half_le_pointwiseOptimalStep {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) {x : X} (hx : x ∉ Function.fixedPoints R) :
    (1 / 2 : ℝ) ≤ pointwiseOptimalStep R x := by
  have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
  have hnorm_pos : 0 < ‖x - R x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hR0 : R 0 = 0 := hRlin.map_zero
  have hRx_le : ‖R x‖ ≤ ‖x‖ := by
    have hd := hR.dist_le_mul x 0
    simpa [hR0, dist_zero_right, NNReal.coe_one, one_mul] using hd
  have hsq_nonneg : 0 ≤ ‖x‖ ^ 2 - ‖R x‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hRx_le 2)
  have hid : ‖x‖ ^ 2 - ‖R x‖ ^ 2 = 2 * ⟪x, x - R x⟫_ℝ - ‖x - R x‖ ^ 2 := by
    rw [norm_sub_sq_real x (R x)]
    have h1 : ⟪x, x - R x⟫_ℝ = ‖x‖ ^ 2 - ⟪x, R x⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hge : ‖x - R x‖ ^ 2 ≤ 2 * ⟪x, x - R x⟫_ℝ := by linarith
  rw [pointwiseOptimalStep_def, le_div_iff₀ hnorm_pos]
  linarith

/-- For a linear nonexpansive operator `R : X → X` on a real inner product space,
`x ∉ Function.fixedPoints R`, and `ε ≤ 1 / 2`, the interval inclusion
`Set.Icc ε (1 - ε) ⊆ Set.Icc ε (2 * pointwiseOptimalStep R x - ε)` holds, and for every
`lam ∈ Set.Icc ε (2 * pointwiseOptimalStep R x - ε)`,
`‖relaxedOp R (pointwiseOptimalStep R x) x‖ ≤ ‖relaxedOp R lam x‖ ≤ ‖relaxedOp R ε x‖`
(`\label{p:1228}`). -/
theorem proposition_2_1 {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    {x : X} (hx : x ∉ Function.fixedPoints R) {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    Set.Icc ε (1 - ε) ⊆ Set.Icc ε (2 * pointwiseOptimalStep R x - ε) ∧
      ∀ lam ∈ Set.Icc ε (2 * pointwiseOptimalStep R x - ε),
        ‖relaxedOp R (pointwiseOptimalStep R x) x‖ ≤ ‖relaxedOp R lam x‖ ∧
          ‖relaxedOp R lam x‖ ≤ ‖relaxedOp R ε x‖ := by
  have hlamx := one_half_le_pointwiseOptimalStep hRlin hR hx
  refine ⟨fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩, fun lam hlam ↦ ?_⟩
  have hε_le_lamx : ε ≤ pointwiseOptimalStep R x := hε1.trans hlamx
  have hnorm_nonneg : 0 ≤ ‖x - R x‖ ^ 2 := sq_nonneg _
  have hleft_sq : ‖relaxedOp R (pointwiseOptimalStep R x) x‖ ^ 2 ≤ ‖relaxedOp R lam x‖ ^ 2 := by
    rw [norm_sq_relaxedOp_eq hx (pointwiseOptimalStep R x), norm_sq_relaxedOp_eq hx lam]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    have hnonneg : 0 ≤ ‖x - R x‖ ^ 2 * (lam - pointwiseOptimalStep R x) ^ 2 :=
      mul_nonneg hnorm_nonneg (sq_nonneg _)
    linarith
  have hright_sq : ‖relaxedOp R lam x‖ ^ 2 ≤ ‖relaxedOp R ε x‖ ^ 2 := by
    rw [norm_sq_relaxedOp_eq hx lam, norm_sq_relaxedOp_eq hx ε]
    have hdist_sq : (lam - pointwiseOptimalStep R x) ^ 2 ≤ (ε - pointwiseOptimalStep R x) ^ 2 := by
      have h1 : lam - pointwiseOptimalStep R x ≤ pointwiseOptimalStep R x - ε := by
        linarith [hlam.2]
      have h2 : -(pointwiseOptimalStep R x - ε) ≤ lam - pointwiseOptimalStep R x := by
        linarith [hlam.1]
      have habs : |lam - pointwiseOptimalStep R x| ≤ |ε - pointwiseOptimalStep R x| := by
        rw [abs_le, abs_of_nonpos (sub_nonpos.mpr hε_le_lamx), neg_sub]
        exact ⟨h2, h1⟩
      exact sq_le_sq.mpr habs
    have hmul : ‖x - R x‖ ^ 2 * (lam - pointwiseOptimalStep R x) ^ 2 ≤
        ‖x - R x‖ ^ 2 * (ε - pointwiseOptimalStep R x) ^ 2 :=
      mul_le_mul_of_nonneg_left hdist_sq hnorm_nonneg
    linarith
  exact ⟨(abs_le_of_sq_le_sq' hleft_sq (norm_nonneg _)).2,
    (abs_le_of_sq_le_sq' hright_sq (norm_nonneg _)).2⟩

/-- The critical threshold `\overline{λ}_R := inf_{x ∈ X \ Fix R} λ_x` (`\label{e:olam}`).
Note: `sInf` on `ℝ` is only meaningful when `R ≠ id` so `Set.univ \ Fix R` is nonempty (bounded
below by `1 / 2` for linear nonexpansive `R`). -/
noncomputable def criticalParam (R : X → X) : ℝ :=
  sInf (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R))

/-- Definitional equality for `criticalParam`. -/
theorem criticalParam_def (R : X → X) :
    criticalParam R = sInf (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R)) := rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- When `R ≠ id`, the domain `Set.univ \ Function.fixedPoints R` is nonempty. -/
theorem exists_not_mem_fixedPoints_of_ne_id {R : X → X} (hRne : R ≠ id) :
    ∃ x : X, x ∉ Function.fixedPoints R := by
  by_contra h
  push Not at h
  apply hRne
  ext x
  exact h x

/-- For linear nonexpansive `R : X → X` with `R ≠ id`, `1 / 2 ≤ criticalParam R`. -/
theorem one_half_le_criticalParam {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    (hRne : R ≠ id) : (1 / 2 : ℝ) ≤ criticalParam R := by
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_fixedPoints_of_ne_id hRne
  have hne : (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R)).Nonempty :=
    ⟨pointwiseOptimalStep R x₀, x₀, ⟨mem_univ x₀, hx₀⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  exact one_half_le_pointwiseOptimalStep hRlin hR hx

/-- Upper bound `criticalParam R ≤ pointwiseOptimalStep R x` for any `x ∉ Fix R`. -/
theorem criticalParam_le_of_notMem {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    {x : X} (hx : x ∉ Function.fixedPoints R) :
    criticalParam R ≤ pointwiseOptimalStep R x := by
  have hbdd : BddBelow (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R)) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact one_half_le_pointwiseOptimalStep hRlin hR hy
  exact csInf_le hbdd ⟨x, ⟨mem_univ x, hx⟩, rfl⟩

/-- For a linear nonexpansive operator `R : X → X` on a real inner product space, `mu ≤ 1 / 2`,
`lam ∈ Set.Icc mu (2 * criticalParam R - mu)`, and any `x : X`,
`‖relaxedOp R lam x‖ ≤ ‖relaxedOp R mu x‖`. (When `R ≠ id`, `1 / 2 ≤ criticalParam R` by
`one_half_le_criticalParam`, so the interval is nonempty.) -/
theorem norm_relaxedOp_le_of_mem_Icc {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    {mu lam : ℝ} (hmu1 : mu ≤ 1 / 2)
    (hlam : lam ∈ Set.Icc mu (2 * criticalParam R - mu)) (x : X) :
    ‖relaxedOp R lam x‖ ≤ ‖relaxedOp R mu x‖ := by
  by_cases hx : x ∈ Function.fixedPoints R
  · rw [relaxedOp_eq_self_of_isFixedPt hx lam, relaxedOp_eq_self_of_isFixedPt hx mu]
  · have hcrit : criticalParam R ≤ pointwiseOptimalStep R x :=
      criticalParam_le_of_notMem hRlin hR hx
    have hlam' : lam ∈ Set.Icc mu (2 * pointwiseOptimalStep R x - mu) :=
      ⟨hlam.1, hlam.2.trans (by linarith)⟩
    exact ((proposition_2_1 hRlin hR hx hmu1).2 lam hlam').2

/-- For a linear nonexpansive operator `R : X → X` on a real inner product space with `R ≠ id`,
`1 / 2 ≤ criticalParam R`, and for all `mu ∈ Set.Ioc 0 (1 / 2)`,
`lam ∈ Set.Icc mu (2 * criticalParam R - mu)`, and `x : X`,
`‖relaxedOp R lam x‖ ≤ ‖relaxedOp R mu x‖` (`\label{c:1228}`). -/
theorem corollary_2_2 {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    (hRne : R ≠ id) :
    (1 / 2 : ℝ) ≤ criticalParam R ∧
      ∀ mu ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ lam ∈ Set.Icc mu (2 * criticalParam R - mu),
        ∀ x : X, ‖relaxedOp R lam x‖ ≤ ‖relaxedOp R mu x‖ :=
  ⟨one_half_le_criticalParam hRlin hR hRne,
    fun _ hmu _ hlam x ↦ norm_relaxedOp_le_of_mem_Icc hRlin hR hmu.2 hlam x⟩

end PointwiseStepAndCriticalParam

section CompositionAndMain

variable {X : Type*}

section CompDef

variable [AddCommGroup X] [Module ℝ X]

/-- **Lemma (`\label{l:1228}`)**: for any `lam, mu : ℝ` and linear `R : X → X`,
`T_{lam, R} ∘ T_{mu, R} = T_{mu, R} ∘ T_{lam, R}`. -/
theorem relaxedOp_comp_comm {R : X → X} (hRlin : IsLinearMap ℝ R) (lam mu : ℝ) :
    relaxedOp R lam ∘ relaxedOp R mu = relaxedOp R mu ∘ relaxedOp R lam :=
  relaxedOp_comm_of_isLinearMap hRlin lam mu

/-- Left-composed finite product `T_{lam n} ∘ ⋯ ∘ T_{lam 0}` applied to `x` (`\label{p:1229}`). -/
def relaxedOpComp (R : X → X) (lam : ℕ → ℝ) : ℕ → X → X
  | 0 => relaxedOp R (lam 0)
  | n + 1 => relaxedOp R (lam (n + 1)) ∘ relaxedOpComp R lam n

/-- Definitional equation for `relaxedOpComp`. -/
theorem relaxedOpComp_def (R : X → X) (lam : ℕ → ℝ) :
    ∀ n : ℕ, relaxedOpComp R lam n =
      match n with
      | 0 => relaxedOp R (lam 0)
      | k + 1 => relaxedOp R (lam (k + 1)) ∘ relaxedOpComp R lam k
  | 0 => rfl
  | _ + 1 => rfl

/-- Base case `relaxedOpComp R lam 0 x = relaxedOp R (lam 0) x`. -/
@[simp, grind =]
theorem relaxedOpComp_zero (R : X → X) (lam : ℕ → ℝ) (x : X) :
    relaxedOpComp R lam 0 x = relaxedOp R (lam 0) x := rfl

/-- Recursive step
`relaxedOpComp R lam (n + 1) x = relaxedOp R (lam (n + 1)) (relaxedOpComp R lam n x)`. -/
@[simp, grind =]
theorem relaxedOpComp_succ (R : X → X) (lam : ℕ → ℝ) (n : ℕ) (x : X) :
    relaxedOpComp R lam (n + 1) x = relaxedOp R (lam (n + 1)) (relaxedOpComp R lam n x) := rfl

/-- Relation between `relaxedSeq` and `relaxedOpComp`: `x_{n+1} = T_{lam n} ⋯ T_{lam 0} x₀`. -/
theorem relaxedSeq_succ_eq_relaxedOpComp (R : X → X) (lam : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    relaxedSeq R lam x₀ (n + 1) = relaxedOpComp R lam n x₀ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [relaxedSeq_succ, relaxedOpComp_succ, ih]

/-- Commuting a trailing `T_{c}` factor past `relaxedOpComp R lam n` when `R` is linear. -/
theorem relaxedOp_comp_relaxedOpComp {R : X → X} (hRlin : IsLinearMap ℝ R) (lam : ℕ → ℝ)
    (c : ℝ) (n : ℕ) (x : X) :
    relaxedOp R c (relaxedOpComp R lam n x) = relaxedOpComp R lam n (relaxedOp R c x) := by
  induction n generalizing x with
  | zero =>
    exact congrFun (relaxedOp_comm_of_isLinearMap hRlin c (lam 0)) x
  | succ k ih =>
    rw [relaxedOpComp_succ, relaxedOpComp_succ]
    have h1 := congrFun (relaxedOp_comm_of_isLinearMap hRlin c (lam (k + 1)))
      (relaxedOpComp R lam k x)
    dsimp only [Function.comp_apply] at h1
    rw [h1, ih x]

/-- For linear `R` and `y ∈ Fix R`,
`relaxedOpComp R lam n x - y = relaxedOpComp R lam n (x - y)`. -/
theorem relaxedOpComp_sub_fixedPt {R : X → X} (hRlin : IsLinearMap ℝ R) (lam : ℕ → ℝ)
    (n : ℕ) (x : X) {y : X} (hy : y ∈ Function.fixedPoints R) :
    relaxedOpComp R lam n x - y = relaxedOpComp R lam n (x - y) := by
  induction n with
  | zero => exact relaxedOp_sub_fixedPt_of_isLinearMap hRlin (lam 0) hy
  | succ k ih =>
    rw [relaxedOpComp_succ, relaxedOpComp_succ, relaxedOp_sub_fixedPt_of_isLinearMap hRlin _ hy,
      ih]

end CompDef

section MainConvergence

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- In a real inner product space, if `R : X → X` is linear and
`‖relaxedOp R (lam k) z‖ ≤ ‖relaxedOp R (mu k) z‖` for all `k : ℕ` and `z : X`, then for all
`x₀ : X`, `y ∈ Function.fixedPoints R`, and `n : ℕ`,
`‖relaxedOpComp R lam n x₀ - y‖ ≤ ‖relaxedOpComp R mu n x₀ - y‖` (`\label{p:1229}`). -/
theorem norm_relaxedOpComp_sub_le {R : X → X} (hRlin : IsLinearMap ℝ R) {lam mu : ℕ → ℝ}
    (hle : ∀ k : ℕ, ∀ z : X, ‖relaxedOp R (lam k) z‖ ≤ ‖relaxedOp R (mu k) z‖)
    (x₀ : X) {y : X} (hy : y ∈ Function.fixedPoints R) (n : ℕ) :
    ‖relaxedOpComp R lam n x₀ - y‖ ≤ ‖relaxedOpComp R mu n x₀ - y‖ := by
  rw [relaxedOpComp_sub_fixedPt hRlin lam n x₀ hy, relaxedOpComp_sub_fixedPt hRlin mu n x₀ hy]
  suffices h : ∀ k : ℕ, ∀ w : X, ‖relaxedOpComp R lam k w‖ ≤ ‖relaxedOpComp R mu k w‖ from
    h n (x₀ - y)
  intro k w
  induction k generalizing w with
  | zero => exact hle 0 w
  | succ m ih =>
    rw [relaxedOpComp_succ, relaxedOpComp_succ]
    calc ‖relaxedOp R (lam (m + 1)) (relaxedOpComp R lam m w)‖
        ≤ ‖relaxedOp R (mu (m + 1)) (relaxedOpComp R lam m w)‖ := hle (m + 1) _
      _ = ‖relaxedOpComp R lam m (relaxedOp R (mu (m + 1)) w)‖ := by
          rw [relaxedOp_comp_relaxedOpComp hRlin lam (mu (m + 1)) m w]
      _ ≤ ‖relaxedOpComp R mu m (relaxedOp R (mu (m + 1)) w)‖ := ih _
      _ = ‖relaxedOp R (mu (m + 1)) (relaxedOpComp R mu m w)‖ := by
          rw [relaxedOp_comp_relaxedOpComp hRlin mu (mu (m + 1)) m w]

variable [CompleteSpace X]

/-- In a real Hilbert space, if `R : X → X` is linear and nonexpansive (`LipschitzWith 1 R`) with
`R ≠ id`, `0 < ε`, and `ε ≤ lam n ∧ lam n ≤ 1 - ε` for all `n : ℕ`, then for any `x₀ : X`,
`relaxedSeq R lam x₀` converges strongly to `fixProj R x₀` (`\label{t:mainagain}`). -/
theorem main_theorem_ne_id {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    (hRne : R ≠ id) {lam : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hband : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε) (x₀ : X) :
    Tendsto (relaxedSeq R lam x₀) atTop (𝓝 (fixProj R x₀)) := by
  have hε_le_half : ε ≤ 1 / 2 := by
    have h0 := hband 0
    linarith
  have hcrit : (1 / 2 : ℝ) ≤ criticalParam R := one_half_le_criticalParam hRlin hR hRne
  have hstep : ∀ k : ℕ, ∀ z : X, ‖relaxedOp R (lam k) z‖ ≤ ‖relaxedOp R ε z‖ := fun k z ↦ by
    have hk := hband k
    have hmem : lam k ∈ Set.Icc ε (2 * criticalParam R - ε) := ⟨hk.1, hk.2.trans (by linarith)⟩
    exact norm_relaxedOp_le_of_mem_Icc hRlin hR hε_le_half hmem z
  have hfix : fixProj R x₀ ∈ Function.fixedPoints R := by
    have ⟨hne, hcl, hconv⟩ := fixedPoints_nonempty_closed_convex hRlin hR
    exact convexProjection_mem hne hcl hconv x₀
  have hbound : ∀ n : ℕ,
      ‖relaxedSeq R lam x₀ (n + 1) - fixProj R x₀‖ ≤
        ‖relaxedSeq R (fun _ ↦ ε) x₀ (n + 1) - fixProj R x₀‖ := fun n ↦ by
    rw [relaxedSeq_succ_eq_relaxedOpComp, relaxedSeq_succ_eq_relaxedOpComp]
    exact norm_relaxedOpComp_sub_le hRlin hstep x₀ hfix n
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith⟩
  have hconst : Tendsto (relaxedSeq R (fun _ ↦ ε) x₀) atTop (𝓝 (fixProj R x₀)) :=
    baillon_bruck_reich_const_linear hRlin hR hε_mem x₀
  have hconst_shift :
      Tendsto (fun n ↦ ‖relaxedSeq R (fun _ ↦ ε) x₀ (n + 1) - fixProj R x₀‖) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hconst).comp (tendsto_add_atTop_nat 1)
    exact h0
  have hnorm_shift :
      Tendsto (fun n ↦ ‖relaxedSeq R lam x₀ (n + 1) - fixProj R x₀‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound hconst_shift
  have hlim_shift : Tendsto (fun n ↦ relaxedSeq R lam x₀ (n + 1)) atTop (𝓝 (fixProj R x₀)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_shift
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_shift

/-- **Theorem (`\label{t:main}`, main result)** for unbundled linear nonexpansive `R : X → X`:
in a real Hilbert space `X`, if `R` is linear and nonexpansive (`LipschitzWith 1 R`), `ε > 0`,
and `ε ≤ lam n ≤ 1 - ε` for all `n : ℕ`, then for any `x₀ : X`, `relaxedSeq R lam x₀` converges
strongly to `fixProj R x₀`. Holds for all linear nonexpansive `R` including `R = id`. -/
theorem main_theorem_linear {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    {lam : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hband : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε) (x₀ : X) :
    Tendsto (relaxedSeq R lam x₀) atTop (𝓝 (fixProj R x₀)) := by
  by_cases hRne : R = id
  · subst hRne
    have hseq : relaxedSeq id lam x₀ = fun _ ↦ x₀ := by
      ext n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [relaxedSeq_succ, ih, relaxedOp_apply]
        simp only [id_eq, ← add_smul, sub_add_cancel, one_smul]
    have hfix_univ : Function.fixedPoints (id : X → X) = Set.univ := by
      ext z
      simp
    have hproj : fixProj (id : X → X) x₀ = x₀ := by
      rw [fixProj_def, hfix_univ]
      refine (convexProjection_eq_iff_inner_le_zero ⟨x₀, mem_univ x₀⟩ isClosed_univ
        convex_univ x₀ x₀).mpr ⟨mem_univ x₀, fun w _ ↦ ?_⟩
      simp
    rw [hseq, hproj]
    exact tendsto_const_nhds
  · exact main_theorem_ne_id hRlin hR hRne hε hband x₀

/-- **Theorem (`\label{t:main}`, main result)** for continuous linear contraction
`R : X →L[ℝ] X` (`‖R‖ ≤ 1`): if `ε > 0` and `ε ≤ lam n ≤ 1 - ε` for all `n : ℕ`, then for any
`x₀ : X`, `relaxedSeq R lam x₀` converges strongly to `fixProj R x₀`. -/
theorem main_theorem {R : X →L[ℝ] X} (hR : ‖R‖ ≤ 1) {lam : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hband : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε) (x₀ : X) :
    Tendsto (relaxedSeq R lam x₀) atTop (𝓝 (fixProj R x₀)) :=
  main_theorem_linear R.toLinearMap.isLinear (R.lipschitzWith.weaken hR) hε hband x₀

end MainConvergence

end CompositionAndMain

end Papers.arxiv_2404_04402
