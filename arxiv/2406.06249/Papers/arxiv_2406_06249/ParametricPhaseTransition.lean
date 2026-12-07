module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v2, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.ParametricPressure

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Critical Chemical Potential and Phase Trichotomy for Parametric Activities

This module defines the critical chemical potential `critPotential d J α` for the parametric
homogeneous family `paramActivity d μ J α` (`α ∈ (0, 1)`) and establishes the complete
three-regime phase trichotomy (existence with `θ* = μ < p` below `μ_c`, `θ* = μ = p` at
criticality, and nonexistence above `μ_c`), uniqueness of `μ_c`, positivity `μ_c > 0`,
antitonicity in `J`, unboundedness for `J ≤ 0`, coexistence non-vacuity for `J ≥ 3`, and the
coupling-threshold partition `(J₁, J₂)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06249.critPotential`,
  `Papers.arxiv_2406_06249.lt_critPotential_iff`,
  `Papers.arxiv_2406_06249.critPotential_pos`: critical chemical potential and characterization.
* `Papers.arxiv_2406_06249.gibbsMeasures_paramActivity_of_lt_critPotential`,
  `Papers.arxiv_2406_06249.paramPressure_eq_of_eq_critPotential`,
  `Papers.arxiv_2406_06249.gibbsMeasures_paramActivity_empty_of_gt_critPotential`,
  `Papers.arxiv_2406_06249.critPotential_eq_of_trichotomy`,
  `Papers.arxiv_2406_06249.existsUnique_critPotential`,
  `Papers.arxiv_2406_06249.le_critPotential_of_gibbsMeasures_nonempty`: three-regime phase
  trichotomy and uniqueness.
* `Papers.arxiv_2406_06249.critPotential_eq_top_of_nonpos`,
  `Papers.arxiv_2406_06249.critPotential_antitone`,
  `Papers.arxiv_2406_06249.critPotential_le_one_of_three_le`,
  `Papers.arxiv_2406_06249.gibbsMeasures_critPotential_nonempty_of_lt_top`,
  `Papers.arxiv_2406_06249.coexistence_nonvacuous_of_three_le`,
  `Papers.arxiv_2406_06249.critPotential_coupling_regimes`: coupling-constant regimes,
  critical Gibbs existence, and non-vacuous coexistence for `3 ≤ J`.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v2`), Section 2.3 (critical potential $\mu_c(J, \alpha)$, phase
trichotomy `(a)–(c)`, coupling thresholds `(1)–(3)`, and criticality coexistence).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section CriticalPotentialAndPhaseTrichotomy

/-- Critical chemical potential `μ_c(J, α)` defined as the supremum of chemical potentials with
strictly positive excess pressure `p(μ, J, α) - μ > 0`. -/
noncomputable def critPotential (d : ℕ) [NeZero d] (J α : ℝ) : EReal :=
  sSup {x : EReal | ∃ μ : ℝ, x = (μ : EReal) ∧ μ < paramPressure d μ J α}

theorem critPotential_def (d : ℕ) [NeZero d] (J α : ℝ) :
    critPotential d J α =
      sSup {x : EReal | ∃ μ : ℝ, x = (μ : EReal) ∧ μ < paramPressure d μ J α} := by
  rw [critPotential]

section
variable {d : ℕ} [NeZero d]

/-- Characterization `(μ : EReal) < critPotential d J α ↔ μ < paramPressure d μ J α`. -/
theorem lt_critPotential_iff (μ J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (μ : EReal) < critPotential d J α ↔ μ < paramPressure d μ J α := by
  rw [critPotential_def, lt_sSup_iff]
  constructor
  · rintro ⟨x, ⟨μ', rfl, hlt'⟩, hlt⟩
    have hμ : μ < μ' := EReal.coe_lt_coe_iff.1 hlt
    have hsub := paramPressure_sub_antitone (d := d) J hα hμ.le
    dsimp only at hsub
    linarith
  · intro hlt
    have hcont : ContinuousAt (fun t : ℝ ↦ paramPressure d t J α - t) μ :=
      ((continuous_paramPressure J hα).sub continuous_id).continuousAt
    have hev : ∀ᶠ t in nhds μ, 0 < paramPressure d t J α - t :=
      hcont.eventually (Ioi_mem_nhds (sub_pos.2 hlt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨((μ + δ / 2 : ℝ) : EReal), ⟨μ + δ / 2, rfl, ?_⟩,
      EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hdist : dist (μ + δ / 2) μ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    exact sub_pos.1 (hδ hdist)

/-- The critical chemical potential is strictly positive for all `J : ℝ` and `α ∈ (0, 1)`. -/
theorem critPotential_pos (J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < critPotential d J α := by
  let μ₀ : ℝ := 2⁻¹ * Real.log (1 + Real.exp (-J))
  have hμ₀_pos : 0 < μ₀ :=
    mul_pos (by norm_num) (Real.log_pos (by linarith [Real.exp_pos (-J)]))
  have hexp_lt : Real.exp (2 * μ₀) < 1 + Real.exp (μ₀ - J) := by
    have h2μ : 2 * μ₀ = Real.log (1 + Real.exp (-J)) := by dsimp [μ₀]; ring
    rw [h2μ, Real.exp_log (by linarith [Real.exp_pos (-J)]), sub_eq_add_neg, Real.exp_add]
    linarith [mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.2 hμ₀_pos) (Real.exp_pos (-J))]
  have hpart0 : partialPressure (paramActivity d μ₀ J α) 0 = Real.log (1 + Real.exp (μ₀ - J)) := by
    have hfin := partitionFn_paramActivity_lt_top (d := d) μ₀ J α (originCube d 0)
    rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
        (isHomogeneous_paramActivity d μ₀ J α) hfin,
      mul_zero, zpow_zero, one_mul]
    have hrec := partitionFn_recurrence (paramActivity d μ₀ J α) (originCube d 0)
    rw [prod_children_partitionFn_of_isHomogeneous (isHomogeneous_paramActivity d μ₀ J α),
      originCube_scale, zero_sub,
      partitionFn_paramActivity_originCube_neg μ₀ J α (j := -1) (by omega),
      one_pow] at hrec
    have hto := congrArg ENNReal.toReal hrec
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_one, originCube_zero, coe_paramActivity_unitCube, add_comm] at hto
    rw [originCube_zero, hto]
  have hlt_p : μ₀ < paramPressure d μ₀ J α := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp, ← hpart0] at hlog
    exact (by linarith : μ₀ < 2 * μ₀).trans
      (hlog.trans_le (partialPressure_le_paramPressure (d := d) μ₀ J hα 0))
  exact (EReal.coe_pos.2 hμ₀_pos).trans ((lt_critPotential_iff (d := d) μ₀ J hα).2 hlt_p)

private lemma summable_effActivity_of_eventually_exp_bound {z : HierCube d → ℝ≥0}
    {r b C : ℝ} (hr : 0 < r) (hb : 1 < b) (N : ℕ)
    (hbound : ∀ k : ℕ, N ≤ k → (effActivity z (originCube d (k : ℤ)) : ℝ) ≤
      C * Real.exp (-r * b ^ (k : ℤ))) :
    Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ))) := by
  have hsum_exp : Summable (fun k : ℕ ↦ C * Real.exp (-r * b ^ (k : ℤ))) :=
    (summable_exp_neg_mul_zpow hr hb 0 |>.congr fun k ↦ by simp).mul_left C
  have hshift : Summable (fun k : ℕ ↦ (effActivity z (originCube d ((k + N : ℕ) : ℤ)) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _)
      (fun k ↦ hbound (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).2 hsum_exp)
  exact NNReal.summable_coe.1 ((summable_nat_add_iff N).1 hshift)

/-- Phase (a): below the critical chemical potential `(μ : EReal) < critPotential d J α`,
`paramActivity d μ J α` admits a Gibbs measure and satisfies `θ* = μ < p < ∞`. -/
theorem gibbsMeasures_paramActivity_of_lt_critPotential {μ J α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : (μ : EReal) < critPotential d J α) :
    (gibbsMeasures (paramActivity d μ J α)).Nonempty ∧
      stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧
      μ < paramPressure d μ J α := by
  have hlt : μ < paramPressure d μ J α := (lt_critPotential_iff (d := d) μ J hα).1 hμ
  refine ⟨?_, stabilityThreshold_paramActivity μ J hα, hlt⟩
  rw [gibbsMeasures_nonempty_iff_of_isHomogeneous (isHomogeneous_paramActivity d μ J α)]
  refine ⟨summable_neg_scales_paramActivity μ J α, ?_⟩
  let z := paramActivity d μ J α
  let δ : ℝ := (paramPressure d μ J α - μ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hlt)
  have htend_p : Tendsto (fun k : ℕ ↦ partialPressure z ((k : ℤ) - 1)) atTop
      (nhds (paramPressure d μ J α)) :=
    (tendsto_partialPressure_paramPressure μ J hα).comp
      (tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨(N + 1).toNat, fun k hk ↦ by omega⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hexp_bot : Tendsto (fun k : ℕ ↦ Real.log 2 * ((α - 1) * (d : ℝ) * (k : ℝ)))
      atTop atBot :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (sub_neg.2 hα.2) hd_pos)).const_mul_atBot (Real.log_pos one_lt_two)
  have hrpow_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (k : ℝ)) * |J|)
      atTop (nhds 0) := by
    have hr : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (k : ℝ))) atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp hexp_bot).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [← Real.rpow_def_of_pos two_pos]
    simpa only [zero_mul] using hr.mul_const |J|
  have hev₁ : ∀ᶠ k : ℕ in atTop, δ ≤ partialPressure z ((k : ℤ) - 1) - μ :=
    (htend_p.sub_const μ).eventually (Ici_mem_nhds (by dsimp [δ]; linarith))
  have hev₂ : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ ((α - 1) * (d : ℝ) * (k : ℝ)) * |J| ≤ δ / 2 :=
    hrpow_zero.eventually (Iic_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev₁.and hev₂)
  let b : ℝ := (2 : ℝ) ^ d
  have hb : 1 < b := one_lt_pow₀ one_lt_two (NeZero.ne d)
  refine summable_effActivity_of_eventually_exp_bound (C := 1) (half_pos hδ) hb N fun k hk ↦ ?_
  obtain ⟨hp_ge, hJ_le⟩ := hN k hk
  rw [effActivity_originCube_eq_mul_exp_neg_partialPressure
      (isHomogeneous_paramActivity d μ J α) (partitionFn_paramActivity_lt_top μ J α _),
    coe_paramActivity_originCube_nat, ← Real.exp_add, one_mul]
  refine Real.exp_le_exp.2 ?_
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) := by positivity
  have hJ_bound : -((2 : ℝ) ^ (α * (d : ℝ) * (k : ℝ)) * J) ≤
      (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) * (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hJ_le hpow_pos.le
    have hcomb : (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) *
        ((2 : ℝ) ^ ((α - 1) * (d : ℝ) * (k : ℝ)) * |J|) =
        (2 : ℝ) ^ (α * (d : ℝ) * (k : ℝ)) * |J| := by
      rw [← mul_assoc, ← Real.rpow_intCast 2 ((d : ℤ) * (k : ℤ)), ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    rw [hcomb] at hmul
    exact (neg_le_abs _).trans (by
      rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)])
  have hp_bound : (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) * μ -
      (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) * partialPressure z ((k : ℤ) - 1) ≤
      -((2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) * δ) := by
    nlinarith [mul_le_mul_of_nonneg_left hp_ge hpow_pos.le]
  have hbk : b ^ (k : ℤ) = (2 : ℝ) ^ ((d : ℤ) * (k : ℤ)) := by
    dsimp only [b]; rw [← zpow_natCast (2 : ℝ) d, ← zpow_mul]
  rw [hbk]
  linarith

/-- Phase (b): at the critical chemical potential `critPotential d J α = (μ : EReal)`,
`θ* = μ = p < ∞`. -/
theorem paramPressure_eq_of_eq_critPotential {μ J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : critPotential d J α = (μ : EReal)) :
    stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧
      paramPressure d μ J α = μ := by
  refine ⟨stabilityThreshold_paramActivity μ J hα, le_antisymm ?_ (le_paramPressure μ J hα)⟩
  by_contra hgt
  rw [not_le] at hgt
  exact lt_irrefl (μ : EReal) (hμ ▸ (lt_critPotential_iff (d := d) μ J hα).2 hgt)

end

private noncomputable def paramPsi (d : ℕ) [NeZero d] (t J α : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-t * (2 : ℝ) ^ (d * j)) *
    (partitionFn (paramActivity d t J α) (originCube d (j : ℤ))).toReal

section
variable {d : ℕ} [NeZero d]

private lemma paramPsi_pos (t J α : ℝ) (j : ℕ) : 0 < paramPsi d t J α j :=
  mul_pos (Real.exp_pos _) (ENNReal.toReal_pos (partitionFn_ne_zero _ _)
    (partitionFn_paramActivity_lt_top t J α _).ne)

private lemma paramPsi_zero (t J α : ℝ) : paramPsi d t J α 0 = Real.exp (-t) + Real.exp (-J) := by
  rw [paramPsi, mul_zero, pow_zero, mul_one]
  have hrec := partitionFn_recurrence (paramActivity d t J α) (originCube d (0 : ℤ))
  rw [prod_children_partitionFn_of_isHomogeneous (isHomogeneous_paramActivity d t J α),
    originCube_scale, zero_sub,
    partitionFn_paramActivity_originCube_neg t J α (j := -1) (by omega), one_pow] at hrec
  have hto := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top, ENNReal.coe_toReal,
    ENNReal.toReal_one, originCube_zero, coe_paramActivity_unitCube] at hto
  rw [Nat.cast_zero, originCube_zero, hto, mul_add, mul_one, ← Real.exp_add,
    show -t + (t - J) = -J by ring, add_comm]

private lemma paramPsi_succ (t J α : ℝ) (j : ℕ) :
    paramPsi d t J α (j + 1) =
      Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) * J) +
        (paramPsi d t J α j) ^ (2 ^ d) := by
  rw [paramPsi, paramPsi]
  have hrec := partitionFn_recurrence (paramActivity d t J α) (originCube d ((j + 1 : ℕ) : ℤ))
  rw [prod_children_partitionFn_of_isHomogeneous (isHomogeneous_paramActivity d t J α),
    originCube_scale, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega] at hrec
  have hfin := partitionFn_paramActivity_lt_top (d := d) t J α (originCube d (j : ℤ))
  have hto := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.pow_ne_top hfin.ne), ENNReal.coe_toReal,
    ENNReal.toReal_pow, coe_paramActivity_originCube_nat] at hto
  rw [hto, mul_add, ← Real.exp_add]
  congr 1
  · congr 1
    have hpow : (2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (d * (j + 1)) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [hpow]; ring
  · rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc -t * (2 : ℝ) ^ (d * (j + 1))
        = -t * (2 : ℝ) ^ (d + d * j) := by rw [show d * (j + 1) = d + d * j by ring]
      _ = -t * ((2 : ℝ) ^ d * (2 : ℝ) ^ (d * j)) := by rw [pow_add]
      _ = ((2 : ℝ) ^ d) * (-t * (2 : ℝ) ^ (d * j)) := by ring

private lemma paramPsi_eq_exp_partialPressure (t J α : ℝ) (j : ℕ) :
    paramPsi d t J α j =
      Real.exp ((2 : ℝ) ^ (d * j) * (partialPressure (paramActivity d t J α) (j : ℤ) - t)) := by
  have hfin := partitionFn_paramActivity_lt_top (d := d) t J α (originCube d (j : ℤ))
  have hpos : 0 < (partitionFn (paramActivity d t J α) (originCube d (j : ℤ))).toReal :=
    ENNReal.toReal_pos (partitionFn_ne_zero _ _) hfin.ne
  rw [paramPsi, ← Real.exp_log hpos, ← Real.exp_add,
    ← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
      (isHomogeneous_paramActivity d t J α) hfin]
  congr 1
  rw [mul_sub, ← mul_assoc, ← zpow_natCast (2 : ℝ) (d * j), ← zpow_add₀ two_ne_zero,
    show ((d * j : ℕ) : ℤ) + -(d : ℤ) * (j : ℤ) = 0 by push_cast; ring, zpow_zero, one_mul]
  ring

private lemma paramPsi_le_one_of_paramPressure_eq {t J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ht : paramPressure d t J α = t) (j : ℕ) : paramPsi d t J α j ≤ 1 := by
  rw [paramPsi_eq_exp_partialPressure]
  refine Real.exp_le_one_iff.2 ?_
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  linarith [partialPressure_le_paramPressure (d := d) t J hα (j : ℤ)]

private lemma paramPsi_strictAnti_t {t₁ t₂ : ℝ} (ht : t₁ < t₂) (J α : ℝ) (j : ℕ) :
    paramPsi d t₂ J α j < paramPsi d t₁ J α j := by
  induction j with
  | zero =>
    rw [paramPsi_zero, paramPsi_zero]
    exact add_lt_add_of_lt_of_le (Real.exp_lt_exp.2 (neg_lt_neg ht)) le_rfl
  | succ j ih =>
    rw [paramPsi_succ, paramPsi_succ]
    exact add_lt_add_of_le_of_lt le_rfl
      (pow_lt_pow_left₀ ih (paramPsi_pos t₂ J α j).le (pow_ne_zero d two_ne_zero))

private lemma continuous_paramPsi (J α : ℝ) (j : ℕ) :
    Continuous (fun t ↦ paramPsi d t J α j) := by
  induction j with
  | zero =>
    simp_rw [paramPsi_zero]
    exact (Real.continuous_exp.comp continuous_neg).add continuous_const
  | succ j ih =>
    simp_rw [paramPsi_succ]
    exact continuous_const.add (ih.pow (2 ^ d))

private lemma effActivity_originCube_succ_eq (t J α : ℝ) (j : ℕ) :
    (effActivity (paramActivity d t J α) (originCube d ((j + 1 : ℕ) : ℤ)) : ℝ) =
      Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) * J) /
        (paramPsi d t J α j) ^ (2 ^ d) := by
  let z := paramActivity d t J α
  rw [effActivity_originCube_eq_mul_exp_neg_partialPressure (isHomogeneous_paramActivity d t J α)
      (partitionFn_paramActivity_lt_top t J α _),
    coe_paramActivity_originCube_nat,
    show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega,
    paramPsi_eq_exp_partialPressure, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hpow1 : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ (d * j) * (partialPressure z (j : ℤ) - t)) =
      (2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) * (partialPressure z (j : ℤ) - t) := by
    calc ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ (d * j) * (partialPressure z (j : ℤ) - t))
        = ((2 : ℝ) ^ d * (2 : ℝ) ^ (d * j)) * (partialPressure z (j : ℤ) - t) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]; ring
      _ = (2 : ℝ) ^ (d + d * j) * (partialPressure z (j : ℤ) - t) := by rw [← pow_add]
      _ = (2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) * (partialPressure z (j : ℤ) - t) := by
            rw [show d + d * j = d * (j + 1) by ring, ← zpow_natCast (2 : ℝ)]
            push_cast; rfl
  rw [hpow1]
  ring

/-- Phase (c): above the critical chemical potential `critPotential d J α < (μ : EReal)`,
`θ* = μ = p < ∞` and no Gibbs measure exists (`gibbsMeasures (paramActivity d μ J α) = ∅`). -/
theorem gibbsMeasures_paramActivity_empty_of_gt_critPotential {μ J α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : critPotential d J α < (μ : EReal)) :
    stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧
      paramPressure d μ J α = μ ∧
      gibbsMeasures (paramActivity d μ J α) = ∅ := by
  have hp_eq : paramPressure d μ J α = μ := by
    refine le_antisymm ?_ (le_paramPressure μ J hα)
    by_contra hgt
    rw [not_le] at hgt
    exact absurd ((lt_critPotential_iff (d := d) μ J hα).2 hgt) (not_lt_of_gt hμ)
  refine ⟨stabilityThreshold_paramActivity μ J hα, hp_eq, Set.eq_empty_iff_forall_notMem.2 ?_⟩
  intro P hP
  have hsum : Summable (fun j : ℕ ↦
      effActivity (paramActivity d μ J α) (originCube d (j : ℤ))) :=
    ((gibbsMeasures_nonempty_iff_of_isHomogeneous (isHomogeneous_paramActivity d μ J α)).1
      ⟨P, hP⟩).2
  have hcrit_pos := critPotential_pos (d := d) J hα
  have hcrit_ne_bot : critPotential d J α ≠ ⊥ :=
    bot_lt_iff_ne_bot.1 ((EReal.bot_lt_coe 0).trans hcrit_pos)
  have hcrit_ne_top : critPotential d J α ≠ ⊤ := (hμ.trans (EReal.coe_lt_top μ)).ne
  let μc : ℝ := (critPotential d J α).toReal
  have hμc_eq : (μc : EReal) = critPotential d J α :=
    EReal.coe_toReal hcrit_ne_top hcrit_ne_bot
  have hμc_lt : μc < μ := EReal.coe_lt_coe_iff.1 (hμc_eq.symm ▸ hμ)
  have hpc_eq : paramPressure d μc J α = μc :=
    (paramPressure_eq_of_eq_critPotential (d := d) hα hμc_eq.symm).2
  have htend_diff : Tendsto (fun j : ℤ ↦
      (2 : ℝ) ^ ((d : ℤ) * j) * (μ - partialPressure (paramActivity d μ J α) (j - 1)))
      atTop (nhds 0) := by
    have ht := tendsto_scale_mul_pressure_sub_partialPressure
      (summable_neg_scales_paramActivity μ J α) hsum
    rwa [← paramPressure_def, hp_eq] at ht
  have htend_nat : Tendsto (fun j : ℕ ↦
      (2 : ℝ) ^ (d * j) * (partialPressure (paramActivity d μ J α) (j : ℤ) - μ))
      atTop (nhds 0) := by
    have hsucc_int : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ)) atTop atTop :=
      tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨N.toNat, fun j hj ↦ by omega⟩
    have ht1 : Tendsto (fun j : ℕ ↦
        (2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) *
          (μ - partialPressure (paramActivity d μ J α) (j : ℤ))) atTop (nhds 0) :=
      (htend_diff.comp hsucc_int).congr fun j ↦ by
        simp
    have ht2 : Tendsto (fun j : ℕ ↦
        -((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) *
          (μ - partialPressure (paramActivity d μ J α) (j : ℤ)))) atTop (nhds 0) := by
      simpa only [mul_zero] using ht1.const_mul (-((2 : ℝ) ^ d)⁻¹)
    refine ht2.congr fun j ↦ ?_
    have hpow_split :
        (2 : ℝ) ^ ((d : ℤ) * ((j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (d * j) := by
      rw [← zpow_natCast (2 : ℝ) d, ← zpow_natCast (2 : ℝ) (d * j), ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; ring
    rw [hpow_split]; field_simp; ring
  have htend_psi : Tendsto (fun j : ℕ ↦ paramPsi d μ J α j) atTop (nhds 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp htend_nat
    rw [Real.exp_zero] at h1
    exact h1.congr fun j ↦ (paramPsi_eq_exp_partialPressure μ J α j).symm
  let m : ℕ := 2 ^ d
  have hm2 : 2 ≤ m := by
    have hd1 : 1 ≤ d := NeZero.pos d
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hd1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    (htend_psi.eventually (Ici_mem_nhds (show (1 : ℝ) - 1 / (4 * (m : ℝ)) < 1 by
      have : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
      linarith)))
  have hstep : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * (paramPsi d μc J α J₀ - paramPsi d μ J α J₀) ≤
      paramPsi d μc J α (J₀ + k) - paramPsi d μ J α (J₀ + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, paramPsi_succ, paramPsi_succ, add_sub_add_left_eq_sub]
      set a : ℝ := paramPsi d μ J α (J₀ + k)
      set b : ℝ := paramPsi d μc J α (J₀ + k)
      have ha_ge : 1 - 1 / (4 * (m : ℝ)) ≤ a := hJ₀ (J₀ + k) (Nat.le_add_right J₀ k)
      have hab : a ≤ b := (paramPsi_strictAnti_t hμc_lt J α (J₀ + k)).le
      have ha_pow : (3 / 4 : ℝ) ≤ a ^ (m - 1) := by
        have hm8 : (8 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 4 hm2
        have hinv8 : 1 / (4 * (m : ℝ)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) hm8
        have h1_nonneg : 0 ≤ 1 - 1 / (4 * (m : ℝ)) := by linarith
        have hm_mul : (m : ℝ) * (-(1 / (4 * (m : ℝ)))) ≤
            ((m - 1 : ℕ) : ℝ) * (-(1 / (4 * (m : ℝ)))) :=
          mul_le_mul_of_nonpos_right (Nat.cast_le.2 (Nat.sub_le m 1))
            (neg_nonpos.2 (by positivity))
        calc (3 / 4 : ℝ) = 1 + (m : ℝ) * (-(1 / (4 * (m : ℝ)))) := by field_simp; ring
          _ ≤ 1 + ((m - 1 : ℕ) : ℝ) * (-(1 / (4 * (m : ℝ)))) := by linarith
          _ ≤ (1 + (-(1 / (4 * (m : ℝ))))) ^ (m - 1) :=
              one_add_mul_le_pow (by linarith) (m - 1)
          _ ≤ a ^ (m - 1) := pow_le_pow_left₀ (by linarith) (by linarith) (m - 1)
      have hsum_ge : (m : ℝ) * a ^ (m - 1) ≤ ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) := by
        have hterm : ∀ i ∈ Finset.range m, a ^ (m - 1) ≤ b ^ i * a ^ (m - 1 - i) := fun i hi ↦ by
          rw [Finset.mem_range] at hi
          have ha0 : 0 ≤ a := (paramPsi_pos μ J α (J₀ + k)).le
          calc a ^ (m - 1) = a ^ (i + (m - 1 - i)) := by congr 1; omega
            _ = a ^ i * a ^ (m - 1 - i) := pow_add a i (m - 1 - i)
            _ ≤ b ^ i * a ^ (m - 1 - i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 hab i) (pow_nonneg ha0 _)
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hfactor : (3 / 2 : ℝ) ≤ ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) := by
        calc (3 / 2 : ℝ) = 2 * (3 / 4 : ℝ) := by ring
          _ ≤ (m : ℝ) * (3 / 4 : ℝ) := by
              gcongr; exact_mod_cast hm2
          _ ≤ (m : ℝ) * a ^ (m - 1) := mul_le_mul_of_nonneg_left ha_pow hm_pos.le
          _ ≤ ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) := hsum_ge
      have hdiff_nonneg : 0 ≤ b - a := sub_nonneg.2 hab
      rw [← geom_sum₂_mul b a m, pow_succ', mul_assoc]
      calc (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * (paramPsi d μc J α J₀ - paramPsi d μ J α J₀))
          ≤ (3 / 2 : ℝ) * (b - a) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i)) * (b - a) :=
            mul_le_mul_of_nonneg_right hfactor hdiff_nonneg
  have hgap_pos : 0 < paramPsi d μc J α J₀ - paramPsi d μ J α J₀ :=
    sub_pos.2 (paramPsi_strictAnti_t hμc_lt J α J₀)
  have htend_top : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k *
      (paramPsi d μc J α J₀ - paramPsi d μ J α J₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hgap_pos
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htend_top.eventually (eventually_gt_atTop (1 : ℝ)))
  have hle1 : paramPsi d μc J α (J₀ + k) - paramPsi d μ J α (J₀ + k) ≤ 1 := by
    linarith [paramPsi_le_one_of_paramPressure_eq (d := d) hα hpc_eq (J₀ + k),
      paramPsi_pos (d := d) μ J α (J₀ + k)]
  linarith [hk k le_rfl, hstep k]

private lemma exists_coe_between_of_lt {a b : EReal} (hab : a < b) :
    ∃ μ : ℝ, a < (μ : EReal) ∧ (μ : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe s => exact ⟨s - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  | coe r =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.1 hab
      exact ⟨(r + s) / 2, EReal.coe_lt_coe_iff.2 (by linarith),
        EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_top _⟩
  | top => exact absurd hab (not_lt_of_ge le_top)

/-- Uniqueness of `critPotential`: any `μc' : EReal` satisfying regimes `(a)` and `(c)`
coincides with `critPotential d J α`. -/
theorem critPotential_eq_of_trichotomy {J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (μc' : EReal)
    (ha : ∀ μ : ℝ, (μ : EReal) < μc' →
      (gibbsMeasures (paramActivity d μ J α)).Nonempty ∧
        stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧ μ < paramPressure d μ J α)
    (hc : ∀ μ : ℝ, μc' < (μ : EReal) →
      stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧
        paramPressure d μ J α = μ ∧ gibbsMeasures (paramActivity d μ J α) = ∅) :
    μc' = critPotential d J α := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨μ, hμ_gt, hμ_lt⟩ := exists_coe_between_of_lt hgt
    have h1 := (ha μ hμ_lt).1
    have h2 := (gibbsMeasures_paramActivity_empty_of_gt_critPotential hα hμ_gt).2.2
    rw [h2] at h1
    exact h1.ne_empty rfl
  · obtain ⟨μ, hμ_gt, hμ_lt⟩ := exists_coe_between_of_lt hlt
    have h1 := (gibbsMeasures_paramActivity_of_lt_critPotential hα hμ_lt).2.2
    have h2 := (hc μ hμ_gt).2.1
    linarith

/-- Existence and uniqueness of the positive critical chemical potential `μc : EReal` separating
regimes `(a)`, `(b)`, and `(c)` (`main.tex` Section 2.3). -/
theorem existsUnique_critPotential (J : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! μc : EReal, 0 < μc ∧
      (∀ μ : ℝ, (μ : EReal) < μc →
        (gibbsMeasures (paramActivity d μ J α)).Nonempty ∧
          stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧ μ < paramPressure d μ J α) ∧
      (∀ μ : ℝ, μc = (μ : EReal) →
        stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧ paramPressure d μ J α = μ) ∧
      (∀ μ : ℝ, μc < (μ : EReal) →
        stabilityThreshold (paramActivity d μ J α) = (μ : EReal) ∧
          paramPressure d μ J α = μ ∧ gibbsMeasures (paramActivity d μ J α) = ∅) := by
  refine ⟨critPotential d J α, ⟨critPotential_pos J hα,
    fun _ hμ ↦ gibbsMeasures_paramActivity_of_lt_critPotential hα hμ,
    fun _ hμ ↦ paramPressure_eq_of_eq_critPotential hα hμ,
    fun _ hμ ↦ gibbsMeasures_paramActivity_empty_of_gt_critPotential hα hμ⟩, ?_⟩
  rintro μc' ⟨_, ha, _, hc⟩
  exact critPotential_eq_of_trichotomy hα μc' ha hc

/-- Whenever `paramActivity d μ J α` admits a Gibbs measure, `(μ : EReal) ≤ critPotential d J α`. -/
theorem le_critPotential_of_gibbsMeasures_nonempty {μ J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hG : (gibbsMeasures (paramActivity d μ J α)).Nonempty) :
    (μ : EReal) ≤ critPotential d J α := by
  by_contra hgt
  rw [not_le] at hgt
  rw [(gibbsMeasures_paramActivity_empty_of_gt_critPotential hα hgt).2.2] at hG
  exact hG.ne_empty rfl

/-- For nonpositive coupling constants `J ≤ 0`, the critical chemical potential is `⊤`. -/
theorem critPotential_eq_top_of_nonpos {J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hJ : J ≤ 0) :
    critPotential d J α = ⊤ := by
  have hlt : ∀ μ : ℝ, μ < paramPressure d μ J α := fun μ ↦ by
    have hfin := partitionFn_paramActivity_lt_top (d := d) μ J α (originCube d 0)
    have hrec := partitionFn_recurrence (paramActivity d μ J α) (originCube d 0)
    rw [prod_children_partitionFn_of_isHomogeneous (isHomogeneous_paramActivity d μ J α),
      originCube_scale, zero_sub,
      partitionFn_paramActivity_originCube_neg μ J α (j := -1) (by omega),
      one_pow] at hrec
    have hto := congrArg ENNReal.toReal hrec
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_one, originCube_zero, coe_paramActivity_unitCube] at hto
    have hexp : Real.exp μ < (partitionFn (paramActivity d μ J α) (originCube d 0)).toReal := by
      rw [originCube_zero, hto]
      linarith [Real.exp_le_exp.2 (by linarith : μ ≤ μ - J)]
    have hpart0 : partialPressure (paramActivity d μ J α) 0 =
        Real.log (partitionFn (paramActivity d μ J α) (originCube d 0)).toReal := by
      rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure
          (isHomogeneous_paramActivity d μ J α) hfin, mul_zero, zpow_zero, one_mul]
    have hlog := Real.log_lt_log (Real.exp_pos μ) hexp
    rw [Real.log_exp, ← hpart0] at hlog
    exact hlog.trans_le (partialPressure_le_paramPressure (d := d) μ J hα 0)
  rw [eq_top_iff]; refine le_of_not_gt fun hlt_top ↦ ?_
  have hpos := critPotential_pos (d := d) J hα
  have hne_bot : critPotential d J α ≠ ⊥ :=
    bot_lt_iff_ne_bot.1 ((EReal.bot_lt_coe 0).trans hpos)
  let μ : ℝ := (critPotential d J α).toReal + 1
  have hlt_crit : critPotential d J α < (μ : EReal) := by
    rw [← EReal.coe_toReal hlt_top.ne hne_bot, EReal.coe_lt_coe_iff]
    dsimp [μ]; linarith
  exact absurd ((lt_critPotential_iff (d := d) μ J hα).2 (hlt μ)) (not_lt_of_gt hlt_crit)

/-- `J ↦ critPotential d J α` is antitone. -/
theorem critPotential_antitone {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Antitone (fun J ↦ critPotential d J α) := fun J₁ J₂ hJ ↦ by
  dsimp only
  rw [critPotential_def, critPotential_def]
  refine sSup_le_sSup ?_
  rintro x ⟨μ, rfl, hlt⟩
  exact ⟨μ, rfl, hlt.trans_le (paramPressure_antitone_J μ hα hJ)⟩

private lemma exp_neg_three_lt_one_fourth : Real.exp (-3) < 1 / 4 := by
  have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
  have hs : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hs] at hsum
  have hinv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h3 : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc (Real.exp (-1)) ^ 3 ≤ (3 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
    _ < 1 / 4 := by norm_num

private lemma exp_neg_one_add_exp_neg_three_le_half : Real.exp (-1) + Real.exp (-3) ≤ 1 / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
  have hs : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hs] at hsum
  have hinv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h3 : Real.exp (-3) ≤ (3 / 8 : ℝ) ^ 3 := by
    rw [show (-3 : ℝ) = ((3 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
  linarith [show (3 / 8 : ℝ) + (3 / 8 : ℝ) ^ 3 ≤ 1 / 2 by norm_num]

/-- For `J ≥ 3`, the critical chemical potential satisfies `critPotential d J α ≤ 1`. -/
theorem critPotential_le_one_of_three_le {J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hJ : 3 ≤ J) :
    critPotential d J α ≤ 1 := by
  have hpsi_half : ∀ j : ℕ, paramPsi d 1 J α j ≤ 1 / 2 := fun j ↦ by
    induction j with
    | zero =>
      rw [paramPsi_zero]
      have hJ_exp : Real.exp (-J) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      linarith [exp_neg_one_add_exp_neg_three_le_half]
    | succ j ih =>
      rw [paramPsi_succ]
      have hrpow_ge : 1 ≤ (2 : ℝ) ^ (α * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        refine Real.one_le_rpow one_le_two ?_
        have := hα.1
        positivity
      have hexp_le : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) * J) ≤ 1 / 4 := by
        have hle3 : -(2 : ℝ) ^ (α * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) * J ≤ -3 := by
          nlinarith [hJ]
        exact ((Real.exp_le_exp.2 hle3).trans_lt exp_neg_three_lt_one_fourth).le
      have hpow_le : (paramPsi d 1 J α j) ^ (2 ^ d) ≤ 1 / 4 := by
        have h2d : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos (NeZero.pos d)
        calc (paramPsi d 1 J α j) ^ (2 ^ d) ≤ (1 / 2 : ℝ) ^ (2 ^ d) :=
              pow_le_pow_left₀ (paramPsi_pos 1 J α j).le ih _
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2d
          _ = 1 / 4 := by norm_num
      linarith
  have hpart_le : ∀ j : ℕ, partialPressure (paramActivity d 1 J α) (j : ℤ) ≤ 1 := fun j ↦ by
    have hexp : Real.exp ((2 : ℝ) ^ (d * j) *
        (partialPressure (paramActivity d 1 J α) (j : ℤ) - 1)) ≤ 1 := by
      rw [← paramPsi_eq_exp_partialPressure]; linarith [hpsi_half j]
    have hmul : (2 : ℝ) ^ (d * j) * (partialPressure (paramActivity d 1 J α) (j : ℤ) - 1) ≤ 0 :=
      Real.exp_le_one_iff.1 hexp
    have hp := nonpos_of_mul_nonpos_right hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d * j))
    linarith
  have hp1 : paramPressure d 1 J α ≤ 1 :=
    le_of_tendsto ((tendsto_partialPressure_paramPressure 1 J hα).comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall hpart_le)
  exact le_of_not_gt fun hgt ↦
    not_lt_of_ge hp1 ((lt_critPotential_iff (d := d) (1 : ℝ) J hα).1 (by simpa using hgt))

/-- Whenever `critPotential d J α < ⊤`, `paramActivity` admits a Gibbs measure at criticality. -/
theorem gibbsMeasures_critPotential_nonempty_of_lt_top {J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : critPotential d J α < ⊤) :
    (gibbsMeasures (paramActivity d (critPotential d J α).toReal J α)).Nonempty := by
  have hJ : 0 < J := by
    by_contra hle; rw [not_lt] at hle
    exact hcrit.ne (critPotential_eq_top_of_nonpos hα hle)
  have hcrit_pos := critPotential_pos (d := d) J hα
  have hcrit_ne_bot : critPotential d J α ≠ ⊥ :=
    bot_lt_iff_ne_bot.1 ((EReal.bot_lt_coe 0).trans hcrit_pos)
  let μc : ℝ := (critPotential d J α).toReal
  have hμc_eq : (μc : EReal) = critPotential d J α :=
    EReal.coe_toReal hcrit.ne hcrit_ne_bot
  have hpc_eq : paramPressure d μc J α = μc :=
    (paramPressure_eq_of_eq_critPotential (d := d) hα hμc_eq.symm).2
  let b : ℝ := (2 : ℝ) ^ (α * (d : ℝ))
  have hb : 1 < b := Real.one_lt_rpow one_lt_two (mul_pos hα.1 (Nat.cast_pos.2 (NeZero.pos d)))
  have hexp_zero : Tendsto (fun m : ℕ ↦ Real.exp (-J * b ^ (m : ℤ))) atTop (nhds 0) :=
    (summable_exp_neg_mul_zpow hJ hb 0 |>.congr fun m ↦ by simp).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hexp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hpsi_ge : ∀ m : ℕ, N ≤ m → 1 / 2 ≤ paramPsi d μc J α m := fun m hm ↦ by
    by_contra hlt_half; rw [not_le] at hlt_half
    have hev : ∀ᶠ t in nhds μc, paramPsi d t J α m < 1 / 2 :=
      (continuous_paramPsi J α m).continuousAt.eventually (Iio_mem_nhds hlt_half)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    let t : ℝ := μc - δ / 2
    have ht_lt : t < μc := by dsimp [t]; linarith
    have ht_psi_m : paramPsi d t J α m ≤ 1 / 2 := by
      have hdist : dist t μc < δ := by
        rw [Real.dist_eq, show t - μc = -(δ / 2) by dsimp [t]; ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      exact (hδ hdist).le
    have ht_psi_add : ∀ k : ℕ, paramPsi d t J α (m + k) ≤ 1 / 2 := fun k ↦ by
      induction k with
      | zero => simpa using ht_psi_m
      | succ k ih =>
        rw [← add_assoc, paramPsi_succ]
        have hexp_le : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + k + 1 : ℕ) : ℝ)) * J) ≤
            1 / 4 := by
          have hb_eq : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + k + 1 : ℕ) : ℝ)) * J) =
              Real.exp (-J * b ^ ((m + k + 1 : ℕ) : ℤ)) := by
            congr 1; rw [neg_mul, neg_mul, mul_comm J _]; congr 1; dsimp only [b]
            rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
            congr 1
          rw [hb_eq]
          exact hN (m + k + 1) (by omega)
        have hpow_le : (paramPsi d t J α (m + k)) ^ (2 ^ d) ≤ 1 / 4 := by
          have h2d : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos (NeZero.pos d)
          calc (paramPsi d t J α (m + k)) ^ (2 ^ d) ≤ (1 / 2 : ℝ) ^ (2 ^ d) :=
                pow_le_pow_left₀ (paramPsi_pos t J α _).le ih _
            _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2d
            _ = 1 / 4 := by norm_num
        linarith
    have hpart_le : ∀ k : ℕ, partialPressure (paramActivity d t J α) ((m + k : ℕ) : ℤ) ≤ t :=
      fun k ↦ by
        have hexp : Real.exp ((2 : ℝ) ^ (d * (m + k)) *
            (partialPressure (paramActivity d t J α) ((m + k : ℕ) : ℤ) - t)) ≤ 1 := by
          rw [← paramPsi_eq_exp_partialPressure]; linarith [ht_psi_add k]
        have hmul := Real.exp_le_one_iff.1 hexp
        linarith [nonpos_of_mul_nonpos_right hmul
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d * (m + k)))]
    have hpt_le : paramPressure d t J α ≤ t := by
      have htend := ((tendsto_partialPressure_paramPressure (d := d) t J hα).comp
        tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat m)
      exact le_of_tendsto htend (Eventually.of_forall fun k ↦ by
        simpa only [Function.comp_def, add_comm] using hpart_le k)
    have ht_crit : (t : EReal) < critPotential d J α :=
      hμc_eq ▸ EReal.coe_lt_coe_iff.2 ht_lt
    exact not_lt_of_ge hpt_le ((lt_critPotential_iff (d := d) t J hα).1 ht_crit)
  rw [gibbsMeasures_nonempty_iff_of_isHomogeneous (isHomogeneous_paramActivity d μc J α)]
  refine ⟨summable_neg_scales_paramActivity μc J α, ?_⟩
  refine summable_effActivity_of_eventually_exp_bound (C := (2 : ℝ) ^ (2 ^ d)) hJ hb (N + 1)
    fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [effActivity_originCube_succ_eq]
  have hm_ge : N ≤ m := by omega
  have hpow_ge : ((1 / 2 : ℝ) ^ (2 ^ d)) ≤ (paramPsi d μc J α m) ^ (2 ^ d) :=
    pow_le_pow_left₀ (by norm_num) (hpsi_ge m hm_ge) _
  have hdiv_le : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + 1 : ℕ) : ℝ)) * J) /
      (paramPsi d μc J α m) ^ (2 ^ d) ≤
      (2 : ℝ) ^ (2 ^ d) * Real.exp (-J * b ^ ((m + 1 : ℕ) : ℤ)) := by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ d) := by positivity
    have h1 : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + 1 : ℕ) : ℝ)) * J) /
        (paramPsi d μc J α m) ^ (2 ^ d) ≤
        Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + 1 : ℕ) : ℝ)) * J) / (1 / 2 : ℝ) ^ (2 ^ d) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hpow_pos hpow_ge
    have h2 : Real.exp (-(2 : ℝ) ^ (α * (d : ℝ) * ((m + 1 : ℕ) : ℝ)) * J) /
        (1 / 2 : ℝ) ^ (2 ^ d) = (2 : ℝ) ^ (2 ^ d) * Real.exp (-J * b ^ ((m + 1 : ℕ) : ℤ)) := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm _ ((2 : ℝ) ^ (2 ^ d))]
      congr 2; rw [neg_mul, neg_mul, mul_comm J _]; congr 1; dsimp only [b]
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
      congr 1
    exact h1.trans_eq h2
  exact hdiv_le

/-- Intended-domain coexistence non-vacuity: for every `J ≥ 3` and `α ∈ (0, 1)`, the critical
chemical potential is finite (`≤ 1`) and admits a critical Gibbs measure. -/
theorem coexistence_nonvacuous_of_three_le {J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hJ : 3 ≤ J) :
    critPotential d J α ≤ 1 ∧ critPotential d J α < ⊤ ∧
      (gibbsMeasures (paramActivity d (critPotential d J α).toReal J α)).Nonempty := by
  have hle : critPotential d J α ≤ 1 := critPotential_le_one_of_three_le hα hJ
  have hlt : critPotential d J α < ⊤ := hle.trans_lt (EReal.coe_lt_top 1)
  exact ⟨hle, hlt, gibbsMeasures_critPotential_nonempty_of_lt_top hα hlt⟩

end

/-- Existence of finite coupling thresholds `0 ≤ J₁ ≤ J₂` partitioning the phase diagram into the
unbounded-critical-potential regime, the continuous-transition gap, and the first-order
coexistence regime. -/
theorem critPotential_coupling_regimes (d : ℕ) [NeZero d] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ J₁ J₂ : ℝ, 0 ≤ J₁ ∧ J₁ ≤ J₂ ∧
      (∀ J : ℝ, J < J₁ ∨ J = 0 → critPotential d J α = ⊤) ∧
      (∀ J ∈ Set.Ioo J₁ J₂, critPotential d J α < ⊤ ∧
        gibbsMeasures (paramActivity d (critPotential d J α).toReal J α) = ∅) ∧
      (∀ J > J₂, critPotential d J α < ⊤ ∧
        (gibbsMeasures (paramActivity d (critPotential d J α).toReal J α)).Nonempty) := by
  let S₁ : Set ℝ := {J : ℝ | critPotential d J α = ⊤}
  have h0_mem : (0 : ℝ) ∈ S₁ := critPotential_eq_top_of_nonpos hα le_rfl
  have hbdd : BddAbove S₁ := ⟨3, fun J hJ ↦ by
    by_contra hgt; rw [not_le] at hgt
    exact (critPotential_le_one_of_three_le hα hgt.le |>.trans_lt (EReal.coe_lt_top 1)).ne hJ⟩
  refine ⟨sSup S₁, sSup S₁, le_csSup hbdd h0_mem, le_rfl, ?_, fun _ hJ ↦
    absurd (hJ.1.trans hJ.2) (lt_irrefl _), ?_⟩
  · rintro J (hJ_lt | rfl)
    · obtain ⟨J', hJ'_mem, hJJ'⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hJ_lt
      exact top_unique (hJ'_mem ▸ critPotential_antitone hα hJJ'.le)
    · exact h0_mem
  · intro J hJ_gt
    have hnot : J ∉ S₁ := notMem_of_csSup_lt hJ_gt hbdd
    have hlt : critPotential d J α < ⊤ := lt_top_iff_ne_top.2 hnot
    exact ⟨hlt, gibbsMeasures_critPotential_nonempty_of_lt_top hα hlt⟩

end CriticalPotentialAndPhaseTrichotomy

end Papers.arxiv_2406_06249
