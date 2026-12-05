/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Tominec, Josefin Ahlkrona, Malte
   Braack, "Well-posedness of the Stokes problem under modified pressure Dirichlet boundary
   conditions", arXiv:2407.15971, https://arxiv.org/abs/2407.15971, DOI:
   https://doi.org/10.1007/s10543-025-01068-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Papers.arxiv_2407_15971.PressureSpaces

/-!
# Mixed Saddle-Point Formulation, Babuška–Brezzi Well-Posedness, and Weak Stokes Problem

Formalization of the dual-norm supremum characterization, the abstract mixed saddle-point
problem and repaired Babuška–Brezzi well-posedness theorem, and the weak Stokes problem and
errata counterexamples in Section 2.1 and Section 2.2 of Tominec--Ahlkrona--Braack
(`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».strongDual_norm_eq_iSup_div`,
  `Papers.«arxiv-2407.15971».strongDual_norm_eq_iSup_abs_div`: unconditional supremum
  characterizations of the dual norm on `StrongDual ℝ V`.
* `Papers.«arxiv-2407.15971».IsMixedSolution`,
  `Papers.«arxiv-2407.15971».isMixedSolution_def`,
  `Papers.«arxiv-2407.15971».isMixedSolution_iff`,
  `Papers.«arxiv-2407.15971».babuska_brezzi`,
  `Papers.«arxiv-2407.15971».babuska_brezzi_clm`: abstract mixed saddle-point system and
  repaired Babuška–Brezzi well-posedness theorem with explicit quadratic coercivity and
  primal/multiplier a priori bounds.
* `Papers.«arxiv-2407.15971».stokesFormA`, `Papers.«arxiv-2407.15971».stokesFormA_apply`,
  `Papers.«arxiv-2407.15971».stokesFormA_norm_le`,
  `Papers.«arxiv-2407.15971».stokesFormA_continuous_bound`,
  `Papers.«arxiv-2407.15971».exists_stokesFormA_coercive`,
  `Papers.«arxiv-2407.15971».stokesFormB`, `Papers.«arxiv-2407.15971».stokesFormB_apply`,
  `Papers.«arxiv-2407.15971».stokesFormB_norm_le`,
  `Papers.«arxiv-2407.15971».stokesFormB_continuous_bound`,
  `Papers.«arxiv-2407.15971».IsStokesSolution`,
  `Papers.«arxiv-2407.15971».isStokesSolution_def`,
  `Papers.«arxiv-2407.15971».isStokesSolution_iff_forms`,
  `Papers.«arxiv-2407.15971».isStokesSolution_iff`: continuous Stokes bilinear forms and weak
  Stokes mixed formulation on $H^1_0(\Omega)^d \times L^2_\Delta(\Omega)$.
* `Papers.«arxiv-2407.15971».not_linear_coercive_of_continuousBilin`,
  `Papers.«arxiv-2407.15971».stokesFormA_not_linear_coercive`,
  `Papers.«arxiv-2407.15971».exists_zero_coercive_saddlePoint_not_wellPosed`,
  `Papers.«arxiv-2407.15971».not_exists_fixed_primal_infsup`: counterexamples showing why
  linear-in-norm coercivity, `C_A = 0`, and fixing `u` instead of taking a supremum over
  `v : V` fail in the abstract Babuška–Brezzi hypotheses.

## Source correspondence

* Section 2.1 (`\label{sec:preliminaries}`): `strongDual_norm_eq_iSup_div`,
  `strongDual_norm_eq_iSup_abs_div`.
* Section 2.2 (`\label{sec:problem_formulation}`, `\label{eq:pstokes}`,
  `\label{eq:mixed_problem}`, `\label{theorem:babuska_brezzi}`): `stokesFormA`,
  `stokesFormB`, `IsStokesSolution`, `IsMixedSolution`, `babuska_brezzi`, `babuska_brezzi_clm`,
  `not_linear_coercive_of_continuousBilin`, `stokesFormA_not_linear_coercive`,
  `exists_zero_coercive_saddlePoint_not_wellPosed`, `not_exists_fixed_primal_infsup`.

## Formalization notes

* In Section 2.2 (`\label{theorem:babuska_brezzi}`,
  `\label{eq:problem_formulation:a_coercive}`, `\label{eq:problem_formulation:b_infsup}`): the
  first display omits the exponent `2` on $\|\bm u\|_{\bm V}$ (writing
  $a(\bm u, \bm u) \ge C_A \|\bm u\|_{\bm V}$ rather than $C_A \|\bm u\|_{\bm V}^2$) and leaves
  $C_A > 0$, $C_D > 0$ implicit, while the inf–sup display writes
  $b(\bm u, q) / \|\bm u\|_{\bm V}$ with $\bm u$ instead of the supremum variable $\bm v$.
  Positive linear-in-norm coercivity is impossible for any continuous bilinear form on a
  nontrivial normed space (`not_linear_coercive_of_continuousBilin`,
  `stokesFormA_not_linear_coercive`), no fixed primal vector $\bm u$ can satisfy
  $C_D \|q\| \le b(\bm u, q) / \|\bm u\|$ for all $q$ when $Q$ is nontrivial and $C_D > 0$
  (`not_exists_fixed_primal_infsup`), and at $C_A = 0$ all four literal inequalities can hold
  while both existence and uniqueness fail (`exists_zero_coercive_saddlePoint_not_wellPosed`).
  Restoring $C_A > 0$, quadratic coercivity $C_A \|\bm u\|^2 \le a(\bm u, \bm u)$, $C_D > 0$,
  and the test variable $\bm v$ yields full well-posedness (`babuska_brezzi`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Dual-Norm Supremum Characterization -/

section DualNormSupremum

private lemma bddAbove_strongDual_div {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (q : StrongDual ℝ V) : BddAbove (Set.range fun v : V ↦ q v / ‖v‖) := by
  refine ⟨‖q‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : ‖v‖ = 0
  · have hqv : ‖q v‖ ≤ 0 := (q.le_opNorm v).trans_eq (by rw [hv, mul_zero])
    have hq0 : q v = 0 := norm_eq_zero.mp (le_antisymm hqv (norm_nonneg _))
    dsimp only
    rw [hq0, zero_div]
    exact norm_nonneg q
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    refine (div_le_iff₀ hvpos).mpr ?_
    exact (le_abs_self (q v)).trans (by rw [← Real.norm_eq_abs]; exact q.le_opNorm v)

private lemma bddAbove_strongDual_abs_div {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (q : StrongDual ℝ V) :
    BddAbove (Set.range fun v : V ↦ |q v| / ‖v‖) := by
  refine ⟨‖q‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : ‖v‖ = 0
  · have hqv : ‖q v‖ ≤ 0 := (q.le_opNorm v).trans_eq (by rw [hv, mul_zero])
    have hq0 : q v = 0 := norm_eq_zero.mp (le_antisymm hqv (norm_nonneg _))
    dsimp only
    rw [hq0, abs_zero, zero_div]
    exact norm_nonneg q
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    refine (div_le_iff₀ hvpos).mpr ?_
    rw [← Real.norm_eq_abs]
    exact q.le_opNorm v

/-- Unconditional supremum characterization of the operator norm on `StrongDual ℝ V` using
signed quotients `q v / ‖v‖` (note `0 / 0 = 0` at `v = 0`). -/
theorem strongDual_norm_eq_iSup_div {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (q : StrongDual ℝ V) :
    ‖q‖ = ⨆ v : V, q v / ‖v‖ := by
  have hbdd_div := bddAbove_strongDual_div q
  have hbdd_abs := bddAbove_strongDual_abs_div q
  have hle_abs : ⨆ v : V, |q v| / ‖v‖ ≤ ⨆ v : V, q v / ‖v‖ := by
    refine ciSup_le fun v ↦ ?_
    rcases le_total 0 (q v) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_ciSup hbdd_div v
    · rw [abs_of_nonpos hneg, ← map_neg, ← norm_neg v]
      exact le_ciSup hbdd_div (-v)
  have hle_norm : ‖q‖ ≤ ⨆ v : V, |q v| / ‖v‖ := by
    have hnonneg : 0 ≤ ⨆ v : V, |q v| / ‖v‖ := by
      have h0 : |q 0| / ‖(0 : V)‖ = 0 := by simp
      rw [← h0]
      exact le_ciSup hbdd_abs 0
    refine q.opNorm_le_bound hnonneg fun v ↦ ?_
    by_cases hv : ‖v‖ = 0
    · have hqv : ‖q v‖ ≤ 0 := (q.le_opNorm v).trans_eq (by rw [hv, mul_zero])
      rw [hv, mul_zero]
      exact hqv
    · rw [Real.norm_eq_abs, ← div_mul_cancel₀ |q v| hv]
      exact mul_le_mul_of_nonneg_right (le_ciSup hbdd_abs v) (norm_nonneg v)
  have hnorm_le : ⨆ v : V, q v / ‖v‖ ≤ ‖q‖ := by
    refine ciSup_le fun v ↦ ?_
    by_cases hv : ‖v‖ = 0
    · rw [hv, div_zero]
      exact norm_nonneg q
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      exact (div_le_iff₀ hvpos).mpr
        ((le_abs_self (q v)).trans (by rw [← Real.norm_eq_abs]; exact q.le_opNorm v))
  exact le_antisymm (hle_norm.trans hle_abs) hnorm_le

/-- Unconditional supremum characterization of the operator norm on `StrongDual ℝ V` using
absolute quotients `|q v| / ‖v‖`. -/
theorem strongDual_norm_eq_iSup_abs_div {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (q : StrongDual ℝ V) :
    ‖q‖ = ⨆ v : V, |q v| / ‖v‖ := by
  have h1 : ⨆ v : V, q v / ‖v‖ ≤ ⨆ v : V, |q v| / ‖v‖ :=
    ciSup_mono (bddAbove_strongDual_abs_div q) fun v ↦
      div_le_div_of_nonneg_right (le_abs_self _) (norm_nonneg v)
  have h2 : ⨆ v : V, |q v| / ‖v‖ ≤ ‖q‖ := by
    refine ciSup_le fun v ↦ ?_
    by_cases hv : ‖v‖ = 0
    · rw [hv, div_zero]
      exact norm_nonneg q
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      exact (div_le_iff₀ hvpos).mpr (by rw [← Real.norm_eq_abs]; exact q.le_opNorm v)
  exact le_antisymm (by rw [strongDual_norm_eq_iSup_div q]; exact h1) h2

end DualNormSupremum

/-! ### 2. Abstract Mixed Saddle-Point Formulation and Repaired Babuška–Brezzi -/

section MixedProblem

/-- Abstract mixed saddle-point problem: find `(u, p) ∈ V × Q` satisfying `a u v + b v p = f v`
for all `v : V` and `b u q = 0` for all `q : Q`. -/
def IsMixedSolution {V Q : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid Q] [Module ℝ Q] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (f : StrongDual ℝ V) (u : V) (p : Q) : Prop :=
  (∀ v : V, a u v + b v p = f v) ∧ (∀ q : Q, b u q = 0)

/-- Definitional unfolding of `IsMixedSolution`. -/
theorem isMixedSolution_def {V Q : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid Q] [Module ℝ Q] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (f : StrongDual ℝ V) (u : V) (p : Q) :
    IsMixedSolution a b f u p = ((∀ v : V, a u v + b v p = f v) ∧ (∀ q : Q, b u q = 0)) := by
  rfl

/-- Equivalence characterization of `IsMixedSolution`. -/
@[simp, grind =]
theorem isMixedSolution_iff {V Q : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid Q] [Module ℝ Q] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    {f : StrongDual ℝ V} {u : V} {p : Q} :
    IsMixedSolution a b f u p ↔ (∀ v : V, a u v + b v p = f v) ∧ (∀ q : Q, b u q = 0) := by
  rfl

private lemma abs_bilin_le_of_le {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {C : ℝ}
    (hB : ∀ v w, B v w ≤ C * ‖v‖ * ‖w‖) (v : V) (w : W) :
    ‖B v w‖ ≤ max C 0 * ‖v‖ * ‖w‖ := by
  rw [Real.norm_eq_abs]
  have h1 : B v w ≤ max C 0 * ‖v‖ * ‖w‖ :=
    (hB v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v)) (norm_nonneg w))
  have h2 : -B v w ≤ max C 0 * ‖v‖ * ‖w‖ := by
    have hneg := hB (-v) w
    rw [map_neg, LinearMap.neg_apply, norm_neg] at hneg
    exact hneg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v)) (norm_nonneg w))
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Repaired Babuška–Brezzi Well-Posedness Theorem**: on real Hilbert spaces `V` and `Q`,
quadratic coercivity `C_A * ‖u‖ ^ 2 ≤ a u u` (`0 < C_A`), continuity of `a` and `b`, and the LBB
inf–sup condition `C_D * ‖q‖ ≤ ⨆ v, b v q / ‖v‖` (`0 < C_D`) guarantee existence, uniqueness, and
the stability bounds `‖u‖ ≤ C_A⁻¹ * ‖f‖` and `‖p‖ ≤ C_D⁻¹ * (1 + C_B / C_A) * ‖f‖`. -/
theorem babuska_brezzi {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ) {C_A C_B C_C C_D : ℝ}
    (hCA : 0 < C_A) (ha_coer : ∀ u : V, C_A * ‖u‖ ^ 2 ≤ a u u)
    (ha_cont : ∀ u v : V, a u v ≤ C_B * ‖u‖ * ‖v‖)
    (hb_cont : ∀ u : V, ∀ q : Q, b u q ≤ C_C * ‖u‖ * ‖q‖)
    (hCD : 0 < C_D) (hb_infsup : ∀ q : Q, C_D * ‖q‖ ≤ ⨆ v : V, b v q / ‖v‖)
    (f : StrongDual ℝ V) :
    (∃! up : V × Q, IsMixedSolution a b f up.1 up.2) ∧
      ∀ u p, IsMixedSolution a b f u p →
        ‖u‖ ≤ C_A⁻¹ * ‖f‖ ∧ ‖p‖ ≤ C_D⁻¹ * (1 + C_B / C_A) * ‖f‖ := by
  let a_clm : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ a (max C_B 0) (abs_bilin_le_of_le a ha_cont)
  let b_clm : V →L[ℝ] Q →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ b (max C_C 0) (abs_bilin_le_of_le b hb_cont)
  have ha_ker : ∀ v ∈ b_clm.ker, C_A * ‖v‖ ^ 2 ≤ a_clm v v := fun v _ ↦ ha_coer v
  have hb_lbb : b_clm.flip.SatisfiesInfSupWith C_D := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨hCD, fun q ↦ ?_⟩
    rw [strongDual_norm_eq_iSup_div (b_clm.flip q)]
    simpa only [b_clm, ContinuousLinearMap.flip_apply, LinearMap.mkContinuous₂_apply] using
      hb_infsup q
  have hex : ∃! up : V × Q, IsMixedSolution a b f up.1 up.2 := by
    simpa only [isMixedSolution_iff, a_clm, b_clm, LinearMap.mkContinuous₂_apply,
      zero_apply] using ContinuousLinearMap.existsUnique_saddlePoint hCA ha_ker hb_lbb f 0
  refine ⟨hex, fun u p hsol ↦ ?_⟩
  have hup_eq :
      (u, p) = ContinuousLinearMap.brezziSolution a_clm b_clm hCA ha_ker hb_lbb f 0 :=
    ContinuousLinearMap.eq_brezziSolution hCA ha_ker hb_lbb hsol.1 hsol.2
  have hu_eq :
      u = ContinuousLinearMap.brezziPrimal a_clm b_clm hCA ha_ker hb_lbb f 0 := by
    simpa [ContinuousLinearMap.brezziSolution_fst] using congrArg Prod.fst hup_eq
  have hp_eq :
      p = ContinuousLinearMap.brezziMultiplier a_clm b_clm hCA ha_ker hb_lbb f 0 := by
    simpa [ContinuousLinearMap.brezziSolution_snd] using congrArg Prod.snd hup_eq
  have hu_bound : ‖u‖ ≤ C_A⁻¹ * ‖f‖ := by
    rw [hu_eq]
    have hle := ContinuousLinearMap.norm_brezziPrimal_le a_clm b_clm hCA ha_ker hb_lbb f 0
    simpa [norm_zero, mul_zero, add_zero, one_div] using hle
  refine ⟨hu_bound, ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hf0 : f = 0 := by
      ext v
      rw [Subsingleton.elim v 0, map_zero, zero_apply]
    have hp0 : p = 0 := by
      have hsup : ⨆ v : V, b v p / ‖v‖ = 0 := by
        have hconst : (fun v : V ↦ b v p / ‖v‖) = fun _ ↦ (0 : ℝ) := by
          funext v
          rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply, zero_div]
        rw [hconst]
        simp
      have hle0 := hb_infsup p
      rw [hsup] at hle0
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle0 hCD) (norm_nonneg p))
    simp [hp0, hf0]
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
    have hu₀pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    have hCAB : C_A ≤ C_B := by
      have h1 := ha_coer u₀
      have h2 := ha_cont u₀ u₀
      rw [mul_assoc, ← sq] at h2
      nlinarith
    have hCB0 : 0 ≤ C_B := hCA.le.trans hCAB
    have ha_norm : ‖a_clm‖ ≤ C_B :=
      (LinearMap.mkContinuous₂_norm_le a (le_max_right C_B 0)
        (abs_bilin_le_of_le a ha_cont)).trans_eq (max_eq_left hCB0)
    rw [hp_eq]
    have hle :=
      ContinuousLinearMap.norm_brezziMultiplier_le a_clm b_clm hCA ha_ker hb_lbb f 0
    simp only [norm_zero, mul_zero, add_zero, one_div] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr hCD.le)) (norm_nonneg f))
    gcongr

/-- Continuous-bilinear-form specialization of `babuska_brezzi`, using `‖a‖` and `‖b‖` directly
without explicit continuity constants `C_B, C_C`. -/
theorem babuska_brezzi_clm {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {C_A C_D : ℝ}
    (hCA : 0 < C_A) (ha_coer : ∀ u : V, C_A * ‖u‖ ^ 2 ≤ a u u)
    (hCD : 0 < C_D) (hb_infsup : ∀ q : Q, C_D * ‖q‖ ≤ ⨆ v : V, b v q / ‖v‖)
    (f : StrongDual ℝ V) :
    (∃! up : V × Q, IsMixedSolution a.toLinearMap₁₂ b.toLinearMap₁₂ f up.1 up.2) ∧
      ∀ u p, IsMixedSolution a.toLinearMap₁₂ b.toLinearMap₁₂ f u p →
        ‖u‖ ≤ C_A⁻¹ * ‖f‖ ∧ ‖p‖ ≤ C_D⁻¹ * (1 + ‖a‖ / C_A) * ‖f‖ :=
  babuska_brezzi a.toLinearMap₁₂ b.toLinearMap₁₂ hCA ha_coer
    (fun u v ↦ (le_abs_self (a u v)).trans
      (by rw [← Real.norm_eq_abs]; exact a.le_opNorm₂ u v))
    (fun u q ↦ (le_abs_self (b u q)).trans
      (by rw [← Real.norm_eq_abs]; exact b.le_opNorm₂ u q))
    hCD hb_infsup f

end MixedProblem

/-! ### 3. Stokes Bilinear Forms and Weak Stokes Problem -/

section StokesForms

variable {d : ℕ}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Viscous Stokes bilinear form $a(\bm u, \bm v) = (\nabla \bm u, \nabla \bm v)_{L^2(\Omega)}$
as a continuous bilinear form on `SobolevH10Vec Ω`. -/
def stokesFormA (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →L[ℝ] SobolevH10Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (velocityGradForm Ω) 1 fun u v ↦ by
    rw [velocityGradForm_apply, Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_sobolevH10VecGradL_le u) (norm_sobolevH10VecGradL_le v)
        (norm_nonneg _) (norm_nonneg _))

/-- Evaluation formula for `stokesFormA`. -/
@[simp, grind =]
theorem stokesFormA_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : SobolevH10Vec Ω) :
    stokesFormA Ω u v = ⟪sobolevH10VecGradL u, sobolevH10VecGradL v⟫_ℝ := by
  simp [stokesFormA, velocityGradForm_apply]

/-- Operator-norm bound `‖stokesFormA Ω‖ ≤ 1`. -/
theorem stokesFormA_norm_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ‖stokesFormA Ω‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Continuity bound `stokesFormA Ω u v ≤ 1 * ‖u‖ * ‖v‖`. -/
theorem stokesFormA_continuous_bound (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : SobolevH10Vec Ω) : stokesFormA Ω u v ≤ 1 * ‖u‖ * ‖v‖ :=
  (le_abs_self _).trans <| by
    rw [stokesFormA_apply, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_sobolevH10VecGradL_le u) (norm_sobolevH10VecGradL_le v)
        (norm_nonneg _) (norm_nonneg _))

/-- Coercivity of `stokesFormA Ω` on bounded open domains `Ω ⊆ ℝ^d` via the Dirichlet Poincaré
inequality on `SobolevH10Vec Ω`. -/
theorem exists_stokesFormA_coercive {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_A > 0, ∀ u : SobolevH10Vec Ω, C_A * ‖u‖ ^ 2 ≤ stokesFormA Ω u u := by
  obtain ⟨C, hC, hpoinc⟩ := poincare_sobolevH10Vec (Ω := Ω) hb
  refine ⟨C, hC, fun u ↦ ?_⟩
  simpa only [stokesFormA_apply, real_inner_self_eq_norm_sq, ← ContinuousLinearMap.comp_apply,
    ← sobolevH10VecGradL_def] using hpoinc u

/-- Divergence–pressure coupling form $b(\bm u, q) = -(\nabla \cdot \bm u, q)_{L^2(\Omega)}$
as a continuous bilinear form on `SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ`. -/
def stokesFormB (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →L[ℝ] l2VanishingOnSubmodule Ω Δ →L[ℝ] ℝ :=
  -(innerSL ℝ).bilinearComp (sobolevDivH10L (Ω := Ω)) (l2VanishingOnSubmodule Ω Δ).subtypeL

/-- Evaluation formula for `stokesFormB`. -/
@[simp, grind =]
theorem stokesFormB_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH10Vec Ω)
    (q : l2VanishingOnSubmodule Ω Δ) :
    stokesFormB Ω Δ u q = -⟪sobolevDivH10L u, q.1⟫_ℝ := by
  simp only [stokesFormB, neg_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  rfl

private lemma stokesFormB_bound (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    (u : SobolevH10Vec Ω) (q : l2VanishingOnSubmodule Ω Δ) :
    ‖stokesFormB Ω Δ u q‖ ≤ Real.sqrt (d : ℝ) * ‖u‖ * ‖q‖ := by
  rw [stokesFormB_apply, norm_neg, Real.norm_eq_abs, ← Submodule.norm_coe q]
  have hdiv : ‖sobolevDivH10L u‖ ≤ Real.sqrt (d : ℝ) * ‖u‖ :=
    (norm_sobolevDivH10L_le_sqrt_dim_mul_grad u).trans
      (mul_le_mul_of_nonneg_left
        (by rw [formNorm_velocityGradForm_eq]; exact norm_sobolevH10VecGradL_le u)
        (Real.sqrt_nonneg _))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg q.1))

/-- Operator-norm bound `‖stokesFormB Ω Δ‖ ≤ √d`. -/
theorem stokesFormB_norm_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    ‖stokesFormB Ω Δ‖ ≤ Real.sqrt (d : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (Real.sqrt_nonneg _) (stokesFormB_bound Ω Δ)

/-- Continuity bound `stokesFormB Ω Δ u q ≤ √d * ‖u‖ * ‖q‖`. -/
theorem stokesFormB_continuous_bound (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH10Vec Ω)
    (q : l2VanishingOnSubmodule Ω Δ) :
    stokesFormB Ω Δ u q ≤ Real.sqrt (d : ℝ) * ‖u‖ * ‖q‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact stokesFormB_bound Ω Δ u q)

/-- Weak formulation of the Stokes problem on $H^1_0(\Omega)^d \times L^2_\Delta(\Omega)$. -/
def IsStokesSolution (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : StrongDual ℝ (SobolevH10Vec Ω))
    (u : SobolevH10Vec Ω) (p : l2VanishingOnSubmodule Ω Δ) : Prop :=
  IsMixedSolution (stokesFormA Ω).toLinearMap₁₂ (stokesFormB Ω Δ).toLinearMap₁₂ f u p

/-- Definitional unfolding of `IsStokesSolution`. -/
theorem isStokesSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : StrongDual ℝ (SobolevH10Vec Ω))
    (u : SobolevH10Vec Ω) (p : l2VanishingOnSubmodule Ω Δ) :
    IsStokesSolution Ω Δ f u p =
      IsMixedSolution (stokesFormA Ω).toLinearMap₁₂
        (stokesFormB Ω Δ).toLinearMap₁₂ f u p := by
  rfl

/-- Bilinear-form characterization of `IsStokesSolution`. -/
theorem isStokesSolution_iff_forms {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} {f : StrongDual ℝ (SobolevH10Vec Ω)}
    {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ} :
    IsStokesSolution Ω Δ f u p ↔
      (∀ v : SobolevH10Vec Ω, stokesFormA Ω u v + stokesFormB Ω Δ v p = f v) ∧
        (∀ q : l2VanishingOnSubmodule Ω Δ, stokesFormB Ω Δ u q = 0) := by
  simp only [isStokesSolution_def, isMixedSolution_iff,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- Variational characterization of `IsStokesSolution`:
`⟪∇u, ∇v⟫ - ⟪div v, p⟫ = f v` for all `v ∈ H¹₀(Ω)^d` and `⟪div u, q⟫ = 0` for all
`q ∈ L²_Δ(Ω)`. -/
@[simp, grind =]
theorem isStokesSolution_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} {f : StrongDual ℝ (SobolevH10Vec Ω)}
    {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ} :
    IsStokesSolution Ω Δ f u p ↔
      (∀ v : SobolevH10Vec Ω,
        ⟪sobolevH10VecGradL u, sobolevH10VecGradL v⟫_ℝ - ⟪sobolevDivH10L v, p.1⟫_ℝ = f v) ∧
        (∀ q : l2VanishingOnSubmodule Ω Δ, ⟪sobolevDivH10L u, q.1⟫_ℝ = 0) := by
  simp only [isStokesSolution_iff_forms, stokesFormA_apply, stokesFormB_apply, ← sub_eq_add_neg,
    neg_eq_zero]

end StokesForms

/-! ### 4. Saddle-Point Errata Counterexamples -/

section ErrataCounterexamples

/-- **No positive continuous bilinear form is linearly coercive**: on any nontrivial real normed
space `V`, if `∀ u : V, C_A * ‖u‖ ≤ a u u` for a continuous bilinear form `a`, then `C_A ≤ 0`. -/
theorem not_linear_coercive_of_continuousBilin {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] (a : V →L[ℝ] V →L[ℝ] ℝ) {C_A : ℝ}
    (h : ∀ u : V, C_A * ‖u‖ ≤ a u u) : C_A ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hauu : 0 < a u u := by
    have hu0 := h u
    have hpos_lhs : 0 < C_A * ‖u‖ := mul_pos hpos hunorm
    linarith
  let t : ℝ := (C_A * ‖u‖) / (2 * a u u)
  have ht : 0 < t := div_pos (mul_pos hpos hunorm) (by linarith)
  have htu := h (t • u)
  have hlhs : C_A * ‖t • u‖ = C_A * t * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    ring
  have hrhs : a (t • u) (t • u) = t * (C_A * ‖u‖ / 2) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    dsimp [t]
    field_simp [hauu.ne']
  rw [hlhs, hrhs] at htu
  nlinarith [mul_pos ht (mul_pos hpos hunorm)]

/-- In every positive dimension `d > 0` and nonempty open `Ω ⊆ ℝ^d`, the Stokes bilinear form
`stokesFormA Ω` fails the literal linear-in-norm coercivity inequality `C_A * ‖u‖ ≤ a u u` for
every `C_A > 0`. -/
theorem stokesFormA_not_linear_coercive {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {C_A : ℝ} (hCA : 0 < C_A) :
    ¬ ∀ u : SobolevH10Vec Ω, C_A * ‖u‖ ≤ stokesFormA Ω u u := by
  have instNontriv : Nontrivial (SobolevH10Vec Ω) := nontrivial_sobolevH10Vec hd hΩ
  intro h
  exact absurd (not_linear_coercive_of_continuousBilin (stokesFormA Ω) h) (not_le.mpr hCA)

/-- **Failure of well-posedness at `C_A = 0`**: on `EuclideanSpace ℝ (Fin 2) × ℝ` with `a = 0` and
`b = ContinuousLinearMap.brezziConstraintWitness`, all four literal inequalities with
`C_A = 0, C_B = 1, C_C = 1, C_D = 1` hold, yet both uniqueness (for `f = 0`) and existence
(for `f = EuclideanSpace.proj 0`) fail. -/
theorem exists_zero_coercive_saddlePoint_not_wellPosed :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := 0
    let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.brezziConstraintWitness
    (∀ u : EuclideanSpace ℝ (Fin 2), (0 : ℝ) * ‖u‖ ≤ a u u) ∧
    (∀ u v : EuclideanSpace ℝ (Fin 2), a u v ≤ (1 : ℝ) * ‖u‖ * ‖v‖) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), ∀ q : ℝ, b u q ≤ (1 : ℝ) * ‖u‖ * ‖q‖) ∧
    (∀ q : ℝ, (1 : ℝ) * ‖q‖ ≤ ⨆ v : EuclideanSpace ℝ (Fin 2), b v q / ‖v‖) ∧
    (∃ up₁ up₂ : EuclideanSpace ℝ (Fin 2) × ℝ, up₁ ≠ up₂ ∧
      IsMixedSolution a.toLinearMap₁₂ b.toLinearMap₁₂ 0 up₁.1 up₁.2 ∧
      IsMixedSolution a.toLinearMap₁₂ b.toLinearMap₁₂ 0 up₂.1 up₂.2) ∧
    (∃ f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ ∃ up : EuclideanSpace ℝ (Fin 2) × ℝ,
        IsMixedSolution a.toLinearMap₁₂ b.toLinearMap₁₂ f up.1 up.2) := by
  intro a b
  refine ⟨fun u ↦ by simp [a], fun u v ↦ ?_, fun u q ↦ ?_, fun q ↦ ?_, ?_, ?_⟩
  · simp only [a, zero_apply, one_mul]
    exact mul_nonneg (norm_nonneg u) (norm_nonneg v)
  · rw [one_mul, ContinuousLinearMap.brezziConstraintWitness_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1)
      (by rw [Real.norm_eq_abs]) (abs_nonneg q) (norm_nonneg u)
  · simp_rw [← b.flip_apply, ← strongDual_norm_eq_iSup_div (b.flip q)]
    exact ContinuousLinearMap.brezziWitness_hypotheses.2.2.mul_norm_le q
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨(e₀, 0), (0, 0), ?_, ?_, ?_⟩
    · intro heq
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) heq
      simp [e₀] at h0
    · rw [isMixedSolution_iff]
      refine ⟨fun v ↦ by simp [a, b], fun q ↦ by simp [b, e₀]⟩
    · rw [isMixedSolution_iff]
      refine ⟨fun v ↦ by simp [a, b], fun q ↦ by simp [b]⟩
  · refine ⟨EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2), ?_⟩
    rintro ⟨⟨u, p⟩, hsol⟩
    rw [isMixedSolution_iff] at hsol
    have h1 := hsol.1 (EuclideanSpace.single 0 (1 : ℝ))
    simp [a, b] at h1

/-- **Impossibility of a fixed-primal inf–sup condition**: for any nontrivial real normed space
`Q`, any `C_D > 0`, and any continuous bilinear form `b : V →L[ℝ] Q →L[ℝ] ℝ`, no fixed primal
vector `u : V` can satisfy `C_D * ‖q‖ ≤ b u q / ‖u‖` for all `q : Q` (showing that fixing `u`
instead of taking a supremum over `v : V` makes the inf–sup inequality impossible). -/
theorem not_exists_fixed_primal_infsup {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Nontrivial Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {C_D : ℝ} (hCD : 0 < C_D) :
    ∀ u : V, ¬ ∀ q : Q, C_D * ‖q‖ ≤ b u q / ‖u‖ := by
  intro u h
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  have hqpos : 0 < C_D * ‖q‖ := mul_pos hCD (norm_pos_iff.mpr hq)
  have h1 : C_D * ‖q‖ ≤ b u q / ‖u‖ := h q
  have h2 : C_D * ‖-q‖ ≤ b u (-q) / ‖u‖ := h (-q)
  rw [norm_neg, map_neg, neg_div] at h2
  linarith

end ErrataCounterexamples

end Papers.arxiv_2407_15971

end
