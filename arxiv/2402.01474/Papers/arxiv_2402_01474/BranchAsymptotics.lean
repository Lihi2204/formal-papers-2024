module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v3, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Generalized2F2
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamRoots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Sets.Opens

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSmoothness
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial

/-!
# Disk Eigenvalue Branches and Strong-Field Asymptotics (`arXiv:2402.01474v3`)

This module formalizes the explicit disk eigenvalue branches, Kummer root inversion, and
strong-field asymptotic expansion from Matthias Baur and Timo Weidl, *"Eigenvalues of the
magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field limit"*,
`arXiv:2402.01474v3` (`sn-article.tex`,
`NOTICE`), under standard Lean axioms:

1. **Disk domain and eigenvalue branches**: `diskDomain`, volume formulas, `diskBranch`, strict
   positivity, smoothness on `(0, ∞)`, radial monotonicity, normalized field anti-monotonicity,
   and the transcendental Kummer root characterization.
2. **Inversion between spatial and parameter Kummer roots**: `lem_am_zm_roots`,
   `contDiffOn_kummerPosRoot_left`, and `bijOn_kummerParamRoot`.
3. **Strong-field asymptotic expansion on disks**: `paramRootGap`, `kummerHeadPoly`,
   `kummerTailSeries`, `${}_2F_2` tail factorization and two-step bootstrap,
   `eigenvalue_lower_bound_disk`, and `eigenvalue_asymptotics_disk`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2402.01474v3`):
* `\label{eq:magnetic_disk_eigval_transcendental}`, `\label{eq:eigenvalue_lambda_a_m_relation}`:
  `diskDomain`, `diskBranch`, `kummerM_eq_zero_iff_exists_diskBranch`.
* `\label{lem:am_zm_roots}`: `lem_am_zm_roots`, `bijOn_kummerParamRoot`.
* `\label{thm:eigenvalue_asymptotics_disk}`, `\label{eq:eps_asymptotic}`:
  `paramRootGap`, `kummerHeadPoly`, `kummerTailSeries`, `kummerTailSeries_eq_hypergeometric2F2`,
  `paramRootGap_asymptotic`, `eigenvalue_lower_bound_disk`, `eigenvalue_asymptotics_disk`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01474

open Asymptotics Filter MeasureTheory Polynomial Set TopologicalSpace Topology
open scoped ContDiff Nat

/-! ### 1. Disk domain and explicit eigenvalue branches -/

/-- Open disk `D_R = B(0, R) ⊂ ℝ²` of radius `R`. -/
def diskDomain (R : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

/-- Definitional unfolding of `diskDomain`. -/
theorem diskDomain_def (R : ℝ) :
    diskDomain R = ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ := by
  rw [diskDomain]

/-- Carrier set of `diskDomain R`. -/
@[simp, grind =]
theorem coe_diskDomain (R : ℝ) :
    (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 R := by
  rw [diskDomain_def]
  rfl

/-- Membership in `diskDomain R` is `‖x‖ < R`. -/
@[simp, grind =]
theorem mem_diskDomain {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskDomain R ↔ ‖x‖ < R := by
  rw [← SetLike.mem_coe, coe_diskDomain, Metric.mem_ball, dist_zero_right]

/-- Nonemptiness of `diskDomain R` for `0 < R`. -/
theorem nonempty_diskDomain {R : ℝ} (hR : 0 < R) :
    (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, by simp [hR]⟩

/-- Two-dimensional Lebesgue measure `|D_R| = π R²` in `ℝ≥0∞` for `0 ≤ R`. -/
theorem volume_diskDomain {R : ℝ} (hR : 0 ≤ R) :
    volume (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [coe_diskDomain, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), mul_comm]

/-- Finite measure of `diskDomain R`. -/
theorem volume_diskDomain_ne_top (R : ℝ) :
    volume (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
  rw [coe_diskDomain, EuclideanSpace.volume_ball_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Real-valued area `volume.real D_R = π R²` for `0 ≤ R`. -/
theorem volume_real_diskDomain {R : ℝ} (hR : 0 ≤ R) :
    volume.real (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi * R ^ 2 := by
  rw [Measure.real_def, volume_diskDomain hR,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_nonneg (sq_nonneg R))]

/-- Explicit magnetic Dirichlet eigenvalue branch `λ_{m, l}(B)` on the disk `D_R`, parameterized by
radial index `m : ℕ` (`1 ≤ m`), angular momentum `l : ℤ`, and field strength `B : ℝ`. -/
def diskBranch (R : ℝ) (m : ℕ) (l : ℤ) (B : ℝ) : ℝ :=
  ((l : ℝ) + |(l : ℝ)| + 1 - 2 * Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2)) * B

/-- Definitional unfolding of `diskBranch`. -/
theorem diskBranch_def (R : ℝ) (m : ℕ) (l : ℤ) (B : ℝ) :
    diskBranch R m l B =
      ((l : ℝ) + |(l : ℝ)| + 1 -
        2 * Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2)) * B := by
  rw [diskBranch]

/-- Normalized branch `diskBranch R m l B / B` for `B ≠ 0`. -/
theorem diskBranch_div_field (R : ℝ) (m : ℕ) (l : ℤ) {B : ℝ} (hB : B ≠ 0) :
    diskBranch R m l B / B =
      (l : ℝ) + |(l : ℝ)| + 1 - 2 * Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2) := by
  rw [diskBranch_def]
  exact mul_div_cancel_right₀ _ hB

/-- Strict positivity `0 < λ_{m, l}(B)` for `1 ≤ m`, `0 < R`, and `0 < B`. -/
theorem diskBranch_pos {R B : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ) (hR : 0 < R) (hB : 0 < B) :
    0 < diskBranch R m l B := by
  rw [diskBranch_def]
  have hroot : Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2) < 0 :=
    Real.kummerParamRoot_neg hm (by positivity) (by positivity)
  have hl : 0 ≤ (l : ℝ) + |(l : ℝ)| := by linarith [neg_abs_le (l : ℝ)]
  exact mul_pos (by linarith) hB

/-- Smoothness of `B ↦ diskBranch R m l B` on `(0, ∞)` for `1 ≤ m` and `0 < R`. -/
theorem contDiffOn_diskBranch {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ) (hR : 0 < R) :
    ContDiffOn ℝ ∞ (diskBranch R m l) (Ioi 0) := by
  have hfun : diskBranch R m l = fun B : ℝ ↦
      ((l : ℝ) + |(l : ℝ)| + 1 -
        2 * Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2)) * B := by
    ext B
    exact diskBranch_def R m l B
  rw [hfun]
  have hg : ContDiff ℝ ∞ (fun B : ℝ ↦ (|(l : ℝ)| + 1, B * R ^ 2 / 2)) :=
    contDiff_const.prodMk ((contDiff_id.mul contDiff_const).div_const 2)
  have hmaps : MapsTo (fun B : ℝ ↦ (|(l : ℝ)| + 1, B * R ^ 2 / 2)) (Ioi 0)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := fun B hB ↦ by
    have hB' : 0 < B := hB
    exact ⟨by positivity, by positivity⟩
  have hroot : ContDiffOn ℝ ∞
      (fun B : ℝ ↦ Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2)) (Ioi 0) :=
    (Real.contDiffOn_kummerParamRoot hm).comp hg.contDiffOn hmaps
  exact (contDiffOn_const.sub (contDiffOn_const.mul hroot)).mul contDiffOn_id

/-- Strict radial monotonicity `λ_{m₁, l}(B) < λ_{m₂, l}(B)` for `1 ≤ m₁ < m₂`, `0 < R`, `0 < B`. -/
theorem diskBranch_strictMono_radial {R B : ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂)
    (l : ℤ) (hR : 0 < R) (hB : 0 < B) :
    diskBranch R m₁ l B < diskBranch R m₂ l B := by
  rw [diskBranch_def, diskBranch_def]
  have hlt := Real.kummerParamRoot_strictAnti_index hm₁ hm
    (by positivity : 0 < |(l : ℝ)| + 1) (by positivity : 0 < B * R ^ 2 / 2)
  exact mul_lt_mul_of_pos_right (by linarith) hB

/-- Strict anti-monotonicity of the normalized branch `B ↦ λ_{m, l}(B) / B` on `(0, ∞)`. -/
theorem diskBranch_div_strictAnti_field {R B₁ B₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ)
    (hR : 0 < R) (hB₁ : 0 < B₁) (hB : B₁ < B₂) :
    diskBranch R m l B₂ / B₂ < diskBranch R m l B₁ / B₁ := by
  have hB₂ : 0 < B₂ := hB₁.trans hB
  rw [diskBranch_div_field R m l hB₂.ne', diskBranch_div_field R m l hB₁.ne']
  have hz : B₁ * R ^ 2 / 2 < B₂ * R ^ 2 / 2 := by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    linarith [mul_lt_mul_of_pos_right hB hR2]
  have hmono := Real.kummerParamRoot_strictMono_right hm
    (by positivity : 0 < |(l : ℝ)| + 1) (by positivity : 0 < B₁ * R ^ 2 / 2) hz
  linarith

/-- Weak anti-monotonicity of the normalized branch `B ↦ λ_{m, l}(B) / B` on `(0, ∞)`. -/
theorem diskBranch_div_anti_field {R B₁ B₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ)
    (hR : 0 < R) (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) :
    diskBranch R m l B₂ / B₂ ≤ diskBranch R m l B₁ / B₁ := by
  rcases hB.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (diskBranch_div_strictAnti_field hm l hR hB₁ hlt).le

/-- Transcendental root characterization of the disk eigenvalue branches: for `0 < R` and `0 < B`,
`M((l + |l| + 1 - λ / B) / 2, |l| + 1, B R² / 2) = 0` iff `λ = λ_{m, l}(B)` for some `m ≥ 1`. -/
theorem kummerM_eq_zero_iff_exists_diskBranch {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (l : ℤ) (lam : ℝ) :
    Real.kummerM (((l : ℝ) + |(l : ℝ)| + 1 - lam / B) / 2) (|(l : ℝ)| + 1) (B * R ^ 2 / 2) = 0 ↔
      ∃ m : ℕ, 1 ≤ m ∧ lam = diskBranch R m l B := by
  rw [Real.kummerM_eq_zero_iff_exists_kummerParamRoot _ (by positivity) (by positivity)]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [diskBranch_def]
  have hBne : B ≠ 0 := hB.ne'
  constructor <;> intro h
  · field_simp [hBne] at h
    linarith
  · subst h
    field_simp [hBne]
    ring

/-! ### 2. Inversion between parameter roots `a_m` and spatial roots `z_m` -/

/-- Smoothness of `a ↦ Real.kummerPosRoot a b m` on `(-∞, -(m - 1))` for `1 ≤ m` and `0 < b`. -/
theorem contDiffOn_kummerPosRoot_left {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (fun a : ℝ ↦ Real.kummerPosRoot a b m) (Iio (-((m : ℝ) - 1))) :=
  (Real.contDiffOn_kummerPosRoot hm).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ ha ↦ ⟨ha, hb⟩

/-- Bijection property of `z ↦ Real.kummerParamRoot b m z` from `(0, ∞)` onto `(-∞, -(m - 1))`. -/
theorem bijOn_kummerParamRoot {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    BijOn (Real.kummerParamRoot b m) (Ioi 0) (Iio (-((m : ℝ) - 1))) := by
  refine ⟨fun z hz ↦ Real.kummerParamRoot_lt_neg_sub_one hm hb hz,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun a ha ↦ ⟨Real.kummerPosRoot a b m,
      Real.kummerPosRoot_pos hm ha hb, Real.kummerParamRoot_kummerPosRoot hm ha hb⟩⟩
  rw [← Real.kummerPosRoot_kummerParamRoot hm hb hz₁,
    ← Real.kummerPosRoot_kummerParamRoot hm hb hz₂, heq]

/-- Complete root-inversion package for `a_m(b, z) = Real.kummerParamRoot b m z` and
`z_m(a, b) = Real.kummerPosRoot a b m` (`1 ≤ m`, `0 < b`): upper bound `-(m - 1)`, smoothness,
strict monotonicity, mutual inverse identities, and boundary limits at `+∞` and `0⁺`. -/
theorem lem_am_zm_roots {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    (∀ z > 0, Real.kummerParamRoot b m z < -((m : ℝ) - 1)) ∧
      ContDiffOn ℝ ∞ (Real.kummerParamRoot b m) (Ioi 0) ∧
      StrictMonoOn (Real.kummerParamRoot b m) (Ioi 0) ∧
      (∀ a < -((m : ℝ) - 1), Real.kummerParamRoot b m (Real.kummerPosRoot a b m) = a) ∧
      (∀ z > 0, Real.kummerPosRoot (Real.kummerParamRoot b m z) b m = z) ∧
      Tendsto (Real.kummerParamRoot b m) atTop (𝓝 (-((m : ℝ) - 1))) ∧
      Tendsto (Real.kummerParamRoot b m) (𝓝[>] 0) atBot := by
  refine ⟨fun z hz ↦ Real.kummerParamRoot_lt_neg_sub_one hm hb hz, ?_, ?_,
    fun a ha ↦ Real.kummerParamRoot_kummerPosRoot hm ha hb,
    fun z hz ↦ Real.kummerPosRoot_kummerParamRoot hm hb hz,
    Real.tendsto_kummerParamRoot_atTop hm hb,
    Real.tendsto_kummerParamRoot_nhdsGT_zero hm hb⟩
  · exact (Real.contDiffOn_kummerParamRoot hm).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hz ↦ ⟨hb, hz⟩
  · exact fun z₁ hz₁ z₂ _ hlt ↦ Real.kummerParamRoot_strictMono_right hm hb hz₁ hlt

/-! ### 3. Strong-field asymptotic expansion via head/tail Kummer splitting -/

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_mono {a a' : ℝ} (ha : 0 ≤ a) (hle : a ≤ a') (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval a' := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_eval_nonneg (ha.trans hle) k)

private lemma ascPochhammer_eval_add (m j : ℕ) (c : ℝ) :
    (ascPochhammer ℝ (m + j)).eval c =
      (ascPochhammer ℝ m).eval c * (ascPochhammer ℝ j).eval (c + m) := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul ℝ m j, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_neg_nat (n : ℕ) :
    (ascPochhammer ℝ n).eval (-(n : ℝ)) = (-1 : ℝ) ^ n * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [eval_ascPochhammer_succ_left k (-((k + 1 : ℕ) : ℝ)),
      show -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) by push_cast; ring, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_sub_eps_aux (n : ℕ) (ε : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval (-(n : ℝ) - ε) =
      (-1 : ℝ) ^ (n + 1) * ε * (ascPochhammer ℝ n).eval (1 + ε) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [eval_ascPochhammer_succ_left (k + 1) (-((k + 1 : ℕ) : ℝ) - ε),
      show -((k + 1 : ℕ) : ℝ) - ε + 1 = -(k : ℝ) - ε by push_cast; ring, ih,
      ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_sub_eps {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    (ascPochhammer ℝ m).eval (-((m : ℝ) - 1) - ε) =
      (-1 : ℝ) ^ m * ε * (ascPochhammer ℝ (m - 1)).eval (1 + ε) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using ascPochhammer_eval_neg_sub_eps_aux n ε

/-- Positive gap `ε_m(b, z) = -(m - 1) - a_m(b, z)` between the asymptotic threshold `-(m - 1)`
and the `m`-th Kummer parameter root `Real.kummerParamRoot b m z`. -/
def paramRootGap (b : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  -((m : ℝ) - 1) - Real.kummerParamRoot b m z

/-- Definitional unfolding of `paramRootGap`. -/
theorem paramRootGap_def (b : ℝ) (m : ℕ) (z : ℝ) :
    paramRootGap b m z = -((m : ℝ) - 1) - Real.kummerParamRoot b m z := by
  rw [paramRootGap]

/-- Strict positivity `0 < ε_m(b, z)` for `1 ≤ m`, `0 < b`, and `0 < z`. -/
theorem paramRootGap_pos {b z : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    0 < paramRootGap b m z := by
  rw [paramRootGap_def]
  linarith [Real.kummerParamRoot_lt_neg_sub_one hm hb hz]

/-- Asymptotic vanishing `ε_m(b, z) → 0` as `z → +∞` for `1 ≤ m` and `0 < b`. -/
theorem tendsto_paramRootGap_atTop {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (paramRootGap b m) atTop (𝓝 0) := by
  have hfun : paramRootGap b m = fun z ↦ -((m : ℝ) - 1) - Real.kummerParamRoot b m z := by
    ext z
    exact paramRootGap_def b m z
  rw [hfun, ← sub_self (-((m : ℝ) - 1))]
  exact tendsto_const_nhds.sub (Real.tendsto_kummerParamRoot_atTop hm hb)

/-- Finite head polynomial `p_m(z)` summing indices `0 ≤ k < m` of the Kummer series at
`a = -(m - 1) - ε`. -/
def kummerHeadPoly (b ε : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m,
    (ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - ε) / ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k

/-- Definitional unfolding of `kummerHeadPoly`. -/
theorem kummerHeadPoly_def (b ε : ℝ) (m : ℕ) (z : ℝ) :
    kummerHeadPoly b ε m z =
      ∑ k ∈ Finset.range m,
        (ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - ε) /
          ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k := by
  rw [kummerHeadPoly]

/-- Infinite tail series `q_m(z)` summing indices `k = m + j` (`j ≥ 0`) of the Kummer series at
`a = -(m - 1) - ε`. -/
def kummerTailSeries (b ε : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ,
    (ascPochhammer ℝ (m + j)).eval (-((m : ℝ) - 1) - ε) /
      ((ascPochhammer ℝ (m + j)).eval b * ((m + j)! : ℝ)) * z ^ (m + j)

/-- Definitional unfolding of `kummerTailSeries`. -/
theorem kummerTailSeries_def (b ε : ℝ) (m : ℕ) (z : ℝ) :
    kummerTailSeries b ε m z =
      ∑' j : ℕ,
        (ascPochhammer ℝ (m + j)).eval (-((m : ℝ) - 1) - ε) /
          ((ascPochhammer ℝ (m + j)).eval b * ((m + j)! : ℝ)) * z ^ (m + j) := by
  rw [kummerTailSeries]

/-- Exact `${}_2F_2` factorization of the Kummer tail series `kummerTailSeries`
(`1 ≤ m`, `0 < b`). -/
theorem kummerTailSeries_eq_hypergeometric2F2 {b : ℝ} (ε : ℝ) {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b)
    (z : ℝ) :
    kummerTailSeries b ε m z =
      (-1 : ℝ) ^ m * ε *
        ((ascPochhammer ℝ (m - 1)).eval (1 + ε) / ((ascPochhammer ℝ m).eval b * (m ! : ℝ))) *
        z ^ m * Real.hypergeometric2F2 (1 - ε) 1 (b + m) (m + 1) z := by
  rw [kummerTailSeries_def]
  set C : ℝ := (-1 : ℝ) ^ m * ε *
    ((ascPochhammer ℝ (m - 1)).eval (1 + ε) / ((ascPochhammer ℝ m).eval b * (m ! : ℝ))) * z ^ m
  have hsum := (Real.hasSum_hypergeometric2F2_of_pos (1 - ε) 1
    (by positivity : 0 < b + m) (by positivity : 0 < (m : ℝ) + 1) z).mul_left C
  refine (hsum.congr_fun fun j ↦ ?_).tsum_eq
  have hnum : (ascPochhammer ℝ (m + j)).eval (-((m : ℝ) - 1) - ε) =
      (-1 : ℝ) ^ m * ε * (ascPochhammer ℝ (m - 1)).eval (1 + ε) *
        (ascPochhammer ℝ j).eval (1 - ε) := by
    rw [ascPochhammer_eval_add, ascPochhammer_eval_neg_sub_eps hm ε,
      show -((m : ℝ) - 1) - ε + (m : ℝ) = 1 - ε by ring]
  have hden1 : (ascPochhammer ℝ (m + j)).eval b =
      (ascPochhammer ℝ m).eval b * (ascPochhammer ℝ j).eval (b + m) :=
    ascPochhammer_eval_add m j b
  have hden2 : ((m + j)! : ℝ) = (m ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + 1) := by
    have h1 := ascPochhammer_eval_add m j 1
    rw [ascPochhammer_eval_one, ascPochhammer_eval_one, add_comm (1 : ℝ) (m : ℝ)] at h1
    exact h1
  have hj1 : (ascPochhammer ℝ j).eval (1 : ℝ) = (j ! : ℝ) := ascPochhammer_eval_one ℝ j
  have hjne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hbne : (ascPochhammer ℝ m).eval b ≠ 0 := (ascPochhammer_pos m b hb).ne'
  have hbmne : (ascPochhammer ℝ j).eval (b + m) ≠ 0 :=
    (ascPochhammer_pos j (b + m) (by positivity)).ne'
  have hm1ne : (ascPochhammer ℝ j).eval ((m : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_pos j ((m : ℝ) + 1) (by positivity)).ne'
  rw [hnum, hden1, hden2, hj1, pow_add]
  dsimp only [C]
  field_simp [hjne, hmne, hbne, hbmne, hm1ne]

/-- Series splitting `kummerHeadPoly + kummerTailSeries = Real.kummerM (-(m - 1) - ε) b z`. -/
theorem kummerHeadPoly_add_kummerTailSeries {b : ℝ} (ε : ℝ) (m : ℕ) (hb : 0 < b) (z : ℝ) :
    kummerHeadPoly b ε m z + kummerTailSeries b ε m z =
      Real.kummerM (-((m : ℝ) - 1) - ε) b z := by
  have hs := (hasSum_nat_add_iff' m).mpr (Real.hasSum_kummerM_of_pos (-((m : ℝ) - 1) - ε) hb z)
  have htail : kummerTailSeries b ε m z =
      Real.kummerM (-((m : ℝ) - 1) - ε) b z - kummerHeadPoly b ε m z := by
    rw [kummerTailSeries_def, kummerHeadPoly_def]
    exact (hs.congr_fun fun j ↦ by rw [add_comm j m]).tsum_eq
  linarith

/-- Vanishing of `p_m(z) + q_m(z)` at the gap `ε = paramRootGap b m z` (`1 ≤ m`, `0 < b, z`). -/
theorem kummerHeadPoly_add_kummerTailSeries_paramRootGap {b z : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerHeadPoly b (paramRootGap b m z) m z +
      kummerTailSeries b (paramRootGap b m z) m z = 0 := by
  rw [kummerHeadPoly_add_kummerTailSeries _ m hb z, paramRootGap_def, sub_sub_cancel,
    Real.kummerM_kummerParamRoot hm hb hz]

/-- Monotonicity of `Real.hypergeometric2F2` in its first top parameter on `[0, ∞)`. -/
theorem hypergeometric2F2_le_of_le_first {a₁ a₁' a₂ b₁ b₂ z : ℝ}
    (ha₁ : 0 ≤ a₁) (hle : a₁ ≤ a₁') (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 ≤ z) :
    Real.hypergeometric2F2 a₁ a₂ b₁ b₂ z ≤ Real.hypergeometric2F2 a₁' a₂ b₁ b₂ z := by
  rw [Real.hypergeometric2F2_comm_top a₁, Real.hypergeometric2F2_comm_top a₁']
  exact Real.hypergeometric2F2_le_of_le_second ha₂ ha₁ hle hb₁ hb₂ hz

private lemma tendsto_one_of_sub_one_isBigO_inv {Q : ℝ → ℝ}
    (hO : (fun z : ℝ ↦ Q z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹) : Tendsto Q atTop (𝓝 1) := by
  simpa using (hO.trans_tendsto tendsto_inv_atTop_zero).add_const (1 : ℝ)

private lemma isBigO_inv_mul {f g : ℝ → ℝ}
    (hf : (fun z : ℝ ↦ f z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹)
    (hg : (fun z : ℝ ↦ g z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹) :
    (fun z : ℝ ↦ f z * g z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hgbdd := (tendsto_one_of_sub_one_isBigO_inv hg).isBigO_one ℝ
  have h1 : (fun z : ℝ ↦ (f z - 1) * g z) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [mul_one] using hf.mul hgbdd
  exact (h1.add hg).congr_left fun z ↦ by ring

private lemma isBigO_inv_div {f g : ℝ → ℝ}
    (hf : (fun z : ℝ ↦ f z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹)
    (hg : (fun z : ℝ ↦ g z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹) :
    (fun z : ℝ ↦ f z / g z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hgtend := tendsto_one_of_sub_one_isBigO_inv hg
  have hginv_bdd : (fun z : ℝ ↦ (g z)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hgtend.inv₀ one_ne_zero).isBigO_one ℝ
  have hdiff : (fun z : ℝ ↦ f z - g z) =O[atTop] fun z : ℝ ↦ z⁻¹ :=
    (hf.sub hg).congr_left fun z ↦ by ring
  have hprod : (fun z : ℝ ↦ (f z - g z) * (g z)⁻¹) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [mul_one] using hdiff.mul hginv_bdd
  have hge : ∀ᶠ z in atTop, g z ≠ 0 :=
    (hgtend.eventually (lt_mem_nhds zero_lt_one)).mono fun _ hz ↦ hz.ne'
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hge] with z hgz
  field_simp [hgz]

private lemma eval_sub_eval_isBigO (p : ℝ[X]) (a : ℝ) {u : ℝ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) :
    (fun z : ℝ ↦ p.eval (u z) - p.eval a) =O[atTop] fun z : ℝ ↦ u z - a := by
  have hroot : (p - C (p.eval a)).IsRoot a := by simp
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_bdd : (fun z : ℝ ↦ q.eval (u z)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((q.continuous.tendsto a).comp hu).isBigO_one ℝ
  have hmul : (fun z : ℝ ↦ (u z - a) * q.eval (u z)) =O[atTop] fun z : ℝ ↦ u z - a := by
    simpa only [mul_one] using (isBigO_refl (fun z : ℝ ↦ u z - a) atTop).mul hq_bdd
  refine hmul.congr_left fun z ↦ ?_
  have hev := congr_arg (eval (u z)) hq
  simp only [eval_sub, eval_C, eval_mul, eval_X] at hev
  exact hev.symm

private lemma pow_div_pow_isBigO_inv {k n : ℕ} (hk : k < n) :
    (fun z : ℝ ↦ z ^ k / z ^ n) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    pow_add, pow_add, pow_one]
  have hd : 1 ≤ z ^ d := one_le_pow₀ hz
  have hle : z ^ k * z ≤ z ^ k * (z ^ d * z) := by
    calc
      z ^ k * z = z ^ k * (1 * z) := by ring
      _ ≤ z ^ k * (z ^ d * z) := by gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz0]
  linarith

private lemma kummerHeadPoly_lower_sum_isBigO_inv {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    (fun z : ℝ ↦
      ∑ k ∈ Finset.range (m - 1),
        ((ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - paramRootGap b m z) /
          ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k) /
          ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  refine IsBigO.fun_sum fun k hk ↦ ?_
  have hkm : k < m - 1 := Finset.mem_range.mp hk
  have hu : Tendsto (fun z ↦ -((m : ℝ) - 1) - paramRootGap b m z) atTop (𝓝 (-((m : ℝ) - 1))) := by
    simpa using tendsto_const_nhds.sub (tendsto_paramRootGap_atTop hm hb)
  have hcoef : (fun z : ℝ ↦
      ((ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - paramRootGap b m z) /
        ((ascPochhammer ℝ k).eval b * (k ! : ℝ))) /
        ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((((ascPochhammer ℝ k).continuous.tendsto _).comp hu).div_const _ |>.div_const _).isBigO_one ℝ
  have hprod : (fun z : ℝ ↦
      (((ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - paramRootGap b m z) /
        ((ascPochhammer ℝ k).eval b * (k ! : ℝ))) /
        ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b)) * (z ^ k / z ^ (m - 1)))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [one_mul] using hcoef.mul (pow_div_pow_isBigO_inv hkm)
  exact hprod.congr_left fun z ↦ by ring

private lemma kummerHeadPoly_div_sub_one_eventuallyEq {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    ∀ᶠ z in atTop,
      kummerHeadPoly b (paramRootGap b m z) m z /
        ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) - 1 =
      ((ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) -
        (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1))) /
        ((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ)) +
      ∑ k ∈ Finset.range (m - 1),
        ((ascPochhammer ℝ k).eval (-((m : ℝ) - 1) - paramRootGap b m z) /
          ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k) /
          ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [kummerHeadPoly_def, ← hm1, Finset.sum_range_succ, hm1, add_div, Finset.sum_div]
  have hmcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hval : (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1)) =
      (-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ) := by
    rw [hmcast, ascPochhammer_eval_neg_nat]
  have hbne : (ascPochhammer ℝ (m - 1)).eval b ≠ 0 := (ascPochhammer_pos (m - 1) b hb).ne'
  have hzne : z ^ (m - 1) ≠ 0 := pow_ne_zero _ hz.ne'
  have hfne : ((m - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero
  have hsne : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlast :
      (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) /
          ((ascPochhammer ℝ (m - 1)).eval b * ((m - 1)! : ℝ)) * z ^ (m - 1) /
          ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) - 1 =
        ((ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) -
          (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1))) /
          ((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ)) := by
    rw [hval]
    field_simp [hbne, hzne, hfne, hsne]
  linarith [hlast]

private lemma tendsto_kummerHeadPoly_div {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ kummerHeadPoly b (paramRootGap b m z) m z /
      ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1))) atTop (𝓝 1) := by
  suffices h0 : Tendsto (fun z : ℝ ↦ kummerHeadPoly b (paramRootGap b m z) m z /
      ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) - 1) atTop (𝓝 0) by
    simpa using h0.add_const (1 : ℝ)
  have hu : Tendsto (fun z ↦ -((m : ℝ) - 1) - paramRootGap b m z) atTop (𝓝 (-((m : ℝ) - 1))) := by
    simpa using tendsto_const_nhds.sub (tendsto_paramRootGap_atTop hm hb)
  have ht1 : Tendsto (fun z : ℝ ↦
      ((ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) -
        (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1))) /
        ((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ))) atTop (𝓝 0) := by
    have hc := (((ascPochhammer ℝ (m - 1)).continuous.tendsto _).comp hu).sub_const
      ((ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1)))
    rw [sub_self] at hc
    simpa using hc.div_const ((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ))
  have ht2 := (kummerHeadPoly_lower_sum_isBigO_inv hm hb).trans_tendsto tendsto_inv_atTop_zero
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  exact hsum.congr' ((kummerHeadPoly_div_sub_one_eventuallyEq hm hb).mono fun _ h ↦ h.symm)

private lemma kummerHeadPoly_div_eq_tail_product {b z : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hb : 0 < b) (hz : 0 < z) :
    kummerHeadPoly b (paramRootGap b m z) m z /
      ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) =
      paramRootGap b m z *
        ((ascPochhammer ℝ (m - 1)).eval (1 + paramRootGap b m z) / ((m - 1)! : ℝ)) *
        (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
        Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z := by
  have hhead : kummerHeadPoly b (paramRootGap b m z) m z =
      -kummerTailSeries b (paramRootGap b m z) m z := by
    linarith [kummerHeadPoly_add_kummerTailSeries_paramRootGap hm hb hz]
  rw [hhead, kummerTailSeries_eq_hypergeometric2F2 _ hm hb z]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]
  rw [ascPochhammer_succ_eval n b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ (-1 : ℝ) n, pow_succ z n]
  have hbne : (ascPochhammer ℝ n).eval b ≠ 0 := (ascPochhammer_pos n b hb).ne'
  have hbnne : b + (n : ℝ) ≠ 0 := by positivity
  have hfnne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hzne : z ^ n ≠ 0 := pow_ne_zero _ hz.ne'
  have hsne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hbne, hbnne, hfnne, hnne, hzne, hsne]

private lemma rpow_mul_exp_neg_isBigO_inv_cube (p : ℝ) :
    (fun z : ℝ ↦ z ^ p * Real.exp (-z)) =O[atTop] fun z : ℝ ↦ (z⁻¹) ^ 3 := by
  have hexp : (fun z : ℝ ↦ Real.exp (-z)) =o[atTop] fun z : ℝ ↦ z ^ (-(p + 3)) := by
    simpa using isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(p + 3))
  have hmul : (fun z : ℝ ↦ z ^ p * Real.exp (-z)) =O[atTop]
      fun z : ℝ ↦ z ^ p * z ^ (-(p + 3)) :=
    ((isBigO_refl (fun z : ℝ ↦ z ^ p) atTop).mul_isLittleO hexp).isBigO
  refine hmul.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [← Real.rpow_add hz, show p + -(p + 3) = -(3 : ℝ) by ring, Real.rpow_neg hz.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

/-- First-step bootstrap decay: `paramRootGap b m z = O((z⁻¹)³)` as `z → +∞` (`1 ≤ m`, `0 < b`). -/
theorem paramRootGap_isBigO_inv_cube {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    paramRootGap b m =O[atTop] fun z : ℝ ↦ (z⁻¹) ^ 3 := by
  set c₀ : ℝ :=
    Real.Gamma (b + m) * Real.Gamma (m + 1) / (Real.Gamma (1 / 2) * Real.Gamma 1)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < b + (m : ℝ))
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + 1)
    have h3 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h4 := Real.Gamma_pos_of_pos zero_lt_one
    positivity
  have hH := (tendsto_kummerHeadPoly_div hm hb).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hgap := (tendsto_paramRootGap_atTop hm hb).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h2F2 := (Real.tendsto_hypergeometric2F2_div_asymptotic (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one (by positivity : 0 < b + m) (by positivity : 0 < (m : ℝ) + 1)).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hbound : paramRootGap b m =O[atTop]
      fun z : ℝ ↦ z ^ (b + 2 * (m : ℝ) - 3 / 2) * Real.exp (-z) := by
    refine IsBigO.of_bound (4 * (b + ((m : ℝ) - 1)) * (m : ℝ) / c₀) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hH, hgap, h2F2] with z hz hHz hgapz h2F2z
    have hgp_pos : 0 < paramRootGap b m z := paramRootGap_pos hm hb hz
    have hpoch : 1 ≤ (ascPochhammer ℝ (m - 1)).eval (1 + paramRootGap b m z) / ((m - 1)! : ℝ) := by
      rw [one_le_div (by positivity), ← ascPochhammer_eval_one ℝ (m - 1)]
      exact ascPochhammer_eval_mono zero_le_one (by linarith) (m - 1)
    have hmono : Real.hypergeometric2F2 (1 / 2) 1 (b + m) (m + 1) z ≤
        Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z :=
      hypergeometric2F2_le_of_le_first (by norm_num) (by linarith) zero_le_one
        (by positivity) (by positivity) hz.le
    have hden_pos : 0 < c₀ * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z := by
      have := Real.rpow_pos_of_pos hz (1 / 2 + 1 - (b + m) - (m + 1))
      positivity
    have hlow : (1 / 2) * (c₀ * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z) <
        Real.hypergeometric2F2 (1 / 2) 1 (b + m) (m + 1) z :=
      (lt_div_iff₀ hden_pos).mp h2F2z
    have hid := kummerHeadPoly_div_eq_tail_product hm hb hz
    have hbm_pos : 0 < (b + ((m : ℝ) - 1)) * (m : ℝ) := by
      have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm).bot_lt
      positivity
    have hprod_le : paramRootGap b m z * (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
        ((1 / 2) * (c₀ * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z)) ≤ 2 := by
      have h1 : paramRootGap b m z * 1 * (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
          ((1 / 2) * (c₀ * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z)) ≤
          paramRootGap b m z *
            ((ascPochhammer ℝ (m - 1)).eval (1 + paramRootGap b m z) / ((m - 1)! : ℝ)) *
            (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
            Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z := by
        gcongr
        exact hlow.le.trans hmono
      linarith [hid, hHz]
    rw [Real.norm_of_nonneg hgp_pos.le, Real.norm_of_nonneg (by positivity)]
    have hexp_eq : z * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z =
        (z ^ (b + 2 * (m : ℝ) - 3 / 2) * Real.exp (-z))⁻¹ := by
      have hz1 : z * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) =
          z ^ (-(b + 2 * (m : ℝ) - 3 / 2)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one z]
        rw [← Real.rpow_add hz]
        congr 1
        ring
      rw [hz1, Real.rpow_neg hz.le, Real.exp_neg, mul_inv, inv_inv]
    have hrew : paramRootGap b m z * (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
        ((1 / 2) * (c₀ * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z)) =
        paramRootGap b m z * (c₀ / (2 * ((b + ((m : ℝ) - 1)) * (m : ℝ)))) *
          (z * z ^ (1 / 2 + 1 - (b + m) - (m + 1)) * Real.exp z) := by
      field_simp [hbm_pos.ne']
    rw [hrew, hexp_eq] at hprod_le
    have hpos_fac : 0 < z ^ (b + 2 * (m : ℝ) - 3 / 2) * Real.exp (-z) := by
      have := Real.rpow_pos_of_pos hz (b + 2 * (m : ℝ) - 3 / 2)
      positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos_fac] at hprod_le
    have h2 : paramRootGap b m z ≤
        (4 * (b + ((m : ℝ) - 1)) * (m : ℝ) / c₀) *
          (z ^ (b + 2 * (m : ℝ) - 3 / 2) * Real.exp (-z)) := by
      have hmul := mul_le_mul_of_nonneg_right hprod_le
        (by positivity : 0 ≤ 2 * ((b + ((m : ℝ) - 1)) * (m : ℝ)))
      have heq : paramRootGap b m z * (c₀ / (2 * ((b + ((m : ℝ) - 1)) * (m : ℝ)))) *
          (2 * ((b + ((m : ℝ) - 1)) * (m : ℝ))) = paramRootGap b m z * c₀ := by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hbm_pos.ne')]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith
    simpa [mul_assoc] using h2
  exact hbound.trans (rpow_mul_exp_neg_isBigO_inv_cube _)

/-- Consequence of Bootstrap Step 1: `paramRootGap b m z = O(z⁻¹)` as `z → +∞`. -/
theorem paramRootGap_isBigO_inv {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    paramRootGap b m =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  refine (paramRootGap_isBigO_inv_cube hm hb).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hinv : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have hsq : (z⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hz0.le]
  calc
    (z⁻¹) ^ 3 = z⁻¹ * (z⁻¹) ^ 2 := by ring
    _ ≤ z⁻¹ * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = z⁻¹ := mul_one _

/-- Improved asymptotic expansion of the head polynomial `kummerHeadPoly` (`1 ≤ m`, `0 < b`):
`p_m(z) / (((-1)^(m - 1) / (b)_{m - 1}) z^(m - 1)) - 1 = O(z⁻¹)` as `z → +∞`. -/
theorem kummerHeadPoly_asymptotic {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    (fun z : ℝ ↦ kummerHeadPoly b (paramRootGap b m z) m z /
      ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1)) - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hu : Tendsto (fun z ↦ -((m : ℝ) - 1) - paramRootGap b m z) atTop (𝓝 (-((m : ℝ) - 1))) := by
    simpa using tendsto_const_nhds.sub (tendsto_paramRootGap_atTop hm hb)
  have htop : (fun z : ℝ ↦
      ((ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) -
        (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1))) /
        ((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ))) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    have hp := eval_sub_eval_isBigO (ascPochhammer ℝ (m - 1)) (-((m : ℝ) - 1)) hu
    have hp' : (fun z : ℝ ↦
        (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1) - paramRootGap b m z) -
          (ascPochhammer ℝ (m - 1)).eval (-((m : ℝ) - 1))) =O[atTop] paramRootGap b m :=
      isBigO_neg_right.mp (hp.congr_right fun z ↦ by ring)
    exact (hp'.trans (paramRootGap_isBigO_inv hm hb)).const_mul_left
      (((-1 : ℝ) ^ (m - 1) * ((m - 1)! : ℝ))⁻¹) |>.congr_left fun z ↦ by ring
  exact (htop.add (kummerHeadPoly_lower_sum_isBigO_inv hm hb)).congr'
    ((kummerHeadPoly_div_sub_one_eventuallyEq hm hb).mono fun _ h ↦ h.symm) EventuallyEq.rfl

private lemma ascPochhammer_eval_one_sub_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (j : ℕ) :
    0 ≤ (ascPochhammer ℝ j).eval 1 - (ascPochhammer ℝ j).eval (1 - ε) ∧
      (ascPochhammer ℝ j).eval 1 - (ascPochhammer ℝ j).eval (1 - ε) ≤
        ε * (j : ℝ) * (ascPochhammer ℝ j).eval 1 := by
  refine ⟨sub_nonneg.mpr (ascPochhammer_eval_mono (by linarith) (by linarith) j), ?_⟩
  induction j with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]
    have hmono : (ascPochhammer ℝ k).eval (1 - ε) ≤ (ascPochhammer ℝ k).eval 1 :=
      ascPochhammer_eval_mono (by linarith) (by linarith) k
    have hpos : 0 ≤ (ascPochhammer ℝ k).eval 1 := ascPochhammer_eval_nonneg zero_le_one k
    have hid : (ascPochhammer ℝ k).eval 1 * (1 + (k : ℝ)) -
        (ascPochhammer ℝ k).eval (1 - ε) * (1 - ε + (k : ℝ)) =
        ((k : ℝ) + 1) * ((ascPochhammer ℝ k).eval 1 - (ascPochhammer ℝ k).eval (1 - ε)) +
          ε * (ascPochhammer ℝ k).eval (1 - ε) := by ring
    rw [hid]
    have hstep1 : ((k : ℝ) + 1) * ((ascPochhammer ℝ k).eval 1 - (ascPochhammer ℝ k).eval (1 - ε)) +
        ε * (ascPochhammer ℝ k).eval (1 - ε) ≤
        ((k : ℝ) + 1) * (ε * (k : ℝ) * (ascPochhammer ℝ k).eval 1) +
          ε * (ascPochhammer ℝ k).eval 1 := by
      have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left ih hk1) (mul_le_mul_of_nonneg_left hmono hε0)
    have hstep2 : ((k : ℝ) + 1) * (ε * (k : ℝ) * (ascPochhammer ℝ k).eval 1) +
        ε * (ascPochhammer ℝ k).eval 1 ≤
        ε * ((k : ℝ) + 1) * ((ascPochhammer ℝ k).eval 1 * (1 + (k : ℝ))) := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hεp : 0 ≤ ε * (ascPochhammer ℝ k).eval 1 := mul_nonneg hε0 hpos
      nlinarith
    exact hstep1.trans hstep2

/-- Two-sided `${}_2F_2` sandwich for `0 ≤ ε ≤ 1`, `0 < b`, and `0 ≤ z`:
`0 ≤ ₂F₂(1, 1; b + m, m + 1; z) - ₂F₂(1 - ε, 1; b + m, m + 1; z)`
`≤ ε (z / ((b + m)(m + 1))) ₂F₂(2, 2; b + m + 1, m + 2; z)`. -/
theorem hypergeometric2F2_one_sub_bounds {b ε z : ℝ} (m : ℕ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hb : 0 < b) (hz : 0 ≤ z) :
    0 ≤ Real.hypergeometric2F2 1 1 (b + m) (m + 1) z -
        Real.hypergeometric2F2 (1 - ε) 1 (b + m) (m + 1) z ∧
      Real.hypergeometric2F2 1 1 (b + m) (m + 1) z -
        Real.hypergeometric2F2 (1 - ε) 1 (b + m) (m + 1) z ≤
        ε * (z / ((b + m) * (m + 1))) *
          Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z := by
  have hb₁ : 0 < b + (m : ℝ) := by positivity
  have hb₂ : 0 < (m : ℝ) + 1 := by positivity
  refine ⟨sub_nonneg.mpr (hypergeometric2F2_le_of_le_first (by linarith) (by linarith) zero_le_one
    hb₁ hb₂ hz), ?_⟩
  have hs_diff := (Real.hasSum_hypergeometric2F2_of_pos 1 1 hb₁ hb₂ z).sub
    (Real.hasSum_hypergeometric2F2_of_pos (1 - ε) 1 hb₁ hb₂ z)
  have hs_shift := (hasSum_nat_add_iff' 1).mpr hs_diff
  simp only [Finset.sum_range_one, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, sub_self] at hs_shift
  have hs_rhs := (Real.hasSum_hypergeometric2F2_of_pos 2 2
    (by positivity : 0 < b + m + 1) (by positivity : 0 < (m : ℝ) + 2) z).mul_left
    (ε * (z / ((b + m) * (m + 1))))
  refine hasSum_le (fun k ↦ ?_) (by simpa only [sub_zero] using hs_shift) hs_rhs
  have hbnd := (ascPochhammer_eval_one_sub_bounds hε0 hε1 (k + 1)).2
  have h1k : (ascPochhammer ℝ (k + 1)).eval (1 : ℝ) = (ascPochhammer ℝ k).eval (2 : ℝ) := by
    rw [eval_ascPochhammer_succ_left k 1, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
  have hb1k : (ascPochhammer ℝ (k + 1)).eval (b + m) =
      (b + m) * (ascPochhammer ℝ k).eval (b + m + 1) :=
    eval_ascPochhammer_succ_left k (b + m)
  have hb2k : (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) =
      ((m : ℝ) + 1) * (ascPochhammer ℝ k).eval ((m : ℝ) + 2) := by
    rw [eval_ascPochhammer_succ_left k ((m : ℝ) + 1), show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  have hnum_le : ((ascPochhammer ℝ (k + 1)).eval 1 - (ascPochhammer ℝ (k + 1)).eval (1 - ε)) *
      (ascPochhammer ℝ (k + 1)).eval 1 ≤
      ε * ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval 2 := by
    have hpos2 : 0 ≤ (ascPochhammer ℝ (k + 1)).eval 1 :=
      ascPochhammer_eval_nonneg zero_le_one (k + 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hpos2
    refine hm.trans_eq ?_
    rw [h1k]
  have hsub_eq : (ascPochhammer ℝ (k + 1)).eval 1 * (ascPochhammer ℝ (k + 1)).eval 1 /
      ((ascPochhammer ℝ (k + 1)).eval (b + m) * (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) *
        ((k + 1)! : ℝ)) * z ^ (k + 1) -
      (ascPochhammer ℝ (k + 1)).eval (1 - ε) * (ascPochhammer ℝ (k + 1)).eval 1 /
      ((ascPochhammer ℝ (k + 1)).eval (b + m) * (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) *
        ((k + 1)! : ℝ)) * z ^ (k + 1) =
      (((ascPochhammer ℝ (k + 1)).eval 1 - (ascPochhammer ℝ (k + 1)).eval (1 - ε)) *
        (ascPochhammer ℝ (k + 1)).eval 1) /
      ((ascPochhammer ℝ (k + 1)).eval (b + m) * (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) *
        ((k + 1)! : ℝ)) * z ^ (k + 1) := by ring
  rw [hsub_eq]
  have hden_pos : 0 ≤ (ascPochhammer ℝ (k + 1)).eval (b + m) *
      (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) * ((k + 1)! : ℝ) := by
    have := (ascPochhammer_pos (k + 1) (b + m) hb₁).le
    have := (ascPochhammer_pos (k + 1) ((m : ℝ) + 1) hb₂).le
    positivity
  have hstep : (((ascPochhammer ℝ (k + 1)).eval 1 - (ascPochhammer ℝ (k + 1)).eval (1 - ε)) *
      (ascPochhammer ℝ (k + 1)).eval 1) /
      ((ascPochhammer ℝ (k + 1)).eval (b + m) * (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) *
        ((k + 1)! : ℝ)) * z ^ (k + 1) ≤
      (ε * ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval 2) /
      ((ascPochhammer ℝ (k + 1)).eval (b + m) * (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 1) *
        ((k + 1)! : ℝ)) * z ^ (k + 1) := by
    gcongr
  refine hstep.trans_eq ?_
  rw [hb1k, hb2k, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hbm_ne : b + (m : ℝ) ≠ 0 := hb₁.ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := hb₂.ne'
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hb1k_ne : (ascPochhammer ℝ k).eval (b + m + 1) ≠ 0 :=
    (ascPochhammer_pos k (b + m + 1) (by positivity)).ne'
  have hb2k_ne : (ascPochhammer ℝ k).eval ((m : ℝ) + 2) ≠ 0 :=
    (ascPochhammer_pos k ((m : ℝ) + 2) (by positivity)).ne'
  field_simp [hbm_ne, hm1_ne, hk1_ne, hkf_ne, hb1k_ne, hb2k_ne]

private lemma hypergeometric2F2_paramRootGap_ratio_asymptotic {b : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hb : 0 < b) :
    (fun z : ℝ ↦
      Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z /
        Real.hypergeometric2F2 1 1 (b + m) (m + 1) z - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hb₁ : 0 < b + (m : ℝ) := by positivity
  have hb₂ : 0 < (m : ℝ) + 1 := by positivity
  have ht_num := Real.tendsto_hypergeometric2F2_div_asymptotic
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < b + m + 1) (by positivity : 0 < (m : ℝ) + 2)
  have ht_den := Real.tendsto_hypergeometric2F2_div_asymptotic
    zero_lt_one zero_lt_one hb₁ hb₂
  set c_num : ℝ :=
    Real.Gamma (b + m + 1) * Real.Gamma ((m : ℝ) + 2) / (Real.Gamma 2 * Real.Gamma 2)
  set c_den : ℝ :=
    Real.Gamma (b + m) * Real.Gamma ((m : ℝ) + 1) / (Real.Gamma 1 * Real.Gamma 1)
  have hc_den : c_den ≠ 0 := by
    dsimp only [c_den]
    have := Real.Gamma_pos_of_pos hb₁
    have := Real.Gamma_pos_of_pos hb₂
    have := Real.Gamma_pos_of_pos zero_lt_one
    positivity
  have hratio_tend : Tendsto (fun z : ℝ ↦
      Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z /
        Real.hypergeometric2F2 1 1 (b + m) (m + 1) z) atTop (𝓝 (c_num / c_den)) := by
    have hq := (ht_num.div ht_den one_ne_zero).mul_const (c_num / c_den)
    rw [div_one, one_mul] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hfpos : 0 < Real.hypergeometric2F2 1 1 (b + m) (m + 1) z :=
      Real.hypergeometric2F2_pos_of_nonneg zero_le_one zero_le_one hb₁ hb₂ hz.le
    have hrpos : 0 < z ^ (1 + 1 - (b + m) - (m + 1)) := Real.rpow_pos_of_pos hz _
    have hexp : 2 + 2 - (b + (m : ℝ) + 1) - ((m : ℝ) + 2) =
        1 + 1 - (b + (m : ℝ)) - ((m : ℝ) + 1) := by ring
    simp only [Pi.div_apply]
    rw [hexp]
    have hc_num_ne : c_num ≠ 0 := by
      dsimp only [c_num]
      have := Real.Gamma_pos_of_pos (by positivity : 0 < b + (m : ℝ) + 1)
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + 2)
      have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      positivity
    field_simp [hfpos.ne', hrpos.ne', (Real.exp_pos z).ne', hc_den, hc_num_ne]
  have hratio_bdd : (fun z : ℝ ↦
      Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z /
        Real.hypergeometric2F2 1 1 (b + m) (m + 1) z) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hratio_tend.isBigO_one ℝ
  have hgp_z : (fun z : ℝ ↦ paramRootGap b m z * (z / ((b + m) * (m + 1))))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    have hz_lin : (fun z : ℝ ↦ z / ((b + m) * (m + 1))) =O[atTop] fun z : ℝ ↦ z :=
      ((isBigO_refl (fun z : ℝ ↦ z) atTop).const_mul_left (((b + m) * (m + 1))⁻¹)).congr_left
        fun z ↦ by ring
    refine ((paramRootGap_isBigO_inv_cube hm hb).mul hz_lin).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 < z := zero_lt_one.trans_le hz
    have hinv : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have hid : (z⁻¹) ^ 3 * z = z⁻¹ * z⁻¹ := by
      field_simp [hz0.ne']
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) hinv
  have hrhs_O : (fun z : ℝ ↦ paramRootGap b m z * (z / ((b + m) * (m + 1))) *
      (Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z /
        Real.hypergeometric2F2 1 1 (b + m) (m + 1) z)) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [mul_one] using hgp_z.mul hratio_bdd
  refine (IsBigO.of_bound 1 ?_).trans hrhs_O
  have hgap1 := (tendsto_paramRootGap_atTop hm hb).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgap1] with z hz hgz
  have hgp_pos : 0 < paramRootGap b m z := paramRootGap_pos hm hb hz
  have hfpos : 0 < Real.hypergeometric2F2 1 1 (b + m) (m + 1) z :=
    Real.hypergeometric2F2_pos_of_nonneg zero_le_one zero_le_one hb₁ hb₂ hz.le
  have hf2pos : 0 < Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z :=
    Real.hypergeometric2F2_pos_of_nonneg (by norm_num) (by norm_num)
      (by positivity) (by positivity) hz.le
  obtain ⟨hlow, hupp⟩ := hypergeometric2F2_one_sub_bounds m hgp_pos.le hgz.le hb hz.le
  have hdiv_nonneg : 0 ≤ 1 - Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z /
      Real.hypergeometric2F2 1 1 (b + m) (m + 1) z := by
    rw [sub_nonneg, div_le_one hfpos]
    linarith
  have hdiv_le : 1 - Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z /
      Real.hypergeometric2F2 1 1 (b + m) (m + 1) z ≤
      paramRootGap b m z * (z / ((b + m) * (m + 1))) *
        (Real.hypergeometric2F2 2 2 (b + m + 1) (m + 2) z /
          Real.hypergeometric2F2 1 1 (b + m) (m + 1) z) := by
    have hd := div_le_div_of_nonneg_right hupp hfpos.le
    rwa [sub_div, div_self hfpos.ne', mul_div_assoc] at hd
  rw [one_mul, ← norm_neg, neg_sub, Real.norm_of_nonneg hdiv_nonneg,
    Real.norm_of_nonneg (by positivity)]
  exact hdiv_le

/-- Exact large-`z` asymptotic formula for `paramRootGap b m z` (`1 ≤ m`, `0 < b`):
`ε_m(b, z) / ((1 / (Γ(b + m - 1) Γ(m))) z ^ (b + 2(m - 1)) e ^ (-z)) - 1 = O(z⁻¹)`. -/
theorem paramRootGap_asymptotic {b : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    (fun z : ℝ ↦
      paramRootGap b m z /
        ((1 / (Real.Gamma (b + m - 1) * Real.Gamma m)) *
          z ^ (b + 2 * ((m : ℝ) - 1)) * Real.exp (-z)) - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hb₁ : 0 < b + (m : ℝ) := by positivity
  have hb₂ : 0 < (m : ℝ) + 1 := by positivity
  have hbm1 : 0 < b + (m : ℝ) - 1 := by
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm).bot_lt
  set Q₁ : ℝ → ℝ := fun z ↦ kummerHeadPoly b (paramRootGap b m z) m z /
    ((-1 : ℝ) ^ (m - 1) / (ascPochhammer ℝ (m - 1)).eval b * z ^ (m - 1))
  set Q₂ : ℝ → ℝ := fun z ↦
    (ascPochhammer ℝ (m - 1)).eval (1 + paramRootGap b m z) / ((m - 1)! : ℝ)
  set Q₃ : ℝ → ℝ := fun z ↦
    Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z /
      Real.hypergeometric2F2 1 1 (b + m) (m + 1) z
  set Q₄ : ℝ → ℝ := fun z ↦
    Real.hypergeometric2F2 1 1 (b + m) (m + 1) z /
      ((Real.Gamma (b + m) * Real.Gamma ((m : ℝ) + 1) / (Real.Gamma 1 * Real.Gamma 1)) *
        z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1)) * Real.exp z)
  have hQ₁ : (fun z ↦ Q₁ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ := kummerHeadPoly_asymptotic hm hb
  have hQ₂ : (fun z ↦ Q₂ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    have hu : Tendsto (fun z ↦ 1 + paramRootGap b m z) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_paramRootGap_atTop hm hb)
    have hp := eval_sub_eval_isBigO (ascPochhammer ℝ (m - 1)) 1 hu
    have hp' : (fun z ↦ (ascPochhammer ℝ (m - 1)).eval (1 + paramRootGap b m z) -
        ((m - 1)! : ℝ)) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
      rw [← ascPochhammer_eval_one ℝ (m - 1)]
      exact (hp.congr_right fun z ↦ by ring).trans (paramRootGap_isBigO_inv hm hb)
    have hfne : ((m - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero
    refine (hp'.const_mul_left (((m - 1)! : ℝ)⁻¹)).congr_left fun z ↦ ?_
    dsimp only [Q₂]
    field_simp [hfne]
  have hQ₃ : (fun z ↦ Q₃ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ :=
    hypergeometric2F2_paramRootGap_ratio_asymptotic hm hb
  have hQ₄ : (fun z ↦ Q₄ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ :=
    Real.hypergeometric2F2_asymptotic_isBigO zero_lt_one zero_lt_one hb₁ hb₂
  have hcomb : (fun z ↦ Q₁ z / (Q₂ z * Q₃ z * Q₄ z) - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ :=
    isBigO_inv_div hQ₁ (isBigO_inv_mul (isBigO_inv_mul hQ₂ hQ₃) hQ₄)
  have hgap1 := (tendsto_paramRootGap_atTop hm hb).eventually (gt_mem_nhds zero_lt_one)
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgap1] with z hz hgz
  have hgp_pos : 0 < paramRootGap b m z := paramRootGap_pos hm hb hz
  have hid := kummerHeadPoly_div_eq_tail_product hm hb hz
  have hQ₂_pos : 0 < Q₂ z := by
    dsimp only [Q₂]
    have := ascPochhammer_pos (m - 1) (1 + paramRootGap b m z) (by linarith)
    positivity
  have hf1_pos : 0 < Real.hypergeometric2F2 1 1 (b + m) (m + 1) z :=
    Real.hypergeometric2F2_pos_of_nonneg zero_le_one zero_le_one hb₁ hb₂ hz.le
  have hf_eps_pos : 0 < Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z :=
    Real.hypergeometric2F2_pos_of_nonneg (by linarith) zero_le_one hb₁ hb₂ hz.le
  have hGbm1 : 0 < Real.Gamma (b + m - 1) := Real.Gamma_pos_of_pos hbm1
  have hGm : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  have hGbm_eq : Real.Gamma (b + m) = (b + (m : ℝ) - 1) * Real.Gamma (b + m - 1) := by
    conv_lhs => rw [show b + (m : ℝ) = (b + (m : ℝ) - 1) + 1 by ring, Real.Gamma_add_one hbm1.ne']
  have hGm1_eq : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
    Real.Gamma_add_one hm_pos.ne'
  have hrpow : z * z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1)) =
      (z ^ (b + 2 * ((m : ℝ) - 1)))⁻¹ := by
    have hz1 : z * z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1)) =
        z ^ (-(b + 2 * ((m : ℝ) - 1))) := by
      conv_lhs => arg 1; rw [← Real.rpow_one z]
      rw [← Real.rpow_add hz]
      congr 1
      ring
    rw [hz1, Real.rpow_neg hz.le]
  have hr1_pos : 0 < z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1)) := Real.rpow_pos_of_pos hz _
  have hr2_pos : 0 < z ^ (b + 2 * ((m : ℝ) - 1)) := Real.rpow_pos_of_pos hz _
  congr 1
  rw [show Q₁ z = paramRootGap b m z * Q₂ z * (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
      Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z from hid]
  dsimp only [Q₃, Q₄]
  rw [hGbm_eq, hGm1_eq, Real.Gamma_one, mul_one, div_one]
  have hexp_inv : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
  rw [hexp_inv]
  have h1 : (paramRootGap b m z * Q₂ z * (z / ((b + ((m : ℝ) - 1)) * (m : ℝ))) *
      Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z) /
      (Q₂ z *
        (Real.hypergeometric2F2 (1 - paramRootGap b m z) 1 (b + m) (m + 1) z /
          Real.hypergeometric2F2 1 1 (b + m) (m + 1) z) *
        (Real.hypergeometric2F2 1 1 (b + m) (m + 1) z /
          ((b + (m : ℝ) - 1) * Real.Gamma (b + m - 1) * ((m : ℝ) * Real.Gamma (m : ℝ)) *
            z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1)) * Real.exp z))) =
      paramRootGap b m z * Real.Gamma (b + m - 1) * Real.Gamma (m : ℝ) *
        (z * z ^ (1 + 1 - (b + m) - ((m : ℝ) + 1))) * Real.exp z := by
    have hbmnz : b + ((m : ℝ) - 1) = b + (m : ℝ) - 1 := by ring
    rw [hbmnz]
    field_simp [hQ₂_pos.ne', hf1_pos.ne', hf_eps_pos.ne', hbm1.ne', hm_pos.ne',
      hGbm1.ne', hGm.ne', hr1_pos.ne', (Real.exp_pos z).ne']
  rw [h1, hrpow]
  field_simp [hGbm1.ne', hGm.ne', hr2_pos.ne', (Real.exp_pos z).ne']

/-- **Strict asymptotic lower bound on disk eigenvalue branches**: for fixed `1 ≤ m`, `l : ℤ`,
`0 < R`, and every `B > 0`, `l + |l| + 1 + 2 (m - 1) < λ_{m, l}(B) / B`. -/
theorem eigenvalue_lower_bound_disk {R B : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ)
    (hR : 0 < R) (hB : 0 < B) :
    (l : ℝ) + |(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1) < diskBranch R m l B / B := by
  rw [diskBranch_div_field R m l hB.ne']
  have hlt := Real.kummerParamRoot_lt_neg_sub_one hm
    (by positivity : 0 < |(l : ℝ)| + 1) (by positivity : 0 < B * R ^ 2 / 2)
  linarith

/-- **Strong-field second-term asymptotic expansion on disks**: for fixed `1 ≤ m`, `l : ℤ`, and
`0 < R`,
`λ_{m, l}(B) / B - (l + |l| + 1 + 2(m - 1))`
`= (2 / (Γ(|l| + m) Γ(m))) (B R² / 2) ^ (|l| + 1 + 2(m - 1)) e ^ (-B R² / 2) (1 + O(B⁻¹))`. -/
theorem eigenvalue_asymptotics_disk {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℤ) (hR : 0 < R) :
    (fun B : ℝ ↦
      (diskBranch R m l B / B - ((l : ℝ) + |(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1))) /
        ((2 / (Real.Gamma (|(l : ℝ)| + (m : ℝ)) * Real.Gamma (m : ℝ))) *
          (B * R ^ 2 / 2) ^ (|(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1)) *
          Real.exp (-(B * R ^ 2 / 2))) - 1)
      =O[atTop] fun B : ℝ ↦ B⁻¹ := by
  have hb : 0 < |(l : ℝ)| + 1 := by positivity
  have htend : Tendsto (fun B : ℝ ↦ B * R ^ 2 / 2) atTop atTop :=
    (tendsto_id.atTop_mul_const (sq_pos_of_pos hR)).atTop_div_const zero_lt_two
  have hcomp := (paramRootGap_asymptotic hm hb).comp_tendsto htend
  have hinv : (fun B : ℝ ↦ (B * R ^ 2 / 2)⁻¹) =O[atTop] fun B : ℝ ↦ B⁻¹ :=
    ((isBigO_refl (fun B : ℝ ↦ B⁻¹) atTop).const_mul_left (2 / R ^ 2)).congr_left fun B ↦ by
      field_simp [(sq_pos_of_pos hR).ne']
  refine (hcomp.trans hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  have hdiff : diskBranch R m l B / B - ((l : ℝ) + |(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1)) =
      2 * paramRootGap (|(l : ℝ)| + 1) m (B * R ^ 2 / 2) := by
    rw [diskBranch_div_field R m l hB.ne', paramRootGap_def]
    ring
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hG1 : 0 < Real.Gamma (|(l : ℝ)| + (m : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  have hzpos : 0 < B * R ^ 2 / 2 := by positivity
  have hrpos : 0 < (B * R ^ 2 / 2) ^ (|(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1)) :=
    Real.rpow_pos_of_pos hzpos _
  dsimp only [Function.comp_def]
  rw [hdiff, show |(l : ℝ)| + 1 + (m : ℝ) - 1 = |(l : ℝ)| + (m : ℝ) by ring]
  congr 1
  field_simp [hG1.ne', hG2.ne', hrpos.ne', (Real.exp_pos (-(B * R ^ 2 / 2))).ne']

end Papers.arxiv_2402_01474

end
