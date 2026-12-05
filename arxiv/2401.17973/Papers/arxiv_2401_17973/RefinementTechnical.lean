module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.RefinementAlgo

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Asymptotic Analysis of Algorithm 2 (`lem_refine_technical`)

Formalizes the guarded `while`-loop trajectory `refineWhileIter`, convergence of unchecked
inverse-Jacobian preconditioners (`tendsto_refinePrecond`), and Lemma 4.4
(`\label{lem:refine-technical}`, `path-continuation.tex:778-834`) showing that any nonterminating
main-loop run satisfies `s_k → 0`, `u_k / s_k → 0`, `y_k → ζ`, `U_k → df(ζ)⁻¹`, and
eventually `‖U_k f(y_k)‖ ≤ (1/2) * τ * s_k`.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Asymptotic analysis (`refineWhileIter`, `tendsto_refinePrecond`, `lem_refine_technical`) -/

section TechnicalAnalysis

/-- Guarded `while`-loop trajectory of Algorithm 2: advances via `refineStep` while
`refineCheckM ... = false` and stabilizes once `refineCheckM ... = true`. -/
def refineWhileIter {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (st₀ : RefineState n) : ℕ → RefineState n
  | 0 => st₀
  | k + 1 =>
      let st := refineWhileIter f mInt r A τ st₀ k
      if refineCheckM f mInt τ st then st else refineStep f mInt r A τ st

/-- Base step `k = 0` of `refineWhileIter`. -/
@[simp]
theorem refineWhileIter_zero {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) :
    refineWhileIter f mInt r A τ st₀ 0 = st₀ := by
  simp [refineWhileIter]

/-- Step equation `k + 1` of `refineWhileIter`. -/
@[simp]
theorem refineWhileIter_succ {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) (k : ℕ) :
    refineWhileIter f mInt r A τ st₀ (k + 1) =
      let st := refineWhileIter f mInt r A τ st₀ k
      if refineCheckM f mInt τ st then st else refineStep f mInt r A τ st := by
  simp [refineWhileIter]

/-- When `refineCheckM` stays `false`, `refineWhileIter` coincides with `refineIter`. -/
theorem refineWhileIter_eq_refineIter_of_false {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n)
    (hfalse : ∀ k, refineCheckM f mInt τ (refineWhileIter f mInt r A τ st₀ k) = false) :
    ∀ k, refineWhileIter f mInt r A τ st₀ k = refineIter f mInt r A τ st₀ k
  | 0 => by rw [refineWhileIter_zero, refineIter_zero]
  | k + 1 => by
      rw [refineWhileIter_succ, refineIter_succ]; dsimp only; rw [hfalse k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [refineWhileIter_eq_refineIter_of_false f mInt r A τ st₀ hfalse k]

/-- Unchecked inverse-Jacobian preconditioners `refinePrecond ... (u k) (y k)` converge to
`(jacobiMatrixAt f.toMvPolynomial ζ)⁻¹` whenever `y k → ζ`, `u k → 0`, and `df(ζ)` is invertible. -/
theorem tendsto_refinePrecond {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {ζ : Fin n → ℂ}
    (hJζ : IsUnit (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ).det)
    {y : ℕ → Fin n → ℂ} {u : ℕ → ℝ} (hu0 : ∀ k, 0 < u k) (hu1 : ∀ k, u k < 1)
    (hy : Tendsto y atTop (𝓝 ζ)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ refinePrecond f mInt (u k) (hu0 k) (hu1 k) (y k))
      atTop (𝓝 (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ)⁻¹) := by
  set J_ζ := TauCeti.jacobiMatrixAt f.toMvPolynomial ζ
  let M : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k i j ↦
    mInt.boxCMid (u k) (hu0 k) (hu1 k)
      (f.evalJacBox mInt (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)) i j)
  let J : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial (y k)
  set R₀ : ℝ := realInfNorm ζ + 1
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; linarith [realInfNorm_nonneg ζ]
  have hy_ev : ∀ᶠ k in atTop, vecBoxNorm (singletonVecBox (y k)) ≤ R₀ := by
    filter_upwards [(Metric.tendsto_nhds.mp hy) 1 zero_lt_one] with k hk
    rw [vecBoxNorm_singletonVecBox]
    have h1 : realInfNorm (y k - ζ) ≤ 1 :=
      (realInfNorm_equiv_pi_norm (y k - ζ)).1.trans (by simpa [dist_eq_norm] using hk.le)
    have htri := realInfNorm_add_le (y k - ζ) ζ
    rw [sub_add_cancel] at htri; dsimp [R₀]; linarith
  have hJ_tendsto : Tendsto J atTop (𝓝 J_ζ) := (continuous_jacobiMatrixAt f).tendsto ζ |>.comp hy
  have hMJ_zero : Tendsto (fun k ↦ M k - J k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    obtain ⟨L_j, hLj, hlip⟩ := (f.partialCircuit j).evalBox_lipschitz_on_bounded mInt hR₀
    have hnorm_le : ∀ᶠ k in atTop, ‖(M k - J k) i j‖ ≤ 2 * L_j * u k := by
      filter_upwards [hy_ev] with k hk
      have hw := (hlip (hu0 k) (hu1 k) hk hk).1
      rw [vecBoxWidth_singletonVecBox, zero_add] at hw
      have hw_ij := (vecBoxWidth_le_iff (mul_nonneg hLj (hu0 k).le)).mp hw i
      have hM_mem : (f.evalJacBox mInt (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)) i j).mem
          (M k i j) := mInt.mem_boxCMid (hu0 k) (hu1 k) _
      have hJ_mem : (f.evalJacBox mInt (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)) i j).mem
          (J k i j) := f.memMatBox_evalJacBox mInt (hu0 k) (hu1 k)
            ((memVecBox_singletonVecBox_iff (y k) (y k)).mpr rfl) i j
      rw [f.evalJacBox_apply] at hM_mem hJ_mem
      have hre_m := hM_mem.1; have hre_j := hJ_mem.1
      have him_m := hM_mem.2; have him_j := hJ_mem.2
      rw [RealInterval.mem_def] at hre_m hre_j him_m him_j
      rw [RealInterval.wid_def, RealInterval.wid_def] at hw_ij
      have hre : |(M k i j - J k i j).re| ≤ L_j * u k := by
        rw [Complex.sub_re]; exact abs_le.mpr ⟨by linarith [hw_ij.1], by linarith [hw_ij.1]⟩
      have him : |(M k i j - J k i j).im| ≤ L_j * u k := by
        rw [Complex.sub_im]; exact abs_le.mpr ⟨by linarith [hw_ij.2], by linarith [hw_ij.2]⟩
      rw [Matrix.sub_apply]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    exact squeeze_zero_norm' hnorm_le (by simpa using hu.const_mul (2 * L_j))
  have hM_tendsto : Tendsto M atTop (𝓝 J_ζ) := by simpa using hMJ_zero.add hJ_tendsto
  have hdet_ne : J_ζ.det ≠ 0 := isUnit_iff_ne_zero.mp hJζ
  have hdet_tendsto : Tendsto (fun k ↦ (M k).det) atTop (𝓝 J_ζ.det) :=
    (Continuous.matrix_det continuous_id).tendsto J_ζ |>.comp hM_tendsto
  have hdet_ev : ∀ᶠ k in atTop, IsUnit (M k).det := by
    filter_upwards [hdet_tendsto.eventually_ne hdet_ne] with k hk
    exact isUnit_iff_ne_zero.mpr hk
  have hMinv_tendsto : Tendsto (fun k ↦ (M k)⁻¹) atTop (𝓝 J_ζ⁻¹) := by
    have hadj : Tendsto (fun k ↦ (M k).adjugate) atTop (𝓝 J_ζ.adjugate) :=
      (Continuous.matrix_adjugate continuous_id).tendsto J_ζ |>.comp hM_tendsto
    have hinv_eq : ∀ A : Matrix (Fin n) (Fin n) ℂ, A⁻¹ = (A.det)⁻¹ • A.adjugate := fun A ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]; exact (hdet_tendsto.inv₀ hdet_ne).smul hadj
  have hdiff_zero : Tendsto (fun k ↦ refinePrecond f mInt (u k) (hu0 k) (hu1 k) (y k) - (M k)⁻¹)
      atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hbound : ∀ᶠ k in atTop,
        ‖(refinePrecond f mInt (u k) (hu0 k) (hu1 k) (y k) - (M k)⁻¹) i j‖ ≤ 2 * u k := by
      filter_upwards [hdet_ev] with k hk
      rw [refinePrecond_def]
      set D := mInt.approxMatInv (u k) (hu0 k) (hu1 k) (M k) - (M k)⁻¹
      have hc := (singleton_complexBoxNorm_le_mat D i j).trans
        (mInt.approxMatInv_bound (hu0 k) (hu1 k) hk)
      simp only [singletonMatBox_apply, complexBoxNorm_def, ComplexRectInterval.singleton_re,
        ComplexRectInterval.singleton_im, RealInterval.abs_hi_eq_max_abs,
        RealInterval.singleton_lo, RealInterval.singleton_hi, max_self] at hc
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [(le_max_left _ _).trans hc, (le_max_right _ _).trans hc])
    exact squeeze_zero_norm' hbound (by simpa using hu.const_mul 2)
  simpa using hdiff_zero.add hMinv_tendsto

/-- **Lemma 4.4 (`\label{lem:refine-technical}`, `path-continuation.tex:778-834`):**
Along an infinite run `st = refineWhileIter f mInt r A τ st₀` of Algorithm 2 where the stopping
test `refineCheckM f mInt τ (st k)` is `false` at every step `k`, we have:
(i) `s_k → 0`; (ii) `u_k / s_k → 0`; (iii) `y_k → ζ`; (iv) `U_k → df(ζ)⁻¹`; and
(v) eventually `‖U_k f(y_k)‖ ≤ (1/2) * τ * s_k`. -/
theorem lem_refine_technical {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hrun : ∀ k, refineCheckM f mInt τ
      (refineWhileIter f mInt r A τ
        (refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1) k) =
      false) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    let st := refineWhileIter f mInt r A τ st₀
    Tendsto (fun k ↦ (st k).s) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (st k).u / (st k).s) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (st k).y) atTop (𝓝 ζ) ∧
      Tendsto (fun k ↦ (st k).U) atTop (𝓝 (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ)⁻¹) ∧
      (∀ᶠ k in atTop, realInfNorm ((st k).U *ᵥ f.eval (st k).y) ≤ (1 / 2 : ℝ) * τ * (st k).s) := by
  classical
  obtain ⟨ζ₀, _, _, huniq, _, hpt⟩ := mooreBox_criterion f hm
  cases huniq ζ hζ_mem hfζ
  have hr_pos : 0 < r := ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
  set st₀ := refineInitState x r A u₀ hr_pos hu₀0 hu₀1
  have hst_eq := refineWhileIter_eq_refineIter_of_false f mInt r A τ st₀ hrun
  intro _ st
  simp_rw [show ∀ k, st k = refineIter f mInt r A τ st₀ k from hst_eq]
  set it := refineIter f mInt r A τ st₀
  have htrack := lem_track_y f mInt hm hζ_mem hfζ ⟨hτ0, hτ1⟩ hu₀0 hu₀1
  have hconv := lem_convergence_y_iter f mInt hm hζ_mem hfζ τ hu₀0 hu₀1
  have hshrink_inf : ∀ N, ∃ k ≥ N,
      vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s := by
    by_contra! hfin; obtain ⟨K₀, hK₀⟩ := hfin
    have hs_const : ∀ k ≥ K₀, (it k).s = (it K₀).s := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have h1 : ¬ vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s :=
          not_le.mpr (hK₀ k hk)
        rw [show it (k + 1) = refineStep f mInt r A τ (it k) from refineIter_succ _ _ _ _ _ _ k,
          refineStep_s_of_not_shrink f mInt r A τ (it k) h1, ih]
    set c₀ : ℝ := (1 / 64 : ℝ) * τ * (it K₀).s
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := (it K₀).hs_pos; positivity
    have hqn_fin : ∃ K₁ ≥ K₀, ∀ k ≥ K₁, refineIsQNStep f mInt A τ (it k) = false := by
      by_contra! hqn_inf
      have hcount_mono : Monotone (refineQNCount f mInt r A τ st₀) :=
        monotone_nat_of_le_succ fun k ↦ by rw [refineQNCount_succ]; exact Nat.le_add_right _ _
      have hcount_unb : ∀ M : ℕ, ∃ N ≥ K₀, M ≤ refineQNCount f mInt r A τ st₀ N := fun M ↦ by
        induction M with
        | zero => exact ⟨K₀, le_rfl, Nat.zero_le _⟩
        | succ M ih =>
          obtain ⟨N, hNK₀, hMN⟩ := ih; obtain ⟨k, hkN, hqn⟩ := hqn_inf N hNK₀
          have hqn_t : refineIsQNStep f mInt A τ (it k) = true := Bool.eq_true_of_ne_false hqn
          refine ⟨k + 1, by omega, ?_⟩
          have hck : M ≤ refineQNCount f mInt r A τ st₀ k := hMN.trans (hcount_mono hkN)
          rw [refineQNCount_succ, hqn_t]; simp only [↓reduceIte]; omega
      have hgeom : Tendsto (fun M : ℕ ↦ (25 / 13 : ℝ) * ((7 / 8 : ℝ) * (12 / 13 : ℝ) ^ M * r))
          atTop (𝓝 0) := by
        have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 12 / 13)
          (by norm_num : (12 / 13 : ℝ) < 1)
        simpa using ((hp.const_mul (7 / 8 : ℝ)).mul_const r).const_mul (25 / 13 : ℝ)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hgeom) c₀ hc₀_pos
      have hM_le : (25 / 13 : ℝ) * ((7 / 8 : ℝ) * (12 / 13 : ℝ) ^ M * r) < c₀ := by
        have h := hM M le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      obtain ⟨N, hNK₀, hMN⟩ := hcount_unb M; obtain ⟨k, hkN, hqn⟩ := hqn_inf N hNK₀
      have hqn_t : refineIsQNStep f mInt A τ (it k) = true := Bool.eq_true_of_ne_false hqn
      have hkK₀ : K₀ ≤ k := hNK₀.trans hkN
      have hprec_and := (refineIsQNStep_eq_true_iff f mInt A τ (it k)).mp hqn_t
      have hpow_le : (12 / 13 : ℝ) ^ (refineQNCount f mInt r A τ st₀ k) ≤ (12 / 13 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hMN.trans (hcount_mono hkN))
      have hy_ζ : realInfNorm ((it k).y - ζ) ≤ (7 / 8 : ℝ) * r := (hconv k).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
          (pow_le_one₀ (by norm_num) (by norm_num))) hr_pos.le)
      have hprec2 : vecBoxWidth (mInt.boxVecSub (it k).u (it k).hu_pos (it k).hu_lt_one
          (singletonVecBox (it k).y) (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one
            (singletonMatBox A) (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one
              (singletonVecBox (it k).y)))) ≤
          (1 / 40 : ℝ) * vecBoxNorm (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one
            (singletonMatBox A) (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one
              (singletonVecBox (it k).y))) := by
        simpa only [← refineDelta_def] using hprec_and.2
      obtain ⟨hδ_le, _, _⟩ := quasiNewton_step_contraction f mInt hm hζ_mem hfζ
        (it k).hu_pos (it k).hu_lt_one (hconv k).1 hy_ζ hprec2
      rw [← refineDelta_def] at hδ_le
      have hδ_gt : c₀ < vecBoxNorm (refineDelta f mInt A (it k)) := by
        have h := hK₀ k hkK₀; rwa [hs_const k hkK₀] at h
      have hle_M : (7 / 8 : ℝ) * (12 / 13 : ℝ) ^ (refineQNCount f mInt r A τ st₀ k) * r ≤
          (7 / 8 : ℝ) * (12 / 13 : ℝ) ^ M * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hr_pos.le
      linarith [(hconv k).2]
    obtain ⟨K₁, hK₁K₀, hK₁_noqn⟩ := hqn_fin
    have step_br2 : ∀ k ≥ K₁,
        ¬ vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s ∧
        (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A (it k)) <
          vecBoxWidth (mInt.boxVecSub (it k).u (it k).hu_pos (it k).hu_lt_one
            (singletonVecBox (it k).y) (refineDelta f mInt A (it k))) := fun k hk ↦ by
      have h1 : ¬ vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s :=
        not_le.mpr (hK₀ k (hK₁K₀.trans hk))
      have hqn_f := (refineIsQNStep_eq_false_iff f mInt A τ (it k)).mp (hK₁_noqn k hk)
      exact ⟨h1, hqn_f.resolve_left h1⟩
    have hbr2 : ∀ m : ℕ, (it (K₁ + m)).y = (it K₁).y ∧
        (it (K₁ + m)).u = (it K₁).u * (1 / 2 : ℝ) ^ m ∧
        (1 / 40 : ℝ) * c₀ < vecBoxWidth (mInt.boxVecSub (it (K₁ + m)).u
          (it (K₁ + m)).hu_pos (it (K₁ + m)).hu_lt_one (singletonVecBox (it K₁).y)
          (refineDelta f mInt A (it (K₁ + m)))) := fun m ↦ by
      have hy_u : (it (K₁ + m)).y = (it K₁).y ∧ (it (K₁ + m)).u = (it K₁).u * (1 / 2 : ℝ) ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          obtain ⟨h1, h2⟩ := step_br2 (K₁ + m) (Nat.le_add_right K₁ m)
          rw [← Nat.add_assoc, show it ((K₁ + m) + 1) = refineStep f mInt r A τ (it (K₁ + m))
            from refineIter_succ _ _ _ _ _ _ (K₁ + m),
            refineStep_y_of_uprec f mInt r A τ (it (K₁ + m)) h1 h2,
            refineStep_u_of_uprec f mInt r A τ (it (K₁ + m)) h1 h2]
          exact ⟨ih.1, by rw [ih.2, pow_succ]; ring⟩
      obtain ⟨_, h2⟩ := step_br2 (K₁ + m) (Nat.le_add_right K₁ m)
      have hc_lt : c₀ < vecBoxNorm (refineDelta f mInt A (it (K₁ + m))) := by
        have h := hK₀ (K₁ + m) (hK₁K₀.trans (Nat.le_add_right K₁ m))
        rwa [hs_const (K₁ + m) (hK₁K₀.trans (Nat.le_add_right K₁ m))] at h
      refine ⟨hy_u.1, hy_u.2, ?_⟩; rw [← hy_u.1]; linarith
    set y₁ := (it K₁).y; set R₀ := realInfNorm y₁
    obtain ⟨L_f, hLf, hlip_f⟩ := f.evalBox_lipschitz_on_bounded mInt (realInfNorm_nonneg y₁)
    set M_X := realInfNorm (f.eval y₁) + L_f
    obtain ⟨M_δ, C_mv, hMδ, hCmv, hmv⟩ := boxMatMulVec_singleton_bounds mInt
      (realInfMatNorm_nonneg A) (by linarith [realInfNorm_nonneg (f.eval y₁)] : 0 ≤ M_X)
    set B_sub := max 1 (max R₀ M_δ); set K_tot := C_mv * (L_f + 1) + 2 * B_sub
    have hgeom_u : Tendsto (fun m : ℕ ↦ K_tot * ((it K₁).u * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using (hp.const_mul (it K₁).u).const_mul K_tot
    obtain ⟨m, hm_small⟩ := (Metric.tendsto_atTop.mp hgeom_u) ((1 / 40 : ℝ) * c₀) (by positivity)
    set um := (it (K₁ + m)).u
    have hum0 := (it (K₁ + m)).hu_pos; have hum1 := (it (K₁ + m)).hu_lt_one
    have hm_lt : K_tot * um < (1 / 40 : ℝ) * c₀ := by
      have h := hm_small m le_rfl
      rwa [← (hbr2 m).2.1, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) hum0.le)] at h
    have hsing_n : vecBoxNorm (singletonVecBox y₁) ≤ R₀ := by rw [vecBoxNorm_singletonVecBox]
    have hfw : vecBoxWidth (f.evalBox mInt um hum0 hum1 (singletonVecBox y₁)) ≤ L_f * um := by
      have h := (hlip_f hum0 hum1 hsing_n hsing_n).1
      rwa [vecBoxWidth_singletonVecBox, zero_add] at h
    have hfn : vecBoxNorm (f.evalBox mInt um hum0 hum1 (singletonVecBox y₁)) ≤ M_X := by
      have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth
        (f.memVecBox_evalBox mInt hum0 hum1 ((memVecBox_singletonVecBox_iff y₁ y₁).mpr rfl))
      linarith [mul_le_of_le_one_right hLf hum1.le]
    have hδ_eq : refineDelta f mInt A (it (K₁ + m)) = mInt.boxMatMulVec um hum0 hum1
        (singletonMatBox A) (f.evalBox mInt um hum0 hum1 (singletonVecBox y₁)) := by
      rw [refineDelta_def, (hbr2 m).1]
    have hδ_bd := hmv hum0 hum1 le_rfl hfn; rw [← hδ_eq] at hδ_bd
    have hδw : vecBoxWidth (refineDelta f mInt A (it (K₁ + m))) ≤ C_mv * (L_f + 1) * um :=
      hδ_bd.2.trans ((mul_le_mul_of_nonneg_left (by linarith : _ + um ≤ (L_f + 1) * um)
        hCmv).trans_eq (by ring))
    have hsubw : vecBoxWidth (mInt.boxVecSub um hum0 hum1 (singletonVecBox y₁)
        (refineDelta f mInt A (it (K₁ + m)))) ≤ K_tot * um := by
      rw [vecBoxWidth_le_iff (mul_nonneg (by positivity) hum0.le)]
      intro i; rw [mInt.boxVecSub_apply]
      have hyi : complexBoxNorm (singletonVecBox y₁ i) ≤ R₀ := by
        have hn := (vecBoxNorm_le_iff (vecBoxNorm_nonneg (singletonVecBox y₁))).mp le_rfl i
        rw [complexBoxNorm_def]; exact (max_le hn.1 hn.2).trans hsing_n
      have hδi : complexBoxNorm (refineDelta f mInt A (it (K₁ + m)) i) ≤ M_δ := by
        have hn := (vecBoxNorm_le_iff hMδ).mp hδ_bd.1 i
        rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
      have hδiw : complexBoxWidth (refineDelta f mInt A (it (K₁ + m)) i) ≤
          C_mv * (L_f + 1) * um := by
        have hw := (vecBoxWidth_le_iff (by positivity)).mp hδw i
        rw [complexBoxWidth_def]; exact max_le hw.1 hw.2
      have hc := (cbox_sub_bounds mInt hum0 hum1 (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) hyi hδi).2
      rw [singletonVecBox_apply, singleton_complexBoxWidth_zero, zero_add] at hc
      have htot : complexBoxWidth (mInt.boxCSub um hum0 hum1 (singletonVecBox y₁ i)
          (refineDelta f mInt A (it (K₁ + m)) i)) ≤ K_tot * um := by
        rw [singletonVecBox_apply]; linarith
      exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩
    linarith [(hbr2 m).2.2]
  have hs_zero : Tendsto (fun k ↦ (it k).s) atTop (𝓝 0) := by
    refine tendsto_zero_of_antitone_halving (fun k ↦ (it k).hs_pos.le)
      (fun k ↦ by
        dsimp only [it]; rw [refineIter_succ]
        exact (refineStep_monotone_and_precond f mInt r A τ (it k)).1) fun N ↦ ?_
    obtain ⟨k, hkN, hk_sh⟩ := hshrink_inf N; refine ⟨k, hkN, ?_⟩
    rw [show it (k + 1) = refineStep f mInt r A τ (it k) from refineIter_succ _ _ _ _ _ _ k,
      refineStep_s_of_shrink f mInt r A τ (it k) hk_sh]
  have hus_zero : Tendsto (fun k ↦ (it k).u / (it k).s) atTop (𝓝 0) := by
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hs_zero) ((1 / 16 : ℝ) * τ * r) (by positivity)
    have hs_lt : ∀ k ≥ K₀, (it k).s < (1 / 16 : ℝ) * τ * r := fun k hk ↦ by
      have h := hK₀ k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (it k).hs_pos] at h
    rw [← tendsto_add_atTop_iff_nat K₀]
    refine tendsto_zero_of_antitone_halving
      (fun m ↦ div_nonneg (it (m + K₀)).hu_pos.le (it (m + K₀)).hs_pos.le)
      (fun m ↦ ?_) (fun M ↦ ?_)
    · rw [show m + 1 + K₀ = (m + K₀) + 1 by omega]; set k := m + K₀
      have hk_lt : (it k).s / 2 < (1 / 16 : ℝ) * τ * r := by
        linarith [hs_lt k (Nat.le_add_left K₀ m), (it k).hs_pos]
      rw [show it (k + 1) = refineStep f mInt r A τ (it k) from refineIter_succ _ _ _ _ _ _ k]
      by_cases h1 : vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s
      · rw [refineStep_s_of_shrink f mInt r A τ (it k) h1,
          refineStep_u_of_shrink_fast f mInt r A τ (it k) h1 hk_lt,
          show ((it k).u / 4) / ((it k).s / 2) = ((it k).u / (it k).s) / 2 by ring]
        linarith [div_pos (it k).hu_pos (it k).hs_pos]
      · rw [refineStep_s_of_not_shrink f mInt r A τ (it k) h1]
        by_cases h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A (it k)) <
            vecBoxWidth (mInt.boxVecSub (it k).u (it k).hu_pos (it k).hu_lt_one
              (singletonVecBox (it k).y) (refineDelta f mInt A (it k)))
        · rw [refineStep_u_of_uprec f mInt r A τ (it k) h1 h2,
            show ((it k).u / 2) / (it k).s = ((it k).u / (it k).s) / 2 by ring]
          linarith [div_pos (it k).hu_pos (it k).hs_pos]
        · rw [refineStep_u_of_qn f mInt r A τ (it k) h1 h2]
    · obtain ⟨k, hkM, hk_sh⟩ := hshrink_inf (M + K₀)
      refine ⟨k - K₀, by omega, ?_⟩
      rw [show k - K₀ + K₀ = k by omega, show k - K₀ + 1 + K₀ = k + 1 by omega]
      have hk_lt : (it k).s / 2 < (1 / 16 : ℝ) * τ * r := by
        linarith [hs_lt k (by omega), (it k).hs_pos]
      rw [show it (k + 1) = refineStep f mInt r A τ (it k) from refineIter_succ _ _ _ _ _ _ k,
        refineStep_s_of_shrink f mInt r A τ (it k) hk_sh,
        refineStep_u_of_shrink_fast f mInt r A τ (it k) hk_sh hk_lt]
      exact le_of_eq (by ring)
  have hu_zero : Tendsto (fun k ↦ (it k).u) atTop (𝓝 0) :=
    squeeze_zero_norm (f := fun k ↦ (it k).u) (a := fun k ↦ (it k).u / (it k).s * r)
      (fun k ↦ by
        rw [Real.norm_of_nonneg (it k).hu_pos.le, div_mul_eq_mul_div,
          le_div_iff₀ (it k).hs_pos]
        exact mul_le_mul_of_nonneg_left (htrack k).2.2 (it k).hu_pos.le)
      (by simpa using hus_zero.mul_const r)
  have hy_tendsto : Tendsto (fun k ↦ (it k).y) atTop (𝓝 ζ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hs_zero) (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hsk : (it k).s < ε / 2 := by
      have h := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (it k).hs_pos] at h
    rw [dist_eq_norm]; linarith [(realInfNorm_equiv_pi_norm ((it k).y - ζ)).2, (htrack k).1]
  have hJζ_unit : IsUnit (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ).det := (hpt ζ hζ_mem).2.1
  have hU_tendsto : Tendsto (fun k ↦ (it k).U) atTop
      (𝓝 (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ)⁻¹) := by
    rw [← tendsto_add_atTop_iff_nat 1, show (fun m ↦ (it (m + 1)).U) = fun m ↦
      refinePrecond f mInt (it (m + 1)).u (it (m + 1)).hu_pos (it (m + 1)).hu_lt_one
        (it (m + 1)).y from
      funext fun m ↦ by
        have hstep : it (m + 1) = refineStep f mInt r A τ (it m) := refineIter_succ _ _ _ _ _ _ m
        exact (congrArg RefineState.U hstep).trans
          ((refineStep_monotone_and_precond f mInt r A τ (it m)).2.2.trans
            (congrArg (fun s : RefineState n ↦
              refinePrecond f mInt s.u s.hu_pos s.hu_lt_one s.y) hstep.symm)) ]
    exact tendsto_refinePrecond f mInt hJζ_unit
      (fun m ↦ (it (m + 1)).hu_pos) (fun m ↦ (it (m + 1)).hu_lt_one)
      ((tendsto_add_atTop_iff_nat 1).mpr hy_tendsto)
      ((tendsto_add_atTop_iff_nat 1).mpr hu_zero)
  have hUf_ev : ∀ᶠ k in atTop,
      realInfNorm ((it k).U *ᵥ f.eval (it k).y) ≤ (1 / 2 : ℝ) * τ * (it k).s := by
    obtain ⟨k₀, _, hk₀_sh⟩ := hshrink_inf 0
    have shrink_step : ∀ j,
        vecBoxNorm (refineDelta f mInt A (it j)) ≤ (1 / 64 : ℝ) * τ * (it j).s →
        realInfNorm ((it (j + 1)).y - ζ) ≤ (1 / 4 : ℝ) * τ * (it (j + 1)).s := fun j hj ↦ by
      have hAf_mem : memVecBox (refineDelta f mInt A (it j)) (A *ᵥ f.eval (it j).y) := by
        rw [refineDelta_def]
        exact mInt.memVecBox_boxMatMulVec (it j).hu_pos (it j).hu_lt_one
          ((memMatBox_singletonMatBox_iff A A).mpr rfl)
          (f.memVecBox_evalBox mInt (it j).hu_pos (it j).hu_lt_one
            ((memVecBox_singletonVecBox_iff (it j).y (it j).y).mpr rfl))
      have hAf_le := (realInfNorm_le_vecBoxNorm hAf_mem).trans hj
      have hyj : realInfNorm ((it j).y - ζ) ≤ (1 / 8 : ℝ) * τ * (it j).s := by
        linarith [(hpt (it j).y (htrack j).2.1).2.2.2.2.1]
      rw [show it (j + 1) = refineStep f mInt r A τ (it j) from refineIter_succ _ _ _ _ _ _ j,
        refineStep_y_of_shrink f mInt r A τ (it j) hj,
        refineStep_s_of_shrink f mInt r A τ (it j) hj]
      linarith
    have hy_quarter : ∀ k ≥ k₀ + 1, realInfNorm ((it k).y - ζ) ≤ (1 / 4 : ℝ) * τ * (it k).s := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => exact shrink_step k₀ hk₀_sh
      | succ k hk ih =>
        by_cases h1 : vecBoxNorm (refineDelta f mInt A (it k)) ≤ (1 / 64 : ℝ) * τ * (it k).s
        · exact shrink_step k h1
        · rw [show it (k + 1) = refineStep f mInt r A τ (it k) from refineIter_succ _ _ _ _ _ _ k]
          by_cases h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A (it k)) <
              vecBoxWidth (mInt.boxVecSub (it k).u (it k).hu_pos (it k).hu_lt_one
                (singletonVecBox (it k).y) (refineDelta f mInt A (it k)))
          · rw [refineStep_y_of_uprec f mInt r A τ (it k) h1 h2,
              refineStep_s_of_not_shrink f mInt r A τ (it k) h1]
            exact ih
          · rw [refineStep_y_of_qn f mInt r A τ (it k) h1 h2,
              refineStep_s_of_not_shrink f mInt r A τ (it k) h1]
            have hy_ζ : realInfNorm ((it k).y - ζ) ≤ (7 / 8 : ℝ) * r := (hconv k).2.trans
              (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
                (pow_le_one₀ (by norm_num) (by norm_num))) hr_pos.le)
            have hprec2 : vecBoxWidth (mInt.boxVecSub (it k).u (it k).hu_pos (it k).hu_lt_one
                (singletonVecBox (it k).y)
                (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (singletonMatBox A)
                  (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one
                    (singletonVecBox (it k).y)))) ≤
                (1 / 40 : ℝ) * vecBoxNorm
                  (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (singletonMatBox A)
                    (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one
                      (singletonVecBox (it k).y))) := by
              simpa only [← refineDelta_def] using not_lt.mp h2
            obtain ⟨_, hnext_ζ, _⟩ := quasiNewton_step_contraction f mInt hm hζ_mem hfζ
              (it k).hu_pos (it k).hu_lt_one (hconv k).1 hy_ζ hprec2
            rw [← refineDelta_def] at hnext_ζ
            exact (hnext_ζ.trans (mul_le_of_le_one_left (realInfNorm_nonneg _)
              (by norm_num))).trans ih
    set J_ζ := TauCeti.jacobiMatrixAt f.toMvPolynomial ζ
    set M_U : ℝ := realInfMatNorm J_ζ⁻¹ + 1
    have hMU_pos : 0 < M_U := by dsimp [M_U]; linarith [realInfMatNorm_nonneg J_ζ⁻¹]
    have hU_norm_ev : ∀ᶠ k in atTop, realInfMatNorm (it k).U ≤ M_U := by
      have ht := (continuous_realInfMatNorm n).tendsto J_ζ⁻¹ |>.comp hU_tendsto
      filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with k hk
      rw [Real.dist_eq] at hk; dsimp only [Function.comp_apply, M_U] at hk ⊢
      linarith [(abs_le.mp hk.le).2]
    have hUJ_ev : ∀ᶠ k in atTop, realInfMatNorm ((it k).U * J_ζ) ≤ (5 / 4 : ℝ) := by
      have hmul : Tendsto (fun k ↦ (it k).U * J_ζ) atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [← Matrix.nonsing_inv_mul J_ζ hJζ_unit]; exact hU_tendsto.mul tendsto_const_nhds
      have hnorm := (continuous_realInfMatNorm n).tendsto 1 |>.comp hmul
      have h1_le : realInfMatNorm (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 := by
        rw [realInfMatNorm_def, complexMatCLM_one]; exact ContinuousLinearMap.norm_id_le
      filter_upwards [(Metric.tendsto_nhds.mp hnorm) (1 / 4 : ℝ) (by norm_num)] with k hk
      rw [Real.dist_eq] at hk; dsimp only [Function.comp_apply] at hk
      linarith [(abs_le.mp hk.le).2]
    have hrem_ev : ∀ᶠ k in atTop,
        realInfNorm (f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ)) ≤
          (1 / (4 * M_U)) * realInfNorm ((it k).y - ζ) := by
      have hfd := (f.hasFDerivAt_eval ζ).isLittleO.bound
        (show (0 : ℝ) < 1 / (8 * M_U) by positivity)
      filter_upwards [hy_tendsto.eventually hfd] with k hk
      have happly : ((TauCeti.jacobiMatrixAt f.toMvPolynomial ζ).mulVecLin.toContinuousLinearMap)
          ((it k).y - ζ) = J_ζ *ᵥ ((it k).y - ζ) := rfl
      rw [hfζ, sub_zero, happly] at hk
      calc realInfNorm (f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ))
          ≤ ‖f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ)‖ := (realInfNorm_equiv_pi_norm _).1
        _ ≤ (1 / (8 * M_U)) * ‖(it k).y - ζ‖ := hk
        _ ≤ (1 / (8 * M_U)) * (2 * realInfNorm ((it k).y - ζ)) :=
            mul_le_mul_of_nonneg_left (realInfNorm_equiv_pi_norm _).2 (by positivity)
        _ = (1 / (4 * M_U)) * realInfNorm ((it k).y - ζ) := by simp only [one_div, mul_inv]; ring
    filter_upwards [Filter.eventually_ge_atTop (k₀ + 1), hU_norm_ev, hUJ_ev, hrem_ev]
      with k hk hUn hUJ hrem
    have hid : (it k).U *ᵥ f.eval (it k).y = ((it k).U * J_ζ) *ᵥ ((it k).y - ζ) +
        (it k).U *ᵥ (f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]; congr 1; abel
    have htri := realInfNorm_add_le (((it k).U * J_ζ) *ᵥ ((it k).y - ζ))
      ((it k).U *ᵥ (f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ)))
    have ht1 : realInfNorm (((it k).U * J_ζ) *ᵥ ((it k).y - ζ)) ≤
        (5 / 4 : ℝ) * realInfNorm ((it k).y - ζ) :=
      (realInfNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hUJ (realInfNorm_nonneg _))
    have ht2 : realInfNorm ((it k).U *ᵥ (f.eval (it k).y - J_ζ *ᵥ ((it k).y - ζ))) ≤
        (1 / 4 : ℝ) * realInfNorm ((it k).y - ζ) :=
      (realInfNorm_mulVec_le _ _).trans
        ((mul_le_mul hUn hrem (realInfNorm_nonneg _) hMU_pos.le).trans_eq
          (by field_simp [hMU_pos.ne']))
    rw [hid]; linarith [hy_quarter k hk, mul_pos hτ0 (it k).hs_pos]
  exact ⟨hs_zero, hus_zero, hy_tendsto, hU_tendsto, hUf_ev⟩

end TechnicalAnalysis

end

end Papers.arxiv_2401_17973
