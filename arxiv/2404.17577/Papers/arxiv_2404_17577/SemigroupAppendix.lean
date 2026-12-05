module

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Spectral
public import PaperLib.Analysis.Subadditive.ContinuousFekete
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Exponential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Semigroup Appendix and Exponential Steady-State Equivalence (`arxiv-2404.17577`)

Appendix A abstract semigroup theory and the dynamical fixed-point equivalence up to
`thm:exponential_steady_state` (`RoonSims_26.04.2024.tex` lines 1200–1344):
- Closed invariant subspace restriction of bounded-generator semigroups (`lem:subspace_semigroup`).
- Continuous-time Fekete subadditive limit bridge (`lem:Fekete`).
- Growth bound formula `ω₀ = inf_{t > 0} t⁻¹ log ‖S_t‖ = lim_{t → ∞} t⁻¹ log ‖S_t‖` and
  Gelfand spectral radius identity `rad(S_t) = exp(t ω₀)` (`lem:appendix_growth_bound`).
- Lyapunov uniform exponential stability characterization (`Lyapunov`).
- Exponential operator-norm convergence onto the fixed-point projection (`lem:exp_decay`).
- Pre-composition semigroup `precompSemigroup` (`T'_t`), `IsDynamicalFixedPoint`, and the
  equivalence `thm_exponential_steady_state` (`thm:exponential_steady_state`, `(1) ↔ (2)`),
  together with the projection-form characterization `P(ξ) = ξ(1) π`.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology ComplexOrder

namespace Papers.arxiv_2404_17577

/-! ### 1. Subspace semigroups, Fekete's lemma, and growth bound / Gelfand formula -/

section SemigroupPrelims

open TauCeti.Semigroups in
/-- Invariance of a closed submodule `Y` under `ofBounded A` implies invariance under `A`
(`lem:subspace_semigroup`, generator invariance). -/
lemma lem_subspace_generator_invariant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (Y : Submodule ℝ X) (hYc : IsClosed (Y : Set X))
    (hS_inv : ∀ t : ℝ≥0, ∀ y ∈ Y,
      StronglyContinuousSemigroup.ofBounded A t y ∈ Y) :
    ∀ y ∈ Y, A y ∈ Y := by
  let S := StronglyContinuousSemigroup.ofBounded A
  have hinv : S.generator.IsInvariant Y := S.generator_isInvariant_of_isClosed Y hS_inv hYc
  intro y hy
  have hy_dom : y ∈ S.generator.domain := by
    rw [S.generator_domain, StronglyContinuousSemigroup.ofBounded_domain_eq_top A]; trivial
  have hmem := hinv.apply_mem ⟨y, hy_dom⟩ hy
  have hgen : S.generator ⟨y, hy_dom⟩ = A y := by
    simpa [S] using (LinearPMap.ext_iff.mp
      (StronglyContinuousSemigroup.ofBounded_generator A)).2 (x := y) (hf := hy_dom)
      (hg := trivial)
  rwa [hgen] at hmem

open TauCeti.Semigroups in
/-- **Lemma (`lem:subspace_semigroup`)**: restricting `ofBounded A` to an invariant closed
submodule `Y` yields `ofBounded (A.restrict hA_inv)`. -/
lemma lem_subspace_semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (Y : Submodule ℝ X) [CompleteSpace Y]
    (hS_inv : ∀ t : ℝ≥0, ∀ y ∈ Y,
      StronglyContinuousSemigroup.ofBounded A t y ∈ Y) :
    (StronglyContinuousSemigroup.ofBounded A).restrict Y hS_inv =
      StronglyContinuousSemigroup.ofBounded
        (A.restrict (lem_subspace_generator_invariant A Y
          (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace Y›).isClosed hS_inv)) := by
  let S := StronglyContinuousSemigroup.ofBounded A
  have hYc : IsClosed (Y : Set X) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace Y›).isClosed
  have hA_inv := lem_subspace_generator_invariant A Y hYc hS_inv
  refine StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq (A.restrict hA_inv) ?_
  rw [S.restrict_generator Y hS_inv hYc]
  refine LinearPMap.ext ?_ fun y hy₁ _ ↦ Subtype.ext ?_
  · rw [LinearPMap.restrict_domain, S.generator_domain,
      StronglyContinuousSemigroup.ofBounded_domain_eq_top A, Submodule.comap_top]; rfl
  · change ((S.generator.restrict (S.generator_isInvariant_of_isClosed Y hS_inv hYc).apply_mem
        ⟨y, hy₁⟩ : Y) : X) = (A.restrict hA_inv y : X)
    rw [LinearPMap.coe_restrict_apply, ContinuousLinearMap.coe_restrict_apply]
    have hy_dom : (y : X) ∈ S.generator.domain := by
      rw [S.generator_domain, StronglyContinuousSemigroup.ofBounded_domain_eq_top A]; trivial
    simpa [S] using (LinearPMap.ext_iff.mp
      (StronglyContinuousSemigroup.ofBounded_generator A)).2 (x := (y : X)) (hf := hy_dom)
      (hg := trivial)

/-- **Lemma (`lem:Fekete`)**: continuous-time Fekete subadditive limit for nonnegative functions
bounded above on compact subintervals of `(0, ∞)`. -/
lemma lem_fekete {f : ℝ → ℝ} (hf : Subadditive.PosRealSubadditive f)
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hbdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Set.Icc a b)) :
    Filter.Tendsto (fun t : ℝ ↦ f t / t) Filter.atTop
      (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Set.Ioi 0))) :=
  Subadditive.tendsto_div_atTop_csInf_of_nonneg hf hnonneg hbdd

/-- Continuous-time Fekete subadditive limit under a linear lower bound `c * t ≤ f t`, covering
sign-changing subadditive functions such as `t ↦ Real.log ‖S_t‖`. -/
lemma lem_fekete_of_linear_lower {f : ℝ → ℝ} (hf : Subadditive.PosRealSubadditive f) {c : ℝ}
    (hlow : ∀ t : ℝ, 0 < t → c * t ≤ f t)
    (hbdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Set.Icc a b)) :
    Filter.Tendsto (fun t : ℝ ↦ f t / t) Filter.atTop
      (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Set.Ioi 0))) :=
  Subadditive.tendsto_div_atTop_csInf_of_linear_lower hf hlow hbdd

private def restrictScalarsCLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (X →L[ℂ] X) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun T ↦ by
      change ‖T.restrictScalars ℝ‖ ≤ 1 * ‖T‖
      rw [ContinuousLinearMap.norm_restrictScalars, one_mul]

private lemma exp_restrictScalars {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) :
    (NormedSpace.exp A).restrictScalars ℝ = NormedSpace.exp (A.restrictScalars ℝ) := by
  let φ := restrictScalarsCLM X
  have hpow (k : ℕ) : φ (A ^ k) = (A.restrictScalars ℝ) ^ k := by
    induction k with
    | zero => ext x; rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  have hsumL := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map φ φ.continuous)
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A.restrictScalars ℝ)).congr_fun
    fun k ↦ by rw [← hpow k]
  exact hsumL.unique hsumR

private lemma norm_exp_smul_restrictScalars {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) (t : ℝ) :
    ‖NormedSpace.exp (t • A)‖ = ‖NormedSpace.exp (t • A.restrictScalars ℝ)‖ := by
  have h1 : (NormedSpace.exp (t • A)).restrictScalars ℝ =
      NormedSpace.exp (t • A.restrictScalars ℝ) := by
    rw [exp_restrictScalars]; rfl
  rw [← h1, ContinuousLinearMap.norm_restrictScalars]

private lemma exp_smul_lower_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (A : X →L[ℂ] X) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-‖A‖ * t) ≤ ‖NormedSpace.exp (t • A)‖ := by
  have hid : (1 : X →L[ℂ] X) = NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) := by
    have h := ContinuousLinearMap.exp_add_smul A ((-t : ℝ) : ℂ) (t : ℂ)
    rw [← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, zero_smul,
      NormedSpace.exp_zero] at h
    have h1 : (1 : X →L[ℂ] X) =
        NormedSpace.exp (((-t : ℝ) : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A) :=
      ContinuousLinearMap.one_def.trans (h.trans (ContinuousLinearMap.mul_def _ _).symm)
    simpa only [Complex.coe_smul] using h1
  have hmul : 1 ≤ ‖NormedSpace.exp ((-t) • A)‖ * ‖NormedSpace.exp (t • A)‖ := by
    calc (1 : ℝ) = ‖(1 : X →L[ℂ] X)‖ := norm_one.symm
      _ = ‖NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A)‖ := by rw [hid]
      _ ≤ ‖NormedSpace.exp ((-t) • A)‖ * ‖NormedSpace.exp (t • A)‖ := norm_mul_le _ _
  have hneg : ‖NormedSpace.exp ((-t) • A)‖ ≤ Real.exp (‖A‖ * t) := by
    simpa [Real.norm_eq_abs, abs_neg, abs_of_nonneg ht] using
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A (-t)
  have h1 : 1 ≤ Real.exp (‖A‖ * t) * ‖NormedSpace.exp (t • A)‖ :=
    hmul.trans (mul_le_mul_of_nonneg_right hneg (norm_nonneg _))
  calc Real.exp (-‖A‖ * t) = (Real.exp (‖A‖ * t))⁻¹ * 1 := by rw [neg_mul, Real.exp_neg, mul_one]
    _ ≤ (Real.exp (‖A‖ * t))⁻¹ * (Real.exp (‖A‖ * t) * ‖NormedSpace.exp (t • A)‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = ‖NormedSpace.exp (t • A)‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

private lemma exp_smul_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) (t : ℝ) (n : ℕ) :
    NormedSpace.exp (t • A) ^ n = NormedSpace.exp (((n : ℝ) * t) • A) := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih]
    have h := ContinuousLinearMap.exp_add_smul A (((n : ℝ) * t : ℝ) : ℂ) (t : ℂ)
    rw [← ContinuousLinearMap.mul_def, ← Complex.ofReal_add] at h
    simp only [Complex.coe_smul] at h
    rw [← h]; congr 1; push_cast; ring_nf

/-- **Lemma (`lem:appendix_growth_bound`)**: for `S_t = exp (t • A)` on a nontrivial complex
Banach space `X`, `ω₀ = inf_{t > 0} t⁻¹ log ‖S_t‖ = lim_{t → ∞} t⁻¹ log ‖S_t‖`, and Gelfand's
spectral radius identity `rad(S_t) = exp(t ω₀)` holds for all `t ≥ 0`. -/
theorem lem_appendix_growth_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (A : X →L[ℂ] X) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (A.restrictScalars ℝ)).growthBound =
      ((sInf ((fun t : ℝ ↦ Real.log ‖NormedSpace.exp (t • A)‖ / t) ''
        Set.Ioi 0) : ℝ) : EReal) ∧
    Filter.Tendsto (fun t : ℝ ↦ Real.log ‖NormedSpace.exp (t • A)‖ / t) Filter.atTop
      (𝓝 (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (A.restrictScalars ℝ)).growthBound.toReal) ∧
    ∀ t : ℝ, 0 ≤ t →
      spectralRadius ℂ (NormedSpace.exp (t • A)) =
        ENNReal.ofReal (Real.exp (t *
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
            (A.restrictScalars ℝ)).growthBound.toReal)) := by
  let S : ℝ → X →L[ℂ] X := fun t ↦ NormedSpace.exp (t • A)
  let S_R := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)
  let f : ℝ → ℝ := fun t ↦ Real.log ‖S t‖
  have hS_pos : ∀ t : ℝ, 0 ≤ t → 0 < ‖S t‖ := fun t ht ↦
    lt_of_lt_of_le (Real.exp_pos _) (exp_smul_lower_bound A ht)
  have hS_add : ∀ s t : ℝ, S (s + t) = S s * S t := fun s t ↦ by
    have h := ContinuousLinearMap.exp_add_smul A (s : ℂ) (t : ℂ)
    rw [← ContinuousLinearMap.mul_def, ← Complex.ofReal_add] at h
    simpa only [S, Complex.coe_smul] using h
  have hf_sub : Subadditive.PosRealSubadditive f := fun s t hs ht ↦ by
    have hle : ‖S (s + t)‖ ≤ ‖S s‖ * ‖S t‖ := by rw [hS_add s t]; exact norm_mul_le _ _
    calc Real.log ‖S (s + t)‖
        ≤ Real.log (‖S s‖ * ‖S t‖) := Real.log_le_log (hS_pos _ (by linarith)) hle
      _ = Real.log ‖S s‖ + Real.log ‖S t‖ :=
          Real.log_mul (hS_pos s hs.le).ne' (hS_pos t ht.le).ne'
  have hf_low : ∀ t : ℝ, 0 < t → (-‖A‖) * t ≤ f t := fun t ht ↦
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (exp_smul_lower_bound A ht.le))
  have hf_bdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Set.Icc a b) := fun a b ha _ ↦ by
    refine ⟨‖A‖ * b, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    have hup : ‖S t‖ ≤ Real.exp (‖A‖ * t) := by
      simpa [S, Real.norm_of_nonneg ht0] using
        TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A t
    calc Real.log ‖S t‖ ≤ Real.log (Real.exp (‖A‖ * t)) := Real.log_le_log (hS_pos t ht0) hup
      _ = ‖A‖ * t := Real.log_exp _
      _ ≤ ‖A‖ * b := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg A)
  have htend_v := lem_fekete_of_linear_lower hf_sub hf_low hf_bdd
  set v : ℝ := sInf ((fun t : ℝ ↦ f t / t) '' Set.Ioi 0)
  have hnorm_eq : ∀ t : ℝ, 0 ≤ t → ‖S_R.realOperator t‖ = ‖S t‖ := fun t ht ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg
      (A.restrictScalars ℝ) ht, ← norm_exp_smul_restrictScalars A t]
  have hSR_le_v : S_R.growthBound ≤ (v : EReal) := by
    have hle_all : ∀ x ∈ (fun t : ℝ ↦ f t / t) '' Set.Ioi 0, S_R.growthBound ≤ (x : EReal) := by
      rintro _ ⟨t, ht, rfl⟩
      have hbd := S_R.growthBound_le_log_norm_div ht
        (by rw [hnorm_eq t ht.le]; exact hS_pos t ht.le)
      rwa [hnorm_eq t ht.le] at hbd
    rcases eq_or_ne S_R.growthBound ⊥ with hbot | hne_bot
    · rw [hbot]; exact bot_le
    · have hg : (S_R.growthBound.toReal : EReal) = S_R.growthBound :=
        EReal.coe_toReal S_R.growthBound_lt_top.ne hne_bot
      rw [← hg, EReal.coe_le_coe_iff]
      exact le_csInf ⟨f 1 / 1, 1, one_pos, rfl⟩ fun x hx ↦
        EReal.coe_le_coe_iff.mp (hg ▸ hle_all x hx)
  have hv_le_SR : (v : EReal) ≤ S_R.growthBound := by
    rw [S_R.growthBound_def]
    refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hMpos : 0 < M := zero_lt_one.trans_le hb.one_le
    have hle_ev : ∀ᶠ t : ℝ in Filter.atTop, f t / t ≤ Real.log M / t + ω := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hbd := hb.bound t ht.le
      rw [hnorm_eq t ht.le] at hbd
      have hlog : Real.log ‖S t‖ ≤ Real.log M + ω * t := by
        calc Real.log ‖S t‖ ≤ Real.log (M * Real.exp (ω * t)) :=
              Real.log_le_log (hS_pos t ht.le) hbd
          _ = Real.log M + ω * t := by
              rw [Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      calc f t / t ≤ (Real.log M + ω * t) / t := div_le_div_of_nonneg_right hlog ht.le
        _ = Real.log M / t + ω := by field_simp [ht.ne']
    have hrhs : Filter.Tendsto (fun t : ℝ ↦ Real.log M / t + ω) Filter.atTop (𝓝 ω) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.log M / t + ω) Filter.atTop (𝓝 (0 + ω)) :=
        ((tendsto_const_nhds (x := Real.log M)).div_atTop Filter.tendsto_id).add
          (tendsto_const_nhds (x := ω))
      rwa [zero_add] at h0
    exact le_of_tendsto_of_tendsto htend_v hrhs hle_ev
  have hgrowth : S_R.growthBound = (v : EReal) := le_antisymm hSR_le_v hv_le_SR
  have htoReal : S_R.growthBound.toReal = v := by rw [hgrowth, EReal.toReal_coe]
  refine ⟨hgrowth, htoReal ▸ htend_v, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have htend1 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖S 0 ^ n‖ ^ (1 / n : ℝ)))
        Filter.atTop (𝓝 (ENNReal.ofReal 1)) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hS0 : S 0 = 1 := by simp [S, zero_smul, NormedSpace.exp_zero]
      rw [hS0, one_pow, norm_one, Real.one_rpow]
    have h := tendsto_nhds_unique
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (S 0)) htend1
    rw [h]; simp
  · have htend_seq : Filter.Tendsto (fun n : ℕ ↦ f ((n : ℝ) * t) / ((n : ℝ) * t))
        Filter.atTop (𝓝 v) :=
      htend_v.comp (Filter.Tendsto.atTop_mul_const htpos tendsto_natCast_atTop_atTop)
    have htend_exp : Filter.Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (t * (f ((n : ℝ) * t) / ((n : ℝ) * t)))))
        Filter.atTop (𝓝 (ENNReal.ofReal (Real.exp (t * v)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (htend_seq.const_mul t))
    have hcongr : ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (Real.exp (t * (f ((n : ℝ) * t) / ((n : ℝ) * t)))) =
          ENNReal.ofReal (‖S t ^ n‖ ^ (1 / n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpow : S t ^ n = S ((n : ℝ) * t) := exp_smul_pow A t n
      have harg : t * (f ((n : ℝ) * t) / ((n : ℝ) * t)) =
          Real.log ‖S t ^ n‖ * (1 / (n : ℝ)) := by
        rw [hpow]; simp only [f]; field_simp [htpos.ne', hn_pos.ne']
      rw [harg, Real.rpow_def_of_pos (hpow ▸ hS_pos _ (by positivity))]
    rw [htoReal]
    exact tendsto_nhds_unique (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (S t))
      (htend_exp.congr' hcongr)

end SemigroupPrelims

/-! ### 2. Lyapunov's theorem and exponential convergence onto projections -/

section ExponentialDecay

/-- **Lemma (`Lyapunov`)**: a `C₀`-semigroup `S` on a real Banach space satisfies `‖S t‖ → 0` as
`t → ∞` if and only if it is uniformly exponentially stable (`‖S t‖ ≤ M e^{-ε t}`). -/
theorem lyapunov_theorem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ M * Real.exp (-ε * (t : ℝ)) := by
  constructor
  · intro htend
    obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp
      (S.isUniformlyExponentiallyStable_iff_tendsto_norm_atTop_zero.mpr htend)
    exact ⟨ε, hε, M, zero_lt_one.trans_le hb.one_le, fun t ↦ by
      simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg⟩
  · rintro ⟨ε, hε, M, _, hbd⟩
    refine S.isUniformlyExponentiallyStable_iff_tendsto_norm_atTop_zero.mp
      (S.isUniformlyExponentiallyStable_iff.mpr ⟨ε, hε, max 1 M, ?_⟩)
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound
      (le_max_left 1 M) fun t ht ↦ ?_
    rw [← Real.coe_toNNReal t ht, S.realOperator_coe]
    exact (hbd t.toNNReal).trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.exp_nonneg _))

/-- **Lemma (`lem:exp_decay`)**: if `S = ofBounded A` converges in operator norm to `P` as
`t → ∞`, then `P` is a projection onto the fixed-point subspace `{x | ∀ t ≥ 0, S_t x = x}`,
`S_t ∘ P = P = P ∘ S_t`, and there exist `M ≥ 1` and `ε > 0` with `‖S_t - P‖ ≤ M e^{-ε t}`. -/
theorem lem_exp_decay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A P : X →L[ℝ] X)
    (htend : Filter.Tendsto (fun t : ℝ≥0 ↦
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A t) Filter.atTop (𝓝 P)) :
    P.comp P = P ∧
    (LinearMap.range P.toLinearMap : Set X) =
      {x : X | ∀ t : ℝ≥0,
        TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A t x = x} ∧
    (∀ t : ℝ≥0,
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A t).comp P = P ∧
      P.comp (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A t) = P) ∧
    ∃ M : ℝ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0,
      ‖TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A t - P‖ ≤
        M * Real.exp (-ε * (t : ℝ)) := by
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A
  have hcomm : ∀ s : ℝ≥0, (S s).comp P = P ∧ P.comp (S s) = P := fun s ↦ by
    have hshift : Filter.Tendsto (fun t : ℝ≥0 ↦ s + t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ le_add_of_nonneg_of_le bot_le ht⟩
    have hshift_r : Filter.Tendsto (fun t : ℝ≥0 ↦ t + s) Filter.atTop Filter.atTop := by
      simpa [add_comm] using hshift
    exact ⟨tendsto_nhds_unique
        (((ContinuousLinearMap.compL ℝ X X X (S s)).continuous.tendsto P).comp htend)
        ((htend.comp hshift).congr fun t ↦ (S.map_add s t : _)),
      tendsto_nhds_unique
        ((((ContinuousLinearMap.compL ℝ X X X).flip (S s)).continuous.tendsto P).comp htend)
        ((htend.comp hshift_r).congr fun t ↦ (S.map_add t s : _))⟩
  have hP_idem : P.comp P = P := tendsto_nhds_unique
    (((ContinuousLinearMap.compL ℝ X X X P).continuous.tendsto P).comp htend)
    (tendsto_const_nhds.congr fun t ↦ (hcomm t).2.symm)
  have hrange : (LinearMap.range P.toLinearMap : Set X) = {x : X | ∀ t : ℝ≥0, S t x = x} := by
    ext x; constructor
    · rintro ⟨y, rfl⟩ t; change (S t).comp P y = P y; rw [(hcomm t).1]
    · intro hx; exact ⟨x, tendsto_nhds_unique
        (((ContinuousLinearMap.apply ℝ X x).continuous.tendsto P).comp htend)
        (tendsto_const_nhds.congr fun t ↦ (hx t).symm)⟩
  let Y : Submodule ℝ X := LinearMap.ker P.toLinearMap
  have hYc : IsClosed (Y : Set X) := isClosed_eq P.continuous continuous_const
  have : CompleteSpace Y := hYc.completeSpace_coe
  let S_Y := S.restrict Y fun t y hy ↦ by
    change P.comp (S t) y = 0; rw [(hcomm t).2]; exact hy
  have hSY_le : ∀ t : ℝ≥0, ‖S_Y t‖ ≤ ‖S t - P‖ := fun t ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      change ‖((S_Y t y : Y) : X)‖ ≤ ‖S t - P‖ * ‖(y : X)‖
      rw [S.coe_restrict_apply]
      have hsub : S t (y : X) = (S t - P) (y : X) := by simp [show P (y : X) = 0 from y.2]
      exact hsub ▸ (S t - P).le_opNorm (y : X)
  have hSY_tend : Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S_Y t‖) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hSY_le (tendsto_iff_norm_sub_tendsto_zero.mp htend)
  obtain ⟨ε, hε, M₀, _, hSY_bd⟩ := (lyapunov_theorem S_Y).mp hSY_tend
  refine ⟨hP_idem, hrange, hcomm, max 1 (M₀ * ‖ContinuousLinearMap.id ℝ X - P‖),
    le_max_left _ _, ε, hε, fun t ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  have hmemY : (ContinuousLinearMap.id ℝ X - P) x ∈ Y := by
    change P (x - P x) = 0; rw [map_sub]; change P x - (P.comp P) x = 0; rw [hP_idem, sub_self]
  let y : Y := ⟨(ContinuousLinearMap.id ℝ X - P) x, hmemY⟩
  have hcomp_eq : (S t - P) x = ((S_Y t y : Y) : X) := by
    rw [S.coe_restrict_apply]; change S t x - P x = S t (x - P x)
    rw [map_sub, show S t (P x) = P x by change (S t).comp P x = P x; rw [(hcomm t).1]]
  calc ‖(S t - P) x‖ = ‖S_Y t y‖ := by rw [hcomp_eq]; rfl
    _ ≤ ‖S_Y t‖ * ‖y‖ := (S_Y t).le_opNorm y
    _ ≤ (M₀ * Real.exp (-ε * (t : ℝ))) * (‖ContinuousLinearMap.id ℝ X - P‖ * ‖x‖) :=
        mul_le_mul (hSY_bd t) ((ContinuousLinearMap.id ℝ X - P).le_opNorm x)
          (norm_nonneg y) (by positivity)
    _ = (M₀ * ‖ContinuousLinearMap.id ℝ X - P‖) * Real.exp (-ε * (t : ℝ)) * ‖x‖ := by ring
    _ ≤ max 1 (M₀ * ‖ContinuousLinearMap.id ℝ X - P‖) * Real.exp (-ε * (t : ℝ)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg x)

end ExponentialDecay

/-! ### 3. Pre-composition semigroup, dynamical fixed points, and `thm:exponential_steady_state` -/

section DynamicalFixedPoint

/-- Pre-composition semigroup `T'_t(ξ) = ξ ∘ exp(t L)` on `StrongDual ℂ A`. -/
def precompSemigroup {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (L : A →L[ℂ] A) (t : ℝ) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  ContinuousLinearMap.precomp ℂ (NormedSpace.exp ((t : ℂ) • L))

lemma precompSemigroup_def {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (L : A →L[ℂ] A) (t : ℝ) :
    precompSemigroup L t =
      ContinuousLinearMap.precomp ℂ (NormedSpace.exp ((t : ℂ) • L)) := (rfl)

@[simp]
lemma precompSemigroup_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (L : A →L[ℂ] A) (t : ℝ) (ξ : StrongDual ℂ A) (a : A) :
    precompSemigroup L t ξ a = ξ (NormedSpace.exp ((t : ℂ) • L) a) := (rfl)

lemma precompSemigroup_eq_exp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (L : A →L[ℂ] A) (t : ℝ) :
    precompSemigroup L t =
      NormedSpace.exp (t • (ContinuousLinearMap.precomp ℂ L :
        StrongDual ℂ A →L[ℂ] StrongDual ℂ A)) := by
  let P_op : StrongDual ℂ A →L[ℂ] StrongDual ℂ A := ContinuousLinearMap.precomp ℂ L
  let Φ : (A →L[ℂ] A) →L[ℂ] (StrongDual ℂ A →L[ℂ] StrongDual ℂ A) :=
    (ContinuousLinearMap.precompLinearIsometry (𝕜 := ℂ) (E := A) (F := A)).toContinuousLinearMap
  have hΦ_apply : ∀ T : A →L[ℂ] A,
      Φ T = (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ A →L[ℂ] StrongDual ℂ A) :=
    fun T ↦ by simp [Φ]
  have hpow (k : ℕ) :
      (ContinuousLinearMap.precomp ℂ (((t : ℂ) • L) ^ k) :
        StrongDual ℂ A →L[ℂ] StrongDual ℂ A) = (t • P_op) ^ k := by
    induction k with
    | zero =>
      change (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.id ℂ A) :
        StrongDual ℂ A →L[ℂ] StrongDual ℂ A) = 1
      rw [ContinuousLinearMap.precomp_id]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ]
      change (ContinuousLinearMap.precomp ℂ (((t : ℂ) • L).comp (((t : ℂ) • L) ^ k)) :
        StrongDual ℂ A →L[ℂ] StrongDual ℂ A) = (t • P_op) ^ k * (t • P_op)
      rw [ContinuousLinearMap.precomp_comp, ih]
      ext ξ a
      simp [P_op, Complex.real_smul]
  have hsm : ∀ (r : ℝ) (T : A →L[ℂ] A), Φ (r • T) = r • Φ T :=
    fun r T ↦ by ext ξ a; simp [hΦ_apply, Complex.real_smul]
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) • L)).map
    Φ Φ.continuous
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P_op)).congr_fun
    fun k ↦ by rw [← hpow k, ← hΦ_apply, ← hsm]
  rw [precompSemigroup_def, ← hΦ_apply]
  exact hsumL.unique hsumR

lemma precompSemigroup_restrictScalars_eq_ofBounded {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (L : A →L[ℂ] A) {t : ℝ} (ht : 0 ≤ t) :
    (precompSemigroup L t).restrictScalars ℝ =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((ContinuousLinearMap.precomp ℂ L :
          StrongDual ℂ A →L[ℂ] StrongDual ℂ A).restrictScalars ℝ) t.toNNReal := by
  rw [precompSemigroup_eq_exp, exp_restrictScalars,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply, Real.coe_toNNReal t ht]; rfl

/-- A state `π ∈ TauCeti.stateSpace A` is a **dynamical fixed point** of `(T_t | t ≥ 0)` if
`π ∘ T_t = π` for all `t ≥ 0` and there exists `g : [0, ∞) → [0, ∞)` with `g(t) → 0` as `t → ∞`
such that `‖(ψ - π) (T_t a)‖ ≤ ‖a‖ * g(t)` for all states `ψ` and `a : A` (`(1204)-(1207)`). -/
def IsDynamicalFixedPoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (T : ℝ → A →L[ℂ] A) (π : WeakDual ℂ A) : Prop :=
  π ∈ TauCeti.stateSpace A ∧
    (∀ t : ℝ, 0 ≤ t → ∀ a : A, π (T t a) = π a) ∧
    ∃ g : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ g t) ∧ Filter.Tendsto g Filter.atTop (𝓝 0) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ ψ ∈ TauCeti.stateSpace A, ∀ a : A,
        ‖ψ (T t a) - π (T t a)‖ ≤ ‖a‖ * g t

lemma isDynamicalFixedPoint_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (T : ℝ → A →L[ℂ] A) (π : WeakDual ℂ A) :
    IsDynamicalFixedPoint T π =
      (π ∈ TauCeti.stateSpace A ∧ (∀ t : ℝ, 0 ≤ t → ∀ a : A, π (T t a) = π a) ∧
        ∃ g : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ g t) ∧ Filter.Tendsto g Filter.atTop (𝓝 0) ∧
          ∀ (t : ℝ), 0 ≤ t → ∀ ψ ∈ TauCeti.stateSpace A, ∀ a : A,
            ‖ψ (T t a) - π (T t a)‖ ≤ ‖a‖ * g t) := (rfl)

@[simp]
lemma isDynamicalFixedPoint_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (T : ℝ → A →L[ℂ] A) (π : WeakDual ℂ A) :
    IsDynamicalFixedPoint T π ↔
      π ∈ TauCeti.stateSpace A ∧ (∀ t : ℝ, 0 ≤ t → ∀ a : A, π (T t a) = π a) ∧
        ∃ g : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ g t) ∧ Filter.Tendsto g Filter.atTop (𝓝 0) ∧
          ∀ (t : ℝ), 0 ≤ t → ∀ ψ ∈ TauCeti.stateSpace A, ∀ a : A,
            ‖ψ (T t a) - π (T t a)‖ ≤ ‖a‖ * g t := Iff.rfl

private def starDualCLM {A : Type*} [CStarAlgebra A] (ξ : StrongDual ℂ A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ star (ξ (star a))
      map_add' := fun _ _ ↦ by simp only [star_add, map_add]
      map_smul' := fun c a ↦ by
        simp only [star_smul, map_smul, smul_eq_mul, star_mul, star_star, RingHom.id_apply]
        rw [mul_comm] }
    ‖ξ‖ fun a ↦ by
      change ‖star (ξ (star a))‖ ≤ ‖ξ‖ * ‖a‖; simpa [norm_star] using ξ.le_opNorm (star a)

private lemma norm_starDualCLM_le {A : Type*} [CStarAlgebra A] (ξ : StrongDual ℂ A) :
    ‖starDualCLM ξ‖ ≤ ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ) _

private lemma jordan_decomposition_dual {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ξ : StrongDual ℂ A) :
    ∃ ω₁ ω₂ ω₃ ω₄ : A →ₚ[ℂ] ℂ,
      (∀ a : A, ξ a = (ω₁ a - ω₂ a) + Complex.I * (ω₃ a - ω₄ a)) ∧
      ‖(PositiveContinuousLinearMap.ofClass ω₁ : A →L[ℂ] ℂ)‖ +
        ‖(PositiveContinuousLinearMap.ofClass ω₂ : A →L[ℂ] ℂ)‖ +
        ‖(PositiveContinuousLinearMap.ofClass ω₃ : A →L[ℂ] ℂ)‖ +
        ‖(PositiveContinuousLinearMap.ofClass ω₄ : A →L[ℂ] ℂ)‖ ≤ 2 * ‖ξ‖ := by
  let rePart : StrongDual ℂ A := (2⁻¹ : ℂ) • (ξ + starDualCLM ξ)
  let imPart : StrongDual ℂ A := ((-Complex.I) * 2⁻¹ : ℂ) • (ξ - starDualCLM ξ)
  have hre_herm (a : A) : rePart (star a) = star (rePart a) := by
    change (2⁻¹ : ℂ) * (ξ (star a) + star (ξ (star (star a)))) =
      star ((2⁻¹ : ℂ) * (ξ a + star (ξ (star a))))
    simp only [star_star, Complex.star_def, map_add, map_mul, map_inv₀, map_ofNat,
      starRingEnd_self_apply]; ring
  have him_herm (a : A) : imPart (star a) = star (imPart a) := by
    change ((-Complex.I) * 2⁻¹ : ℂ) * (ξ (star a) - star (ξ (star (star a)))) =
      star (((-Complex.I) * 2⁻¹ : ℂ) * (ξ a - star (ξ (star a))))
    simp only [star_star, Complex.star_def, map_sub, map_mul, map_neg, Complex.conj_I,
      map_inv₀, map_ofNat, starRingEnd_self_apply]; ring
  have hre_norm : ‖rePart‖ ≤ ‖ξ‖ := by
    calc ‖rePart‖ = ‖(2⁻¹ : ℂ)‖ * ‖ξ + starDualCLM ξ‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖ξ‖ + ‖ξ‖) := by
          rw [(by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add le_rfl (norm_starDualCLM_le ξ))) (by positivity)
      _ = ‖ξ‖ := by ring
  have him_norm : ‖imPart‖ ≤ ‖ξ‖ := by
    calc ‖imPart‖ = ‖((-Complex.I) * 2⁻¹ : ℂ)‖ * ‖ξ - starDualCLM ξ‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖ξ‖ + ‖ξ‖) := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
            (by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_starDualCLM_le ξ))) (by positivity)
      _ = ‖ξ‖ := by ring
  obtain ⟨ω₁, ω₂, hre_eq, hre_bd⟩ :=
    CStarAlgebra.exists_positiveLinearMap_sub_of_isHermitian rePart hre_herm
  obtain ⟨ω₃, ω₄, him_eq, him_bd⟩ :=
    CStarAlgebra.exists_positiveLinearMap_sub_of_isHermitian imPart him_herm
  refine ⟨ω₁, ω₂, ω₃, ω₄, fun a ↦ ?_, by linarith⟩
  have h1 : rePart a + Complex.I * imPart a = ξ a := by
    change (2⁻¹ : ℂ) * (ξ a + star (ξ (star a))) +
      Complex.I * (((-Complex.I) * 2⁻¹ : ℂ) * (ξ a - star (ξ (star a)))) = ξ a
    calc _ = (2⁻¹ : ℂ) * (ξ a + star (ξ (star a))) -
          (Complex.I ^ 2) * 2⁻¹ * (ξ a - star (ξ (star a))) := by ring
      _ = ξ a := by rw [Complex.I_sq]; ring
  rw [← h1, hre_eq a, him_eq a]

private lemma precomp_posFunctional_sub_proj_norm_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {T : A →L[ℂ] A} {π : WeakDual ℂ A} {g_val : ℝ} (hg0 : 0 ≤ g_val)
    (hbd : ∀ ψ ∈ TauCeti.stateSpace A, ∀ a : A, ‖ψ (T a) - π (T a)‖ ≤ ‖a‖ * g_val)
    (ω : A →ₚ[ℂ] ℂ) :
    let φ : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
    ‖φ.comp T - φ 1 • (WeakDual.toStrongDual π).comp T‖ ≤ ‖φ‖ * g_val := by
  intro φ
  have hφ_one : (‖φ‖ : ℂ) = φ 1 := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one _
  rcases eq_or_lt_of_le (norm_nonneg φ) with h0 | hpos
  · simp [norm_eq_zero.mp h0.symm]
  · let ψ_clm : A →L[ℂ] ℂ := (‖φ‖⁻¹ : ℂ) • φ
    have hψ_norm : ‖ψ_clm‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hψ_one : ψ_clm 1 = 1 := by
      change (‖φ‖⁻¹ : ℂ) * φ 1 = 1
      rw [← hφ_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one]
    have hψ_mem : StrongDual.toWeakDual ψ_clm ∈ TauCeti.stateSpace A :=
      TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr
        ⟨by simpa using hψ_norm, by simpa using hψ_one⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) hg0) fun a ↦ ?_
    have hrew : (φ.comp T - φ 1 • (WeakDual.toStrongDual π).comp T) a =
        (‖φ‖ : ℂ) * ((StrongDual.toWeakDual ψ_clm) (T a) - π (T a)) := by
      change φ (T a) - φ 1 * π (T a) = (‖φ‖ : ℂ) * (((‖φ‖⁻¹ : ℂ) * φ (T a)) - π (T a))
      have hne : (‖φ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [← hφ_one]; field_simp [hne]
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ)]
    exact (mul_le_mul_of_nonneg_left (hbd _ hψ_mem a) (norm_nonneg φ)).trans_eq (by ring)

/-- Every rank-one continuous linear map `P` that is the norm limit of `precompSemigroup L t`
(for a unital positive semigroup `exp(t L)`) has the exact form `P(ξ) = ξ(1) • π` for an
invariant state `π`. -/
lemma rankOneProj_eq_apply_one_smul_of_tendsto_precompSemigroup {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {L : A →L[ℂ] A}
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : A, 0 ≤ a → 0 ≤ NormedSpace.exp ((t : ℂ) • L) a)
    {P : StrongDual ℂ A →L[ℂ] StrongDual ℂ A}
    (hP_rank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (htend : Filter.Tendsto (fun t : ℝ≥0 ↦ precompSemigroup L (t : ℝ)) Filter.atTop (𝓝 P)) :
    ∃ π : WeakDual ℂ A,
      π ∈ TauCeti.stateSpace A ∧
      (∀ t : ℝ, 0 ≤ t → ∀ a : A, π (NormedSpace.exp ((t : ℂ) • L) a) = π a) ∧
      (∀ ξ : StrongDual ℂ A, P ξ = ξ 1 • WeakDual.toStrongDual π) := by
  have : Module.Finite ℂ (LinearMap.range P.toLinearMap) :=
    Module.finite_of_finrank_pos (by rw [hP_rank]; exact zero_lt_one)
  have hnt_range : Nontrivial (LinearMap.range P.toLinearMap) :=
    Module.finrank_pos_iff.mp (by rw [hP_rank]; exact zero_lt_one)
  have hnt_A : Nontrivial A := by
    obtain ⟨⟨v, _⟩, ⟨w, _⟩, hvw⟩ := hnt_range
    by_contra hsub
    have := not_nontrivial_iff_subsingleton.mp hsub
    exact hvw (Subtype.ext (ContinuousLinearMap.ext fun a ↦ by simp [Subsingleton.elim a 0]))
  obtain ⟨ψ₀, hψ₀⟩ := TauCeti.stateSpace_nonempty (A := A)
  have hpre_state : ∀ ψ ∈ TauCeti.stateSpace A, ∀ t : ℝ≥0,
      StrongDual.toWeakDual (precompSemigroup L (t : ℝ) (WeakDual.toStrongDual ψ)) ∈
        TauCeti.stateSpace A := fun ψ hψ t ↦ by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · simpa using TauCeti.map_nonneg_of_mem_stateSpace hψ (hpos (t : ℝ) t.coe_nonneg a ha)
    · change ψ (NormedSpace.exp (((t : ℝ) : ℂ) • L) 1) = 1
      rw [h1 (t : ℝ) t.coe_nonneg]; exact TauCeti.map_one_of_mem_stateSpace hψ
  let π : WeakDual ℂ A := StrongDual.toWeakDual (P (WeakDual.toStrongDual ψ₀))
  have hπ_mem : π ∈ TauCeti.stateSpace A :=
    (TauCeti.isClosed_preimage_toWeakDual_stateSpace (A := A)).mem_of_tendsto
      (((ContinuousLinearMap.apply ℂ (StrongDual ℂ A)
        (WeakDual.toStrongDual ψ₀)).continuous.tendsto P).comp htend)
      (Filter.Eventually.of_forall fun t ↦ hpre_state ψ₀ hψ₀ t)
  have hπ_ne : WeakDual.toStrongDual π ≠ 0 := fun h0 ↦ by
    have h0' : π 1 = 0 := by rw [← WeakDual.toStrongDual_apply, h0, zero_apply]
    exact zero_ne_one (h0' ▸ TauCeti.map_one_of_mem_stateSpace hπ_mem)
  have hspan_range : LinearMap.range P.toLinearMap =
      Submodule.span ℂ {WeakDual.toStrongDual π} := by
    have hle : Submodule.span ℂ {WeakDual.toStrongDual π} ≤ LinearMap.range P.toLinearMap :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨WeakDual.toStrongDual ψ₀, rfl⟩)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hπ_ne, hP_rank])).symm
  have hP_eval_one : ∀ ξ : StrongDual ℂ A, P ξ 1 = ξ 1 := fun ξ ↦ by
    have hev1 : Filter.Tendsto (fun t : ℝ≥0 ↦ precompSemigroup L (t : ℝ) ξ 1)
        Filter.atTop (𝓝 (P ξ 1)) :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : A) : StrongDual ℂ A →L[ℂ] ℂ).continuous.tendsto
        (P ξ)).comp (((ContinuousLinearMap.apply ℂ (StrongDual ℂ A) ξ).continuous.tendsto P).comp
        htend)
    have hconst : Filter.Tendsto (fun t : ℝ≥0 ↦ precompSemigroup L (t : ℝ) ξ 1)
        Filter.atTop (𝓝 (ξ 1)) :=
      tendsto_const_nhds.congr fun t ↦ by
        simp only [precompSemigroup_apply]; rw [h1 (t : ℝ) t.coe_nonneg]
    exact tendsto_nhds_unique hev1 hconst
  have hP_formula : ∀ ξ : StrongDual ℂ A, P ξ = ξ 1 • WeakDual.toStrongDual π := fun ξ ↦ by
    have hmem : P ξ ∈ Submodule.span ℂ {WeakDual.toStrongDual π} := by
      rw [← hspan_range]; exact ⟨ξ, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h_at_one := congrArg (fun η : StrongDual ℂ A ↦ η 1) hc
    change c * π 1 = P ξ 1 at h_at_one
    rw [TauCeti.map_one_of_mem_stateSpace hπ_mem, mul_one, hP_eval_one ξ] at h_at_one
    rw [← hc, h_at_one]
  have hP_inv : ∀ t : ℝ, 0 ≤ t → ∀ a : A, π (NormedSpace.exp ((t : ℂ) • L) a) = π a := by
    intro t ht a
    have hcomm : (precompSemigroup L t).comp P = P := by
      have hshift : Filter.Tendsto (fun s : ℝ≥0 ↦ t.toNNReal + s) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ le_add_of_nonneg_of_le bot_le hs⟩
      have hS_add : ∀ s : ℝ≥0, precompSemigroup L (t.toNNReal + s : ℝ≥0) =
            (precompSemigroup L t).comp (precompSemigroup L (s : ℝ)) := fun s ↦ by
        ext ξ x
        have hadd := ContinuousLinearMap.exp_add_smul L (((s : ℝ) : ℂ)) (t : ℂ)
        simp only [precompSemigroup_apply, ContinuousLinearMap.comp_apply, NNReal.coe_add,
          Real.coe_toNNReal t ht]
        rw [add_comm t (s : ℝ), Complex.ofReal_add, hadd, ContinuousLinearMap.comp_apply]
      exact tendsto_nhds_unique
        (((ContinuousLinearMap.compL ℂ _ _ _ (precompSemigroup L t)).continuous.tendsto P).comp
          htend)
        ((htend.comp hshift).congr fun s ↦ hS_add s)
    have heq := DFunLike.congr_fun (DFunLike.congr_fun hcomm (WeakDual.toStrongDual ψ₀)) a
    have hpi_eq : WeakDual.toStrongDual π = P (WeakDual.toStrongDual ψ₀) := by ext; rfl
    simpa only [ContinuousLinearMap.comp_apply, ← hpi_eq, precompSemigroup_apply,
      WeakDual.toStrongDual_apply] using heq
  exact ⟨π, hπ_mem, hP_inv, hP_formula⟩

/-- **Theorem (`thm:exponential_steady_state`)**: a unital positive semigroup
`T_t = exp(t L)` on a unital C*-algebra `A` admits a dynamical fixed point `π` if and only if
the pre-composition semigroup `T'_t` converges exponentially in operator norm to a rank-one
projection `P` (`(1) ↔ (2)`). -/
theorem thm_exponential_steady_state {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (L : A →L[ℂ] A)
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : A, 0 ≤ a → 0 ≤ NormedSpace.exp ((t : ℂ) • L) a) :
    (∃ π : WeakDual ℂ A,
      IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π) ↔
    ∃ (c γ : ℝ) (P : StrongDual ℂ A →L[ℂ] StrongDual ℂ A),
      0 < c ∧ 0 < γ ∧ P.comp P = P ∧
        Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → ‖precompSemigroup L t - P‖ ≤ c * Real.exp (-γ * t) := by
  constructor
  · rintro ⟨π, hπ, hπ_inv, g, hg0, hgtend, hbd⟩
    have : Nontrivial A := ⟨⟨1, 0, fun h10 ↦
      zero_ne_one (α := ℂ) (by simpa [h10] using TauCeti.map_one_of_mem_stateSpace hπ)⟩⟩
    let P : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
      LinearMap.mkContinuous
        { toFun := fun ξ ↦ ξ 1 • WeakDual.toStrongDual π
          map_add' := fun _ _ ↦ by simp [add_smul]
          map_smul' := fun c _ ↦ by simp [smul_smul] }
        1 fun ξ ↦ by
          change ‖ξ 1 • WeakDual.toStrongDual π‖ ≤ 1 * ‖ξ‖
          rw [norm_smul, TauCeti.norm_toStrongDual_of_mem_stateSpace hπ, mul_one, one_mul]
          simpa [norm_one] using ξ.le_opNorm (1 : A)
    have hP_apply : ∀ ξ : StrongDual ℂ A, P ξ = ξ 1 • WeakDual.toStrongDual π := fun _ ↦ rfl
    have hP_idem : P.comp P = P := by
      ext ξ a; simp [hP_apply, TauCeti.map_one_of_mem_stateSpace hπ]
    have hπ_ne : WeakDual.toStrongDual π ≠ 0 := fun h0 ↦ by
      have h0' : π 1 = 0 := by rw [← WeakDual.toStrongDual_apply, h0, zero_apply]
      exact zero_ne_one (h0' ▸ TauCeti.map_one_of_mem_stateSpace hπ)
    have hP_range : LinearMap.range P.toLinearMap =
        Submodule.span ℂ {WeakDual.toStrongDual π} := by
      ext η; constructor
      · rintro ⟨ξ, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨ξ 1, rfl⟩
      · intro hmem; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨c • WeakDual.toStrongDual π, by
          simp [hP_apply, TauCeti.map_one_of_mem_stateSpace hπ]⟩
    have hP_rank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 := by
      rw [hP_range, finrank_span_singleton hπ_ne]
    have hnorm_bd : ∀ t : ℝ, 0 ≤ t → ‖precompSemigroup L t - P‖ ≤ 2 * g t := fun t ht ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (hg0 t ht))
        fun ξ ↦ ?_
      obtain ⟨ω₁, ω₂, ω₃, ω₄, hdecomp, hnorm_sum⟩ := jordan_decomposition_dual ξ
      let φ₁ : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω₁
      let φ₂ : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω₂
      let φ₃ : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω₃
      let φ₄ : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω₄
      let D := precompSemigroup L t - P
      have hξ_eq : ξ = φ₁ - φ₂ + Complex.I • (φ₃ - φ₄) :=
        ContinuousLinearMap.ext fun a ↦ by simpa [φ₁, φ₂, φ₃, φ₄] using hdecomp a
      have hD_apply (φ : A →L[ℂ] ℂ) :
          D φ = φ.comp (NormedSpace.exp ((t : ℂ) • L)) -
            φ 1 • (WeakDual.toStrongDual π).comp (NormedSpace.exp ((t : ℂ) • L)) := by
        ext a; change φ (NormedSpace.exp ((t : ℂ) • L) a) - φ 1 * π a =
          φ (NormedSpace.exp ((t : ℂ) • L) a) - φ 1 * π (NormedSpace.exp ((t : ℂ) • L) a)
        rw [hπ_inv t ht a]
      have hpos_est (ω : A →ₚ[ℂ] ℂ) :
          ‖D (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)‖ ≤
            ‖(PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)‖ * g t := by
        rw [hD_apply]; exact precomp_posFunctional_sub_proj_norm_le (hg0 t ht) (hbd t ht) ω
      calc ‖D ξ‖ = ‖D φ₁ - D φ₂ + Complex.I • (D φ₃ - D φ₄)‖ := by
            rw [hξ_eq, map_add, map_sub, map_smul, map_sub]
        _ ≤ (‖D φ₁‖ + ‖D φ₂‖) + ‖Complex.I‖ * (‖D φ₃‖ + ‖D φ₄‖) := by
            refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ = ‖D φ₁‖ + ‖D φ₂‖ + ‖D φ₃‖ + ‖D φ₄‖ := by simp [Complex.norm_I]; ring
        _ ≤ (‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖) * g t := by
            linarith [hpos_est ω₁, hpos_est ω₂, hpos_est ω₃, hpos_est ω₄]
        _ ≤ (2 * g t) * ‖ξ‖ := by
            have := mul_le_mul_of_nonneg_right hnorm_sum (hg0 t ht); linarith
    have hnn_tend : Filter.Tendsto (fun t : ℝ≥0 ↦ precompSemigroup L (t : ℝ))
        Filter.atTop (𝓝 P) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ hnorm_bd (t : ℝ) t.coe_nonneg) ?_)
      simpa using (hgtend.comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id)).const_mul 2
    have hnn_tend_R : Filter.Tendsto
        (fun t : ℝ≥0 ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
          ((ContinuousLinearMap.precomp ℂ L :
            StrongDual ℂ A →L[ℂ] StrongDual ℂ A).restrictScalars ℝ) t)
        Filter.atTop (𝓝 (P.restrictScalars ℝ)) :=
      (((restrictScalarsCLM (StrongDual ℂ A)).continuous.tendsto P).comp hnn_tend).congr
        fun t ↦ by
          change (precompSemigroup L (t : ℝ)).restrictScalars ℝ = _
          rw [precompSemigroup_restrictScalars_eq_ofBounded L t.coe_nonneg, Real.toNNReal_coe]
    obtain ⟨_, _, _, M, hM, ε, hε, hdecay⟩ :=
      lem_exp_decay
        ((ContinuousLinearMap.precomp ℂ L :
          StrongDual ℂ A →L[ℂ] StrongDual ℂ A).restrictScalars ℝ)
        (P.restrictScalars ℝ) hnn_tend_R
    refine ⟨M, ε, P, by linarith, hε, hP_idem, hP_rank, fun t ht ↦ ?_⟩
    have hbd_t := hdecay t.toNNReal
    rw [← precompSemigroup_restrictScalars_eq_ofBounded L ht, Real.coe_toNNReal t ht] at hbd_t
    rwa [show (precompSemigroup L t).restrictScalars ℝ - P.restrictScalars ℝ =
      (precompSemigroup L t - P).restrictScalars ℝ from rfl,
      ContinuousLinearMap.norm_restrictScalars] at hbd_t
  · rintro ⟨c, γ, P, hc, hγ, hP_idem, hP_rank, hbd⟩
    have hexpR : Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (-γ * t)) Filter.atTop (𝓝 0) := by
      have he : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) Filter.atTop (𝓝 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop hγ)).congr fun t ↦ by simp [neg_mul]
      simpa using he.const_mul c
    have htend : Filter.Tendsto (fun t : ℝ≥0 ↦ precompSemigroup L (t : ℝ))
        Filter.atTop (𝓝 P) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ hbd (t : ℝ) t.coe_nonneg)
        (hexpR.comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id)))
    obtain ⟨π, hπ_mem, hπ_inv, hP_formula⟩ :=
      rankOneProj_eq_apply_one_smul_of_tendsto_precompSemigroup h1 hpos hP_rank htend
    refine ⟨π, hπ_mem, hπ_inv, fun t ↦ c * Real.exp (-γ * t),
      fun _ _ ↦ mul_nonneg hc.le (Real.exp_pos _).le, hexpR, fun t ht ψ hψ a ↦ ?_⟩
    have hPψ : P (WeakDual.toStrongDual ψ) = WeakDual.toStrongDual π := by
      rw [hP_formula, WeakDual.toStrongDual_apply, TauCeti.map_one_of_mem_stateSpace hψ, one_smul]
    have hdiff : ψ (NormedSpace.exp ((t : ℂ) • L) a) -
        π (NormedSpace.exp ((t : ℂ) • L) a) =
        (precompSemigroup L t - P) (WeakDual.toStrongDual ψ) a := by
      rw [hπ_inv t ht a]; simp [hPψ]
    rw [hdiff]
    calc ‖(precompSemigroup L t - P) (WeakDual.toStrongDual ψ) a‖
        ≤ ‖(precompSemigroup L t - P) (WeakDual.toStrongDual ψ)‖ * ‖a‖ :=
          ContinuousLinearMap.le_opNorm _ a
      _ ≤ (‖precompSemigroup L t - P‖ * ‖WeakDual.toStrongDual ψ‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg a)
      _ = ‖precompSemigroup L t - P‖ * ‖a‖ := by
          rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hψ, mul_one]
      _ ≤ ‖a‖ * (c * Real.exp (-γ * t)) :=
          (mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg a)).trans_eq (mul_comm _ _)

end DynamicalFixedPoint

end Papers.arxiv_2404_17577

end

end
