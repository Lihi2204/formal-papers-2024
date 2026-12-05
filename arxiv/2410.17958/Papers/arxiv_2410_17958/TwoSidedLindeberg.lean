module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.TwoSidedDist

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2410_17958.TwoSidedMoments

/-!
# Section 6 (Part 3c): Bad-Basis Bound (`lem:badunlikely`), Lindeberg Step, and Anti-Concentration

This module proves the indistinguishability machinery of Section 6.2.3
(`sections/two-sided-nonadaptive.tex:252-425`) of `arXiv:2410.17958`:

* **Lemma 38 (`lem:badunlikely`, `two-sided-nonadaptive.tex:280-300`)**:
  `twoSidedBad`, `measurableSet_twoSidedBad`, and `lem_badunlikely`.
* **Query clipping reduction (`two-sided-nonadaptive.tex:257-263`)**:
  `clipAlg`, `clipAlg_norm_le`, `clipAlg_clipBall_true`, and `clipAlg_evalSet_twoSidedSet`.
* **Lindeberg moment-matching replacement (`two-sided-nonadaptive.tex:307-413`)**:
  `twoSidedScoreVec` and `twoSided_lindeberg_bound`.
* **Coordinatewise anti-concentration (`two-sided-nonadaptive.tex:415-423`)**:
  `twoSided_coord_band_prob_le`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Bad Event `twoSidedBad` and Lemma 38 (`lem:badunlikely`) -/

/-- Bad orthogonal-basis event (`two-sided-nonadaptive.tex:280`): some query $x_t$ and basis index
$j \in [n]$ satisfy $\langle \boldsymbol{a}^{(j)}, x_t \rangle^2 \ge \frac{10 \ln n}{n}$. -/
@[expose]
noncomputable def twoSidedBad {n q : ℕ} (X_mat : Fin q → Euc n) : Set (OrthogonalGroup n) :=
  {U | ∃ (t : Fin q) (j : Fin n),
    (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2}

theorem measurableSet_twoSidedBad {n q : ℕ} (X_mat : Fin q → Euc n) :
    MeasurableSet (twoSidedBad X_mat) := by
  have heq : twoSidedBad X_mat = ⋃ (t : Fin q) (j : Fin n),
      {U : OrthogonalGroup n |
        (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2} := by
    ext U; simp [twoSidedBad]
  rw [heq]
  refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun j ↦ ?_
  have hc : Continuous fun U : OrthogonalGroup n ↦ ⟪twoSidedVec U j, X_mat t⟫ ^ 2 := by
    have ha : Continuous fun U : OrthogonalGroup n ↦ twoSidedVec U j :=
      (((continuous_orthAct_uncurry n).comp
        (continuous_id.prodMk continuous_const)).const_smul (1 / √(n : ℝ)))
    exact ((@continuous_inner ℝ (Euc n) _ _ _).comp (ha.prodMk continuous_const)).pow 2
  exact measurableSet_le measurable_const hc.measurable

/-- **Lemma 38 (`lem:badunlikely`, `two-sided-nonadaptive.tex:284-300`)**:
when $n \ge 2$, $\sqrt{n} \ge 19 C$, and every query satisfies $\|x_t\| \le \sqrt{n} + C$,
the bad event `twoSidedBad X_mat` has Haar measure at most $2 q n^{-7/2}$ ($= o(1)$ for
$q \le n^{1/4}$). -/
theorem lem_badunlikely {n q : ℕ} (hn : 2 ≤ n) {C : ℝ} (hnC : 19 * C ≤ √(n : ℝ))
    {X_mat : Fin q → Euc n} (hX : ∀ t : Fin q, ‖X_mat t‖ ≤ √(n : ℝ) + C) :
    (haarOrthogonal n).real (twoSidedBad X_mat) ≤ 2 * (q : ℝ) * (n : ℝ) ^ (-7 / 2 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  set ε : ℝ := 3 * √(Real.log (n : ℝ) / (n : ℝ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hpair : ∀ (t : Fin q) (j : Fin n),
      (haarOrthogonal n).real
        {U : OrthogonalGroup n |
          (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2} ≤
        2 * (n : ℝ) ^ (-9 / 2 : ℝ) := fun t j ↦ by
    rcases eq_or_ne (X_mat t) 0 with h0 | hne
    · have hemp : {U : OrthogonalGroup n |
          (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2} = ∅ := by
        ext U
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, h0, inner_zero_right, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, not_le]
        exact div_pos (mul_pos (by norm_num) hln_pos) hn_pos
      rw [hemp, measureReal_empty]
      positivity
    · have hnx_pos : 0 < ‖X_mat t‖ := norm_pos_iff.2 hne
      let v_unit : Euc n := ‖X_mat t‖⁻¹ • X_mat t
      have hv_norm : ‖v_unit‖ = 1 := by simp [v_unit, norm_smul, hnx_pos.ne']
      let ej : sphere (0 : Euc n) 1 := ⟨EuclideanSpace.single j (1 : ℝ), by simp⟩
      have hsub : {U : OrthogonalGroup n |
            (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2} ⊆
          (fun U : OrthogonalGroup n ↦
            (⟨orthAct U (ej : Euc n), by
              rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
                norm_eq_of_mem_sphere ej]⟩ : sphere (0 : Euc n) 1)) ⁻¹'
          {u : sphere (0 : Euc n) 1 | ε ≤ |⟪v_unit, (u : Euc n)⟫|} := fun U hU ↦ by
        change (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2 at hU
        rw [twoSidedVec_eq_smul, real_inner_smul_left, mul_pow, div_pow, one_pow,
          Real.sq_sqrt hn_pos.le, one_div_mul_eq_div, div_le_div_iff_of_pos_right hn_pos] at hU
        have habs_ge : √(10 * Real.log (n : ℝ)) ≤ |⟪twoSidedUnitVec U j, X_mat t⟫| := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hU
        have hnx_ub : ‖X_mat t‖ ≤ (20 / 19 : ℝ) * √(n : ℝ) :=
          (hX t).trans (by linarith)
        have hε_mul : ε * ‖X_mat t‖ ≤ √(10 * Real.log (n : ℝ)) := by
          calc ε * ‖X_mat t‖
              ≤ (3 * √(Real.log (n : ℝ) / (n : ℝ))) * ((20 / 19 : ℝ) * √(n : ℝ)) :=
                mul_le_mul_of_nonneg_left hnx_ub hε_pos.le
            _ = (60 / 19 : ℝ) * √(Real.log (n : ℝ)) := by
                rw [Real.sqrt_div hln_pos.le]
                have hsn0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
                field_simp; ring
            _ ≤ √10 * √(Real.log (n : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
                rw [Real.le_sqrt (by norm_num) (by norm_num)]
                norm_num
            _ = √(10 * Real.log (n : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
        change ε ≤ |⟪v_unit, orthAct U (ej : Euc n)⟫|
        have hin_eq : |⟪v_unit, orthAct U (ej : Euc n)⟫| =
            ‖X_mat t‖⁻¹ * |⟪twoSidedUnitVec U j, X_mat t⟫| := by
          dsimp [v_unit, ej]
          rw [twoSidedUnitVec_eq_orthAct, real_inner_smul_left, real_inner_comm, abs_mul, abs_inv,
            abs_norm]
        rw [hin_eq, le_inv_mul_iff₀ hnx_pos, mul_comm]
        exact hε_mul.trans habs_ge
      have hSm : MeasurableSet {u : sphere (0 : Euc n) 1 | ε ≤ |⟪v_unit, (u : Euc n)⟫|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp ((@continuous_inner ℝ (Euc n) _ _ _).comp
            (continuous_const.prodMk continuous_subtype_val))).measurable
      have hcap := spherical_cap hn1 hv_norm hε_pos
      calc (haarOrthogonal n).real
            {U : OrthogonalGroup n | (10 * Real.log (n : ℝ)) / (n : ℝ) ≤
              ⟪twoSidedVec U j, X_mat t⟫ ^ 2}
          ≤ (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
              {u : sphere (0 : Euc n) 1 | ε ≤ |⟪v_unit, (u : Euc n)⟫|} := by
            refine (measureReal_mono hsub).trans_eq ?_
            have hfm : Continuous fun U : OrthogonalGroup n ↦
                (⟨orthAct U (ej : Euc n), by
                  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
                    norm_eq_of_mem_sphere ej]⟩ : sphere (0 : Euc n) 1) :=
              Continuous.subtype_mk
                ((continuous_orthAct_uncurry n).comp (continuous_id.prodMk continuous_const)) _
            rw [← haarOrthogonal_map_unit hn1 ej, map_measureReal_apply hfm.measurable hSm]
        _ ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by linarith [hcap.1, hcap.2]
        _ = 2 * (n : ℝ) ^ (-9 / 2 : ℝ) := by
            congr 1
            have hexp_val : -(n : ℝ) * ε ^ 2 / 2 = (-9 / 2 : ℝ) * Real.log (n : ℝ) := by
              dsimp [ε]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              field_simp
              ring
            rw [hexp_val, Real.rpow_def_of_pos hn_pos, mul_comm]
  have hunion : twoSidedBad X_mat =
      ⋃ p ∈ (Finset.univ : Finset (Fin q × Fin n)),
        {U : OrthogonalGroup n |
          (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U p.2, X_mat p.1⟫ ^ 2} := by
    ext U; simp [twoSidedBad]
  rw [hunion]
  calc (haarOrthogonal n).real _
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin q × Fin n)),
          (haarOrthogonal n).real
            {U : OrthogonalGroup n |
              (10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U p.2, X_mat p.1⟫ ^ 2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin n)), 2 * (n : ℝ) ^ (-9 / 2 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2
    _ = ((q : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ (-9 / 2 : ℝ)) := by simp [nsmul_eq_mul]
    _ = 2 * (q : ℝ) * (n : ℝ) ^ (-7 / 2 : ℝ) := by
        have hpow : (n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ) = (n : ℝ) ^ (-7 / 2 : ℝ) := by
          calc (n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (-7 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        calc ((q : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ (-9 / 2 : ℝ))
            = 2 * (q : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ)) := by ring
          _ = 2 * (q : ℝ) * (n : ℝ) ^ (-7 / 2 : ℝ) := by rw [hpow]

/-! ### Clipping WLOG, Lindeberg Moment-Matching Step, and Anti-Concentration -/

private theorem continuous_sum_finset {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem continuous_prod_finset {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [CommMonoid M] [ContinuousMul M] {ι : Type*} (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- WLOG query-clipped non-adaptive algorithm replacing queries outside `clipBall C` by `0` with
hardcoded `false` response (`two-sided-nonadaptive.tex:257-263`). -/
noncomputable def clipAlg {n q : ℕ} (C : ℝ) (A₀ : DetNonAdaptiveAlg n q) :
    DetNonAdaptiveAlg n q where
  queries t := if clipBall C (A₀.queries t) then A₀.queries t else 0
  decideOut resp := A₀.decideOut fun t ↦ if clipBall C (A₀.queries t) then resp t else false

theorem clipAlg_norm_le {n q : ℕ} {C : ℝ} (hC : 0 ≤ C) (A₀ : DetNonAdaptiveAlg n q)
    (t : Fin q) :
    ‖(clipAlg C A₀).queries t‖ ≤ √(n : ℝ) + C := by
  dsimp [clipAlg]
  cases hc : clipBall C (A₀.queries t) with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
      positivity
  | true =>
      simp only [↓reduceIte]
      exact clipBall_eq_true_iff.1 hc

theorem clipAlg_clipBall_true {n q : ℕ} {C : ℝ} (hC : 0 ≤ C) (A₀ : DetNonAdaptiveAlg n q)
    (t : Fin q) :
    clipBall C ((clipAlg C A₀).queries t) = true :=
  clipBall_eq_true_iff.2 (clipAlg_norm_le hC A₀ t)

theorem clipAlg_evalSet_twoSidedSet {n q : ℕ} {C : ℝ} (μ : ℝ)
    (A₀ : DetNonAdaptiveAlg n q) (ω : TwoSidedSample n) :
    (clipAlg C A₀).evalSet (twoSidedSet C μ ω) = A₀.evalSet (twoSidedSet C μ ω) := by
  classical
  rw [DetNonAdaptiveAlg.evalSet_eq, DetNonAdaptiveAlg.evalSet_eq]
  dsimp only [clipAlg]
  congr 1
  funext t
  by_cases hc : clipBall C (A₀.queries t) = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [decide_eq_false_iff_not]
    intro hmem
    exact hc hmem.2

/-- $\sqrt{n}$-scaled score vector $S'_t(w) = \sqrt{n} \bigl(\sum_{j=1}^n w_j
\langle a^{(j)}, X_t \rangle^2 - \mu\bigr)$ (`two-sided-nonadaptive.tex:307`). -/
noncomputable def twoSidedScoreVec {n q : ℕ} (μ : ℝ) (U : OrthogonalGroup n)
    (X_mat : Fin q → Euc n) (w : Fin n → ℝ) : Euc q :=
  (∑ j : Fin n, momentGadgetVec X_mat (((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j) (w j)) -
    WithLp.toLp 2 (fun _ : Fin q ↦ √(n : ℝ) * μ)

theorem twoSidedScoreVec_ofLp {n q : ℕ} (hn : 1 ≤ n) (μ : ℝ) (U : OrthogonalGroup n)
    (X_mat : Fin q → Euc n) (w : Fin n → ℝ) (t : Fin q) :
    (twoSidedScoreVec μ U X_mat w).ofLp t =
      (∑ j : Fin n, w j * (√(n : ℝ) * ⟪twoSidedVec U j, X_mat t⟫ ^ 2)) - √(n : ℝ) * μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr4_sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      Real.sqrt_eq_rpow]
    norm_num
  change (∑ j : Fin n, momentGadgetVec X_mat (((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j)
      (w j)).ofLp t - √(n : ℝ) * μ = _
  congr 1
  have hsum_ofLp : ∀ (s : Finset (Fin n)) (F : Fin n → Euc q),
      (∑ j ∈ s, F j).ofLp t = ∑ j ∈ s, (F j).ofLp t := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk, WithLp.ofLp_add, Pi.add_apply, ih, Finset.sum_insert hk]
  rw [hsum_ofLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [momentGadgetVec_ofLp, real_inner_smul_left, mul_pow, hr4_sq]

theorem continuous_twoSidedScoreVec {n q : ℕ} (μ : ℝ) (U : OrthogonalGroup n)
    (X_mat : Fin q → Euc n) :
    Continuous (twoSidedScoreVec μ U X_mat) := by
  refine (continuous_sum_finset _ fun j _ ↦ ?_).sub continuous_const
  let L : ℝ →ₗ[ℝ] Euc q :=
    { toFun := momentGadgetVec X_mat (((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j)
      map_add' := fun u v ↦ by
        ext t; simp only [PiLp.add_apply, momentGadgetVec_ofLp, add_mul]
      map_smul' := fun c u ↦ by
        ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, momentGadgetVec_ofLp,
          mul_assoc] }
  exact L.continuous_of_finiteDimensional.comp (continuous_apply j)

/-- Lindeberg replacement bound for `twoSidedScoreVec` under `U ∉ twoSidedBad X_mat`
(`two-sided-nonadaptive.tex:355-413`). -/
theorem twoSided_lindeberg_bound {n q ℓ : ℕ} (hn : 2 ≤ n) {μ τ M_supp : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M_supp)
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hb1 : ∀ᵐ w ∂ν₁, |w| ≤ M_supp) (hb2 : ∀ᵐ w ∂ν₂, |w| ≤ M_supp)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ → ∫ w, w ^ k ∂ν₁ = ∫ w, w ^ k ∂ν₂)
    {Ψ : Euc q → ℝ} (hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨ_range : ∀ X : Euc q, 0 ≤ Ψ X ∧ Ψ X ≤ 1)
    (hΨ_deriv : ∀ (m : ℕ) (J : Fin q → ℕ), multiIndexOrder J = m → ∀ X : Euc q,
      |multiIndexDeriv J Ψ X| ≤ mollifierDerivFactor m / τ ^ m)
    {U : OrthogonalGroup n} {X_mat : Fin q → Euc n} (hU : U ∉ twoSidedBad X_mat) :
    |(∫ w, Ψ (twoSidedScoreVec μ U X_mat w) ∂Measure.pi (fun _ : Fin n ↦ ν₁)) -
      ∫ w, Ψ (twoSidedScoreVec μ U X_mat w) ∂Measure.pi (fun _ : Fin n ↦ ν₂)| ≤
      2 * (n : ℝ) * (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
        ((q : ℝ) / τ) ^ (ℓ + 1) *
        ((10 * Real.log (n : ℝ)) / √(n : ℝ)) ^ (ℓ + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let a_sc : Fin n → Euc n := fun j ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j
  have ha_sc_bd : ∀ (j : Fin n) (t : Fin q),
      ⟪a_sc j, X_mat t⟫ ^ 2 ≤ (10 * Real.log (n : ℝ)) / √(n : ℝ) := fun j t ↦ by
    have hnot : ¬ ((10 * Real.log (n : ℝ)) / (n : ℝ) ≤ ⟪twoSidedVec U j, X_mat t⟫ ^ 2) :=
      fun h ↦ hU ⟨t, j, h⟩
    have hlt := not_le.1 hnot
    have hr4_sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        Real.sqrt_eq_rpow]
      norm_num
    dsimp [a_sc]
    rw [real_inner_smul_left, mul_pow, hr4_sq]
    have := mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg (n : ℝ))
    have hc : √(n : ℝ) * ((10 * Real.log (n : ℝ)) / (n : ℝ)) =
        (10 * Real.log (n : ℝ)) / √(n : ℝ) := by
      rw [eq_div_iff (Real.sqrt_pos.2 hn_pos).ne', mul_right_comm, Real.mul_self_sqrt hn_pos.le,
        mul_div_cancel₀ _ hn_pos.ne']
    linarith
  let fam : Fin n ⊕ Fin n → Measure ℝ := Sum.elim (fun _ ↦ ν₁) (fun _ ↦ ν₂)
  have : ∀ s : Fin n ⊕ Fin n, IsProbabilityMeasure (fam s) := fun s ↦ by
    cases s <;> dsimp [fam] <;> infer_instance
  let P_sum : Measure (∀ _ : Fin n ⊕ Fin n, ℝ) := Measure.pi fam
  let hyb : ℕ → (∀ _ : Fin n ⊕ Fin n, ℝ) → (Fin n → ℝ) :=
    fun k z j ↦ if j.1 < k then z (Sum.inr j) else z (Sum.inl j)
  let H_exp : ℕ → ℝ := fun k ↦ ∫ z, Ψ (twoSidedScoreVec μ U X_mat (hyb k z)) ∂P_sum
  have hΨ_cont : Continuous Ψ := hΨ_smooth.continuous
  have hhyb_int : ∀ k : ℕ,
      Integrable (fun z ↦ Ψ (twoSidedScoreVec μ U X_mat (hyb k z))) P_sum := fun k ↦ by
    have hc : Continuous fun z : (∀ _ : Fin n ⊕ Fin n, ℝ) ↦
        Ψ (twoSidedScoreVec μ U X_mat (hyb k z)) :=
      hΨ_cont.comp ((continuous_twoSidedScoreVec μ U X_mat).comp
        (continuous_pi fun j ↦ by by_cases h : j.1 < k <;> simp [hyb, h, continuous_apply]))
    exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_range _).1]; exact (hΨ_range _).2)
  have hH0 : H_exp 0 =
      ∫ w, Ψ (twoSidedScoreVec μ U X_mat w) ∂Measure.pi (fun _ : Fin n ↦ ν₁) := by
    have hmp_sum := MeasureTheory.measurePreserving_sumPiEquivProdPi fam
    have hhyb0 : ∀ z, hyb 0 z = fun j ↦ z (Sum.inl j) := fun z ↦ by ext j; simp [hyb]
    dsimp [H_exp]
    simp_rw [hhyb0]
    let g1 : (Fin n → ℝ) → ℝ := fun w ↦ Ψ (twoSidedScoreVec μ U X_mat w)
    have hg1_i : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g1 p.1)
        ((Measure.pi fun _ : Fin n ↦ ν₁).prod (Measure.pi fun _ : Fin n ↦ ν₂)) :=
      Integrable.of_bound ((hΨ_cont.comp (continuous_twoSidedScoreVec μ U X_mat)).comp
        continuous_fst).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_range _).1]; exact (hΨ_range _).2)
    have hg1_map : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g1 p.1)
        (P_sum.map (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n ↦ ℝ)) :=
      hmp_sum.map_eq.symm ▸ hg1_i
    have him := integral_map (MeasurableEquiv.measurable _).aemeasurable
      hg1_map.aestronglyMeasurable
    rw [hmp_sum.map_eq] at him
    refine him.symm.trans ?_
    dsimp only [fam, Sum.elim_inl, Sum.elim_inr]
    rw [integral_prod _ hg1_i]
    simp [g1]
  have hHn : H_exp n =
      ∫ w, Ψ (twoSidedScoreVec μ U X_mat w) ∂Measure.pi (fun _ : Fin n ↦ ν₂) := by
    have hmp_sum := MeasureTheory.measurePreserving_sumPiEquivProdPi fam
    have hhybn : ∀ z, hyb n z = fun j ↦ z (Sum.inr j) := fun z ↦ by ext j; simp [hyb, j.2]
    dsimp [H_exp]
    simp_rw [hhybn]
    let g1 : (Fin n → ℝ) → ℝ := fun w ↦ Ψ (twoSidedScoreVec μ U X_mat w)
    have hg1_i : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g1 p.2)
        ((Measure.pi fun _ : Fin n ↦ ν₁).prod (Measure.pi fun _ : Fin n ↦ ν₂)) :=
      Integrable.of_bound ((hΨ_cont.comp (continuous_twoSidedScoreVec μ U X_mat)).comp
        continuous_snd).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_range _).1]; exact (hΨ_range _).2)
    have hg1_map : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g1 p.2)
        (P_sum.map (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n ↦ ℝ)) :=
      hmp_sum.map_eq.symm ▸ hg1_i
    have him := integral_map (MeasurableEquiv.measurable _).aemeasurable
      hg1_map.aestronglyMeasurable
    rw [hmp_sum.map_eq] at him
    refine him.symm.trans ?_
    dsimp only [fam, Sum.elim_inl, Sum.elim_inr]
    rw [integral_prod_symm _ hg1_i]
    simp [g1]
  set step_err_half : ℝ := (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
      ((q : ℝ) / τ) ^ (ℓ + 1) * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) ^ (ℓ + 1)
  have hae_bd_sum : ∀ᵐ z ∂P_sum, ∀ s : Fin n ⊕ Fin n, |z s| ≤ M_supp := by
    rw [ae_all_iff]
    intro s
    have hmp_s := measurePreserving_eval fam s
    rw [ae_iff]
    dsimp only [P_sum]
    change (Measure.pi fam) ((Function.eval s) ⁻¹' ({w : ℝ | |w| ≤ M_supp})ᶜ) = 0
    rw [hmp_s.measure_preimage
      (measurableSet_le continuous_abs.measurable measurable_const).compl.nullMeasurableSet]
    cases s with
    | inl j => dsimp [fam]; exact ae_iff.1 hb1
    | inr j => dsimp [fam]; exact ae_iff.1 hb2
  have hIcc_pow_int : ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ = 1 / (ℓ + 1 : ℝ) := by
    have heq : ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ = ∫ s in (0 : ℝ)..1, (1 - s) ^ ℓ := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [heq]
    let F_p : ℝ → ℝ := fun s ↦ -((1 - s) ^ (ℓ + 1) / (ℓ + 1 : ℝ))
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F_p ((1 - s) ^ ℓ) s := fun s _ ↦ by
      have h1 := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow (ℓ + 1)).div_const
        (ℓ + 1 : ℝ)).neg
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      dsimp
      have hne : (ℓ + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).pow ℓ).intervalIntegrable 0 1)]
    simp [F_p]
  have hstep : ∀ k < n, |H_exp k - H_exp (k + 1)| ≤ 2 * step_err_half := by
    intro k hk
    let i₀ : Fin n := ⟨k, hk⟩
    let S_rest : Finset (Fin n ⊕ Fin n) :=
      (Finset.univ.erase (Sum.inl i₀)).erase (Sum.inr i₀)
    let R_rest : (∀ _ : Fin n ⊕ Fin n, ℝ) → Euc q := fun z ↦
      (∑ j ∈ Finset.univ.erase i₀, momentGadgetVec X_mat (a_sc j) (hyb k z j)) -
        WithLp.toLp 2 (fun _ : Fin q ↦ √(n : ℝ) * μ)
    have hscore_k : ∀ z, twoSidedScoreVec μ U X_mat (hyb k z) =
        R_rest z + momentGadgetVec X_mat (a_sc i₀) (z (Sum.inl i₀)) := fun z ↦ by
      dsimp [twoSidedScoreVec, R_rest, a_sc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi0 : hyb k z i₀ = z (Sum.inl i₀) := by simp [hyb, i₀]
      rw [hi0]
      abel
    have hscore_k1 : ∀ z, twoSidedScoreVec μ U X_mat (hyb (k + 1) z) =
        R_rest z + momentGadgetVec X_mat (a_sc i₀) (z (Sum.inr i₀)) := fun z ↦ by
      dsimp [twoSidedScoreVec, R_rest, a_sc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi0 : hyb (k + 1) z i₀ = z (Sum.inr i₀) := by simp [hyb, i₀]
      have hother : ∑ j ∈ Finset.univ.erase i₀, momentGadgetVec X_mat
            (((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j) (hyb (k + 1) z j) =
          ∑ j ∈ Finset.univ.erase i₀, momentGadgetVec X_mat
            (((n : ℝ) ^ (1 / 4 : ℝ)) • twoSidedVec U j) (hyb k z j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j.1 ≠ k := fun heq ↦ (Finset.mem_erase.1 hj).1 (Fin.ext heq)
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp [hyb, hiff]
      rw [hi0, hother]
      abel
    let R_from_sub : (∀ s : S_rest, ℝ) → Euc q := fun y ↦
      (∑ j ∈ (Finset.univ.erase i₀).attach,
        if hj : j.1.1 < k then
          have hmem : Sum.inr j.1 ∈ S_rest :=
            Finset.mem_erase.2 ⟨by intro h; injection h with h'; exact hj.ne (congrArg Fin.val h'),
              Finset.mem_erase.2 ⟨by simp, Finset.mem_univ _⟩⟩
          momentGadgetVec X_mat (a_sc j.1) (y ⟨Sum.inr j.1, hmem⟩)
        else
          have hmem : Sum.inl j.1 ∈ S_rest :=
            Finset.mem_erase.2 ⟨by simp,
              Finset.mem_erase.2 ⟨by simpa using (Finset.mem_erase.1 j.2).1, Finset.mem_univ _⟩⟩
          momentGadgetVec X_mat (a_sc j.1) (y ⟨Sum.inl j.1, hmem⟩)) -
        WithLp.toLp 2 (fun _ : Fin q ↦ √(n : ℝ) * μ)
    have hR_eq_sub : R_rest = R_from_sub ∘ S_rest.restrict := by
      funext z
      dsimp only [R_rest, R_from_sub, Function.comp_apply, Finset.restrict]
      congr 1
      rw [← Finset.sum_attach (Finset.univ.erase i₀)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.1.1 < k <;> simp [hyb, hjk]
    have hR_cont : Continuous R_from_sub := by
      refine (continuous_sum_finset _ fun j _ ↦ ?_).sub continuous_const
      let L : ℝ →ₗ[ℝ] Euc q :=
        { toFun := momentGadgetVec X_mat (a_sc j.1)
          map_add' := fun u v ↦ by
            ext t; simp only [PiLp.add_apply, momentGadgetVec_ofLp, add_mul]
          map_smul' := fun c u ↦ by
            ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, momentGadgetVec_ofLp,
              mul_assoc] }
      by_cases hjk : j.1.1 < k <;> simp only [hjk, ↓reduceDIte] <;>
        exact L.continuous_of_finiteDimensional.comp (continuous_apply _)
    have hR_full_cont : Continuous R_rest := by
      rw [hR_eq_sub]
      exact hR_cont.comp (continuous_pi fun s ↦ continuous_apply s.1)
    have hbase_indep : iIndepFun (fun s (z : ∀ _ : Fin n ⊕ Fin n, ℝ) ↦ z s) P_sum :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hind_inl : IndepFun R_rest (fun z ↦ z (Sum.inl i₀)) P_sum := by
      have hdisj : Disjoint S_rest ({Sum.inl i₀} : Finset (Fin n ⊕ Fin n)) := by simp [S_rest]
      have h1 := hbase_indep.indepFun_finset S_rest {Sum.inl i₀} hdisj
        (fun _ ↦ measurable_pi_apply _)
      have h2 := h1.comp hR_cont.measurable
        (continuous_apply ⟨Sum.inl i₀, Finset.mem_singleton_self _⟩).measurable
      rw [hR_eq_sub]
      exact h2
    have hind_inr : IndepFun R_rest (fun z ↦ z (Sum.inr i₀)) P_sum := by
      have hdisj : Disjoint S_rest ({Sum.inr i₀} : Finset (Fin n ⊕ Fin n)) := by simp [S_rest]
      have h1 := hbase_indep.indepFun_finset S_rest {Sum.inr i₀} hdisj
        (fun _ ↦ measurable_pi_apply _)
      have h2 := h1.comp hR_cont.measurable
        (continuous_apply ⟨Sum.inr i₀, Finset.mem_singleton_self _⟩).measurable
      rw [hR_eq_sub]
      exact h2
    let Poly (X Δ : Euc q) : ℝ :=
      ∑ J ∈ multiIndexLeSet q ℓ,
        (multiIndexDeriv J Ψ X / (multiIndexFactorial J : ℝ)) * multiIndexPow Δ J
    let Rem (X Δ : Euc q) : ℝ :=
      (ℓ + 1 : ℝ) * ∑ J ∈ multiIndexSet q (ℓ + 1),
        (multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
          ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)
    have htaylor_pt : ∀ X Δ : Euc q, Ψ (X + Δ) = Poly X Δ + Rem X Δ :=
      fun X Δ ↦ multivariate_taylor hΨ_smooth ℓ X Δ
    have hpow_gad_bd : ∀ (J : Fin q → ℕ) {w : ℝ}, |w| ≤ M_supp →
        |multiIndexPow (momentGadgetVec X_mat (a_sc i₀) w) J| ≤
          (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (multiIndexOrder J) := by
      intro J w hw
      rw [multiIndexPow_eq_prod, Finset.abs_prod]
      calc ∏ t : Fin q, |((momentGadgetVec X_mat (a_sc i₀) w).ofLp t) ^ (J t)|
          ≤ ∏ t : Fin q, (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (J t) := by
            gcongr with t
            rw [abs_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
            rw [momentGadgetVec_ofLp, abs_mul, abs_of_nonneg (sq_nonneg ⟪a_sc i₀, X_mat t⟫)]
            exact mul_le_mul hw (ha_sc_bd i₀ t) (sq_nonneg _) hM
        _ = (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (multiIndexOrder J) :=
            Finset.prod_pow_eq_pow_sum _ _ _
    have hgJ_cont : ∀ J : Fin q → ℕ,
        Continuous fun w : ℝ ↦ multiIndexPow (momentGadgetVec X_mat (a_sc i₀) w) J := fun J ↦ by
      simp_rw [multiIndexPow_eq_prod]
      refine continuous_prod_finset _ fun t _ ↦ ?_
      simp_rw [momentGadgetVec_ofLp]
      exact (continuous_id.mul continuous_const).pow (J t)
    have hterm_int : ∀ (J : Fin q → ℕ) (s : Fin n ⊕ Fin n),
        Integrable (fun z : ∀ _ : Fin n ⊕ Fin n, ℝ ↦
          (multiIndexDeriv J Ψ (R_rest z) / (multiIndexFactorial J : ℝ)) *
            multiIndexPow (momentGadgetVec X_mat (a_sc i₀) (z s)) J) P_sum := fun J s ↦ by
      set mJ := multiIndexOrder J
      set BJ : ℝ := (mollifierDerivFactor mJ / τ ^ mJ) *
        (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ mJ
      have hc : Continuous fun z : ∀ _ : Fin n ⊕ Fin n, ℝ ↦
          (multiIndexDeriv J Ψ (R_rest z) / (multiIndexFactorial J : ℝ)) *
            multiIndexPow (momentGadgetVec X_mat (a_sc i₀) (z s)) J :=
        Continuous.mul
          (((hΨ_smooth.coordinateDeriv (multiIndexWord J)).continuous.comp hR_full_cont).div_const
            _)
          ((hgJ_cont J).comp (continuous_apply s))
      refine Integrable.of_bound hc.aestronglyMeasurable BJ (hae_bd_sum.mono fun z hz ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (a := (multiIndexFactorial J : ℝ)) (Nat.cast_pos.2 (multiIndexFactorial_pos J))]
      have hd_bd : |multiIndexDeriv J Ψ (R_rest z)| / (multiIndexFactorial J : ℝ) ≤
          mollifierDerivFactor mJ / τ ^ mJ :=
        (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 (multiIndexFactorial_pos J))).trans
          (hΨ_deriv mJ J rfl (R_rest z))
      exact mul_le_mul hd_bd (hpow_gad_bd J (hz s)) (abs_nonneg _)
        (div_nonneg (mollifierDerivFactor_pos mJ).le (pow_nonneg hτ.le mJ))
    have hPoly_int : ∀ s : Fin n ⊕ Fin n,
        Integrable (fun z ↦ Poly (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z s))) P_sum :=
      fun s ↦ integrable_finsetSum _ fun J _ ↦ hterm_int J s
    have hPoly_eq :
        (∫ z, Poly (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inl i₀))) ∂P_sum) =
        ∫ z, Poly (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inr i₀))) ∂P_sum := by
      dsimp [Poly]
      rw [integral_finsetSum _ (fun J _ ↦ hterm_int J (Sum.inl i₀)),
        integral_finsetSum _ (fun J _ ↦ hterm_int J (Sum.inr i₀))]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJ_le : multiIndexOrder J ≤ ℓ := mem_multiIndexLeSet_iff.1 hJ
      let fJ : (∀ _ : Fin n ⊕ Fin n, ℝ) → ℝ :=
        fun z ↦ multiIndexDeriv J Ψ (R_rest z) / (multiIndexFactorial J : ℝ)
      let gJ : ℝ → ℝ := fun w ↦ multiIndexPow (momentGadgetVec X_mat (a_sc i₀) w) J
      have hfJ_meas : AEStronglyMeasurable fJ P_sum :=
        Continuous.aestronglyMeasurable
          (((hΨ_smooth.coordinateDeriv (multiIndexWord J)).continuous.comp hR_full_cont).div_const
            _)
      have hind1 : IndepFun fJ (fun z ↦ gJ (z (Sum.inl i₀))) P_sum :=
        hind_inl.comp
          (((hΨ_smooth.coordinateDeriv (multiIndexWord J)).continuous.div_const _).measurable)
          (hgJ_cont J).measurable
      have hind2 : IndepFun fJ (fun z ↦ gJ (z (Sum.inr i₀))) P_sum :=
        hind_inr.comp
          (((hΨ_smooth.coordinateDeriv (multiIndexWord J)).continuous.div_const _).measurable)
          (hgJ_cont J).measurable
      change ∫ z, fJ z * gJ (z (Sum.inl i₀)) ∂P_sum = ∫ z, fJ z * gJ (z (Sum.inr i₀)) ∂P_sum
      rw [hind1.integral_fun_mul_eq_mul_integral hfJ_meas
          ((hgJ_cont J).comp (continuous_apply _)).aestronglyMeasurable,
        hind2.integral_fun_mul_eq_mul_integral hfJ_meas
          ((hgJ_cont J).comp (continuous_apply _)).aestronglyMeasurable]
      congr 1
      have hmp1 := measurePreserving_eval fam (Sum.inl i₀)
      have hmp2 := measurePreserving_eval fam (Sum.inr i₀)
      have hg1_int : Integrable gJ ν₁ :=
        Integrable.of_bound (hgJ_cont J).aestronglyMeasurable
          ((M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (multiIndexOrder J))
          (hb1.mono fun w hw ↦ by rw [Real.norm_eq_abs]; exact hpow_gad_bd J hw)
      have hg2_int : Integrable gJ ν₂ :=
        Integrable.of_bound (hgJ_cont J).aestronglyMeasurable
          ((M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (multiIndexOrder J))
          (hb2.mono fun w hw ↦ by rw [Real.norm_eq_abs]; exact hpow_gad_bd J hw)
      have hi_l : ∫ z, gJ (z (Sum.inl i₀)) ∂P_sum = ∫ w, gJ w ∂ν₁ := by
        have hg1_map : Integrable gJ (P_sum.map (Function.eval (Sum.inl i₀))) :=
          hmp1.map_eq.symm ▸ hg1_int
        have him := integral_map hmp1.measurable.aemeasurable hg1_map.aestronglyMeasurable
        rw [hmp1.map_eq] at him
        exact him.symm
      have hi_r : ∫ z, gJ (z (Sum.inr i₀)) ∂P_sum = ∫ w, gJ w ∂ν₂ := by
        have hg2_map : Integrable gJ (P_sum.map (Function.eval (Sum.inr i₀))) :=
          hmp2.map_eq.symm ▸ hg2_int
        have him := integral_map hmp2.measurable.aemeasurable hg2_map.aestronglyMeasurable
        rw [hmp2.map_eq] at him
        exact him.symm
      rw [hi_l, hi_r]
      exact momentGadgetVec_moment_eq X_mat (a_sc i₀) hmom hJ_le
    have hRem_bd : ∀ (X : Euc q) {w : ℝ}, |w| ≤ M_supp →
        |Rem X (momentGadgetVec X_mat (a_sc i₀) w)| ≤ step_err_half := by
      intro X w hw
      dsimp [Rem]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ℓ + 1 : ℝ))]
      set Δ := momentGadgetVec X_mat (a_sc i₀) w
      have hJ_each : ∀ J ∈ multiIndexSet q (ℓ + 1),
          |(multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
              ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)| ≤
            ((mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) *
              (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1)) / (ℓ + 1 : ℝ) := by
        intro J hJ
        have hJ_ord : multiIndexOrder J = ℓ + 1 := mem_multiIndexSet_iff.1 hJ
        rw [abs_mul, abs_div,
          abs_of_pos (a :=
            (multiIndexFactorial J : ℝ)) (Nat.cast_pos.2 (multiIndexFactorial_pos J))]
        have h1 : |multiIndexPow Δ J| / (multiIndexFactorial J : ℝ) ≤
            (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1) :=
          (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 (multiIndexFactorial_pos J))).trans
            (hJ_ord ▸ hpow_gad_bd J hw)
        have hint_bd : |∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)| ≤
            (mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) / (ℓ + 1 : ℝ) := by
          let B_d : ℝ := mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)
          have h1d_int : IntegrableOn
              (fun s : ℝ ↦ |(1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)|) (Icc 0 1) :=
            ((((continuous_const.sub continuous_id).pow ℓ).mul
              ((hΨ_smooth.coordinateDeriv (multiIndexWord J)).continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const)))).abs).integrableOn_Icc
          calc |∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)|
              ≤ ∫ s in Icc (0 : ℝ) 1, |(1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * B_d := by
                refine setIntegral_mono_on h1d_int
                  (((continuous_const.sub continuous_id).pow ℓ).mul continuous_const
                    |>.integrableOn_Icc)
                  measurableSet_Icc fun s hs ↦ ?_
                rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hs.2]) ℓ)]
                exact mul_le_mul_of_nonneg_left (hΨ_deriv (ℓ + 1) J hJ_ord _)
                  (pow_nonneg (by linarith [hs.2]) ℓ)
            _ = B_d / (ℓ + 1 : ℝ) := by
                have hc_pull : (fun s : ℝ ↦ (1 - s) ^ ℓ * B_d) =
                    fun s : ℝ ↦ B_d * (1 - s) ^ ℓ := funext fun _ ↦ mul_comm _ _
                rw [hc_pull, integral_const_mul, hIcc_pow_int]
                ring
        calc (|multiIndexPow Δ J| / (multiIndexFactorial J : ℝ)) *
                |∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)|
            ≤ (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1) *
                ((mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) / (ℓ + 1 : ℝ)) :=
              mul_le_mul h1 hint_bd (abs_nonneg _)
                (pow_nonneg (mul_nonneg hM (by positivity)) _)
          _ = _ := by ring
      calc (ℓ + 1 : ℝ) * |∑ J ∈ multiIndexSet q (ℓ + 1), _|
          ≤ (ℓ + 1 : ℝ) * ∑ J ∈ multiIndexSet q (ℓ + 1),
              |(multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
                ∫ s in Icc (0 : ℝ) 1, (1 - s) ^ ℓ * multiIndexDeriv J Ψ (X + s • Δ)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (ℓ + 1 : ℝ) * (((multiIndexSet q (ℓ + 1)).card : ℝ) *
              (((mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) *
                (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1)) / (ℓ + 1 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.sum_le_sum hJ_each).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (ℓ + 1 : ℝ) * (((q : ℝ) ^ (ℓ + 1)) *
              (((mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) *
                (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1)) / (ℓ + 1 : ℝ))) := by
            have hcard : ((multiIndexSet q (ℓ + 1)).card : ℝ) ≤ (q : ℝ) ^ (ℓ + 1) := by
              exact_mod_cast card_multiIndexSet_le
            have hfac_nn : 0 ≤ ((mollifierDerivFactor (ℓ + 1) / τ ^ (ℓ + 1)) *
                (M_supp * ((10 * Real.log (n : ℝ)) / √(n : ℝ))) ^ (ℓ + 1)) / (ℓ + 1 : ℝ) :=
              div_nonneg (mul_nonneg
                (div_nonneg (mollifierDerivFactor_pos (ℓ + 1)).le (pow_nonneg hτ.le _))
                (pow_nonneg (mul_nonneg hM (by positivity)) _)) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard hfac_nn) (by positivity)
        _ = step_err_half := by
            have hne : (ℓ + 1 : ℝ) ≠ 0 := by positivity
            dsimp [step_err_half]
            rw [mul_left_comm, mul_div_cancel₀ _ hne, mul_pow, div_pow]
            ring
    have hRem_int : ∀ (s : Fin n ⊕ Fin n) (hhyb_s : Integrable
        (fun z ↦ Ψ (R_rest z + momentGadgetVec X_mat (a_sc i₀) (z s))) P_sum),
        Integrable (fun z ↦ Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z s))) P_sum :=
      fun s hhyb_s ↦ by
        have heq : (fun z ↦ Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z s))) =
            fun z ↦ Ψ (R_rest z + momentGadgetVec X_mat (a_sc i₀) (z s)) -
              Poly (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z s)) :=
          funext fun z ↦ by
            have ht := htaylor_pt (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z s))
            linarith
        rw [heq]
        exact hhyb_s.sub (hPoly_int s)
    have hΨ_k_int : Integrable
        (fun z ↦ Ψ (R_rest z + momentGadgetVec X_mat (a_sc i₀) (z (Sum.inl i₀)))) P_sum := by
      simpa [← hscore_k] using hhyb_int k
    have hΨ_k1_int : Integrable
        (fun z ↦ Ψ (R_rest z + momentGadgetVec X_mat (a_sc i₀) (z (Sum.inr i₀)))) P_sum := by
      simpa [← hscore_k1] using hhyb_int (k + 1)
    have hdiff_eq : H_exp k - H_exp (k + 1) =
        ∫ z, (Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inl i₀))) -
          Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inr i₀)))) ∂P_sum := by
      dsimp [H_exp]
      simp_rw [hscore_k, hscore_k1, htaylor_pt]
      rw [integral_add (hPoly_int (Sum.inl i₀)) (hRem_int (Sum.inl i₀) hΨ_k_int),
        integral_add (hPoly_int (Sum.inr i₀)) (hRem_int (Sum.inr i₀) hΨ_k1_int),
        hPoly_eq,
        integral_sub (hRem_int (Sum.inl i₀) hΨ_k_int) (hRem_int (Sum.inr i₀) hΨ_k1_int)]
      ring
    rw [hdiff_eq]
    calc |∫ z, _ ∂P_sum|
        ≤ ∫ z, |Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inl i₀))) -
            Rem (R_rest z) (momentGadgetVec X_mat (a_sc i₀) (z (Sum.inr i₀)))| ∂P_sum :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z, (2 * step_err_half) ∂P_sum := by
          refine integral_mono_ae
            (((hRem_int (Sum.inl i₀) hΨ_k_int).sub (hRem_int (Sum.inr i₀) hΨ_k1_int)).abs)
            (integrable_const _) (hae_bd_sum.mono fun z hz ↦ ?_)
          have hr1 := hRem_bd (R_rest z) (hz (Sum.inl i₀))
          have hr2 := hRem_bd (R_rest z) (hz (Sum.inr i₀))
          exact (abs_sub _ _).trans (by linarith)
      _ = 2 * step_err_half := by simp
  have htele : ∀ m : ℕ, m ≤ n → |H_exp 0 - H_exp m| ≤ (m : ℝ) * (2 * step_err_half) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have htri : |H_exp 0 - H_exp (m + 1)| ≤
            |H_exp 0 - H_exp m| + |H_exp m - H_exp (m + 1)| := by
          calc |H_exp 0 - H_exp (m + 1)|
              = |(H_exp 0 - H_exp m) + (H_exp m - H_exp (m + 1))| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep m (Nat.lt_of_succ_le hm)
        push_cast
        linarith
  rw [← hH0, ← hHn]
  calc |H_exp 0 - H_exp n| ≤ (n : ℝ) * (2 * step_err_half) := htele n le_rfl
    _ = 2 * (n : ℝ) * (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
          ((q : ℝ) / τ) ^ (ℓ + 1) * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) ^ (ℓ + 1) := by
        dsimp [step_err_half]; ring

/-- Coordinatewise anti-concentration bound for `twoSidedScoreVec` at scale
$\tau = n^{-1/4}$ (`two-sided-nonadaptive.tex:415-423`). -/
theorem twoSided_coord_band_prob_le {n q : ℕ} (hn : 2 ≤ n) {μ M_supp : ℝ}
    (hμ : 0 < μ) (hM : 1 ≤ M_supp) (hn_μ : 4 / μ ≤ √(n : ℝ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hb : ∀ᵐ w ∂ν, |w| ≤ M_supp)
    (hmean : ∫ w, w ∂ν = μ) (hvar : ∫ w, (w - μ) ^ 2 ∂ν = 1)
    {U : OrthogonalGroup n} {X_mat : Fin q → Euc n} (hU : U ∉ twoSidedBad X_mat) (t : Fin q) :
    (Measure.pi fun _ : Fin n ↦ ν).real
      {w | |(twoSidedScoreVec μ U X_mat w).ofLp t| ≤ (n : ℝ) ^ (-1 / 4 : ℝ)} ≤
      max (320 / μ ^ 2) (6 + 3285760 * (M_supp + μ) ^ 3) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  set τ : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn_pos _
  have hτ_le1 : τ ≤ 1 := by
    calc (n : ℝ) ^ (-1 / 4 : ℝ) ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hln_le_4n4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) + 1 := by linarith
        _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ)) := Real.add_one_le_exp _
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    linarith
  let P_w := Measure.pi fun _ : Fin n ↦ ν
  let α : Fin n → ℝ := fun j ↦ √(n : ℝ) * ⟪twoSidedVec U j, X_mat t⟫ ^ 2
  have hα_nn : ∀ j : Fin n, 0 ≤ α j := fun j ↦ mul_nonneg hsn_pos.le (sq_nonneg _)
  have hα_bd : ∀ j : Fin n, α j ≤ (10 * Real.log (n : ℝ)) / √(n : ℝ) := fun j ↦ by
    have hlt := not_le.1 (fun h ↦ hU ⟨t, j, h⟩)
    have hm := mul_le_mul_of_nonneg_left hlt.le hsn_pos.le
    have hc : √(n : ℝ) * ((10 * Real.log (n : ℝ)) / (n : ℝ)) =
        (10 * Real.log (n : ℝ)) / √(n : ℝ) := by
      rw [eq_div_iff hsn_pos.ne', mul_right_comm, Real.mul_self_sqrt hn_pos.le,
        mul_div_cancel₀ _ hn_pos.ne']
    dsimp [α]
    linarith
  have hα_sum : ∑ j : Fin n, α j = ‖X_mat t‖ ^ 2 / √(n : ℝ) := by
    calc ∑ j : Fin n, √(n : ℝ) * ⟪twoSidedVec U j, X_mat t⟫ ^ 2
        = ∑ j : Fin n, ⟪twoSidedUnitVec U j, X_mat t⟫ ^ 2 / √(n : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [twoSidedVec_eq_smul, real_inner_smul_left, mul_pow, div_pow, one_pow,
            Real.sq_sqrt hn_pos.le, one_div_mul_eq_div, eq_div_iff hsn_pos.ne',
            mul_right_comm, Real.mul_self_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
      _ = (∑ j : Fin n, ⟪twoSidedUnitVec U j, X_mat t⟫ ^ 2) / √(n : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ = ‖X_mat t‖ ^ 2 / √(n : ℝ) := by rw [sum_inner_twoSidedUnitVec_sq]
  let clipM : ℝ → ℝ := {u : ℝ | |u| ≤ M_supp}.indicator id
  have hclipM_meas : Measurable clipM :=
    measurable_id.indicator (measurableSet_le measurable_norm measurable_const)
  have hclipM_ae : clipM =ᵐ[ν] id := hb.mono fun u hu ↦ Set.indicator_of_mem hu id
  have hclipM_bd : ∀ u : ℝ, |clipM u| ≤ M_supp := fun u ↦ by
    by_cases hu : |u| ≤ M_supp
    · simp [clipM, hu]
    · simp [clipM, hu, show (0 : ℝ) ≤ M_supp by linarith]
  let GoodW : Set (Fin n → ℝ) := {w | ∀ j : Fin n, |w j| ≤ M_supp}
  have hGoodW_compl0 : P_w GoodWᶜ = 0 := by
    have hsub : GoodWᶜ ⊆ ⋃ j : Fin n, (Function.eval j) ⁻¹' ({u : ℝ | |u| ≤ M_supp})ᶜ :=
      fun w hw ↦ by
        simp only [GoodW, mem_compl_iff, mem_ofPred_eq, not_forall] at hw
        obtain ⟨j, hj⟩ := hw; exact mem_iUnion.2 ⟨j, hj⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    dsimp only [P_w]
    rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) j).measure_preimage
      (measurableSet_le continuous_abs.measurable measurable_const).compl.nullMeasurableSet]
    exact ae_iff.1 hb
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j w ↦ clipM (w j) * α j
  have hXm (j : Fin n) : Measurable (X j) :=
    (hclipM_meas.comp (measurable_pi_apply j)).mul_const (α j)
  have hX_indep : iIndepFun X P_w :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun j u ↦ clipM u * α j)
      (fun j ↦ hclipM_meas.mul_const (α j))
  have hX_int (j : Fin n) : Integrable (X j) P_w :=
    Integrable.of_bound (hXm j).aestronglyMeasurable (M_supp * α j) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα_nn j)]
      exact mul_le_mul_of_nonneg_right (hclipM_bd (w j)) (hα_nn j))
  have hX_mean (j : Fin n) : ∫ w, X j w ∂P_w = μ * α j := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) j
    have hc_int : Integrable (fun u : ℝ ↦ clipM u * α j) ν :=
      (Integrable.of_bound hclipM_meas.aestronglyMeasurable M_supp (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact hclipM_bd u)).mul_const (α j)
    have hc_map : Integrable (fun u : ℝ ↦ clipM u * α j) (P_w.map (Function.eval j)) :=
      hmp.map_eq.symm ▸ hc_int
    have him := integral_map hmp.measurable.aemeasurable hc_map.aestronglyMeasurable
    rw [hmp.map_eq] at him
    refine him.symm.trans ?_
    rw [integral_mul_const, integral_congr_ae hclipM_ae]
    dsimp; rw [hmean]
  have hX_var (j : Fin n) : ∫ w, (X j w - ∫ w', X j w' ∂P_w) ^ 2 ∂P_w = (α j) ^ 2 := by
    simp_rw [hX_mean j]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) j
    have hc2_int : Integrable (fun u : ℝ ↦ (clipM u - μ) ^ 2 * (α j) ^ 2) ν :=
      (Integrable.of_bound ((hclipM_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((M_supp + |μ|) ^ 2) (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hclipM_bd u) le_rfl)) 2)).mul_const _
    have hc2_map : Integrable (fun u : ℝ ↦ (clipM u - μ) ^ 2 * (α j) ^ 2)
        (P_w.map (Function.eval j)) := hmp.map_eq.symm ▸ hc2_int
    have heq : (fun w : Fin n → ℝ ↦ (X j w - μ * α j) ^ 2) =
        (fun u : ℝ ↦ (clipM u - μ) ^ 2 * (α j) ^ 2) ∘ Function.eval j :=
      funext fun w ↦ by dsimp [X]; ring
    have him := integral_map hmp.measurable.aemeasurable hc2_map.aestronglyMeasurable
    rw [hmp.map_eq] at him
    have hvar_c : ∫ u, (clipM u - μ) ^ 2 ∂ν = 1 :=
      (integral_congr_ae (hclipM_ae.mono fun u hu ↦ by rw [hu]; rfl)).trans hvar
    rw [heq, show ∫ w, ((fun u ↦ (clipM u - μ) ^ 2 * α j ^ 2) ∘ Function.eval j) w ∂P_w =
        ∫ u, (clipM u - μ) ^ 2 * α j ^ 2 ∂ν from him.symm,
      integral_mul_const, hvar_c, one_mul]
  have hprob_red : P_w.real {w | |(twoSidedScoreVec μ U X_mat w).ofLp t| ≤ τ} ≤
      P_w.real {w | |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ} := by
    have hsub : {w : Fin n → ℝ | |(twoSidedScoreVec μ U X_mat w).ofLp t| ≤ τ} ⊆
        {w | |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ} ∪ GoodWᶜ := fun w hw ↦ by
      by_cases hwG : w ∈ GoodW
      · left
        change |(twoSidedScoreVec μ U X_mat w).ofLp t| ≤ τ at hw
        rw [twoSidedScoreVec_ofLp hn1] at hw
        have hsum_eq : ∑ j : Fin n, X j w =
            ∑ j : Fin n, w j * (√(n : ℝ) * ⟪twoSidedVec U j, X_mat t⟫ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [X, clipM, α]
            rw [Set.indicator_of_mem (hwG j)]; rfl
        rw [← hsum_eq] at hw
        exact hw
      · exact Or.inr hwG
    have h0 : P_w.real GoodWᶜ = 0 := by rw [measureReal_def, hGoodW_compl0, ENNReal.toReal_zero]
    have hu := (measureReal_mono hsub).trans (measureReal_union_le (μ := P_w) _ _)
    linarith
  refine hprob_red.trans ?_
  rcases lt_or_ge (‖X_mat t‖ ^ 2) ((n : ℝ) / 2) with hnorm_small | hnorm_large
  · let Yc : Fin n → (Fin n → ℝ) → ℝ := fun j w ↦ X j w - μ * α j
    have hYcm (j : Fin n) : Measurable (Yc j) := (hXm j).sub measurable_const
    have hYc_mean (j : Fin n) : ∫ w, Yc j w ∂P_w = 0 := by
      dsimp [Yc]
      rw [integral_sub (hX_int j) (integrable_const _), hX_mean j, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hYc2_int (j : Fin n) : Integrable (fun w ↦ (Yc j w) ^ 2) P_w :=
      Integrable.of_bound ((hYcm j).pow_const 2).aestronglyMeasurable
        (((M_supp + μ) * α j) ^ 2) (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          dsimp [Yc, X]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hα_nn j)]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (by rw [abs_of_pos hμ]; linarith [hclipM_bd (w j)])) (hα_nn j))
    have hYcij_int (i j : Fin n) : Integrable (fun w ↦ Yc i w * Yc j w) P_w := by
      have hpt : ∀ w, |Yc i w * Yc j w| ≤ ((Yc i w) ^ 2 + (Yc j w) ^ 2) / 2 := fun w ↦ by
        rw [abs_mul]; nlinarith [sq_nonneg (|Yc i w| - |Yc j w|), sq_abs (Yc i w), sq_abs (Yc j w)]
      exact Integrable.mono' (((hYc2_int i).add (hYc2_int j)).div_const 2)
        ((hYcm i).mul (hYcm j)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hpt w)
    have horthYc (i j : Fin n) (hne : i ≠ j) : ∫ w, Yc i w * Yc j w ∂P_w = 0 := by
      have hind : IndepFun (Yc i) (Yc j) P_w :=
        (hX_indep.comp (fun k x ↦ x - μ * α k) (fun _ ↦ measurable_id.sub measurable_const)
          ).indepFun hne
      rw [hind.integral_fun_mul_eq_mul_integral (hYcm i).aestronglyMeasurable
        (hYcm j).aestronglyMeasurable, hYc_mean i, zero_mul]
    let SYc : (Fin n → ℝ) → ℝ := fun w ↦ ∑ j : Fin n, Yc j w
    have hSYc2_int : Integrable (fun w ↦ (SYc w) ^ 2) P_w := by
      have hexp : (fun w ↦ (SYc w) ^ 2) = fun w ↦ ∑ i, ∑ j, Yc i w * Yc j w :=
        funext fun w ↦ by
          dsimp [SYc]
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [hexp]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hYcij_int i j
    have hSYc2_le : ∫ w, (SYc w) ^ 2 ∂P_w ≤ 5 * Real.log (n : ℝ) := by
      have hexp (w : Fin n → ℝ) : (SYc w) ^ 2 = ∑ i, ∑ j, Yc i w * Yc j w := by
        dsimp [SYc]
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hYcij_int i j]
      calc ∑ i : Fin n, ∫ w, ∑ j : Fin n, Yc i w * Yc j w ∂P_w
          = ∑ i : Fin n, ∑ j : Fin n, ∫ w, Yc i w * Yc j w ∂P_w :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hYcij_int i j
        _ = ∑ i : Fin n, (α i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i (fun j _ hji ↦ horthYc i j hji.symm) (by simp)]
            simpa [Yc, sq, ← hX_mean i] using hX_var i
        _ ≤ ∑ i : Fin n, ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * α i :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hα_bd i) (hα_nn i)
        _ = ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * ∑ i : Fin n, α i := (Finset.mul_sum _ _ _).symm
        _ ≤ ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * (√(n : ℝ) / 2) := by
            rw [hα_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsn_sq : (n : ℝ) / 2 / √(n : ℝ) = √(n : ℝ) / 2 := by
              rw [div_eq_iff hsn_pos.ne', div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le]
            exact (div_le_div_of_nonneg_right hnorm_small.le hsn_pos.le).trans_eq hsn_sq
        _ = 5 * Real.log (n : ℝ) := by field_simp; ring
    let E_band : Set (Fin n → ℝ) := {w | |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ}
    have hE_band_m : MeasurableSet E_band :=
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun j _ ↦ hXm j).sub measurable_const))
        measurable_const
    have hcheb : ((μ / 4) * √(n : ℝ)) ^ 2 * P_w.real E_band ≤ ∫ w, (SYc w) ^ 2 ∂P_w := by
      rw [← integral_indicator_one hE_band_m, ← integral_const_mul]
      refine integral_mono (((integrable_const _).indicator hE_band_m).const_mul _) hSYc2_int
        fun w ↦ ?_
      by_cases hw : w ∈ E_band
      · rw [indicator_of_mem hw, Pi.one_apply, mul_one]
        have hw' : |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ := hw
        have hmean_sum : μ * ∑ j : Fin n, α j ≤ (μ / 2) * √(n : ℝ) := by
          rw [hα_sum]
          have h1 : ‖X_mat t‖ ^ 2 / √(n : ℝ) ≤ √(n : ℝ) / 2 := by
            calc ‖X_mat t‖ ^ 2 / √(n : ℝ) ≤ ((n : ℝ) / 2) / √(n : ℝ) :=
                  div_le_div_of_nonneg_right hnorm_small.le hsn_pos.le
              _ = √(n : ℝ) / 2 := by
                  rw [div_eq_iff hsn_pos.ne', div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le]
          nlinarith
        have hτ_le_q : τ ≤ (μ / 4) * √(n : ℝ) := by
          have := (div_le_iff₀ hμ).1 hn_μ
          linarith
        have hSYc_eq : SYc w = (∑ j : Fin n, X j w) - μ * ∑ j : Fin n, α j := by
          simp [SYc, Yc, Finset.sum_sub_distrib, Finset.mul_sum]
        have hlb_X : √(n : ℝ) * μ - τ ≤ ∑ j : Fin n, X j w := by
          have := (abs_le.1 hw').1; linarith
        have hSYc_ge : (μ / 4) * √(n : ℝ) ≤ SYc w := by linarith
        exact pow_le_pow_left₀ (by positivity) hSYc_ge 2
      · rw [indicator_of_notMem hw, mul_zero]; exact sq_nonneg _
    have hp_le : P_w.real E_band ≤ (320 / μ ^ 2) * τ := by
      have hcomb := hcheb.trans hSYc2_le
      have hden_eq : ((μ / 4) * √(n : ℝ)) ^ 2 = (μ ^ 2 / 16) * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [hden_eq] at hcomb
      have h1 : P_w.real E_band ≤ (80 / μ ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hd_pos : 0 < (μ ^ 2 / 16) * (n : ℝ) := by positivity
        calc P_w.real E_band ≤ (5 * Real.log (n : ℝ)) / ((μ ^ 2 / 16) * (n : ℝ)) :=
              (le_div_iff₀' hd_pos).2 hcomb
          _ = (80 / μ ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := by field_simp; ring
      have htau_4 : Real.log (n : ℝ) / (n : ℝ) ≤ 4 * τ := by
        calc Real.log (n : ℝ) / (n : ℝ)
            ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hln_le_4n4 hn_pos.le
          _ = 4 * (n : ℝ) ^ (-3 / 4 : ℝ) := by
              rw [mul_div_assoc]
              congr 1
              conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_sub hn_pos]
              norm_num
          _ ≤ 4 * τ := by
              dsimp [τ]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by norm_num))
                (by norm_num)
      calc P_w.real E_band
          ≤ (80 / μ ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := h1
        _ ≤ (80 / μ ^ 2) * (4 * τ) :=
            mul_le_mul_of_nonneg_left htau_4 (by positivity)
        _ = (320 / μ ^ 2) * τ := by ring
    exact hp_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ_pos.le)
  · set V : ℝ := ∑ j : Fin n, ∫ w, (X j w - ∫ w', X j w' ∂P_w) ^ 2 ∂P_w
    have hV_sum : V = ∑ j : Fin n, (α j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ hX_var j
    have hV_lb : 1 / 4 ≤ V := by
      have hcs := sq_sum_le_card_mul_sum_sq' α
      have hsum_lb : √(n : ℝ) / 2 ≤ ∑ j : Fin n, α j := by
        rw [hα_sum]
        calc √(n : ℝ) / 2 = ((n : ℝ) / 2) / √(n : ℝ) := by
              symm
              rw [div_eq_iff hsn_pos.ne', div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le]
          _ ≤ ‖X_mat t‖ ^ 2 / √(n : ℝ) := div_le_div_of_nonneg_right hnorm_large hsn_pos.le
      have hsq_lb : (n : ℝ) / 4 ≤ (∑ j : Fin n, α j) ^ 2 := by
        calc (n : ℝ) / 4 = (√(n : ℝ) / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt hn_pos.le]; ring
          _ ≤ (∑ j : Fin n, α j) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_lb 2
      rw [hV_sum]
      nlinarith
    have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV_lb
    have hX_cube (j : Fin n) : Integrable (fun w ↦ |X j w - ∫ w', X j w' ∂P_w| ^ 3) P_w := by
      have hm_c : Measurable (fun w : Fin n → ℝ ↦ |X j w - ∫ w', X j w' ∂P_w| ^ 3) :=
        (continuous_abs.measurable.comp ((hXm j).sub measurable_const)).pow_const 3
      exact Integrable.of_bound hm_c.aestronglyMeasurable
        (((M_supp + μ) * α j) ^ 3) (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3), hX_mean j]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
          dsimp [X]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hα_nn j)]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (by rw [abs_of_pos hμ]; linarith [hclipM_bd (w j)])) (hα_nn j))
    have hcube_sum_ub : ∑ j : Fin n, ∫ w, |X j w - ∫ w', X j w' ∂P_w| ^ 3 ∂P_w ≤
        (M_supp + μ) ^ 3 * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * V := by
      calc ∑ j : Fin n, ∫ w, |X j w - ∫ w', X j w' ∂P_w| ^ 3 ∂P_w
          ≤ ∑ j : Fin n, (M_supp + μ) ^ 3 * (α j) ^ 3 := Finset.sum_le_sum fun j _ ↦ by
            refine (integral_mono (hX_cube j) (integrable_const ((M_supp + μ) ^ 3 * (α j) ^ 3))
              fun w ↦ ?_).trans_eq (by simp)
            rw [hX_mean j, ← mul_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
            dsimp [X]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hα_nn j)]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by rw [abs_of_pos hμ]; linarith [hclipM_bd (w j)])) (hα_nn j)
        _ ≤ ∑ j : Fin n,
              (M_supp + μ) ^ 3 * (((10 * Real.log (n : ℝ)) / √(n : ℝ)) * (α j) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hα_bd j) (sq_nonneg _))
              (by positivity)
        _ = (M_supp + μ) ^ 3 * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * V := by
            rw [hV_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbe_err_ub :
        20536 * (∑ j : Fin n, ∫ w, |X j w - ∫ w', X j w' ∂P_w| ^ 3 ∂P_w) / V ^ (3 / 2 : ℝ) ≤
          1642880 * (M_supp + μ) ^ 3 * τ := by
      have hV_rpow : (1 / 2 : ℝ) * V ≤ V ^ (3 / 2 : ℝ) := by
        have h1 : V ^ (3 / 2 : ℝ) = V * √V := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have hsV : 1 / 2 ≤ √V := by rw [Real.le_sqrt (by norm_num) hV_pos.le]; linarith
        rw [h1]; nlinarith
      calc 20536 * (∑ j : Fin n, ∫ w, |X j w - ∫ w', X j w' ∂P_w| ^ 3 ∂P_w) / V ^ (3 / 2 : ℝ)
          ≤ 20536 * ((M_supp + μ) ^ 3 * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) * V) /
              ((1 / 2 : ℝ) * V) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hcube_sum_ub (by norm_num))
              (by positivity) hV_rpow
        _ = 410720 * (M_supp + μ) ^ 3 * (Real.log (n : ℝ) / √(n : ℝ)) := by
            have hV0 : V ≠ 0 := hV_pos.ne'
            field_simp; ring
        _ ≤ 410720 * (M_supp + μ) ^ 3 * ((4 * (n : ℝ) ^ (1 / 4 : ℝ)) / √(n : ℝ)) := by
            gcongr
        _ = 1642880 * (M_supp + μ) ^ 3 * τ := by
            dsimp [τ]
            have hdiv_rpow : (n : ℝ) ^ (1 / 4 : ℝ) / √(n : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
              norm_num
            calc 410720 * (M_supp + μ) ^ 3 * ((4 * (n : ℝ) ^ (1 / 4 : ℝ)) / √(n : ℝ))
                = 1642880 * (M_supp + μ) ^ 3 * ((n : ℝ) ^ (1 / 4 : ℝ) / √(n : ℝ)) := by ring
              _ = 1642880 * (M_supp + μ) ^ 3 * (n : ℝ) ^ (-1 / 4 : ℝ) := by rw [hdiv_rpow]
    let z₁ : ℝ := √(n : ℝ) * μ + τ
    let z₂ : ℝ := √(n : ℝ) * μ - 2 * τ
    have hbe1 := (berry_esseen (fun j ↦ (hXm j).aemeasurable) hX_indep hX_int hX_cube hV_pos z₁)
      |>.trans hbe_err_ub
    have hbe2 := (berry_esseen (fun j ↦ (hXm j).aemeasurable) hX_indep hX_int hX_cube hV_pos z₂)
      |>.trans hbe_err_ub
    set M_tot := ∑ j : Fin n, ∫ w', X j w' ∂P_w
    set G_m := gaussianReal M_tot ⟨V, hV_pos.le⟩
    have hgauss_gap : G_m.real (Iic z₁) - G_m.real (Iic z₂) ≤ 6 * τ := by
      have hadd : z₁ = z₂ + 3 * τ := by dsimp [z₁, z₂]; ring
      rw [hadd]
      have hv_ne : (⟨V, hV_pos.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ hV_pos.ne' (congrArg NNReal.toReal h)
      have hlip := gaussianReal_real_Iic_add_le M_tot z₂ hv_ne (by positivity : (0 : ℝ) ≤ 3 * τ)
      have hden_ge : (1 / 2 : ℝ) ≤ √(2 * π * V) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hdiv_le : (3 * τ) / √(2 * π * ((⟨V, hV_pos.le⟩ : ℝ≥0) : ℝ)) ≤ 6 * τ := by
        calc (3 * τ) / √(2 * π * V) ≤ (3 * τ) / (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = 6 * τ := by ring
      exact (sub_le_iff_le_add'.2 hlip).trans hdiv_le
    have hdiff_sub : {w : Fin n → ℝ | |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ} ⊆
        {w | ∑ j : Fin n, X j w ≤ z₁} \ {w | ∑ j : Fin n, X j w ≤ z₂} := fun w hw ↦ by
      have hw' : |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ := hw
      obtain ⟨hl, hu⟩ := abs_le.1 hw'
      exact ⟨by dsimp [z₁]; linarith, fun hle ↦ by
        have hle' : ∑ j : Fin n, X j w ≤ z₂ := hle
        dsimp [z₂] at hle'; linarith⟩
    have hm_z2 : MeasurableSet {w : Fin n → ℝ | ∑ j : Fin n, X j w ≤ z₂} :=
      measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hXm j) measurable_const
    have hsub_z21 : {w : Fin n → ℝ | ∑ j : Fin n, X j w ≤ z₂} ⊆
        {w | ∑ j : Fin n, X j w ≤ z₁} := fun w hw ↦ by
      have hw' : ∑ j : Fin n, X j w ≤ z₂ := hw
      exact hw'.trans (by dsimp [z₁, z₂]; linarith)
    have hprob_diff :
        P_w.real ({w | ∑ j : Fin n, X j w ≤ z₁} \ {w | ∑ j : Fin n, X j w ≤ z₂}) =
          P_w.real {w | ∑ j : Fin n, X j w ≤ z₁} - P_w.real {w | ∑ j : Fin n, X j w ≤ z₂} := by
      have hu : {w : Fin n → ℝ | ∑ j : Fin n, X j w ≤ z₁} =
          ({w | ∑ j : Fin n, X j w ≤ z₁} \ {w | ∑ j : Fin n, X j w ≤ z₂}) ∪
            {w | ∑ j : Fin n, X j w ≤ z₂} := Set.sdiff_union_of_subset hsub_z21 |>.symm
      have hun_add : P_w.real (({w | ∑ j : Fin n, X j w ≤ z₁} \ {w | ∑ j : Fin n, X j w ≤ z₂}) ∪
            {w | ∑ j : Fin n, X j w ≤ z₂}) =
          P_w.real ({w | ∑ j : Fin n, X j w ≤ z₁} \ {w | ∑ j : Fin n, X j w ≤ z₂}) +
            P_w.real {w | ∑ j : Fin n, X j w ≤ z₂} := by
        simp only [measureReal_def, measure_union disjoint_sdiff_left hm_z2,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      conv_rhs => rw [hu, hun_add]
      ring
    have hub_band : P_w.real {w | |(∑ j : Fin n, X j w) - √(n : ℝ) * μ| ≤ τ} ≤
        (6 + 3285760 * (M_supp + μ) ^ 3) * τ := by
      have h1 := (measureReal_mono hdiff_sub).trans_eq hprob_diff
      have hb1_hi := (abs_le.1 hbe1).2
      have hb2_lo := (abs_le.1 hbe2).1
      linarith
    exact hub_band.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ_pos.le)

end Papers.arxiv_2410_17958
