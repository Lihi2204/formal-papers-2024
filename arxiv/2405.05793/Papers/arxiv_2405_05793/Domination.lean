module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Conditioning
public import Papers.arxiv_2405_05793.ShiftedGeometric

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Domination, $\lambda_n \to 0$ a.s., and Superlinear Growth

This module formalizes Section 3 of `arXiv:2405.05793v1`, establishing
conditional lower and upper stochastic domination of the renewal covering gaps
$P_{k+1} - P_k$ by i.i.d. shifted geometric random variables, almost sure convergence
$\lambda_n \to 0$, and almost sure superlinear growth $P_n > C n$ eventually for every $C > 0$.

## Main declarations

* `prob_lam_le_and_sum_gaps_ge_le`, `isStochasticallyDominated_ind_sum_gaps`: lower stochastic
  domination $\mathbf{1}\{\lambda_m \le p\} \sum_{k=m}^{m+n} (P_{k+1} - P_k) \succeq_{\mathrm{est}}
  \mathbf{1}\{\lambda_m \le p\} \sum_{k=m}^{m+n} G_k$ for all $m \ge 1$, $n \ge 0$, and
  $p \in [0, 1]$.
* `prob_lam_ge_and_sum_gaps_ge_le`: non-circular finite-horizon upper bound
  $\mathbb{P}(\lambda_n \ge p,\, \sum_{k=1}^n (P_{k+1} - P_k) \ge x) \le
  \mathbb{P}(\sum_{k=1}^n G_k \ge x)$ for $p \ne 0$.
* `prob_forall_le_lam_eq_zero`, `tendsto_lamReal_zero_ae`: proof that
  $\mathbb{P}(\forall k,\, p \le \lambda_k) = 0$ for every $p \ne 0$ and $\lambda_n \to 0$ a.s.
* `isStochasticallyDominated_ind_forall_ge_sum_gaps`: upper domination on
  $\{\forall k,\, p \le \lambda_k\}$ for $p \ne 0$.
* `eventually_linear_lt_P_ae`, `prob_eventually_linear_lt_P_eq_one`,
  `probReal_eventually_linear_lt_P_eq_one`: superlinear growth $P_n > C n$ eventually a.s. for
  every $C > 0$.

## Source correspondence

* `arXiv:2405.05793v1`, `\label{Lem:estocdomsequence}` (`main.tex`, lines 182–186):
  `prob_lam_le_and_sum_gaps_ge_le`, `isStochasticallyDominated_ind_sum_gaps`.
* `arXiv:2405.05793v1`, `\label{Lem:estocdomsequence2}` (`main.tex`, lines 220–225):
  `isStochasticallyDominated_ind_forall_ge_sum_gaps` (proved for $p \ne 0$, avoiding circularity
  with `\label{Lem:lambdatozero}` via the finite-horizon bound `prob_lam_ge_and_sum_gaps_ge_le`).
* `arXiv:2405.05793v1`, `\label{Lem:lambdatozero}` (`main.tex`, lines 238–263):
  `prob_forall_le_lam_eq_zero`, `tendsto_lamReal_zero_ae`.
* `arXiv:2405.05793v1`, `\label{lem:Pnmaiorquelinear}` (`main.tex`, lines 265–290):
  `eventually_linear_lt_P_ae`, `prob_eventually_linear_lt_P_eq_one`,
  `probReal_eventually_linear_lt_P_eq_one`.

## Formalization Notes

* In `main.tex`, `\label{lem:Pnmaiorquelinear}` (lines 275–285) takes $p = 1/(2C)$, which exceeds
  $1$ when $0 < C < 1/2$; the formalization chooses $0 < p \le \min(1/2, 1/(3C))$ and applies
  stochastic domination at $x = (2/3) n / p$ to cover every $C > 0$ uniformly.
* In `main.tex`, lines 206–209 contain minor index typos ($\Gamma_m^{n+1}$ for $\Gamma_m^n$ and
  $a_{m+n-1}$ for $a_{m+n}$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Measurability, Independence, and Path Helpers -/

section Helpers

private lemma measurableSet_lam_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (m : ℕ) (p : unitInterval) :
    MeasurableSet {ω | lam P m ω ≤ p} := by
  have heq : {ω | lam P m ω ≤ p} = lamReal P m ⁻¹' Iic (p : ℝ) := by
    ext ω
    simp [lamReal_def, Subtype.coe_le_coe]
  rw [heq]
  exact (hP.measurable_lamReal m) measurableSet_Iic

private lemma measurableSet_le_lam {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (p : unitInterval) (n : ℕ) :
    MeasurableSet {ω | p ≤ lam P n ω} := by
  have heq : {ω | p ≤ lam P n ω} = lamReal P n ⁻¹' Ici (p : ℝ) := by
    ext ω
    simp [lamReal_def, Subtype.coe_le_coe]
  rw [heq]
  exact (hP.measurable_lamReal n) measurableSet_Ici

private lemma measurableSet_forall_le_lam {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (p : unitInterval) :
    MeasurableSet {ω | ∀ k : ℕ, p ≤ lam P k ω} := by
  have heq : {ω | ∀ k : ℕ, p ≤ lam P k ω} = ⋂ k : ℕ, {ω | p ≤ lam P k ω} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ measurableSet_le_lam hP p k

private lemma measurable_sum_gaps {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Measurable fun ω ↦ ∑ k ∈ Finset.Icc m n, ((P (k + 1) ω - P k ω : ℕ) : ℝ) := by
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  have hk1 : 1 ≤ k := hm.trans (Finset.mem_Icc.mp hk).1
  exact Measurable.of_discrete.comp ((hP.measurable (k + 1) (by omega)).sub (hP.measurable k hk1))

private lemma aemeasurable_sum_G {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {p : unitInterval} {G : ℕ → Ω' → ℕ}
    (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν) (s : Finset ℕ) :
    AEMeasurable (fun ω' ↦ ∑ k ∈ s, (G k ω' : ℝ)) ν := by
  let Gm : ℕ → Ω' → ℕ := fun k ↦ (hG_law k).aemeasurable.mk (G k)
  have hGm_meas : ∀ k, Measurable (Gm k) := fun k ↦ (hG_law k).aemeasurable.measurable_mk
  have hGm_ae : ∀ k, G k =ᵐ[ν] Gm k := fun k ↦ (hG_law k).aemeasurable.ae_eq_mk
  have hs_meas : Measurable fun ω' ↦ ∑ k ∈ s, (Gm k ω' : ℝ) :=
    Finset.measurable_sum _ fun k _ ↦ Measurable.of_discrete.comp (hGm_meas k)
  refine hs_meas.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr hGm_ae] with ω' hω'
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hω' k]

private lemma lamPrefix_extendPrefix_prefixVec_of_le {Ω : Type*} (P : ℕ → Ω → ℕ)
    {m N : ℕ} (hmN : m ≤ N) (ω : Ω) :
    lamPrefix m (extendPrefix (prefixVec P N ω)) = lam P m ω := by
  rw [lam_def]
  refine lamPrefix_congr fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  rw [extendPrefix_apply _ hk'.1 (hk'.2.trans hmN), prefixVec_apply, Nat.sub_add_cancel hk'.1]

private lemma extendPrefix_prefixVec_eq {Ω : Type*} (P : ℕ → Ω → ℕ)
    {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (ω : Ω) :
    extendPrefix (prefixVec P N ω) k = P k ω := by
  rw [extendPrefix_apply _ hk1 hkN, prefixVec_apply, Nat.sub_add_cancel hk1]

private lemma lintegral_tail_sum_ge_eq_prob_add {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {p : unitInterval} {G : ℕ → Ω' → ℕ}
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    (s : Finset ℕ) {N : ℕ} (hN : N ∉ s) (x : ℝ) :
    ∫⁻ ω', ν {ω'' | x - (G N ω' : ℝ) ≤ ∑ k ∈ s, (G k ω'' : ℝ)} ∂ν =
      ν {ω' | x ≤ (∑ k ∈ s, (G k ω' : ℝ)) + (G N ω' : ℝ)} := by
  let S : Ω' → ℝ := fun ω'' ↦ ∑ k ∈ s, (G k ω'' : ℝ)
  have hS_meas : AEMeasurable S ν := aemeasurable_sum_G hG_law s
  have hGN_meas : AEMeasurable (G N) ν := (hG_law N).aemeasurable
  have hdisj : Disjoint ({N} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr hN
  have hind_fin := hG_indep.indepFun_finset₀ {N} s hdisj fun k ↦ (hG_law k).aemeasurable
  have hind : IndepFun (G N) S ν := by
    have hφ_meas : Measurable (fun f : ({N} : Finset ℕ) → ℕ ↦
        f ⟨N, Finset.mem_singleton_self N⟩) :=
      measurable_pi_apply (⟨N, Finset.mem_singleton_self N⟩ : ({N} : Finset ℕ))
    have hcomp := hind_fin.comp
      (φ := fun f : ({N} : Finset ℕ) → ℕ ↦ f ⟨N, Finset.mem_singleton_self N⟩)
      (ψ := fun f : s → ℕ ↦ ∑ i : s, (f i : ℝ))
      hφ_meas
      (Finset.measurable_sum _ fun i _ ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
    refine hcomp.congr (.of_forall fun _ ↦ rfl) (.of_forall fun ω'' ↦ ?_)
    dsimp [S]
    exact Finset.sum_coe_sort s fun k ↦ (G k ω'' : ℝ)
  let U : Set (ℕ × ℝ) := {z | x ≤ z.2 + (z.1 : ℝ)}
  have hU_meas : MeasurableSet U :=
    measurableSet_le measurable_const
      (measurable_snd.add (Measurable.of_discrete.comp measurable_fst))
  have hmap_pair :
      ν {ω' | x ≤ S ω' + (G N ω' : ℝ)} = (ν.map (fun ω' ↦ (G N ω', S ω'))) U := by
    rw [Measure.map_apply_of_aemeasurable (hGN_meas.prodMk hS_meas) hU_meas]
    rfl
  rw [hmap_pair, hind.map_prod_eq_prod_map_map hGN_meas hS_meas, Measure.prod_apply hU_meas,
    lintegral_map' (Measurable.of_discrete.aemeasurable) hGN_meas]
  refine lintegral_congr fun ω' ↦ ?_
  have hslice : Prod.mk (G N ω') ⁻¹' U = Ici (x - (G N ω' : ℝ)) := by
    ext r
    simp only [mem_preimage, mem_Ici, U, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hslice, Measure.map_apply_of_aemeasurable hS_meas measurableSet_Ici]
  rfl

private lemma sum_Icc_gaps_eq_sub_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ {m : ℕ}, 1 ≤ m → ∀ n : ℕ,
      P (m + n + 1) ω = P m ω + ∑ k ∈ Finset.Icc m (m + n), (P (k + 1) ω - P k ω) := by
  filter_upwards [hP.strictMono_all_ae] with ω hstep m hm n
  induction n with
  | zero =>
    have hlt := hstep m hm
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    omega
  | succ n ih =>
    rw [show m + (n + 1) = m + n + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : m ≤ m + n + 1)]
    have hlt := hstep (m + n + 1) (by omega)
    omega

private lemma ae_eventually_not_of_measureReal_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω} {I : ℝ} (hI : 0 < I)
    (hE : ∀ n : ℕ, μ.real (E n) ≤ 2 * Real.exp (-(n : ℝ) * I)) :
    ∀ᵐ ω ∂μ, ∃ n₀ : ℕ, ∀ n > n₀, ω ∉ E n := by
  have hsum_real : Summable fun n : ℕ ↦ 2 * Real.exp (-I) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos (-I)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hI))).mul_left 2
  have hle : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (2 * Real.exp (-I) ^ n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n)), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ((hE n).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have hne_top : (∑' n : ℕ, μ (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hne_top] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨n₀, hn₀⟩ := hω
  exact ⟨n₀, fun n hn ↦ hn₀ n hn.le⟩

end Helpers

/-! ### 2. Lower Stochastic Domination (`Lem:estocdomsequence`) -/

section LowerDomination

private lemma measure_lam_le_and_sum_gaps_ge_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} {G : ℕ → Ω' → ℕ} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x : ℝ) :
    μ {ω | lam P m ω ≤ p} *
        ν {ω' | x ≤ ∑ k ∈ Finset.Icc m (m + n), (G k ω' : ℝ)} ≤
      μ {ω | lam P m ω ≤ p ∧
        x ≤ ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} := by
  classical
  have := hP.isProbabilityMeasure
  rcases eq_or_ne p 0 with rfl | hp
  · have hnull : μ {ω | lam P m ω ≤ 0} = 0 := by
      refine measure_mono_null (fun ω (hle : lam P m ω ≤ 0) ↦ ?_) (ae_iff.mp hP.lamReal_pos_ae)
      intro hpos
      have hm_pos := hpos m
      rw [lamReal_def] at hm_pos
      exact (not_le_of_gt hm_pos) (by simpa [Set.Icc.coe_zero] using Subtype.coe_le_coe.mpr hle)
    rw [hnull, zero_mul]
    exact zero_le
  · induction n generalizing x with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      let Gm : Ω' → ℕ := (hG_law m).aemeasurable.mk (G m)
      have hGm_meas : Measurable Gm := (hG_law m).aemeasurable.measurable_mk
      have hGm_ae : G m =ᵐ[ν] Gm := (hG_law m).aemeasurable.ae_eq_mk
      have hGm_law : HasLaw Gm (shiftedGeometricMeasure p) ν := (hG_law m).congr hGm_ae.symm
      let F : (Fin m → ℕ) → ℕ → ℝ≥0∞ := fun v j ↦
        if lamPrefix m (extendPrefix v) ≤ p ∧ x ≤ (j : ℝ) then 1 else 0
      have hLHS_set :
          {ω | lam P m ω ≤ p ∧ x ≤ ((P (m + 1) ω - P m ω : ℕ) : ℝ)} =
            {ω | lam P m ω ≤ p} ∩ {ω | x ≤ ((P (m + 1) ω - P m ω : ℕ) : ℝ)} := by
        ext ω; simp
      have hLHS_meas :
          MeasurableSet {ω | lam P m ω ≤ p ∧ x ≤ ((P (m + 1) ω - P m ω : ℕ) : ℝ)} := by
        rw [hLHS_set]
        exact (measurableSet_lam_le hP m p).inter (measurableSet_le measurable_const
          (Measurable.of_discrete.comp
            ((hP.measurable (m + 1) (by omega)).sub (hP.measurable m hm))))
      have hF_eval : (fun ω ↦ F (prefixVec P m ω) (P (m + 1) ω - P m ω)) =
          {ω | lam P m ω ≤ p ∧ x ≤ ((P (m + 1) ω - P m ω : ℕ) : ℝ)}.indicator 1 := by
        ext ω
        simp only [F, lamPrefix_extendPrefix, indicator_apply, Pi.one_apply, mem_ofPred_eq]
      rw [← lintegral_indicator_one hLHS_meas, ← hF_eval, lintegral_prefix_gap_eq hP hm F]
      have hG_eq : ν {ω' | x ≤ (G m ω' : ℝ)} = ν {ω' | x ≤ (Gm ω' : ℝ)} := by
        refine measure_congr ?_
        filter_upwards [hGm_ae] with ω' hω'
        simp [hω']
      have hinner : ∀ᵐ ω ∂μ,
          {ω | lam P m ω ≤ p}.indicator (fun _ ↦ ν {ω' | x ≤ (Gm ω' : ℝ)}) ω ≤
            ∫⁻ j : ℕ, F (prefixVec P m ω) j ∂shiftedGeometricMeasure (lam P m ω) := by
        filter_upwards [hP.lamReal_pos_ae] with ω hpos
        by_cases hlam : lam P m ω ≤ p
        · rw [indicator_of_mem hlam]
          have hm_pos : 0 < (lam P m ω : ℝ) := by
            have := hpos m
            rwa [lamReal_def] at this
          have hdom := isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le hm_pos hlam
          have htail := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici x)
          rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
            Measure.map_apply Measurable.of_discrete measurableSet_Ici,
            ← hGm_law.map_eq, Measure.map_apply hGm_meas MeasurableSet.of_discrete] at htail
          have hF_ind : (fun j : ℕ ↦ F (prefixVec P m ω) j) =
              ((Nat.cast : ℕ → ℝ) ⁻¹' Ici x).indicator 1 := by
            ext j
            simp only [F, lamPrefix_extendPrefix, hlam, true_and, indicator_apply, Pi.one_apply,
              mem_preimage, mem_Ici]
          rw [hF_ind, lintegral_indicator_one MeasurableSet.of_discrete]
          exact htail
        · rw [indicator_of_notMem hlam]
          exact zero_le
      calc μ {ω | lam P m ω ≤ p} * ν {ω' | x ≤ (G m ω' : ℝ)}
          = μ {ω | lam P m ω ≤ p} * ν {ω' | x ≤ (Gm ω' : ℝ)} := by rw [hG_eq]
        _ = ∫⁻ ω, {ω | lam P m ω ≤ p}.indicator
              (fun _ ↦ ν {ω' | x ≤ (Gm ω' : ℝ)}) ω ∂μ := by
              rw [lintegral_indicator (measurableSet_lam_le hP m p), setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω, ∫⁻ j : ℕ, F (prefixVec P m ω) j ∂shiftedGeometricMeasure (lam P m ω) ∂μ :=
            lintegral_mono_ae hinner
    | succ n ih =>
      let N : ℕ := m + n + 1
      let GmN : Ω' → ℕ := (hG_law N).aemeasurable.mk (G N)
      have hGmN_meas : Measurable GmN := (hG_law N).aemeasurable.measurable_mk
      have hGmN_ae : G N =ᵐ[ν] GmN := (hG_law N).aemeasurable.ae_eq_mk
      have hGmN_law : HasLaw GmN (shiftedGeometricMeasure p) ν := (hG_law N).congr hGmN_ae.symm
      let S_P : Ω → ℝ := fun ω ↦
        ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ)
      let S_G : Ω' → ℝ := fun ω' ↦ ∑ k ∈ Finset.Icc m (m + n), (G k ω' : ℝ)
      let S_pref : (Fin N → ℕ) → ℝ := fun v ↦
        ∑ k ∈ Finset.Icc m (m + n), ((extendPrefix v (k + 1) - extendPrefix v k : ℕ) : ℝ)
      let F : (Fin N → ℕ) → ℕ → ℝ≥0∞ := fun v j ↦
        if lamPrefix m (extendPrefix v) ≤ p ∧ x ≤ S_pref v + (j : ℝ) then 1 else 0
      have hSP_meas : Measurable S_P := measurable_sum_gaps hP hm (m + n)
      have hSP_eq : ∀ ω, S_pref (prefixVec P N ω) = S_P ω := fun ω ↦ by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        rw [extendPrefix_prefixVec_eq P (by omega) (by omega) ω,
          extendPrefix_prefixVec_eq P (hm.trans hk'.1) (by omega) ω]
      have hsum_P : ∀ ω,
          ∑ k ∈ Finset.Icc m (m + (n + 1)), ((P (k + 1) ω - P k ω : ℕ) : ℝ) =
            S_P ω + ((P (N + 1) ω - P N ω : ℕ) : ℝ) := fun ω ↦ by
        rw [show m + (n + 1) = N by rfl, Finset.sum_Icc_succ_top (by omega : m ≤ N)]
      have hsum_G : ∀ ω',
          ∑ k ∈ Finset.Icc m (m + (n + 1)), (G k ω' : ℝ) = S_G ω' + (G N ω' : ℝ) := fun ω' ↦ by
        rw [show m + (n + 1) = N by rfl, Finset.sum_Icc_succ_top (by omega : m ≤ N)]
      have hLHS_meas : MeasurableSet
          {ω | lam P m ω ≤ p ∧
            x ≤ ∑ k ∈ Finset.Icc m (m + (n + 1)), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} :=
        (measurableSet_lam_le hP m p).inter
          (measurableSet_le measurable_const (measurable_sum_gaps hP hm (m + (n + 1))))
      have hF_eval : (fun ω ↦ F (prefixVec P N ω) (P (N + 1) ω - P N ω)) =
          {ω | lam P m ω ≤ p ∧
            x ≤ ∑ k ∈ Finset.Icc m (m + (n + 1)), ((P (k + 1) ω - P k ω : ℕ) : ℝ)}.indicator
            1 := by
        ext ω
        simp only [F, lamPrefix_extendPrefix_prefixVec_of_le P (by omega : m ≤ N) ω, hSP_eq ω,
          ← hsum_P ω, indicator_apply, Pi.one_apply, mem_ofPred_eq]
      let K : Ω → Ω' → ℝ≥0∞ := fun ω ω' ↦
        if lam P m ω ≤ p ∧ x - (GmN ω' : ℝ) ≤ S_P ω then 1 else 0
      have hK_meas : Measurable (Function.uncurry K) := by
        refine Measurable.ite ?_ measurable_const measurable_const
        have hcond1 : MeasurableSet {z : Ω × Ω' | lam P m z.1 ≤ p} :=
          (measurableSet_lam_le hP m p).preimage measurable_fst
        have hcond2 : MeasurableSet {z : Ω × Ω' | x - (GmN z.2 : ℝ) ≤ S_P z.1} :=
          measurableSet_le
            (measurable_const.sub ((Measurable.of_discrete.comp hGmN_meas).comp measurable_snd))
            (hSP_meas.comp measurable_fst)
        exact hcond1.inter hcond2
      have hinner : ∀ᵐ ω ∂μ,
          (∫⁻ ω', K ω ω' ∂ν) ≤
            ∫⁻ j : ℕ, F (prefixVec P N ω) j ∂shiftedGeometricMeasure (lam P N ω) := by
        filter_upwards [hP.lamReal_pos_ae] with ω hpos
        by_cases hlam : lam P m ω ≤ p
        · have hlamN_le : lam P N ω ≤ lam P m ω :=
            Subtype.coe_le_coe.mp
              (by simpa only [lamReal_def] using lamReal_antitone P ω (by omega : m ≤ N))
          have hlamN : lam P N ω ≤ p := hlamN_le.trans hlam
          have hN_pos : 0 < (lam P N ω : ℝ) := by
            have := hpos N
            rwa [lamReal_def] at this
          have hdom := isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le hN_pos hlamN
          have htail := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (x - S_P ω))
          rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
            Measure.map_apply Measurable.of_discrete measurableSet_Ici,
            ← hGmN_law.map_eq, Measure.map_apply hGmN_meas MeasurableSet.of_discrete] at htail
          have hF_ind : (fun j : ℕ ↦ F (prefixVec P N ω) j) =
              ((Nat.cast : ℕ → ℝ) ⁻¹' Ici (x - S_P ω)).indicator 1 := by
            ext j
            simp only [F, lamPrefix_extendPrefix_prefixVec_of_le P (by omega : m ≤ N) ω,
              hSP_eq ω, hlam, true_and, indicator_apply, Pi.one_apply, mem_preimage, mem_Ici,
              sub_le_iff_le_add']
          have hK_ind : K ω = (GmN ⁻¹' ((Nat.cast : ℕ → ℝ) ⁻¹' Ici (x - S_P ω))).indicator 1 := by
            ext ω'
            simp only [K, hlam, true_and, indicator_apply, Pi.one_apply, mem_preimage, mem_Ici,
              sub_le_comm]
          rw [hF_ind, lintegral_indicator_one MeasurableSet.of_discrete, hK_ind,
            lintegral_indicator_one (hGmN_meas MeasurableSet.of_discrete)]
          exact htail
        · simp [K, hlam]
      have hswap : (∫⁻ ω, ∫⁻ ω', K ω ω' ∂ν ∂μ) = ∫⁻ ω', ∫⁻ ω, K ω ω' ∂μ ∂ν :=
        lintegral_lintegral_swap hK_meas.aemeasurable
      have hK_slice : ∀ ω', (∫⁻ ω, K ω ω' ∂μ) =
          μ {ω | lam P m ω ≤ p ∧ x - (GmN ω' : ℝ) ≤ S_P ω} := fun ω' ↦ by
        have hslice_set : MeasurableSet {ω | lam P m ω ≤ p ∧ x - (GmN ω' : ℝ) ≤ S_P ω} :=
          (measurableSet_lam_le hP m p).inter (measurableSet_le measurable_const hSP_meas)
        have hK_eq : (fun ω ↦ K ω ω') =
            {ω | lam P m ω ≤ p ∧ x - (GmN ω' : ℝ) ≤ S_P ω}.indicator 1 := by
          ext ω
          simp only [K, indicator_apply, Pi.one_apply, mem_ofPred_eq]
        rw [hK_eq, lintegral_indicator_one hslice_set]
      have hN_not_mem : N ∉ Finset.Icc m (m + n) := by
        simp [N]
      calc μ {ω | lam P m ω ≤ p} *
            ν {ω' | x ≤ ∑ k ∈ Finset.Icc m (m + (n + 1)), (G k ω' : ℝ)}
          = μ {ω | lam P m ω ≤ p} * ν {ω' | x ≤ S_G ω' + (G N ω' : ℝ)} := by
              congr 2; ext ω'; simp [S_G, hsum_G]
        _ = μ {ω | lam P m ω ≤ p} * ∫⁻ ω', ν {ω'' | x - (G N ω' : ℝ) ≤ S_G ω''} ∂ν := by
              rw [lintegral_tail_sum_ge_eq_prob_add hG_indep hG_law _ hN_not_mem x]
        _ = μ {ω | lam P m ω ≤ p} * ∫⁻ ω', ν {ω'' | x - (GmN ω' : ℝ) ≤ S_G ω''} ∂ν := by
              congr 1
              refine lintegral_congr_ae ?_
              filter_upwards [hGmN_ae] with ω' hω'
              simp [hω']
        _ = ∫⁻ ω', μ {ω | lam P m ω ≤ p} * ν {ω'' | x - (GmN ω' : ℝ) ≤ S_G ω''} ∂ν :=
              (lintegral_const_mul _
                ((Measurable.of_discrete
                  (f := fun j : ℕ ↦ ν {ω'' | x - (j : ℝ) ≤ S_G ω''})).comp hGmN_meas)).symm
        _ ≤ ∫⁻ ω', μ {ω | lam P m ω ≤ p ∧ x - (GmN ω' : ℝ) ≤ S_P ω} ∂ν :=
              lintegral_mono fun ω' ↦ ih (x - (GmN ω' : ℝ))
        _ = ∫⁻ ω, ∫⁻ ω', K ω ω' ∂ν ∂μ := by
              simp_rw [← hK_slice]
              exact hswap.symm
        _ ≤ ∫⁻ ω, ∫⁻ j : ℕ, F (prefixVec P N ω) j ∂shiftedGeometricMeasure (lam P N ω) ∂μ :=
              lintegral_mono_ae hinner
        _ = μ {ω | lam P m ω ≤ p ∧
              x ≤ ∑ k ∈ Finset.Icc m (m + (n + 1)), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} := by
              rw [← lintegral_prefix_gap_eq hP (by omega : 1 ≤ N) F, hF_eval,
                lintegral_indicator_one hLHS_meas]

/-- **Conditional lower stochastic domination** in probability
form: for `m ≥ 1`, `n : ℕ`, `p : unitInterval`, and an i.i.d. sequence
`G_k ~ shiftedGeometricMeasure p`,
$$\mathbb{P}(\lambda_m \le p) \mathbb{P}\!\left(\sum_{k=m}^{m+n} G_k \ge x\right) \le
  \mathbb{P}\!\left(\lambda_m \le p,\, \sum_{k=m}^{m+n} (P_{k+1} - P_k) \ge x\right).$$ -/
theorem prob_lam_le_and_sum_gaps_ge_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} {G : ℕ → Ω' → ℕ} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x : ℝ) :
    μ.real {ω | lam P m ω ≤ p} *
        ν.real {ω' | x ≤ ∑ k ∈ Finset.Icc m (m + n), (G k ω' : ℝ)} ≤
      μ.real {ω | lam P m ω ≤ p ∧
        x ≤ ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} := by
  have := hP.isProbabilityMeasure
  have h := measure_lam_le_and_sum_gaps_ge_le hP hG_indep hG_law hm n x
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ _) h
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using htoReal

/-- **Conditional lower stochastic domination** in
`IsStochasticallyDominated` form on the product space `(μ.prod ν)`:
$$\mathbf{1}\{\lambda_m \le p\} \sum_{k=m}^{m+n} (P_{k+1} - P_k) \succeq_{\mathrm{est}}
  \mathbf{1}\{\lambda_m \le p\} \sum_{k=m}^{m+n} G_k.$$ -/
theorem isStochasticallyDominated_ind_sum_gaps
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} {G : ℕ → Ω' → ℕ} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    IsStochasticallyDominated
      ((μ.prod ν).map fun z : Ω × Ω' ↦
        if lam P m z.1 ≤ p then ∑ k ∈ Finset.Icc m (m + n), (G k z.2 : ℝ) else 0)
      ((μ.prod ν).map fun z : Ω × Ω' ↦
        if lam P m z.1 ≤ p then
          ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) z.1 - P k z.1 : ℕ) : ℝ)
        else 0) := by
  have := hP.isProbabilityMeasure
  let fG : Ω × Ω' → ℝ := fun z ↦
    if lam P m z.1 ≤ p then ∑ k ∈ Finset.Icc m (m + n), (G k z.2 : ℝ) else 0
  let fP : Ω × Ω' → ℝ := fun z ↦
    if lam P m z.1 ≤ p then
      ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) z.1 - P k z.1 : ℕ) : ℝ)
    else 0
  have hfG_meas : AEMeasurable fG (μ.prod ν) := by
    let Gm : ℕ → Ω' → ℕ := fun k ↦ (hG_law k).aemeasurable.mk (G k)
    have hGm_meas : ∀ k, Measurable (Gm k) := fun k ↦ (hG_law k).aemeasurable.measurable_mk
    have hGm_ae : ∀ k, G k =ᵐ[ν] Gm k := fun k ↦ (hG_law k).aemeasurable.ae_eq_mk
    let fGm : Ω × Ω' → ℝ := fun z ↦
      if lam P m z.1 ≤ p then ∑ k ∈ Finset.Icc m (m + n), (Gm k z.2 : ℝ) else 0
    have hfGm_meas : Measurable fGm := by
      refine Measurable.ite ((measurableSet_lam_le hP m p).preimage measurable_fst) ?_
        measurable_const
      exact Finset.measurable_sum _ fun k _ ↦
        (Measurable.of_discrete.comp (hGm_meas k)).comp measurable_snd
    refine hfGm_meas.aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hGm_ae)] with z hz
    dsimp [fG, fGm]
    split_ifs
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hz k]
    · rfl
  have hfP_meas : Measurable fP := by
    refine Measurable.ite ((measurableSet_lam_le hP m p).preimage measurable_fst) ?_
      measurable_const
    exact (measurable_sum_gaps hP hm (m + n)).comp measurable_fst
  have _ : IsProbabilityMeasure ((μ.prod ν).map fG) :=
    (Measure.isProbabilityMeasure_map_iff hfG_meas).mpr inferInstance
  have _ : IsProbabilityMeasure ((μ.prod ν).map fP) :=
    (Measure.isProbabilityMeasure_map_iff hfP_meas.aemeasurable).mpr inferInstance
  rw [isStochasticallyDominated_iff_Ici_le]
  intro x
  rw [Measure.map_apply_of_aemeasurable hfG_meas measurableSet_Ici,
    Measure.map_apply hfP_meas measurableSet_Ici]
  by_cases hx : x ≤ 0
  · have hG_univ : fG ⁻¹' Ici x = univ := by
      ext z
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true, fG]
      split_ifs
      · exact hx.trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      · exact hx
    have hP_univ : fP ⁻¹' Ici x = univ := by
      ext z
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true, fP]
      split_ifs
      · exact hx.trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      · exact hx
    rw [hG_univ, hP_univ]
  · push Not at hx
    have hG_pre : fG ⁻¹' Ici x =
        {ω | lam P m ω ≤ p} ×ˢ {ω' | x ≤ ∑ k ∈ Finset.Icc m (m + n), (G k ω' : ℝ)} := by
      ext ⟨ω, ω'⟩
      simp only [mem_preimage, mem_Ici, mem_prod, mem_ofPred_eq, fG]
      by_cases hlam : lam P m ω ≤ p
      · simp [hlam]
      · simp [hlam, not_le.mpr hx]
    have hP_pre : fP ⁻¹' Ici x =
        {ω | lam P m ω ≤ p ∧
          x ≤ ∑ k ∈ Finset.Icc m (m + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} ×ˢ univ := by
      ext ⟨ω, ω'⟩
      simp only [mem_preimage, mem_Ici, mem_prod, mem_ofPred_eq, mem_univ, and_true, fP]
      by_cases hlam : lam P m ω ≤ p
      · simp [hlam]
      · simp [hlam, not_le.mpr hx]
    rw [hG_pre, hP_pre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    exact measure_lam_le_and_sum_gaps_ge_le hP hG_indep hG_law hm n x

end LowerDomination

/-! ### 3. Non-Circular Finite-Horizon Upper Bound -/

section FiniteHorizonUpper

private lemma measure_lam_ge_and_sum_gaps_ge_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω' → ℕ} {ν : Measure Ω'}
    [IsProbabilityMeasure ν]
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    (n : ℕ) (x : ℝ) :
    μ {ω | p ≤ lam P n ω ∧ x ≤ ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) ω - P k ω : ℕ) : ℝ)} ≤
      ν {ω' | x ≤ ∑ k ∈ Finset.Icc 1 n, (G k ω' : ℝ)} := by
  classical
  have := hP.isProbabilityMeasure
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  induction n generalizing x with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
    by_cases hx : x ≤ 0
    · have hν_univ : {ω' : Ω' | x ≤ (0 : ℝ)} = univ := by ext ω'; simp [hx]
      rw [hν_univ, measure_univ]
      exact prob_le_one
    · have hμ_empty : {ω : Ω | p ≤ lam P 0 ω ∧ x ≤ (0 : ℝ)} = ∅ := by ext ω; simp [hx]
      rw [hμ_empty, measure_empty]
      exact zero_le
  | succ n ih =>
    let N : ℕ := n + 1
    let GmN : Ω' → ℕ := (hG_law N).aemeasurable.mk (G N)
    have hGmN_meas : Measurable GmN := (hG_law N).aemeasurable.measurable_mk
    have hGmN_ae : G N =ᵐ[ν] GmN := (hG_law N).aemeasurable.ae_eq_mk
    have hGmN_law : HasLaw GmN (shiftedGeometricMeasure p) ν := (hG_law N).congr hGmN_ae.symm
    let S_P : Ω → ℝ := fun ω ↦
      ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) ω - P k ω : ℕ) : ℝ)
    let S_G : Ω' → ℝ := fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, (G k ω' : ℝ)
    let S_pref : (Fin N → ℕ) → ℝ := fun v ↦
      ∑ k ∈ Finset.Icc 1 n, ((extendPrefix v (k + 1) - extendPrefix v k : ℕ) : ℝ)
    let F : (Fin N → ℕ) → ℕ → ℝ≥0∞ := fun v j ↦
      if p ≤ lamPrefix N (extendPrefix v) ∧ x ≤ S_pref v + (j : ℝ) then 1 else 0
    have hSP_meas : Measurable S_P := measurable_sum_gaps hP le_rfl n
    have hSP_eq : ∀ ω, S_pref (prefixVec P N ω) = S_P ω := fun ω ↦ by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [extendPrefix_prefixVec_eq P (by omega) (by omega) ω,
        extendPrefix_prefixVec_eq P hk'.1 (by omega) ω]
    have hsum_P : ∀ ω,
        ∑ k ∈ Finset.Icc 1 (n + 1), ((P (k + 1) ω - P k ω : ℕ) : ℝ) =
          S_P ω + ((P (N + 1) ω - P N ω : ℕ) : ℝ) := fun ω ↦ by
      rw [show (n + 1 : ℕ) = N by rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ N)]
    have hsum_G : ∀ ω',
        ∑ k ∈ Finset.Icc 1 (n + 1), (G k ω' : ℝ) = S_G ω' + (G N ω' : ℝ) := fun ω' ↦ by
      rw [show (n + 1 : ℕ) = N by rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ N)]
    have hLHS_meas : MeasurableSet
        {ω | p ≤ lam P (n + 1) ω ∧
          x ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ((P (k + 1) ω - P k ω : ℕ) : ℝ)} :=
      (measurableSet_le_lam hP p (n + 1)).inter
        (measurableSet_le measurable_const (measurable_sum_gaps hP le_rfl (n + 1)))
    have hF_eval : (fun ω ↦ F (prefixVec P N ω) (P (N + 1) ω - P N ω)) =
        {ω | p ≤ lam P (n + 1) ω ∧
          x ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ((P (k + 1) ω - P k ω : ℕ) : ℝ)}.indicator 1 := by
      ext ω
      simp only [F, lamPrefix_extendPrefix, hSP_eq ω, ← hsum_P ω, indicator_apply, Pi.one_apply,
        mem_ofPred_eq]
      split_ifs <;> rfl
    let K : Ω → Ω' → ℝ≥0∞ := fun ω ω' ↦
      if p ≤ lam P n ω ∧ x - (GmN ω' : ℝ) ≤ S_P ω then 1 else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hcond1 : MeasurableSet {z : Ω × Ω' | p ≤ lam P n z.1} :=
        (measurableSet_le_lam hP p n).preimage measurable_fst
      have hcond2 : MeasurableSet {z : Ω × Ω' | x - (GmN z.2 : ℝ) ≤ S_P z.1} :=
        measurableSet_le
          (measurable_const.sub ((Measurable.of_discrete.comp hGmN_meas).comp measurable_snd))
          (hSP_meas.comp measurable_fst)
      exact hcond1.inter hcond2
    have hinner : ∀ ω,
        (∫⁻ j : ℕ, F (prefixVec P N ω) j ∂shiftedGeometricMeasure (lam P N ω)) ≤
          ∫⁻ ω', K ω ω' ∂ν := fun ω ↦ by
      by_cases hlamN : p ≤ lam P N ω
      · have hlam_n : p ≤ lam P n ω := by
          refine hlamN.trans (Subtype.coe_le_coe.mp ?_)
          simpa only [lamReal_def] using lamReal_antitone P ω (Nat.le_succ n)
        have hdom := isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le hp_pos hlamN
        have htail := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (x - S_P ω))
        rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
          Measure.map_apply Measurable.of_discrete measurableSet_Ici,
          ← hGmN_law.map_eq, Measure.map_apply hGmN_meas MeasurableSet.of_discrete] at htail
        have hF_ind : (fun j : ℕ ↦ F (prefixVec P N ω) j) =
            ((Nat.cast : ℕ → ℝ) ⁻¹' Ici (x - S_P ω)).indicator 1 := by
          ext j
          simp only [F, lamPrefix_extendPrefix, hSP_eq ω, hlamN, true_and, indicator_apply,
            Pi.one_apply, mem_preimage, mem_Ici, sub_le_iff_le_add']
        have hK_ind : K ω = (GmN ⁻¹' ((Nat.cast : ℕ → ℝ) ⁻¹' Ici (x - S_P ω))).indicator 1 := by
          ext ω'
          simp only [K, hlam_n, true_and, indicator_apply, Pi.one_apply, mem_preimage, mem_Ici,
            sub_le_comm]
        rw [hF_ind, lintegral_indicator_one MeasurableSet.of_discrete, hK_ind,
          lintegral_indicator_one (hGmN_meas MeasurableSet.of_discrete)]
        exact htail
      · have hF_zero : ∀ j : ℕ, F (prefixVec P N ω) j = 0 := fun j ↦ by
          simp [F, lamPrefix_extendPrefix, hlamN]
        simp only [hF_zero, lintegral_const, zero_mul, zero_le]
    have hswap : (∫⁻ ω, ∫⁻ ω', K ω ω' ∂ν ∂μ) = ∫⁻ ω', ∫⁻ ω, K ω ω' ∂μ ∂ν :=
      lintegral_lintegral_swap hK_meas.aemeasurable
    have hK_slice : ∀ ω', (∫⁻ ω, K ω ω' ∂μ) =
        μ {ω | p ≤ lam P n ω ∧ x - (GmN ω' : ℝ) ≤ S_P ω} := fun ω' ↦ by
      have hslice_set : MeasurableSet {ω | p ≤ lam P n ω ∧ x - (GmN ω' : ℝ) ≤ S_P ω} :=
        (measurableSet_le_lam hP p n).inter (measurableSet_le measurable_const hSP_meas)
      have hK_eq : (fun ω ↦ K ω ω') =
          {ω | p ≤ lam P n ω ∧ x - (GmN ω' : ℝ) ≤ S_P ω}.indicator 1 := by
        ext ω
        simp only [K, indicator_apply, Pi.one_apply, mem_ofPred_eq]
      rw [hK_eq, lintegral_indicator_one hslice_set]
    have hN_not_mem : N ∉ Finset.Icc 1 n := by
      simp [N]
    calc μ {ω | p ≤ lam P (n + 1) ω ∧
            x ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
        = ∫⁻ ω, ∫⁻ j : ℕ, F (prefixVec P N ω) j ∂shiftedGeometricMeasure (lam P N ω) ∂μ := by
            rw [← lintegral_indicator_one hLHS_meas, ← hF_eval,
              lintegral_prefix_gap_eq hP (by omega : 1 ≤ N) F]
      _ ≤ ∫⁻ ω, ∫⁻ ω', K ω ω' ∂ν ∂μ := lintegral_mono hinner
      _ = ∫⁻ ω', μ {ω | p ≤ lam P n ω ∧ x - (GmN ω' : ℝ) ≤ S_P ω} ∂ν := by
            rw [hswap]
            simp_rw [hK_slice]
      _ ≤ ∫⁻ ω', ν {ω'' | x - (GmN ω' : ℝ) ≤ S_G ω''} ∂ν :=
            lintegral_mono fun ω' ↦ ih (x - (GmN ω' : ℝ))
      _ = ∫⁻ ω', ν {ω'' | x - (G N ω' : ℝ) ≤ S_G ω''} ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards [hGmN_ae] with ω' hω'
            simp [hω']
      _ = ν {ω' | x ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (G k ω' : ℝ)} := by
            rw [lintegral_tail_sum_ge_eq_prob_add hG_indep hG_law _ hN_not_mem x]
            congr 1; ext ω'; simp [S_G, hsum_G]

/-- **Non-circular finite-horizon upper bound:** for `p ≠ 0`, `n : ℕ`, `x : ℝ`, and an i.i.d.
sequence `G_k ~ shiftedGeometricMeasure p`,
$$\mathbb{P}\!\left(\lambda_n \ge p,\, \sum_{k=1}^n (P_{k+1} - P_k) \ge x\right) \le
  \mathbb{P}\!\left(\sum_{k=1}^n G_k \ge x\right).$$ -/
theorem prob_lam_ge_and_sum_gaps_ge_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω' → ℕ} {ν : Measure Ω'}
    [IsProbabilityMeasure ν]
    (hG_indep : iIndepFun G ν) (hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν)
    (n : ℕ) (x : ℝ) :
    μ.real {ω | p ≤ lam P n ω ∧ x ≤ ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) ω - P k ω : ℕ) : ℝ)} ≤
      ν.real {ω' | x ≤ ∑ k ∈ Finset.Icc 1 n, (G k ω' : ℝ)} := by
  have := hP.isProbabilityMeasure
  have h := measure_lam_ge_and_sum_gaps_ge_le hP hp hG_indep hG_law n x
  have htoReal := ENNReal.toReal_mono (measure_ne_top ν _) h
  simpa only [← measureReal_def] using htoReal

end FiniteHorizonUpper

/-! ### 4. Convergence $\lambda_n \to 0$ a.s. (`Lem:lambdatozero`) and `Lem:estocdomsequence2` -/

section LambdaToZero

/-- **Lower tail of $\inf_k \lambda_k$ vanishes:** for every nonzero
`p : unitInterval`, the event `{ω | ∀ k : ℕ, p ≤ lam P k ω}` has probability zero. -/
theorem prob_forall_le_lam_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} (hp : p ≠ 0) :
    μ {ω | ∀ k : ℕ, p ≤ lam P k ω} = 0 := by
  have := hP.isProbabilityMeasure
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  obtain ⟨Ω', _, ν, _, G, hG_indep, hG_law⟩ := exists_iIndepFun_hasLaw_shiftedGeometricMeasure p
  obtain ⟨I, hI_pos, hchernoff⟩ := shiftedGeo_sum_chernoff_two_sided hp hG_indep hG_law
    (ε := 1 / (2 * (p : ℝ))) (by positivity)
  let B : ℕ → Set Ω := fun n ↦ if n = 0 then ∅ else
    {ω | p ≤ lam P n ω ∧
      2 * (n : ℝ) / (p : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
  have hB_bound : ∀ n : ℕ, μ.real (B n) ≤ 2 * Real.exp (-(n : ℝ) * I) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [B, ↓reduceIte, measureReal_empty]
      positivity
    · simp only [B, hn, ↓reduceIte]
      refine (prob_lam_ge_and_sum_gaps_ge_le hP hp hG_indep hG_law n
        (2 * (n : ℝ) / (p : ℝ))).trans ((measureReal_mono ?_ (measure_ne_top ν _)).trans
        (hchernoff n))
      intro ω' hω'
      simp only [mem_ofPred_eq] at hω' ⊢
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hdiff : (n : ℝ) / (p : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 n, (G k ω' : ℝ) - (n : ℝ) / (p : ℝ) := by
        linarith [show 2 * (n : ℝ) / (p : ℝ) = (n : ℝ) / (p : ℝ) + (n : ℝ) / (p : ℝ) by ring]
      have hlt : (1 / (2 * (p : ℝ))) * (n : ℝ) < (n : ℝ) / (p : ℝ) := by
        have hid : (1 / (2 * (p : ℝ))) * (n : ℝ) = ((n : ℝ) / (p : ℝ)) / 2 := by ring
        rw [hid]
        exact half_lt_self (div_pos hn_pos hp_pos)
      exact lt_of_lt_of_le hlt (hdiff.trans (le_abs_self _))
  have hae_notB : ∀ᵐ ω ∂μ, ∃ n₀ : ℕ, ∀ n > n₀, ω ∉ B n :=
    ae_eventually_not_of_measureReal_exp_bound hI_pos hB_bound
  have hae_not_all : ∀ᵐ ω ∂μ, ¬ ∀ k : ℕ, p ≤ lam P k ω := by
    filter_upwards [hae_notB, hP.eq_two_add_sum_gaps_ae, hP.two_le_ae, hP.strictMono_all_ae] with
      ω ⟨n₀, hn₀⟩ hsum htwo hstep hall
    have hP_lt : ∀ n > max n₀ 1, (P n ω : ℝ) < 4 * (n : ℝ) / (p : ℝ) := by
      intro n hn
      have hn_n₀ : n > n₀ := lt_of_le_of_lt (le_max_left _ _) hn
      have hn_1 : 1 < n := lt_of_le_of_lt (le_max_right _ _) hn
      have hnotB := hn₀ n hn_n₀
      simp only [B, show n ≠ 0 by omega, ↓reduceIte, mem_ofPred_eq, not_and, not_le] at hnotB
      have hgap_lt := hnotB (hall n)
      have hPn_le : P n ω ≤ P (n + 1) ω := (hstep n (by omega)).le
      have hPn_real :
          (P n ω : ℝ) ≤ 2 + ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) ω - P k ω : ℕ) : ℝ) := by
        have hnat := Nat.cast_le (α := ℝ).mpr (hPn_le.trans_eq (hsum n))
        simpa [Nat.cast_add, Nat.cast_sum] using hnat
      have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) / (p : ℝ) := by
        have hp_le1 : (p : ℝ) ≤ 1 := p.2.2
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1.le
        rw [le_div_iff₀ hp_pos]
        nlinarith
      linarith [show 4 * (n : ℝ) / (p : ℝ) = 2 * (n : ℝ) / (p : ℝ) + 2 * (n : ℝ) / (p : ℝ) by ring]
    let N₀ : ℕ := max n₀ 1
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 / (P k ω : ℝ))) atTop atTop := by
      have hharm : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) atTop atTop :=
        Real.tendsto_sum_range_one_div_nat_succ_atTop
      have hIcc_harm : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) atTop atTop := by
        refine hharm.congr fun N ↦ ?_
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ,
            Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ← ih]
          push_cast
          rfl
      let c : ℝ := ∑ k ∈ Finset.Icc 1 N₀, (1 / (k : ℝ))
      have htail : Tendsto (fun N : ℕ ↦ ((p : ℝ) / 4) *
          (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) - c)) atTop atTop :=
        (Tendsto.atTop_add hIcc_harm tendsto_const_nhds).const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' atTop ?_ htail
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hsplit_k : ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) - c =
          ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 / (k : ℝ)) := by
        have hunion : Finset.Icc 1 N = Finset.Icc 1 N₀ ∪ Finset.Icc (N₀ + 1) N := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union]
          have : 1 ≤ N₀ := le_max_right _ _
          omega
        have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Icc (N₀ + 1) N) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have := Finset.mem_Icc.mp hk1
          have := Finset.mem_Icc.mp hk2
          omega
        rw [hunion, Finset.sum_union hdisj]
        dsimp [c]
        ring
      rw [hsplit_k, Finset.mul_sum]
      calc ∑ k ∈ Finset.Icc (N₀ + 1) N, ((p : ℝ) / 4) * (1 / (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 / (P k ω : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' := Finset.mem_Icc.mp hk
            have hk_gt : N₀ < k := by omega
            have hPk_pos : (0 : ℝ) < (P k ω : ℝ) := by
              have := htwo k (by omega)
              exact_mod_cast (by omega : 0 < P k ω)
            have hlt := hP_lt k hk_gt
            have hid : ((p : ℝ) / 4) * (1 / (k : ℝ)) = 1 / (4 * (k : ℝ) / (p : ℝ)) := by
              field_simp [hp_pos.ne']
            rw [hid]
            exact one_div_le_one_div_of_le hPk_pos hlt.le
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (P k ω : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
            intro k hk
            have hk' := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
    have hexp : Tendsto (fun N : ℕ ↦ Real.exp (- ∑ k ∈ Finset.Icc 1 N, (1 / (P k ω : ℝ))))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend)
    have hle_exp : ∀ N : ℕ,
        (p : ℝ) ≤ Real.exp (- ∑ k ∈ Finset.Icc 1 N, (1 / (P k ω : ℝ))) := fun N ↦ by
      have hlam_ge : (p : ℝ) ≤ lamReal P N ω := by
        rw [lamReal_def]
        exact Subtype.coe_le_coe.mpr (hall N)
      have hcoe : lamReal P N ω = ∏ k ∈ Finset.Icc 1 N, (1 - 1 / (P k ω : ℝ)) := by
        rw [lamReal_def, lam_def]
        exact lamPrefix_coe_of_pos fun k hk ↦ by
          have := htwo k (Finset.mem_Icc.mp hk).1
          omega
      have hprod_le : ∏ k ∈ Finset.Icc 1 N, (1 - 1 / (P k ω : ℝ)) ≤
          ∏ k ∈ Finset.Icc 1 N, Real.exp (-(1 / (P k ω : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ by
          linarith [Real.add_one_le_exp (-(1 / (P k ω : ℝ)))])
        have h2 : (2 : ℝ) ≤ (P k ω : ℝ) := by
          exact_mod_cast htwo k (Finset.mem_Icc.mp hk).1
        have h1 : 1 / (P k ω : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
      exact hlam_ge.trans (hcoe ▸ hprod_le)
    have hle_zero : (p : ℝ) ≤ 0 := ge_of_tendsto hexp (.of_forall hle_exp)
    exact (not_le_of_gt hp_pos) hle_zero
  simpa only [Classical.not_not] using ae_iff.mp hae_not_all

/-- **Almost sure convergence $\lambda_n \to 0$:**
for any renewal covering process `(P_n)` on `(Ω, μ)`, `λ_n → 0` almost surely. -/
theorem tendsto_lamReal_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lamReal P n ω) atTop (𝓝 0) := by
  let pm : ℕ → unitInterval := fun m ↦ ⟨1 / ((m : ℝ) + 2), by positivity, by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
    exact div_le_one_of_le₀ h1 (by positivity)⟩
  have hpm_ne : ∀ m : ℕ, pm m ≠ 0 := fun m hm ↦ by
    have hval := congrArg Subtype.val hm
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    rw [show ((pm m : unitInterval) : ℝ) = 1 / ((m : ℝ) + 2) from rfl, Set.Icc.coe_zero] at hval
    linarith [hval]
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℕ, lamReal P k ω < 1 / ((m : ℝ) + 2) := fun m ↦ by
    have hnull := prob_forall_le_lam_eq_zero hP (hpm_ne m)
    have hae_not : ∀ᵐ ω ∂μ, ¬ ∀ k : ℕ, pm m ≤ lam P k ω := by
      rw [ae_iff]
      simpa only [Classical.not_not] using hnull
    filter_upwards [hae_not] with ω hω
    push Not at hω
    obtain ⟨k, hk⟩ := hω
    refine ⟨k, ?_⟩
    rw [lamReal_def]
    exact lt_of_not_ge fun hge ↦ not_le_of_gt hk (Subtype.coe_le_coe.mp hge)
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hω m
  refine ⟨k, fun n hn ↦ ?_⟩
  have h0 : 0 ≤ lamReal P n ω := lamReal_nonneg P n ω
  have hle : lamReal P n ω ≤ lamReal P k ω := lamReal_antitone P ω hn
  have hm_le : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact hle.trans_lt ((hk.trans_le hm_le).trans hm)

/-- **Conditional upper stochastic domination for `p ≠ 0`:**
on the product space `(μ.prod ν)`, both sides equal `Measure.dirac 0` since `{∀ k, p ≤ λ_k}` is
a `μ`-null event (`prob_forall_le_lam_eq_zero`), so the domination holds for any `G : ℕ → Ω' → ℕ`
(in particular any i.i.d. `shiftedGeometricMeasure p` sequence). -/
theorem isStochasticallyDominated_ind_forall_ge_sum_gaps
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {p : unitInterval} (hp : p ≠ 0) (G : ℕ → Ω' → ℕ) {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (n : ℕ) :
    IsStochasticallyDominated
      ((μ.prod ν).map ({z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1}.indicator fun z ↦
        ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) z.1 - P k z.1 : ℕ) : ℝ)))
      ((μ.prod ν).map ({z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1}.indicator fun z ↦
        ∑ k ∈ Finset.Icc 1 n, (G k z.2 : ℝ))) := by
  have := hP.isProbabilityMeasure
  have hnull : (μ.prod ν) {z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1} = 0 := by
    have hprod : {z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1} =
        {ω : Ω | ∀ k : ℕ, p ≤ lam P k ω} ×ˢ univ := by
      ext z; simp
    rw [hprod, Measure.prod_prod, prob_forall_le_lam_eq_zero hP hp, zero_mul]
  have hae : ∀ᵐ z ∂(μ.prod ν), z ∉ {z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1} := by
    rw [ae_iff]
    simpa only [mem_ofPred_eq, Classical.not_not] using hnull
  have hL : (μ.prod ν).map ({z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1}.indicator fun z ↦
      ∑ k ∈ Finset.Icc 1 n, ((P (k + 1) z.1 - P k z.1 : ℕ) : ℝ)) = Measure.dirac 0 := by
    rw [Measure.map_congr (g := fun _ : Ω × Ω' ↦ (0 : ℝ))
      (hae.mono fun z hz ↦ indicator_of_notMem hz _), Measure.map_const, measure_univ, one_smul]
  have hR : (μ.prod ν).map ({z : Ω × Ω' | ∀ k : ℕ, p ≤ lam P k z.1}.indicator fun z ↦
      ∑ k ∈ Finset.Icc 1 n, (G k z.2 : ℝ)) = Measure.dirac 0 := by
    rw [Measure.map_congr (g := fun _ : Ω × Ω' ↦ (0 : ℝ))
      (hae.mono fun z hz ↦ indicator_of_notMem hz _), Measure.map_const, measure_univ, one_smul]
  rw [hL, hR]
  exact IsStochasticallyDominated.refl (Measure.dirac 0)

end LambdaToZero

/-! ### 5. Superlinear Growth (`lem:Pnmaiorquelinear`) -/

section LinearGrowth

private lemma measurableSet_eventually_linear_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (C : ℝ) :
    MeasurableSet {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)} := by
  have heq : {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)} =
      ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : n₀ < n), {ω | C * (n : ℝ) < (P n ω : ℝ)} := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun n₀ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun hn ↦ ?_
  exact measurableSet_lt measurable_const
    (Measurable.of_discrete.comp (hP.measurable n (by omega)))

/-- **Superlinear growth lower bound:**
for every `C > 0`, almost surely there exists `n₀ : ℕ` such that `C * n < P n ω` for all
`n > n₀`. -/
theorem eventually_linear_lt_P_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {C : ℝ} (hC : 0 < C) :
    ∀ᵐ ω ∂μ, ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ) := by
  have := hP.isProbabilityMeasure
  let S : Set Ω := {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)}
  have hS_meas : MeasurableSet S := measurableSet_eventually_linear_lt hP C
  have hprob_ge : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ μ.real S := by
    intro ε hε
    let p_val : ℝ := min (1 / 2) (1 / (3 * C))
    have hp_pos : 0 < p_val := lt_min (by norm_num) (by positivity)
    have hp_le_half : p_val ≤ 1 / 2 := min_le_left _ _
    have hp_le_C : p_val ≤ 1 / (3 * C) := min_le_right _ _
    let p : unitInterval := ⟨p_val, hp_pos.le, hp_le_half.trans (by norm_num)⟩
    have hp_ne : p ≠ 0 := fun h0 ↦ by
      have hv := congrArg Subtype.val h0
      rw [show (p : ℝ) = p_val from rfl, Set.Icc.coe_zero] at hv
      linarith
    let U : ℕ → Set Ω := fun m ↦ {ω | lam P (m + 1) ω ≤ p}
    have hU_mono : Monotone U := fun m₁ m₂ hm ω (hω : lam P (m₁ + 1) ω ≤ p) ↦ by
      have hle : lam P (m₂ + 1) ω ≤ lam P (m₁ + 1) ω :=
        Subtype.coe_le_coe.mp
          (by simpa only [lamReal_def] using lamReal_antitone P ω (Nat.succ_le_succ hm))
      exact hle.trans hω
    have hU_union : μ (⋃ m : ℕ, U m) = 1 := by
      have hU_meas : MeasurableSet (⋃ m : ℕ, U m) :=
        MeasurableSet.iUnion fun m ↦ measurableSet_lam_le hP (m + 1) p
      rw [← prob_compl_eq_zero_iff hU_meas]
      refine ae_iff.mp ?_
      filter_upwards [tendsto_lamReal_zero_ae hP] with ω hω
      rw [Metric.tendsto_atTop] at hω
      obtain ⟨N, hN⟩ := hω p_val hp_pos
      simp only [mem_iUnion, U, mem_ofPred_eq]
      refine ⟨N, ?_⟩
      have hlt := hN (N + 1) (Nat.le_succ N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (lamReal_nonneg P (N + 1) ω)] at hlt
      exact Subtype.coe_le_coe.mp (by simpa only [lamReal_def] using hlt.le)
    have hU_tend : Tendsto (fun m ↦ μ.real (U m)) atTop (𝓝 1) := by
      have ht : Tendsto (fun m ↦ μ (U m)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, hU_union] using
          tendsto_measure_iUnion_atTop (μ := μ) hU_mono
      simpa only [Function.comp_def, ENNReal.toReal_one, ← measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    rw [Metric.tendsto_atTop] at hU_tend
    obtain ⟨m₀, hm₀⟩ := hU_tend ε hε
    let n₁ : ℕ := m₀ + 1
    have hn₁ : 1 ≤ n₁ := by omega
    have hAn₁ : 1 - ε ≤ μ.real {ω | lam P n₁ ω ≤ p} := by
      have hd := hm₀ m₀ le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      linarith [(abs_lt.mp hd).2]
    let ν : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ shiftedGeometricMeasure p
    let G : ℕ → (ℕ → ℕ) → ℕ := fun k ω' ↦ ω' k
    have hG_indep : iIndepFun G ν :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ shiftedGeometricMeasure p) (X := fun _ n ↦ n)
        fun _ ↦ measurable_id
    have hG_law : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) ν := fun k ↦
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
    let G' : ℕ → (ℕ → ℕ) → ℕ := fun k ω' ↦ G (n₁ - 1 + k) ω'
    have hG'_indep : iIndepFun G' ν := hG_indep.precomp (add_right_injective (n₁ - 1))
    have hG'_law : ∀ k, HasLaw (G' k) (shiftedGeometricMeasure p) ν := fun k ↦ hG_law (n₁ - 1 + k)
    obtain ⟨I, hI_pos, hchernoff⟩ := shiftedGeo_sum_chernoff_two_sided hp_ne hG'_indep hG'_law
      (ε := 1 / (3 * (p : ℝ))) (by positivity)
    let x : ℕ → ℝ := fun n ↦ (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) / (p : ℝ)
    let A : Set Ω := {ω | lam P n₁ ω ≤ p}
    let B : ℕ → Set Ω := fun n ↦
      {ω | x n ≤ ∑ k ∈ Finset.Icc n₁ (n₁ + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
    let E : ℕ → Set Ω := fun n ↦ A ∩ (B n)ᶜ
    have hA_meas : MeasurableSet A := measurableSet_lam_le hP n₁ p
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      measurableSet_le measurable_const (measurable_sum_gaps hP hn₁ (n₁ + n))
    have hE_bound : ∀ n : ℕ, μ.real (E n) ≤ 2 * Real.exp (-(n : ℝ) * I) := by
      intro n
      have hdisj : Disjoint (A ∩ B n) (E n) := disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
      have hunion : A = (A ∩ B n) ∪ E n := by
        ext ω
        simp only [E, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have hadd : μ.real A = μ.real (A ∩ B n) + μ.real (E n) := by
        rw [← measureReal_union hdisj (hA_meas.inter (hB_meas n).compl), ← hunion]
      have hdom := prob_lam_le_and_sum_gaps_ge_le hP hG_indep hG_law hn₁ n (x n)
      have hdom' : μ.real A * ν.real {ω' | x n ≤ ∑ k ∈ Finset.Icc n₁ (n₁ + n), (G k ω' : ℝ)} ≤
          μ.real (A ∩ B n) := hdom
      have hG_sum_eq :
          (fun ω' ↦ ∑ k ∈ Finset.Icc n₁ (n₁ + n), (G k ω' : ℝ)) =
            fun ω' ↦ ∑ k ∈ Finset.Icc 1 (n + 1), (G' k ω' : ℝ) := by
        ext ω'
        refine Finset.sum_bij (fun k _ ↦ k - (n₁ - 1)) ?_ ?_ ?_ ?_
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ hkeq
          have hk₁' := Finset.mem_Icc.mp hk₁
          have hk₂' := Finset.mem_Icc.mp hk₂
          omega
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact ⟨n₁ - 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          simp [G', show n₁ - 1 + (k - (n₁ - 1)) = k by omega]
      let T : Set (ℕ → ℕ) := {ω' | x n ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (G' k ω' : ℝ)}
      have hT_meas : MeasurableSet T :=
        measurableSet_le measurable_const
          (Finset.measurable_sum _ fun k _ ↦
            Measurable.of_discrete.comp (measurable_pi_apply (n₁ - 1 + k)))
      have hT_eq : {ω' | x n ≤ ∑ k ∈ Finset.Icc n₁ (n₁ + n), (G k ω' : ℝ)} = T := by
        ext ω'
        simp only [T, mem_ofPred_eq, congrFun hG_sum_eq ω']
      rw [hT_eq] at hdom'
      have hTc : Tᶜ = {ω' | ∑ k ∈ Finset.Icc 1 (n + 1), (G' k ω' : ℝ) < x n} := by
        ext ω'; simp [T]
      have hTc_le : ν.real Tᶜ ≤ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) * I) := by
        refine (measureReal_mono ?_ (measure_ne_top ν _)).trans (hchernoff (n + 1))
        intro ω' hω'
        rw [hTc] at hω'
        simp only [mem_ofPred_eq] at hω' ⊢
        have hdiff : (1 / (3 * (p : ℝ))) * ((n + 1 : ℕ) : ℝ) <
            ((n + 1 : ℕ) : ℝ) / (p : ℝ) - ∑ k ∈ Finset.Icc 1 (n + 1), (G' k ω' : ℝ) := by
          have hid : (1 / (3 * (p : ℝ))) * ((n + 1 : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) / (p : ℝ) - x n := by
            dsimp [x]; ring
          linarith
        exact hdiff.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      have hT_compl : 1 - ν.real T = ν.real Tᶜ := by
        have hsum_T : ν.real T + ν.real Tᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hT_meas.compl, union_compl_self,
            probReal_univ]
        linarith
      have hA_le_one : μ.real A ≤ 1 :=
        (measureReal_mono (subset_univ A) (measure_ne_top μ univ)).trans_eq probReal_univ
      have hTc_nonneg : 0 ≤ ν.real Tᶜ := measureReal_nonneg
      have hE_le1 : μ.real (E n) ≤ μ.real A * ν.real Tᶜ := by
        have h1 : μ.real (E n) ≤ μ.real A * (1 - ν.real T) := by linarith
        rwa [hT_compl] at h1
      have hE_le2 : μ.real A * ν.real Tᶜ ≤ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) * I) :=
        calc μ.real A * ν.real Tᶜ
            ≤ 1 * (2 * Real.exp (-((n + 1 : ℕ) : ℝ) * I)) :=
              mul_le_mul hA_le_one hTc_le hTc_nonneg zero_le_one
          _ = 2 * Real.exp (-((n + 1 : ℕ) : ℝ) * I) := one_mul _
      have hexp_le : Real.exp (-((n + 1 : ℕ) : ℝ) * I) ≤ Real.exp (-(n : ℝ) * I) := by
        refine Real.exp_le_exp.mpr ?_
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      exact hE_le1.trans (hE_le2.trans (by linarith))
    have hae_E : ∀ᵐ ω ∂μ, ∃ n₀ : ℕ, ∀ n > n₀, ω ∉ E n :=
      ae_eventually_not_of_measureReal_exp_bound hI_pos hE_bound
    let W : Set Ω := {ω | (∃ n₀ : ℕ, ∀ n > n₀, ω ∉ E n) ∧
      ∀ n : ℕ, P (n₁ + n + 1) ω =
        P n₁ ω + ∑ k ∈ Finset.Icc n₁ (n₁ + n), (P (k + 1) ω - P k ω)}
    have hae_W : ∀ᵐ ω ∂μ, ω ∈ W := by
      filter_upwards [hae_E, sum_Icc_gaps_eq_sub_ae hP] with ω h1 h2
      exact ⟨h1, fun n ↦ h2 hn₁ n⟩
    have hWc_null : μ Wᶜ = 0 := ae_iff.mp hae_W
    have hAW_sub : A ∩ W ⊆ S := by
      rintro ω ⟨hωA, ⟨n₀, hn₀⟩, hgaps⟩
      refine ⟨max (2 * n₁) (n₁ + n₀ + 1), fun N hN ↦ ?_⟩
      have hN_2n₁ : 2 * n₁ < N := lt_of_le_of_lt (le_max_left _ _) hN
      have hN_n₀ : n₁ + n₀ + 1 < N := lt_of_le_of_lt (le_max_right _ _) hN
      let n : ℕ := N - n₁ - 1
      have hn_gt : n > n₀ := by omega
      have hN_eq : N = n₁ + n + 1 := by omega
      have hn₁_lt : n₁ < n + 1 := by omega
      have hnotE : ω ∉ E n := hn₀ n hn_gt
      have hωB : ω ∈ B n := by
        by_contra hnotB
        exact hnotE ⟨hωA, hnotB⟩
      have hsum_ge : x n ≤ ∑ k ∈ Finset.Icc n₁ (n₁ + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ) := hωB
      have hPN_ge :
          ∑ k ∈ Finset.Icc n₁ (n₁ + n), ((P (k + 1) ω - P k ω : ℕ) : ℝ) ≤ (P N ω : ℝ) := by
        have hnat : ∑ k ∈ Finset.Icc n₁ (n₁ + n), (P (k + 1) ω - P k ω) ≤ P N ω := by
          rw [hN_eq, hgaps n]
          omega
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hp_inv_ge : 3 * C ≤ 1 / (p : ℝ) := by
        rw [show (p : ℝ) = p_val from rfl, le_div_iff₀ hp_pos]
        have hmul := mul_le_mul_of_nonneg_left hp_le_C (by positivity : (0 : ℝ) ≤ 3 * C)
        have hcancel : 3 * C * (1 / (3 * C)) = 1 := by field_simp [hC.ne']
        linarith
      have hxn_ge : 2 * C * ((n + 1 : ℕ) : ℝ) ≤ x n := by
        have h1 : (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * (3 * C) ≤
            (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_inv_ge (by positivity)
        have hl : (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * (3 * C) = 2 * C * ((n + 1 : ℕ) : ℝ) := by
          ring
        have hr : (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * (1 / (p : ℝ)) = x n := by
          dsimp [x]; ring
        linarith
      have hCN_lt : C * (N : ℝ) < 2 * C * ((n + 1 : ℕ) : ℝ) := by
        have hn₁_real : (n₁ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn₁_lt
        have hN_real : (N : ℝ) = (n₁ : ℝ) + ((n + 1 : ℕ) : ℝ) := by
          rw [hN_eq]
          push_cast
          ring
        nlinarith
      exact hCN_lt.trans_le (hxn_ge.trans (hsum_ge.trans hPN_ge))
    have hA_sub : A ⊆ S ∪ Wᶜ := fun ω hωA ↦ by
      classical
      by_cases hωW : ω ∈ W
      · exact Or.inl (hAW_sub ⟨hωA, hωW⟩)
      · exact Or.inr hωW
    have hμA_le : μ A ≤ μ S :=
      calc μ A ≤ μ (S ∪ Wᶜ) := measure_mono hA_sub
        _ ≤ μ S + μ Wᶜ := measure_union_le S Wᶜ
        _ = μ S := by rw [hWc_null, add_zero]
    have hreal_le : μ.real A ≤ μ.real S := by
      simpa only [← measureReal_def] using ENNReal.toReal_mono (measure_ne_top μ S) hμA_le
    exact hAn₁.trans hreal_le
  have hS_real_one : μ.real S = 1 := by
    have hle_one : μ.real S ≤ 1 :=
      (measureReal_mono (subset_univ S) (measure_ne_top μ univ)).trans_eq probReal_univ
    refine le_antisymm hle_one ?_
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (1 - μ.real S) / 2 := by linarith
    have hge := hprob_ge ((1 - μ.real S) / 2) hpos
    linarith
  have hS_one : μ S = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S), ← measureReal_def, hS_real_one,
      ENNReal.ofReal_one]
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hS_meas).mpr hS_one)

/-- **Superlinear growth lower bound in probability-measure form:**
for every `C > 0`, `μ {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * n < P n ω} = 1`. -/
theorem prob_eventually_linear_lt_P_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {C : ℝ} (hC : 0 < C) :
    μ {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)} = 1 := by
  have := hP.isProbabilityMeasure
  exact (prob_compl_eq_zero_iff (measurableSet_eventually_linear_lt hP C)).mp
    (ae_iff.mp (eventually_linear_lt_P_ae hP hC))

/-- **Superlinear growth lower bound in real-valued probability form:**
for every `C > 0`, `μ.real {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * n < P n ω} = 1`. -/
theorem probReal_eventually_linear_lt_P_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {C : ℝ} (hC : 0 < C) :
    μ.real {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)} = 1 := by
  rw [measureReal_def, prob_eventually_linear_lt_P_eq_one hP hC, ENNReal.toReal_one]

end LinearGrowth

end Papers.arxiv_2405_05793
