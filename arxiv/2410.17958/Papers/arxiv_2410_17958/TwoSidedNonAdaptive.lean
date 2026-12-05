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

public import Papers.arxiv_2410_17958.Defs
public import Papers.arxiv_2410_17958.OneSidedAdaptive

import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_17958.TwoSidedLindeberg
import Papers.arxiv_2410_17958.TwoSidedMoments
import Papers.arxiv_2410_17958.TwoSidedNoDist
import Papers.arxiv_2410_17958.Yao

/-!
# Section 6 (Part 3d): Two-Sided Non-Adaptive Lower Bound (`thm:two-sided`) and Adaptive Corollary

This module proves **Theorem 3** (`thm:two-sided`, `sections/two-sided-nonadaptive.tex:252-425`,
`sections/intro.tex:76-81`) and the **Adaptive Two-Sided Corollary** (`sections/intro.tex:82`) of
`arXiv:2410.17958`:

* **Theorem 3 (`thm:two-sided`)**:
  `twoSided_nonadaptive_lower_bound` — for every constant $c > 0$, there exists $\varepsilon > 0$
  such that any non-adaptive (two-sided) $\varepsilon$-tester for convexity over $\mathbb{R}^n$
  with respect to $N(0, I_n)$ requires $\Omega(n^{1/4 - c})$ queries.
* **Adaptive Two-Sided Corollary (`intro.tex:82`)**:
  `RandAdaptiveAlg.toNonAdaptive` and `twoSided_adaptive_lower_bound` — any adaptive (two-sided)
  $\varepsilon$-tester for convexity over $\mathbb{R}^n$ with respect to $N(0, I_n)$ requires
  $\Omega(\log n)$ queries.
* **Intended-domain non-vacuity**: `nonvacuity_twoSided_nonadaptive`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-- **Theorem 3 (`thm:two-sided`, `intro.tex:76-81`, `two-sided-nonadaptive.tex:8, 252-425`)**:
for every constant $c > 0$, there exists a constant $\varepsilon > 0$ and $n_0 \in \mathbb{N}$ such
that for all $n \ge n_0$ and all $q \in \mathbb{N}$ with $q \le n^{1/4 - c}$, no $q$-query
randomized non-adaptive $\varepsilon$-tester for convexity over $\mathbb{R}^n$ with respect to
$N(0, I_n)$ exists. -/
theorem twoSided_nonadaptive_lower_bound {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧
      ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - c) →
        ¬ ∃ A : RandNonAdaptiveAlg n q, IsNonAdaptiveConvexityTester A ε := by
  classical
  set c₀ : ℝ := min c (1 / 8)
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀_le_c : c₀ ≤ c := min_le_left _ _
  set ℓ : ℕ := 2 * ⌈1 / c₀⌉₊ + 3
  have hℓ_odd : Odd ℓ := ⟨⌈1 / c₀⌉₊ + 1, by dsimp [ℓ]; ring⟩
  have hℓ_ge3 : 3 ≤ ℓ := by dsimp [ℓ]; omega
  have hc₀_ℓ : 2 ≤ c₀ * ((ℓ : ℝ) + 1) := by
    have h1 : 1 / c₀ ≤ (⌈1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ c₀ * (⌈1 / c₀⌉₊ : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
      rwa [mul_one_div_cancel hc₀_pos.ne'] at this
    have hℓ_cast : (ℓ : ℝ) + 1 = 2 * (⌈1 / c₀⌉₊ : ℝ) + 4 := by dsimp [ℓ]; push_cast; ring
    rw [hℓ_cast]
    nlinarith
  obtain ⟨μ, S_yes, ν_yes, hμ_pos, hSyes_ne, _, hSyes_pos, hprob_yes, hsupp_yes, hmom_yes⟩ :=
    prop_matchmoments hℓ_odd
  obtain ⟨S_no, ν_no, _, _, hprob_no, hsupp_no, hneg_no, hmom_no⟩ :=
    prop_negsupport hμ_pos ℓ
  have hmean_yes : ∫ u, u ∂ν_yes = μ := by
    have h1 := hmom_yes 1 le_rfl (by omega); simp only [pow_one] at h1
    exact h1.trans integral_id_gaussianReal
  have hmean_no : ∫ v, v ∂ν_no = μ := by
    have h1 := hmom_no 1 le_rfl (by omega); simp only [pow_one] at h1
    exact h1.trans integral_id_gaussianReal
  let S_all : Finset ℝ := S_yes ∪ S_no
  have hSall_ne : S_all.Nonempty := hSyes_ne.mono Finset.subset_union_left
  set M_supp : ℝ := 1 + S_all.sup' hSall_ne (fun s ↦ |s|)
  have hM_ge1 : 1 ≤ M_supp :=
    le_add_of_nonneg_right (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun s : ℝ ↦ |s|) hSall_ne.choose_spec))
  have hb_yes : ∀ᵐ u ∂ν_yes, |u| ≤ M_supp := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ fun huS ↦ hu ?_) hsupp_yes
    dsimp [M_supp]
    linarith [Finset.le_sup' (fun s : ℝ ↦ |s|) (Finset.mem_union_left S_no huS)]
  have hb_no : ∀ᵐ v ∂ν_no, |v| ≤ M_supp := by
    rw [ae_iff]
    refine measure_mono_null (fun v hv ↦ fun hvS ↦ hv ?_) hsupp_no
    dsimp [M_supp]
    linarith [Finset.le_sup' (fun s : ℝ ↦ |s|) (Finset.mem_union_right S_yes hvS)]
  have hvar_from_mom : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      (∀ᵐ w ∂ν, |w| ≤ M_supp) →
      (∀ k : ℕ, 1 ≤ k → k ≤ ℓ → ∫ w, w ^ k ∂ν = ∫ g, g ^ k ∂gaussianReal μ 1) →
      ∫ w, (w - μ) ^ 2 ∂ν = 1 := by
    intro ν _ hb_ν hmom_ν
    let clipA : ℝ → ℝ := {w : ℝ | |w| ≤ M_supp}.indicator id
    have hcm : Measurable clipA :=
      measurable_id.indicator (measurableSet_le measurable_norm measurable_const)
    have hcae : clipA =ᵐ[ν] id := hb_ν.mono fun w hw ↦ Set.indicator_of_mem hw id
    have hcbd : ∀ w : ℝ, |clipA w| ≤ M_supp := fun w ↦ by
      by_cases hw : |w| ≤ M_supp <;> simp [clipA, hw, show (0 : ℝ) ≤ M_supp by linarith]
    have hi1 : Integrable (fun w : ℝ ↦ w) ν :=
      (Integrable.of_bound hcm.aestronglyMeasurable M_supp (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact hcbd w)).congr hcae
    have hi2 : Integrable (fun w : ℝ ↦ w ^ 2) ν :=
      (Integrable.of_bound (hcm.pow_const 2).aestronglyMeasurable (M_supp ^ 2)
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcbd w) 2)).congr
        (hcae.mono fun w hw ↦ by dsimp at hw ⊢; rw [hw])
    have hg2 : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal μ 1) := by
      have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) μ
      rw [zero_add] at hmap
      have hmap_sq : Integrable (fun t : ℝ ↦ (t + μ) ^ 2) (gaussianReal 0 1) := by
        have hex : (fun t : ℝ ↦ (t + μ) ^ 2) = fun t ↦ (t ^ 2 + 2 * μ * t) + μ ^ 2 :=
          funext fun t ↦ by ring
        have ht1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
          refine Integrable.mono' ((integral_pow_even_gaussianReal_zero_one 1).1.add
            (integrable_const 1)) measurable_id.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs]; simp only [Pi.add_apply, mul_one]
          nlinarith [sq_nonneg (|t| - 1), sq_abs t]
        rw [hex]
        exact (((integral_pow_even_gaussianReal_zero_one 1).1.add (ht1.const_mul (2 * μ))).add
          (integrable_const (μ ^ 2)))
      rw [← hmap]
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (measurable_add_const μ).aemeasurable).2 hmap_sq
    have hg1 : Integrable (fun g : ℝ ↦ g) (gaussianReal μ 1) := by
      refine Integrable.mono' (hg2.add (integrable_const 1)) measurable_id.aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs]; simp only [Pi.add_apply]; nlinarith [sq_nonneg (|g| - 1), sq_abs g]
    have hexp_sq : ∀ x : ℝ, (x - μ) ^ 2 = (x ^ 2 - 2 * μ * x) + μ ^ 2 := fun x ↦ by ring
    have hi_sub : Integrable (fun w : ℝ ↦ w ^ 2 - 2 * μ * w) ν := hi2.sub (hi1.const_mul (2 * μ))
    have hg_sub : Integrable (fun g : ℝ ↦ g ^ 2 - 2 * μ * g) (gaussianReal μ 1) :=
      hg2.sub (hg1.const_mul (2 * μ))
    calc ∫ w, (w - μ) ^ 2 ∂ν
        = ∫ w, ((w ^ 2 - 2 * μ * w) + μ ^ 2) ∂ν := by simp_rw [← hexp_sq]
      _ = (∫ w, w ^ 2 ∂ν) - 2 * μ * (∫ w, w ∂ν) + μ ^ 2 := by
          rw [integral_add hi_sub (integrable_const _),
            integral_sub hi2 (hi1.const_mul (2 * μ)), integral_const_mul, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ = (∫ g, g ^ 2 ∂gaussianReal μ 1) - 2 * μ * (∫ g, g ∂gaussianReal μ 1) + μ ^ 2 := by
          rw [hmom_ν 2 (by omega) (by omega),
            show (∫ w, w ∂ν) = ∫ w, w ^ 1 ∂ν by simp,
            hmom_ν 1 le_rfl (by omega)]
          simp
      _ = ∫ g, ((g ^ 2 - 2 * μ * g) + μ ^ 2) ∂gaussianReal μ 1 := by
          rw [integral_add hg_sub (integrable_const _),
            integral_sub hg2 (hg1.const_mul (2 * μ)), integral_const_mul, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ = 1 := by simp_rw [← hexp_sq]; exact integral_sq_sub_mean_gaussianReal μ
  have hvar_yes := hvar_from_mom hb_yes hmom_yes
  have hvar_no := hvar_from_mom hb_no hmom_no
  have hmom_eq : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ → ∫ w, w ^ k ∂ν_yes = ∫ w, w ^ k ∂ν_no :=
    fun k hk1 hkℓ ↦ (hmom_yes k hk1 hkℓ).trans (hmom_no k hk1 hkℓ).symm
  obtain ⟨ε, C, n_no, hε_pos, hC_pos, hGno_ex⟩ :=
    exists_measurable_goodNo_twoSided hsupp_no hneg_no hmean_no
  set C_band : ℝ := max (320 / μ ^ 2) (6 + 3285760 * (M_supp + μ) ^ 3)
  have hC_band_pos : 0 < C_band := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_lind : ℝ := 2 * (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
    (45 : ℝ) ^ (ℓ + 1) * 10 ^ (ℓ + 1) * (2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1)
  have hC_lind_pos : 0 < C_lind := by
    dsimp [C_lind]
    exact mul_pos (mul_pos (mul_pos (mul_pos two_pos
      (mul_pos (mollifierDerivFactor_pos _) (pow_pos (by linarith) _))) (by positivity))
      (by positivity)) (by positivity)
  set n₁ : ℕ := max n_no (max 4 ⌈(max (19 * C) (4 / μ)) ^ 2⌉₊)
  set n₂ : ℕ := max ⌈(20 * C_lind) ^ 2⌉₊ ⌈(900 * C_band) ^ (1 / c₀)⌉₊
  set n₀ : ℕ := max (max n₁ n₂) 1800
  refine ⟨ε, n₀, hε_pos, fun n hn q hq ⟨A, hA⟩ ↦ ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_1800 : 1800 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsn_ge : max (19 * C) (4 / μ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (le_max_of_le_left (by positivity)) hn_pos.le]
    have h1 : ⌈(max (19 * C) (4 / μ)) ^ 2⌉₊ ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_n1)
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
  have hn_19C : 19 * C ≤ √(n : ℝ) := (le_max_left _ _).trans hsn_ge
  have hn_4μ : 4 / μ ≤ √(n : ℝ) := (le_max_right _ _).trans hsn_ge
  have hq_c0 : (q : ℝ) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - c₀) :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by linarith))
  set q' : ℕ := 45 * q
  let A_amp : RandNonAdaptiveAlg n q' := A.amplify45
  let P_yes := twoSidedMeasure n ν_yes
  let P_no := twoSidedMeasure n ν_no
  let Gyes : Set (TwoSidedSample n) := {ω | ∀ j : Fin n, 0 ≤ ω.2 j}
  have hGyes_m : MeasurableSet Gyes := by
    rw [show Gyes = ⋂ j : Fin n, {ω : TwoSidedSample n | 0 ≤ ω.2 j} by ext ω; simp [Gyes]]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
  have hpYes : (1 : ℝ) ≤ P_yes.real Gyes := by
    have hcompl0 : P_yes Gyesᶜ = 0 := by
      have hsub : Gyesᶜ ⊆ Prod.snd ⁻¹' (⋃ j : Fin n, (Function.eval j) ⁻¹' (S_yes : Set ℝ)ᶜ) :=
        fun ω hω ↦ by
          simp only [Gyes, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
          obtain ⟨j, hj⟩ := hω
          exact mem_iUnion.2 ⟨j, fun hS ↦ by linarith [hSyes_pos _ hS]⟩
      refine measure_mono_null hsub ?_
      change ((haarOrthogonal n).prod (Measure.pi fun _ : Fin n ↦ ν_yes))
        (Prod.snd ⁻¹' (⋃ j : Fin n, (Function.eval j) ⁻¹' (S_yes : Set ℝ)ᶜ)) = 0
      rw [(measurePreserving_snd (μ := haarOrthogonal n)
        (ν := Measure.pi fun _ : Fin n ↦ ν_yes)).measure_preimage
        (MeasurableSet.iUnion fun j ↦
          (Finset.measurableSet S_yes).compl.preimage (measurable_pi_apply j)).nullMeasurableSet]
      refine measure_iUnion_null fun j ↦ ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν_yes) j).measure_preimage
        (Finset.measurableSet S_yes).compl.nullMeasurableSet]
      exact hsupp_yes
    rw [← compl_compl Gyes, probReal_compl_eq_one_sub hGyes_m.compl, measureReal_def,
      hcompl0, ENNReal.toReal_zero, sub_zero]
  obtain ⟨Gno, hGno_m, hpNo, hGno_far⟩ := hGno_ex n (le_trans (le_max_left _ _) hn_n1)
  have hinst_m : Measurable fun p : TwoSidedSample n × Euc n ↦
      @decide (p.2 ∈ twoSidedSet C μ p.1) (Classical.propDecidable _) := by
    have hdec : (fun p : TwoSidedSample n × Euc n ↦
          @decide (p.2 ∈ twoSidedSet C μ p.1) (Classical.propDecidable _)) =
        fun p ↦ @ite _ (p.2 ∈ twoSidedSet C μ p.1) (Classical.propDecidable _) true false := by
      funext p; by_cases hp : p.2 ∈ twoSidedSet C μ p.1 <;> simp [hp]
    rw [hdec]
    exact Measurable.ite (measurableSet_uncurry_twoSidedSet n C μ) measurable_const measurable_const
  obtain ⟨A₀, hA₀_gap⟩ := yao_two_distributions (α := 211 / 256) (pYes := 1) (pNo := 1 / 2)
    (by norm_num) P_yes P_no (twoSidedSet C μ) (twoSidedSet C μ) hinst_m hinst_m
    hGyes_m hGno_m hpYes hpNo A_amp
    (fun ω hω ↦ A.acceptProb_amplify45_ge (measurableSet_twoSidedSet C μ ω)
      (hA.1 _ (cor_yesconvex C μ ω.1 hω)))
    (fun ω hω ↦ A.rejectProb_amplify45_ge (measurableSet_twoSidedSet C μ ω)
      (hA.2 _ (hGno_far ω hω)))
  let A₁ : DetNonAdaptiveAlg n q' := clipAlg C A₀
  have hA₁_eval : ∀ ω : TwoSidedSample n,
      A₁.evalSet (twoSidedSet C μ ω) = A₀.evalSet (twoSidedSet C μ ω) :=
    clipAlg_evalSet_twoSidedSet μ A₀
  have hset_eq : {ω | A₀.evalSet (twoSidedSet C μ ω) = true} =
      {ω | A₁.evalSet (twoSidedSet C μ ω) = true} :=
    Set.ext fun ω ↦ by simp only [Set.mem_ofPred_eq, hA₁_eval ω]
  rw [hset_eq] at hA₀_gap
  set τ : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn_pos _
  let O : Set (Euc q') := {X : Euc q' | A₁.decideOut (fun t ↦ decide (X.ofLp t ≤ 0)) = true}
  have hOm : MeasurableSet O := by
    have hresp_m : Measurable fun X : Euc q' ↦ fun t : Fin q' ↦ decide (X.ofLp t ≤ 0) :=
      Measurable.of_eval fun t ↦ by
        have hd : (fun X : Euc q' ↦ decide (X.ofLp t ≤ 0)) =
            fun X ↦ if X.ofLp t ≤ 0 then true else false := funext fun X ↦ by
          by_cases h : X.ofLp t ≤ 0 <;> simp [h]
        rw [hd]
        exact Measurable.ite
          (measurableSet_le (((continuous_apply t).comp (PiLp.continuous_ofLp 2 _)).measurable)
            measurable_const) measurable_const measurable_const
    exact (measurable_of_countable A₁.decideOut |>.comp hresp_m) (measurableSet_singleton true)
  let O_in : Set (Euc q') := {X : Euc q' | X ∈ O ∧ ∀ t : Fin q', τ ≤ |X.ofLp t|}
  have hOin_m : MeasurableSet O_in := by
    have hOin_eq : O_in = O ∩ ⋂ t : Fin q', {X : Euc q' | τ ≤ |X.ofLp t|} := by
      ext X; simp [O_in]
    rw [hOin_eq]
    exact hOm.inter (MeasurableSet.iInter fun t ↦
      measurableSet_le measurable_const
        (continuous_abs.comp ((continuous_apply t).comp (PiLp.continuous_ofLp 2 _))).measurable)
  obtain ⟨Ψ, hΨ_smooth, hΨ_range, hΨ_zero, hΨ_one, hΨ_deriv, _⟩ :=
    product_mollifier (isUnionOfOrthants_decide_nonpos A₁.decideOut) hτ_pos
  have heval_iff_O : ∀ (U : OrthogonalGroup n) (w : Fin n → ℝ),
      A₁.evalSet (twoSidedSet C μ (U, w)) = true ↔
        twoSidedScoreVec μ U A₁.queries w ∈ O := fun U w ↦ by
    classical
    rw [DetNonAdaptiveAlg.evalSet_eq]
    change A₁.decideOut (fun t ↦ decide (A₁.queries t ∈ twoSidedSet C μ (U, w))) = true ↔
      A₁.decideOut (fun t ↦ decide ((twoSidedScoreVec μ U A₁.queries w).ofLp t ≤ 0)) = true
    have hresp_eq : (fun t : Fin q' ↦ decide (A₁.queries t ∈ twoSidedSet C μ (U, w))) =
        fun t ↦ decide ((twoSidedScoreVec μ U A₁.queries w).ofLp t ≤ 0) := by
      funext t
      have hclip_t : clipBall C (A₁.queries t) = true := clipAlg_clipBall_true hC_pos.le A₀ t
      rw [twoSidedScoreVec_ofLp hn1]
      have hiff : A₁.queries t ∈ twoSidedSet C μ (U, w) ↔
          (∑ j : Fin n, w j * (√(n : ℝ) * ⟪twoSidedVec U j, A₁.queries t⟫ ^ 2)) -
            √(n : ℝ) * μ ≤ 0 := by
        simp only [mem_twoSidedSet_iff, hclip_t, and_true]
        have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hfac : ∑ j : Fin n, w j * (√(n : ℝ) * ⟪twoSidedVec U j, A₁.queries t⟫ ^ 2) =
            √(n : ℝ) * ∑ j : Fin n, w j * ⟪twoSidedVec U j, A₁.queries t⟫ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac]
        exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hsn_pos.le],
          fun h ↦ le_of_mul_le_mul_left (by linarith) hsn_pos⟩
      by_cases h1 : A₁.queries t ∈ twoSidedSet C μ (U, w)
      · simp [h1, hiff.1 h1]
      · have h2 : ¬ ((∑ j : Fin n, w j * (√(n : ℝ) * ⟪twoSidedVec U j, A₁.queries t⟫ ^ 2)) -
            √(n : ℝ) * μ ≤ 0) := fun h ↦ h1 (hiff.2 h)
        simp only [h1, h2, decide_false]
    rw [hresp_eq]
  let P_w1 := Measure.pi fun _ : Fin n ↦ ν_yes
  let P_w2 := Measure.pi fun _ : Fin n ↦ ν_no
  have hgoodU_diff : ∀ U : OrthogonalGroup n, U ∉ twoSidedBad A₁.queries →
      |P_w1.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true} -
        P_w2.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true}| ≤ 3 / 20 := by
    intro U hU
    simp_rw [heval_iff_O U]
    have hsimp := prop_simplepro (P₁ := P_w1) (P₂ := P_w2)
      (fun _ h ↦ (show _ ∈ O ∧ _ from h).1) hOm hOin_m hΨ_smooth.continuous.measurable hΨ_range
      (fun X hX ↦ hΨ_one X (show X ∈ O ∧ _ from hX).1 (show X ∈ O ∧ _ from hX).2) hΨ_zero
      (continuous_twoSidedScoreVec μ U A₁.queries).measurable
      (continuous_twoSidedScoreVec μ U A₁.queries).measurable
    have hlind := twoSided_lindeberg_bound (μ := μ) hn2 hτ_pos (by linarith : (0 : ℝ) ≤ M_supp)
      hb_yes hb_no hmom_eq hΨ_smooth hΨ_range hΨ_deriv hU
    have hlind_20 :
        |(∫ w, Ψ (twoSidedScoreVec μ U A₁.queries w) ∂P_w1) -
          ∫ w, Ψ (twoSidedScoreVec μ U A₁.queries w) ∂P_w2| ≤ 1 / 20 := by
      refine hlind.trans ?_
      have hqt : (q' : ℝ) / τ ≤ 45 * (n : ℝ) ^ ((1 / 2 : ℝ) - c₀) := by
        dsimp [q', τ]
        rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          show -(-1 / 4 : ℝ) = 1 / 4 by norm_num]
        calc (45 : ℝ) * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
            ≤ 45 * (n : ℝ) ^ ((1 / 4 : ℝ) - c₀) * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_c0 (by norm_num)) (by positivity)
          _ = 45 * ((n : ℝ) ^ ((1 / 4 : ℝ) - c₀) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 45 * (n : ℝ) ^ ((1 / 2 : ℝ) - c₀) := by
              rw [← Real.rpow_add hn_pos]; congr 2; ring
      have hpow_qt : ((q' : ℝ) / τ) ^ (ℓ + 1) ≤
          (45 : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ (((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1)) := by
        calc ((q' : ℝ) / τ) ^ (ℓ + 1)
            ≤ (45 * (n : ℝ) ^ ((1 / 2 : ℝ) - c₀)) ^ (ℓ + 1) :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hτ_pos.le) hqt _
          _ = (45 : ℝ) ^ (ℓ + 1) * ((n : ℝ) ^ ((1 / 2 : ℝ) - c₀)) ^ (ℓ + 1) := mul_pow _ _ _
          _ = (45 : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ (((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _) (ℓ + 1), ← Real.rpow_mul hn_pos.le,
                Nat.cast_add, Nat.cast_one]
      have hlog_pow : ((10 * Real.log (n : ℝ)) / √(n : ℝ)) ^ (ℓ + 1) ≤
          10 ^ (ℓ + 1) * (2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1) *
            (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
        have hlp := log_pow_le_rpow_half (Nat.one_le_cast.2 hn1) (Nat.succ_pos ℓ)
        rw [div_pow, mul_pow]
        have hsn_pow : √(n : ℝ) ^ (ℓ + 1) = (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ _) (ℓ + 1),
            ← Real.rpow_mul hn_pos.le, Nat.cast_add, Nat.cast_one]
          congr 1; ring
        rw [hsn_pow]
        calc 10 ^ (ℓ + 1) * (Real.log (n : ℝ)) ^ (ℓ + 1) / (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2)
            ≤ 10 ^ (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1) * √(n : ℝ)) /
                (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2) := by gcongr
          _ = 10 ^ (ℓ + 1) * (2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1) *
                (√(n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) := by ring
          _ = 10 ^ (ℓ + 1) * (2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
              congr 1; ring
      have hexp_le : (n : ℝ) * (n : ℝ) ^ (((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1)) *
          (n : ℝ) ^ (-(ℓ : ℝ) / 2) ≤ 1 / √(n : ℝ) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        have hexp_sum : 1 + ((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1) + (-(ℓ : ℝ) / 2) ≤ -1 / 2 := by
          linarith [hc₀_ℓ]
        calc (n : ℝ) ^ (1 + ((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1) + -(ℓ : ℝ) / 2)
            ≤ (n : ℝ) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) hexp_sum
          _ = 1 / √(n : ℝ) := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le,
                ← Real.sqrt_eq_rpow, one_div]
      have hsn_lind : 20 * C_lind ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have h1 : ⌈(20 * C_lind) ^ 2⌉₊ ≤ n := le_trans (le_max_left _ _) hn_n2
        exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
      calc 2 * (n : ℝ) * (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
              ((q' : ℝ) / τ) ^ (ℓ + 1) * ((10 * Real.log (n : ℝ)) / √(n : ℝ)) ^ (ℓ + 1)
          ≤ 2 * (n : ℝ) * (mollifierDerivFactor (ℓ + 1) * M_supp ^ (ℓ + 1)) *
              ((45 : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ (((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1))) *
              (10 ^ (ℓ + 1) * (2 * ((ℓ + 1 : ℕ) : ℝ)) ^ (ℓ + 1) * (n : ℝ) ^ (-(ℓ : ℝ) / 2)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hpow_qt
                (mul_nonneg (by positivity) (mul_nonneg (mollifierDerivFactor_pos _).le
                  (pow_nonneg (by linarith) _))))
              hlog_pow (pow_nonneg (div_nonneg (mul_nonneg (by norm_num)
                (Real.log_nonneg (Nat.one_le_cast.2 hn1))) (Real.sqrt_nonneg _)) _)
              (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mollifierDerivFactor_pos _).le
                (pow_nonneg (by linarith) _))) (by positivity))
        _ = C_lind * ((n : ℝ) * (n : ℝ) ^ (((1 / 2 : ℝ) - c₀) * ((ℓ : ℝ) + 1)) *
              (n : ℝ) ^ (-(ℓ : ℝ) / 2)) := by dsimp [C_lind]; ring
        _ ≤ C_lind * (1 / √(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hC_lind_pos.le
        _ ≤ 1 / 20 := by
            rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.2 hn_pos)]
            linarith
    have hbd_both : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ᵐ w ∂ν, |w| ≤ M_supp) → (∫ w, w ∂ν = μ) → (∫ w, (w - μ) ^ 2 ∂ν = 1) →
        (Measure.pi fun _ : Fin n ↦ ν).real
          {w | twoSidedScoreVec μ U A₁.queries w ∈ O \ O_in} ≤ 1 / 10 := by
      intro ν _ hb_ν hm_ν hv_ν
      have hsub_u : {w : Fin n → ℝ | twoSidedScoreVec μ U A₁.queries w ∈ O \ O_in} ⊆
          ⋃ t ∈ (Finset.univ : Finset (Fin q')),
            {w | |(twoSidedScoreVec μ U A₁.queries w).ofLp t| ≤ τ} := fun w ⟨hwO, hwNot⟩ ↦ by
        have hnot_all : ¬ ∀ t : Fin q', τ ≤ |(twoSidedScoreVec μ U A₁.queries w).ofLp t| :=
          fun hall ↦ hwNot ⟨hwO, hall⟩
        push Not at hnot_all
        obtain ⟨t, ht⟩ := hnot_all
        exact mem_iUnion₂.2 ⟨t, Finset.mem_univ t, ht.le⟩
      have hnc0 : 900 * C_band ≤ (n : ℝ) ^ c₀ := by
        have h1 : ⌈(900 * C_band) ^ (1 / c₀)⌉₊ ≤ n := le_trans (le_max_right _ _) hn_n2
        have h2 : (900 * C_band) ^ (1 / c₀) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
        have h3 := Real.rpow_le_rpow (by positivity) h2 hc₀_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc₀_pos.ne', Real.rpow_one] at h3
      calc (Measure.pi fun _ : Fin n ↦ ν).real
              {w | twoSidedScoreVec μ U A₁.queries w ∈ O \ O_in}
          ≤ ∑ t ∈ (Finset.univ : Finset (Fin q')),
              (Measure.pi fun _ : Fin n ↦ ν).real
                {w | |(twoSidedScoreVec μ U A₁.queries w).ofLp t| ≤ τ} :=
            (measureReal_mono hsub_u (measure_ne_top _ _)).trans
              (measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin q')), (C_band * τ) :=
            Finset.sum_le_sum fun t _ ↦
              twoSided_coord_band_prob_le hn2 hμ_pos hM_ge1 hn_4μ hb_ν hm_ν hv_ν hU t
        _ = (q' : ℝ) * (C_band * τ) := by simp [nsmul_eq_mul]
        _ ≤ (45 * (n : ℝ) ^ ((1 / 4 : ℝ) - c₀)) * (C_band * (n : ℝ) ^ (-1 / 4 : ℝ)) := by
            dsimp [q', τ]
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_c0 (by norm_num)) (by positivity)
        _ = (45 * C_band) * (n : ℝ) ^ (-c₀) := by
            have hrp : (n : ℝ) ^ ((1 / 4 : ℝ) - c₀) * (n : ℝ) ^ (-1 / 4 : ℝ) =
                (n : ℝ) ^ (-c₀) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            calc (45 * (n : ℝ) ^ ((1 / 4 : ℝ) - c₀)) * (C_band * (n : ℝ) ^ (-1 / 4 : ℝ))
                = (45 * C_band) * ((n : ℝ) ^ ((1 / 4 : ℝ) - c₀) *
                    (n : ℝ) ^ (-1 / 4 : ℝ)) := by ring
              _ = (45 * C_band) * (n : ℝ) ^ (-c₀) := by rw [hrp]
        _ ≤ 1 / 10 := by
            rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos hn_pos c₀)]
            linarith
    have hb1 := hbd_both ν_yes hb_yes hmean_yes hvar_yes
    have hb2 := hbd_both ν_no hb_no hmean_no hvar_no
    have hmax_le : max (P_w1.real {w | twoSidedScoreVec μ U A₁.queries w ∈ O \ O_in})
        (P_w2.real {w | twoSidedScoreVec μ U A₁.queries w ∈ O \ O_in}) ≤ 1 / 10 :=
      max_le hb1 hb2
    linarith
  have hbad_prob : (haarOrthogonal n).real (twoSidedBad A₁.queries) ≤ 1 / 20 := by
    have h1 := lem_badunlikely hn2 hn_19C (clipAlg_norm_le hC_pos.le A₀)
    refine h1.trans ?_
    have hq'_le : (q' : ℝ) ≤ 45 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [q']
      rw [Nat.cast_mul, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_left (hq_c0.trans ?_) (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by linarith)
    calc 2 * (q' : ℝ) * (n : ℝ) ^ (-7 / 2 : ℝ)
        ≤ 2 * (45 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (-7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'_le two_pos.le) (by positivity)
      _ = 90 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-7 / 2 : ℝ)) := by ring
      _ = 90 * (n : ℝ) ^ (-13 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ 90 * (n : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by norm_num)) (by norm_num)
      _ = 90 / (n : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 20 := by
          rw [div_le_iff₀ hn_pos]
          have : (1800 : ℝ) ≤ n := Nat.cast_le.2 hn_1800
          linarith
  have hfub_acc : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (twoSidedMeasure n ν).real {ω | A₁.evalSet (twoSidedSet C μ ω) = true} =
        ∫ U : OrthogonalGroup n,
          (Measure.pi fun _ : Fin n ↦ ν).real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true}
          ∂haarOrthogonal n := by
    classical
    intro ν _
    let E_acc : Set (TwoSidedSample n) := {ω | A₁.evalSet (twoSidedSet C μ ω) = true}
    have hEm : MeasurableSet E_acc := by
      have hresp : Measurable fun ω : TwoSidedSample n ↦
          fun t : Fin q' ↦ decide (A₁.queries t ∈ twoSidedSet C μ ω) :=
        Measurable.of_eval fun t ↦ hinst_m.comp (measurable_id.prodMk measurable_const)
      exact (measurable_of_countable A₁.decideOut |>.comp hresp) (measurableSet_singleton true)
    have hind_i : Integrable (E_acc.indicator (1 : TwoSidedSample n → ℝ))
        ((haarOrthogonal n).prod (Measure.pi fun _ : Fin n ↦ ν)) :=
      (integrable_const (1 : ℝ)).indicator hEm
    rw [← integral_indicator_one hEm, twoSidedMeasure_eq_prod, integral_prod _ hind_i]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hmU : MeasurableSet {w : Fin n → ℝ | (U, w) ∈ E_acc} :=
      hEm.preimage (measurable_const.prodMk measurable_id)
    have hindU : (fun w : Fin n → ℝ ↦ E_acc.indicator (1 : TwoSidedSample n → ℝ) (U, w)) =
        {w | (U, w) ∈ E_acc}.indicator (1 : (Fin n → ℝ) → ℝ) :=
      funext fun w ↦ by by_cases hw : (U, w) ∈ E_acc <;> simp [hw]
    dsimp only
    rw [hindU, integral_indicator_one hmU]
    rfl
  have hf1_int : Integrable
      (fun U : OrthogonalGroup n ↦ P_w1.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true})
      (haarOrthogonal n) := by
    classical
    let E_acc : Set (TwoSidedSample n) := {ω | A₁.evalSet (twoSidedSet C μ ω) = true}
    have hEm : MeasurableSet E_acc := by
      have hresp : Measurable fun ω : TwoSidedSample n ↦
          fun t : Fin q' ↦ decide (A₁.queries t ∈ twoSidedSet C μ ω) :=
        Measurable.of_eval fun t ↦ hinst_m.comp (measurable_id.prodMk measurable_const)
      exact (measurable_of_countable A₁.decideOut |>.comp hresp) (measurableSet_singleton true)
    exact Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hEm)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf2_int : Integrable
      (fun U : OrthogonalGroup n ↦ P_w2.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true})
      (haarOrthogonal n) := by
    classical
    let E_acc : Set (TwoSidedSample n) := {ω | A₁.evalSet (twoSidedSet C μ ω) = true}
    have hEm : MeasurableSet E_acc := by
      have hresp : Measurable fun ω : TwoSidedSample n ↦
          fun t : Fin q' ↦ decide (A₁.queries t ∈ twoSidedSet C μ ω) :=
        Measurable.of_eval fun t ↦ hinst_m.comp (measurable_id.prodMk measurable_const)
      exact (measurable_of_countable A₁.decideOut |>.comp hresp) (measurableSet_singleton true)
    exact Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hEm)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have htot_diff :
      P_yes.real {ω | A₁.evalSet (twoSidedSet C μ ω) = true} -
        P_no.real {ω | A₁.evalSet (twoSidedSet C μ ω) = true} ≤ 1 / 5 := by
    rw [hfub_acc ν_yes, hfub_acc ν_no, ← integral_sub hf1_int hf2_int]
    let BadU := twoSidedBad A₁.queries
    have hBadUm := measurableSet_twoSidedBad A₁.queries
    have hpt : ∀ U : OrthogonalGroup n,
        P_w1.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true} -
          P_w2.real {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true} ≤
        (3 / 20 : ℝ) + BadU.indicator (1 : OrthogonalGroup n → ℝ) U := fun U ↦ by
      by_cases hU : U ∈ BadU
      · rw [indicator_of_mem hU, Pi.one_apply]
        linarith [measureReal_le_one (μ := P_w1)
          (s := {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true}),
          measureReal_nonneg (μ := P_w2)
            (s := {w | A₁.evalSet (twoSidedSet C μ (U, w)) = true})]
      · rw [indicator_of_notMem hU, add_zero]
        exact (le_abs_self _).trans (hgoodU_diff U hU)
    have hm := integral_mono (hf1_int.sub hf2_int)
      ((integrable_const (3 / 20 : ℝ)).add ((integrable_const (1 : ℝ)).indicator hBadUm)) hpt
    simp only [Pi.sub_apply, Pi.add_apply] at hm
    rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hBadUm),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator_const _ hBadUm,
      smul_eq_mul, mul_one] at hm
    linarith
  linarith

/-! ### Adaptive Two-Sided $\Omega(\log n)$ Corollary (`intro.tex:82`) -/

private abbrev TreeNodeIdx (q : ℕ) : Type :=
  (Σ k : Fin q, (Fin k.1 → Bool)) ⊕ Unit

private theorem card_treeNodeIdx (q : ℕ) : Fintype.card (TreeNodeIdx q) = 2 ^ q := by
  dsimp [TreeNodeIdx]
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit]
  have hsum : ∀ m : ℕ, (∑ k : Fin m, Fintype.card (Fin k.1 → Bool)) + 1 = 2 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fin.val_last]
        have hcast : ∑ i : Fin m, Fintype.card (Fin (i.castSucc).1 → Bool) =
            ∑ i : Fin m, Fintype.card (Fin i.1 → Bool) := Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hcast, pow_succ]
        omega
  exact hsum q

private noncomputable def treeNodeEquiv (q : ℕ) : Fin (2 ^ q) ≃ TreeNodeIdx q :=
  (Fintype.equivFinOfCardEq (card_treeNodeIdx q)).symm

private noncomputable def simTreeHistory {q : ℕ} (resp : Fin (2 ^ q) → Bool) :
    ∀ k : ℕ, k ≤ q → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := simTreeHistory resp k (Nat.le_of_succ_le hk)
      Fin.snoc prev (resp ((treeNodeEquiv q).symm (Sum.inl ⟨⟨k, hk⟩, prev⟩)))

/-- Canonical embedding of any randomized $q$-query adaptive algorithm into a randomized $2^q$-query
non-adaptive algorithm querying all internal decision-tree nodes upfront (`intro.tex:82`). -/
noncomputable def RandAdaptiveAlg.toNonAdaptive {n q : ℕ} (A : RandAdaptiveAlg n q) :
    RandNonAdaptiveAlg n (2 ^ q) where
  State := A.State
  instMeas := A.instMeas
  coin := A.coin
  isProb := A.isProb
  run ω :=
    { queries := fun idx ↦
        match treeNodeEquiv q idx with
        | Sum.inl ⟨_, b⟩ => queryAtHistory (A.tree ω) b
        | Sum.inr () => 0
      decideOut := fun resp ↦ outAtHistory (A.tree ω) (simTreeHistory resp q le_rfl) }
  measurable_queries idx := by
    cases h : treeNodeEquiv q idx with
    | inl kb =>
        change Measurable fun ω ↦ match treeNodeEquiv q idx with
          | Sum.inl ⟨_, b⟩ => queryAtHistory (A.tree ω) b
          | Sum.inr () => 0
        simp only [h]; exact A.measurable_query kb.2
    | inr u =>
        change Measurable fun ω ↦ match treeNodeEquiv q idx with
          | Sum.inl ⟨_, b⟩ => queryAtHistory (A.tree ω) b
          | Sum.inr () => 0
        simp only [h]; exact measurable_const
  measurable_decideOut resp := A.measurable_out (simTreeHistory resp q le_rfl)

private theorem RandAdaptiveAlg.evalSet_toNonAdaptive {n q : ℕ} (A : RandAdaptiveAlg n q)
    (ω : A.State) (K : Set (Euc n)) :
    (A.toNonAdaptive.run ω).evalSet K = evalSet (A.tree ω) K := by
  classical
  let resp : Fin (2 ^ q) → Bool := fun idx ↦ decide ((A.toNonAdaptive.run ω).queries idx ∈ K)
  have hhist : ∀ (k : ℕ) (hk : k ≤ q), simTreeHistory resp k hk = prefixHistory (A.tree ω) K k := by
    intro k hk
    induction k with
    | zero => ext i; exact i.elim0
    | succ k ih =>
        have hk' : k ≤ q := Nat.le_of_succ_le hk
        rw [prefixHistory_succ]
        dsimp [simTreeHistory]
        rw [ih hk']
        congr 1
        dsimp [resp, RandAdaptiveAlg.toNonAdaptive]
        simp only [Equiv.apply_symm_apply]
  have heval : (A.toNonAdaptive.run ω).evalSet K =
      outAtHistory (A.tree ω) (simTreeHistory resp q le_rfl) := by
    rw [DetNonAdaptiveAlg.evalSet_eq]
    dsimp only [RandAdaptiveAlg.toNonAdaptive]
    congr 1
  rw [heval, hhist q le_rfl, ← historyOf_eq_prefixHistory, evalSet_eq_outAtHistory (A.tree ω)
    (A.depth_le ω)]

theorem RandAdaptiveAlg.acceptProb_toNonAdaptive {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.toNonAdaptive.acceptProb K = A.acceptProb K := by
  rw [RandNonAdaptiveAlg.acceptProb_eq_measureReal, RandAdaptiveAlg.acceptProb_eq_measureReal]
  change A.coin.real {ω | (A.toNonAdaptive.run ω).evalSet K = true} =
    A.coin.real {ω | evalSet (A.tree ω) K = true}
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, A.evalSet_toNonAdaptive ω K]

theorem RandAdaptiveAlg.rejectProb_toNonAdaptive {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.toNonAdaptive.rejectProb K = A.rejectProb K := by
  rw [RandNonAdaptiveAlg.rejectProb_eq_measureReal, RandAdaptiveAlg.rejectProb_eq_measureReal]
  change A.coin.real {ω | (A.toNonAdaptive.run ω).evalSet K = false} =
    A.coin.real {ω | evalSet (A.tree ω) K = false}
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, A.evalSet_toNonAdaptive ω K]

/-- **Adaptive Two-Sided Lower Bound (`intro.tex:82`)**:
there exist constants $\varepsilon > 0$, $c_{\mathrm{ad}} > 0$, and $n_0 \in \mathbb{N}$ such that
for all $n \ge n_0$ and all $q \in \mathbb{N}$ with $q \le c_{\mathrm{ad}} \ln n$, no $q$-query
randomized (adaptive) $\varepsilon$-tester for convexity over $\mathbb{R}^n$ with respect to
$N(0, I_n)$ exists. -/
theorem twoSided_adaptive_lower_bound :
    ∃ (ε c_ad : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c_ad ∧
      ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ c_ad * Real.log (n : ℝ) →
        ¬ ∃ A : RandAdaptiveAlg n q, IsConvexityTester A ε := by
  obtain ⟨ε, n₀, hε_pos, hnonad⟩ := twoSided_nonadaptive_lower_bound (c := 1 / 8) (by norm_num)
  set c_ad : ℝ := 1 / (8 * Real.log 2)
  have hc_ad_pos : 0 < c_ad := by dsimp [c_ad]; positivity
  refine ⟨ε, c_ad, max n₀ 2, hε_pos, hc_ad_pos, fun n hn q hq ⟨A, hA⟩ ↦ ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2q_le : ((2 ^ q : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - 1 / 8) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) q,
      Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.2 ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul := mul_le_mul_of_nonneg_left hq hlog2_pos.le
    have hc : Real.log 2 * (c_ad * Real.log (n : ℝ)) = Real.log (n : ℝ) * (1 / 8 : ℝ) := by
      dsimp [c_ad]; field_simp
    linarith
  exact hnonad n hn_n0 (2 ^ q) h2q_le ⟨A.toNonAdaptive,
    ⟨fun K hK ↦ (A.acceptProb_toNonAdaptive K).symm ▸ hA.1 K hK,
      fun K hK ↦ (A.rejectProb_toNonAdaptive K).symm ▸ hA.2 K hK⟩⟩

/-! ### Joint non-vacuity witness on intended-domain objects -/

/-- Unconditional intended-domain non-vacuity witness for Theorem 3
(`twoSided_nonadaptive_lower_bound`) at $c = 1 / 8$: produces explicit dimension $n \ge 2$ and
positive query budget $q \ge 1$ with $q \le n^{1/4 - 1/8}$ on which every $q$-query non-adaptive
algorithm fails to $\varepsilon$-test convexity, while both non-trivial convex sets and
$\varepsilon$-far sets exist in $\mathbb{R}^n$. -/
theorem nonvacuity_twoSided_nonadaptive :
    ∃ (ε : ℝ) (n q : ℕ), 0 < ε ∧ 2 ≤ n ∧ 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - 1 / 8) ∧
      (∃ K ∈ Pconv n, K.Nonempty ∧ Kᶜ.Nonempty ∧ distToConvex K = 0) ∧
      (∃ K : Set (Euc n), ε ≤ distToConvex K) ∧
      ¬ ∃ A : RandNonAdaptiveAlg n q, IsNonAdaptiveConvexityTester A ε := by
  obtain ⟨ε, n₀, hε_pos, hlb⟩ := twoSided_nonadaptive_lower_bound (c := 1 / 8) (by norm_num)
  let n : ℕ := max n₀ 2
  have hn_ge : n₀ ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - 1 / 8) :=
    Real.one_le_rpow (Nat.one_le_cast.2 (by omega)) (by norm_num)
  have hno_tester := hlb n hn_ge 1 (by simpa using h1_le_rpow)
  have hex_far : ∃ K : Set (Euc n), ε ≤ distToConvex K := by
    by_contra! hall_lt
    let A_triv : RandNonAdaptiveAlg n 1 :=
      { State := Unit
        instMeas := inferInstance
        coin := Measure.dirac ()
        isProb := inferInstance
        run := fun _ ↦ { queries := fun _ ↦ 0, decideOut := fun _ ↦ true }
        measurable_queries := fun _ ↦ measurable_const
        measurable_decideOut := fun _ ↦ measurable_const }
    refine hno_tester ⟨A_triv, ⟨fun K _ ↦ ?_, fun K hK ↦ False.elim ((hall_lt K).not_ge hK)⟩⟩
    rw [RandNonAdaptiveAlg.acceptProb_eq_measureReal]
    simp only [DetNonAdaptiveAlg.evalSet_eq, A_triv, measureReal_def]
    simp; norm_num
  exact ⟨ε, n, 1, hε_pos, hn2, le_rfl, by simpa using h1_le_rpow,
    nonvacuity_convex_halfspace hn2, hex_far, hno_tester⟩

end Papers.arxiv_2410_17958
