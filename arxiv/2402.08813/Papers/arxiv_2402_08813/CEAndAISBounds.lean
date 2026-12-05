module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813, https://arxiv.org/abs/2402.08813. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.IPMBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Specialized IPM Corollaries (`cor:AIS_sup`) and Certainty Equivalence Bounds (`Section 5.4`)

Total variation, Wasserstein-1, and weighted total variation specializations (`cor:AIS_sup`) of
the open-loop IPM approximation theorem, together with additive-noise stochastic vs. deterministic
MDPs (`ceStochMDP`, `ceDetMDP`), the Wasserstein certainty-equivalence bound (`eq:CE-bound`), and
the `w = 1 + V^\star` multiplicative sandwich remark (`Section 5.4`).

## Main declarations

* `Papers.arxiv_2402_08813.cor_AIS_sup_tv`,
  `Papers.arxiv_2402_08813.cor_AIS_sup_tv_of_ne_top`: total-variation specialization (`etvDist`
  / `tvDist`, `1/2 Span`).
* `Papers.arxiv_2402_08813.cor_AIS_sup_was_of_lip_ne_top`,
  `Papers.arxiv_2402_08813.cor_AIS_sup_was`,
  `Papers.arxiv_2402_08813.cor_AIS_sup_was_of_ne_top`: Wasserstein-1 specialization.
* `Papers.arxiv_2402_08813.cor_AIS_sup_wtv`,
  `Papers.arxiv_2402_08813.cor_AIS_sup_wtv_of_ne_top`: weighted total-variation specialization.
* `Papers.arxiv_2402_08813.ceStochMDP`, `Papers.arxiv_2402_08813.ceDetMDP`,
  `Papers.arxiv_2402_08813.modelCostDistMax_ceStochMDP_ceDetMDP`,
  `Papers.arxiv_2402_08813.one_le_of_eq_one_add_origOptVal`: additive-noise and deterministic
  MDPs and weight positivity for `w = 1 + V^\star`.
* `Papers.arxiv_2402_08813.thm_certainty_equivalence_was`,
  `Papers.arxiv_2402_08813.thm_certainty_equivalence_was_of_ne_top`,
  `Papers.arxiv_2402_08813.remark_certainty_equivalence_one_add_optVal`: certainty equivalence
  bounds (`eq:CE-bound` and `1 + V^\star` remark).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813`, Sections 5.3–5.4):
`cor:AIS_sup` (`1184-1221`) and Section 5.4 (`1225-1268`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_08813

/-! ### 1. Total Variation, Wasserstein, and Weighted TV Corollaries (`cor:AIS_sup`) -/

section SpecializedIPMs

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

omit [MeasurableSpace S] [MeasurableSpace A] in
private lemma toReal_cor_AIS_sup_of_ofReal {r α₁ γ κ : ℝ} (hα₁ : 0 < α₁) (hγ : 0 ≤ γ)
    (hγκ : γ * κ < 1) {e m k : ℝ≥0∞} (hle : ENNReal.ofReal r ≤
      ENNReal.ofReal (2 / (α₁ * (1 - γ * κ))) * (e + ENNReal.ofReal γ * m * k))
    (he : e ≠ ⊤) (hm : m ≠ ⊤) (hk : k ≠ ⊤) :
    r ≤ (2 / (α₁ * (1 - γ * κ))) * (e.toReal + γ * m.toReal * k.toReal) := by
  have hmk : ENNReal.ofReal γ * m * k ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hk
  have hr : ENNReal.ofReal (2 / (α₁ * (1 - γ * κ))) * (e + ENNReal.ofReal γ * m * k) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨he, hmk⟩)
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hr).mp hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add he hmk, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg zero_le_two (mul_pos hα₁ (sub_pos.mpr hγκ)).le),
    ENNReal.toReal_ofReal hγ] at h1

private lemma bellmanMaxMismatchAlpha_le_of_kernel_bound (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    (v : measurableWeightedSubmodule S w) (C : ℝ≥0∞) (D : S → A → ℝ≥0∞)
    (hk : ∀ s a, ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤ C * D s a) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≤
      modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * C * ⨆ (s : S) (a : A), D s a / ENNReal.ofReal (w s) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have h1_α : ∀ a : A, IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w (openLoopPolicy a) :=
    fun a ↦ (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ (openLoopPolicy a)).mpr (h1 a)
  rw [bellmanMaxMismatchAlpha_def,
    bellmanMaxMismatch_eq_iSup_openLoop hw h1_α h2 (mem_measurableWeightedSubmodule_iff.mp v.2)]
  set R := modelCostDistMax M Mhat α₁ α₂ w +
    ENNReal.ofReal M.γ * C * ⨆ (s' : S) (a' : A), D s' a' / ENNReal.ofReal (w s')
  refine iSup_le fun a ↦ ?_
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  · refine (ENNReal.ofReal_le_iff_le_toReal hR).mpr ?_
    rw [bellmanMismatchPolicy_def]
    refine (WeightedSupFun.norm_le_iff ENNReal.toReal_nonneg).mpr fun s ↦
      (div_le_iff₀ (zero_lt_one.trans_le (hw s))).mp ((ENNReal.ofReal_le_iff_le_toReal hR).mp ?_)
    have hws : 0 < w s := zero_lt_one.trans_le (hw s)
    rw [WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply, bellmanOpReal_def,
      bellmanOpReal_def, policyCost_affineMDP M α₁ α₂ hα₁ _ ((h1 a).integrable_cost s),
      affineMDP_γ, policyNextKernel_affineMDP, hγ, policyCost_openLoopPolicy,
      policyCost_openLoopPolicy, policyNextKernel_openLoopPolicy, policyNextKernel_openLoopPolicy]
    set dc := α₁ * M.cost (s, a) + α₂ - Mhat.cost (s, a)
    set di := ∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
      ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))
    have htri : |dc + M.γ * di| ≤ |dc| + M.γ * |di| := by
      simpa [abs_mul, abs_of_nonneg M.γ_nonneg] using abs_add_le dc (M.γ * di)
    rw [show (α₁ * M.cost (s, a) + α₂ + M.γ * ∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a))) -
      (Mhat.cost (s, a) + M.γ * ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))) =
      dc + M.γ * di by dsimp only [dc, di]; ring]
    have hcost : ENNReal.ofReal (|dc| / w s) ≤ modelCostDistMax M Mhat α₁ α₂ w :=
      (modelCostDistMax_def M Mhat α₁ α₂ w).symm ▸ le_iSup₂ (f := fun s' a' ↦
        ENNReal.ofReal (|α₁ * M.cost (s', a') + α₂ - Mhat.cost (s', a')| / w s')) s a
    have hker : ENNReal.ofReal (M.γ * (|di| / w s)) ≤
        ENNReal.ofReal M.γ * C * ⨆ (s' : S) (a' : A), D s' a' / ENNReal.ofReal (w s') := by
      rw [ENNReal.ofReal_mul M.γ_nonneg, ENNReal.ofReal_div_of_pos hws, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ENNReal.div_le_div_right (hk s a) _).trans ?_) zero_le
      rw [mul_div_assoc]; gcongr
      exact le_iSup₂ (f := fun s' a' ↦ D s' a' / ENNReal.ofReal (w s')) s a
    exact (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right htri hws.le).trans_eq
      (by ring))).trans <| (ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hws.le)
        (mul_nonneg M.γ_nonneg (div_nonneg (abs_nonneg _) hws.le))).le.trans
        (add_le_add hcost hker)

omit [MeasurableSpace S] [MeasurableSpace A] in
private lemma toReal_iSup₂_ofReal_div_eq_sSup {g : S → A → ℝ} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hg_nn : ∀ s a, 0 ≤ g s a)
    (hne_top : (⨆ (s : S) (a : A), ENNReal.ofReal (g s a) / ENNReal.ofReal (w s)) ≠ ⊤) :
    (⨆ (s : S) (a : A), ENNReal.ofReal (g s a) / ENNReal.ofReal (w s)).toReal =
      sSup (Set.range fun p : S × A ↦ g p.1 p.2 / w p.1) := by
  have hpt : ∀ s a, ENNReal.ofReal (g s a) / ENNReal.ofReal (w s) = ENNReal.ofReal (g s a / w s) :=
    fun s a ↦ (ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le (hw s))).symm
  have heq : (⨆ (s : S) (a : A), ENNReal.ofReal (g s a) / ENNReal.ofReal (w s)) =
      ENNReal.ofReal (sSup (Set.range fun p : S × A ↦ g p.1 p.2 / w p.1)) := by
    rcases isEmpty_or_nonempty (S × A) with hE | hNE
    · have hsup : (⨆ (s : S) (a : A), ENNReal.ofReal (g s a) / ENNReal.ofReal (w s)) = 0 := by
        rcases isEmpty_prod.mp hE with hS | hA <;> simp
      rw [hsup, Set.range_eq_empty_iff.mpr hE, Real.sSup_empty, ENNReal.ofReal_zero]
    · have hpt_le : ∀ s a, g s a / w s ≤
          (⨆ (s' : S) (a' : A), ENNReal.ofReal (g s' a') / ENNReal.ofReal (w s')).toReal :=
        fun s a ↦ (ENNReal.ofReal_le_iff_le_toReal hne_top).mp <|
          hpt s a ▸ le_iSup₂ (f := fun s a ↦ ENNReal.ofReal (g s a) / ENNReal.ofReal (w s)) s a
      refine le_antisymm (iSup₂_le fun s a ↦ ?_) ((ENNReal.ofReal_le_iff_le_toReal hne_top).mpr
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨s, a⟩, rfl⟩; exact hpt_le s a)))
      rw [hpt s a]
      exact ENNReal.ofReal_le_ofReal (le_csSup ⟨_, by rintro _ ⟨⟨s, a⟩, rfl⟩; exact hpt_le s a⟩
        ⟨(s, a), rfl⟩)
  rw [heq, ENNReal.toReal_ofReal]
  exact Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦
    hp ▸ div_nonneg (hg_nn p.1 p.2) (zero_le_one.trans (hw p.1))

private lemma kernel_integral_sub_le_tv (M Mhat : MDP S A) {w : S → ℝ} {v : WeightedSupFun S w}
    (hv_m : Measurable v) [Nonempty S] (s : S) (a : A) :
    ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      ((1 / 2 : ℝ≥0∞) * spanSemi (v : S → ℝ)) *
        etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)) := by
  have _ := M.isMarkovKernel_kernel; have _ := Mhat.isMarkovKernel_kernel
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩
  by_cases hspan : spanSemi (v : S → ℝ) = ⊤
  · by_cases htv0 : etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)) = 0
    · simp [MeasureTheory.etvDist_eq_zero_iff.mp htv0]
    · rw [hspan, ENNReal.mul_top hhalf, ENNReal.top_mul htv0]; exact le_top
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    have hbdd : ∀ s' : S, |v s'| ≤ ((spanSemi (v : S → ℝ)).toReal + |v s₀|) * 1 := fun s' ↦ by
      have hdiff := (ENNReal.ofReal_le_iff_le_toReal hspan).mp (by
        rw [spanSemi_def]; exact le_iSup₂ (f := fun x y ↦ ENNReal.ofReal |v x - v y|) s' s₀)
      linarith [show |v s'| ≤ |v s' - v s₀| + |v s₀| by
        simpa [sub_add_cancel] using abs_add_le (v s' - v s₀) (v s₀)]
    let v₁ : WeightedSupFun S (fun _ ↦ 1) :=
      weightedSupFunOf (v : S → ℝ) (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) hbdd
    have hv1_eq : (v₁ : S → ℝ) = (v : S → ℝ) := funext fun s' ↦ weightedSupFunOf_apply _ _ _ s'
    let v₁Sub : measurableWeightedSubmodule S (fun _ ↦ 1) :=
      ⟨v₁, mem_measurableWeightedSubmodule_iff.mpr (hv1_eq ▸ hv_m)⟩
    have h1 := eq_IPM_main_of_minkowski_ne_top (F := ipmSetTV S) (f := v₁Sub)
      (ν₁ := M.kernel (s, a)) (ν₂ := Mhat.kernel (s, a)) (minkowskiRel_ipmSetTV_ne_top v₁Sub)
      fun h0 ↦ by
        rw [minkowskiRel_ipmSetTV] at h0
        obtain ⟨c, hc⟩ := (spanSemi_eq_zero_iff_const (v₁Sub : S → ℝ)).mp
          ((mul_eq_zero.mp h0).resolve_left hhalf)
        simp [hc, integral_const, probReal_univ]
    rwa [minkowskiRel_ipmSetTV, ipmDist_ipmSetTV_eq_etvDist,
      show (v₁Sub : S → ℝ) = (v : S → ℝ) from hv1_eq] at h1

/-- `Corollary \ref{cor:AIS_sup}`, part 1 (`main.tex:1187-1197`) in `ℝ≥0∞`. -/
theorem cor_AIS_sup_tv {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * ((1 / 2 : ℝ≥0∞) * spanSemi (hDP.hatOptVal : S → ℝ)) *
          ⨆ (s : S) (a : A),
            etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · simp [WeightedSupFun.norm_def, Set.range_eq_empty_iff.mpr hE]
  have h1 := thm_alpha_beta_openloop_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  have h2 := bellmanMaxMismatchAlpha_le_of_kernel_bound M Mhat hDP.γ_eq α₁ α₂ hα₁ hw
    hopen.openLoop_orig hopen.openLoop_hat hDP.hatOptValSub
    ((1 / 2 : ℝ≥0∞) * spanSemi (hDP.hatOptVal : S → ℝ))
    (fun s a ↦ etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)))
    (kernel_integral_sub_le_tv M Mhat (mem_valueSet_iff.mp hDP.hatOptVal_mem).1)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)

/-- `Corollary \ref{cor:AIS_sup}`, part 1 (`main.tex:1187-1197`) in finite `ℝ` using `tvDist`. -/
theorem cor_AIS_sup_tv_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤) (hspan : spanSemi (hDP.hatOptVal : S → ℝ) ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistMax M Mhat α₁ α₂ w).toReal +
        M.γ * ((1 / 2 : ℝ) * (spanSemi (hDP.hatOptVal : S → ℝ)).toReal) *
          sSup (Set.range fun p : S × A ↦ tvDist (M.kernel p) (Mhat.kernel p) / w p.1)) := by
  have _ := M.isMarkovKernel_kernel; have _ := Mhat.isMarkovKernel_kernel
  have hsup_eq : (⨆ (s : S) (a : A), ENNReal.ofReal (tvDist (M.kernel (s, a))
      (Mhat.kernel (s, a))) / ENNReal.ofReal (w s)) = ⨆ (s : S) (a : A),
      etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s) := by
    simp_rw [MeasureTheory.ofReal_tvDist]
  have hsup_le : (⨆ (s : S) (a : A),
      etvDist (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)) ≤ 2 :=
    iSup₂_le fun s a ↦ (ENNReal.div_le_div_left
      (by simpa using ENNReal.ofReal_le_ofReal (hw s) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (w s)) _).trans
      (by simpa [div_one, measure_univ, one_add_one_eq_two] using
        MeasureTheory.etvDist_le_add (μ := M.kernel (s, a)) (ν := Mhat.kernel (s, a)))
  have hreal := toReal_cor_AIS_sup_of_ofReal hα₁ M.γ_nonneg hπhat_stM.γ_mul_κ_lt_one
    (cor_AIS_sup_tv hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH) hcost
    (ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero) hspan)
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hsup_le)
  have hsup_real := toReal_iSup₂_ofReal_div_eq_sSup hw (fun _ _ ↦ MeasureTheory.tvDist_nonneg)
    (by rw [hsup_eq]; exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top hsup_le)
  rw [hsup_eq] at hsup_real
  rwa [show ((1 / 2 : ℝ≥0∞) * spanSemi (hDP.hatOptVal : S → ℝ)).toReal = (1 / 2 : ℝ) *
      (spanSemi (hDP.hatOptVal : S → ℝ)).toReal by
        rw [ENNReal.toReal_mul, one_div, ENNReal.toReal_inv]; norm_num, hsup_real] at hreal

private lemma kernel_integral_sub_le_was_of_ne_top [MetricSpace S] (M Mhat : MDP S A) {w : S → ℝ}
    {κ κhat : ℝ} (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    (v : measurableWeightedSubmodule S w) (hlip : lipSemi (v : S → ℝ) ≠ ⊤) (s : S) (a : A) :
    ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      lipSemi (v : S → ℝ) * wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)) := by
  have hm_orig := (h1 a).openLoop_kernel_mem_probWeightedSet s
  have hm_hat := (h2 a).openLoop_kernel_mem_probWeightedSet s
  have h0 := eq_IPM_main_of_minkowski_ne_top (F := ipmSetWas S w) (f := v)
    (ν₁ := M.kernel (s, a)) (ν₂ := Mhat.kernel (s, a)) (by rwa [minkowskiRel_ipmSetWas])
    fun hzero ↦ by
      rw [minkowskiRel_ipmSetWas] at hzero
      obtain ⟨c, hc⟩ := (lipSemi_eq_zero_iff_const (v : S → ℝ)).mp hzero
      have _ := (mem_probWeightedSet_iff.mp hm_orig).1
      have _ := (mem_probWeightedSet_iff.mp hm_hat).1
      simp [hc, integral_const, probReal_univ]
  rw [minkowskiRel_ipmSetWas] at h0
  exact h0.trans (by gcongr; exact ipmDist_ipmSetWas_le_wassersteinEDist hm_orig hm_hat)

/-- `Corollary \ref{cor:AIS_sup}`, part 2 (`main.tex:1199-1208`) under `lipSemi \hat V^\star ≠ ⊤`
on any `[MetricSpace S] [MeasurableSpace S]`. -/
theorem cor_AIS_sup_was_of_lip_ne_top [MetricSpace S] {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hlip : lipSemi (hDP.hatOptVal : S → ℝ) ≠ ⊤) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * lipSemi (hDP.hatOptVal : S → ℝ) * ⨆ (s : S) (a : A),
          wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)) := by
  refine (thm_alpha_beta_openloop_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM
    hπhat_stH).trans ?_
  gcongr
  exact bellmanMaxMismatchAlpha_le_of_kernel_bound M Mhat hDP.γ_eq α₁ α₂ hα₁ hw
    hopen.openLoop_orig hopen.openLoop_hat hDP.hatOptValSub (lipSemi (hDP.hatOptVal : S → ℝ))
    (fun s a ↦ wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)))
    (kernel_integral_sub_le_was_of_ne_top M Mhat hopen.openLoop_orig hopen.openLoop_hat
      hDP.hatOptValSub hlip)

/-- `Corollary \ref{cor:AIS_sup}`, part 2 (`main.tex:1199-1208`) in `ℝ≥0∞` on any Polish Borel
metric space, valid without assuming `lipSemi \hat V^\star ≠ ⊤`. -/
theorem cor_AIS_sup_was [MetricSpace S] [PolishSpace S] [BorelSpace S] {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * lipSemi (hDP.hatOptVal : S → ℝ) * ⨆ (s : S) (a : A),
          wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)) := by
  by_cases hlip : lipSemi (hDP.hatOptVal : S → ℝ) = ⊤
  · have _ := M.isMarkovKernel_kernel; have _ := Mhat.isMarkovKernel_kernel
    have h1 := thm_alpha_beta_openloop_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr
      hπhat_stM hπhat_stH
    have h2 := bellmanMaxMismatchAlpha_le_of_kernel_bound M Mhat hDP.γ_eq α₁ α₂ hα₁ hw
      hopen.openLoop_orig hopen.openLoop_hat hDP.hatOptValSub (lipSemi (hDP.hatOptVal : S → ℝ))
      (fun s a ↦ wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a))) fun s a ↦ by
        by_cases hw0 : wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)) = 0
        · simp [eq_of_wassersteinEDist_eq_zero one_ne_zero
            (M.kernel (s, a)) (Mhat.kernel (s, a)) hw0]
        · rw [hlip, ENNReal.top_mul hw0]; exact le_top
    exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
  · exact cor_AIS_sup_was_of_lip_ne_top hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr
      hπhat_stM hπhat_stH hlip

/-- `Corollary \ref{cor:AIS_sup}`, part 2 (`main.tex:1199-1208`) in finite `ℝ` form. -/
theorem cor_AIS_sup_was_of_ne_top [MetricSpace S] {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤) (hlip : lipSemi (hDP.hatOptVal : S → ℝ) ≠ ⊤)
    (hwas : (⨆ (s : S) (a : A),
      wassersteinEDist 1 (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)) ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistMax M Mhat α₁ α₂ w).toReal + M.γ *
        (lipSemi (hDP.hatOptVal : S → ℝ)).toReal * (⨆ (s : S) (a : A), wassersteinEDist 1
          (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)).toReal) :=
  toReal_cor_AIS_sup_of_ofReal hα₁ M.γ_nonneg hπhat_stM.γ_mul_κ_lt_one
    (cor_AIS_sup_was_of_lip_ne_top hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH hlip)
    hcost hlip hwas

/-- `Corollary \ref{cor:AIS_sup}`, part 3 (`main.tex:1209-1220`): weighted TV in `ℝ≥0∞`. -/
theorem cor_AIS_sup_wtv {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * oscWeightSemi w (hDP.hatOptVal : S → ℝ) * ⨆ (s : S) (a : A),
          ENNReal.ofReal (weightedTVDist w (M.kernel (s, a)) (Mhat.kernel (s, a))) /
            ENNReal.ofReal (w s)) := by
  have h1 := thm_weighted_IPM_part4_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
    (ipmSetWeightedTV S w)
    (fun h0 _ _ hν₁ hν₂ ↦ by
      rw [minkowskiRel_ipmSetWeightedTV hw] at h0
      obtain ⟨c, hc⟩ := (oscWeightSemi_eq_zero_iff_const hw _).mp h0
      have _ := (mem_probWeightedSet_iff.mp hν₁).1; have _ := (mem_probWeightedSet_iff.mp hν₂).1
      simp [hc, integral_const, probReal_univ])
    (fun htop _ _ _ ↦ absurd htop (minkowskiRel_ipmSetWeightedTV_ne_top hw hDP.hatOptValSub))
  rw [minkowskiRel_ipmSetWeightedTV hw] at h1
  refine h1.trans_eq ?_; congr 3; rw [modelKernelDistMax_def]
  exact iSup_congr fun s ↦ iSup_congr fun a ↦ by
    rw [ipmDist_ipmSetWeightedTV_eq_weightedTVDist hw
      ((hopen.openLoop_orig a).openLoop_kernel_mem_probWeightedSet s)
      ((hopen.openLoop_hat a).openLoop_kernel_mem_probWeightedSet s)]

/-- `Corollary \ref{cor:AIS_sup}`, part 3 (`main.tex:1209-1220`) in finite `ℝ`. -/
theorem cor_AIS_sup_wtv_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤)
    (hwtv : (⨆ (s : S) (a : A),
      ENNReal.ofReal (weightedTVDist w (M.kernel (s, a)) (Mhat.kernel (s, a))) /
        ENNReal.ofReal (w s)) ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistMax M Mhat α₁ α₂ w).toReal +
        M.γ * (oscWeightSemi w (hDP.hatOptVal : S → ℝ)).toReal * sSup (Set.range fun p : S × A ↦
          weightedTVDist w (M.kernel p) (Mhat.kernel p) / w p.1)) := by
  have hreal := toReal_cor_AIS_sup_of_ofReal hα₁ M.γ_nonneg hπhat_stM.γ_mul_κ_lt_one
    (cor_AIS_sup_wtv hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH)
    hcost (oscWeightSemi_ne_top hw hDP.hatOptVal) hwtv
  rwa [toReal_iSup₂_ofReal_div_eq_sSup hw (fun _ _ ↦ weightedTVDist_nonneg _ _ _) hwtv] at hreal

end SpecializedIPMs

/-! ### 2. Certainty Equivalence (`Section 5.4`, `eq:CE-bound`, and `1 + V^\star` Remark) -/

section CEStoch

variable {E A : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSpace A]
  (f : E × A → E) (hf : Measurable f) (νN : Measure E) [IsProbabilityMeasure νN]
  (cost : E × A → ℝ) (hcost : Measurable cost) (cMin : ℝ) (hcMin : ∀ sa, cMin ≤ cost sa)
  (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)

/-- Stochastic additive-noise MDP `S_{t+1} = f(S_t, A_t) + N_t` (`eq:stochastic`). -/
def ceStochMDP : MDP E A where
  kernel := addNoiseKernel f hf νN
  isMarkovKernel_kernel := instIsMarkovKernelAddNoiseKernel f hf νN
  cost := cost; measurable_cost := hcost; cMin := cMin; cMin_le := hcMin
  γ := γ; γ_pos := hγ0; γ_lt_one := hγ1

/-- Definitional expansion of `ceStochMDP`. -/
theorem ceStochMDP_def : ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1 =
    { kernel := addNoiseKernel f hf νN
      isMarkovKernel_kernel := instIsMarkovKernelAddNoiseKernel f hf νN
      cost := cost, measurable_cost := hcost, cMin := cMin, cMin_le := hcMin
      γ := γ, γ_pos := hγ0, γ_lt_one := hγ1 } := (rfl)

@[simp] theorem ceStochMDP_kernel :
    (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1).kernel = addNoiseKernel f hf νN := (rfl)
@[simp] theorem ceStochMDP_cost (sa : E × A) :
    (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1).cost sa = cost sa := (rfl)
@[simp] theorem ceStochMDP_cMin :
    (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1).cMin = cMin := (rfl)
@[simp] theorem ceStochMDP_γ :
    (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1).γ = γ := (rfl)

end CEStoch

section CEDet

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] (f : E × A → E) (hf : Measurable f)
  (cost : E × A → ℝ) (hcost : Measurable cost) (cMin : ℝ) (hcMin : ∀ sa, cMin ≤ cost sa)
  (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)

/-- Deterministic certainty-equivalent MDP `S_{t+1} = f(S_t, A_t)` (`eq:deterministic`). -/
def ceDetMDP : MDP E A where
  kernel := Kernel.deterministic f hf; isMarkovKernel_kernel := inferInstance
  cost := cost; measurable_cost := hcost; cMin := cMin; cMin_le := hcMin
  γ := γ; γ_pos := hγ0; γ_lt_one := hγ1

/-- Definitional expansion of `ceDetMDP`. -/
theorem ceDetMDP_def : ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1 =
    { kernel := Kernel.deterministic f hf, isMarkovKernel_kernel := inferInstance
      cost := cost, measurable_cost := hcost, cMin := cMin, cMin_le := hcMin
      γ := γ, γ_pos := hγ0, γ_lt_one := hγ1 } := (rfl)

@[simp] theorem ceDetMDP_kernel :
    (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1).kernel = Kernel.deterministic f hf := (rfl)
@[simp] theorem ceDetMDP_cost (sa : E × A) :
    (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1).cost sa = cost sa := (rfl)
@[simp] theorem ceDetMDP_cMin :
    (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1).cMin = cMin := (rfl)
@[simp] theorem ceDetMDP_γ : (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1).γ = γ := (rfl)

end CEDet

section CEBasic

/-- Since `ceStochMDP` and `ceDetMDP` share the same per-step cost,
`modelCostDistMax ceStochMDP ceDetMDP 1 0 w = 0`. -/
@[simp] theorem modelCostDistMax_ceStochMDP_ceDetMDP {E A : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSpace A] (f : E × A → E) (hf : Measurable f) (νN : Measure E)
    [IsProbabilityMeasure νN] (cost : E × A → ℝ) (hcost : Measurable cost) (cMin : ℝ)
    (hcMin : ∀ sa, cMin ≤ cost sa) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (w : E → ℝ) :
    modelCostDistMax (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) 1 0 w = 0 := by simp [modelCostDistMax_def]

/-- When `0 ≤ M.cMin` and `∀ s, w s = 1 + hDP.origOptVal s`, we have `1 ≤ w s` for all `s`. -/
theorem one_le_of_eq_one_add_origOptVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M Mhat : MDP S A} {w : S → ℝ} (hc : 0 ≤ M.cMin) (hDP : AssmDPSolvable M Mhat w)
    (hw_eq : ∀ s, w s = 1 + hDP.origOptVal s) (s : S) : 1 ≤ w s := by
  have hlb := (mem_valueSet_iff.mp hDP.origOptVal_mem).2 s
  have hcdiv : 0 ≤ M.cMinDiv := by rw [MDP.cMinDiv_def]; exact div_nonneg hc M.one_sub_γ_pos.le
  linarith [hw_eq s]

end CEBasic

section CEBounds

variable {E A : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [MeasurableSpace A] (f : E × A → E) (hf : Measurable f) (νN : Measure E)
  [IsProbabilityMeasure νN] (cost : E × A → ℝ) (hcost : Measurable cost) (cMin : ℝ)
  (hcMin : ∀ sa, cMin ≤ cost sa) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)

private lemma bellmanMaxMismatch_ce_eq_zero_of_integral_norm_eq_zero
    (hνN : Integrable (fun η : E ↦ ‖η‖) νN) (hint0 : ∫ η, ‖η‖ ∂νN = 0) {w : E → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) w)
    (hopen : AssmOpenloop (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP) :
    bellmanMaxMismatch (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) w hDP.hatOptVal = 0 := by
  have hae : ∀ᵐ η ∂νN, η = 0 := ((integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun η ↦ norm_nonneg η) hνN).mp hint0).mono fun η hη ↦ norm_eq_zero.mp hη
  have hv_m : Measurable (hDP.hatOptVal : E → ℝ) := (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
  rw [bellmanMaxMismatch_eq_iSup_openLoop hw hopen.openLoop_orig hopen.openLoop_hat hv_m]
  refine le_antisymm (iSup_le fun a ↦ le_of_eq (ENNReal.ofReal_eq_zero.mpr ?_)) zero_le
  have : IsPosWeight w := isPosWeight_of_one_le hw
  rw [bellmanMismatchPolicy_def]
  refine le_of_eq (norm_eq_zero.mpr (WeightedSupFun.ext fun s ↦ ?_))
  rw [WeightedSupFun.coe_zero, WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply,
    bellmanOpReal_def, bellmanOpReal_def, policyCost_openLoopPolicy, policyCost_openLoopPolicy,
    policyNextKernel_openLoopPolicy, policyNextKernel_openLoopPolicy, ceStochMDP_cost,
    ceDetMDP_cost, ceStochMDP_γ, ceDetMDP_γ, ceStochMDP_kernel, ceDetMDP_kernel,
    Kernel.deterministic_apply, addNoiseKernel_apply,
    integral_map (measurable_const_add _).aemeasurable hv_m.aestronglyMeasurable,
    integral_congr_ae (g := fun _ ↦ hDP.hatOptVal (f (s, a))) (hae.mono fun η hη ↦ by simp [hη]),
    integral_const, probReal_univ, one_smul, integral_dirac' _ _ hv_m.stronglyMeasurable, sub_self]

/-- `eq:CE-bound` (`main.tex:1257`) in `ℝ≥0∞`: performance loss of the certainty-equivalent
optimal policy `πhatstar` in `ceStochMDP`, valid without assuming `lipSemi \hat V^\star ≠ ⊤`. -/
theorem thm_certainty_equivalence_was (hνN : Integrable (fun η : E ↦ ‖η‖) νN)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {w : E → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) w)
    (hStab : AssmStability (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    (hopen : AssmOpenloop (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    {πhatstar : Kernel E A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar)
    (hπhat_stH : IsPolicyStable (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1) hw
        hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 * γ / (1 - γ * κ)) * ENNReal.ofReal (∫ η, ‖η‖ ∂νN) *
        lipSemi (hDP.hatOptVal : E → ℝ) := by
  have h1γκ : 0 < 1 - γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  by_cases hlip : lipSemi (hDP.hatOptVal : E → ℝ) = ⊤
  · by_cases hint0 : ∫ η, ‖η‖ ∂νN = 0
    · have h1 := thm_alpha_beta_openloop_hat hw 1 0 one_pos hDP hStab hopen hπhat_gr
        hπhat_stM hπhat_stH
      rw [bellmanMaxMismatchAlpha_def, affineMDP_one_zero,
        bellmanMaxMismatch_ce_eq_zero_of_integral_norm_eq_zero f hf νN cost hcost cMin hcMin γ hγ0
          hγ1 hνN hint0 hw hDP hopen, mul_zero] at h1
      exact h1.trans zero_le
    · have hint_pos := lt_of_le_of_ne (integral_nonneg fun η ↦ norm_nonneg η) (Ne.symm hint0)
      rw [hlip, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (div_pos (mul_pos two_pos
        hγ0) h1γκ)).ne' (ENNReal.ofReal_pos.mpr hint_pos).ne')]; exact le_top
  · have hcor := cor_AIS_sup_was_of_lip_ne_top hw 1 0 one_pos hDP hStab hopen hπhat_gr
      hπhat_stM hπhat_stH hlip
    rw [modelCostDistMax_ceStochMDP_ceDetMDP, zero_add, one_mul, ceStochMDP_γ] at hcor
    have hsup_le : (⨆ (s : E) (a : A),
        wassersteinEDist 1 ((ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1).kernel (s, a))
          ((ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1).kernel (s, a)) / ENNReal.ofReal (w s)) ≤
        ENNReal.ofReal (∫ η, ‖η‖ ∂νN) := iSup₂_le fun s a ↦ by
      rw [ceStochMDP_kernel, ceDetMDP_kernel, Kernel.deterministic_apply,
        wassersteinEDist_addNoiseKernel_dirac f hf νN hνN hd s a]
      exact (ENNReal.div_le_div_left (by simpa using ENNReal.ofReal_le_ofReal (hw s) :
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal (w s)) _).trans (div_one _).le
    refine hcor.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup_le zero_le)
      zero_le).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, show ENNReal.ofReal (2 / (1 - γ * κ)) * ENNReal.ofReal γ =
      ENNReal.ofReal (2 * γ / (1 - γ * κ)) by
        rw [← ENNReal.ofReal_mul (div_nonneg zero_le_two h1γκ.le)]; congr 1; ring,
      mul_right_comm _ (lipSemi _) (ENNReal.ofReal _)]

/-- `eq:CE-bound` (`main.tex:1257`) in finite `ℝ` form when `lipSemi \hat V^\star ≠ ⊤`. -/
theorem thm_certainty_equivalence_was_of_ne_top (hνN : Integrable (fun η : E ↦ ‖η‖) νN)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {w : E → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) w)
    (hStab : AssmStability (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    (hopen : AssmOpenloop (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    {πhatstar : Kernel E A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar)
    (hπhat_stH : IsPolicyStable (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar)
    (hlip : lipSemi (hDP.hatOptVal : E → ℝ) ≠ ⊤) :
    ‖policyValueFun (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1) hw hπhat_stM -
        hDP.origOptVal‖ ≤
      (2 * γ / (1 - γ * κ)) * (∫ η, ‖η‖ ∂νN) * (lipSemi (hDP.hatOptVal : E → ℝ)).toReal := by
  have hc_nn : 0 ≤ 2 * γ / (1 - γ * κ) :=
    div_nonneg (mul_nonneg zero_le_two hγ0.le) (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one).le
  have h1 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hlip)).mp
    (thm_certainty_equivalence_was f hf νN cost hcost cMin hcMin γ hγ0 hγ1 hνN hd hw hDP
      hStab hopen hπhat_gr hπhat_stM hπhat_stH)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn,
    ENNReal.toReal_ofReal (integral_nonneg fun η ↦ norm_nonneg η)] at h1

/-- Remark (`main.tex:1261-1267`): when `0 ≤ cMin` and `w = 1 + V^\star`, the certainty-equivalence
value function satisfies
`V^\star(s) ≤ V^{\hat\pi^\star}(s) ≤ (1 + (2 γ / (1 - γ κ)) 𝔼[‖N‖] Lip(\hat V^\star)) *
(1 + V^\star(s))`. -/
theorem remark_certainty_equivalence_one_add_optVal (hνN : Integrable (fun η : E ↦ ‖η‖) νN)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) (hcMin0 : 0 ≤ cMin) {w : E → ℝ} {κ : ℝ}
    (hDP : AssmDPSolvable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) w)
    (hw_eq : ∀ s, w s = 1 + hDP.origOptVal s)
    (hStab : AssmStability (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    (hopen : AssmOpenloop (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
      (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w hDP)
    {πhatstar : Kernel E A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar)
    (hπhat_stH : IsPolicyStable (ceDetMDP f hf cost hcost cMin hcMin γ hγ0 hγ1) κ w πhatstar)
    (hlip : lipSemi (hDP.hatOptVal : E → ℝ) ≠ ⊤) (s : E) :
    hDP.origOptVal s ≤ policyValueFun (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
        (one_le_of_eq_one_add_origOptVal
          ((ceStochMDP_cMin f hf νN cost hcost cMin hcMin γ hγ0 hγ1).symm ▸ hcMin0) hDP hw_eq)
        hπhat_stM s ∧
      policyValueFun (ceStochMDP f hf νN cost hcost cMin hcMin γ hγ0 hγ1)
        (one_le_of_eq_one_add_origOptVal
          ((ceStochMDP_cMin f hf νN cost hcost cMin hcMin γ hγ0 hγ1).symm ▸ hcMin0) hDP hw_eq)
        hπhat_stM s ≤
        (1 + (2 * γ / (1 - γ * κ)) * (∫ η, ‖η‖ ∂νN) * (lipSemi (hDP.hatOptVal : E → ℝ)).toReal) *
          (1 + hDP.origOptVal s) := by
  have hw := one_le_of_eq_one_add_origOptVal
    ((ceStochMDP_cMin f hf νN cost hcost cMin hcMin γ hγ0 hγ1).symm ▸ hcMin0) hDP hw_eq
  have hnorm := thm_certainty_equivalence_was_of_ne_top f hf νN cost hcost cMin hcMin γ hγ0 hγ1
    hνN hd hw hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH hlip
  rw [hDP.origOptVal_def] at hnorm
  have hsand := policyValueFun_sub_le_optValueFun_le hw hDP.origDP hπhat_stM hnorm s
  rw [← hDP.origOptVal_def] at hsand; refine ⟨hsand.2, ?_⟩
  rw [hw_eq s] at hsand; rw [one_add_mul]; linarith [hsand.1]

end CEBounds

end Papers.arxiv_2402_08813

end
