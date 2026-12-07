module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.BellmanContraction

/-!
# Policy and Value Error Bounds and Main Approximation Theorems

Fixed-point uniqueness in `V_w`, policy error bounds (Lemma 2, Eq. (9)), value error bounds
(Lemma 3, Eqs. (10)–(13)), main model-approximation theorems (Theorem 1 parts 1–3), and the
pointwise start-state loss bound (Eq. (14)).

## Main declarations

* `Papers.arxiv_2402_08813.policyValueFun_existsUnique_valueSet`: uniqueness of the fixed
  point of `B^π` inside the value-function cone `valueSet M w` (Lemma 1 part 3).
* `Papers.arxiv_2402_08813.norm_policyValueFun_sub_le_min`: policy error bound
  (Lemma 2, Eq. (9)).
* `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_pair_hat`,
  `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_pair_orig`,
  `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_optMismatchEReal_hat`,
  `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_optMismatch_hat`,
  `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_optMismatchEReal_orig`,
  `Papers.arxiv_2402_08813.norm_optVal_sub_hatOptVal_le_optMismatch_orig`: value error bounds
  (Lemma 3, Eqs. (10)–(13)).
* `Papers.arxiv_2402_08813.thm_bound_part1_hat`,
  `Papers.arxiv_2402_08813.thm_bound_part1_orig`,
  `Papers.arxiv_2402_08813.thm_bound_part2`,
  `Papers.arxiv_2402_08813.thm_bound_part2_opt`,
  `Papers.arxiv_2402_08813.thm_bound_part3`,
  `Papers.arxiv_2402_08813.thm_bound_part3_opt`,
  `Papers.arxiv_2402_08813.optValueFun_le_policyValueFun`,
  `Papers.arxiv_2402_08813.policyValueFun_sub_optValueFun_le_norm_mul`: main model
  approximation bounds (Theorem 1 parts 1–3) and pointwise start-state bound (Eq. (14)).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`):
* Lemma 1 part 3 (`main.tex:318-323`): `policyValueFun_existsUnique_valueSet`.
* Lemma 2 (`main.tex:415-421`, Appendix B): `norm_policyValueFun_sub_le_min`.
* Lemma 3 (`main.tex:424-445`, Appendix C):
  `norm_optVal_sub_hatOptVal_le_pair_hat`, `norm_optVal_sub_hatOptVal_le_pair_orig`,
  `norm_optVal_sub_hatOptVal_le_optMismatchEReal_hat`,
  `norm_optVal_sub_hatOptVal_le_optMismatchEReal_orig`.
* Theorem 1 and Eq. (14) (`main.tex:449-498`, Appendix D):
  `thm_bound_part1_hat`, `thm_bound_part1_orig`, `thm_bound_part2`, `thm_bound_part3`,
  `optValueFun_le_policyValueFun`, `policyValueFun_sub_optValueFun_le_norm_mul`.

## Formalization notes

No discrepancies in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

/-! ### 1. Fixed-Point Uniqueness in `V_w` and Policy Error Bound -/

section PolicyAndValueError

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Lemma 1 part 3 in `valueSet M w`: the fixed-point equation `B^π v = v` has a
unique solution inside `valueSet M w`, namely `policyValueFun M hw hπ` (whose values equal
`valueFn M π`). -/
theorem policyValueFun_existsUnique_valueSet (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    ∃! v : WeightedSupFun S w, v ∈ valueSet M w ∧ ∀ s, bellmanOpReal M π v s = v s := by
  refine ⟨policyValueFun M hw hπ, ⟨policyValueFun_mem_valueSet M hw hπ,
      bellmanOpReal_policyValueFun M hw hπ⟩, ?_⟩
  rintro v ⟨hv_mem, hv_fix⟩
  exact eq_policyValueFun_of_bellmanOpReal M hw hπ (mem_valueSet_iff.mp hv_mem).1 hv_fix

omit [MeasurableSpace S] in
/-- Pointwise contractive rearrangement lemma on `WeightedSupFun S w` for `[u - v]_w` and
`[v - u]_w` bounds with optional `ε > 0` slack. -/
theorem norm_sub_le_div_of_abs_le {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {d : ℝ} (hd0 : 0 ≤ d) {u v : WeightedSupFun S w}
    (hpt : ∀ ε > 0, ∀ s, |u s - v s| ≤ (r * ‖u - v‖ + d) * w s + ε) :
    ‖u - v‖ ≤ d / (1 - r) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hle_eps : ∀ ε > 0, ‖u - v‖ ≤ r * ‖u - v‖ + d + ε := fun ε hε ↦ by
    have hrhs_nn : 0 ≤ r * ‖u - v‖ + d + ε := by
      linarith [mul_nonneg hr0 (norm_nonneg (u - v))]
    refine (WeightedSupFun.norm_le_iff hrhs_nn).mpr fun s ↦ ?_
    rw [WeightedSupFun.coe_sub]
    calc |u s - v s| ≤ (r * ‖u - v‖ + d) * w s + ε := hpt ε hε s
      _ ≤ (r * ‖u - v‖ + d) * w s + ε * w s := by
          linarith [mul_le_mul_of_nonneg_left (hw s) hε.le]
      _ = (r * ‖u - v‖ + d + ε) * w s := by ring
  have hle : ‖u - v‖ ≤ r * ‖u - v‖ + d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa only [add_assoc] using hle_eps ε hε
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  exact (le_div_iff₀ h1r).mpr (by linarith)

/-- Left policy error bound (Eq. (9), first branch):
`‖V^π - V̂^{\hat π}‖_w ≤ (1 / (1 - γ κ)) D^{π, \hat π} V^π`. -/
theorem norm_policyValueFun_sub_le_left (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κ w πhat) :
    ‖policyValueFun M hw hπ - policyValueFun Mhat hw hπhat‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPair M Mhat hw hπ hπhat (policyValueFun M hw hπ)
          (measurable_policyValueFun M hw hπ) := by
  set V1 := policyValueFun M hw hπ
  set V2 := policyValueFun Mhat hw hπhat
  have hV1_m : Measurable V1 := measurable_policyValueFun M hw hπ
  have hV2_m : Measurable V2 := measurable_policyValueFun Mhat hw hπhat
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπ.κ_pos.le
  have hd0 : 0 ≤ bellmanMismatchPair M Mhat hw hπ hπhat V1 hV1_m :=
    bellmanMismatchPair_nonneg M Mhat hw hπ hπhat V1 hV1_m
  have hbound : ‖V1 - V2‖ ≤ bellmanMismatchPair M Mhat hw hπ hπhat V1 hV1_m / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπ.γ_mul_κ_lt_one hd0 fun ε hε s ↦ ?_
    have hfix1 : V1 s = bellmanOpReal M π V1 s := (bellmanOpReal_policyValueFun M hw hπ s).symm
    have hfix2 : V2 s = bellmanOpReal Mhat πhat V2 s :=
      (bellmanOpReal_policyValueFun Mhat hw hπhat s).symm
    have h1 := abs_bellmanOpReal_sub_le_bellmanMismatchPair_mul M Mhat hw hπ hπhat V1 hV1_m s
    have h2 := abs_bellmanOpReal_sub_le Mhat hw hπhat hV1_m hV2_m s
    rw [hγ] at h2
    have htri : |V1 s - V2 s| ≤
        |bellmanOpReal M π V1 s - bellmanOpReal Mhat πhat V1 s| +
          |bellmanOpReal Mhat πhat V1 s - bellmanOpReal Mhat πhat V2 s| := by
      rw [hfix1, hfix2]
      exact abs_sub_le _ _ _
    linarith [h1, h2]
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- Right policy error bound (Eq. (9), second branch):
`‖V^π - V̂^{\hat π}‖_w ≤ (1 / (1 - γ κ)) D^{π, \hat π} V̂^{\hat π}`. -/
theorem norm_policyValueFun_sub_le_right (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κ w πhat) :
    ‖policyValueFun M hw hπ - policyValueFun Mhat hw hπhat‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPair M Mhat hw hπ hπhat (policyValueFun Mhat hw hπhat)
          (measurable_policyValueFun Mhat hw hπhat) := by
  set V1 := policyValueFun M hw hπ
  set V2 := policyValueFun Mhat hw hπhat
  have hV1_m : Measurable V1 := measurable_policyValueFun M hw hπ
  have hV2_m : Measurable V2 := measurable_policyValueFun Mhat hw hπhat
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπ.κ_pos.le
  have hd0 : 0 ≤ bellmanMismatchPair M Mhat hw hπ hπhat V2 hV2_m :=
    bellmanMismatchPair_nonneg M Mhat hw hπ hπhat V2 hV2_m
  have hbound : ‖V1 - V2‖ ≤ bellmanMismatchPair M Mhat hw hπ hπhat V2 hV2_m / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπ.γ_mul_κ_lt_one hd0 fun ε hε s ↦ ?_
    have hfix1 : V1 s = bellmanOpReal M π V1 s := (bellmanOpReal_policyValueFun M hw hπ s).symm
    have hfix2 : V2 s = bellmanOpReal Mhat πhat V2 s :=
      (bellmanOpReal_policyValueFun Mhat hw hπhat s).symm
    have h1 := abs_bellmanOpReal_sub_le M hw hπ hV1_m hV2_m s
    have h2 := abs_bellmanOpReal_sub_le_bellmanMismatchPair_mul M Mhat hw hπ hπhat V2 hV2_m s
    have htri : |V1 s - V2 s| ≤
        |bellmanOpReal M π V1 s - bellmanOpReal M π V2 s| +
          |bellmanOpReal M π V2 s - bellmanOpReal Mhat πhat V2 s| := by
      rw [hfix1, hfix2]
      exact abs_sub_le _ _ _
    linarith [h1, h2]
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- Lemma 2 (Eq. (9)): for any `π ∈ Π_S(κ, w)` and
`\hat π ∈ \hat Π_S(κ, w)`,
`‖V^π - V̂^{\hat π}‖_w ≤ (1 / (1 - γ κ)) min { D^{π, \hat π} V^π, D^{π, \hat π} V̂^{\hat π} }`. -/
theorem norm_policyValueFun_sub_le_min (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κ w πhat) :
    ‖policyValueFun M hw hπ - policyValueFun Mhat hw hπhat‖ ≤
      (1 / (1 - M.γ * κ)) *
        min
          (bellmanMismatchPair M Mhat hw hπ hπhat (policyValueFun M hw hπ)
            (measurable_policyValueFun M hw hπ))
          (bellmanMismatchPair M Mhat hw hπ hπhat (policyValueFun Mhat hw hπhat)
            (measurable_policyValueFun Mhat hw hπhat)) := by
  have h1γ : 0 ≤ 1 / (1 - M.γ * κ) :=
    div_nonneg zero_le_one (sub_pos.mpr hπ.γ_mul_κ_lt_one).le
  rw [mul_min_of_nonneg _ _ h1γ]
  exact le_min (norm_policyValueFun_sub_le_left M Mhat hγ hw hπ hπhat)
    (norm_policyValueFun_sub_le_right M Mhat hw hπ hπhat)

/-- Lemma 3 part 1 (Eq. (10)): under `AssmDPSolvable` and `AssmStability`,
`‖V^\star - \hat V^\star‖_w ≤ (1 / (1 - γ κ)) D^{π^\star, \hat π^\star} \hat V^\star`. -/
theorem norm_optVal_sub_hatOptVal_le_pair_hat {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κ w πhatstar) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPair M Mhat hw hπstar_st hπhat_st hDP.hatOptVal
          (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 := by
  have hπstar_gr' : πstar ∈ greedySet M (optValueFun hDP.origDP) := by
    simpa only [← hDP.origOptVal_def] using hπstar_gr
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
    simpa only [← hDP.hatOptVal_def] using hπhat_gr
  have hVstar : policyValueFun M hw hπstar_st = hDP.origOptVal := by
    rw [hDP.origOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.origDP hπstar_gr' hπstar_st
  have hVhat : policyValueFun Mhat hw hπhat_st = hDP.hatOptVal := by
    rw [hDP.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_st
  have h := norm_policyValueFun_sub_le_right M Mhat hw hπstar_st hπhat_st
  simpa only [hVstar, hVhat] using h

/-- Lemma 3 part 1 (Eq. (11)): under `AssmDPSolvable` and `AssmStability`,
`‖V^\star - \hat V^\star‖_w ≤ (1 / (1 - γ κ)) D^{π^\star, \hat π^\star} V^\star`. -/
theorem norm_optVal_sub_hatOptVal_le_pair_orig {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κ w πhatstar) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPair M Mhat hw hπstar_st hπhat_st hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 := by
  have hπstar_gr' : πstar ∈ greedySet M (optValueFun hDP.origDP) := by
    simpa only [← hDP.origOptVal_def] using hπstar_gr
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
    simpa only [← hDP.hatOptVal_def] using hπhat_gr
  have hVstar : policyValueFun M hw hπstar_st = hDP.origOptVal := by
    rw [hDP.origOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.origDP hπstar_gr' hπstar_st
  have hVhat : policyValueFun Mhat hw hπhat_st = hDP.hatOptVal := by
    rw [hDP.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_st
  have h := norm_policyValueFun_sub_le_left M Mhat hDP.γ_eq hw hπstar_st hπhat_st
  simpa only [hVstar, hVhat] using h

/-- Pointwise optimality upper bound `bellmanOptOpReal M v s ≤ bellmanOpReal M π v s` when
`bellmanOptOpEReal M v s ≠ ⊤`. -/
private lemma bellmanOptOpReal_le_of_policy (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {w : S → ℝ} {v : WeightedSupFun S w} (hv_m : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s')
    {κ : ℝ} (hπ : IsPolicyStable M κ w π) (s : S) :
    bellmanOptOpReal M v s ≤ bellmanOpReal M π v s :=
  bellmanOptOpReal_le_bellmanOpReal M π hv_m hb (hπ.integrable_cost s)
    (integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv_m)

/-- Pointwise equality `bellmanOptOpReal M v s = bellmanOpReal M μ v s` whenever
`μ ∈ greedySet M v` is `(κ, w)`-stable. -/
private lemma bellmanOptOpReal_eq_of_greedy (M : MDP S A) {w : S → ℝ} {v : WeightedSupFun S w}
    (hv_m : Measurable v) {κ : ℝ} {μ : Kernel S A}
    (hμ_gr : μ ∈ greedySet M v) (hμ_st : IsPolicyStable M κ w μ) (s : S) :
    bellmanOptOpReal M v s = bellmanOpReal M μ v s := by
  have hint := integrable_of_measurable_weightedSupFun (hμ_st.integrable_weight s) hv_m
  have h1 : bellmanOptOpEReal M v s = (bellmanOpReal M μ v s : EReal) := by
    rw [← (mem_greedySet_iff.mp hμ_gr).2 s,
      bellmanOpEReal_eq_coe_real M μ (hμ_st.integrable_cost s) hint]
  rw [bellmanOptOpReal_def, h1, EReal.toReal_coe]

/-- Lemma 3 part 2 (Eq. (12)) via `bellmanOptMismatchEReal`:
under `AssmDPSolvable`, `AssmStability`, and `AssmN1`,
`‖V^\star - \hat V^\star‖_w ≤ (1 / (1 - γ κ)) D^\star \hat V^\star`. -/
theorem norm_optVal_sub_hatOptVal_le_optMismatchEReal_hat {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN1 : AssmN1 M Mhat κ w hDP) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanOptMismatchEReal M Mhat w hDP.hatOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  rw [assmN1_iff] at hN1
  obtain ⟨μstar, hμ_gr, hμ_st_mem⟩ := hN1
  obtain ⟨hμ_mk, hμ_st⟩ := mem_policyStableSet_iff.mp hμ_st_mem
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVstar_lb : ∀ s', M.cMinDiv ≤ Vstar s' := (mem_valueSet_iff.mp hVstar_mem).2
  have hVhat_lb : ∀ s', Mhat.cMinDiv ≤ Vhat s' := (mem_valueSet_iff.mp hVhat_mem).2
  have hmismatch_eq := bellmanOptMismatchEReal_hatOptVal_eq M Mhat hw hDP
    hμ_gr hμ_st hπhat_gr hπhat_st
  have hfin : bellmanOptMismatchEReal M Mhat w Vhat ≠ ⊤ := by
    rw [hmismatch_eq]
    exact ENNReal.ofReal_ne_top
  set d := (bellmanOptMismatchEReal M Mhat w Vhat).toReal
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one ENNReal.toReal_nonneg
      fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have h_opt_le_μ : Vstar s ≤ bellmanOpReal M μstar Vstar s := by
      rw [hVstar_eq]
      exact bellmanOptOpReal_le_of_policy M μstar hVstar_m hVstar_lb hμ_st s
    have h_μ_eq : bellmanOptOpReal M Vhat s = bellmanOpReal M μstar Vhat s :=
      bellmanOptOpReal_eq_of_greedy M hVhat_m hμ_gr hμ_st s
    have h_opt_le_π : bellmanOptOpReal M Vhat s ≤ bellmanOpReal M πstar Vhat s :=
      bellmanOptOpReal_le_of_policy M πstar hVhat_m hVhat_lb hπstar_st s
    have h_π_eq : Vstar s = bellmanOpReal M πstar Vstar s := by
      rw [hVstar_eq]
      exact bellmanOptOpReal_eq_of_greedy M hVstar_m hπstar_gr hπstar_st s
    have hcontr_μ : |bellmanOpReal M μstar Vstar s - bellmanOpReal M μstar Vhat s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s :=
      abs_bellmanOpReal_sub_le M hw hμ_st hVstar_m hVhat_m s
    have hcontr_π : |bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le M hw hπstar_st hVhat_m hVstar_m s
    have hmis : |bellmanOptOpReal M Vhat s - bellmanOptOpReal Mhat Vhat s| ≤ d * w s :=
      abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hfin s
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1 : Vstar s - bellmanOptOpReal M Vhat s ≤
          bellmanOpReal M μstar Vstar s - bellmanOpReal M μstar Vhat s := by linarith
      have h2 : bellmanOpReal M μstar Vstar s - bellmanOpReal M μstar Vhat s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_μ
      have h3 : bellmanOptOpReal M Vhat s - Vhat s ≤ d * w s := by
        rw [hVhat_eq]
        exact (le_abs_self _).trans hmis
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1 : bellmanOptOpReal M Vhat s - Vstar s ≤
          bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s := by linarith
      have h2 : bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_π
      have h3 : Vhat s - bellmanOptOpReal M Vhat s ≤ d * w s := by
        rw [hVhat_eq]
        exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- Lemma 3 part 2 (Eq. (12)) in terms of `bellmanMismatchOpt` when
`\hat V^\star ∈ valueSet M w`. -/
theorem norm_optVal_sub_hatOptVal_le_optMismatch_hat {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN1 : AssmN1 M Mhat κ w hDP)
    (hmem : hDP.hatOptVal ∈ valueSet M w) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchOpt M Mhat hDP hDP.hatOptVal hmem hDP.hatOptVal_mem := by
  have h := norm_optVal_sub_hatOptVal_le_optMismatchEReal_hat hw hDP hStab hN1
  rw [bellmanOptMismatchEReal_eq_ofReal_bellmanMismatchOpt M Mhat hw hDP hDP.hatOptVal hmem
    hDP.hatOptVal_mem, ENNReal.toReal_ofReal
    (bellmanMismatchOpt_nonneg M Mhat hw hDP hDP.hatOptVal hmem hDP.hatOptVal_mem)] at h
  exact h

/-- Lemma 3 part 3 (Eq. (13)) via `bellmanOptMismatchEReal`:
under `AssmDPSolvable`, `AssmStability`, and `AssmN2`,
`‖V^\star - \hat V^\star‖_w ≤ (1 / (1 - γ κ)) D^\star V^\star`. -/
theorem norm_optVal_sub_hatOptVal_le_optMismatchEReal_orig {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN2 : AssmN2 M Mhat κ w hDP) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanOptMismatchEReal M Mhat w hDP.origOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  rw [assmN2_iff] at hN2
  obtain ⟨μhatstar, hμhat_gr, hμhat_st_mem⟩ := hN2
  obtain ⟨hμhat_mk, hμhat_st⟩ := mem_policyStableSet_iff.mp hμhat_st_mem
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVstar_lb : ∀ s', M.cMinDiv ≤ Vstar s' := (mem_valueSet_iff.mp hVstar_mem).2
  have hVhat_lb : ∀ s', Mhat.cMinDiv ≤ Vhat s' := (mem_valueSet_iff.mp hVhat_mem).2
  have hmismatch_eq := bellmanOptMismatchEReal_origOptVal_eq M Mhat hw hDP
    hπstar_gr hπstar_st hμhat_gr hμhat_st
  have hfin : bellmanOptMismatchEReal M Mhat w Vstar ≠ ⊤ := by
    rw [hmismatch_eq]
    exact ENNReal.ofReal_ne_top
  set d := (bellmanOptMismatchEReal M Mhat w Vstar).toReal
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one ENNReal.toReal_nonneg
      fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have h_opt_le_πhat : bellmanOptOpReal Mhat Vstar s ≤ bellmanOpReal Mhat πhatstar Vstar s :=
      bellmanOptOpReal_le_of_policy Mhat πhatstar hVstar_m hVstar_lb hπhat_st s
    have h_πhat_eq : Vhat s = bellmanOpReal Mhat πhatstar Vhat s := by
      rw [hVhat_eq]
      exact bellmanOptOpReal_eq_of_greedy Mhat hVhat_m hπhat_gr hπhat_st s
    have h_opt_le_μhat : Vhat s ≤ bellmanOpReal Mhat μhatstar Vhat s := by
      rw [hVhat_eq]
      exact bellmanOptOpReal_le_of_policy Mhat μhatstar hVhat_m hVhat_lb hμhat_st s
    have h_μhat_eq : bellmanOptOpReal Mhat Vstar s = bellmanOpReal Mhat μhatstar Vstar s :=
      bellmanOptOpReal_eq_of_greedy Mhat hVstar_m hμhat_gr hμhat_st s
    have hcontr_πhat : |bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      simpa only [hDP.γ_eq] using
        abs_bellmanOpReal_sub_le Mhat hw hπhat_st hVstar_m hVhat_m s
    have hcontr_μhat : |bellmanOpReal Mhat μhatstar Vhat s - bellmanOpReal Mhat μhatstar Vstar s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [hDP.γ_eq, norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le Mhat hw hμhat_st hVhat_m hVstar_m s
    have hmis : |bellmanOptOpReal M Vstar s - bellmanOptOpReal Mhat Vstar s| ≤ d * w s :=
      abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hfin s
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1 : Vstar s - bellmanOptOpReal Mhat Vstar s ≤ d * w s := by
        rw [hVstar_eq]
        exact (le_abs_self _).trans hmis
      have h2 : bellmanOptOpReal Mhat Vstar s - Vhat s ≤
          bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s := by linarith
      have h3 : bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_πhat
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1 : Vhat s - bellmanOptOpReal Mhat Vstar s ≤
          bellmanOpReal Mhat μhatstar Vhat s - bellmanOpReal Mhat μhatstar Vstar s := by linarith
      have h2 : bellmanOpReal Mhat μhatstar Vhat s - bellmanOpReal Mhat μhatstar Vstar s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_μhat
      have h3 : bellmanOptOpReal Mhat Vstar s - Vstar s ≤ d * w s := by
        rw [hVstar_eq]
        exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- Lemma 3 part 3 (Eq. (13)) in terms of `bellmanMismatchOpt` when
`V^\star ∈ valueSet Mhat w`. -/
theorem norm_optVal_sub_hatOptVal_le_optMismatch_orig {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN2 : AssmN2 M Mhat κ w hDP)
    (hmem : hDP.origOptVal ∈ valueSet Mhat w) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchOpt M Mhat hDP hDP.origOptVal hDP.origOptVal_mem hmem := by
  have h := norm_optVal_sub_hatOptVal_le_optMismatchEReal_orig hw hDP hStab hN2
  rw [bellmanOptMismatchEReal_eq_ofReal_bellmanMismatchOpt M Mhat hw hDP hDP.origOptVal
    hDP.origOptVal_mem hmem, ENNReal.toReal_ofReal
    (bellmanMismatchOpt_nonneg M Mhat hw hDP hDP.origOptVal hDP.origOptVal_mem hmem)] at h
  exact h

end PolicyAndValueError

/-! ### 2. Main Approximation Bounds (Theorem 1 and Eq. (14)) -/

section MainApproximationBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Shared contractive estimate for the `V^\star` branches of Theorem 1 and
Theorem 3 (Appendices D and G):
`‖V^{\hat π^\star} - V^\star‖_w ≤
(D^{\hat π^\star} V^\star + (1 + γ κ) ‖V̂^\star - V^\star‖_w) / (1 - γ κ)`. -/
theorem norm_policySub_optVal_le_add_norm_optVal_sub {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
            (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
          (1 + M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  set Vpi := policyValueFun M hw hπhat_stM
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVpi_m : Measurable Vpi := measurable_policyValueFun M hw hπhat_stM
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hDP.origOptVal_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
    simpa only [← hDP.hatOptVal_def] using hπhat_gr
  have hVhat_eq : policyValueFun Mhat hw hπhat_stH = Vhat := by
    change policyValueFun Mhat hw hπhat_stH = hDP.hatOptVal
    rw [hDP.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_stH
  set d := bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH Vstar hVstar_m +
    (1 + M.γ * κ) * ‖Vhat - Vstar‖
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπhat_stM.κ_pos.le
  have hd0 : 0 ≤ d := add_nonneg
    (bellmanMismatchPolicy_nonneg M Mhat hw hπhat_stM hπhat_stH Vstar hVstar_m)
    (mul_nonneg (by linarith) (norm_nonneg _))
  have hbound : ‖Vpi - Vstar‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπhat_stM.γ_mul_κ_lt_one hd0 fun ε hε s ↦ ?_
    have hfix1 : Vpi s = bellmanOpReal M πhatstar Vpi s :=
      (bellmanOpReal_policyValueFun M hw hπhat_stM s).symm
    have hfix2 : Vhat s = bellmanOpReal Mhat πhatstar Vhat s := by
      rw [← hVhat_eq]
      exact (bellmanOpReal_policyValueFun Mhat hw hπhat_stH s).symm
    have h1 := abs_bellmanOpReal_sub_le M hw hπhat_stM hVpi_m hVstar_m s
    have h2 := abs_bellmanOpReal_sub_le_bellmanMismatchPolicy_mul M Mhat hw hπhat_stM hπhat_stH
      Vstar hVstar_m s
    have h3 := abs_bellmanOpReal_sub_le Mhat hw hπhat_stH hVstar_m hVhat_m s
    rw [hDP.γ_eq, norm_sub_rev Vstar Vhat] at h3
    have h4 : |Vhat s - Vstar s| ≤ ‖Vhat - Vstar‖ * w s := by
      simpa only [WeightedSupFun.coe_sub] using
        WeightedSupFun.abs_apply_le_norm_mul (Vhat - Vstar) s
    have hsplit : Vpi s - Vstar s =
        (bellmanOpReal M πhatstar Vpi s - bellmanOpReal M πhatstar Vstar s) +
        (bellmanOpReal M πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vstar s) +
        (bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s) +
        (Vhat s - Vstar s) := by
      rw [← hfix1, ← hfix2]; ring
    have ha1 := abs_add_le
      (bellmanOpReal M πhatstar Vpi s - bellmanOpReal M πhatstar Vstar s)
      (bellmanOpReal M πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vstar s)
    have ha2 := abs_add_le
      ((bellmanOpReal M πhatstar Vpi s - bellmanOpReal M πhatstar Vstar s) +
        (bellmanOpReal M πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vstar s))
      (bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s)
    have ha3 := abs_add_le
      ((bellmanOpReal M πhatstar Vpi s - bellmanOpReal M πhatstar Vstar s) +
        (bellmanOpReal M πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vstar s) +
        (bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s))
      (Vhat s - Vstar s)
    have hsum : (M.γ * κ * ‖Vpi - Vstar‖ + d) * w s =
        M.γ * κ * ‖Vpi - Vstar‖ * w s +
          bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH Vstar hVstar_m * w s +
          M.γ * κ * ‖Vhat - Vstar‖ * w s + ‖Vhat - Vstar‖ * w s := by
      dsimp only [d]; ring
    rw [hsplit]
    linarith [ha1, ha2, ha3, h1, h2, h3, h4, hsum]
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

private lemma bellmanMismatchPair_eq_of_eq (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    {v₁ v₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (heq : v₁ = v₂) :
    bellmanMismatchPair M Mhat hw hπ hπhat v₁ hv₁ =
      bellmanMismatchPair M Mhat hw hπ hπhat v₂ hv₂ := by
  subst heq
  rfl

/-- Theorem 1 part 1 (in terms of `\hat V^\star`):
`‖V^{\hat π^\star} - V^\star‖_w ≤
(1 / (1 - γ κ)) (D^{\hat π^\star} \hat V^\star + D^{π^\star, \hat π^\star} \hat V^\star)`. -/
theorem thm_bound_part1_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
          bellmanMismatchPair M Mhat hw hπstar_st hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
    simpa only [← hDP.hatOptVal_def] using hπhat_gr
  have hVhat_eq : policyValueFun Mhat hw hπhat_stH = hDP.hatOptVal := by
    rw [hDP.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_stH
  have hpol := norm_policyValueFun_sub_le_right M Mhat hw hπhat_stM hπhat_stH
  rw [bellmanMismatchPair_eq_of_eq M Mhat hw hπhat_stM hπhat_stH
      (measurable_policyValueFun Mhat hw hπhat_stH) (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
      hVhat_eq,
    hVhat_eq, ← bellmanMismatchPolicy_eq_pair] at hpol
  have hval := norm_optVal_sub_hatOptVal_le_pair_hat hw hDP hπstar_gr hπstar_st hπhat_gr hπhat_stH
  have htri : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ‖policyValueFun M hw hπhat_stM - hDP.hatOptVal‖ + ‖hDP.hatOptVal - hDP.origOptVal‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev hDP.hatOptVal hDP.origOptVal] at htri
  exact htri.trans ((add_le_add hpol hval).trans_eq (mul_add _ _ _).symm)

/-- Theorem 1 part 1 (in terms of `V^\star`):
`‖V^{\hat π^\star} - V^\star‖_w ≤ (1 / (1 - γ κ)) D^{\hat π^\star} V^\star +
((1 + γ κ) / (1 - γ κ)^2) D^{π^\star, \hat π^\star} V^\star`. -/
theorem thm_bound_part1_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
          bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
            (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          bellmanMismatchPair M Mhat hw hπstar_st hπhat_stH hDP.origOptVal
            (mem_valueSet_iff.mp hDP.origOptVal_mem).1 := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have h1 := norm_policySub_optVal_le_add_norm_optVal_sub hw hDP hπhat_gr hπhat_stM hπhat_stH
  have h2 := norm_optVal_sub_hatOptVal_le_pair_orig hw hDP hπstar_gr hπstar_st hπhat_gr hπhat_stH
  rw [norm_sub_rev hDP.origOptVal hDP.hatOptVal] at h2
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπstar_st.γ_mul_κ_lt_one
  have h1γ_nn : 0 ≤ (1 + M.γ * κ) / (1 - M.γ * κ) :=
    div_nonneg (by linarith [mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le]) h1γ_pos.le
  have hmul := mul_le_mul_of_nonneg_left h2 h1γ_nn
  have halg1 : (1 / (1 - M.γ * κ)) *
      (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        (1 + M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖) =
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        ((1 + M.γ * κ) / (1 - M.γ * κ)) * ‖hDP.hatOptVal - hDP.origOptVal‖ := by ring
  have halg2 : ((1 + M.γ * κ) / (1 - M.γ * κ)) *
      ((1 / (1 - M.γ * κ)) *
        bellmanMismatchPair M Mhat hw hπstar_st hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1) =
      ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
        bellmanMismatchPair M Mhat hw hπstar_st hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 := by
    field_simp [h1γ_pos.ne']
  linarith

/-- Theorem 1 part 2 via `bellmanOptMismatchEReal`:
under `AssmDPSolvable`, `AssmStability`, and `AssmN1`,
`‖V^{\hat π^\star} - V^\star‖_w ≤
(1 / (1 - γ κ)) (D^{\hat π^\star} \hat V^\star + D^\star \hat V^\star)`. -/
theorem thm_bound_part2 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN1 : AssmN1 M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
          (bellmanOptMismatchEReal M Mhat w hDP.hatOptVal).toReal) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
    simpa only [← hDP.hatOptVal_def] using hπhat_gr
  have hVhat_eq : policyValueFun Mhat hw hπhat_stH = hDP.hatOptVal := by
    rw [hDP.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_stH
  have hpol := norm_policyValueFun_sub_le_right M Mhat hw hπhat_stM hπhat_stH
  rw [bellmanMismatchPair_eq_of_eq M Mhat hw hπhat_stM hπhat_stH
      (measurable_policyValueFun Mhat hw hπhat_stH) (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
      hVhat_eq,
    hVhat_eq, ← bellmanMismatchPolicy_eq_pair] at hpol
  have hval := norm_optVal_sub_hatOptVal_le_optMismatchEReal_hat hw hDP hStab hN1
  have htri : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ‖policyValueFun M hw hπhat_stM - hDP.hatOptVal‖ + ‖hDP.hatOptVal - hDP.origOptVal‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev hDP.hatOptVal hDP.origOptVal] at htri
  exact htri.trans ((add_le_add hpol hval).trans_eq (mul_add _ _ _).symm)

/-- Theorem 1 part 2 in terms of `bellmanMismatchOpt` when
`\hat V^\star ∈ valueSet M w`. -/
theorem thm_bound_part2_opt {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN1 : AssmN1 M Mhat κ w hDP) (hmem : hDP.hatOptVal ∈ valueSet M w)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
        (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
          bellmanMismatchOpt M Mhat hDP hDP.hatOptVal hmem hDP.hatOptVal_mem) := by
  have h := thm_bound_part2 hw hDP hStab hN1 hπhat_gr hπhat_stM hπhat_stH
  rw [bellmanOptMismatchEReal_eq_ofReal_bellmanMismatchOpt M Mhat hw hDP hDP.hatOptVal hmem
    hDP.hatOptVal_mem, ENNReal.toReal_ofReal
    (bellmanMismatchOpt_nonneg M Mhat hw hDP hDP.hatOptVal hmem hDP.hatOptVal_mem)] at h
  exact h

/-- Theorem 1 part 3 via `bellmanOptMismatchEReal`:
under `AssmDPSolvable`, `AssmStability`, and `AssmN2`,
`‖V^{\hat π^\star} - V^\star‖_w ≤
(1 / (1 - γ κ)) D^{\hat π^\star} V^\star + ((1 + γ κ) / (1 - γ κ)^2) D^\star V^\star`. -/
theorem thm_bound_part3 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN2 : AssmN2 M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
          bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
            (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          (bellmanOptMismatchEReal M Mhat w hDP.origOptVal).toReal := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have h1 := norm_policySub_optVal_le_add_norm_optVal_sub hw hDP hπhat_gr hπhat_stM hπhat_stH
  have h2 := norm_optVal_sub_hatOptVal_le_optMismatchEReal_orig hw hDP hStab hN2
  rw [norm_sub_rev hDP.origOptVal hDP.hatOptVal] at h2
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have h1γ_nn : 0 ≤ (1 + M.γ * κ) / (1 - M.γ * κ) :=
    div_nonneg (by linarith [mul_nonneg M.γ_nonneg hπhat_stM.κ_pos.le]) h1γ_pos.le
  have hmul := mul_le_mul_of_nonneg_left h2 h1γ_nn
  have halg1 : (1 / (1 - M.γ * κ)) *
      (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        (1 + M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖) =
      (1 / (1 - M.γ * κ)) *
        bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
          (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        ((1 + M.γ * κ) / (1 - M.γ * κ)) * ‖hDP.hatOptVal - hDP.origOptVal‖ := by ring
  have halg2 : ((1 + M.γ * κ) / (1 - M.γ * κ)) *
      ((1 / (1 - M.γ * κ)) * (bellmanOptMismatchEReal M Mhat w hDP.origOptVal).toReal) =
      ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
        (bellmanOptMismatchEReal M Mhat w hDP.origOptVal).toReal := by
    field_simp [h1γ_pos.ne']
  linarith

/-- Theorem 1 part 3 in terms of `bellmanMismatchOpt` when
`V^\star ∈ valueSet Mhat w`. -/
theorem thm_bound_part3_opt {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN2 : AssmN2 M Mhat κ w hDP) (hmem : hDP.origOptVal ∈ valueSet Mhat w)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (1 - M.γ * κ)) *
          bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal
            (mem_valueSet_iff.mp hDP.origOptVal_mem).1 +
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          bellmanMismatchOpt M Mhat hDP hDP.origOptVal hDP.origOptVal_mem hmem := by
  have h := thm_bound_part3 hw hDP hStab hN2 hπhat_gr hπhat_stM hπhat_stH
  rw [bellmanOptMismatchEReal_eq_ofReal_bellmanMismatchOpt M Mhat hw hDP hDP.origOptVal
    hDP.origOptVal_mem hmem, ENNReal.toReal_ofReal
    (bellmanMismatchOpt_nonneg M Mhat hw hDP hDP.origOptVal hDP.origOptVal_mem hmem)] at h
  exact h

/-- Remark (Eq. (14)) lower-bound inequality: `V^\star(s) ≤ V^π(s)` for any
`(κ, w)`-stable Markov policy `π`. -/
theorem optValueFun_le_policyValueFun {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (s : S) :
    optValueFun hDP s ≤ policyValueFun M hw hπ s := by
  have h := optValueFun_le_valueFn hDP π s
  rw [valueFn_eq_coe_policyValueFun M hw hπ s, EReal.coe_le_coe_iff] at h
  exact h

/-- Remark (Eq. (14)) pointwise loss bound:
`V^π(s) - V^\star(s) ≤ ‖V^π - V^\star‖_w w(s)`. -/
theorem policyValueFun_sub_optValueFun_le_norm_mul {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (s : S) :
    policyValueFun M hw hπ s - optValueFun hDP s ≤
      ‖policyValueFun M hw hπ - optValueFun hDP‖ * w s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have h1 := WeightedSupFun.abs_apply_le_norm_mul (policyValueFun M hw hπ - optValueFun hDP) s
  rw [WeightedSupFun.coe_sub] at h1
  exact (le_abs_self _).trans h1

/-- Remark (Eq. (14)) sandwich inequality from any weighted-norm upper bound `C`:
`V^π(s) - C * w(s) ≤ V^\star(s) ≤ V^π(s)`. -/
theorem policyValueFun_sub_le_optValueFun_le {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) {C : ℝ}
    (hC : ‖policyValueFun M hw hπ - optValueFun hDP‖ ≤ C) (s : S) :
    policyValueFun M hw hπ s - C * w s ≤ optValueFun hDP s ∧
      optValueFun hDP s ≤ policyValueFun M hw hπ s := by
  refine ⟨?_, optValueFun_le_policyValueFun hw hDP hπ s⟩
  have h1 := policyValueFun_sub_optValueFun_le_norm_mul hw hDP hπ s
  have hw0 : 0 ≤ w s := zero_le_one.trans (hw s)
  linarith [mul_le_mul_of_nonneg_right hC hw0]

end MainApproximationBounds

end Papers.arxiv_2402_08813

end
