module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.RandomLawHelpers

/-!
# Optimal Objective and Mean Width for Random I.I.D. Constraint Vectors (Theorem 2)

This module proves the i.i.d. random right-hand-side branch of Theorem 2 (`eq:thm2a11a1`,
L1299–1303) of Stojnic (`arXiv:2403.03637v1`), together with mean-width concentration and
bounded-Slater conditional-expectation convergence, under the product probability law
`(stdGaussianMatrix (m n) n).prod (Measure.pi fun _ ↦ ν)`:

* Assuming `ν` is a probability measure on `ℝ` with finite second moment and `0 < a` `ν`-almost
  everywhere (`2 < α`, `m n / n → α`, `‖c n‖ = √n`), the untruncated RLP objective
  `rlpPrimalEReal p.1 (c n) p.2` is finite with joint probability tending to `1`, satisfies
  `|ξ - rlpOptObjectiveLaw α ν| ≤ ε * |rlpOptObjectiveLaw α ν|` with probability tending to `1`,
  and concentrates in conditional expectation on the bounded-Slater product event.
* The Gaussian polyhedron `rlpPolyhedron p.1 p.2` is nonempty and bounded with joint probability
  tending to `1`, and `polyhedronMeanWidth` satisfies
  `|polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjectiveLaw α ν)| < ε` with probability tending
  to `1`.

## Main declarations

* `Papers.«arxiv-2403.03637».tendsto_measureReal_rlpPrimalEReal_law_sub_le_mul_abs`
* `Papers.«arxiv-2403.03637».tendsto_condExp_rlpPrimalEReal_law_eq`
* `Papers.«arxiv-2403.03637».tendsto_measureReal_polyhedronMeanWidth_law_sub_le`

## Source correspondence

* Abstract (L859–876) and Section 3 Theorem 2 (`eq:thm2a11a1`, L1299–1303) of
  `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. Product-measure tail and conditional-expectation bounds -/

section ProductExpectationHelpers

private lemma continuous_sum_pi_rhs {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rlpPolyhedron_subset_of_feas_sq {m n : ℕ} (hn : 0 < n)
    {M δ R_x : ℝ} (hδ : 0 < δ) (hMR : Real.sqrt M / δ ≤ R_x)
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hfeas : δ ≤ rlpFeasVal A) (hsq : (n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2 ≤ M) :
    rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x :=
  (rlpPolyhedron_subset_closedBall_of_sq_le hn hδ hfeas).trans
    (Metric.closedBall_subset_closedBall ((div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt hsq) hδ.le).trans hMR))

private lemma measurableSet_good_rlpPrimalEReal {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (ξ ε : ℝ) :
    MeasurableSet {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
      ∃ r : ℝ, rlpPrimalEReal p.1 c p.2 = (r : EReal) ∧ |r - ξ| ≤ ε} := by
  have hprim_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      rlpPrimalEReal p.1 c p.2) := measurable_rlpPrimalEReal_prod c
  have hgood_eq : {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
      ∃ r : ℝ, rlpPrimalEReal p.1 c p.2 = (r : EReal) ∧ |r - ξ| ≤ ε} =
      (fun p ↦ rlpPrimalEReal p.1 c p.2) ⁻¹'
        ((fun r : ℝ ↦ (r : EReal)) '' Icc (ξ - ε) (ξ + ε)) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_image, mem_Icc]
    constructor
    · rintro ⟨r, hr, hle⟩
      refine ⟨r, ⟨?_, ?_⟩, hr.symm⟩ <;> linarith [abs_le.mp hle]
    · rintro ⟨r, ⟨h1, h2⟩, hr⟩
      exact ⟨r, hr.symm, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hcpt_img : IsCompact ((fun r : ℝ ↦ (r : EReal)) '' Icc (ξ - ε) (ξ + ε)) :=
    isCompact_Icc.image (EReal.continuous_coe_iff.mpr continuous_id)
  exact hgood_eq ▸ hprim_meas hcpt_img.isClosed.measurableSet

private noncomputable abbrev rlpMatLaw (m : ℕ → ℕ) (n : ℕ) :
    Measure (Matrix (Fin (m n)) (Fin n) ℝ) :=
  TauCeti.Probability.stdGaussianMatrix (m n) n

private noncomputable abbrev rlpRhsLaw (m : ℕ → ℕ) (ν : Measure ℝ) (n : ℕ) :
    Measure (Fin (m n) → ℝ) :=
  Measure.pi fun _ : Fin (m n) ↦ ν

private noncomputable abbrev rlpProdLaw (m : ℕ → ℕ) (ν : Measure ℝ) (n : ℕ) :
    Measure (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) :=
  (rlpMatLaw m n).prod (rlpRhsLaw m ν n)

private lemma tendsto_rlpFeas_and_slater_bounds {m : ℕ → ℕ} {α δ x₀ γ : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    (hδ_eq : δ = (Real.sqrt (α / 2) - 1) / 2) (hx₀ : 0 < x₀) (hγ : 0 < γ) :
    Tendsto (fun n ↦ (rlpMatLaw m n).real {A | rlpFeasVal A < δ}) atTop (nhds 0) ∧
      ∃ b_slat : ℕ → ℝ, (∀ n, 0 ≤ b_slat n) ∧ Tendsto b_slat atTop (nhds 0) ∧
        ∀ n (a : Fin (m n) → ℝ), rlpEmpiricalProfile n a x₀ ≤ x₀ - 3 * γ →
          (rlpMatLaw m n).real {A | rlpDualSlaterVal x₀ a A < γ} ≤ b_slat n :=
  ⟨by simpa only [rlpMatLaw, hδ_eq] using tendsto_measureReal_rlpFeasVal_lt hm hα,
    exists_tendsto_zero_measureReal_rlpDualSlaterVal_lt_of_profile hm (by linarith) hx₀ hγ⟩

end ProductExpectationHelpers

/-! ### 2. Main Theorem 2 results for random i.i.d. constraint vectors `aᵢ ~ ν` -/

section RandomLawTheorem2

/-- Theorem 2 for random i.i.d. constraint vectors `aᵢ ~ ν` (`eq:thm2a11a1`, L1299–1303):
for `2 < α`, `m n / n → α`, `‖c n‖ = √n`, and a probability measure `ν` with finite second moment
and `0 < a` `ν`-a.e., under the joint product law
`(stdGaussianMatrix (m n) n).prod (Measure.pi fun _ ↦ ν)` we have `rlpOptObjectiveLaw α ν < 0`
and with probability tending to `1` the untruncated RLP objective `rlpPrimalEReal p.1 (c n) p.2`
is finite and satisfies `|ξ - rlpOptObjectiveLaw α ν| ≤ ε * |rlpOptObjectiveLaw α ν|`. -/
theorem tendsto_measureReal_rlpPrimalEReal_law_sub_le_mul_abs {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    (hpos : ∀ᵐ a ∂ν, 0 < a) {ε : ℝ} (hε : 0 < ε) :
    rlpOptObjectiveLaw α ν < 0 ∧
      Tendsto (fun n ↦
        ((TauCeti.Probability.stdGaussianMatrix (m n) n).prod
          (Measure.pi fun _ : Fin (m n) ↦ ν)).real
        {p | ∃ ξ : ℝ, rlpPrimalEReal p.1 (c n) p.2 = (ξ : EReal) ∧
          |ξ - rlpOptObjectiveLaw α ν| ≤ ε * |rlpOptObjectiveLaw α ν|})
        atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  have hneg_law : rlpOptObjectiveLaw α ν < 0 := by
    obtain ⟨x₀, hx₀, hFx₀⟩ := exists_slater_rlpLawProfile_of_ae_pos hα_pos hpos
    obtain ⟨R₀, _, hout0⟩ := exists_out_rlpLawProfile hα hν2
    rw [rlpOptObjectiveLaw_def]
    exact (rlpOptObjectiveOfProfile_le_of_slater hx₀ (rlpLawProfile_nonneg _ _ _) hFx₀
      (bddBelow_rlpOptObjectiveOfProfile_of_out hout0)).2
  let δ_s : ℝ := (ε / 3) * |rlpOptObjectiveLaw α ν|
  have hδs_pos : 0 < δ_s := mul_pos (by positivity) (abs_pos.mpr hneg_law.ne)
  obtain ⟨x₀, δ, γ, R_x, R_y, M, G, hx₀, hδ, hγ, hRx, hRy, _hM_pos, hδ_eq, _hx₀R, hF_slat, hMR,
      hRy1, _hRy2, htrunc_eq, hv_neg, hG_eq, hG_meas, hGc⟩ :=
    exists_law_params_and_good_rhs hm hα hν2 hpos δ_s hδs_pos
  refine ⟨hv_neg, ?_⟩
  obtain ⟨hfeas0, ⟨b_slat, hb_slat_nn, hb_slat0, hb_slat⟩⟩ :=
    tendsto_rlpFeas_and_slater_bounds hm hα hδ_eq hx₀ hγ
  obtain ⟨b_cgmt, hb_cgmt0, hb_cgmt⟩ :=
    exists_tendsto_zero_measureReal_abs_rlpTruncPrimalVal_sub_emp_gt hα_pos.le hm hc hRx hRy hδs_pos
  let p_slice : ℕ → ℝ := fun n ↦ (rlpMatLaw m n).real {A | rlpFeasVal A < δ} + b_slat n + b_cgmt n
  have hp_nn : ∀ n, 0 ≤ p_slice n := fun n ↦ by
    have h1 : 0 ≤ (rlpMatLaw m n).real {A | rlpFeasVal A < δ} := measureReal_nonneg
    have h2 : 0 ≤ b_slat n := hb_slat_nn n
    have h3 : 0 ≤ b_cgmt n := le_trans measureReal_nonneg (hb_cgmt n (fun _ ↦ 0))
    dsimp only [p_slice]; linarith
  have hp0 : Tendsto p_slice atTop (nhds 0) := by
    simpa only [add_zero] using (hfeas0.add hb_slat0).add hb_cgmt0
  let B : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) := fun n ↦
    ({p | ∃ ξ : ℝ, rlpPrimalEReal p.1 (c n) p.2 = (ξ : EReal) ∧
      |ξ - rlpOptObjectiveLaw α ν| ≤ ε * |rlpOptObjectiveLaw α ν|})ᶜ
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_good_rlpPrimalEReal (c n) (rlpOptObjectiveLaw α ν)
      (ε * |rlpOptObjectiveLaw α ν|)).compl
  refine tendsto_measureReal_eq_one_of_compl_event (rlpProdLaw m ν) ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hp0.add hGc)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measureReal_prod_bad_le_of_good_rhs (rlpMatLaw m n) (rlpRhsLaw m ν n) (hG_meas n)
    (hB_meas n) (hp_nn n) fun a haG ↦ ?_
  rw [hG_eq n] at haG
  obtain ⟨ha_sq, ha_prof, ha_scal⟩ := haG
  have ha_slat_prof : rlpEmpiricalProfile n a x₀ ≤ x₀ - 3 * γ := by
    have h1 := (abs_le.mp ha_prof).2
    linarith [hF_slat]
  let B₁ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpFeasVal A < δ}
  let B₂ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpDualSlaterVal x₀ a A < γ}
  let B₃ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
    {A | δ_s < |rlpTruncPrimalVal R_x R_y (c n) a A -
      rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y|}
  have hcov : {A | (A, a) ∈ B n} ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro A hA
    simp only [B, mem_ofPred_eq, mem_compl_iff, mem_union, B₁, B₂, B₃] at hA ⊢
    by_contra hgood
    push Not at hgood
    obtain ⟨⟨hfeas_A, hslat_A⟩, hcgmt_A⟩ := hgood
    have hsub_A := rlpPolyhedron_subset_of_feas_sq hn hδ hMR hfeas_A ha_sq
    have heq_A := rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater hn hx₀.le hγ (hc n) hsub_A
      hslat_A hRy1
    have hscal_eq : |rlpTruncPrimalVal R_x R_y (c n) a A - rlpOptObjectiveLaw α ν| ≤
        ε * |rlpOptObjectiveLaw α ν| := by
      have htri := abs_sub_le (rlpTruncPrimalVal R_x R_y (c n) a A)
        (rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y)
        (rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y)
      have hδ2 : 2 * δ_s ≤ ε * |rlpOptObjectiveLaw α ν| := by
        dsimp only [δ_s]; nlinarith [abs_nonneg (rlpOptObjectiveLaw α ν)]
      rw [htrunc_eq] at htri ha_scal
      linarith
    exact hA ⟨rlpTruncPrimalVal R_x R_y (c n) a A, heq_A, hscal_eq⟩
  have h1 := measureReal_mono (μ := rlpMatLaw m n) hcov
  have h2 := measureReal_union_le (μ := rlpMatLaw m n) (B₁ ∪ B₂) B₃
  have h3 := measureReal_union_le (μ := rlpMatLaw m n) B₁ B₂
  have hslat_le : (rlpMatLaw m n).real B₂ ≤ b_slat n := hb_slat n a ha_slat_prof
  have hcgmt_le : (rlpMatLaw m n).real B₃ ≤ b_cgmt n := hb_cgmt n a
  dsimp only [p_slice]
  linarith

/-- Bounded-Slater conditional expectation convergence for random i.i.d. constraint vectors
`aᵢ ~ ν` (`eq:thm2a11a1`, L1299–1303): there exists a measurable product event sequence `E n`
with joint probability tending to `1` on which `rlpPrimalEReal p.1 (c n) p.2` is finite and
the conditional expectation converges to `rlpOptObjectiveLaw α ν`. -/
theorem tendsto_condExp_rlpPrimalEReal_law_eq {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    (hpos : ∀ᵐ a ∂ν, 0 < a) :
    ∃ E : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)),
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦
        ((TauCeti.Probability.stdGaussianMatrix (m n) n).prod
          (Measure.pi fun _ : Fin (m n) ↦ ν)).real (E n)) atTop (nhds 1) ∧
      (∀ᶠ n in atTop, ∀ p ∈ E n, ∃ ξ : ℝ, rlpPrimalEReal p.1 (c n) p.2 = (ξ : EReal)) ∧
      Tendsto (fun n ↦
        (((TauCeti.Probability.stdGaussianMatrix (m n) n).prod
          (Measure.pi fun _ : Fin (m n) ↦ ν)).real (E n))⁻¹ *
          ∫ p in E n, (rlpPrimalEReal p.1 (c n) p.2).toReal
            ∂((TauCeti.Probability.stdGaussianMatrix (m n) n).prod
              (Measure.pi fun _ : Fin (m n) ↦ ν)))
        atTop (nhds (rlpOptObjectiveLaw α ν)) := by
  obtain ⟨x₀, δ, γ, R_x, R_y, M, G, hx₀, hδ, hγ, hRx, hRy, hM_pos, hδ_eq, _hx₀R, hF_slat, hMR,
      hRy1, _hRy2, _htrunc_eq, hv_neg, hG_eq, hG_meas, hGc⟩ :=
    exists_law_params_and_good_rhs hm hα hν2 hpos (1 : ℝ) zero_lt_one
  let E : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) := fun n ↦
    {p | δ ≤ rlpFeasVal p.1 ∧ γ ≤ rlpDualSlaterVal x₀ p.2 p.1 ∧
      (n : ℝ)⁻¹ * ∑ i : Fin (m n), p.2 i ^ 2 ≤ M}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have hc1 : Continuous (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦
        rlpFeasVal p.1) := continuous_rlpFeasVal.comp continuous_fst
    have hc2 : Continuous (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦
        rlpDualSlaterVal x₀ p.2 p.1) := continuous_rlpDualSlaterVal_prod hx₀.le
    have hc3 : Continuous (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin (m n), p.2 i ^ 2) :=
      continuous_const.mul (continuous_sum_pi_rhs Finset.univ fun i _ ↦
        ((continuous_apply i).comp continuous_snd).pow 2)
    exact (measurableSet_le measurable_const hc1.measurable).inter
      ((measurableSet_le measurable_const hc2.measurable).inter
        (measurableSet_le hc3.measurable measurable_const))
  let μ : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) := rlpProdLaw m ν
  obtain ⟨hfeas0, ⟨b_slat, hb_slat_nn, hb_slat0, hb_slat⟩⟩ :=
    tendsto_rlpFeas_and_slater_bounds hm hα hδ_eq hx₀ hγ
  have hE_compl0 : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0) := by
    let p_sl : ℕ → ℝ := fun n ↦ (rlpMatLaw m n).real {A | rlpFeasVal A < δ} + b_slat n
    have hp_sl_nn : ∀ n, 0 ≤ p_sl n := fun n ↦ add_nonneg measureReal_nonneg (hb_slat_nn n)
    have hp_sl0 : Tendsto p_sl atTop (nhds 0) := by
      simpa only [add_zero] using hfeas0.add hb_slat0
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
      (by simpa only [add_zero] using hp_sl0.add hGc)
    refine measureReal_prod_bad_le_of_good_rhs (rlpMatLaw m n) (rlpRhsLaw m ν n) (hG_meas n)
      (hE_meas n).compl (hp_sl_nn n) fun a haG ↦ ?_
    rw [hG_eq n] at haG
    have ha_slat_prof : rlpEmpiricalProfile n a x₀ ≤ x₀ - 3 * γ := by
      have h1 := (abs_le.mp haG.2.1).2
      linarith [hF_slat]
    let B₁ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpFeasVal A < δ}
    let B₂ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpDualSlaterVal x₀ a A < γ}
    have hcov : {A | (A, a) ∈ (E n)ᶜ} ⊆ B₁ ∪ B₂ := by
      intro A hA
      simp only [E, mem_ofPred_eq, mem_compl_iff, not_and, mem_union, B₁, B₂] at hA ⊢
      by_contra hnot; push Not at hnot
      exact hA hnot.1 hnot.2 haG.1
    have h1 := measureReal_mono (μ := rlpMatLaw m n) hcov
    have h2 := measureReal_union_le (μ := rlpMatLaw m n) B₁ B₂
    have hslat_le : (rlpMatLaw m n).real B₂ ≤ b_slat n := hb_slat n a ha_slat_prof
    dsimp only [p_sl]; linarith
  have hE_prob : Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
    tendsto_measureReal_eq_one_of_compl_event μ hE_compl0
  have heq_on_E : ∀ᶠ n in atTop, ∀ p ∈ E n,
      rlpPrimalEReal p.1 (c n) p.2 = ((rlpTruncPrimalVal R_x R_y (c n) p.2 p.1 : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop 0] with n hn p hp
    have hsub := rlpPolyhedron_subset_of_feas_sq hn hδ hMR hp.1 hp.2.2
    exact rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater hn hx₀.le hγ (hc n) hsub hp.2.1 hRy1
  refine ⟨E, hE_meas, hE_prob, ?_, ?_⟩
  · filter_upwards [heq_on_E] with n hn p hp
    exact ⟨rlpTruncPrimalVal R_x R_y (c n) p.2 p.1, hn p hp⟩
  · let f : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) → ℝ :=
      fun n p ↦ rlpTruncPrimalVal R_x R_y (c n) p.2 p.1
    let C : ℝ := R_x + R_y * Real.sqrt M
    have hC_nn : 0 ≤ C := by positivity
    have hf_bnd : ∀ n, 0 < n → ∀ p ∈ E n, |f n p| ≤ C := fun n hn p hp ↦ by
      have h1 := abs_rlpTruncPrimalVal_le_of_sq_norm hn hRx.le hRy.le (hc n) p.2 p.1
      have h2 : Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n), p.2 i ^ 2) ≤ Real.sqrt M :=
        Real.sqrt_le_sqrt hp.2.2
      dsimp only [f, C]
      nlinarith [hRy.le]
    have hinv1 : Tendsto (fun n ↦ ((μ n).real (E n))⁻¹) atTop (nhds 1) := by
      simpa using hE_prob.inv₀ one_ne_zero
    have hset_int : Tendsto (fun n ↦ ∫ p in E n, (rlpPrimalEReal p.1 (c n) p.2).toReal ∂(μ n))
        atTop (nhds (rlpOptObjectiveLaw α ν)) := by
      let ξ_opt : ℝ := rlpOptObjectiveLaw α ν
      have hξ_pos : 0 < |ξ_opt| := abs_pos.mpr hv_neg.ne
      rw [Metric.tendsto_atTop]
      intro η hη
      let ε : ℝ := (η / 3) / |ξ_opt|
      have hε_pos : 0 < ε := div_pos (by positivity) hξ_pos
      have hε_eq : ε * |ξ_opt| = η / 3 := div_mul_cancel₀ _ hξ_pos.ne'
      have hthm1 := (tendsto_measureReal_rlpPrimalEReal_law_sub_le_mul_abs hm hα hc hν2 hpos
        hε_pos).2
      let Good : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) := fun n ↦
        {p | ∃ r : ℝ, rlpPrimalEReal p.1 (c n) p.2 = (r : EReal) ∧ |r - ξ_opt| ≤ η / 3}
      have hGood_meas : ∀ n, MeasurableSet (Good n) := fun n ↦
        measurableSet_good_rlpPrimalEReal (c n) ξ_opt (η / 3)
      have hGood_prob : Tendsto (fun n ↦ (μ n).real (Good n)) atTop (nhds 1) := by
        simpa only [Good, μ, rlpProdLaw, rlpMatLaw, rlpRhsLaw, ξ_opt, hε_eq] using hthm1
      have hGood_compl : Tendsto (fun n ↦ (μ n).real (Good n)ᶜ) atTop (nhds 0) := by
        have hsub : Tendsto (fun n ↦ 1 - (μ n).real (Good n)) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hGood_prob
        refine hsub.congr fun n ↦ ?_
        have hc := measureReal_compl (μ := μ n) (hGood_meas n)
        rw [probReal_univ] at hc
        linarith
      let K_d : ℝ := C + |ξ_opt| + 1
      have hKd_pos : 0 < K_d := by positivity
      have hev_gc :=
        hGood_compl.eventually (gt_mem_nhds (div_pos (by positivity : 0 < η / 3) hKd_pos))
      have hev_ec := hE_compl0.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < η / (4 * (|ξ_opt| + 1))))
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((eventually_gt_atTop 0).and <| heq_on_E.and <| hev_gc.and hev_ec)
      refine ⟨N₀, fun n hnN ↦ ?_⟩
      obtain ⟨hn, heq_n, hgc_n, hec_n⟩ := hN₀ n hnN
      have hf_cont : Continuous (f n) :=
        continuous_rlpTruncPrimalVal_prod_mat_rhs hRx.le hRy.le (c n)
      have hf_intOn : IntegrableOn (f n) (E n) (μ n) := by
        refine (integrableOn_const (C := C) (s := E n) (μ := μ n)
          (measure_ne_top _ _)).mono' hf_cont.aestronglyMeasurable.restrict ?_
        refine (ae_restrict_mem (hE_meas n)).mono fun p hp ↦ ?_
        rw [Real.norm_eq_abs]
        exact hf_bnd n hn p hp
      have hconst_intOn : IntegrableOn (fun _ ↦ ξ_opt) (E n) (μ n) :=
        integrableOn_const (measure_ne_top _ _)
      have hsub_intOn : IntegrableOn (fun p ↦ f n p - ξ_opt) (E n) (μ n) :=
        hf_intOn.sub hconst_intOn
      have hprim_eq : ∫ p in E n, (rlpPrimalEReal p.1 (c n) p.2).toReal ∂(μ n) =
          ∫ p in E n, f n p ∂(μ n) :=
        MeasureTheory.setIntegral_congr_fun (hE_meas n) fun p hp ↦ by
          rw [heq_n p hp, EReal.toReal_coe]
      have hdiff_split : ∫ p in E n, f n p ∂(μ n) - ξ_opt =
          (∫ p in E n, (f n p - ξ_opt) ∂(μ n)) - (μ n).real (E n)ᶜ * ξ_opt := by
        rw [MeasureTheory.integral_sub hf_intOn hconst_intOn,
          MeasureTheory.setIntegral_const, smul_eq_mul]
        have hcomp := measureReal_compl (μ := μ n) (hE_meas n)
        rw [probReal_univ] at hcomp
        have heqE : (μ n).real (E n) = 1 - (μ n).real (E n)ᶜ := by linarith
        rw [heqE]; ring
      have hE1_sub : E n ∩ Good n ∪ E n \ Good n = E n := inter_union_sdiff (E n) (Good n)
      have hdisj : Disjoint (E n ∩ Good n) (E n \ Good n) := disjoint_sdiff_self_right.mono_left
        inter_subset_right
      have hdiff_meas : MeasurableSet (E n \ Good n) := (hE_meas n).diff (hGood_meas n)
      have hint_E1 : IntegrableOn (fun p ↦ f n p - ξ_opt) (E n ∩ Good n) (μ n) :=
        hsub_intOn.mono_set inter_subset_left
      have hint_E2 : IntegrableOn (fun p ↦ f n p - ξ_opt) (E n \ Good n) (μ n) :=
        hsub_intOn.mono_set sdiff_subset
      have hsplit_int : ∫ p in E n, (f n p - ξ_opt) ∂(μ n) =
          (∫ p in E n ∩ Good n, (f n p - ξ_opt) ∂(μ n)) +
          ∫ p in E n \ Good n, (f n p - ξ_opt) ∂(μ n) := by
        conv_lhs => rw [← hE1_sub]
        exact MeasureTheory.setIntegral_union hdisj hdiff_meas hint_E1 hint_E2
      have hbound_E1 : |∫ p in E n ∩ Good n, (f n p - ξ_opt) ∂(μ n)| ≤ η / 3 := by
        calc |∫ p in E n ∩ Good n, (f n p - ξ_opt) ∂(μ n)|
            ≤ ∫ p in E n ∩ Good n, |f n p - ξ_opt| ∂(μ n) :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ _ in E n ∩ Good n, (η / 3) ∂(μ n) := by
              refine MeasureTheory.setIntegral_mono_on hint_E1.abs
                (integrableOn_const (measure_ne_top _ _)) ((hE_meas n).inter (hGood_meas n))
                fun p hp ↦ ?_
              obtain ⟨r, hr, hr_le⟩ := hp.2
              have hfr : f n p = r := by
                have h1 : ((f n p : ℝ) : EReal) = (r : EReal) := (heq_n p hp.1).symm.trans hr
                exact EReal.coe_eq_coe_iff.mp h1
              rwa [hfr]
          _ = (μ n).real (E n ∩ Good n) * (η / 3) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
          _ = η / 3 := one_mul _
      have hbound_E2 :
          |∫ p in E n \ Good n, (f n p - ξ_opt) ∂(μ n)| ≤ K_d * (μ n).real (Good n)ᶜ := by
        calc |∫ p in E n \ Good n, (f n p - ξ_opt) ∂(μ n)|
            ≤ ∫ p in E n \ Good n, |f n p - ξ_opt| ∂(μ n) :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ _ in E n \ Good n, K_d ∂(μ n) := by
              refine MeasureTheory.setIntegral_mono_on hint_E2.abs
                (integrableOn_const (measure_ne_top _ _)) hdiff_meas fun p hp ↦ ?_
              have hfb := hf_bnd n hn p hp.1
              have htri := abs_sub_le (f n p) 0 ξ_opt
              rw [sub_zero, zero_sub, abs_neg] at htri
              dsimp only [K_d]; linarith
          _ = (μ n).real (E n \ Good n) * K_d := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul]
          _ ≤ (μ n).real (Good n)ᶜ * K_d := by
              refine mul_le_mul_of_nonneg_right ?_ hKd_pos.le
              exact measureReal_mono fun p hp ↦ hp.2
          _ = K_d * (μ n).real (Good n)ᶜ := mul_comm _ _
      have hterm2 : K_d * (μ n).real (Good n)ᶜ < η / 3 := by
        calc K_d * (μ n).real (Good n)ᶜ < K_d * ((η / 3) / K_d) :=
              mul_lt_mul_of_pos_left hgc_n hKd_pos
          _ = η / 3 := mul_div_cancel₀ _ hKd_pos.ne'
      have hterm3 : |(μ n).real (E n)ᶜ * ξ_opt| < η / 4 := by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        calc (μ n).real (E n)ᶜ * |ξ_opt|
            ≤ (μ n).real (E n)ᶜ * (|ξ_opt| + 1) := by
              nlinarith [measureReal_nonneg (μ := μ n) (s := (E n)ᶜ)]
          _ < (η / (4 * (|ξ_opt| + 1))) * (|ξ_opt| + 1) :=
              mul_lt_mul_of_pos_right hec_n (by positivity)
          _ = η / 4 := by field_simp [(by positivity : |ξ_opt| + 1 ≠ 0)]
      change dist (∫ p in E n, (rlpPrimalEReal p.1 (c n) p.2).toReal ∂(μ n)) ξ_opt < η
      rw [Real.dist_eq, hprim_eq, hdiff_split]
      have htri1 := abs_sub
        (∫ p in E n, (f n p - ξ_opt) ∂(μ n)) ((μ n).real (E n)ᶜ * ξ_opt)
      have htri2 := abs_add_le
        (∫ p in E n ∩ Good n, (f n p - ξ_opt) ∂(μ n))
        (∫ p in E n \ Good n, (f n p - ξ_opt) ∂(μ n))
      rw [hsplit_int] at htri1
      rw [hsplit_int]
      linarith
    simpa using hinv1.mul hset_int

private noncomputable def sphTruncMean {m n : ℕ} (R_x R_y : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) : ℝ :=
  -2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))

private lemma measurable_sphTruncMean_prod {m n : ℕ} (hn : 0 < n) {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      sphTruncMean R_x R_y p.1 p.2) := by
  have hcont := continuous_spherical_rlpTruncPrimalVal_prod_mat_rhs (m := m) hn hRx hRy
  exact (hcont.stronglyMeasurable.integral_prod_left
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    ).measurable.const_mul (-2)

private lemma sphTruncMean_abs_sub_le {m n : ℕ} (hn : 0 < n) {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℝ) :
    |sphTruncMean R_x R_y A a - (-2 * ξ)| ≤
      2 * (R_x + R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) + |ξ|) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1,
    fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h; simp at this⟩
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let M_a : ℝ := R_x + R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2)
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun θ ↦ rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A
  have hg_cont : Continuous g :=
    Continuous.comp (f := fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (θ, (A, a)))
      (continuous_spherical_rlpTruncPrimalVal_prod_mat_rhs hn hRx hRy)
      (continuous_id.prodMk continuous_const)
  have hg_bnd : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |g θ| ≤ M_a := fun θ ↦ by
    have hθ_norm : ‖-(Real.sqrt (n : ℝ) • θ.1)‖ = Real.sqrt (n : ℝ) := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    exact abs_rlpTruncPrimalVal_le_of_sq_norm hn hRx hRy hθ_norm a A
  have hg_int : Integrable g σ :=
    (integrable_const M_a).mono' hg_cont.aestronglyMeasurable
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hg_bnd θ)
  have hint_bnd : |∫ θ, g θ ∂σ| ≤ M_a := by
    have h1 : |∫ θ, g θ ∂σ| ≤ ∫ θ, |g θ| ∂σ := MeasureTheory.abs_integral_le_integral_abs
    have h2 : ∫ θ, |g θ| ∂σ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, M_a ∂σ :=
      integral_mono hg_int.abs (integrable_const M_a) hg_bnd
    have h3 : ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, M_a ∂σ = M_a := by
      have _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
        (E := EuclideanSpace ℝ (Fin n))
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    exact h1.trans (h2.trans_eq h3)
  have heq_sub : sphTruncMean R_x R_y A a - (-2 * ξ) = -2 * ((∫ θ, g θ ∂σ) - ξ) := by
    rw [sphTruncMean]; ring
  have htri : |(∫ θ, g θ ∂σ) - ξ| ≤ M_a + |ξ| :=
    (abs_sub _ _).trans (add_le_add hint_bnd le_rfl)
  rw [heq_sub, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left htri zero_le_two

private lemma slice_sphInt_measureReal_le {m n : ℕ} (hn : 0 < n)
    {R_x R_y ξ δ_s ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε)
    {c₀ : EuclideanSpace ℝ (Fin n)} (hc₀ : ‖c₀‖ = Real.sqrt (n : ℝ))
    (a : Fin m → ℝ)
    (hint : |∫ A, rlpTruncPrimalVal R_x R_y c₀ a A
        ∂(TauCeti.Probability.stdGaussianMatrix m n) - ξ| ≤ 2 * δ_s) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {A | ε ≤ |sphTruncMean R_x R_y A a - (-2 * ξ)|} ≤
      (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)) + (2 / ε) * (2 * δ_s) := by
  let μA := TauCeti.Probability.stdGaussianMatrix m n
  let f_a : Matrix (Fin m) (Fin n) ℝ → ℝ := rlpTruncPrimalVal R_x R_y c₀ a
  have hf_int : Integrable f_a μA := ProbabilityTheory.integrable_gordonPrimalVal
    (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx.le)
    (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
    (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy.le))
    (continuous_rlpPsi c₀ a).continuousOn
  set mA := ∫ A, f_a A ∂μA
  have htri : ∫ A, |f_a A - ξ| ∂μA ≤ ∫ A, (|f_a A - mA| + |mA - ξ|) ∂μA :=
    integral_mono (hf_int.sub (integrable_const _)).abs
      ((hf_int.sub (integrable_const _)).abs.add (integrable_const _)) fun A ↦
      abs_sub_le (f_a A) mA ξ
  have hadd : ∫ A, (|f_a A - mA| + |mA - ξ|) ∂μA = (∫ A, |f_a A - mA| ∂μA) + |mA - ξ| := by
    have hi1 : Integrable (fun A ↦ |f_a A - mA|) μA := (hf_int.sub (integrable_const _)).abs
    have hi2 : Integrable (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ |mA - ξ|) μA := integrable_const _
    exact (integral_add hi1 hi2).trans (by simp [integral_const, probReal_univ])
  have hpoinc_a := integral_abs_rlpTruncPrimalVal_sub_integral_le hRx.le hRy.le c₀ a
  have hL1_a : ∫ A, |f_a A - ξ| ∂μA ≤ R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) + 2 * δ_s := by
    linarith [htri.trans_eq hadd]
  have hsph_int_le := integral_abs_spherical_rlpTruncPrimalVal_sub_le hn hRx.le hRy.le hc₀ a ξ
  let Y : Matrix (Fin m) (Fin n) ℝ → ℝ := fun A ↦ |sphTruncMean R_x R_y A a - (-2 * ξ)|
  have hY_meas : Measurable Y :=
    continuous_abs.measurable.comp
      (((measurable_sphTruncMean_prod hn hRx.le hRy.le).comp
        (measurable_id.prodMk measurable_const)).sub measurable_const)
  have hY_int : Integrable Y μA :=
    (integrable_const _).mono' hY_meas.aestronglyMeasurable
      (.of_forall fun A ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact sphTruncMean_abs_sub_le hn hRx.le hRy.le a A ξ)
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) hY_int ε
  have hdiv_le : μA.real {A | ε ≤ Y A} ≤ (∫ A, Y A ∂μA) / ε := by
    rw [le_div_iff₀' hε]; exact hmark
  have hchain : (∫ A, Y A ∂μA) / ε ≤
      (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) + 2 * δ_s) := by
    calc (∫ A, Y A ∂μA) / ε
        ≤ (2 * ∫ A, |f_a A - ξ| ∂μA) / ε := div_le_div_of_nonneg_right hsph_int_le hε.le
      _ ≤ (2 * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) + 2 * δ_s)) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1_a zero_le_two) hε.le
      _ = (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) + 2 * δ_s) := by ring
  exact hdiv_le.trans hchain |>.trans_eq (mul_add _ _ _)

/-- Mean-width concentration for the Gaussian polyhedron `{x | ∀ i, (A *ᵥ x) i ≤ a i}` with
random i.i.d. constraint entries `aᵢ ~ ν`: assuming `2 < α`, `m n / n → α`, finite second moment
of `ν`, and `0 < a` `ν`-a.e., under the joint product law
`(stdGaussianMatrix (m n) n).prod (Measure.pi fun _ ↦ ν)` with probability tending to `1` the
polyhedron is nonempty and bounded and its mean width `polyhedronMeanWidth` satisfies
`|polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjectiveLaw α ν)| < ε` (equivalently
`2 * |rlpOptObjectiveLaw α ν|`). -/
theorem tendsto_measureReal_polyhedronMeanWidth_law_sub_le {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    (hpos : ∀ᵐ a ∂ν, 0 < a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      ((TauCeti.Probability.stdGaussianMatrix (m n) n).prod
        (Measure.pi fun _ : Fin (m n) ↦ ν)).real
      {p | ∃ (hne : (rlpPolyhedron p.1 p.2).Nonempty)
        (hbdd : Bornology.IsBounded (rlpPolyhedron p.1 p.2)),
        |polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjectiveLaw α ν)| < ε})
      atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  let c₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) := fun n ↦
    if hn : 0 < n then Real.sqrt (n : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else 0
  have hc₀ : ∀ n, ‖c₀ n‖ = Real.sqrt (n : ℝ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c₀]
    · simp [c₀, hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single]
  let Good : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) := fun n ↦
    {p | ∃ (hne : (rlpPolyhedron p.1 p.2).Nonempty)
      (hbdd : Bornology.IsBounded (rlpPolyhedron p.1 p.2)),
      |polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjectiveLaw α ν)| < ε}
  change Tendsto (fun n ↦ (rlpProdLaw m ν n).real (Good n)) atTop (nhds 1)
  refine tendsto_measureReal_eq_one_of_compl_event (rlpProdLaw m ν) ?_
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη_pos : 0 < η := hη
  let δ_s : ℝ := (ε * min η 1) / 16
  have hδs_pos : 0 < δ_s := by positivity
  obtain ⟨x₀, δ, γ, R_x, R_y, M, G, hx₀, hδ, hγ, hRx, hRy, _hM_pos, hδ_eq, _hx₀R, hF_slat, hMR,
      hRy1, _hRy2, htrunc_eq, _hv_neg, hG_eq, hG_meas, hGc⟩ :=
    exists_law_params_and_good_rhs hm hα hν2 hpos δ_s hδs_pos
  obtain ⟨hfeas0, ⟨b_slat, hb_slat_nn, hb_slat0, hb_slat⟩⟩ :=
    tendsto_rlpFeas_and_slater_bounds hm hα hδ_eq hx₀ hγ
  have hev_int := eventually_abs_integral_rlpTruncPrimalVal_sub_emp_le hα_pos.le hm hc₀ hRx hRy
    hδs_pos
  have hpoinc : Tendsto (fun n : ℕ ↦ (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, zero_mul] using ((hinv.mul_const R_y).const_mul R_x).const_mul (2 / ε)
  have hev_feas := hfeas0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8))
  have hev_slat := hb_slat0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8))
  have hev_poinc := hpoinc.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8))
  have hev_G := hGc.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_gt_atTop 0).and <| hev_int.and <| hev_feas.and <| hev_slat.and <|
      hev_poinc.and hev_G)
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  obtain ⟨hn, hint_n, hfeas_n, hslat_n, hpoinc_n, hG_n⟩ := hN₀ n hnN
  set sphInt : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) → ℝ :=
    fun p ↦ sphTruncMean R_x R_y p.1 p.2
  have hsph_meas : Measurable sphInt := measurable_sphTruncMean_prod hn hRx.le hRy.le
  let B_m : Set (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) :=
    {p | rlpFeasVal p.1 < δ} ∪ {p | rlpDualSlaterVal x₀ p.2 p.1 < γ} ∪
      {p | ε ≤ |sphInt p - (-2 * rlpOptObjectiveLaw α ν)|}
  have hBm_meas : MeasurableSet B_m := by
    have hm1 : MeasurableSet {p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) |
        rlpFeasVal p.1 < δ} :=
      (continuous_rlpFeasVal.comp continuous_fst).measurable measurableSet_Iio
    have hm2 : MeasurableSet {p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) |
        rlpDualSlaterVal x₀ p.2 p.1 < γ} :=
      (continuous_rlpDualSlaterVal_prod hx₀.le).measurable measurableSet_Iio
    have hm3 : MeasurableSet {p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) |
        ε ≤ |sphInt p - (-2 * rlpOptObjectiveLaw α ν)|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hsph_meas.sub measurable_const))
    exact (hm1.union hm2).union hm3
  let p_slice : ℝ := (rlpMatLaw m n).real {A | rlpFeasVal A < δ} + b_slat n +
    ((2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)) + (2 / ε) * (2 * δ_s))
  have hp_slice_nn : 0 ≤ p_slice := by
    have h1 : 0 ≤ (rlpMatLaw m n).real {A | rlpFeasVal A < δ} := measureReal_nonneg
    have h2 : 0 ≤ b_slat n := hb_slat_nn n
    have h3 : 0 ≤ (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)) + (2 / ε) * (2 * δ_s) := by
      positivity
    dsimp only [p_slice]; linarith
  have hBm_le : (rlpProdLaw m ν n).real B_m ≤ p_slice + (rlpRhsLaw m ν n).real (G n)ᶜ := by
    refine measureReal_prod_bad_le_of_good_rhs (rlpMatLaw m n) (rlpRhsLaw m ν n) (hG_meas n)
      hBm_meas hp_slice_nn fun a haG ↦ ?_
    rw [hG_eq n] at haG
    obtain ⟨_ha_sq, ha_prof, ha_scal⟩ := haG
    have ha_slat_prof : rlpEmpiricalProfile n a x₀ ≤ x₀ - 3 * γ := by
      have h1 := (abs_le.mp ha_prof).2
      linarith [hF_slat]
    let S₁ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpFeasVal A < δ}
    let S₂ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpDualSlaterVal x₀ a A < γ}
    let S₃ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
      {A | ε ≤ |sphTruncMean R_x R_y A a - (-2 * rlpOptObjectiveLaw α ν)|}
    have hslice_eq : {A | (A, a) ∈ B_m} = S₁ ∪ S₂ ∪ S₃ := by
      ext A; simp only [B_m, sphInt, S₁, S₂, S₃, mem_ofPred_eq, mem_union]
    rw [hslice_eq]
    have hslat_le : (rlpMatLaw m n).real S₂ ≤ b_slat n := hb_slat n a ha_slat_prof
    have hmean_a : |∫ A, rlpTruncPrimalVal R_x R_y (c₀ n) a A ∂(rlpMatLaw m n) -
        rlpOptObjectiveLaw α ν| ≤ 2 * δ_s := by
      have h1 := hint_n a
      rw [htrunc_eq] at ha_scal
      linarith [abs_sub_le (∫ A, rlpTruncPrimalVal R_x R_y (c₀ n) a A ∂(rlpMatLaw m n))
        (rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y) (rlpOptObjectiveLaw α ν)]
    have hsph_le : (rlpMatLaw m n).real S₃ ≤
        (2 / ε) * (R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)) + (2 / ε) * (2 * δ_s) :=
      slice_sphInt_measureReal_le hn hRx hRy hε (hc₀ n) a hmean_a
    have h1 := measureReal_union_le (μ := rlpMatLaw m n) (S₁ ∪ S₂) S₃
    have h2 := measureReal_union_le (μ := rlpMatLaw m n) S₁ S₂
    dsimp only [p_slice]
    linarith
  have hcov_bad : (Good n)ᶜ ⊆ B_m ∪ Prod.snd ⁻¹' (G n)ᶜ := by
    intro p hp
    simp only [Good, mem_compl_iff, mem_ofPred_eq, mem_union, mem_preimage, B_m] at hp ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨⟨hfeas_ge, hslat_ge⟩, hsph_lt⟩, haG_p⟩ := hnot
    have ha_sq : (n : ℝ)⁻¹ * ∑ i : Fin (m n), p.2 i ^ 2 ≤ M := by
      rw [hG_eq n] at haG_p
      exact haG_p.1
    have hsub_p := rlpPolyhedron_subset_of_feas_sq hn hδ hMR hfeas_ge ha_sq
    have hne_p : (rlpPolyhedron p.1 p.2).Nonempty :=
      (nonempty_rlpPolyhedron_of_rlpDualSlaterVal hn hx₀.le hγ hslat_ge).mono inter_subset_left
    have hbdd_p : Bornology.IsBounded (rlpPolyhedron p.1 p.2) :=
      Metric.isBounded_closedBall.subset hsub_p
    refine hp ⟨hne_p, hbdd_p, ?_⟩
    rwa [polyhedronMeanWidth_eq_on_good_event hn hx₀.le hγ hsub_p hslat_ge hRy1 hne_p hbdd_p]
  have hsnd_eq : (rlpProdLaw m ν n).real (Prod.snd ⁻¹' (G n)ᶜ) = (rlpRhsLaw m ν n).real (G n)ᶜ :=
    MeasureTheory.measurePreserving_snd.measureReal_preimage (hG_meas n).compl.nullMeasurableSet
  have hbad_le : (rlpProdLaw m ν n).real (Good n)ᶜ ≤
      p_slice + 2 * (rlpRhsLaw m ν n).real (G n)ᶜ := by
    have h1 := measureReal_mono (μ := rlpProdLaw m ν n) hcov_bad
    have h2 := measureReal_union_le (μ := rlpProdLaw m ν n) B_m (Prod.snd ⁻¹' (G n)ᶜ)
    linarith [hBm_le, hsnd_eq]
  have hδs_bound : (2 / ε) * (2 * δ_s) ≤ η / 4 := by
    have hmin_le : min η 1 ≤ η := min_le_left _ _
    have hcalc : (2 / ε) * (2 * δ_s) = (min η 1) / 4 := by
      dsimp only [δ_s]; field_simp [hε.ne']; ring
    linarith
  have htot_lt : p_slice + 2 * (rlpRhsLaw m ν n).real (G n)ᶜ < η := by
    have hG_bound : (rlpRhsLaw m ν n).real (G n)ᶜ < η / 8 := hG_n
    dsimp only [p_slice]
    linarith [hfeas_n, hslat_n, hpoinc_n, hδs_bound, hG_bound]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbad_le.trans_lt htot_lt

end RandomLawTheorem2

end Papers.arxiv_2403_03637

end
