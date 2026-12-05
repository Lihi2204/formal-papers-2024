module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Support
public import Papers.arxiv_2410_09214.ProductRule
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Boundary Support, Jump Formula, and Lipschitz Dual Realization of Normal Traces

This module formalizes the remaining results of Section 2.2 (lines 891–982 and 1018–1202) of
Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the
Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Lines 891–934, Lemma 2.10 (`\label{muyutil}`)**: `variation_divMeasure_compl_support_eq_zero`,
  `isExtendedDivMeasure_of_support_subset`, `divMeasure_eq_of_support_subset`,
  `divMeasure_apply_univ_eq_zero`, and `divMeasure_apply_self_eq_zero`.
- **Lines 937–961, Corollary 2.11 (`\label{cor:normaltrace_closure}`)**:
  `normalTraceW1Infty_eq_integral_sdiff_of_tsupport_subset` and
  `normalTraceW1Infty_closure_eq_integral_sdiff`.
- **Lines 963–981, Remark 2.12 (`\label{rem:inner_outer_trace}`, Eq. `\label{eq:trace_jump}`)**:
  `normalTraceW1Infty_sub_closure`, `normalTraceW1Infty_eq_closure_of_variation_frontier_eq_zero`,
  `countable_normalTraceW1Infty_parallelSet_ne_closure`, and
  `normalTraceW1Infty_lpDivMeasure_eq_closure`.
- **Lines 1021–1054, Lemma 2.14 (`\label{soporte}`)**: `abs_normalTraceC1_le`,
  `normalTraceDistOrderOne`, `dsupport_normalTraceDistOrderOne_subset_frontier`,
  `dsupport_normalTraceDist_subset_frontier`, `normalTraceC1_eq_zero_of_disjoint_tsupport_frontier`,
  and `normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier`.
- **Lines 1061–1167, Theorem 2.15 (`\label{prop:normaltrace_support}`) & Remark 2.16**:
  `normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier` and
  `normalTraceW1Infty_lpDivMeasure_eq_zero_of_eq_zero_on_frontier`.
- **Lines 1170–1201, Corollary 2.17 (`\label{eq:normaltrace_lipschitz_dual}`)**:
  `BoundedLipschitzOn`, `restrictBoundedLipschitz`, `extendBoundedLipschitz`,
  `normalTraceLipschitzDual`, `normalTraceLipschitzDual_restrict`, and
  `existsUnique_normalTraceLipschitzDual`.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction CompactConvergenceCLM ContDiff Distributions ENNReal NNReal
  RealInnerProductSpace Topology Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Zero-extension and vanishing total divergence (Lemma 2.10) -/

section ZeroTotalDivergence
variable {n : ℕ}

private lemma sdiff_inter_left {α : Type*} (A B : Set α) : A \ (A ∩ B) = A \ B := by
  ext x; exact ⟨fun h ↦ ⟨h.1, fun hx ↦ h.2 ⟨h.1, hx⟩⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.2⟩⟩
private lemma tsupport_gradient_subset_tsupport (φ : Euc (Fin n) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun _ hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx'])
private lemma continuous_gradient_of_contDiff_one {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
private lemma signedMeasure_apply_eq_zero_of_variation_eq_zero {σ : SignM n}
    {E : Set (Euc (Fin n))} (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0
private lemma signedMeasure_apply_sdiff_add {σ : SignM n} {A B : Set (Euc (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) : σ B + σ (A \ B) = σ A := by
  have heval (S : Set (Euc (Fin n))) : σ S = ∫ᵛ _ in S, (1 : ℝ) ∂[mulRR; σ] := by
    rw [VectorMeasure.setIntegral_const, mul_apply', one_mul]
  rw [heval B, heval (A \ B), heval A, ← VectorMeasure.integral_indicator hB,
    ← VectorMeasure.integral_indicator (hA.diff hB), ← VectorMeasure.integral_indicator hA,
    ← VectorMeasure.integral_fun_add
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator hB)
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator (hA.diff hB))]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxB : x ∈ B
  · simp [hxB, hBA hxB]
  · by_cases hxA : x ∈ A <;> simp [hxA, hxB]
/-- $|\mathrm{div}\,\mathbf{F}|$ vanishes outside $\mathrm{spt}(|\mathbf{F}|)$. -/
theorem variation_divMeasure_compl_support_eq_zero {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) :
    (divMeasure Ω F).variation (Measure.support F.variation)ᶜ = 0 := by
  have hvar_open : (divMeasure Ω F).variation (Ω ∩ (Measure.support F.variation)ᶜ) = 0 := by
    rw [variation_divMeasure_open hΩ hF (hΩ.inter Measure.isClosed_support.isOpen_compl)
      inter_subset_left, divTotalVariation_def]
    refine nonpos_iff_eq_zero.mp (iSup_le fun φ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
      iSup_le fun hsupp ↦ iSup_le fun _ ↦ ?_)
    have hae : gradient φ =ᵐ[F.variation] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := F.variation)] with x hxK
      exact image_eq_zero_of_notMem_tsupport fun hg ↦
        (hsupp (tsupport_gradient_subset_tsupport φ hg)).2 hxK
    rw [VectorMeasure.integral_eq_zero_of_ae hae, ENNReal.ofReal_zero]
  exact measure_mono_null (fun x hx ↦ (em (x ∈ Ω)).elim (fun hxΩ ↦ Or.inl ⟨hxΩ, hx⟩) Or.inr)
    (measure_union_null hvar_open (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure Ω F)))
/-- **Zero-extension of $\mathcal{DM}^{\mathrm{ext}}$ fields with support inside $\Omega$**
(Lemma 2.10, lines 900–915, without assuming compactness of $\mathrm{spt}(|\mathbf{F}|)$). -/
theorem isExtendedDivMeasure_and_divMeasure_eq_of_support_subset {Ω Ω' : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hsub : Ω ⊆ Ω') {F : VecM n} (hF : IsExtendedDivMeasure Ω F)
    (hsupp : Measure.support F.variation ⊆ Ω) :
    IsExtendedDivMeasure Ω' F ∧ divMeasure Ω' F = divMeasure Ω F := by
  refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ'
    (hF.isConcentratedOn.mono hsub) ((isConcentratedOn_divMeasure Ω F).mono hsub)
    fun φ hφ hcφ _ ↦ ?_
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨Ω, hΩ⟩) (n := ⊤)
    (hcφ.isCompact.inter_right Measure.isClosed_support) (inter_subset_right.trans hsupp)
  have hKW : tsupport φ ∩ Measure.support F.variation ⊆ interior {x | χ x = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr hχ1
  let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * φ x
  have hψ_div : ψ =ᵐ[(divMeasure Ω F).variation] φ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (variation_divMeasure_compl_support_eq_zero hΩ hF)] with x hx
    by_cases hxφ : x ∈ tsupport φ
    · have h1 : χ x = 1 := interior_subset (hKW ⟨hxφ, not_not.mp hx⟩); simp [ψ, h1]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hxφ]
  have hψ_grad : gradient ψ =ᵐ[F.variation] gradient φ := by
    filter_upwards [Measure.support_mem_ae (μ := F.variation)] with x hxS
    by_cases hxφ : x ∈ tsupport φ
    · refine EventuallyEq.gradient_eq ?_
      filter_upwards [isOpen_interior.mem_nhds (hKW ⟨hxφ, hxS⟩)] with y hy
      have h1 : χ y = 1 := interior_subset hy; simp [ψ, h1]
    · have hevφ : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxφ
      have hevψ : ψ =ᶠ[𝓝 x] 0 := hevφ.mono fun y hy ↦ by
        simp only [ψ, Pi.zero_apply] at hy ⊢; rw [hy, mul_zero]
      exact hevψ.gradient_eq.trans hevφ.gradient_eq.symm
  rw [← VectorMeasure.integral_congr_ae hψ_div, ← VectorMeasure.integral_congr_ae hψ_grad,
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF (χ.contDiff.mul hφ)
      χ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans χ.tsupport_subset)]
/-- Zero-extension of `IsExtendedDivMeasure` when $\mathrm{spt}(|\mathbf{F}|) \subseteq \Omega$. -/
theorem isExtendedDivMeasure_of_support_subset {Ω Ω' : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hsub : Ω ⊆ Ω') {F : VecM n} (hF : IsExtendedDivMeasure Ω F)
    (hsupp : Measure.support F.variation ⊆ Ω) : IsExtendedDivMeasure Ω' F :=
  (isExtendedDivMeasure_and_divMeasure_eq_of_support_subset hΩ hΩ' hsub hF hsupp).1
/-- Zero-extension preserves `divMeasure` when $\mathrm{spt}(|\mathbf{F}|) \subseteq \Omega$. -/
theorem divMeasure_eq_of_support_subset {Ω Ω' : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hsub : Ω ⊆ Ω') {F : VecM n} (hF : IsExtendedDivMeasure Ω F)
    (hsupp : Measure.support F.variation ⊆ Ω) : divMeasure Ω' F = divMeasure Ω F :=
  (isExtendedDivMeasure_and_divMeasure_eq_of_support_subset hΩ hΩ' hsub hF hsupp).2
/-- **Lemma 2.10 (global form, `\label{muyutil}`)**: $(\mathrm{div}\,\mathbf{F})(\mathbb{R}^n) = 0$
when $\mathrm{spt}(|\mathbf{F}|) \subseteq \Omega$. -/
theorem divMeasure_apply_univ_eq_zero {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (hsupp : Measure.support F.variation ⊆ Ω) :
    (divMeasure Ω F) univ = 0 := by
  obtain ⟨hF_univ, hdiv_univ⟩ :=
    isExtendedDivMeasure_and_divMeasure_eq_of_support_subset hΩ isOpen_univ (subset_univ Ω) hF hsupp
  obtain ⟨c, -, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euc (Fin n))
  have hstep (k : ℕ) : ∃ χ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (closedBall 0 k) ∧ HasCompactSupport χ ∧ ∀ x, ‖gradient χ x‖ ≤ c := by
    obtain ⟨χ, hcd, hrng, h1, hts, hgrad, -⟩ := hcut 0 (Nat.cast_nonneg k) (lt_add_one (k : ℝ))
    exact ⟨χ, hcd, fun x ↦ hrng (mem_range_self x), h1,
      (isCompact_closedBall 0 ((k : ℝ) + 1)).of_isClosed_subset (isClosed_tsupport χ) hts,
      fun x ↦ by simpa [add_sub_cancel_left] using hgrad x⟩
  choose χ hχ_cd hχ_Icc hχ_one hχ_cpt hχ_grad using hstep
  have hibp (k : ℕ) :
      ∫ᵛ x, χ k x ∂[mulRR; divMeasure Ω F] = -∫ᵛ x, gradient (χ k) x ∂[innerSL ℝ; F] :=
    hdiv_univ ▸ integral_divMeasure_eq_neg_integral_gradient_smooth isOpen_univ hF_univ (hχ_cd k)
      (hχ_cpt k) (subset_univ _)
  have ht_lhs : Tendsto (fun k ↦ ∫ᵛ x, χ k x ∂[mulRR; divMeasure Ω F]) atTop
      (𝓝 ((divMeasure Ω F) univ)) := by
    rw [show (divMeasure Ω F) univ = ∫ᵛ _ : Euc (Fin n), (1 : ℝ) ∂[mulRR; divMeasure Ω F] by
      rw [VectorMeasure.integral_const, mul_apply', one_mul]]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hχ_cd k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hχ_Icc k x).1]; exact (hχ_Icc k x).2
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖x‖
      exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
        hχ_one k (mem_closedBall_zero_iff.mpr (hk₀.trans (by exact_mod_cast hk)))
  have ht_rhs : Tendsto (fun k ↦ -∫ᵛ x, gradient (χ k) x ∂[innerSL ℝ; F]) atTop (𝓝 0) := by
    suffices h0 : Tendsto (fun k ↦ ∫ᵛ x, gradient (χ k) x ∂[innerSL ℝ; F]) atTop (𝓝 0) by
      simpa using h0.neg
    rw [show (0 : ℝ) = ∫ᵛ _ : Euc (Fin n), (0 : Euc (Fin n)) ∂[innerSL ℝ; F] by simp]
    have hmeas (k : ℕ) : AEStronglyMeasurable (gradient (χ k)) F.variation :=
      (continuous_gradient_of_contDiff_one ((hχ_cd k).of_le (by simp))).aestronglyMeasurable
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ c)
      hmeas (integrable_const c) (fun k ↦ ae_of_all _ (hχ_grad k)) (ae_of_all _ fun x ↦ ?_)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
    have hev : χ k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hk₀.trans_le (by exact_mod_cast hk))))
      fun _ hy ↦ hχ_one k (ball_subset_closedBall hy)
    rw [hev.gradient_eq]; simp [gradient]
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' (Eventually.of_forall fun k ↦ (hibp k).symm))
/-- **Lemma 2.10 (`\label{muyutil}`, lines 891–934)**: $(\mathrm{div}\,\mathbf{F})(\Omega) = 0$
when $\mathrm{spt}(|\mathbf{F}|) \subseteq \Omega$. -/
theorem divMeasure_apply_self_eq_zero {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (hsupp : Measure.support F.variation ⊆ Ω) :
    (divMeasure Ω F) Ω = 0 := by
  have hcompl : (divMeasure Ω F) Ωᶜ = 0 := signedMeasure_apply_eq_zero_of_variation_eq_zero
    (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure Ω F))
  have hsum := signedMeasure_apply_sdiff_add (σ := divMeasure Ω F) MeasurableSet.univ
    hΩ.measurableSet (subset_univ Ω)
  rwa [← Set.compl_eq_univ_sdiff, hcompl, add_zero, divMeasure_apply_univ_eq_zero hΩ hF hsupp]
    at hsum
end ZeroTotalDivergence

/-! ### 2. Exterior normal trace and jump across $\partial U$ (Corollary 2.11 & Remark 2.12) -/

section ExteriorNormalTraceAndJump
variable {n : ℕ}
/-- Borel form of Corollary 2.11 when $\mathrm{tsupport}\,u \subseteq \Omega$. -/
theorem normalTraceW1Infty_eq_integral_sdiff_of_tsupport_subset (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    {u : TauCeti.W1p volume Ω ⊤} (hsu : tsupport (w1pTopRep Ω u) ⊆ Ω) :
    normalTraceW1Infty Ω F E u = (anzellottiPairing Ω F u) ((Ω : Set (Euc (Fin n))) \ E) +
      ∫ᵛ x in (Ω : Set (Euc (Fin n))) \ E, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F] := by
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
  have hdivΩ : (divMeasure Ω G) Ω = 0 :=
    divMeasure_apply_self_eq_zero Ω.isOpen (isExtendedDivMeasure_w1pTop_smul Ω hF u)
      ((support_variation_smulVectorMeasure_subset_tsupport (w1pTopRep Ω u) F).trans hsu)
  let σ : SignM n := divMeasure Ω G
  have hE_out : σ (E \ Ω) = 0 := signedMeasure_apply_eq_zero_of_variation_eq_zero <|
    measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure _ G))
  have hE_split : σ (E ∩ Ω) + σ (E \ Ω) = σ E := sdiff_inter_left E (Ω : Set _) ▸
    signedMeasure_apply_sdiff_add hE (hE.inter Ω.isOpen.measurableSet) inter_subset_left
  have hΩ_split : σ (E ∩ Ω) + σ ((Ω : Set _) \ E) = σ Ω := by
    rw [inter_comm, ← sdiff_inter_left (Ω : Set _) E]
    exact signedMeasure_apply_sdiff_add Ω.isOpen.measurableSet (Ω.isOpen.measurableSet.inter hE)
      inter_subset_left
  have hneg : -σ E = σ ((Ω : Set _) \ E) := by linarith [hE_out, hE_split, hΩ_split, hdivΩ]
  rw [normalTraceW1Infty_def, show -(divMeasure Ω G) E = -σ E from rfl, hneg,
    show σ = divMeasure Ω G from rfl, divMeasure_w1pTop_smul, add_apply,
    signedSmul_apply (integrable_w1pTopRep _ Ω u), add_comm]
/-- **Corollary 2.11 (`\label{cor:normaltrace_closure}`, lines 937–961)**. -/
theorem normalTraceW1Infty_closure_eq_integral_sdiff (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (U : Set (Euc (Fin n))) {u : TauCeti.W1p volume Ω ⊤}
    (hsu : tsupport (w1pTopRep Ω u) ⊆ Ω) :
    normalTraceW1Infty Ω F (closure U) u =
      (anzellottiPairing Ω F u) ((Ω : Set (Euc (Fin n))) \ closure U) +
        ∫ᵛ x in (Ω : Set (Euc (Fin n))) \ closure U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F] :=
  normalTraceW1Infty_eq_integral_sdiff_of_tsupport_subset Ω hF isClosed_closure.measurableSet hsu
/-- **Jump formula across $\partial U$** (Remark 2.12, Eq. 2.28 `\label{eq:trace_jump}`). -/
theorem normalTraceW1Infty_sub_closure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F U u - normalTraceW1Infty Ω F (closure U) u =
      (anzellottiPairing Ω F u) (frontier U) +
        ∫ᵛ x in frontier U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F] := by
  have hfr_eq : closure U \ U = frontier U := by rw [frontier, hU.interior_eq]
  have h_anz : (anzellottiPairing Ω F u) U + (anzellottiPairing Ω F u) (frontier U) =
      (anzellottiPairing Ω F u) (closure U) := hfr_eq ▸ signedMeasure_apply_sdiff_add
    isClosed_closure.measurableSet hU.measurableSet subset_closure
  have h_div : (∫ᵛ x in U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F]) +
      (∫ᵛ x in frontier U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F]) =
      ∫ᵛ x in closure U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F] := by
    have hint := integrable_w1pTopRep (divMeasure Ω F) Ω u
    rw [← signedSmul_apply hint, ← signedSmul_apply hint, ← signedSmul_apply hint, ← hfr_eq]
    exact signedMeasure_apply_sdiff_add isClosed_closure.measurableSet hU.measurableSet
      subset_closure
  rw [normalTraceW1Infty_eq_neg_integral_sub, normalTraceW1Infty_eq_neg_integral_sub]
  linarith [h_anz, h_div]
/-- **Continuity of interior and exterior normal traces across $\partial U$** (Remark 2.12). -/
theorem normalTraceW1Infty_eq_closure_of_variation_frontier_eq_zero (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hF_fr : F.variation (frontier U) = 0) (hdiv_fr : (divMeasure Ω F).variation (frontier U) = 0)
    (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F U u = normalTraceW1Infty Ω F (closure U) u := by
  have hanz0 : (anzellottiPairing Ω F u) (frontier U) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <| nonpos_iff_eq_zero.mp <|
      ((variation_anzellottiPairing_le Ω hF u) (frontier U)).trans_eq (by simp [hF_fr])
  have hdiv0 : ∫ᵛ x in frontier U, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F] = 0 := by
    rw [← signedSmul_apply (integrable_w1pTopRep _ Ω u)]
    exact signedMeasure_apply_eq_zero_of_variation_eq_zero <| nonpos_iff_eq_zero.mp <|
      ((variation_signedSmul_le_smul _ (ae_of_all _ (abs_w1pTopRep_le Ω u)))
        (frontier U)).trans_eq (by simp [hdiv_fr])
  linarith [normalTraceW1Infty_sub_closure Ω F hU u, hanz0, hdiv0]
private lemma pairwise_disjoint_frontier_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U) :
    Pairwise (Disjoint on fun ε : {r : ℝ // 0 < r} ↦ frontier (parallelSet U ε.1)) := by
  have hlt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      Disjoint (frontier (parallelSet U a)) (frontier (parallelSet U b)) := by
    rw [disjoint_left]; intro x hxa hxb; have hb : 0 < b := ha.trans hab
    have hsub : parallelSet U b ⊆ {y | ENNReal.ofReal b ≤ Metric.infEDist y (frontier U)} := by
      rw [parallelSet_of_pos U hb]; exact fun _ hy ↦ hy.2.le
    have hdist : ENNReal.ofReal b ≤ Metric.infEDist x (frontier U) :=
      closure_minimal hsub (isClosed_Ici.preimage Metric.continuous_infEDist) hxb.1
    have hx_mem : x ∈ parallelSet U a := (parallelSet_of_pos U ha).symm ▸
      ⟨closure_parallelSet_subset hU hb hxb.1,
        ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hab).trans_le hdist⟩
    exact hxa.2 ((isOpen_parallelSet hU a).interior_eq.symm ▸ hx_mem)
  exact fun a b hab ↦
    (lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hab)).elim (hlt a.2) fun h ↦ (hlt b.2 h).symm
/-- For open $U$ and finite $\mu$, $\mu(\partial U^\varepsilon) = 0$ outside a countable set. -/
theorem countable_measure_frontier_parallelSet_ne_zero (μ : Measure (Euc (Fin n)))
    [IsFiniteMeasure μ] {U : Set (Euc (Fin n))} (hU : IsOpen U) :
    {ε : ℝ | 0 < ε ∧ μ (frontier (parallelSet U ε)) ≠ 0}.Countable := by
  have hS : {ε : {r : ℝ // 0 < r} | 0 < μ (frontier (parallelSet U ε.1))}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_frontier.measurableSet)
      (pairwise_disjoint_frontier_parallelSet hU)
  refine Set.Countable.mono ?_ (hS.image Subtype.val)
  rintro ε ⟨hε, hne⟩; exact ⟨⟨ε, hε⟩, pos_iff_ne_zero.mpr hne, rfl⟩
/-- **Remark 2.12 (parallel-set continuity for all but countably many radii, line 975)**. -/
theorem countable_normalTraceW1Infty_parallelSet_ne_closure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U) :
    {ε : ℝ | 0 < ε ∧ normalTraceW1Infty Ω F (parallelSet U ε) ≠
      normalTraceW1Infty Ω F (closure (parallelSet U ε))}.Countable := by
  refine Set.Countable.mono ?_ (countable_measure_frontier_parallelSet_ne_zero
    (F.variation + (divMeasure Ω F).variation) hU)
  rintro ε ⟨hε, hne⟩; refine ⟨hε, fun hμ0 ↦ hne ?_⟩; rw [add_apply, add_eq_zero] at hμ0; funext u
  exact normalTraceW1Infty_eq_closure_of_variation_frontier_eq_zero Ω hF
    (isOpen_parallelSet hU ε) hμ0.1 hμ0.2 u
private lemma variation_withDensityᵥ_eq_zero_of_volume_eq_zero {Ω S : Set (Euc (Fin n))}
    (f : Euc (Fin n) → Euc (Fin n)) (hS : volume S = 0) :
    ((volume.restrict Ω).withDensityᵥ f).variation S = 0 :=
  nonpos_iff_eq_zero.mp <| ((Measure.variation_withDensityᵥ_le (volume.restrict Ω) f) S).trans_eq <|
    withDensity_absolutelyContinuous (volume.restrict Ω) (fun x ↦ ‖f x‖ₑ)
      (Measure.restrict_le_self.absolutelyContinuous hS)
/-- **Remark 2.12 ($\mathcal{DM}^p(\Omega)$ specialization, lines 978–980)**. -/
theorem normalTraceW1Infty_lpDivMeasure_eq_closure (Ω : Opens (Euc (Fin n))) {p : ℝ≥0∞}
    {f : Euc (Fin n) → Euc (Fin n)} (hf : IsLpDivMeasure Ω p f) (hint : IntegrableOn f Ω volume)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hdiv_ac : (lpDivMeasure Ω p f).variation ≪ volume)
    (hvol : volume (frontier U) = 0) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω ((volume.restrict Ω).withDensityᵥ f) U u =
      normalTraceW1Infty Ω ((volume.restrict Ω).withDensityᵥ f) (closure U) u := by
  have hF :=
    ((isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ Ω.isOpen.measurableSet hint).mp hf).2.2
  exact normalTraceW1Infty_eq_closure_of_variation_frontier_eq_zero Ω hF hU
    (variation_withDensityᵥ_eq_zero_of_volume_eq_zero f hvol)
    (lpDivMeasure_eq_divMeasure_withDensityᵥ Ω.isOpen hf hint ▸ hdiv_ac hvol) u
end ExteriorNormalTraceAndJump

/-! ### 3. Order-1 distributional normal trace and boundary support (Lemma 2.14) -/

section OrderOneNormalTraceAndSupport
variable {n : ℕ}
private lemma norm_innerSL_le_one_loc :
    ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ by simpa using abs_real_inner_le_norm u w
/-- **Order-1 estimate for `normalTraceC1`** (Lemma 2.14, Eq. 2.29, lines 1029–1035). -/
theorem abs_normalTraceC1_le {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (E : Set (Euc (Fin n))) {φ : Euc (Fin n) → ℝ} {M₀ M₁ : ℝ}
    (hM₀0 : 0 ≤ M₀) (hM₁0 : 0 ≤ M₁) (hM₀ : ∀ x ∈ Ω, |φ x| ≤ M₀)
    (hM₁ : ∀ x ∈ Ω, ‖gradient φ x‖ ≤ M₁) :
    |normalTraceC1 Ω F E φ| ≤
      M₀ * ((divMeasure Ω F).variation Ω).toReal + M₁ * (F.variation Ω).toReal := by
  have huniv (ν : Measure (Euc (Fin n))) (hν : ν Ωᶜ = 0) : ν univ = ν Ω := by
    rw [← union_compl_self Ω, measure_union disjoint_compl_right hΩ.compl, hν, add_zero]
  have hb_F : ∀ᵐ x ∂F.variation, ‖E.indicator (gradient φ) x‖ ≤ M₁ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp hF.isConcentratedOn)] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]; exact hM₁ x (not_not.mp hx)
    · rw [indicator_of_notMem hxE, norm_zero]; exact hM₁0
  have hbd : ∀ᵐ x ∂(divMeasure Ω F).variation, ‖E.indicator φ x‖ ≤ M₀ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure Ω F))] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, Real.norm_eq_abs]; exact hM₀ x (not_not.mp hx)
    · rw [indicator_of_notMem hxE, norm_zero]; exact hM₀0
  have h1 : |∫ᵛ x, E.indicator (gradient φ) x ∂[innerSL ℝ; F]| ≤ M₁ * (F.variation Ω).toReal := by
    rw [← Real.norm_eq_abs]; refine (VectorMeasure.norm_integral_le_of_norm_le_const hb_F).trans ?_
    rw [Measure.real_def, huniv _ (isConcentratedOn_iff.mp hF.isConcentratedOn)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM₁0 norm_innerSL_le_one_loc)
      ENNReal.toReal_nonneg
  have h2 : |∫ᵛ x, E.indicator φ x ∂[mulRR; divMeasure Ω F]| ≤
      M₀ * ((divMeasure Ω F).variation Ω).toReal := by
    rw [← Real.norm_eq_abs]; refine (VectorMeasure.norm_integral_le_of_norm_le_const hbd).trans ?_
    rw [Measure.real_def, huniv _ (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure Ω F))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM₀0 (by simp)) ENNReal.toReal_nonneg
  rw [normalTraceC1_def, sub_eq_add_neg, ← neg_add, abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))
private noncomputable def bcfVectorIntegralCLM {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (μ : VectorMeasure (Euc (Fin n)) E₂)
    [IsFiniteMeasure μ.variation] : (Euc (Fin n) →ᵇ E₁) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ᵛ x, f x ∂[B; μ]
      map_add' := fun f₁ f₂ ↦ VectorMeasure.integral_fun_add
        (Integrable.of_bound f₁.continuous.aestronglyMeasurable ‖f₁‖
          (ae_of_all _ fun x ↦ f₁.norm_coe_le_norm x))
        (Integrable.of_bound f₂.continuous.aestronglyMeasurable ‖f₂‖
          (ae_of_all _ fun x ↦ f₂.norm_coe_le_norm x))
      map_smul' := fun c f ↦ by
        simpa [RingHom.id_apply] using
          VectorMeasure.integral_fun_smul μ B c (f : Euc (Fin n) → E₁) }
    (‖B‖ * μ.variation.real univ) fun f ↦ (VectorMeasure.norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)).trans_eq (by ring)
private noncomputable def gradOrderOneCLM (Ω : Opens (Euc (Fin n))) :
    𝓓^{1}(Ω, ℝ) →L[ℝ] 𝓓^{0}(Ω, Euc (Fin n)) :=
  (TestFunction.postcompCLM
    (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.toContinuousLinearMap).comp
    (TestFunction.fderivCLM ℝ 1 0)
private noncomputable def normalTraceOrderOneCLM (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) : 𝓓^{1}(Ω, ℝ) →L[ℝ] ℝ :=
  -((bcfVectorIntegralCLM (innerSL ℝ) (F.restrict E)).comp
      ((TestFunction.toBoundedContinuousFunctionCLM ℝ).comp (gradOrderOneCLM Ω))) -
    (bcfVectorIntegralCLM mulRR ((divMeasure Ω F).restrict E)).comp
      (TestFunction.toBoundedContinuousFunctionCLM ℝ)
/-- **Order-1 distributional normal trace** in $\mathcal{D}'^{1}(\Omega)$ (Lemma 2.14). -/
noncomputable def normalTraceDistOrderOne (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) : 𝓓'^{1}(Ω, ℝ) where
  toFun := normalTraceOrderOneCLM Ω F E
  map_add' := (normalTraceOrderOneCLM Ω F E).map_add
  map_smul' := (normalTraceOrderOneCLM Ω F E).map_smul
  cont := (normalTraceOrderOneCLM Ω F E).continuous
theorem normalTraceDistOrderOne_apply_restrict (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (φ : 𝓓^{1}(Ω, ℝ)) :
    normalTraceDistOrderOne Ω F E φ =
      -∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F.restrict E] -
        ∫ᵛ x, (φ : Euc (Fin n) → ℝ) x ∂[mulRR; (divMeasure Ω F).restrict E] := by
  change normalTraceOrderOneCLM Ω F E φ = _
  simp only [normalTraceOrderOneCLM, sub_apply, neg_apply]; rfl
@[simp] theorem normalTraceDistOrderOne_apply (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (φ : 𝓓^{1}(Ω, ℝ)) :
    normalTraceDistOrderOne Ω F E φ = normalTraceC1 Ω F E φ := by
  rw [normalTraceDistOrderOne_apply_restrict, normalTraceC1_eq_restrict _ _ hE]
/-- Restricting `normalTraceDistOrderOne` to $\mathcal{D}(\Omega)$ recovers `normalTraceDist`. -/
theorem normalTraceDist_eq_comp_normalTraceDistOrderOne (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) :
    normalTraceDist Ω F E =
      (TestFunction.monoCLM ℝ).precompCompactConvergenceCLM ℝ (normalTraceDistOrderOne Ω F E) := by
  ext φ; have hmono : ((TestFunction.monoCLM ℝ φ : 𝓓^{1}(Ω, ℝ)) : Euc (Fin n) → ℝ) = φ := by simp
  rw [normalTraceDist_def]
  change divDist Ω (F.restrict E) φ - signedMeasureDist Ω ((divMeasure Ω F).restrict E) φ =
    normalTraceDistOrderOne Ω F E (TestFunction.monoCLM ℝ φ)
  rw [divDist_apply, signedMeasureDist_apply, normalTraceDistOrderOne_apply_restrict, hmono]
private lemma normalTraceW1Infty_eq_of_eqOn_open (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {E O : Set (Euc (Fin n))} (hO : IsOpen O)
    (hEO : E ⊆ O) (hOΩ : O ⊆ Ω) {u₁ u₂ : TauCeti.W1p volume Ω ⊤}
    (heq : EqOn (w1pTopRep Ω u₁) (w1pTopRep Ω u₂) O) :
    normalTraceW1Infty Ω F E u₁ = normalTraceW1Infty Ω F E u₂ := by
  have hw0 : EqOn (w1pTopRep Ω (u₁ - u₂)) (fun _ ↦ 0) O := fun x hx ↦ by
    simp [w1pTopRep_sub, heq hx]
  have hanz0 : (anzellottiPairing Ω F (u₁ - u₂)) E = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <| measure_mono_null hEO <|
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF hO hOΩ hw0
  have hdiv0 : ∫ᵛ x in E, w1pTopRep Ω (u₁ - u₂) x ∂[mulRR; divMeasure Ω F] = 0 :=
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hxE ↦ hw0 (hEO hxE)
  have h0 : normalTraceW1Infty Ω F E (u₁ - u₂) = 0 := by
    rw [normalTraceW1Infty_eq_neg_integral_sub, hanz0, hdiv0]; ring
  linarith [normalTraceW1Infty_sub Ω hF E u₁ u₂, h0]
private noncomputable def mulContDiffCutoff (Ω : Opens (Euc (Fin n))) {χ : Euc (Fin n) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ) (u : TauCeti.W1p volume Ω ⊤) :
    TauCeti.W1p volume Ω ⊤ :=
  w1pTopMul Ω (w1pTopOfBoundedLipschitz Ω
    (isBoundedLipschitzOn_of_contDiff_hasCompactSupport Ω hχ hcχ)) u
private lemma w1pTopRep_mulContDiffCutoff (Ω : Opens (Euc (Fin n))) {χ : Euc (Fin n) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Ω)
    (u : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (mulContDiffCutoff Ω hχ hcχ u) = χ * w1pTopRep Ω u := by
  rw [mulContDiffCutoff, w1pTopRep_w1pTopMul, w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator]
  ext x; by_cases hx : x ∈ Ω
  · simp [hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]
/-- **Vanishing of `normalTraceW1Infty` away from $\partial E$** (Lemma 2.14 & Theorem 2.15). -/
theorem normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω) {u : TauCeti.W1p volume Ω ⊤}
    (hdisj : Disjoint (tsupport (w1pTopRep Ω u)) (frontier E)) :
    normalTraceW1Infty Ω F E u = 0 := by
  let S : Set (Euc (Fin n)) := tsupport (w1pTopRep Ω u)
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨interior E, isOpen_interior⟩)
    (n := ⊤) (hEΩ.isCompact_closure.inter_right (isClosed_tsupport (w1pTopRep Ω u)))
    fun _ ⟨hxcl, hxS⟩ ↦ by by_contra hxint; exact disjoint_left.mp hdisj hxS ⟨hxcl, hxint⟩
  have hKW : closure E ∩ S ⊆ interior {x | (χ : Euc (Fin n) → ℝ) x = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr hχ1
  have hχE : tsupport (χ : Euc (Fin n) → ℝ) ⊆ E := χ.tsupport_subset.trans interior_subset
  let v := mulContDiffCutoff Ω (χ.contDiff.of_le (by simp)) χ.hasCompactSupport u
  have hv_rep := w1pTopRep_mulContDiffCutoff Ω (χ.contDiff.of_le (by simp)) χ.hasCompactSupport
    (hχE.trans hEΩ.subset) u
  have hu_eq_v : normalTraceW1Infty Ω F E u = normalTraceW1Infty Ω F E v :=
    normalTraceW1Infty_eq_of_eqOn_open Ω hF
      ((isOpen_interior.union (isClosed_tsupport _).isOpen_compl).inter Ω.isOpen)
      (fun x hxE ↦ ⟨(em (x ∈ S)).elim (fun hxS ↦ Or.inl (hKW ⟨subset_closure hxE, hxS⟩)) Or.inr,
        hEΩ.subset hxE⟩) inter_subset_right fun x hxO ↦ by
        rw [hv_rep, Pi.mul_apply]
        rcases hxO.1 with hx1 | hxS
        · have h1 : (χ : Euc (Fin n) → ℝ) x = 1 := interior_subset hx1; simp [h1]
        · simp [image_eq_zero_of_notMem_tsupport hxS]
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω v) F
  have hG : IsExtendedDivMeasure Ω G := isExtendedDivMeasure_w1pTop_smul Ω hF v
  have hG_suppE : Measure.support G.variation ⊆ E :=
    (support_variation_smulVectorMeasure_subset_tsupport (w1pTopRep Ω v) F).trans
      (hv_rep ▸ tsupport_mul_subset_left.trans hχE)
  have hdivΩ : (divMeasure Ω G) Ω = 0 :=
    divMeasure_apply_self_eq_zero Ω.isOpen hG (hG_suppE.trans hEΩ.subset)
  have hdiv_diff : (divMeasure Ω G) ((Ω : Set _) \ E) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <| measure_mono_null
      (show (Ω : Set _) \ E ⊆ (Measure.support G.variation)ᶜ from fun _ hx hm ↦ hx.2 (hG_suppE hm))
      (variation_divMeasure_compl_support_eq_zero Ω.isOpen hG)
  have hsum := signedMeasure_apply_sdiff_add (σ := divMeasure Ω G) Ω.isOpen.measurableSet hE
    hEΩ.subset
  rw [hu_eq_v, normalTraceW1Infty_def]; linarith [hsum, hdivΩ, hdiv_diff]
/-- Vanishing of `normalTraceC1` when $\mathrm{tsupport}\,\phi$ is disjoint from $\partial E$. -/
theorem normalTraceC1_eq_zero_of_disjoint_tsupport_frontier (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω) {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω)
    (hdisj : Disjoint (tsupport φ) (frontier E)) : normalTraceC1 Ω F E φ = 0 := by
  rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF hE hφ hcφ hsupp]
  refine normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ ?_
  have hind : (Ω : Set _).indicator φ = φ := by
    ext x; by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx φ
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]
  rwa [w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator, hind]
/-- **Lemma 2.14 (`\label{soporte}`, order-1 support)**. -/
theorem dsupport_normalTraceDistOrderOne_subset_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω) :
    Distribution.dsupport (normalTraceDistOrderOne Ω F E) ⊆ frontier E := fun x hx ↦
  (Distribution.mem_dsupport_iff x).mp hx (frontier E)
    (fun φ hφ_sub ↦ (normalTraceDistOrderOne_apply Ω F hE φ).trans <|
      normalTraceC1_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ φ.contDiff
        φ.hasCompactSupport φ.tsupport_subset (subset_compl_iff_disjoint_right.mp hφ_sub))
    isClosed_frontier
/-- **Lemma 2.14 (`\label{soporte}`, $\mathcal{D}'(\Omega)$ support)**. -/
theorem dsupport_normalTraceDist_subset_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω) :
    Distribution.dsupport (normalTraceDist Ω F E) ⊆ frontier E := fun x hx ↦
  (Distribution.mem_dsupport_iff x).mp hx (frontier E)
    (fun φ hφ_sub ↦ (normalTraceDist_apply Ω F hE φ).trans <|
      normalTraceC1_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport φ.tsupport_subset (subset_compl_iff_disjoint_right.mp hφ_sub))
    isClosed_frontier
end OrderOneNormalTraceAndSupport

/-! ### 4. Vanishing of normal traces when $u|_{\partial E} = 0$ (Theorem 2.15 & Remark 2.16) -/

section NormalTraceFrontierVanishing
variable {n : ℕ}

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith
private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith

private noncomputable def frontierCutoff (E : Set (Euc (Fin n))) (δ : ℝ) (x : Euc (Fin n)) : ℝ :=
  min 1 (max 0 ((frontierDist E x - δ) / δ))
private lemma frontierCutoff_mem_Icc (E : Set (Euc (Fin n))) (δ : ℝ) (x : Euc (Fin n)) :
    frontierCutoff E δ x ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
private lemma frontierCutoff_of_le {E : Set (Euc (Fin n))} {δ : ℝ} (hδ : 0 < δ)
    {x : Euc (Fin n)} (hx : frontierDist E x ≤ δ) : frontierCutoff E δ x = 0 := by
  simp [frontierCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le)]
private lemma frontierCutoff_of_two_mul_le {E : Set (Euc (Fin n))} {δ : ℝ} (hδ : 0 < δ)
    {x : Euc (Fin n)} (hx : 2 * δ ≤ frontierDist E x) : frontierCutoff E δ x = 1 := by
  have hge : 1 ≤ (frontierDist E x - δ) / δ := (one_le_div hδ).mpr (by linarith)
  simp [frontierCutoff, max_eq_right (zero_le_one.trans hge), min_eq_left hge]
private lemma lipschitzWith_frontierCutoff (E : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (frontierCutoff E δ) := by
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_; rw [Real.dist_eq]
  refine ((abs_min_sub_min_le _ _ _).trans (abs_max_sub_max_le _ _ _)).trans ?_
  rw [show (frontierDist E x - δ) / δ - (frontierDist E y - δ) / δ =
      δ⁻¹ * (frontierDist E x - frontierDist E y) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hδ), ← Real.dist_eq]
  have hd := (lipschitzWith_frontierDist E).dist_le_mul x y; rw [NNReal.coe_one, one_mul] at hd
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hδ.le)
private lemma isBoundedLipschitzOn_frontierCutoff (S E : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    IsBoundedLipschitzOn S (frontierCutoff E δ) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨1, fun x _ ↦ by
    rw [abs_of_nonneg (frontierCutoff_mem_Icc E δ x).1]; exact (frontierCutoff_mem_Icc E δ x).2⟩,
    ⟨Real.toNNReal δ⁻¹, (lipschitzWith_frontierCutoff E hδ).lipschitzOnWith⟩⟩
private lemma setIntegral_mulRR_congr_eqOn {σ : SignM n} {E : Set (Euc (Fin n))}
    (hE : MeasurableSet E) {f g : Euc (Fin n) → ℝ} (hfg : EqOn f g E) :
    ∫ᵛ x in E, f x ∂[mulRR; σ] = ∫ᵛ x in E, g x ∂[mulRR; σ] := by
  rw [← VectorMeasure.integral_indicator hE, ← VectorMeasure.integral_indicator hE]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ E <;> simp [hx, hfg.eq_of_mem])
private lemma abs_setIntegral_le_of_variation_compl_eq_zero (σ : SignM n)
    {E A : Set (Euc (Fin n))} (hA : MeasurableSet A) (hA0 : σ.variation Aᶜ = 0)
    {f : Euc (Fin n) → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x ∈ A, |f x| ≤ C) :
    |∫ᵛ x in E, f x ∂[mulRR; σ]| ≤ C * (σ.variation A).toReal := by
  have huniv : σ.variation univ = σ.variation A := by
    rw [← union_compl_self A, measure_union disjoint_compl_right hA.compl, hA0, add_zero]
  have hae : ∀ᵐ x ∂(σ.restrict E).variation, ‖f x‖ ≤ C := by
    have h0 : (σ.restrict E).variation Aᶜ = 0 := nonpos_iff_eq_zero.mp <|
      (((VectorMeasure.variation_restrict_le (μ := σ) (s := E)) Aᶜ).trans
        (Measure.restrict_le_self Aᶜ)).trans_eq hA0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    rw [Real.norm_eq_abs]; exact hC x (not_not.mp hx)
  rw [← Real.norm_eq_abs]; refine (VectorMeasure.norm_integral_le_of_norm_le_const hae).trans ?_
  have hvar_le : (σ.restrict E).variation.real univ ≤ (σ.variation A).toReal := by
    rw [Measure.real_def, ← huniv]; exact ENNReal.toReal_mono (measure_ne_top _ _)
      (((VectorMeasure.variation_restrict_le (μ := σ) (s := E)) univ).trans
        (Measure.restrict_le_self univ))
  exact mul_le_mul (mul_le_of_le_one_right hC0 (by simp)) hvar_le measureReal_nonneg hC0

/-- Key limit identity Eq. (2.40) (`\label{eq:delta_limit_zerotrace}`, lines 1079–1141). -/
private lemma integral_divMeasure_add_anzellottiPairing_sdiff_frontier_eq_zero
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure Ω F)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (hEΩ : IsCompactlyContained E Ω)
    {u : TauCeti.W1p volume Ω ⊤} (hu0 : ∀ x ∈ frontier E, w1pTopRep Ω u x = 0) :
    (∫ᵛ x in E, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F]) +
      (anzellottiPairing Ω F u) (E \ frontier E) = 0 := by
  rcases (frontier E).eq_empty_or_nonempty with hfr_emp | hfr
  · have htr0 := normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ (u := u)
      (by simp [hfr_emp])
    rw [hfr_emp, Set.sdiff_empty]; rw [normalTraceW1Infty_eq_neg_integral_sub] at htr0
    linarith [htr0]
  have hfr_cpt : IsCompact (frontier E) :=
    hEΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := hfr_cpt.exists_cthickening_subset_open Ω.isOpen
    (frontier_subset_closure.trans hEΩ.closure_subset)
  let δ₀ : ℝ := r₀ / 3; have hδ₀ : 0 < δ₀ := by positivity
  have h_lip_near {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ δ₀) {x : Euc (Fin n)}
      (hx : frontierDist E x ≤ 2 * δ) : |w1pTopRep Ω u x| ≤ 2 * δ * ‖TauCeti.W1p.gradient u‖ := by
    obtain ⟨y, hy_fr, hdist_eq⟩ := hfr_cpt.exists_infDist_eq_dist hfr x
    rw [← frontierDist_def] at hdist_eq
    have hball_sub : ball y (3 * δ) ⊆ Ω := fun z hz ↦
      hr₀Ω (mem_cthickening_of_dist_le z y r₀ (frontier E) hy_fr
        ((mem_ball.mp hz).le.trans (by dsimp [δ₀] at hδ_le; linarith)))
    have hd := (lipschitzOnWith_w1pTopRep_of_convex Ω u (convex_ball y (3 * δ))
      hball_sub).dist_le_mul x (mem_ball.mpr (by linarith [hdist_eq ▸ hx])) y
        (mem_ball_self (by positivity))
    rw [hu0 y hy_fr, Real.dist_eq, sub_zero, coe_nnNorm] at hd
    exact hd.trans (by nlinarith [norm_nonneg (TauCeti.W1p.gradient u)])
  let A : ℝ → Set (Euc (Fin n)) := fun δ ↦ {x | δ ≤ frontierDist E x ∧ frontierDist E x ≤ 2 * δ}
  have hA_meas (δ : ℝ) : MeasurableSet (A δ) :=
    (isClosed_le continuous_const (continuous_frontierDist E)).measurableSet.inter
      (isClosed_le (continuous_frontierDist E) continuous_const).measurableSet
  have h_step {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ δ₀) :
      |(∫ᵛ x in E, (frontierCutoff E δ x * w1pTopRep Ω u x) ∂[mulRR; divMeasure Ω F]) +
        (∫ᵛ x in E, frontierCutoff E δ x ∂[mulRR; anzellottiPairing Ω F u])| ≤
          2 * ‖TauCeti.W1p.gradient u‖ * (F.variation (A δ)).toReal := by
    let hd_bl := isBoundedLipschitzOn_frontierCutoff Ω E hδ
    let uδ : TauCeti.W1p volume Ω ⊤ := w1pTopOfBoundedLipschitz Ω hd_bl
    have hdisj : Disjoint (tsupport (w1pTopRep Ω (w1pTopMul Ω uδ u))) (frontier E) := by
      rw [disjoint_right]; intro x hx_fr hx_ts; refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx_ts
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
      rw [w1pTopRep_w1pTopMul, w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator, Pi.mul_apply]
      have h0 := frontierCutoff_of_le hδ <| (frontierDist_def E z).trans_le <|
        (Metric.infDist_le_dist_of_mem hx_fr).trans (mem_ball.mp hz).le
      by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, h0]
    have htr0 := normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ hdisj
    rw [normalTraceW1Infty_eq_neg_integral_sub, anzellottiPairing_w1pTopMul Ω hF, add_apply,
      signedSmul_apply (integrable_w1pTopRep _ Ω uδ),
      signedSmul_apply (integrable_w1pTopRep _ Ω u)] at htr0
    have hind_d : EqOn (w1pTopRep Ω uδ) (frontierCutoff E δ) E := fun _ hxE ↦
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl (hEΩ.subset hxE)
    have h_div_eq := setIntegral_mulRR_congr_eqOn (σ := divMeasure Ω F) hE
      (f := w1pTopRep Ω (w1pTopMul Ω uδ u))
      (g := fun x ↦ frontierCutoff E δ x * w1pTopRep Ω u x) fun x hxE ↦ by
        rw [w1pTopRep_w1pTopMul, Pi.mul_apply, hind_d hxE]
    have h_anz_eq := setIntegral_mulRR_congr_eqOn (σ := anzellottiPairing Ω F u) hE hind_d
    rw [show (∫ᵛ x in E, (frontierCutoff E δ x * w1pTopRep Ω u x) ∂[mulRR; divMeasure Ω F]) +
        (∫ᵛ x in E, frontierCutoff E δ x ∂[mulRR; anzellottiPairing Ω F u]) =
        -∫ᵛ x in E, w1pTopRep Ω u x ∂[mulRR; anzellottiPairing Ω F uδ] by
      linarith [htr0, h_div_eq, h_anz_eq], abs_neg]
    have hV₁_var : (anzellottiPairing Ω F uδ).variation
        ((Ω : Set _) ∩ {x | frontierDist E x < δ}) = 0 :=
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF
        (Ω.isOpen.inter (isOpen_lt (continuous_frontierDist E) continuous_const)) inter_subset_left
        fun _ hx ↦ (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl hx.1).trans
          (frontierCutoff_of_le hδ hx.2.le)
    have hV₂_var : (anzellottiPairing Ω F uδ).variation
        ((Ω : Set _) ∩ {x | 2 * δ < frontierDist E x}) = 0 :=
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF
        (Ω.isOpen.inter (isOpen_lt continuous_const (continuous_frontierDist E))) inter_subset_left
        fun _ hx ↦ (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl hx.1).trans
          (frontierCutoff_of_two_mul_le hδ hx.2.le)
    have hA_compl : (anzellottiPairing Ω F uδ).variation (A δ)ᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (measure_union_null hV₁_var hV₂_var)
          (isConcentratedOn_iff.mp (isConcentratedOn_anzellottiPairing Ω F uδ)))
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl (if h1 : frontierDist E x < δ then Or.inl ⟨hxΩ, h1⟩
          else Or.inr ⟨hxΩ, lt_of_not_ge fun h2 ↦ hx ⟨not_lt.mp h1, h2⟩⟩)
      · exact Or.inr hxΩ
    have hgrad_le : ‖TauCeti.W1p.gradient uδ‖ ≤ δ⁻¹ :=
      (norm_gradient_w1pTopOfBoundedLipschitz_le Ω hd_bl
        (lipschitzWith_frontierCutoff E hδ).lipschitzOnWith).trans_eq
        (Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le))
    have hvar_le : ((anzellottiPairing Ω F uδ).variation (A δ)).toReal ≤
        δ⁻¹ * (F.variation (A δ)).toReal := by
      have h1 : (anzellottiPairing Ω F uδ).variation (A δ) ≤
          ENNReal.ofReal δ⁻¹ * F.variation (A δ) := by
        refine ((variation_anzellottiPairing_le Ω hF uδ) (A δ)).trans ?_
        rw [smul_apply, smul_eq_mul]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hgrad_le) _
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top F.variation (A δ))) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le)] at h2
    calc |∫ᵛ x in E, w1pTopRep Ω u x ∂[mulRR; anzellottiPairing Ω F uδ]|
        ≤ (2 * δ * ‖TauCeti.W1p.gradient u‖) *
            ((anzellottiPairing Ω F uδ).variation (A δ)).toReal :=
          abs_setIntegral_le_of_variation_compl_eq_zero _ (hA_meas δ) hA_compl (by positivity)
            fun _ hx ↦ h_lip_near hδ hδ_le hx.2
      _ ≤ (2 * δ * ‖TauCeti.W1p.gradient u‖) * (δ⁻¹ * (F.variation (A δ)).toReal) :=
          mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = 2 * ‖TauCeti.W1p.gradient u‖ * (F.variation (A δ)).toReal := by
          have hδ0 : δ ≠ 0 := hδ.ne'; field_simp [hδ0]
  let δseq : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hδseq_pos (k : ℕ) : 0 < δseq k := div_pos hδ₀ (by positivity)
  have hδseq_le (k : ℕ) : δseq k ≤ δ₀ :=
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδseq_tend : Tendsto δseq atTop (𝓝 0) := by
    simpa [δseq, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ₀
  have hd_tend (x : Euc (Fin n)) : Tendsto (fun k ↦ frontierCutoff E (δseq k) x) atTop
      (𝓝 ((frontier E)ᶜ.indicator (1 : Euc (Fin n) → ℝ) x)) := by
    by_cases hx_fr : x ∈ frontier E
    · rw [indicator_of_notMem (not_not.mpr hx_fr)]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
      have hd0 := (frontierDist_def E x).trans (Metric.infDist_zero_of_mem hx_fr)
      exact frontierCutoff_of_le (hδseq_pos k) (hd0 ▸ (hδseq_pos k).le)
    · rw [indicator_of_mem hx_fr, Pi.one_apply]
      have hd_pos : 0 < frontierDist E x := by
        rw [frontierDist_def, ← isClosed_frontier.notMem_iff_infDist_pos hfr]; exact hx_fr
      have hev : ∀ᶠ k in atTop, 2 * δseq k ≤ frontierDist E x :=
        (hδseq_tend.const_mul 2).eventually (Iic_mem_nhds (by simpa using hd_pos))
      exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦
        (frontierCutoff_of_two_mul_le (hδseq_pos k) hk).symm)
  have ht_div : Tendsto (fun k ↦ ∫ᵛ x in E, (frontierCutoff E (δseq k) x * w1pTopRep Ω u x)
        ∂[mulRR; divMeasure Ω F])
      atTop (𝓝 (∫ᵛ x in E, w1pTopRep Ω u x ∂[mulRR; divMeasure Ω F])) := by
    rw [setIntegral_mulRR_congr_eqOn hE (g := fun x ↦
      (frontier E)ᶜ.indicator (1 : Euc (Fin n) → ℝ) x * w1pTopRep Ω u x) fun x _ ↦ by
        by_cases hxfr : x ∈ frontier E <;> simp [hxfr, hu0]]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖TauCeti.W1p.value u‖)
      (fun k ↦ ((lipschitzWith_frontierCutoff E (hδseq_pos k)).continuous.measurable.mul
        (measurable_w1pTopRep Ω u)).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (hd_tend x).mul tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (frontierCutoff_mem_Icc E (δseq k) x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (frontierCutoff_mem_Icc E (δseq k) x).2).trans
      (abs_w1pTopRep_le Ω u x)
  have ht_anz : Tendsto
      (fun k ↦ ∫ᵛ x in E, frontierCutoff E (δseq k) x ∂[mulRR; anzellottiPairing Ω F u])
      atTop (𝓝 ((anzellottiPairing Ω F u) (E \ frontier E))) := by
    have h_rhs : (anzellottiPairing Ω F u) (E \ frontier E) =
        ∫ᵛ x in E, (frontier E)ᶜ.indicator (1 : Euc (Fin n) → ℝ) x
          ∂[mulRR; anzellottiPairing Ω F u] := by
      rw [show (anzellottiPairing Ω F u) (E \ frontier E) =
          ∫ᵛ _ in E \ frontier E, (1 : ℝ) ∂[mulRR; anzellottiPairing Ω F u] by
        rw [VectorMeasure.setIntegral_const, mul_apply', one_mul],
        ← VectorMeasure.integral_indicator (hE.diff isClosed_frontier.measurableSet),
        ← VectorMeasure.integral_indicator hE]
      refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxE : x ∈ E
      · by_cases hxfr : x ∈ frontier E
        · rw [indicator_of_notMem (fun h : x ∈ E \ frontier E ↦ h.2 hxfr), indicator_of_mem hxE,
            indicator_of_notMem (not_not.mpr hxfr)]
        · rw [indicator_of_mem (show x ∈ E \ frontier E from ⟨hxE, hxfr⟩), indicator_of_mem hxE,
            indicator_of_mem hxfr, Pi.one_apply]
      · rw [indicator_of_notMem (fun h : x ∈ E \ frontier E ↦ hxE h.1), indicator_of_notMem hxE]
    rw [h_rhs]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (lipschitzWith_frontierCutoff E (hδseq_pos k)).continuous.aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hd_tend)
    rw [Real.norm_eq_abs, abs_of_nonneg (frontierCutoff_mem_Icc E (δseq k) x).1]
    exact (frontierCutoff_mem_Icc E (δseq k) x).2
  have ht_A : Tendsto (fun k ↦ (F.variation (A (δseq k))).toReal) atTop (𝓝 0) := by
    let B : ℕ → Set (Euc (Fin n)) :=
      fun k ↦ {x | 0 < frontierDist E x ∧ frontierDist E x ≤ 2 * δseq k}
    have hB_meas (k : ℕ) : MeasurableSet (B k) :=
      (isOpen_lt continuous_const (continuous_frontierDist E)).measurableSet.inter
        (isClosed_le (continuous_frontierDist E) continuous_const).measurableSet
    have hB_anti : Antitone B := fun _ _ hk _ hx ↦ ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hδ₀.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)) zero_le_two)⟩
    have hB_inter : ⋂ k : ℕ, B k = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases hpos : 0 < frontierDist E x
      · obtain ⟨k, hk⟩ :=
          ((hδseq_tend.const_mul 2).eventually (Iio_mem_nhds (by simpa using hpos))).exists
        exact ⟨k, fun hBk ↦ (mem_Iio.mp hk).not_ge hBk.2⟩
      · exact ⟨0, fun hB0 ↦ hpos hB0.1⟩
    have htB_enn : Tendsto (fun k ↦ F.variation (B k)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := F.variation)
        (fun k ↦ (hB_meas k).nullMeasurableSet) hB_anti ⟨0, measure_ne_top F.variation (B 0)⟩
      rwa [hB_inter, measure_empty] at h
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun k ↦ ENNReal.toReal_mono (measure_ne_top F.variation (B k))
        (measure_mono fun _ hx ↦ ⟨(hδseq_pos k).trans_le hx.1, hx.2⟩))
      (ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htB_enn)
  have ht_rhs0 : Tendsto (fun k ↦ 2 * ‖TauCeti.W1p.gradient u‖ * (F.variation (A (δseq k))).toReal)
      atTop (𝓝 0) := by simpa only [mul_zero] using ht_A.const_mul (2 * ‖TauCeti.W1p.gradient u‖)
  have ht_zero : Tendsto (fun k ↦ (∫ᵛ x in E, (frontierCutoff E (δseq k) x * w1pTopRep Ω u x)
          ∂[mulRR; divMeasure Ω F]) +
        ∫ᵛ x in E, frontierCutoff E (δseq k) x ∂[mulRR; anzellottiPairing Ω F u]) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [sub_zero, Real.norm_eq_abs]; exact h_step (hδseq_pos k) (hδseq_le k)) ht_rhs0
  exact tendsto_nhds_unique (ht_div.add ht_anz) ht_zero
/-- **Theorem 2.15 (`\label{prop:normaltrace_support}`, lines 1061–1156)**. -/
theorem normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω)
    (hE_cond : IsOpen E ∨ IsClosed E ∨ F.variation (frontier E) = 0) {u : TauCeti.W1p volume Ω ⊤}
    (hu0 : ∀ x ∈ frontier E, w1pTopRep Ω u x = 0) : normalTraceW1Infty Ω F E u = 0 := by
  have h_open_case {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω)
      {w : TauCeti.W1p volume Ω ⊤} (hw0 : ∀ x ∈ frontier U, w1pTopRep Ω w x = 0) :
      normalTraceW1Infty Ω F U w = 0 := by
    have hlim := integral_divMeasure_add_anzellottiPairing_sdiff_frontier_eq_zero Ω hF
      hU.measurableSet hUΩ hw0
    have hsdiff : U \ frontier U = U :=
      sdiff_eq_left.mpr (disjoint_left.mpr fun _ hxU hxfr ↦ hxfr.2 (hU.interior_eq.symm ▸ hxU))
    rw [hsdiff] at hlim; rw [normalTraceW1Infty_eq_neg_integral_sub]; linarith [hlim]
  rcases hE_cond with hEo | hEc | hF_fr
  · exact h_open_case hEo hEΩ hu0
  · obtain ⟨r, hr, hrΩ⟩ := hEΩ.isCompact_closure.exists_cthickening_subset_open Ω.isOpen
      hEΩ.closure_subset
    let W := thickening r (closure E); have hW_open : IsOpen W := isOpen_thickening
    have hW_cl : closure W ⊆ cthickening r (closure E) :=
      closure_minimal (thickening_subset_cthickening_of_le le_rfl _) isClosed_cthickening
    have hWΩ : IsCompactlyContained W Ω := isCompactlyContained_iff.mpr
      ⟨hEΩ.isCompact_closure.cthickening.of_isClosed_subset isClosed_closure hW_cl,
        hW_cl.trans hrΩ⟩
    have hEW_sub : closure E ⊆ W := self_subset_thickening hr (closure E)
    obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨W, hW_open⟩) (n := ⊤)
      hEΩ.isCompact_closure hEW_sub
    have hEW : closure E ⊆ interior {x | (χ : Euc (Fin n) → ℝ) x = 1} :=
      subset_interior_iff_mem_nhdsSet.mpr hχ1
    let v := mulContDiffCutoff Ω (χ.contDiff.of_le (by simp)) χ.hasCompactSupport u
    have hv_rep := w1pTopRep_mulContDiffCutoff Ω (χ.contDiff.of_le (by simp)) χ.hasCompactSupport
      (χ.tsupport_subset.trans hWΩ.subset) u
    have hu_eq_v : normalTraceW1Infty Ω F E u = normalTraceW1Infty Ω F E v :=
      normalTraceW1Infty_eq_of_eqOn_open Ω hF (isOpen_interior.inter Ω.isOpen)
        (fun x hxE ↦ ⟨hEW (subset_closure hxE), hEΩ.subset hxE⟩) inter_subset_right fun x hxO ↦ by
          have h1 : (χ : Euc (Fin n) → ℝ) x = 1 := interior_subset hxO.1
          rw [hv_rep, Pi.mul_apply, h1, one_mul]
    have hv_supp_W : tsupport (w1pTopRep Ω v) ⊆ W :=
      hv_rep ▸ tsupport_mul_subset_left.trans χ.tsupport_subset
    have hW_trace : normalTraceW1Infty Ω F W v = 0 :=
      normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hW_open.measurableSet hWΩ
        (disjoint_left.mpr fun _ hxv hxfr ↦ hxfr.2 (hW_open.interior_eq.symm ▸ hv_supp_W hxv))
    let U' : Set (Euc (Fin n)) := W \ E; have hU'_open : IsOpen U' := hW_open.sdiff hEc
    have hU'_trace : normalTraceW1Infty Ω F U' v = 0 :=
      h_open_case hU'_open (hWΩ.mono_left Set.sdiff_subset) fun x hxfr ↦ by
        by_cases hxW : x ∈ W
        · have hxE : x ∈ E := by
            by_contra hxnotE; exact hxfr.2 (hU'_open.interior_eq.symm ▸ ⟨hxW, hxnotE⟩)
          have hx_cl_c : x ∈ closure Eᶜ := closure_mono (fun _ (h : _ ∈ U') ↦ h.2) hxfr.1
          rw [closure_compl] at hx_cl_c
          rw [hv_rep, Pi.mul_apply, hu0 x ⟨subset_closure hxE, hx_cl_c⟩, mul_zero]
        · exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxW (hv_supp_W hm)
    have hsum := signedMeasure_apply_sdiff_add
      (σ := divMeasure Ω (smulVectorMeasure (w1pTopRep Ω v) F))
      hW_open.measurableSet hE (subset_closure.trans hEW_sub)
    rw [hu_eq_v, normalTraceW1Infty_def]
    rw [normalTraceW1Infty_def] at hW_trace hU'_trace; linarith [hsum, hW_trace, hU'_trace]
  · have hlim := integral_divMeasure_add_anzellottiPairing_sdiff_frontier_eq_zero Ω hF hE hEΩ hu0
    have h_inter0 : (anzellottiPairing Ω F u) (E ∩ frontier E) = 0 :=
      signedMeasure_apply_eq_zero_of_variation_eq_zero <| nonpos_iff_eq_zero.mp <|
        ((measure_mono inter_subset_right).trans
          ((variation_anzellottiPairing_le Ω hF u) (frontier E))).trans_eq (by simp [hF_fr])
    have h_anz_eq : (anzellottiPairing Ω F u) E = (anzellottiPairing Ω F u) (E \ frontier E) := by
      have h := signedMeasure_apply_sdiff_add (σ := anzellottiPairing Ω F u) hE
        (hE.inter (isClosed_frontier (s := E)).measurableSet) inter_subset_left
      rw [sdiff_inter_left, h_inter0, zero_add] at h; exact h.symm
    rw [normalTraceW1Infty_eq_neg_integral_sub, h_anz_eq]; linarith [hlim]
/-- **Remark 2.16 ($\mathcal{DM}^p(\Omega)$ boundary-vanishing corollary, lines 1158–1167)**. -/
theorem normalTraceW1Infty_lpDivMeasure_eq_zero_of_eq_zero_on_frontier (Ω : Opens (Euc (Fin n)))
    {p : ℝ≥0∞} {f : Euc (Fin n) → Euc (Fin n)} (hf : IsLpDivMeasure Ω p f)
    (hint : IntegrableOn f Ω volume) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E Ω) (hvol : volume (frontier E) = 0) {u : TauCeti.W1p volume Ω ⊤}
    (hu0 : ∀ x ∈ frontier E, w1pTopRep Ω u x = 0) :
    normalTraceW1Infty Ω ((volume.restrict Ω).withDensityᵥ f) E u = 0 := by
  have hF :=
    ((isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ Ω.isOpen.measurableSet hint).mp hf).2.2
  exact normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier Ω hF hE hEΩ
    (Or.inr (Or.inr (variation_withDensityᵥ_eq_zero_of_volume_eq_zero f hvol))) hu0
end NormalTraceFrontierVanishing

/-! ### 5. Bounded Lipschitz Banach space and dual normal trace (Corollary 2.17) -/

section BoundedLipschitzDual
variable {n : ℕ}
/-- The Banach space $\mathrm{Lip}_{\mathrm{b}}(S)$ of real-valued bounded Lipschitz functions on
$S \subseteq \mathbb{R}^n$, with norm $\sup_{x \in S} |f(x)| + \mathrm{Lip}_S(f)$. -/
structure BoundedLipschitzOn (S : Set (Euc (Fin n))) where
  /-- Underlying function $S \to \mathbb{R}$. -/
  toFun : S → ℝ
  /-- Uniform boundedness on $S$. -/
  bounded' : ∃ M : ℝ, ∀ x : S, |toFun x| ≤ M
  /-- Lipschitz continuity on $S$. -/
  lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun
namespace BoundedLipschitzOn
variable {S : Set (Euc (Fin n))}
instance instFunLike : FunLike (BoundedLipschitzOn S) S ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
@[ext] theorem ext {f g : BoundedLipschitzOn S} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_mk (f : S → ℝ) (hb : ∃ M : ℝ, ∀ x : S, |f x| ≤ M)
    (hl : ∃ K : ℝ≥0, LipschitzWith K f) :
    ((⟨f, hb, hl⟩ : BoundedLipschitzOn S) : S → ℝ) = f := (rfl)
theorem continuous (f : BoundedLipschitzOn S) : Continuous f := f.lipschitz'.choose_spec.continuous
/-- Underlying bounded continuous function in $S \to_b \mathbb{R}$. -/
noncomputable def toBCF (f : BoundedLipschitzOn S) : S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous (Classical.choose f.bounded')
    fun x ↦ (Real.norm_eq_abs _).trans_le (Classical.choose_spec f.bounded' x)
@[simp] theorem toBCF_apply (f : BoundedLipschitzOn S) (x : S) : f.toBCF x = f x := (rfl)
theorem abs_le_norm_toBCF (f : BoundedLipschitzOn S) (x : S) : |f x| ≤ ‖f.toBCF‖ :=
  (Real.norm_eq_abs (f.toBCF x)).symm.trans_le (f.toBCF.norm_coe_le_norm x)
/-- Minimal Lipschitz constant $\mathrm{Lip}_S(f)$ on $S$. -/
noncomputable def lipConst (f : BoundedLipschitzOn S) : ℝ≥0 := sInf {K : ℝ≥0 | LipschitzWith K f}
theorem lipConst_def (f : BoundedLipschitzOn S) :
    f.lipConst = sInf {K : ℝ≥0 | LipschitzWith K f} := (rfl)
theorem lipschitzWith_lipConst (f : BoundedLipschitzOn S) : LipschitzWith f.lipConst f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
  · rw [← hd0, mul_zero, dist_le_zero, eq_of_dist_eq_zero hd0.symm]
  · obtain ⟨K₀, hK₀⟩ := f.lipschitz'
    have hle : Real.toNNReal (dist (f x) (f y) / dist x y) ≤ f.lipConst :=
      le_csInf ⟨K₀, hK₀⟩ fun K hK ↦
        Real.toNNReal_le_iff_le_coe.mpr ((div_le_iff₀ hd_pos).mpr (hK.dist_le_mul x y))
    exact (div_le_iff₀ hd_pos).mp ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hle))
@[simp] theorem lipConst_le_iff {f : BoundedLipschitzOn S} {K : ℝ≥0} :
    f.lipConst ≤ K ↔ LipschitzWith K f :=
  ⟨fun h ↦ f.lipschitzWith_lipConst.weaken h, fun h ↦ csInf_le (OrderBot.bddBelow _) h⟩
private lemma lipschitzWith_smul_fun (c : ℝ) (f : BoundedLipschitzOn S) :
    LipschitzWith (‖c‖₊ * f.lipConst) (c • (f : S → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist ((c • (f : S → ℝ)) x) ((c • (f : S → ℝ)) y)
        = |c| * dist (f x) (f y) := by simp [Real.dist_eq, ← mul_sub, abs_mul]
      _ ≤ |c| * (f.lipConst * dist x y) :=
        mul_le_mul_of_nonneg_left (f.lipschitzWith_lipConst.dist_le_mul x y) (abs_nonneg c)
      _ = ↑(‖c‖₊ * f.lipConst) * dist x y := by simp [NNReal.coe_mul, mul_assoc]
instance instZero : Zero (BoundedLipschitzOn S) where
  zero := ⟨0, ⟨0, fun _ ↦ by simp⟩, ⟨0, LipschitzWith.const 0⟩⟩
instance instAdd : Add (BoundedLipschitzOn S) where
  add f g := ⟨f + g, ⟨‖f.toBCF‖ + ‖g.toBCF‖, fun x ↦
      (abs_add_le _ _).trans (add_le_add (f.abs_le_norm_toBCF x) (g.abs_le_norm_toBCF x))⟩,
    ⟨f.lipConst + g.lipConst, f.lipschitzWith_lipConst.add g.lipschitzWith_lipConst⟩⟩
instance instNeg : Neg (BoundedLipschitzOn S) where
  neg f := ⟨-f, ⟨‖f.toBCF‖, fun x ↦ by simpa using f.abs_le_norm_toBCF x⟩,
    ⟨f.lipConst, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using
        f.lipschitzWith_lipConst.dist_le_mul x y⟩⟩
instance instSub : Sub (BoundedLipschitzOn S) where sub f g := f + -g
instance instSMul : SMul ℝ (BoundedLipschitzOn S) where
  smul c f := ⟨c • (f : S → ℝ), ⟨|c| * ‖f.toBCF‖, fun x ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (f.abs_le_norm_toBCF x) (abs_nonneg c)⟩,
    ⟨‖c‖₊ * f.lipConst, by exact lipschitzWith_smul_fun c f⟩⟩
@[simp] theorem coe_zero : ((0 : BoundedLipschitzOn S) : S → ℝ) = 0 := (rfl)
@[simp] theorem coe_add (f g : BoundedLipschitzOn S) : (↑(f + g) : S → ℝ) = f + g := (rfl)
@[simp] theorem coe_neg (f : BoundedLipschitzOn S) : (↑(-f) : S → ℝ) = -f := (rfl)
@[simp] theorem coe_sub (f g : BoundedLipschitzOn S) : (↑(f - g) : S → ℝ) = f - g := (rfl)
@[simp] theorem coe_smul (c : ℝ) (f : BoundedLipschitzOn S) : (↑(c • f) : S → ℝ) = c • f := (rfl)
@[simp] theorem zero_apply (x : S) : (0 : BoundedLipschitzOn S) x = 0 := (rfl)
@[simp] theorem add_apply (f g : BoundedLipschitzOn S) (x : S) : (f + g) x = f x + g x := (rfl)
@[simp] theorem neg_apply (f : BoundedLipschitzOn S) (x : S) : (-f) x = -f x := (rfl)
@[simp] theorem sub_apply (f g : BoundedLipschitzOn S) (x : S) : (f - g) x = f x - g x := (rfl)
@[simp] theorem smul_apply (c : ℝ) (f : BoundedLipschitzOn S) (x : S) : (c • f) x = c * f x := (rfl)
@[simp] theorem toBCF_zero : (0 : BoundedLipschitzOn S).toBCF = 0 := by ext; rfl
@[simp] theorem toBCF_add (f g : BoundedLipschitzOn S) :
    (f + g).toBCF = f.toBCF + g.toBCF := by ext; rfl
@[simp] theorem toBCF_neg (f : BoundedLipschitzOn S) : (-f).toBCF = -f.toBCF := by ext; rfl
@[simp] theorem toBCF_sub (f g : BoundedLipschitzOn S) :
    (f - g).toBCF = f.toBCF - g.toBCF := by ext; rfl
@[simp] theorem toBCF_smul (c : ℝ) (f : BoundedLipschitzOn S) :
    (c • f).toBCF = c • f.toBCF := by ext; rfl
@[simp] theorem lipConst_zero : (0 : BoundedLipschitzOn S).lipConst = 0 :=
  nonpos_iff_eq_zero.mp (lipConst_le_iff.mpr (LipschitzWith.const 0))
theorem lipConst_add_le (f g : BoundedLipschitzOn S) :
    (f + g).lipConst ≤ f.lipConst + g.lipConst :=
  lipConst_le_iff.mpr (f.lipschitzWith_lipConst.add g.lipschitzWith_lipConst)
@[simp] theorem lipConst_neg (f : BoundedLipschitzOn S) : (-f).lipConst = f.lipConst := by
  have hle (h : BoundedLipschitzOn S) : (-h).lipConst ≤ h.lipConst :=
    lipConst_le_iff.mpr <| LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using h.lipschitzWith_lipConst.dist_le_mul x y
  exact le_antisymm (hle f) (by have h := hle (-f); rwa [show - -f = f by ext; simp] at h)
theorem lipConst_smul (c : ℝ) (f : BoundedLipschitzOn S) :
    (c • f).lipConst = ‖c‖₊ * f.lipConst := by
  have hle (a : ℝ) (g : BoundedLipschitzOn S) : (a • g).lipConst ≤ ‖a‖₊ * g.lipConst :=
    lipConst_le_iff.mpr (lipschitzWith_smul_fun a g)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (0 : ℝ) • f = 0 by ext; simp, lipConst_zero, nnNorm_zero, zero_mul]
  · refine le_antisymm (hle c f) ?_
    have hinv : c⁻¹ • (c • f) = f := by ext x; simp [← mul_assoc, inv_mul_cancel₀ hc]
    calc ‖c‖₊ * f.lipConst = ‖c‖₊ * (c⁻¹ • (c • f)).lipConst := by rw [hinv]
      _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • f).lipConst) := mul_le_mul_right (hle c⁻¹ (c • f)) _
      _ = (c • f).lipConst := by
        rw [nnNorm_inv, ← mul_assoc, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]
instance instAddCommGroup : AddCommGroup (BoundedLipschitzOn S) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  sub_eq_add_neg _ _ := rfl
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedLipschitzOn S) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖f.toBCF‖ + (f.lipConst : ℝ)
      map_zero' := by simp
      add_le' := fun f g ↦ by
        rw [toBCF_add]
        exact (add_le_add (norm_add_le _ _) (NNReal.coe_le_coe.mpr (lipConst_add_le f g))).trans_eq
          (by push_cast; ring)
      neg' := fun f ↦ by simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        have hbcf : f.toBCF = 0 := norm_eq_zero.mp <|
          le_antisymm (by linarith [f.lipConst.coe_nonneg]) (norm_nonneg _)
        ext x; exact congrArg (fun g : S →ᵇ ℝ ↦ g x) hbcf }
theorem norm_def (f : BoundedLipschitzOn S) : ‖f‖ = ‖f.toBCF‖ + (f.lipConst : ℝ) := (rfl)
theorem norm_toBCF_le (f : BoundedLipschitzOn S) : ‖f.toBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right f.lipConst.coe_nonneg
theorem coe_lipConst_le (f : BoundedLipschitzOn S) : (f.lipConst : ℝ) ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)
theorem abs_apply_le_norm (f : BoundedLipschitzOn S) (x : S) : |f x| ≤ ‖f‖ :=
  (f.abs_le_norm_toBCF x).trans f.norm_toBCF_le
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedLipschitzOn S) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp
  norm_smul_le a f := by
    rw [norm_def, toBCF_smul, norm_smul, lipConst_smul, NNReal.coe_mul, coe_nnNorm,
      Real.norm_eq_abs, ← mul_add, norm_def]
instance instCompleteSpace : CompleteSpace (BoundedLipschitzOn S) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_bcf : CauchySeq (fun k ↦ (u k).toBCF) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm k hk ↦ (dist_eq_norm _ _).trans_lt <|
      (toBCF_sub (u m) (u k) ▸ norm_toBCF_le (u m - u k)).trans_lt
        ((dist_eq_norm _ _).symm.trans_lt (hN m hm k hk))⟩
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hu_bcf
  have hpt (x : S) : Tendsto (fun k ↦ u k x) atTop (𝓝 (g₀ x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto g₀).comp hg₀
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let K_lim : ℝ≥0 := (u N₀).lipConst + 1
  have hg₀_lip : LipschitzWith K_lim g₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto ((hpt x).dist (hpt y)) ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    have hsub_lip : ((u k - u N₀).lipConst : ℝ) ≤ 1 := (coe_lipConst_le (u k - u N₀)).trans
      ((dist_eq_norm (u k) (u N₀)).symm.trans_le (hN₀ k hk N₀ le_rfl).le)
    have hk_lip : ((u k).lipConst : ℝ) ≤ K_lim := by
      rw [show u k = (u k - u N₀) + u N₀ by ext; simp]
      exact (NNReal.coe_le_coe.mpr (lipConst_add_le _ _)).trans (by dsimp [K_lim]; linarith)
    exact ((u k).lipschitzWith_lipConst.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right hk_lip dist_nonneg)
  let g : BoundedLipschitzOn S := ⟨g₀,
    ⟨‖g₀‖, fun x ↦ (Real.norm_eq_abs _).symm.trans_le (g₀.norm_coe_le_norm x)⟩, ⟨K_lim, hg₀_lip⟩⟩
  have hg_bcf : g.toBCF = g₀ := by ext; rfl
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg₀ (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hb1 : ‖(u k - g).toBCF‖ < ε / 3 := by
    rw [toBCF_sub, hg_bcf, ← dist_eq_norm]; exact hN₁ k ((le_max_left _ _).trans hk)
  have hb2 : ((u k - g).lipConst : ℝ) ≤ ε / 3 := by
    have hlip_ε : LipschitzWith (Real.toNNReal (ε / 3)) (u k - g) := by
      refine LipschitzWith.of_dist_le' fun x y ↦ le_of_tendsto
        ((tendsto_const_nhds.sub (hpt x)).dist (tendsto_const_nhds.sub (hpt y))) ?_
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with m hm
      have hkm : ((u k - u m).lipConst : ℝ) ≤ ε / 3 :=
        (coe_lipConst_le (u k - u m)).trans ((dist_eq_norm (u k) (u m)).symm.trans_le
          (hN₂ k ((le_max_right _ _).trans hk) m ((le_max_right _ _).trans hm)).le)
      exact ((u k - u m).lipschitzWith_lipConst.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right hkm dist_nonneg)
    exact (NNReal.coe_le_coe.mpr (lipConst_le_iff.mpr hlip_ε)).trans
      (by rw [Real.coe_toNNReal _ (by positivity)])
  rw [dist_eq_norm, norm_def]; linarith [hε]
end BoundedLipschitzOn
/-- Restriction of $\phi$ satisfying `IsBoundedLipschitzOn S φ` to `BoundedLipschitzOn S`. -/
def restrictBoundedLipschitz (S : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn S φ) : BoundedLipschitzOn S where
  toFun := S.domRestrict φ
  bounded' := by obtain ⟨M, hM⟩ := (isBoundedLipschitzOn_iff.mp hφ).1; exact ⟨M, fun x ↦ hM x.1 x.2⟩
  lipschitz' := by
    obtain ⟨K, hK⟩ := (isBoundedLipschitzOn_iff.mp hφ).2
    exact ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ hK.dist_le_mul x.1 x.2 y.1 y.2⟩
@[simp] theorem restrictBoundedLipschitz_apply (S : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn S φ) (x : S) : restrictBoundedLipschitz S φ hφ x = φ x := (rfl)
private lemma lipschitzOnWith_zeroExtend {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S) :
    LipschitzOnWith φ₀.lipConst (Function.extend Subtype.val φ₀ 0) S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Subtype.val_injective.extend_apply φ₀ 0 ⟨x, hx⟩,
      Subtype.val_injective.extend_apply φ₀ 0 ⟨y, hy⟩]
    exact φ₀.lipschitzWith_lipConst.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
/-- **McShane bounded Lipschitz extension** of $\phi_0 \in \mathrm{Lip}_{\mathrm{b}}(S)$ to
$\mathbb{R}^n$, preserving both the uniform bound and the Lipschitz constant. -/
noncomputable def extendBoundedLipschitz {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S) :
    Euc (Fin n) → ℝ :=
  let g := (lipschitzOnWith_zeroExtend φ₀).extend_real.choose
  fun x ↦ max (-‖φ₀.toBCF‖) (min ‖φ₀.toBCF‖ (g x))
@[simp] theorem extendBoundedLipschitz_eq_on {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S)
    (x : S) : extendBoundedLipschitz φ₀ x = φ₀ x := by
  have hg := (lipschitzOnWith_zeroExtend φ₀).extend_real.choose_spec.2 x.2
  rw [Subtype.val_injective.extend_apply φ₀ 0 x] at hg
  have hb := abs_le.mp (φ₀.abs_le_norm_toBCF x)
  dsimp [extendBoundedLipschitz]; rw [← hg, min_eq_right hb.2, max_eq_right hb.1]
theorem abs_extendBoundedLipschitz_le {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S)
    (x : Euc (Fin n)) : |extendBoundedLipschitz φ₀ x| ≤ ‖φ₀.toBCF‖ := by
  have hM : 0 ≤ ‖φ₀.toBCF‖ := norm_nonneg _
  dsimp [extendBoundedLipschitz]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
theorem lipschitzWith_extendBoundedLipschitz {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S) :
    LipschitzWith φ₀.lipConst (extendBoundedLipschitz φ₀) := by
  have hg := (lipschitzOnWith_zeroExtend φ₀).extend_real.choose_spec.1
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.dist_eq]
  exact ((abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)).trans
    ((Real.dist_eq _ _).symm.trans_le (hg.dist_le_mul x y))
theorem isBoundedLipschitzOn_extendBoundedLipschitz (T : Set (Euc (Fin n)))
    {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S) :
    IsBoundedLipschitzOn T (extendBoundedLipschitz φ₀) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨‖φ₀.toBCF‖, fun x _ ↦ abs_extendBoundedLipschitz_le φ₀ x⟩,
    ⟨φ₀.lipConst, (lipschitzWith_extendBoundedLipschitz φ₀).lipschitzOnWith⟩⟩
@[simp] theorem restrictBoundedLipschitz_extendBoundedLipschitz {S : Set (Euc (Fin n))}
    (φ₀ : BoundedLipschitzOn S) :
    restrictBoundedLipschitz S (extendBoundedLipschitz φ₀)
      (isBoundedLipschitzOn_extendBoundedLipschitz S φ₀) = φ₀ := by ext; simp
/-- Norm bound $\|E(\phi_0)|_T\|_{\mathrm{Lip}_{\mathrm{b}}(T)} \le \|\phi_0\|_{\mathrm{Lip}_{
\mathrm{b}}(S)}$ for the McShane bounded Lipschitz extension (Corollary 2.17, lines 1188–1189). -/
theorem norm_restrictBoundedLipschitz_extendBoundedLipschitz_le (T : Set (Euc (Fin n)))
    {S : Set (Euc (Fin n))} (φ₀ : BoundedLipschitzOn S) :
    ‖restrictBoundedLipschitz T (extendBoundedLipschitz φ₀)
      (isBoundedLipschitzOn_extendBoundedLipschitz T φ₀)‖ ≤ ‖φ₀‖ := by
  let r := restrictBoundedLipschitz T (extendBoundedLipschitz φ₀)
    (isBoundedLipschitzOn_extendBoundedLipschitz T φ₀)
  have hb : ‖r.toBCF‖ ≤ ‖φ₀.toBCF‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
      rw [BoundedLipschitzOn.toBCF_apply, restrictBoundedLipschitz_apply, Real.norm_eq_abs]
      exact abs_extendBoundedLipschitz_le φ₀ x.1
  have hl : r.lipConst ≤ φ₀.lipConst := BoundedLipschitzOn.lipConst_le_iff.mpr <|
    LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_extendBoundedLipschitz φ₀).dist_le_mul _ _
  rw [BoundedLipschitzOn.norm_def, BoundedLipschitzOn.norm_def]
  exact add_le_add hb (NNReal.coe_le_coe.mpr hl)
private lemma normalTraceW1Infty_eq_of_eqOn_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (hφ₁ : IsBoundedLipschitzOn Ω φ₁) (hφ₂ : IsBoundedLipschitzOn Ω φ₂)
    (heq : EqOn φ₁ φ₂ (frontier U)) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ₁) =
      normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ₂) := by
  have hfrΩ : frontier U ⊆ Ω := frontier_subset_closure.trans hUΩ.closure_subset
  have h0 : normalTraceW1Infty Ω F U
      (w1pTopOfBoundedLipschitz Ω hφ₁ - w1pTopOfBoundedLipschitz Ω hφ₂) = 0 := by
    refine normalTraceW1Infty_eq_zero_of_eq_zero_on_frontier Ω hF hU.measurableSet hUΩ
      (Or.inl hU) fun x hx ↦ ?_
    rw [w1pTopRep_sub, Pi.sub_apply, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ₁ (hfrΩ hx),
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ₂ (hfrΩ hx), heq hx, sub_self]
  linarith [normalTraceW1Infty_sub Ω hF U
    (w1pTopOfBoundedLipschitz Ω hφ₁) (w1pTopOfBoundedLipschitz Ω hφ₂), h0]
/-- **Corollary 2.17 (`\label{eq:normaltrace_lipschitz_dual}`, lines 1170–1201)**: the continuous
linear functional $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$ on open $U \Subset \Omega$. -/
noncomputable def normalTraceLipschitzDual (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) : BoundedLipschitzOn (frontier U) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ₀ ↦ normalTraceW1Infty Ω F U
        (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀))
      map_add' := fun φ₀ ψ₀ ↦ by
        let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀
        let h₂ := isBoundedLipschitzOn_extendBoundedLipschitz Ω ψ₀
        have heq := normalTraceW1Infty_eq_of_eqOn_frontier Ω hF hU hUΩ
          (isBoundedLipschitzOn_extendBoundedLipschitz Ω (φ₀ + ψ₀)) (h₁.add h₂) fun x hx ↦ by
            have e1 := extendBoundedLipschitz_eq_on (φ₀ + ψ₀) ⟨x, hx⟩
            have e2 := extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩
            have e3 := extendBoundedLipschitz_eq_on ψ₀ ⟨x, hx⟩
            simp only [Pi.add_apply] at e1 e2 e3 ⊢; rw [e1, e2, e3]; rfl
        rw [heq, w1pTopOfBoundedLipschitz_add Ω h₁ h₂, normalTraceW1Infty_add Ω hF]
      map_smul' := fun c φ₀ ↦ by
        let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀
        have heq := normalTraceW1Infty_eq_of_eqOn_frontier Ω hF hU hUΩ
          (isBoundedLipschitzOn_extendBoundedLipschitz Ω (c • φ₀)) (h₁.const_smul c) fun x hx ↦ by
            have e1 := extendBoundedLipschitz_eq_on (c • φ₀) ⟨x, hx⟩
            have e2 := extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩
            simp only [Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢; rw [e1, e2]; rfl
        rw [heq, w1pTopOfBoundedLipschitz_smul Ω c h₁, normalTraceW1Infty_smul]; simp }
    (extDivMeasureNorm Ω F) fun φ₀ ↦ by
      let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀
      let u := w1pTopOfBoundedLipschitz Ω h₁
      have hval : ‖TauCeti.W1p.value u‖ ≤ ‖φ₀.toBCF‖ := norm_value_w1pTopOfBoundedLipschitz_le Ω h₁
        (norm_nonneg _) fun x _ ↦ abs_extendBoundedLipschitz_le φ₀ x
      have hgrad : ‖TauCeti.W1p.gradient u‖ ≤ φ₀.lipConst :=
        norm_gradient_w1pTopOfBoundedLipschitz_le Ω h₁
          (lipschitzWith_extendBoundedLipschitz φ₀).lipschitzOnWith
      rw [Real.norm_eq_abs]; refine (abs_normalTraceW1Infty_le_add Ω hF U u).trans ?_
      rw [BoundedLipschitzOn.norm_def, extDivMeasureNorm_def]
      have hc : 0 ≤ (F.variation (Ω : Set _)).toReal := ENNReal.toReal_nonneg
      have hd : 0 ≤ ((divMeasure Ω F).variation (Ω : Set _)).toReal := ENNReal.toReal_nonneg
      nlinarith [norm_nonneg φ₀.toBCF, φ₀.lipConst.coe_nonneg,
        mul_le_mul_of_nonneg_right hval hd, mul_le_mul_of_nonneg_right hgrad hc]
theorem normalTraceLipschitzDual_apply (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) (φ₀ : BoundedLipschitzOn (frontier U)) :
    normalTraceLipschitzDual Ω hF hU hUΩ φ₀ = normalTraceW1Infty Ω F U
      (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀)) := (rfl)
/-- **Equation (2.43) (`\label{eq:normaltrace_lipschitz_dual}`)**:
$N_U(\phi|_{\partial U}) = \langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial U}$ on
$\mathrm{Lip}_{\mathrm{b}}(\Omega)$. -/
@[simp] theorem normalTraceLipschitzDual_restrict (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) (φ : Euc (Fin n) → ℝ) (hφ : IsBoundedLipschitzOn Ω φ) :
    normalTraceLipschitzDual Ω hF hU hUΩ
        (restrictBoundedLipschitz (frontier U) φ
          (hφ.mono (frontier_subset_closure.trans hUΩ.closure_subset))) =
      normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) := by
  let φ₀ := restrictBoundedLipschitz (frontier U) φ
    (hφ.mono (frontier_subset_closure.trans hUΩ.closure_subset))
  exact normalTraceW1Infty_eq_of_eqOn_frontier Ω hF hU hUΩ
    (isBoundedLipschitzOn_extendBoundedLipschitz _ φ₀) hφ fun x hx ↦
      extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩
/-- Operator norm bound $\|N_U\|_{\mathrm{Lip}_{\mathrm{b}}(\partial U)^*} \le
\|\mathbf{F}\|_{\mathcal{DM}^{\mathrm{ext}}(\Omega)}$. -/
theorem norm_normalTraceLipschitzDual_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) :
    ‖normalTraceLipschitzDual Ω hF hU hUΩ‖ ≤ extDivMeasureNorm Ω F :=
  LinearMap.mkContinuous_norm_le _ (extDivMeasureNorm_nonneg _ _) _
/-- **Existence and uniqueness of $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$**
(Corollary 2.17). -/
theorem existsUnique_normalTraceLipschitzDual (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) :
    ∃! N : BoundedLipschitzOn (frontier U) →L[ℝ] ℝ,
      ∀ (φ : Euc (Fin n) → ℝ) (hφ : IsBoundedLipschitzOn Ω φ),
        N (restrictBoundedLipschitz (frontier U) φ
            (hφ.mono (frontier_subset_closure.trans hUΩ.closure_subset))) =
          normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) := by
  refine ⟨normalTraceLipschitzDual Ω hF hU hUΩ,
    normalTraceLipschitzDual_restrict Ω hF hU hUΩ, fun N hN ↦ ?_⟩
  ext φ₀; let φ := extendBoundedLipschitz φ₀
  let hφ := isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀
  have hres : restrictBoundedLipschitz (frontier U) φ
      (hφ.mono (frontier_subset_closure.trans hUΩ.closure_subset)) = φ₀ := by
    ext x; exact extendBoundedLipschitz_eq_on φ₀ x
  rw [← hres, hN φ hφ, normalTraceLipschitzDual_restrict Ω hF hU hUΩ φ hφ]
end BoundedLipschitzDual

end Papers.arxiv_2410_09214
