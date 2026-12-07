module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimIto
public import Papers.arxiv_2405_11406.Defs

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Process.HittingTime

/-!
# Stochastic Exponential Stability and the Exponential Martingale Example (`arXiv:2405.11406`)

Controlled SDE `C²` Itô formulas (global, open-domain, and stopped), Mao's stochastic Lyapunov
exponential stability theorem on arbitrary state sets (both global `C²` and open-domain `C²`
versions), and the explicit one-dimensional geometric Brownian motion witness illustrating that
almost-sure exponential stability does not force trajectory boundedness (`arXiv:2405.11406`,
Sections 2.1–2.2, 3.2, and Appendix A.1.3).

## Main declarations
- **Controlled SDE Itô formulas**: `IsControlledSDESolution.comp_contDiff`,
  `IsControlledSDESolution.comp_contDiffOn`,
  `IsControlledSDESolution.stoppedProcess_comp_contDiffOn`.
- **Stochastic Lyapunov exponential stability**: `mao_stochastic_lyapunov_stability`,
  `mao_stochastic_lyapunov_stability_on`, `mao_stochastic_lyapunov_stability_from_time`,
  `lyapunov_potential_zero_at_equilibrium`.
- **Exponential martingale example**: `geomBrownianProcess`, `geomBrownianProcess_def`,
  `geomBrownianProcess_apply`, `isControlledSDESolution_geomBrownianProcess`,
  `geomBrownian_lyapunov_generator`, `geomBrownian_tendsto_zero`, `geomBrownian_prob_gt_pos`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406`): Section 2.1
(Eq. (2), Definition 2.1), Section 2.2 (Theorem 2.1), Section 3.2
(Example 3.2), and Appendix A.1.3 (Proof of Example 3.2).

## Formalization notes
Both Mao's exponential stability theorem and the geometric Brownian motion example are proved
unconditionally under standard Lean axioms. Matching the autonomous SDE formulation in Section 2.1
(`main.tex:170-174`), `IsControlledSDESolution` and `mao_stochastic_lyapunov_stability` fix
initial time `t₀ = 0` and use `erealLog` (mapping `(-∞, 0]` to `⊥ : EReal`) to avoid
`Real.log 0 = 0` totalization when `c / p < 0`; `mao_stochastic_lyapunov_stability_from_time`
handles any shifted initial time `t₀ ≥ 0` (`main.tex:235-237`).
-/

public section
namespace Papers.arxiv_2405_11406
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### 1. Controlled SDE `C²` Itô formulas -/

section ControlledSDEIto

private lemma derivativeOperator_eq_ito_drift {d r : ℕ}
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, fderiv ℝ V x (EuclideanSpace.single i 1) * controlledDrift f u x i) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ∑ k : Fin r, g x i k * g x j k = derivativeOperator f g u V x :=
  (derivativeOperator_eq_coord_sum f g u V x).symm

/-- Global `C²` Itô formula for a controlled SDE solution `X` and `V ∈ C²(ℝᵈ; ℝ)`. -/
theorem IsControlledSDESolution.comp_contDiff {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f u g x₀ X) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) :
    IsMultiLocalItoProcess (fun t ω ↦ V (X t ω)) (fun ω ↦ V (x₀ ω))
      (fun t ω ↦ derivativeOperator f g u V (X t ω)) (fun k t ω ↦
        ∑ i : Fin d, fderiv ℝ V (X t ω) (EuclideanSpace.single i 1) * g (X t ω) i k) := by
  simpa only [derivativeOperator_eq_ito_drift] using
    IsMultiLocalItoProcess.comp_contDiff_euclidean hX.coord hV

/-- Open-domain `C²` Itô formula for a controlled SDE solution `X` staying in an open set `U` a.s.
with `ContDiffOn ℝ 2 V U` and `Measurable V`. -/
theorem IsControlledSDESolution.comp_contDiffOn {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f u g x₀ X) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiffOn ℝ 2 V U) (hV_meas : Measurable V)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ U) :
    IsMultiLocalItoProcess (fun t ω ↦ V (X t ω)) (fun ω ↦ V (x₀ ω))
      (fun t ω ↦ derivativeOperator f g u V (X t ω)) (fun k t ω ↦
        ∑ i : Fin d, fderiv ℝ V (X t ω) (EuclideanSpace.single i 1) * g (X t ω) i k) := by
  simpa only [derivativeOperator_eq_ito_drift] using
    IsMultiLocalItoProcess.comp_contDiffOn_euclidean hX.coord hU hV hV_meas hXU

/-- Stopped open-domain `C²` Itô formula for a controlled SDE solution `X` stopped at a stopping
time `τ` while remaining in an open set `U` up to `τ` almost surely. -/
theorem IsControlledSDESolution.stoppedProcess_comp_contDiffOn {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f u g x₀ X) {τ : MultiWienerSpace (Fin r) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration (Fin r)) τ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiffOn ℝ 2 V U) (hV_meas : Measurable V) (hXU : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsMultiLocalItoProcess (MeasureTheory.stoppedProcess (fun t ω ↦ V (X t ω)) τ)
      (fun ω ↦ V (x₀ ω))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then derivativeOperator f g u V (X t ω) else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        ∑ i : Fin d, fderiv ℝ V (X t ω) (EuclideanSpace.single i 1) * g (X t ω) i k else 0) := by
  simpa only [derivativeOperator_eq_ito_drift] using
    IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean hX.coord hτ hU hV hV_meas hXU

end ControlledSDEIto

/-! ### 2. Private stopping-time and supermartingale expectation helpers -/

section LyapunovHelpers

private lemma ite_le_inf_exp {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ min (σ ω) (τ ω) then H t ω else 0) = _
  simp only [le_min_iff]; split_ifs <;> first | rfl | exact absurd ‹_› (by tauto)

private lemma exists_joint_localizing_bi_exp {κ : Type*} [Fintype κ]
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence (multiWienerFiltration κ) σ (multiWienerMeasure κ) ∧
      ∀ n : ℕ, ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
  classical
  let ℱ := multiWienerFiltration κ; let P := multiWienerMeasure κ
  suffices h : ∀ s : Finset κ, ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧ ∀ n : ℕ, ∀ k ∈ s, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) from
    (h Finset.univ).imp fun σ ⟨h1, h2⟩ ↦ ⟨h1, fun n k ↦ h2 n k (Finset.mem_univ k)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hk ↦ by simp at hk⟩
  | insert j s' _ ih =>
    obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j).exists_isLocalizingSequence_brownianIntegrable
    refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun n k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · change BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
      rw [ite_le_inf_exp (b k) (τ n) (σ' n)]; exact (hτ_bi n).ite_le (hσ'_loc.isStoppingTime n)
    · change BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
      rw [inf_comm, ite_le_inf_exp (b k) (σ' n) (τ n)]
      exact (hσ'_bi n k hks).ite_le (hτ_loc.isStoppingTime n)

private lemma setIntegral_multiItoIntegral_eq_zero {κ : Type*} [Fintype κ]
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k))
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ 0] A) (T : ℝ≥0) :
    ∫ ω in A, multiItoIntegral b T ω ∂(multiWienerMeasure κ) = 0 := by
  let P := multiWienerMeasure κ; let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  simp only [multiItoIntegral_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    ((hW k).memLp_itoIntegral (hcW k) (hb k) T).integrable one_le_two |>.integrableOn]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hm := ((hW k).martingale_itoIntegral (hcW k) (hb k)).setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T)
    hA
  change ∫ ω in A, (hW k).itoIntegral (b k) 0 ω ∂P = _ at hm
  rw [← hm, setIntegral_congr_ae ((multiWienerFiltration κ).le 0 A hA)
    ((hW k).itoIntegral_zero_ae_eq (hcW k) (hb k) |>.mono fun _ h0 _ ↦ h0)]; simp

private lemma le_of_le_hittingAfter_Ici {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous fun t ↦ W t ω) (c R : ℝ) (h0 : W 0 ω ≤ c)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter W (Ici R) 0 ω) : W u ω ≤ max R c := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact le_max_of_le_right h0
  · by_contra hgt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp ((hW_cont.tendsto u).eventually
      (Ioi_mem_nhds ((le_max_left _ _).trans_lt (lt_of_not_ge hgt))))
    let m := min (δ / 2) ((u : ℝ) / 2); let v : ℝ≥0 := ((u : ℝ) - m).toNNReal
    have hm_pos : 0 < m :=
      lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)))
    have hv_coe : (v : ℝ) = (u : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
    have hv_dist : dist v u < δ := by
      rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
    exact (WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith)).not_ge
      (hu.trans (hittingAfter_le_of_mem bot_le (hball hv_dist).le))

private lemma stoppedProcess_eval_le_of_le {Ω α : Type*} (W : ℝ≥0 → Ω → α)
    (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) {P : α → Prop}
    (h : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω → P (W u ω)) :
    P (MeasureTheory.stoppedProcess W τ s ω) := by
  by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]; exact h s hle
  · cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτ]; rfl]
      exact h u (hτ ▸ le_rfl)

private lemma supermartingale_stopped_hitting_prob_le {κ : Type*} [Fintype κ]
    {W : ℝ≥0 → MultiWienerSpace κ → ℝ} {W₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hW : IsMultiLocalItoProcess W W₀ a b) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {A₀ : Set (MultiWienerSpace κ)} (hA₀ : MeasurableSet[multiWienerFiltration κ 0] A₀)
    (hW_nn : ∀ᵐ ω ∂(multiWienerMeasure κ), ω ∈ A₀ → ∀ t : ℝ≥0, 0 ≤ W t ω)
    (ha_nonpos : ∀ᵐ ω ∂(multiWienerMeasure κ), ω ∈ A₀ → ∀ t : ℝ≥0, a t ω ≤ 0)
    (K R : ℕ) (T : ℝ≥0) :
    let P := multiWienerMeasure κ; let A := A₀ ∩ {ω | W 0 ω ≤ (K : ℝ)}
    (R : ℝ) * P.real (A ∩ {ω | hittingAfter W (Ici (R : ℝ)) 0 ω ≤ (T : WithTop ℝ≥0)}) ≤
      (K : ℝ) := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let A := A₀ ∩ {ω | W 0 ω ≤ (K : ℝ)}; let σ := hittingAfter W (Ici (R : ℝ)) 0
  have hW_adap : Adapted ℱ W := fun t ↦
    ((hW.isStronglyPredictable_X.stronglyAdapted t).mono le_rfl).measurable
  have hσ_st : IsStoppingTime ℱ σ :=
    hW_adap.isStoppingTime_hittingAfter_of_isClosed hW_cont isClosed_Ici 0
  have hA_m0 : MeasurableSet[ℱ 0] A := by
    let : MeasurableSpace (MultiWienerSpace κ) := ℱ 0
    exact hA₀.inter (measurableSet_le (hW_adap 0) measurable_const)
  have hA_m : MeasurableSet A := ℱ.le 0 A hA_m0
  obtain ⟨τ, hτ_loc, hτ_bi⟩ := exists_joint_localizing_bi_exp hW.locallyBrownianIntegrable_diff
  let Xn (n : ℕ) := MeasureTheory.stoppedProcess W (σ ⊓ τ n)
  let an (n : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace κ) :=
    if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ n) ω then a t ω else 0
  let bn (n : ℕ) (k : κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) :=
    if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ n) ω then b k t ω else 0
  have hbn_bi (n : ℕ) (k : κ) : BrownianIntegrable ℱ P (bn n k) := by
    change BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ n) ω then b k t ω else 0)
    rw [inf_comm, ite_le_inf_exp (b k) (τ n) σ]; exact (hτ_bi n k).ite_le hσ_st
  have hXn_nn_A (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ Xn n T ω :=
    hW_nn.mono fun ω hω hωA ↦ stoppedProcess_eval_le_of_le W (σ ⊓ τ n) T ω fun u _ ↦ hω hωA.1 u
  have hXn_int (n : ℕ) : IntegrableOn (Xn n T) A P :=
    (integrable_const (max (R : ℝ) (K : ℝ))).mono'
      ((((hW.stoppedProcess (hσ_st.min (hτ_loc.isStoppingTime n))).isStronglyPredictable_X
        |>.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hA_m).mpr ((hXn_nn_A n).mono fun ω hnn hωA ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn hωA)]
        exact stoppedProcess_eval_le_of_le W (σ ⊓ τ n) T ω (P := fun x ↦ x ≤ max (R : ℝ) (K : ℝ))
          fun u hu ↦ le_of_le_hittingAfter_Ici (hW_cont ω) K R hωA.2 (hu.trans inf_le_left)))
  have hXn_int_le (n : ℕ) : ∫ ω in A, Xn n T ω ∂P ≤ (K : ℝ) := by
    have hXn_proc := hW.stoppedProcess (hσ_st.min (hτ_loc.isStoppingTime n))
    have hW0_int : IntegrableOn (fun ω ↦ W 0 ω) A P := (integrable_const (K : ℝ)).mono'
      ((hW.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable.restrict
      ((ae_restrict_iff' hA_m).mpr (hW_nn.mono fun ω hnn hωA ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn hωA.1 0)]; exact hωA.2))
    have hmi_int : IntegrableOn (multiItoIntegral (bn n) T) A P :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).memLp_itoIntegral
          (.of_forall (continuous_multiWienerCoord k)) (hbn_bi n k) T).integrable one_le_two)
        |>.integrableOn
    have hae_rep : ∀ᵐ ω ∂P, Xn n T ω =
        W 0 ω + (∫ s in Ioc 0 T, an n s ω ∂nnvolume) + multiItoIntegral (bn n) T ω := by
      filter_upwards [hXn_proc.eq_indist.ae_eq_eval T, hW.zero_ae_eq,
        (multiWienerLocalItoIntegral_eq_multiItoIntegral (hbn_bi n)).ae_eq_eval T] with ω h1 h0 hmi
      change Xn n T ω = W₀ ω + (∫ s in Ioc 0 T, an n s ω ∂nnvolume) +
        multiWienerLocalItoIntegral (bn n) T ω at h1; rw [h1, h0, hmi]
    have hdrift_int : IntegrableOn (fun ω ↦ ∫ s in Ioc 0 T, an n s ω ∂nnvolume) A P :=
      (((hXn_int n).sub hW0_int).sub hmi_int).congr (ae_restrict_of_ae (hae_rep.mono fun ω h ↦ by
        change Xn n T ω - W 0 ω - multiItoIntegral (bn n) T ω = _; linarith))
    have hK1 : ∫ ω in A, W 0 ω ∂P ≤ (K : ℝ) :=
      (setIntegral_mono_on hW0_int (integrableOn_const (hs := measure_ne_top P A)) hA_m
        fun _ hωA ↦ hωA.2).trans (by
          rw [setIntegral_const, smul_eq_mul]
          nlinarith [measureReal_le_one (μ := P) (s := A), Nat.cast_nonneg (α := ℝ) K])
    have hD2 : ∫ ω in A, (∫ s in Ioc 0 T, an n s ω ∂nnvolume) ∂P ≤ 0 :=
      integral_nonpos_of_ae ((ae_restrict_iff' hA_m).mpr (ha_nonpos.mono fun ω hle hωA ↦
        integral_nonpos fun s ↦ by dsimp only [an]; split_ifs; exacts [hle hωA.1 s, le_rfl]))
    have h1 : (∫ ω in A, (W 0 ω + ∫ s in Ioc 0 T, an n s ω ∂nnvolume) +
          multiItoIntegral (bn n) T ω ∂P) =
        (∫ ω in A, W 0 ω + ∫ s in Ioc 0 T, an n s ω ∂nnvolume ∂P) +
          ∫ ω in A, multiItoIntegral (bn n) T ω ∂P :=
      integral_add (μ := P.restrict A) (hW0_int.add hdrift_int) hmi_int
    have h2 : (∫ ω in A, W 0 ω + ∫ s in Ioc 0 T, an n s ω ∂nnvolume ∂P) =
        (∫ ω in A, W 0 ω ∂P) + ∫ ω in A, (∫ s in Ioc 0 T, an n s ω ∂nnvolume) ∂P :=
      integral_add (μ := P.restrict A) hW0_int hdrift_int
    rw [setIntegral_congr_ae hA_m (hae_rep.mono fun _ h _ ↦ h), h1, h2,
      setIntegral_multiItoIntegral_eq_zero (hbn_bi n) hA_m0 T, add_zero]; linarith
  have h_lim_ge : ∀ᵐ ω ∂(P.restrict A),
      (if σ ω ≤ (T : WithTop ℝ≥0) then (R : ℝ≥0∞) else 0) ≤
        liminf (fun n ↦ ENNReal.ofReal (Xn n T ω)) atTop := by
    refine ae_restrict_of_ae ?_; filter_upwards [hτ_loc.tendsto_top] with ω hτ_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T)))
    refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    by_cases hσT : σ ω ≤ (T : WithTop ℝ≥0)
    · rw [ite_eq_left hσT]
      obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq (hW_cont ω)
        (ne_top_of_le_ne_top WithTop.coe_ne_top hσT)
      have hσu : σ ω = (u : WithTop ℝ≥0) := hu_eq
      have hmin_eq : (σ ⊓ τ n) ω = (u : WithTop ℝ≥0) := by
        change min (σ ω) (τ n ω) = _; rw [hσu, min_eq_left ((hσu ▸ hσT).trans (hN n hn).le)]
      have hXn_eq : Xn n T ω = W u ω := by
        dsimp only [Xn]; rw [stoppedProcess_eq_of_ge (hmin_eq ▸ hσu ▸ hσT),
          show ((σ ⊓ τ n) ω).untopA = u by rw [hmin_eq]; rfl]
      rw [hXn_eq, ← ENNReal.ofReal_natCast R]; exact ENNReal.ofReal_le_ofReal hu_mem
    · rw [ite_eq_right hσT]; exact bot_le
  have hmeas_Yn (n : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (Xn n T ω)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((hW.stoppedProcess (hσ_st.min (hτ_loc.isStoppingTime n))).isStronglyPredictable_X
        |>.stronglyAdapted T |>.mono (ℱ.le T)).measurable)
  have hσ_m : MeasurableSet {ω | σ ω ≤ (T : WithTop ℝ≥0)} := ℱ.le T _ (hσ_st.measurableSet_le T)
  have hfatou : (R : ℝ≥0∞) * P (A ∩ {ω | σ ω ≤ (T : WithTop ℝ≥0)}) ≤ ENNReal.ofReal (K : ℝ) :=
    calc (R : ℝ≥0∞) * P (A ∩ {ω | σ ω ≤ (T : WithTop ℝ≥0)})
        = ∫⁻ ω in A, (if σ ω ≤ (T : WithTop ℝ≥0) then (R : ℝ≥0∞) else 0) ∂P := by
          rw [show (fun ω ↦ if σ ω ≤ (T : WithTop ℝ≥0) then (R : ℝ≥0∞) else 0) =
              {ω | σ ω ≤ (T : WithTop ℝ≥0)}.indicator (fun _ ↦ (R : ℝ≥0∞)) from
                funext fun ω ↦ by rw [Set.indicator_apply]; simp only [mem_ofPred_eq],
            setLIntegral_indicator hσ_m, setLIntegral_const, Set.inter_comm]
      _ ≤ ∫⁻ ω in A, liminf (fun n ↦ ENNReal.ofReal (Xn n T ω)) atTop ∂P :=
          lintegral_mono_ae h_lim_ge
      _ ≤ liminf (fun n ↦ ∫⁻ ω in A, ENNReal.ofReal (Xn n T ω) ∂P) atTop :=
          lintegral_liminf_le hmeas_Yn
      _ ≤ ENNReal.ofReal (K : ℝ) := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists
          rw [← ofReal_integral_eq_lintegral_ofReal (hXn_int n)
            ((ae_restrict_iff' hA_m).mpr (hXn_nn_A n))] at *
          exact hn.trans (ENNReal.ofReal_le_ofReal (hXn_int_le n))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Nat.cast_nonneg K)]
    at htoReal

end LyapunovHelpers

/-! ### 3. Mao's stochastic Lyapunov exponential stability theorem (`Section 2.2`) -/

section ExponentialStability

private lemma lyapunov_conclusions_of_ae_exp_bound {d r : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {Xset : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {p ε c : ℝ} (hp : 0 < p) (hε : 0 < ε) (hV_lower : ∀ x ∈ Xset, ε * ‖x‖ ^ p ≤ V x)
    (hX_mem : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ Xset)
    (hW_bdd : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
      ∃ B > (0 : ℝ), ∀ t : ℝ≥0, Real.exp (-c * (t : ℝ)) * V (X t ω) ≤ B) :
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
      (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
      ((c / p : ℝ) : EReal)) ∧
    (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  have henv : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ)) := by
    filter_upwards [hW_bdd, hX_mem] with ω ⟨B, hB_pos, hB⟩ hmem
    refine ⟨(B / ε) ^ (1 / p), Real.rpow_pos_of_pos (div_pos hB_pos hε) (1 / p), fun t ↦ ?_⟩
    have hV_le : V (X t ω) ≤ B * Real.exp (c * (t : ℝ)) := by
      have h1 : Real.exp (c * (t : ℝ)) * (Real.exp (-c * (t : ℝ)) * V (X t ω)) = V (X t ω) := by
        rw [← mul_assoc, ← Real.exp_add, show c * (t : ℝ) + -c * (t : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
      linarith [mul_le_mul_of_nonneg_left (hB t) (Real.exp_pos (c * (t : ℝ))).le]
    have hp_le : ‖X t ω‖ ^ p ≤ (B / ε) * Real.exp (c * (t : ℝ)) :=
      ((le_div_iff₀' hε).mpr (hV_lower _ (hmem t))).trans
        (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hV_le hε.le)
    calc ‖X t ω‖ = (‖X t ω‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((B / ε) * Real.exp (c * (t : ℝ))) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hp_le (one_div_nonneg.mpr hp.le)
      _ = (B / ε) ^ (1 / p) * Real.exp ((c / p) * (t : ℝ)) := by
          rw [Real.mul_rpow (div_pos hB_pos hε).le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring
  refine ⟨henv, ?_, ?_⟩
  · filter_upwards [henv] with ω ⟨M, hM_pos, hM⟩
    have hlog_bd : ∀ᶠ t : ℝ≥0 in atTop, (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖ ≤
          (((t : ℝ)⁻¹ * Real.log M + c / p : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht)
      calc (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖
          ≤ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog (M * Real.exp ((c / p) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (erealLog_mono (hM t))
              (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht_pos.le))
        _ = (((t : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log M + (c / p) * (t : ℝ) : ℝ) : EReal) := by
            rw [erealLog_of_pos (mul_pos hM_pos (Real.exp_pos _)),
              Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ = (((t : ℝ)⁻¹ * Real.log M + c / p : ℝ) : EReal) := by
            rw [← EReal.coe_mul]; congr 1; field_simp
    exact (Filter.limsup_le_limsup hlog_bd).trans_eq (EReal.tendsto_coe.mpr <| by
      simpa using ((tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).mul_const
        (Real.log M)).add tendsto_const_nhds).limsup_eq
  · intro hc; filter_upwards [henv] with ω ⟨M, _, hM⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero (fun t ↦ norm_nonneg _) hM ?_
    have hlin : Tendsto (fun t : ℝ≥0 ↦ (c / p) * (t : ℝ)) atTop atBot := by
      rw [tendsto_atBot]
      intro b; refine eventually_atTop.mpr ⟨(b / (c / p)).toNNReal, fun t ht ↦ ?_⟩
      have h1 : b / (c / p) ≤ (t : ℝ) := (Real.le_coe_toNNReal _).trans (by exact_mod_cast ht)
      linarith [(div_le_iff_of_neg (div_neg_of_neg_of_pos hc hp)).mp h1]
    have hexp : Tendsto (fun t : ℝ≥0 ↦ M * Real.exp ((c / p) * (t : ℝ))) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    simpa only [mul_zero] using hexp

/-- **Mao's stochastic Lyapunov exponential stability theorem (open-domain `C²` version)**:
when `V` is `C²` on an open domain `U` containing `Xset`, satisfies `ε ‖x‖^p ≤ V(x)` and
`ℒ_u V(x) ≤ c V(x)` on `Xset`, and `X` stays in `Xset` almost surely, every path admits an
exponential envelope `‖X_t‖ ≤ M e^{(c/p)t}` a.s., the `erealLog` Lyapunov exponent satisfies
`limsup_{t→∞} t⁻¹ erealLog ‖X_t‖ ≤ c/p` a.s., and if `c < 0` then `X_t → 0` as `t → ∞` a.s. -/
theorem mao_stochastic_lyapunov_stability_on {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {U Xset : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ} {p ε c : ℝ}
    (hX : IsControlledSDESolution f u g x₀ X) (hU : IsOpen U) (hXU_sub : Xset ⊆ U)
    (hV : ContDiffOn ℝ 2 V U) (hp : 0 < p) (hε : 0 < ε)
    (hV_lower : ∀ x ∈ Xset, ε * ‖x‖ ^ p ≤ V x)
    (hLV : ∀ x ∈ Xset, derivativeOperator f g u V x ≤ c * V x)
    (hX_mem : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ Xset) :
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
      (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
      ((c / p : ℝ) : EReal)) ∧
    (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
      Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  classical
  let P := multiWienerMeasure (Fin r); let ℱ := multiWienerFiltration (Fin r)
  let O (n : ℕ) := openExhaustion U n
  have hO_open (n : ℕ) : IsOpen (O n) := isOpen_openExhaustion U n
  choose Wn gn hWn_open hOWn _ hgn_cd hgn_eq using fun n : ℕ ↦
    exists_contDiff_two_eq_on_open_nhds_of_isCompact hU (isCompact_closure_openExhaustion U n)
      (closure_openExhaustion_subset hU n) hV
  let τ (n : ℕ) := hittingAfter X (O n)ᶜ 0
  have hτ_st (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    hX.adapted.isStoppingTime_hittingAfter_compl_of_isOpen hX.continuous (hO_open n) 0
  have hclosure_mem (n : ℕ) (ω : MultiWienerSpace (Fin r)) (h0 : X 0 ω ∈ O n) {t : ℝ≥0}
      (ht : (t : WithTop ℝ≥0) ≤ τ n ω) : X t ω ∈ closure (O n) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact subset_closure h0
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      let s_seq (k : ℕ) := ((t : ℝ) * (1 - 1 / ((k : ℝ) + 2))).toNNReal
      have h_nn (k : ℕ) : 0 ≤ (t : ℝ) * (1 - 1 / ((k : ℝ) + 2)) :=
        mul_nonneg ht_pos.le (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
      have hs_lim : Tendsto s_seq atTop (𝓝 t) := by
        rw [← NNReal.tendsto_coe]
        have hmul : Tendsto (fun k : ℕ ↦ (t : ℝ) * (1 - 1 / ((k : ℝ) + 2))) atTop
            (𝓝 ((t : ℝ) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        rw [sub_zero, mul_one] at hmul
        exact hmul.congr' (Eventually.of_forall fun k ↦ (Real.coe_toNNReal _ (h_nn k)).symm)
      refine isClosed_closure.mem_of_tendsto ((hX.continuous ω).tendsto t |>.comp hs_lim)
        (Eventually.of_forall fun k ↦ subset_closure ?_); by_contra hnot
      have hs_lt : s_seq k < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (h_nn k)]
        nlinarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      exact (WithTop.coe_lt_coe.mpr hs_lt).not_ge (ht.trans (hittingAfter_le_of_mem bot_le hnot))
  have hgn_op_eq (n : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (O n)) :
      gn n x = V x ∧ derivativeOperator f g u (gn n) x = derivativeOperator f g u V x := by
    have hev : gn n =ᶠ[𝓝 x] V :=
      Filter.eventually_of_mem ((hWn_open n).mem_nhds (hOWn n hx)) (hgn_eq n)
    have hev1 : fderiv ℝ (gn n) =ᶠ[𝓝 x] fderiv ℝ V :=
      Filter.eventually_of_mem ((hWn_open n).mem_nhds (hOWn n hx)) fun y hy ↦
        Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem ((hWn_open n).mem_nhds hy) (hgn_eq n))
    exact ⟨hev.self_of_nhds, by
      rw [derivativeOperator_eq_coord_sum, derivativeOperator_eq_coord_sum, hev.fderiv_eq,
        hev1.fderiv_eq]⟩
  let Wn_proc (n : ℕ) : ℝ≥0 → MultiWienerSpace (Fin r) → ℝ :=
    MeasureTheory.stoppedProcess (fun t ω ↦ Real.exp (-c * (t : ℝ)) * gn n (X t ω)) (τ n)
  have hWn_ito (n : ℕ) := ((hX.comp_contDiff (hgn_cd n)).exp_mul (-c)).stoppedProcess (hτ_st n)
  have hWn_cont (n : ℕ) (ω : MultiWienerSpace (Fin r)) : Continuous (fun t ↦ Wn_proc n t ω) :=
    continuous_stoppedProcess (X := fun t ω ↦ Real.exp (-c * (t : ℝ)) * gn n (X t ω))
      ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        ((hgn_cd n).continuous.comp (hX.continuous ω))) (τ n)
  let A₀ (n : ℕ) := {ω | X 0 ω ∈ O n}; have hA₀_m0 (n : ℕ) : MeasurableSet[ℱ 0] (A₀ n) :=
    (hX.adapted 0) (hO_open n).measurableSet
  have hWn_nn (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ A₀ n → ∀ t : ℝ≥0, 0 ≤ Wn_proc n t ω :=
    hX_mem.mono fun ω hmem hω0 t ↦ stoppedProcess_eval_le_of_le
      (fun t ω ↦ Real.exp (-c * (t : ℝ)) * gn n (X t ω)) (τ n) t ω fun u hu ↦ by
        rw [(hgn_op_eq n (hclosure_mem n ω hω0 hu)).1]
        exact mul_nonneg (Real.exp_pos _).le
          ((mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hV_lower _ (hmem u)))
  have han_nonpos (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ A₀ n → ∀ t : ℝ≥0,
      (if (t : WithTop ℝ≥0) ≤ τ n ω then Real.exp (-c * (t : ℝ)) *
        (-c * gn n (X t ω) + derivativeOperator f g u (gn n) (X t ω)) else 0) ≤ 0 := by
    filter_upwards [hX_mem] with ω hmem hω0 t; split_ifs with hle
    · obtain ⟨heq1, heq2⟩ := hgn_op_eq n (hclosure_mem n ω hω0 hle); rw [heq1, heq2]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hLV _ (hmem t)])
    · exact le_rfl
  let S (K : ℕ) := {ω | (∀ t : ℝ≥0, X t ω ∈ Xset) ∧ V (X 0 ω) ≤ (K : ℝ)} ∩
    ⋂ R : ℕ, {ω | ∃ t : ℝ≥0, (R + 1 : ℝ) ≤ Real.exp (-c * (t : ℝ)) * V (X t ω)}
  have h_unbounded_null (K : ℕ) : P (S K) = 0 := by
    refine le_antisymm ?_ bot_le; rw [nonpos_iff_eq_zero]; by_contra hne
    have hpos : 0 < P.real (S K) := ENNReal.toReal_pos hne (measure_ne_top P _)
    obtain ⟨R, hR⟩ := exists_nat_gt ((K : ℝ) / P.real (S K))
    let E (T n : ℕ) := A₀ n ∩ {ω | Wn_proc n 0 ω ≤ (K : ℝ)} ∩
      {ω | hittingAfter (Wn_proc n) (Ici ((R + 1 : ℕ) : ℝ)) 0 ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)}
    have hE_le (T n : ℕ) : P.real (E T n) ≤ (K : ℝ) / ((R + 1 : ℕ) : ℝ) :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < ((R + 1 : ℕ) : ℝ))).mpr
        (supermartingale_stopped_hitting_prob_le (hWn_ito n) (hWn_cont n) (hA₀_m0 n) (hWn_nn n)
          (han_nonpos n) K (R + 1) (T : ℝ≥0))
    let F (T n : ℕ) := E T n ∩ {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ n ω}
    have hF_mono_n (T : ℕ) : Monotone (F T) := fun m n hmn ω ⟨⟨⟨h0m, _⟩, hσm⟩, hτm⟩ ↦ by
      have hOm := monotone_openExhaustion U hmn
      have hτ_le := hittingAfter_anti X 0 (Set.compl_subset_compl.mpr hOm) ω
      have hEq (s : ℝ≥0) (hs : s ≤ (T : ℝ≥0)) : Wn_proc n s ω = Wn_proc m s ω := by
        have hsm := (WithTop.coe_le_coe.mpr hs).trans hτm.le; have hsn := hsm.trans hτ_le
        dsimp only [Wn_proc]; rw [stoppedProcess_eq_of_le hsm, stoppedProcess_eq_of_le hsn,
          (hgn_op_eq m (hclosure_mem m ω h0m hsm)).1,
          (hgn_op_eq n (hclosure_mem n ω (hOm h0m) hsn)).1]
      change hittingAfter (Wn_proc m) (Ici ((R + 1 : ℕ) : ℝ)) 0 ω ≤
        ((T : ℝ≥0) : WithTop ℝ≥0) at hσm
      rw [(isClosed_Ici (a := ((R + 1 : ℕ) : ℝ))).hittingAfter_le_iff (hWn_cont m ω)] at hσm
      obtain ⟨u, hu, huR⟩ := hσm
      refine ⟨⟨⟨hOm h0m, by change Wn_proc n 0 ω ≤ (K : ℝ); rwa [hEq 0 bot_le]⟩, ?_⟩,
        hτm.trans_le hτ_le⟩
      change hittingAfter (Wn_proc n) (Ici ((R + 1 : ℕ) : ℝ)) 0 ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
      rw [(isClosed_Ici (a := ((R + 1 : ℕ) : ℝ))).hittingAfter_le_iff (hWn_cont n ω)]
      exact ⟨u, hu, by rw [hEq u hu.2]; exact huR⟩
    have hFT_le (T : ℕ) : P.real (⋃ n : ℕ, F T n) ≤ (K : ℝ) / ((R + 1 : ℕ) : ℝ) :=
      le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop (hF_mono_n T))) (Eventually.of_forall fun n ↦
          (measureReal_mono Set.inter_subset_left).trans (hE_le T n))
    let G (T : ℕ) := {ω | (∀ t : ℝ≥0, X t ω ∈ Xset) ∧ V (X 0 ω) ≤ (K : ℝ) ∧
        ∃ t ≤ (T : ℝ≥0), ((R + 1 : ℕ) : ℝ) ≤ Real.exp (-c * (t : ℝ)) * V (X t ω)}
    have hG_sub (T : ℕ) : G T ⊆ ⋃ n : ℕ, F T n := fun ω ⟨hmem, hK, t, htT, htR⟩ ↦ by
      obtain ⟨n, hn⟩ := (isCompact_Icc.image (hX.continuous ω)).elim_directed_cover O hO_open
        (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (mem_openExhaustion_eventually hU
          (hXU_sub (hmem s)))) (monotone_openExhaustion U).directed_le
      have h_in_O : ∀ s ≤ (T : ℝ≥0), X s ω ∈ O n := fun s hs ↦ hn ⟨s, ⟨bot_le, hs⟩, rfl⟩
      have hτT : ((T : ℝ≥0) : WithTop ℝ≥0) < τ n ω := by
        by_contra hle; push Not at hle
        obtain ⟨u, hu, -, hunot⟩ := (hO_open n).isClosed_compl.exists_hittingAfter_eq
          (hX.continuous ω) (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
        exact hunot (h_in_O u (WithTop.coe_le_coe.mp (hu ▸ hle)))
      have hW_eq (s : ℝ≥0) (hs : s ≤ (T : ℝ≥0)) :
          Wn_proc n s ω = Real.exp (-c * (s : ℝ)) * V (X s ω) := by
        have hsn := (WithTop.coe_le_coe.mpr hs).trans hτT.le; dsimp only [Wn_proc]
        rw [stoppedProcess_eq_of_le hsn, (hgn_op_eq n (hclosure_mem n ω (h_in_O 0 bot_le) hsn)).1]
      refine mem_iUnion.mpr ⟨n, ⟨⟨h_in_O 0 bot_le, ?_⟩, ?_⟩, hτT⟩
      · change Wn_proc n 0 ω ≤ (K : ℝ)
        simpa only [hW_eq 0 bot_le, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] using hK
      · change hittingAfter (Wn_proc n) (Ici ((R + 1 : ℕ) : ℝ)) 0 ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
        rw [(isClosed_Ici (a := ((R + 1 : ℕ) : ℝ))).hittingAfter_le_iff (hWn_cont n ω)]
        exact ⟨t, ⟨bot_le, htT⟩, by rw [hW_eq t htT]; exact htR⟩
    have hS_sub : S K ⊆ ⋃ T : ℕ, G T := fun ω ⟨⟨hmem, hK⟩, hinter⟩ ↦ by
      obtain ⟨t, ht⟩ := mem_iInter.mp hinter R; obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
      exact mem_iUnion.mpr ⟨T, hmem, hK, t, (by exact_mod_cast hT), by push_cast; exact ht⟩
    have hS_le : P.real (S K) ≤ (K : ℝ) / ((R + 1 : ℕ) : ℝ) :=
      (measureReal_mono hS_sub).trans (le_of_tendsto
        ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop
          fun _ _ hT _ ⟨h1, h2, t, ht, htR⟩ ↦ ⟨h1, h2, t, ht.trans (by exact_mod_cast hT), htR⟩))
        (Eventually.of_forall fun T ↦ (measureReal_mono (hG_sub T)).trans (hFT_le T)))
    have h1 := (div_lt_iff₀ hpos).mp hR
    have hR1 : (R : ℝ) < ((R + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcontr : (K : ℝ) / ((R + 1 : ℕ) : ℝ) < P.real (S K) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((R + 1 : ℕ) : ℝ)), mul_comm]; nlinarith
    linarith
  have hae_compl : ∀ᵐ ω ∂P, ω ∉ ⋃ K : ℕ, S K := by
    rw [ae_iff]; convert measure_iUnion_null h_unbounded_null using 2; ext ω; exact not_not
  refine lyapunov_conclusions_of_ae_exp_bound hp hε hV_lower hX_mem ?_
  filter_upwards [hae_compl, hX_mem] with ω hω hmem
  obtain ⟨K, hK⟩ := exists_nat_ge (V (X 0 ω))
  have hω_not : ω ∉ ⋂ R : ℕ,
      {ω' | ∃ t : ℝ≥0, (R + 1 : ℝ) ≤ Real.exp (-c * (t : ℝ)) * V (X t ω')} :=
    fun hinter ↦ hω (mem_iUnion.mpr ⟨K, ⟨hmem, hK⟩, hinter⟩)
  simp only [mem_iInter, mem_ofPred_eq, not_forall, not_exists, not_le] at hω_not
  obtain ⟨R, hR⟩ := hω_not; exact ⟨R + 1, by positivity, fun t ↦ (hR t).le⟩

/-- **Mao's stochastic Lyapunov exponential stability theorem (global `C²` version)**: for a
controlled SDE solution `X` staying almost surely in an arbitrary state set `Xset` and a
potential `V ∈ C²(ℝᵈ; ℝ)` satisfying `ε ‖x‖^p ≤ V(x)` and `ℒ_u V(x) ≤ c V(x)` on `Xset`
(`p > 0, ε > 0`), almost every path admits an exponential envelope `‖X_t‖ ≤ M e^{(c/p)t}`,
the `erealLog` Lyapunov exponent satisfies `limsup_{t→∞} t⁻¹ erealLog ‖X_t‖ ≤ c/p` a.s., and if
`c < 0` then `X_t → 0` as `t → ∞` almost surely. -/
theorem mao_stochastic_lyapunov_stability {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {Xset : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ} {p ε c : ℝ}
    (hX : IsControlledSDESolution f u g x₀ X) (hV : ContDiff ℝ 2 V)
    (hp : 0 < p) (hε : 0 < ε) (hV_lower : ∀ x ∈ Xset, ε * ‖x‖ ^ p ≤ V x)
    (hLV : ∀ x ∈ Xset, derivativeOperator f g u V x ≤ c * V x)
    (hX_mem : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ Xset) :
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
      (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
      ((c / p : ℝ) : EReal)) ∧
    (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) :=
  mao_stochastic_lyapunov_stability_on hX isOpen_univ (subset_univ Xset) hV.contDiffOn hp hε
    hV_lower hLV hX_mem

/-- **Mao's stochastic Lyapunov exponential stability theorem (shifted initial time `t₀ ≥ 0`)**:
when the autonomous controlled SDE trajectory `Y` shifted from initial time `t₀ : ℝ≥0`
(`s ↦ Y (t₀ + s) ω`) is a controlled SDE solution staying in `Xset` almost surely, `Y` obeys
the same exponential envelope for `t ≥ t₀`, `erealLog` Lyapunov exponent `≤ c / p`, and
almost-sure convergence `Y t → 0` when `c < 0` (`arXiv:2405.11406`, Theorem 2.1). -/
theorem mao_stochastic_lyapunov_stability_from_time {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x₀ : MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (t₀ : ℝ≥0) {Y : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    {Xset : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ} {p ε c : ℝ}
    (hY : IsControlledSDESolution f u g x₀ (fun s ω ↦ Y (t₀ + s) ω)) (hV : ContDiff ℝ 2 V)
    (hp : 0 < p) (hε : 0 < ε) (hV_lower : ∀ x ∈ Xset, ε * ‖x‖ ^ p ≤ V x)
    (hLV : ∀ x ∈ Xset, derivativeOperator f g u V x ≤ c * V x)
    (hY_mem : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ s : ℝ≥0, Y (t₀ + s) ω ∈ Xset) :
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, t₀ ≤ t → ‖Y t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
    (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
      (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖Y t ω‖) atTop ≤
      ((c / p : ℝ) : EReal)) ∧
    (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Tendsto (fun t : ℝ≥0 ↦ Y t ω) atTop (𝓝 0)) := by
  have hbase := mao_stochastic_lyapunov_stability hY hV hp hε hV_lower hLV hY_mem
  have henv : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
      ∀ t : ℝ≥0, t₀ ≤ t → ‖Y t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ)) := by
    filter_upwards [hbase.1] with ω ⟨M₀, hM₀_pos, hM₀⟩
    refine ⟨M₀ * Real.exp (-(c / p) * (t₀ : ℝ)),
      mul_pos hM₀_pos (Real.exp_pos _), fun t ht ↦ ?_⟩
    have hsub := hM₀ (t - t₀)
    rw [add_tsub_cancel_of_le ht] at hsub
    refine hsub.trans_eq ?_
    rw [NNReal.coe_sub ht, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨henv, ?_, ?_⟩
  · filter_upwards [henv] with ω ⟨M, hM_pos, hM⟩
    have hlog_bd : ∀ᶠ t : ℝ≥0 in atTop, (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖Y t ω‖ ≤
          (((t : ℝ)⁻¹ * Real.log M + c / p : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
      have ht_ge_t0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
      have ht_ge_1 : (1 : ℝ≥0) ≤ t := le_trans (le_max_right _ _) ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht_ge_1)
      calc (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖Y t ω‖
          ≤ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog (M * Real.exp ((c / p) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (erealLog_mono (hM t ht_ge_t0))
              (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht_pos.le))
        _ = (((t : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log M + (c / p) * (t : ℝ) : ℝ) : EReal) := by
            rw [erealLog_of_pos (mul_pos hM_pos (Real.exp_pos _)),
              Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ = (((t : ℝ)⁻¹ * Real.log M + c / p : ℝ) : EReal) := by
            rw [← EReal.coe_mul]; congr 1; field_simp
    exact (Filter.limsup_le_limsup hlog_bd).trans_eq (EReal.tendsto_coe.mpr <| by
      simpa using ((tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).mul_const
        (Real.log M)).add tendsto_const_nhds).limsup_eq
  · intro hc
    filter_upwards [hbase.2.2 hc] with ω hlim
    rw [tendsto_atTop'] at hlim ⊢
    intro s hs
    obtain ⟨a, ha⟩ := hlim s hs
    refine ⟨t₀ + a, fun t ht ↦ ?_⟩
    have hta : a ≤ t - t₀ := le_tsub_of_add_le_left ht
    have h0 : t₀ ≤ t := le_trans le_self_add ht
    simpa [add_tsub_cancel_of_le h0] using ha (t - t₀) hta

/-- At an equilibrium `0` with `u 0 = 0`, any nonnegative Lyapunov potential satisfying
`ℒ_u V(0) ≤ c V(0)` with `c < 0` automatically vanishes at `0`. -/
theorem lyapunov_potential_zero_at_equilibrium {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hc : c < 0) (hV_nn : 0 ≤ V 0)
    (hLV0 : derivativeOperator f g u V 0 ≤ c * V 0) : V 0 = 0 := by
  rw [derivativeOperator_zero_at_equilibrium V hEq hu0] at hLV0
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hc.le hV_nn]

end ExponentialStability

/-! ### 4. Example 1: Exponential martingale / geometric Brownian motion (`Section 3.2`) -/

section GeomBrownianExample

/-- One-dimensional geometric Brownian motion `t ↦ x₀ * exp((a - b²/2)t + b W_t)` embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
def geomBrownianProcess (a b x₀ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦
    x₀ * Real.exp ((a - b ^ 2 / 2) * (t : ℝ) + b * multiWienerCoord 0 t ω)

/-- Function-level unfolding lemma for `geomBrownianProcess`. -/
theorem geomBrownianProcess_def (a b x₀ : ℝ) :
    geomBrownianProcess a b x₀ = fun (t : ℝ≥0) ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦
      x₀ * Real.exp ((a - b ^ 2 / 2) * (t : ℝ) + b * multiWienerCoord 0 t ω) := by
  ext (t : ℝ≥0) ω i; rw [geomBrownianProcess]

/-- Pointwise coordinate evaluation lemma for `geomBrownianProcess`. -/
@[simp, grind =] theorem geomBrownianProcess_apply (a b x₀ : ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 1)) (i : Fin 1) : geomBrownianProcess a b x₀ t ω i =
      x₀ * Real.exp ((a - b ^ 2 / 2) * (t : ℝ) + b * multiWienerCoord 0 t ω) := by
  rw [geomBrownianProcess]; rfl

/-- Geometric Brownian motion solves the 1D linear controlled SDE `dx = a x dt + b x dB_t`. -/
theorem isControlledSDESolution_geomBrownianProcess (a b x₀ : ℝ) :
    IsControlledSDESolution (fun x : EuclideanSpace ℝ (Fin 1) ↦ a • x) 0
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ ↦ b * x 0)
      (fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ x₀)
      (geomBrownianProcess a b x₀) := by
  classical
  let ℱ := multiWienerFiltration (Fin 1)
  rw [isControlledSDESolution_iff]
  have hc (ω : MultiWienerSpace (Fin 1)) : Continuous fun t : ℝ≥0 ↦
      x₀ * Real.exp ((a - b ^ 2 / 2) * (t : ℝ) + b * multiWienerCoord 0 t ω) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).add
      (continuous_const.mul (continuous_multiWienerCoord 0 ω))))
  refine ⟨fun ω ↦ ?_, fun i ↦ ?_⟩
  · rw [geomBrownianProcess_def]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ hc ω)
  · fin_cases i
    let F : ℝ → ℝ := fun y ↦ x₀ * Real.exp (b * y)
    have hF : ContDiff ℝ 2 F := contDiff_const.mul (contDiff_id.const_smul b |>.exp)
    have hd1 (y : ℝ) : deriv F y = b * F y := by
      simpa [F, mul_comm, mul_assoc, mul_left_comm] using
        (((hasDerivAt_id y).const_mul b).exp.const_mul x₀).deriv
    have hd2 (y : ℝ) : deriv (deriv F) y = b ^ 2 * F y := by
      rw [show deriv F = fun z ↦ b * F z from funext hd1]
      simpa [F, mul_comm, mul_assoc, mul_left_comm, sq] using
        ((((hasDerivAt_id y).const_mul b).exp.const_mul x₀).const_mul b).deriv
    have h_pred : IsStronglyPredictable ℱ (fun t ω ↦ geomBrownianProcess a b x₀ t ω 0) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ by
        simp only [geomBrownianProcess_apply]
        let : MeasurableSpace (MultiWienerSpace (Fin 1)) := ℱ t
        exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.add
          (continuous_const.mul continuous_id)))).measurable.stronglyMeasurable.comp_measurable
          (adapted_multiWienerCoord 0 t)) fun ω ↦ by
        simpa only [geomBrownianProcess_apply] using hc ω
    refine (((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) 0).comp_contDiff
      hF).exp_mul (a - b ^ 2 / 2)).congr_ae h_pred
      (by convert h_pred.const_mul a using 2; simp [smul_eq_mul])
      (fun k ↦ by fin_cases k; simpa only [Matrix.of_apply] using h_pred.const_mul b) ?_ ?_ ?_ ?_
    · filter_upwards with ω t; dsimp only [F]
      rw [geomBrownianProcess_apply, mul_left_comm, ← Real.exp_add]
    · filter_upwards with ω; simp [F]
    · intro _; filter_upwards with ω; refine .of_forall fun s ↦ ?_
      simp only [hd1, hd2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_true,
        one_pow, mul_one, mul_zero, controlledDrift_zero]
      have hsm : (a • geomBrownianProcess a b x₀ s ω).ofLp ⟨0, by omega⟩ =
          a * geomBrownianProcess a b x₀ s ω 0 := rfl
      dsimp only [F]; rw [hsm, geomBrownianProcess_apply, Real.exp_add]; ring
    · intro k _; fin_cases k; filter_upwards with ω; refine .of_forall fun s ↦ ?_
      simp [Matrix.of_apply, geomBrownianProcess_apply, hd1, F, Real.exp_add]; ring

/-- Generator identity for `V x = (1 / 2) * ‖x‖²` under the 1D linear SDE `dx = a x dt + b x dB_t`,
together with exponential convergence to `0` when `a < 0` and `|a| > b² / 2`. -/
theorem geomBrownian_lyapunov_generator (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    derivativeOperator (fun y : EuclideanSpace ℝ (Fin 1) ↦ a • y)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of (fun (_ _ : Fin 1) ↦ b * y 0)) 0 V x =
      2 * (a + b ^ 2 / 2) * V x := by
  intro V
  have hgrad : ∇ V x = x := by
    simpa [V, one_div] using (TauCeti.gradient_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x)
  have hhess : hessianMatrix V x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hfn : fderiv ℝ V = ⇑(innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))) := by
      ext y z
      have hdiff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) y :=
        (contDiff_norm_sq ℝ (n := (2 : ℕ)) (E := EuclideanSpace ℝ (Fin 1))).differentiable
          (by norm_num) y
      rw [show V = (1 / 2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2 from rfl,
        fderiv_const_smul hdiff (1 / 2 : ℝ), fderiv_norm_sq_apply]; simp [innerSL_apply_apply]
    ext i j; fin_cases i; fin_cases j
    rw [hessianMatrix_apply, hfn, ContinuousLinearMap.fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_single_left]; simp
  rw [derivativeOperator_apply, controlledDrift_zero, hgrad, hhess]
  simp only [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.mul_one,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, V]
  have hnorm : ‖x‖ ^ 2 = x 0 * x 0 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  change (a • x).ofLp 0 * x.ofLp 0 + (1 / 2 : ℝ) * ((b * x.ofLp 0) * (b * x.ofLp 0)) =
    2 * (a + b ^ 2 / 2) * ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  rw [show (a • x).ofLp 0 = a * x.ofLp 0 from rfl, hnorm]; ring

/-- Under `a < 0` and `|a| > (1 / 2) * b ^ 2`, `geomBrownianProcess a b x₀ t → 0` as `t → ∞` a.s. -/
theorem geomBrownian_tendsto_zero {a b : ℝ} (x₀ : ℝ) (ha : a < 0)
    (hstab : (1 / 2 : ℝ) * b ^ 2 < |a|) : ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
      Tendsto (fun t : ℝ≥0 ↦ geomBrownianProcess a b x₀ t ω) atTop (𝓝 0) :=
  (mao_stochastic_lyapunov_stability (Xset := Set.univ)
    (isControlledSDESolution_geomBrownianProcess a b x₀)
    (contDiff_const.mul (contDiff_norm_sq ℝ))
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun x _ ↦ by norm_cast) (fun x _ ↦ (geomBrownian_lyapunov_generator a b x).le)
    (.of_forall fun _ _ ↦ trivial)).2.2 (by rw [abs_of_neg ha] at hstab; linarith)

/-- For `0 < x₀`, `b ≠ 0`, `0 < t`, and every `M > 0`, `geomBrownianProcess` exceeds `M` at time `t`
with strictly positive probability. -/
theorem geomBrownian_prob_gt_pos {a b x₀ : ℝ} (hx₀ : 0 < x₀) (hb : b ≠ 0) {t : ℝ≥0} (ht : 0 < t)
    {M : ℝ} (hM : 0 < M) :
    0 < multiWienerMeasure (Fin 1) {ω | M < geomBrownianProcess a b x₀ t ω 0} := by
  let c := (Real.log (M / x₀) - (a - b ^ 2 / 2) * (t : ℝ)) / b
  have hlaw : HasLaw (fun ω ↦ multiWienerCoord (κ := Fin 1) 0 t ω) (gaussianReal 0 t)
      (multiWienerMeasure (Fin 1)) := by
    have h := hasLaw_sub_multiWienerCoord (κ := Fin 1) (0 : Fin 1) (bot_le : (0 : ℝ≥0) ≤ t)
    have h0 : (multiWienerCoord (κ := Fin 1) 0 t - multiWienerCoord (κ := Fin 1) 0 ⊥) =
        fun ω ↦ multiWienerCoord (κ := Fin 1) 0 t ω := by
      ext ω; exact sub_eq_self.mpr (by simp [multiWienerCoord_zero])
    change HasLaw _ (gaussianReal 0 (t - 0)) _ at h; rwa [h0, tsub_zero] at h
  have hbc : b * c = Real.log (M / x₀) - (a - b ^ 2 / 2) * (t : ℝ) := by dsimp only [c]; field_simp
  let l : EReal := if b < 0 then ⊥ else (c : EReal)
  let r : EReal := if b < 0 then (c : EReal) else ⊤
  have hlr : l < r := by dsimp only [l, r]; split_ifs <;> simp [EReal.bot_lt_coe, EReal.coe_lt_top]
  have hsub : (fun ω ↦ multiWienerCoord (κ := Fin 1) 0 t ω) ⁻¹' (Real.toEReal ⁻¹' Set.Ioo l r) ⊆
      {ω | M < geomBrownianProcess a b x₀ t ω 0} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioo] at hω
    have hmul : b * c < b * multiWienerCoord 0 t ω := by
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · have hr : r = (c : EReal) := by dsimp [r]; rw [ite_eq_left hb_neg]
        exact mul_lt_mul_of_neg_left (EReal.coe_lt_coe_iff.mp (hr ▸ hω.2)) hb_neg
      · have hl : l = (c : EReal) := by dsimp [l]; rw [ite_eq_right hb_pos.not_gt]
        exact mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp (hl ▸ hω.1)) hb_pos
    rw [mem_ofPred_eq, geomBrownianProcess_apply, ← div_lt_iff₀' hx₀,
      ← Real.log_lt_iff_lt_exp (div_pos hM hx₀)]; linarith
  have hm := (adapted_multiWienerCoord (κ := Fin 1) 0 t).mono ((multiWienerFiltration (Fin 1)).le t)
    le_rfl
  refine (gaussianReal_preimage_Ioo_pos 0 ht.ne' hlr).trans_le ?_
  rw [← hlaw.map_eq, Measure.map_apply hm (measurableSet_Ioo.preimage measurable_coe_real_ereal)]
  exact measure_mono hsub

end GeomBrownianExample
end
end Papers.arxiv_2405_11406
end
