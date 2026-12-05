module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Defs
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stochastic Process Equilibration, Difference-Equation Reductions, and RDE-to-SCM Commutation

Formalizes Section 2.2 (difference-equation types and SDE non-equilibration remark) and Appendix
A.1–A.4 (`\label{thm:sdetodistribution}` footnote 2) of `arXiv:2410.10502v1`:

1. **Strong and weak equilibration (`appendices/A-difference-equations.tex`, §A.2)**:
   `StronglyEquilibrates`, `stronglyEquilibrates_iff_measure_limsup_eq_zero`,
   `stronglyEquilibrates_iff_limsup_eq_zero`, `WeaklyEquilibrates`, and
   `stronglyEquilibrates_implies_weaklyEquilibrates`.
2. **First-order linear RDE example (`\label{ex:rde}`, §A.1–A.2)**: `scalarLinearRDE`, closed
   form `scalarLinearRDE_eq`, and sharp equilibration `tendsto_scalarLinearRDE_of_abs_lt_one`
   under `|a ω| < 1`.
3. **SDE non-equilibration (`02-preliminaries.tex:96`, `A-difference-equations.tex:73–75`)**:
   `MarkovSDE.step`, `MarkovSDE.IsSolution`, and
   `MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates` via the second Borel--Cantelli lemma.
4. **Difference equations and RDE-to-SCM mapping (`02-preliminaries.tex:79-80`, §A.1–A.3)**:
   `OrdinaryDiffEq`, `FinOrdinaryDiffEq`, `RandomDiffEq.fiberODE`, sample-path ODE convergence
   equivalence (`RandomDiffEq.stronglyEquilibrates_iff_ae_fiberODE_tendsto`),
   `RandomDiffEq.toCausalEquations`, `MarkovRDE.toCausalEquations`,
   `MarkovRDE.doSingle_toCausalEquations`, `MarkovRDE.diagram_commutes`, and contractive
   commutation `MarkovRDE.diagram_commutes_of_contractive`.

## Main declarations

- `Papers.arxiv_2410_10502.StronglyEquilibrates`,
  `Papers.arxiv_2410_10502.WeaklyEquilibrates`
- `Papers.arxiv_2410_10502.scalarLinearRDE`,
  `Papers.arxiv_2410_10502.tendsto_scalarLinearRDE_of_abs_lt_one`
- `Papers.arxiv_2410_10502.MarkovSDE.step`, `Papers.arxiv_2410_10502.MarkovSDE.IsSolution`,
  `Papers.arxiv_2410_10502.MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates`
- `Papers.arxiv_2410_10502.OrdinaryDiffEq`, `Papers.arxiv_2410_10502.RandomDiffEq.fiberODE`,
  `Papers.arxiv_2410_10502.RandomDiffEq.toCausalEquations`,
  `Papers.arxiv_2410_10502.MarkovRDE.diagram_commutes`,
  `Papers.arxiv_2410_10502.MarkovRDE.diagram_commutes_of_contractive`

## Source correspondence

- `Sections/02-preliminaries.tex`: Section 2.2 (difference-equation
  types and SDE remark).
- `appendices/A-difference-equations.tex`: Sections A.1–A.3
  (`\label{ex:rde}`, and
  `\label{fig:simple_diagram_commutes}`).

## Formalization Notes

Example 2 of `appendices/A-difference-equations.tex` (line 78) states `a(ω) < 1` instead of
`|a(ω)| < 1`; `tendsto_scalarLinearRDE_of_abs_lt_one` formalizes the sharp condition `|a ω| < 1`
(see `Errata.lean` for the diverging counterexample at `a = -2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Papers.arxiv_2410_10502

namespace Papers.arxiv_2410_10502

/-! ### 1. Strong and Weak Equilibration -/

section Equilibration

/-- A stochastic process `X` strongly equilibrates to `Xinf` under `P` if `X t ω → Xinf ω`
almost surely as `t → ∞` (`appendices/A-difference-equations.tex`, Section A.2). -/
def StronglyEquilibrates {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (Xinf : Ω → E) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (Xinf ω))

lemma stronglyEquilibrates_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (Xinf : Ω → E) :
    StronglyEquilibrates P X Xinf ↔ ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (Xinf ω)) :=
  Iff.rfl

/-- Strong equilibration is equivalent to the `limsup` exceedance events having measure zero
for every positive threshold `ε` (`appendices/A-difference-equations.tex`, line 61). -/
theorem stronglyEquilibrates_iff_measure_limsup_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) (Xinf : Ω → E) :
    StronglyEquilibrates P X Xinf ↔
      ∀ ε > 0, P (⋂ N : ℕ, ⋃ t ≥ N, {ω | ε < ‖X t ω - Xinf ω‖}) = 0 := by
  constructor
  · intro heq ε hε
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 heq)
    intro hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    obtain ⟨t, ht, hgt⟩ := by simpa only [mem_iUnion, exists_prop] using mem_iInter.1 hω N
    have hlt : ‖X t ω - Xinf ω‖ < ε := by simpa [dist_eq_norm] using hN t ht
    change ε < ‖X t ω - Xinf ω‖ at hgt; linarith
  · intro hnull
    rw [stronglyEquilibrates_def, ae_iff]
    have hbad : {ω | ¬ Tendsto (fun t ↦ X t ω) atTop (𝓝 (Xinf ω))} ⊆
        ⋃ k : ℕ, ⋂ N : ℕ, ⋃ t ≥ N, {ω | 1 / ((k : ℝ) + 1) < ‖X t ω - Xinf ω‖} := by
      intro ω hω; by_contra hmem
      simp only [mem_iUnion, mem_iInter, not_exists, not_forall] at hmem
      apply hω; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := hmem k
      refine ⟨N, fun t ht ↦ ?_⟩; rw [dist_eq_norm]
      exact (not_lt.1 (by simpa [mem_iUnion, exists_prop] using fun h ↦ hN t ht h)).trans_lt hk
    exact measure_mono_null hbad
      (measure_iUnion_null fun k ↦ hnull (1 / ((k : ℝ) + 1)) (by positivity))

/-- `Filter.limsup` formulation of `stronglyEquilibrates_iff_measure_limsup_eq_zero`. -/
theorem stronglyEquilibrates_iff_limsup_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) (Xinf : Ω → E) :
    StronglyEquilibrates P X Xinf ↔
      ∀ ε > 0, P (limsup (fun t ↦ {ω | ε < ‖X t ω - Xinf ω‖}) atTop) = 0 := by
  simpa only [Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion] using
    stronglyEquilibrates_iff_measure_limsup_eq_zero P X Xinf

/-- A stochastic process `X` weakly equilibrates to `Xinf` if `X t` converges in distribution to
`Xinf` (`appendices/A-difference-equations.tex`, line 67). -/
def WeaklyEquilibrates {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (Xinf : Ω' → E) : Prop :=
  TendstoInDistribution X atTop Xinf (fun _ ↦ P) P'

lemma weaklyEquilibrates_def {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (Xinf : Ω' → E) :
    WeaklyEquilibrates P P' X Xinf ↔ TendstoInDistribution X atTop Xinf (fun _ ↦ P) P' :=
  Iff.rfl

/-- Almost sure equilibration implies weak equilibration (`appendices/A-difference-equations.tex`,
line 69). -/
theorem stronglyEquilibrates_implies_weaklyEquilibrates {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Xinf : Ω → E}
    (hX : ∀ t, AEMeasurable (X t) P) (hXinf : AEMeasurable Xinf P)
    (heq : StronglyEquilibrates P X Xinf) : WeaklyEquilibrates P P X Xinf :=
  tendstoInDistribution_of_ae_tendsto hX hXinf heq

end Equilibration

/-! ### 2. First-Order Scalar Linear RDE Example -/

section ScalarLinearRDE

/-- First-order scalar linear random difference equation `X (t + 1) ω = a ω * X t ω + b ω`
starting from `X 0 = X₀` (`appendices/A-difference-equations.tex`, Example `\ref{ex:rde}`). -/
def scalarLinearRDE {Ω : Type*} (a b X₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => X₀ ω
  | t + 1, ω => a ω * scalarLinearRDE a b X₀ t ω + b ω

@[simp] lemma scalarLinearRDE_zero {Ω : Type*} (a b X₀ : Ω → ℝ) (ω : Ω) :
    scalarLinearRDE a b X₀ 0 ω = X₀ ω := rfl

@[simp] lemma scalarLinearRDE_succ {Ω : Type*} (a b X₀ : Ω → ℝ) (t : ℕ) (ω : Ω) :
    scalarLinearRDE a b X₀ (t + 1) ω = a ω * scalarLinearRDE a b X₀ t ω + b ω := rfl

/-- Closed-form solution of `scalarLinearRDE` (`appendices/A-difference-equations.tex`, line 53). -/
theorem scalarLinearRDE_eq {Ω : Type*} (a b X₀ : Ω → ℝ) (t : ℕ) (ω : Ω) :
    scalarLinearRDE a b X₀ t ω = a ω ^ t * X₀ ω + b ω * ∑ i ∈ Finset.range t, a ω ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [scalarLinearRDE_succ, ih, Finset.sum_range_succ', pow_zero, mul_add, mul_add,
        ← mul_assoc, ← pow_succ', mul_left_comm, Finset.mul_sum]
      simp_rw [← pow_succ']; ring

/-- Repaired equilibration of `scalarLinearRDE`: when `|a ω| < 1` almost surely, `scalarLinearRDE`
converges almost surely to `b ω / (1 - a ω)` (`appendices/A-difference-equations.tex`, lines 77–82).
-/
theorem tendsto_scalarLinearRDE_of_abs_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b X₀ : Ω → ℝ} (ha : ∀ᵐ ω ∂P, |a ω| < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ scalarLinearRDE a b X₀ t ω) atTop (𝓝 (b ω / (1 - a ω))) := by
  filter_upwards [ha] with ω hω
  simp_rw [scalarLinearRDE_eq]
  have hpow : Tendsto (fun t ↦ a ω ^ t * X₀ ω) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hω).mul_const (X₀ ω)
  have hsum : Tendsto (fun t ↦ b ω * ∑ i ∈ Finset.range t, a ω ^ i) atTop
      (𝓝 (b ω / (1 - a ω))) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_abs_lt_one hω).tendsto_sum_nat.const_mul (b ω)
  simpa only [zero_add] using hpow.add hsum

/-- `StronglyEquilibrates` wrapper for `tendsto_scalarLinearRDE_of_abs_lt_one`. -/
theorem stronglyEquilibrates_scalarLinearRDE_of_abs_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b X₀ : Ω → ℝ} (ha : ∀ᵐ ω ∂P, |a ω| < 1) :
    StronglyEquilibrates P (scalarLinearRDE a b X₀) (fun ω ↦ b ω / (1 - a ω)) :=
  tendsto_scalarLinearRDE_of_abs_lt_one ha

end ScalarLinearRDE

/-! ### 3. SDE Non-Equilibration Under Non-Degenerate White Noise -/

section SDENonEquilibration

/-- Deterministic/noise transition map `(x, e) ↦ f x + g x ⊙ e` of a `MarkovSDE`. -/
def MarkovSDE.step {ι : Type*} (S : MarkovSDE ι) (x e : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  S.drift x + S.diffusion x ⊙ e

lemma MarkovSDE.step_def {ι : Type*} (S : MarkovSDE ι) (x e : EuclideanSpace ℝ ι) :
    S.step x e = S.drift x + S.diffusion x ⊙ e := rfl

@[simp] lemma MarkovSDE.step_apply {ι : Type*} (S : MarkovSDE ι) (x e : EuclideanSpace ℝ ι)
    (i : ι) : S.step x e i = S.drift x i + S.diffusion x i * e i := rfl

/-- Sample-path solution of a first-order Markovian SDE (`02-preliminaries.tex`, Eq. `(1)`). -/
def MarkovSDE.IsSolution {ι : Type*} (S : MarkovSDE ι) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X ε : ℕ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω = S.drift (X t ω) + S.diffusion (X t ω) ⊙ ε (t + 1) ω

lemma MarkovSDE.isSolution_def {ι : Type*} (S : MarkovSDE ι) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X ε : ℕ → Ω → EuclideanSpace ℝ ι) :
    S.IsSolution P X ε ↔
      ∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω = S.drift (X t ω) + S.diffusion (X t ω) ⊙ ε (t + 1) ω :=
  Iff.rfl

private lemma exists_pos_measure_gt_and_lt_of_centered_cov_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hcov : 0 < cov[Y, Y; P]) :
    ∃ δ > 0, 0 < P {ω | δ < Y ω} ∧ 0 < P {ω | Y ω < -δ} := by
  have hint : Integrable Y P := hY.integrable one_le_two
  have hpos_of : ∀ Z : Ω → ℝ, Integrable Z P → ∫ ω, Z ω ∂P = 0 →
      cov[Z, Z; P] ≠ 0 → ∃ n : ℕ, 0 < P {ω | 1 / ((n : ℝ) + 1) < Z ω} := by
    intro Z hZ hZm hZc
    have h0pos : 0 < P {ω | 0 < Z ω} := by
      rw [pos_iff_ne_zero]; intro h0
      have hle : ∀ᵐ ω ∂P, 0 ≤ -Z ω := by rw [ae_iff]; simpa [not_le] using h0
      have h0' : (-Z) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hle hZ.neg).1 (by rw [integral_neg, hZm, neg_zero])
      have hZ0 : Z =ᵐ[P] 0 := h0'.mono fun ω h ↦ by simpa using congrArg Neg.neg h
      rw [TauCeti.covariance_congr_ae hZ0 hZ0] at hZc; exact hZc (by simp)
    by_contra h; push Not at h
    have hsub : {ω | 0 < Z ω} ⊆ ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < Z ω} := fun ω hω ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < Z ω from hω); exact mem_iUnion.2 ⟨n, hn⟩
    exact h0pos.ne'
      (measure_mono_null hsub (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h n)))
  obtain ⟨n₁, hn₁⟩ := hpos_of Y hint hmean hcov.ne'
  obtain ⟨n₂, hn₂⟩ := hpos_of (-Y) hint.neg
    (by change ∫ ω, -Y ω ∂P = 0; rw [integral_neg, hmean, neg_zero])
    (by simpa [covariance_neg_left, covariance_neg_right] using hcov.ne')
  refine ⟨min (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1)), lt_min (by positivity) (by positivity),
    hn₁.trans_le (measure_mono fun ω (hω : 1 / ((n₁ : ℝ) + 1) < Y ω) ↦
      (min_le_left _ _).trans_lt hω),
    hn₂.trans_le (measure_mono fun ω (hω : 1 / ((n₂ : ℝ) + 1) < -Y ω) ↦ ?_)⟩
  change Y ω < -min (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))
  linarith [min_le_right (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))]

private lemma ae_frequently_mem_of_iIndepFun_identDistrib {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → E}
    (hind : iIndepFun ε P) (hident : ∀ t : ℕ, IdentDistrib (ε t) (ε 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hBpos : 0 < P.map (ε 0) B) :
    ∀ᵐ ω ∂P, ∃ᶠ t in atTop, ε (t + 1) ω ∈ B := by
  let ε' : ℕ → Ω → E := fun t ↦ (hident t).aemeasurable_fst.mk (ε t)
  have hε'_meas : ∀ t, Measurable (ε' t) := fun t ↦ (hident t).aemeasurable_fst.measurable_mk
  have hε'_ae : ∀ t, ε' t =ᵐ[P] ε t := fun t ↦ (hident t).aemeasurable_fst.ae_eq_mk.symm
  have hind' : iIndepFun (fun t ↦ ε' (t + 1)) P :=
    (hind.congr (fun t ↦ (hε'_ae t).symm)).precomp Nat.succ_injective
  let s : ℕ → Set Ω := fun t ↦ ε' (t + 1) ⁻¹' B
  have hsm : ∀ t, MeasurableSet (s t) := fun t ↦ (hε'_meas (t + 1)) hB
  have hs_ind : iIndepSet s P := (iIndepSet_iff_meas_biInter hsm).2 fun S ↦ by
    simpa only [s] using hind'.measure_inter_preimage_eq_mul S fun t _ ↦ hB
  have hs_top : (∑' t : ℕ, P (s t)) = ∞ := by
    have hs_meas (t : ℕ) : P (s t) = P.map (ε 0) B := by
      rw [← Measure.map_apply (hε'_meas (t + 1)) hB,
        (Measure.map_congr (hε'_ae (t + 1))).trans (hident (t + 1)).map_eq]
    simp_rw [hs_meas]; exact ENNReal.tsum_const_eq_top_of_ne_zero hBpos.ne'
  have hlim_meas : MeasurableSet (limsup s atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun t ↦ .iUnion fun _ ↦ hsm t
  have hmem : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_iff]; change P (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_zero_iff hlim_meas, measure_limsup_eq_one hsm hs_ind hs_top]
  filter_upwards [hmem, ae_all_iff.2 fun t ↦ hε'_ae (t + 1)] with ω hω h_eq
  exact (mem_limsup_iff_frequently_mem.1 hω).mono fun t ht ↦ by rwa [← h_eq t]

/-- **SDE non-equilibration (`02-preliminaries.tex`, line 96;
`appendices/A-difference-equations.tex`, lines 73–75).** If a Markovian SDE driven by centered
i.i.d. `L²` noise strongly equilibrates to `Xinf` and `S.drift, S.diffusion` are continuous, then
for any coordinate `i` with positive innovation variance
`0 < cov[fun ω ↦ ε 0 ω i, fun ω ↦ ε 0 ω i; P]`, we have `S.diffusion (Xinf ω) i = 0` a.s. -/
theorem MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates_of_iIndepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (S : MarkovSDE ι) (P : Measure Ω) [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → EuclideanSpace ℝ ι} {Xinf : Ω → EuclideanSpace ℝ ι}
    (hdrift : Continuous S.drift) (hdiff : Continuous S.diffusion)
    (hind : iIndepFun ε P) (hident : ∀ t : ℕ, IdentDistrib (ε t) (ε 0) P P)
    (hL2 : MemLp (ε 0) 2 P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hsol : S.IsSolution P X ε) (heq : StronglyEquilibrates P X Xinf)
    (i : ι) (hcov : 0 < cov[fun ω ↦ ε 0 ω i, fun ω ↦ ε 0 ω i; P]) :
    ∀ᵐ ω ∂P, S.diffusion (Xinf ω) i = 0 := by
  have hpi : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hmeani : ∫ ω, ε 0 ω i ∂P = 0 := by
    have heq0 : ∫ ω, ε 0 ω i ∂P = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, ε 0 ω ∂P) := by
      simpa only [PiLp.proj_apply] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hL2.integrable one_le_two)
    rw [heq0, hmean, map_zero]
  obtain ⟨δ, hδ, hpos_hi, hpos_lo⟩ := exists_pos_measure_gt_and_lt_of_centered_cov_pos
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hL2) hmeani hcov
  have hB1 : MeasurableSet {z : EuclideanSpace ℝ ι | δ < z i} :=
    (isOpen_lt continuous_const hpi).measurableSet
  have hB2 : MeasurableSet {z : EuclideanSpace ℝ ι | z i < -δ} :=
    (isOpen_lt hpi continuous_const).measurableSet
  have hm0 : AEMeasurable (ε 0) P := (hident 0).aemeasurable_fst
  have hfreq_hi := ae_frequently_mem_of_iIndepFun_identDistrib hind hident hB1
    (by rwa [Measure.map_apply_of_aemeasurable hm0 hB1])
  have hfreq_lo := ae_frequently_mem_of_iIndepFun_identDistrib hind hident hB2
    (by rwa [Measure.map_apply_of_aemeasurable hm0 hB2])
  filter_upwards [heq, ae_all_iff.2 hsol, hfreq_hi, hfreq_lo] with ω hlim hpath hhi hlo
  by_contra hne
  have hg_lim : Tendsto (fun t ↦ S.diffusion (X t ω) i) atTop (𝓝 (S.diffusion (Xinf ω) i)) :=
    ((hpi.comp hdiff).tendsto (Xinf ω)).comp hlim
  have hprod_lim : Tendsto (fun t ↦ S.diffusion (X t ω) i * ε (t + 1) ω i) atTop
      (𝓝 (Xinf ω i - S.drift (Xinf ω) i)) := by
    have hsub : (fun t ↦ S.diffusion (X t ω) i * ε (t + 1) ω i) =
        fun t ↦ X (t + 1) ω i - S.drift (X t ω) i := by
      ext t; have ht := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hpath t)
      simp only [PiLp.add_apply, hadamard_apply] at ht; linarith
    rw [hsub]
    exact ((hpi.tendsto (Xinf ω)).comp (hlim.comp (tendsto_add_atTop_nat 1))).sub
      (((hpi.comp hdrift).tendsto (Xinf ω)).comp hlim)
  have hε_lim : Tendsto (fun t ↦ ε (t + 1) ω i) atTop
      (𝓝 ((Xinf ω i - S.drift (Xinf ω) i) / S.diffusion (Xinf ω) i)) := by
    refine (hprod_lim.div hg_lim hne).congr' ((hg_lim.eventually_ne hne).mono fun t ht ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [ht]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε_lim δ hδ
  obtain ⟨t₁, ht₁, hgt⟩ := hhi.forall_exists_of_atTop N
  obtain ⟨t₂, ht₂, hlt⟩ := hlo.forall_exists_of_atTop N
  have hb₁ : |ε (t₁ + 1) ω i - (Xinf ω i - S.drift (Xinf ω) i) / S.diffusion (Xinf ω) i| < δ := by
    simpa [Real.dist_eq] using hN t₁ ht₁
  have hb₂ : |ε (t₂ + 1) ω i - (Xinf ω i - S.drift (Xinf ω) i) / S.diffusion (Xinf ω) i| < δ := by
    simpa [Real.dist_eq] using hN t₂ ht₂
  rw [abs_sub_lt_iff] at hb₁ hb₂; linarith

/-- Strong equilibration of a Markovian SDE driven by `IsIIDWhiteNoise` forces `S.diffusion` to
vanish at `Xinf` along every positive-variance coordinate (`0 < covE i i`). -/
theorem MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (S : MarkovSDE ι) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Xinf : Ω → EuclideanSpace ℝ ι}
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ}
    (hdrift : Continuous S.drift) (hdiff : Continuous S.diffusion)
    (hε : IsIIDWhiteNoise ε covE P) (hsol : S.IsSolution P X (fun t : ℕ ↦ ε t))
    (heq : StronglyEquilibrates P X Xinf) (i : ι) (hcov : 0 < covE i i) :
    ∀ᵐ ω ∂P, S.diffusion (Xinf ω) i = 0 := by
  rcases hε with ⟨hind, hident, hL2, hmean, hcov0⟩
  have hpi : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hcov_eq : cov[fun ω ↦ ε 0 ω i, fun ω ↦ ε 0 ω i; P] = covE i i := by
    have hc : cov[fun ω ↦ ε 0 ω i, fun ω ↦ ε 0 ω i; P] =
        cov[fun z : EuclideanSpace ℝ ι ↦ z i, fun z ↦ z i; P.map (ε 0)] := by
      rw [covariance_map_fun hpi.aestronglyMeasurable hpi.aestronglyMeasurable
        (hident 0).aemeasurable_fst]
    rw [hc, ← TauCeti.covMatrix_apply, hcov0]
  exact S.diffusion_eq_zero_of_stronglyEquilibrates_of_iIndepFun P (ε := fun t : ℕ ↦ ε t)
    hdrift hdiff (hind.precomp Nat.cast_injective) (fun t ↦ hident t) hL2 hmean hsol heq i
    (hcov_eq.symm ▸ hcov)

/-- Vector form of `MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates` when every coordinate of
`covE` has positive variance. -/
theorem MarkovSDE.diffusion_eq_zero_of_stronglyEquilibrates_all {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (S : MarkovSDE ι) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Xinf : Ω → EuclideanSpace ℝ ι}
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ}
    (hdrift : Continuous S.drift) (hdiff : Continuous S.diffusion)
    (hε : IsIIDWhiteNoise ε covE P) (hsol : S.IsSolution P X (fun t : ℕ ↦ ε t))
    (heq : StronglyEquilibrates P X Xinf) (hcov : ∀ i : ι, 0 < covE i i) :
    ∀ᵐ ω ∂P, S.diffusion (Xinf ω) = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦
    S.diffusion_eq_zero_of_stronglyEquilibrates P hdrift hdiff hε hsol heq i (hcov i)] with ω hω
  ext i; exact hω i

end SDENonEquilibration

/-! ### 4. Ordinary Difference Equations, Sample-Path Equivalence, and RDE-to-SCM Commutation -/

section RDEtoSCM

/-- Arbitrary-memory ordinary difference equation (ODE) `x_t = f(x_{< t})`
(`02-preliminaries.tex`, lines 79–80; `appendices/A-difference-equations.tex`, §A.1). -/
@[ext]
structure OrdinaryDiffEq (ι : Type*) where
  /-- Deterministic past-to-state transition map `x_{< t} ↦ x_t`. -/
  step : (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι

/-- Deterministic solution of an `OrdinaryDiffEq` starting from `t ≥ 1`. -/
def OrdinaryDiffEq.IsSolution {ι : Type*} (D : OrdinaryDiffEq ι)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, x (t + 1) = D.step fun k ↦ if k ≤ t then x (t - k) else 0

/-- Finite `p`-th-order ordinary difference equation `x_t = f(x_{t-1}, ..., x_{t-p})`
(`appendices/A-difference-equations.tex`, line 24). -/
@[ext]
structure FinOrdinaryDiffEq (ι : Type*) (p : ℕ) where
  /-- Deterministic lag transition map `(x_{t-1}, ..., x_{t-p}) ↦ x_t`. -/
  step : (Fin p → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι

/-- Embed a finite-order `FinOrdinaryDiffEq` into `OrdinaryDiffEq`. -/
def FinOrdinaryDiffEq.toOrdinaryDiffEq {ι : Type*} {p : ℕ} (D : FinOrdinaryDiffEq ι p) :
    OrdinaryDiffEq ι where
  step hist := D.step fun k ↦ hist (k : ℕ)

/-- Deterministic solution of a `p`-th-order `FinOrdinaryDiffEq` starting from `t ≥ 1`. -/
def FinOrdinaryDiffEq.IsSolution {ι : Type*} {p : ℕ} (D : FinOrdinaryDiffEq ι p)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, x (t + 1) = D.step fun k : Fin p ↦ if (k : ℕ) ≤ t then x (t - (k : ℕ)) else 0

theorem FinOrdinaryDiffEq.isSolution_iff_toOrdinaryDiffEq {ι : Type*} {p : ℕ}
    (D : FinOrdinaryDiffEq ι p) (x : ℕ → EuclideanSpace ℝ ι) :
    D.IsSolution x ↔ D.toOrdinaryDiffEq.IsSolution x := Iff.rfl

/-- Pathwise / almost-sure solution of an arbitrary-memory `RandomDiffEq`
(`appendices/A-difference-equations.tex`, Eq. `\label{eq:RDE}`). -/
def RandomDiffEq.IsSolution {ι κ Ω : Type*} [MeasurableSpace Ω] (R : RandomDiffEq ι κ)
    (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ ι) (ε : Ω → EuclideanSpace ℝ κ) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω = R.step (fun k ↦ if k ≤ t then X (t - k) ω else 0) (ε ω)

/-- Fiber ODE obtained by fixing a realization `e = ε(ω)` in a `RandomDiffEq`
(`appendices/A-difference-equations.tex`, Eq. `\label{eq:RDE_sample_path_solution}`). -/
def RandomDiffEq.fiberODE {ι κ : Type*} (R : RandomDiffEq ι κ) (e : EuclideanSpace ℝ κ) :
    OrdinaryDiffEq ι where
  step hist := R.step hist e

/-- A process `X` solves `R` almost surely iff for almost every `ω`, the sample path
`t ↦ X t ω` solves the deterministic fiber ODE `R.fiberODE (ε ω)`
(`appendices/A-difference-equations.tex`, lines 34–41). -/
theorem RandomDiffEq.isSolution_iff_ae_fiberODE {ι κ Ω : Type*} [MeasurableSpace Ω]
    (R : RandomDiffEq ι κ) (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (ε : Ω → EuclideanSpace ℝ κ) :
    R.IsSolution P X ε ↔ ∀ᵐ ω ∂P, (R.fiberODE (ε ω)).IsSolution (fun t ↦ X t ω) :=
  ae_all_iff.symm

/-- Sample-path ODE characterization of strong RDE equilibration
(`appendices/A-difference-equations.tex`, lines 71–72): a solution `X` of `R` strongly
equilibrates to `Xinf` iff for almost every `ω`, the sample path `t ↦ X t ω` solves the fiber
ODE `R.fiberODE (ε ω)` and converges to `Xinf ω`. -/
theorem RandomDiffEq.stronglyEquilibrates_iff_ae_fiberODE_tendsto {ι κ Ω : Type*}
    [MeasurableSpace Ω] (R : RandomDiffEq ι κ) (P : Measure Ω)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Xinf : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ κ} (hsol : R.IsSolution P X ε) :
    StronglyEquilibrates P X Xinf ↔
      ∀ᵐ ω ∂P, (R.fiberODE (ε ω)).IsSolution (fun t ↦ X t ω) ∧
        Tendsto (fun t ↦ X t ω) atTop (𝓝 (Xinf ω)) := by
  have hpath := (R.isSolution_iff_ae_fiberODE P X ε).1 hsol
  exact ⟨fun heq ↦ hpath.and heq, fun h ↦ h.mono fun _ hω ↦ hω.2⟩

/-- Embed a `MarkovRDE` into `RandomDiffEq` using the immediate lag `k = 0`. -/
def MarkovRDE.toRandomDiffEq {ι κ : Type*} (R : MarkovRDE ι κ) : RandomDiffEq ι κ where
  step hist e := R.step (hist 0) e

theorem MarkovRDE.isSolution_iff_toRandomDiffEq {ι κ Ω : Type*} [MeasurableSpace Ω]
    (R : MarkovRDE ι κ) (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (ε : Ω → EuclideanSpace ℝ κ) :
    R.IsSolution P X ε ↔ R.toRandomDiffEq.IsSolution P X ε := by
  change (∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω = R.step (X t ω) (ε ω)) ↔
    (∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω =
      R.toRandomDiffEq.step (fun k ↦ if k ≤ t then X (t - k) ω else 0) (ε ω))
  simp [MarkovRDE.toRandomDiffEq]

/-- Structural causal model `M_D` induced by the stationary equilibrium relation
`Xinf = f_D((..., Xinf, ...), E)` of an arbitrary-memory `RandomDiffEq`
(`appendices/A-difference-equations.tex`, §A.3, lines 124–129). -/
def RandomDiffEq.toCausalEquations {ι κ : Type*} (R : RandomDiffEq ι κ) :
    CausalEquations ι κ where
  mech i x e := (R.step (fun _ ↦ x) e) i

@[simp] lemma RandomDiffEq.toCausalEquations_mech {ι κ : Type*} (R : RandomDiffEq ι κ) (i : ι)
    (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    R.toCausalEquations.mech i x e = (R.step (fun _ ↦ x) e) i := rfl

@[simp] lemma RandomDiffEq.toCausalEquations_eval {ι κ : Type*} (R : RandomDiffEq ι κ)
    (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    R.toCausalEquations.eval x e = R.step (fun _ ↦ x) e := by
  ext i; simp

/-- Hard `do`-intervention `do(X^{(i₀)} = α)` on an arbitrary-memory `RandomDiffEq`. -/
def RandomDiffEq.doSingle {ι κ : Type*} [DecidableEq ι] (R : RandomDiffEq ι κ) (i₀ : ι)
    (α : ℝ) : RandomDiffEq ι κ where
  step hist e := WithLp.toLp 2 fun i ↦ if i = i₀ then α else (R.step hist e) i

/-- Hard `do`-interventions commute with `RandomDiffEq.toCausalEquations`. -/
theorem RandomDiffEq.doSingle_toCausalEquations {ι κ : Type*} [DecidableEq ι]
    (R : RandomDiffEq ι κ) (i₀ : ι) (α : ℝ) :
    (R.doSingle i₀ α).toCausalEquations = R.toCausalEquations.doSingle i₀ α := by
  ext i x e
  simp only [RandomDiffEq.toCausalEquations, RandomDiffEq.doSingle]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- If an arbitrary-memory `RandomDiffEq` solution `X` strongly equilibrates to `Xinf` and
`hist ↦ R.step hist (ε ω)` is continuous a.s., then `Xinf` solves `R.toCausalEquations`
(`appendices/A-difference-equations.tex`, lines 124–129). -/
theorem RandomDiffEq.isSolution_toCausalEquations_of_stronglyEquilibrates {ι κ Ω : Type*}
    [MeasurableSpace Ω] (R : RandomDiffEq ι κ) (P : Measure Ω) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {Xinf : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hsol : R.IsSolution P X ε) (heq : StronglyEquilibrates P X Xinf)
    (hcont : ∀ᵐ ω ∂P, Continuous fun hist : ℕ → EuclideanSpace ℝ ι ↦ R.step hist (ε ω)) :
    R.toCausalEquations.IsSolution P Xinf ε := by
  change ∀ᵐ ω ∂P, Xinf ω = R.toCausalEquations.eval (Xinf ω) (ε ω)
  filter_upwards [heq, ae_all_iff.2 hsol, hcont] with ω hlim hpath hcontω
  have hhist : Tendsto (fun t : ℕ ↦ fun k : ℕ ↦ if k ≤ t then X (t - k) ω else 0)
      atTop (𝓝 (fun _ : ℕ ↦ Xinf ω)) := by
    refine tendsto_pi_nhds.mpr fun k ↦ ?_
    have hsub : Tendsto (fun t : ℕ ↦ t - k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun n hn ↦ by omega⟩
    have hev : (fun t : ℕ ↦ if k ≤ t then X (t - k) ω else 0) =ᶠ[atTop]
        fun t ↦ X (t - k) ω :=
      (eventually_ge_atTop k).mono fun t ht ↦ by simp [ht]
    exact (hlim.comp hsub).congr' hev.symm
  have h1 : Tendsto (fun t ↦ R.step (fun k ↦ if k ≤ t then X (t - k) ω else 0) (ε ω))
      atTop (𝓝 (Xinf ω)) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun t ↦ hpath t
  have h2 : Tendsto (fun t ↦ R.step (fun k ↦ if k ≤ t then X (t - k) ω else 0) (ε ω))
      atTop (𝓝 (R.step (fun _ ↦ Xinf ω) (ε ω))) :=
    (hcontω.tendsto (fun _ ↦ Xinf ω)).comp hhist
  simpa only [RandomDiffEq.toCausalEquations_eval] using tendsto_nhds_unique h1 h2

/-- Structural causal model `M_D` induced by the equilibrium relation `Xinf = step(Xinf, E)`
of a first-order Markovian random difference equation
(`appendices/A-difference-equations.tex`, §A.3). -/
def MarkovRDE.toCausalEquations {ι κ : Type*} (R : MarkovRDE ι κ) : CausalEquations ι κ where
  mech i x e := (R.step x e) i

@[simp] lemma MarkovRDE.toCausalEquations_mech {ι κ : Type*} (R : MarkovRDE ι κ) (i : ι)
    (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    R.toCausalEquations.mech i x e = (R.step x e) i := rfl

@[simp] lemma MarkovRDE.toCausalEquations_eval {ι κ : Type*} (R : MarkovRDE ι κ)
    (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    R.toCausalEquations.eval x e = R.step x e := by
  ext i; simp

lemma MarkovRDE.toRandomDiffEq_toCausalEquations {ι κ : Type*} (R : MarkovRDE ι κ) :
    R.toRandomDiffEq.toCausalEquations = R.toCausalEquations := rfl

/-- Hard `do`-intervention `do(X^{(i₀)} = α)` on a first-order `MarkovRDE`. -/
def MarkovRDE.doSingle {ι κ : Type*} [DecidableEq ι] (R : MarkovRDE ι κ) (i₀ : ι) (α : ℝ) :
    MarkovRDE ι κ where
  step x e := WithLp.toLp 2 fun i ↦ if i = i₀ then α else (R.step x e) i

/-- Hard `do`-interventions commute with the mapping `MarkovRDE.toCausalEquations`. -/
theorem MarkovRDE.doSingle_toCausalEquations {ι κ : Type*} [DecidableEq ι]
    (R : MarkovRDE ι κ) (i₀ : ι) (α : ℝ) :
    (R.doSingle i₀ α).toCausalEquations = R.toCausalEquations.doSingle i₀ α := by
  ext i x e
  simp only [MarkovRDE.toCausalEquations, MarkovRDE.doSingle]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- Continuity of `x ↦ R.step x e` is preserved by `MarkovRDE.doSingle`. -/
lemma MarkovRDE.continuous_doSingle {ι κ : Type*} [DecidableEq ι] (R : MarkovRDE ι κ)
    (i₀ : ι) (α : ℝ) {e : EuclideanSpace ℝ κ} (hcont : Continuous fun x ↦ R.step x e) :
    Continuous fun x ↦ (R.doSingle i₀ α).step x e := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = i₀
  · simp only [hi, ↓reduceIte]; exact continuous_const
  · simp only [hi, ↓reduceIte]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hcont

/-- If `X` solves `R` and strongly equilibrates to `Xinf`, and `x ↦ R.step x (ε ω)` is continuous
almost surely, then `Xinf` solves `R.toCausalEquations` (`appendices/A-difference-equations.tex`,
§A.3). -/
theorem MarkovRDE.isSolution_toCausalEquations_of_stronglyEquilibrates {ι κ Ω : Type*}
    [MeasurableSpace Ω] (R : MarkovRDE ι κ) (P : Measure Ω) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {Xinf : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hsol : R.IsSolution P X ε) (heq : StronglyEquilibrates P X Xinf)
    (hcont : ∀ᵐ ω ∂P, Continuous fun x ↦ R.step x (ε ω)) :
    R.toCausalEquations.IsSolution P Xinf ε := by
  change ∀ᵐ ω ∂P, Xinf ω = R.toCausalEquations.eval (Xinf ω) (ε ω)
  filter_upwards [heq, ae_all_iff.2 hsol, hcont] with ω hlim hpath hcontω
  have h1 : Tendsto (fun t ↦ R.step (X t ω) (ε ω)) atTop (𝓝 (Xinf ω)) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun t ↦ hpath t
  have h2 : Tendsto (fun t ↦ R.step (X t ω) (ε ω)) atTop (𝓝 (R.step (Xinf ω) (ε ω))) :=
    (hcontω.tendsto (Xinf ω)).comp hlim
  simpa only [MarkovRDE.toCausalEquations_eval] using tendsto_nhds_unique h1 h2

/-- Commutation diagram for RDE equilibration and hard `do`-interventions
(`\label{fig:simple_diagram_commutes}`, `appendices/A-difference-equations.tex`, §A.3):
equilibrating `R` and `R.doSingle i₀ α` produces solutions to `R.toCausalEquations` and the
intervened SCM `R.toCausalEquations.doSingle i₀ α` respectively, matching any solution `Xscm_I`
of `R.toCausalEquations.doSingle i₀ α` when the intervened SCM is uniquely solvable ("Simple"). -/
theorem MarkovRDE.diagram_commutes {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (R : MarkovRDE ι κ) (i₀ : ι) (α : ℝ) (P : Measure Ω)
    {X X_I : ℕ → Ω → EuclideanSpace ℝ ι} {Xinf Xinf_I : Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ κ}
    (hsol : R.IsSolution P X ε) (heq : StronglyEquilibrates P X Xinf)
    (hcont : ∀ᵐ ω ∂P, Continuous fun x ↦ R.step x (ε ω))
    (hsol_I : (R.doSingle i₀ α).IsSolution P X_I ε)
    (heq_I : StronglyEquilibrates P X_I Xinf_I) :
    R.toCausalEquations.IsSolution P Xinf ε ∧
      (R.toCausalEquations.doSingle i₀ α).IsSolution P Xinf_I ε ∧
      ((∀ Y₁ Y₂, (R.toCausalEquations.doSingle i₀ α).IsSolution P Y₁ ε →
        (R.toCausalEquations.doSingle i₀ α).IsSolution P Y₂ ε → Y₁ =ᵐ[P] Y₂) →
        ∀ Xscm_I, (R.toCausalEquations.doSingle i₀ α).IsSolution P Xscm_I ε →
          Xinf_I =ᵐ[P] Xscm_I) := by
  have hcont_I : ∀ᵐ ω ∂P, Continuous fun x ↦ (R.doSingle i₀ α).step x (ε ω) :=
    hcont.mono fun _ hω ↦ R.continuous_doSingle i₀ α hω
  have hM := R.isSolution_toCausalEquations_of_stronglyEquilibrates P hsol heq hcont
  have hMI := (R.doSingle i₀ α).isSolution_toCausalEquations_of_stronglyEquilibrates
    P hsol_I heq_I hcont_I
  rw [R.doSingle_toCausalEquations] at hMI
  exact ⟨hM, hMI, fun huniq Xscm_I hscm_I ↦ huniq Xinf_I Xscm_I hMI hscm_I⟩

private lemma lipschitzWith_doSingle_step {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (R : MarkovRDE ι κ) (i₀ : ι) (α : ℝ) {e : EuclideanSpace ℝ κ} {k : ℝ≥0}
    (hLip : LipschitzWith k fun x ↦ R.step x e) :
    LipschitzWith k fun x ↦ (R.doSingle i₀ α).step x e := by
  intro x y
  have hsq : ‖(R.doSingle i₀ α).step x e - (R.doSingle i₀ α).step y e‖ ^ 2 ≤
      ‖R.step x e - R.step y e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · simp only [hi, MarkovRDE.doSingle, PiLp.sub_apply, ↓reduceIte, sub_self,
        Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · simp only [hi, MarkovRDE.doSingle, PiLp.sub_apply, ↓reduceIte, le_rfl]
  have hnorm_le : ‖(R.doSingle i₀ α).step x e - (R.doSingle i₀ α).step y e‖ ≤
      ‖R.step x e - R.step y e‖ := by
    nlinarith [norm_nonneg ((R.doSingle i₀ α).step x e - (R.doSingle i₀ α).step y e),
      norm_nonneg (R.step x e - R.step y e)]
  have hed : edist ((R.doSingle i₀ α).step x e) ((R.doSingle i₀ α).step y e) ≤
      edist (R.step x e) (R.step y e) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  exact hed.trans (hLip x y)

private lemma contractive_rde_limit {ι κ Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (R : MarkovRDE ι κ) (P : Measure Ω) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {ε : Ω → EuclideanSpace ℝ κ} (K : Ω → ℝ≥0) (hK : ∀ᵐ ω ∂P, K ω < 1)
    (hLip : ∀ᵐ ω ∂P, LipschitzWith (K ω) fun x ↦ R.step x (ε ω))
    (hsol : R.IsSolution P X ε) :
    let Xinf : Ω → EuclideanSpace ℝ ι := fun ω ↦ by
      classical
      exact if h : ContractingWith (K ω) fun x ↦ R.step x (ε ω) then
        h.efixedPoint (fun x ↦ R.step x (ε ω)) 0 (edist_ne_top _ _) else 0
    StronglyEquilibrates P X Xinf ∧ R.toCausalEquations.IsSolution P Xinf ε ∧
      ∀ Xscm, R.toCausalEquations.IsSolution P Xscm ε → Xinf =ᵐ[P] Xscm := by
  classical
  intro Xinf
  let f (ω : Ω) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ R.step x (ε ω)
  have hXinf_eq (ω : Ω) (hc : ContractingWith (K ω) (f ω)) :
      Xinf ω = hc.efixedPoint (f ω) 0 (edist_ne_top _ _) := by
    dsimp only [Xinf]
    rw [dite_eq_left hc]
  refine ⟨?_, ?_, fun Xscm hscm ↦ ?_⟩
  · filter_upwards [hK, hLip, ae_all_iff.2 hsol] with ω hKω hLipω hpath
    have hc : ContractingWith (K ω) (f ω) := ⟨hKω, hLipω⟩
    have hiter (t : ℕ) : X t ω = (f ω)^[t] (X 0 ω) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ← ih]; exact hpath t
    have heq_fp : hc.efixedPoint (f ω) (X 0 ω) (edist_ne_top _ _) = Xinf ω := by
      rw [hXinf_eq ω hc]
      exact hc.efixedPoint_eq_of_edist_lt_top (edist_ne_top _ _) (edist_ne_top _ _)
        (edist_ne_top _ _)
    rw [← heq_fp]
    exact (hc.tendsto_iterate_efixedPoint (edist_ne_top _ _)).congr fun t ↦ (hiter t).symm
  · filter_upwards [hK, hLip] with ω hKω hLipω
    have hc : ContractingWith (K ω) (f ω) := ⟨hKω, hLipω⟩
    change Xinf ω = R.toCausalEquations.eval (Xinf ω) (ε ω)
    rw [MarkovRDE.toCausalEquations_eval, hXinf_eq ω hc]
    exact (hc.efixedPoint_isFixedPt (edist_ne_top _ _)).symm
  · filter_upwards [hK, hLip, hscm] with ω hKω hLipω hω
    have hc : ContractingWith (K ω) (f ω) := ⟨hKω, hLipω⟩
    have hfp1 : Function.IsFixedPt (f ω) (Xinf ω) := by
      rw [hXinf_eq ω hc]; exact hc.efixedPoint_isFixedPt (edist_ne_top _ _)
    have hfp2 : Function.IsFixedPt (f ω) (Xscm ω) := by
      simpa only [f, Function.IsFixedPt, MarkovRDE.toCausalEquations_eval] using hω.symm
    exact (hc.eq_or_edist_eq_top_of_fixedPoints hfp1 hfp2).resolve_right (edist_ne_top _ _)

/-- Unconditional commutation diagram for contractive `MarkovRDE`s (`ContractingWith` fiberwise):
derives equilibration `Xinf`, `Xinf_I`, SCM solutions, and unique matching with any SCM solution
directly from almost-sure contractivity without assuming uniqueness or pre-existing equilibrium
random variables. -/
theorem MarkovRDE.diagram_commutes_of_contractive {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (R : MarkovRDE ι κ) (i₀ : ι) (α : ℝ) (P : Measure Ω)
    {X X_I : ℕ → Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ} (K : Ω → ℝ≥0)
    (hK : ∀ᵐ ω ∂P, K ω < 1)
    (hLip : ∀ᵐ ω ∂P, LipschitzWith (K ω) fun x ↦ R.step x (ε ω))
    (hsol : R.IsSolution P X ε) (hsol_I : (R.doSingle i₀ α).IsSolution P X_I ε) :
    ∃ Xinf Xinf_I : Ω → EuclideanSpace ℝ ι,
      StronglyEquilibrates P X Xinf ∧ StronglyEquilibrates P X_I Xinf_I ∧
      R.toCausalEquations.IsSolution P Xinf ε ∧
      (R.toCausalEquations.doSingle i₀ α).IsSolution P Xinf_I ε ∧
      (∀ Xscm, R.toCausalEquations.IsSolution P Xscm ε → Xinf =ᵐ[P] Xscm) ∧
      (∀ Xscm_I, (R.toCausalEquations.doSingle i₀ α).IsSolution P Xscm_I ε →
        Xinf_I =ᵐ[P] Xscm_I) := by
  have h1 := contractive_rde_limit R P K hK hLip hsol
  have hLip_I : ∀ᵐ ω ∂P, LipschitzWith (K ω) fun x ↦ (R.doSingle i₀ α).step x (ε ω) :=
    hLip.mono fun _ hω ↦ lipschitzWith_doSingle_step R i₀ α hω
  have h2 := contractive_rde_limit (R.doSingle i₀ α) P K hK hLip_I hsol_I
  rw [R.doSingle_toCausalEquations i₀ α] at h2
  exact ⟨_, _, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩

end RDEtoSCM

end Papers.arxiv_2410_10502
