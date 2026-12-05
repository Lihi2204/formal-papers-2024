module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Point Process Appendix: Laplace Functionals, Correlation Functions, and Weak Convergence

Formalizes the point-process background of Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`,
Section 7 / Appendix, Definitions 7.1–7.6, Remark 7.5, and Lemma 7.7), built directly on
`TauCeti.Probability.IsPoissonRandomMeasure`, `MeasureTheory.Measure.poissonLaw`, and
`MeasureTheory.Measure.laplaceFunctional`.

## Main declarations

- `Papers.«arxiv-2405.02625».pointProcessLaplace`: real-valued Laplace functional
  `ψ(f) = 𝔼_P[exp(-∫ f dN)]` for nonnegative test functions `f : Space d → ℝ≥0`.
- `Papers.«arxiv-2405.02625».HasCorrelationFunctions`: factorial-series characterization of the
  `k`-point correlation functions `{R_k}_{k ≥ 1}`.
- `Papers.«arxiv-2405.02625».poissonLaw_laplaceFunctional_real`,
  `Papers.«arxiv-2405.02625».poissonLaw_hasCorrelationFunctions`: Remark 7.5 showing that a
  homogeneous Poisson point process of intensity `c ≥ 0` has Laplace functional
  `exp(∫ (e^{-f(x)} - 1) c dx)` and `k`-point correlation functions `R_k(x₁, ..., x_k) = c^k`.
- `Papers.«arxiv-2405.02625».TendstoPointProcessWeakly`,
  `Papers.«arxiv-2405.02625».tendstoPointProcessWeakly_of_correlationFunctions`: Definition 7.6 and
  Lemma 7.7 (weak convergence via correlation functions under local uniform integrability).

## Source correspondence

- `main.tex` (`arXiv:2405.02625`, Section 7):
  - Definitions 7.1–7.3: `pointProcessLaplace`, `HasCorrelationFunctions`.
  - Remark 7.5: `poissonLaw_laplaceFunctional_real`, `poissonLaw_hasCorrelationFunctions`.
  - Definition 7.6 & Lemma 7.7 (`\label{lem:weakconv}`, `\label{lem:weakconv2}`):
    `TendstoPointProcessWeakly`, `tendstoPointProcessWeakly_of_correlationFunctions`.

## Formalization notes

- Lemma 7.7 (`\label{lem:weakconv}`, `\label{lem:weakconv2}`) omits local uniform integrability
  of `{R_k^N}_{N ≥ 1}` on compact sets `Ω^k` (without which a sequence of point processes whose
  correlation functions concentrate at a point, such as `R_1^N = N 1_{[0, 1/N]}`, satisfies both
  stated hypotheses while converging to `δ_{δ_0}` rather than the empty point process).
  `tendstoPointProcessWeakly_of_correlationFunctions` includes the standard local uniform
  integrability hypothesis on `Ω^k`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Finset NNReal

namespace Papers.arxiv_2405_02625

/-! ### Laplace functional and correlation functions -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Real-valued Laplace functional `ψ(f) = 𝔼_P[exp(-∫ f dN)]` of a random measure
`N : Ω → Measure (Space d)` evaluated on a nonnegative test function `f : Space d → ℝ≥0`, defined
via `ENNReal.expNeg` so infinite test integrals naturally contribute `0`. -/
def pointProcessLaplace (P : Measure Ω) (N : Ω → Measure (Space d)) (f : Space d → ℝ≥0) : ℝ :=
  ∫ ω : Ω, (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) : ℝ) ∂P

/-- Definitional formula for `pointProcessLaplace`. -/
theorem pointProcessLaplace_def (P : Measure Ω) (N : Ω → Measure (Space d))
    (f : Space d → ℝ≥0) :
    pointProcessLaplace P N f =
      ∫ ω : Ω, (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) : ℝ) ∂P :=
  rfl

/-- Bridge between `pointProcessLaplace` and `TauCeti`'s extended-nonnegative-real
`Measure.laplaceFunctional`. -/
theorem pointProcessLaplace_eq_toReal_laplaceFunctional (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Ω → Measure (Space d)} (hN : Measurable N) {f : Space d → ℝ≥0} (hf : Measurable f) :
    pointProcessLaplace P N f =
      (P.laplaceFunctional N (fun x : Space d ↦ (f x : ℝ≥0∞))).toReal := by
  have hmeas_enn : Measurable (fun x : Space d ↦ (f x : ℝ≥0∞)) := by fun_prop
  have hint_pos : ∀ ω : Ω,
      0 ≤ (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) : ℝ) :=
    fun _ ↦ NNReal.coe_nonneg _
  have hint_meas : Measurable
      (fun ω : Ω ↦ (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) : ℝ)) := by
    fun_prop
  have hint_int : Integrable
      (fun ω : Ω ↦ (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) : ℝ)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hint_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hint_pos ω)]
    exact_mod_cast ENNReal.expNeg_le_one _
  rw [pointProcessLaplace_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ hint_pos) hint_int.1, Measure.laplaceFunctional_def]
  congr 1
  exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal

/-- When the test integral `∫⁻ f d(N ω)` is `P`-almost surely finite, `pointProcessLaplace`
agrees with the Bochner expectation `∫ ω, Real.exp (-∫ x, f x ∂(N ω)) ∂P`. -/
theorem pointProcessLaplace_eq_integral_exp (P : Measure Ω)
    {N : Ω → Measure (Space d)} {f : Space d → ℝ≥0} (hf : Measurable f)
    (hfin : ∀ᵐ ω ∂P, (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)) ≠ ∞) :
    pointProcessLaplace P N f =
      ∫ ω : Ω, Real.exp (-∫ x : Space d, (f x : ℝ) ∂(N ω)) ∂P := by
  have hmeas_real : Measurable (fun x : Space d ↦ (f x : ℝ)) := by fun_prop
  rw [pointProcessLaplace_def]
  refine integral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  dsimp only
  have hint : ∫ x : Space d, (f x : ℝ) ∂(N ω) =
      (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂(N ω)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _) hmeas_real.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  rw [hint, ← ENNReal.coe_toNNReal hω, ENNReal.expNeg_coe,
    Real.coe_toNNReal _ (Real.exp_nonneg _)]
  simp

/-- A point process `(P, N)` has `k`-point correlation functions `R k : (Fin k → Space d) → ℝ`
if `R k ≥ 0` is locally integrable and the Laplace functional `ψ(f)` expands into the factorial
series `1 + ∑_{k=1}^∞ (1/k!) ∫ ∏_{i=1}^k (e^{-f(x_i)} - 1) R_k(x_1, ..., x_k) dx` for every
continuous compactly supported test function `f : Space d → ℝ≥0`. -/
structure HasCorrelationFunctions (P : Measure Ω) (N : Ω → Measure (Space d))
    (R : (k : ℕ) → (Fin k → Space d) → ℝ) : Prop where
  /-- Measurability of the random measure `N`. -/
  measurable : Measurable N
  /-- Nonnegativity of every `k`-point correlation function. -/
  nonneg : ∀ (k : ℕ) (Y : Fin k → Space d), 0 ≤ R k Y
  /-- Local integrability of `R k` with respect to product Lebesgue measure. -/
  locallyIntegrable :
    ∀ k : ℕ, LocallyIntegrable (R k) (Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d))))
  /-- Factorial series expansion of the Laplace functional for continuous compactly supported
  nonnegative tests. -/
  laplace_eq : ∀ f : Space d → ℝ≥0, Continuous f → HasCompactSupport f →
    Summable (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ *
      ∫ Y : Fin (k + 1) → Space d,
        (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y
          ∂Measure.pi (fun _ ↦ volume)) ∧
    pointProcessLaplace P N f =
      1 + ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
        ∫ Y : Fin (k + 1) → Space d,
          (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y
            ∂Measure.pi (fun _ ↦ volume)

end Definitions

/-! ### Homogeneous Poisson point process (Remark 7.5) -/

section PoissonCorrelation

variable {d : ℕ}

/-- Constant-density intensity measure `volume.withDensity (fun _ ↦ c)` on `Space d`. -/
def constIntensityMeasure (d : ℕ) (c : ℝ≥0) : Measure (Space d) :=
  (volume : Measure (Space d)).withDensity fun _ ↦ (c : ℝ≥0∞)

instance instSigmaFiniteConstIntensity (d : ℕ) (c : ℝ≥0) :
    SigmaFinite (constIntensityMeasure d c) := by
  unfold constIntensityMeasure
  infer_instance

/-- Remark 7.5 (Laplace functional): the homogeneous Poisson point process `Λ.poissonLaw` with
intensity `c • volume` has real Laplace functional `exp(∫ (e^{-f(x)} - 1) c dx)` for every
continuous compactly supported `f : Space d → ℝ≥0`. -/
theorem poissonLaw_laplaceFunctional_real (c : ℝ≥0) {f : Space d → ℝ≥0}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    pointProcessLaplace (constIntensityMeasure d c).poissonLaw id f =
      Real.exp (∫ x : Space d, (Real.exp (-(f x : ℝ)) - 1) * (c : ℝ) ∂volume) := by
  have hmeas_enn : Measurable (fun x : Space d ↦ (f x : ℝ≥0∞)) := by fun_prop
  have h1 := Measure.laplaceFunctional_poissonLaw (constIntensityMeasure d c) hmeas_enn
  rw [pointProcessLaplace_eq_toReal_laplaceFunctional _ measurable_id hf.measurable, h1]
  have h_int_fin : Integrable (fun x : Space d ↦ 1 - Real.exp (-(f x : ℝ))) volume := by
    have hcont : Continuous (fun x : Space d ↦ 1 - Real.exp (-(f x : ℝ))) := by fun_prop
    have hcs : HasCompactSupport (fun x : Space d ↦ 1 - Real.exp (-(f x : ℝ))) := by
      refine hsupp.mono' fun x hx ↦ ?_
      by_contra hnot
      have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hfx] at hx
    exact hcont.integrable_of_hasCompactSupport hcs
  have h_lint_eq : (∫⁻ x : Space d, 1 - (ENNReal.expNeg (f x : ℝ≥0∞) : ℝ≥0∞)
      ∂constIntensityMeasure d c) =
      ENNReal.ofReal ((c : ℝ) * ∫ x : Space d, (1 - Real.exp (-(f x : ℝ))) ∂volume) := by
    unfold constIntensityMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_const (by fun_prop)]
    simp only [Pi.mul_apply]
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (NNReal.coe_nonneg c),
      ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (Pi.le_def.mpr fun x ↦ sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (NNReal.coe_nonneg _)))))
      h_int_fin.1]
    have hlt_top : (∫⁻ x : Space d, ENNReal.ofReal (1 - Real.exp (-(f x : ℝ))) ∂volume) ≠ ∞ := by
      have hfin := h_int_fin.2
      rw [HasFiniteIntegral] at hfin
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin)
      have hle : Real.exp (-(f x : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (NNReal.coe_nonneg _))
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
    rw [ENNReal.ofReal_toReal hlt_top]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.expNeg_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    rfl
  have hnonneg_prod : 0 ≤ (c : ℝ) * ∫ x : Space d, (1 - Real.exp (-(f x : ℝ))) ∂volume := by
    refine mul_nonneg (NNReal.coe_nonneg c) (integral_nonneg fun x ↦ sub_nonneg.mpr ?_)
    exact Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (NNReal.coe_nonneg _))
  rw [h_lint_eq, ENNReal.ofReal_eq_coe_nnreal hnonneg_prod, ENNReal.expNeg_coe,
    ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  congr 1
  change -((c : ℝ) * ∫ x : Space d, (1 - Real.exp (-(f x : ℝ))) ∂volume) = _
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Remark 7.5 (Correlation functions): the homogeneous Poisson point process of intensity
`c • volume` has `k`-point correlation functions `R_k(x₁, ..., x_k) = c^k`. -/
theorem poissonLaw_hasCorrelationFunctions (c : ℝ≥0) :
    HasCorrelationFunctions (constIntensityMeasure d c).poissonLaw id
      (fun (k : ℕ) (_ : Fin k → Space d) ↦ (c : ℝ) ^ k) := by
  refine
    { measurable := measurable_id
      nonneg := fun k _ ↦ pow_nonneg (NNReal.coe_nonneg c) k
      locallyIntegrable := fun k ↦ locallyIntegrable_const _
      laplace_eq := fun f hf hsupp ↦ ?_ }
  let g : Space d → ℝ := fun x ↦ (Real.exp (-(f x : ℝ)) - 1) * (c : ℝ)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_supp : HasCompactSupport g := by
    refine hsupp.mono' fun x hx ↦ ?_
    by_contra hnot
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [g, hfx] at hx
  have hprod_int (k : ℕ) :
      (∫ Y : Fin k → Space d,
        (∏ i : Fin k, (Real.exp (-(f (Y i) : ℝ)) - 1)) * (c : ℝ) ^ k
          ∂Measure.pi (fun _ ↦ volume)) = (∫ x : Space d, g x ∂volume) ^ k := by
    have hrew : (fun Y : Fin k → Space d ↦
        (∏ i : Fin k, (Real.exp (-(f (Y i) : ℝ)) - 1)) * (c : ℝ) ^ k) =
        fun Y ↦ ∏ i : Fin k, g (Y i) := by
      ext Y
      simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrew]
    convert integral_fintype_prod_volume_eq_prod (fun (_ : Fin k) (x : Space d) ↦ g x)
    simp
  simp_rw [hprod_int]
  refine ⟨?_, ?_⟩
  · have hsum_all := Real.summable_pow_div_factorial (∫ x : Space d, g x ∂volume)
    have hshift := (summable_nat_add_iff 1).mpr hsum_all
    refine hshift.congr fun k ↦ ?_
    simp [div_eq_inv_mul]
  · rw [poissonLaw_laplaceFunctional_real c hf hsupp]
    set z : ℝ := ∫ x : Space d, (Real.exp (-(f x : ℝ)) - 1) * (c : ℝ) ∂volume
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [← (Real.summable_pow_div_factorial z).sum_add_tsum_nat_add 1]
    simp [div_eq_inv_mul]

end PoissonCorrelation

/-! ### Weak convergence via correlation functions (Definition 7.6 & Lemma 7.7) -/

section WeakConvergence

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {d : ℕ}

/-- Definition 7.6: a sequence of point processes `(P_n, N_n)` converges weakly to `(P, N)` if
their Laplace functionals converge pointwise on all continuous compactly supported nonnegative
test functions `f : Space d → ℝ≥0`. -/
def TendstoPointProcessWeakly (P_seq : ℕ → Measure Ω') (N_seq : ℕ → Ω' → Measure (Space d))
    (P : Measure Ω) (N : Ω → Measure (Space d)) : Prop :=
  ∀ f : Space d → ℝ≥0, Continuous f → HasCompactSupport f →
    Tendsto (fun n : ℕ ↦ pointProcessLaplace (P_seq n) (N_seq n) f) atTop
      (𝓝 (pointProcessLaplace P N f))

private lemma tendsto_finset_range_sum {Φ : ℕ → ℕ → ℝ} {Φ_lim : ℕ → ℝ}
    (hterm : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ Φ n k) atTop (𝓝 (Φ_lim k))) (K₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K₀, Φ n k) atTop
      (𝓝 (∑ k ∈ Finset.range K₀, Φ_lim k)) := by
  induction K₀ with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hterm m)

private lemma tendsto_tsum_of_dominated {Φ : ℕ → ℕ → ℝ} {Φ_lim : ℕ → ℝ} {a : ℕ → ℝ}
    (ha_sum : Summable a)
    (hterm : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ Φ n k) atTop (𝓝 (Φ_lim k)))
    (hbound : ∀ n k : ℕ, |Φ n k| ≤ a k) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, Φ n k) atTop (𝓝 (∑' k : ℕ, Φ_lim k)) := by
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ le_trans (abs_nonneg _) (hbound 0 k)
  have hlim_bound : ∀ k : ℕ, |Φ_lim k| ≤ a k := fun k ↦
    le_of_tendsto (hterm k).abs (Eventually.of_forall fun n ↦ hbound n k)
  have hsum_seq (n : ℕ) : Summable (Φ n) :=
    Summable.of_norm_bounded (f := Φ n) ha_sum
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound n k)
  have hsum_lim : Summable Φ_lim :=
    Summable.of_norm_bounded (f := Φ_lim) ha_sum
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hlim_bound k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail := ha_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨K₀, hK₀⟩ := htail (ε / 3) (by linarith)
  have htail_le : ∑' k : ℕ, a (k + K₀) ≤ ε / 3 := by
    have hsplit := ha_sum.sum_add_tsum_nat_add K₀
    have hdist := hK₀ K₀ le_rfl
    have htsum_nonneg : 0 ≤ ∑' k : ℕ, a (k + K₀) := tsum_nonneg fun k ↦ ha_nonneg (k + K₀)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hdist
    linarith
  have hfin_tendsto := tendsto_finset_range_sum hterm K₀
  rw [Metric.tendsto_atTop] at hfin_tendsto
  obtain ⟨N₀, hN₀⟩ := hfin_tendsto (ε / 3) (by linarith)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hs1 := ((hsum_seq n).sum_add_tsum_nat_add K₀).symm
  have hs2 := (hsum_lim.sum_add_tsum_nat_add K₀).symm
  have ha_shift : Summable (fun k : ℕ ↦ a (k + K₀)) := (summable_nat_add_iff K₀).mpr ha_sum
  have h1 : |∑' k : ℕ, Φ n (k + K₀)| ≤ ∑' k : ℕ, a (k + K₀) := by
    have hsum_n_shift : Summable (fun k : ℕ ↦ Φ n (k + K₀)) :=
      Summable.of_norm_bounded (f := fun k ↦ Φ n (k + K₀)) ha_shift
        (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound n (k + K₀))
    have hnorm := norm_tsum_le_tsum_norm hsum_n_shift.norm
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans hnorm (Summable.tsum_le_tsum
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound n (k + K₀))
      hsum_n_shift.norm ha_shift)
  have h2 : |∑' k : ℕ, Φ_lim (k + K₀)| ≤ ∑' k : ℕ, a (k + K₀) := by
    have hsum_l_shift : Summable (fun k : ℕ ↦ Φ_lim (k + K₀)) :=
      Summable.of_norm_bounded (f := fun k ↦ Φ_lim (k + K₀)) ha_shift
        (fun k ↦ by simpa only [Real.norm_eq_abs] using hlim_bound (k + K₀))
    have hnorm := norm_tsum_le_tsum_norm hsum_l_shift.norm
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans hnorm (Summable.tsum_le_tsum
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hlim_bound (k + K₀))
      hsum_l_shift.norm ha_shift)
  have hfin_dist : |(∑ k ∈ Finset.range K₀, Φ n k) - ∑ k ∈ Finset.range K₀, Φ_lim k| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ n hn
  have htri : |(∑' k : ℕ, Φ n k) - ∑' k : ℕ, Φ_lim k| ≤
      |(∑ k ∈ Finset.range K₀, Φ n k) - ∑ k ∈ Finset.range K₀, Φ_lim k| +
        |∑' k : ℕ, Φ n (k + K₀)| + |∑' k : ℕ, Φ_lim (k + K₀)| := by
    rw [hs1, hs2]
    have hrew : (∑ i ∈ Finset.range K₀, Φ n i + ∑' i : ℕ, Φ n (i + K₀)) -
        (∑ i ∈ Finset.range K₀, Φ_lim i + ∑' i : ℕ, Φ_lim (i + K₀)) =
        ((∑ i ∈ Finset.range K₀, Φ n i) - ∑ i ∈ Finset.range K₀, Φ_lim i) +
          (∑' i : ℕ, Φ n (i + K₀)) - ∑' i : ℕ, Φ_lim (i + K₀) := by ring
    rw [hrew]
    linarith [abs_sub ((∑ i ∈ Finset.range K₀, Φ n i - ∑ i ∈ Finset.range K₀, Φ_lim i) +
      ∑' i : ℕ, Φ n (i + K₀)) (∑' i : ℕ, Φ_lim (i + K₀)),
      abs_add_le (∑ i ∈ Finset.range K₀, Φ n i - ∑ i ∈ Finset.range K₀, Φ_lim i)
        (∑' i : ℕ, Φ n (i + K₀))]
  linarith

/-- Lemma 7.7: if the `k`-point correlation functions `R_k^n` converge in `L¹(K^k)` to `R_k` on
every compact set `K ⊂ Space d` and satisfy a uniform factorial-summable bound on `K^k`, then
`(P_n, N_n)` converges weakly to `(P, N)` in the sense of Definition 7.6. -/
theorem tendstoPointProcessWeakly_of_correlationFunctions
    {P_seq : ℕ → Measure Ω'} {N_seq : ℕ → Ω' → Measure (Space d)}
    {R_seq : ℕ → (k : ℕ) → (Fin k → Space d) → ℝ}
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    {R : (k : ℕ) → (Fin k → Space d) → ℝ}
    (hcorr_seq : ∀ n : ℕ, HasCorrelationFunctions (P_seq n) (N_seq n) (R_seq n))
    (hcorr_lim : HasCorrelationFunctions P N R)
    (hL1_loc : ∀ (K : Set (Space d)) (k : ℕ), IsCompact K →
      Tendsto (fun n : ℕ ↦
        ∫ Y : Fin k → Space d in Set.pi Set.univ (fun _ : Fin k ↦ K),
          |R_seq n k Y - R k Y| ∂Measure.pi (fun _ ↦ volume)) atTop (𝓝 0))
    (hdom : ∀ K : Set (Space d), IsCompact K →
      ∃ a : ℕ → ℝ, Summable a ∧ ∀ (n k : ℕ),
        ((k + 1).factorial : ℝ)⁻¹ *
          ∫ Y : Fin (k + 1) → Space d in Set.pi Set.univ (fun _ : Fin (k + 1) ↦ K),
            R_seq n (k + 1) Y ∂Measure.pi (fun _ ↦ volume) ≤ a k) :
    TendstoPointProcessWeakly P_seq N_seq P N := by
  intro f hf hsupp
  let K : Set (Space d) := tsupport f
  have hK : IsCompact K := hsupp
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨a, ha_sum, ha_bound⟩ := hdom K hK
  let Φ (n k : ℕ) : ℝ :=
    ((k + 1).factorial : ℝ)⁻¹ *
      ∫ Y : Fin (k + 1) → Space d,
        (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y
          ∂Measure.pi (fun _ ↦ volume)
  let Φ_lim (k : ℕ) : ℝ :=
    ((k + 1).factorial : ℝ)⁻¹ *
      ∫ Y : Fin (k + 1) → Space d,
        (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y
          ∂Measure.pi (fun _ ↦ volume)
  have hrew_seq (n : ℕ) :
      pointProcessLaplace (P_seq n) (N_seq n) f = 1 + ∑' k : ℕ, Φ n k :=
    ((hcorr_seq n).laplace_eq f hf hsupp).2
  have hrew_lim : pointProcessLaplace P N f = 1 + ∑' k : ℕ, Φ_lim k :=
    (hcorr_lim.laplace_eq f hf hsupp).2
  simp_rw [hrew_seq]
  rw [hrew_lim]
  refine tendsto_const_nhds.add ?_
  let Ωk (k : ℕ) : Set (Fin (k + 1) → Space d) := Set.pi Set.univ (fun _ : Fin (k + 1) ↦ K)
  have hΩk_meas (k : ℕ) : MeasurableSet (Ωk k) :=
    MeasurableSet.univ_pi fun _ ↦ hK_meas
  have hprod_cont (k : ℕ) :
      Continuous (fun Y : Fin (k + 1) → Space d ↦
        ∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) := by
    fun_prop
  have hprod_bound (k : ℕ) (Y : Fin (k + 1) → Space d) :
      |∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
    have hle1 : Real.exp (-(f (Y i) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, Left.neg_nonpos_iff]
      exact NNReal.coe_nonneg _
    have hge0 : 0 ≤ Real.exp (-(f (Y i) : ℝ)) := (Real.exp_pos _).le
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith
  have hvanish (k : ℕ) {Y : Fin (k + 1) → Space d} (hY : Y ∉ Ωk k) :
      (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) = 0 := by
    simp only [Ωk, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hY
    obtain ⟨i, hi⟩ := hY
    have hfi : f (Y i) = 0 := image_eq_zero_of_notMem_tsupport hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfi])
  have hterm_tendsto (k : ℕ) : Tendsto (fun n : ℕ ↦ Φ n k) atTop (𝓝 (Φ_lim k)) := by
    dsimp only [Φ, Φ_lim]
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le (n : ℕ) :
        ‖(∫ Y : Fin (k + 1) → Space d,
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y
              ∂Measure.pi (fun _ ↦ volume)) -
          (∫ Y : Fin (k + 1) → Space d,
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y
              ∂Measure.pi (fun _ ↦ volume))‖ ≤
          ∫ Y : Fin (k + 1) → Space d in Ωk k, |R_seq n (k + 1) Y - R (k + 1) Y|
            ∂Measure.pi (fun _ ↦ volume) := by
      have hint1 : Integrable (fun Y : Fin (k + 1) → Space d ↦
          (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y)
          (Measure.pi (fun _ ↦ volume)) := by
        have hcomp : IsCompact (Ωk k) := isCompact_univ_pi fun _ ↦ hK
        have hloc := ((hcorr_seq n).locallyIntegrable (k + 1)).integrableOn_isCompact hcomp
        have hloc_prod : IntegrableOn (fun Y : Fin (k + 1) → Space d ↦
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y)
            (Ωk k) (Measure.pi (fun _ ↦ volume)) :=
          hloc.bdd_mul (hprod_cont k).aestronglyMeasurable
            (ae_of_all _ fun Y ↦ by
              simpa only [Real.norm_eq_abs] using hprod_bound k Y)
        refine (IntegrableOn.integrable_indicator hloc_prod (hΩk_meas k)).congr
          (ae_of_all _ fun Y ↦ ?_)
        by_cases hY : Y ∈ Ωk k
        · simp [hY]
        · simp [hY, hvanish k hY]
      have hint2 : Integrable (fun Y : Fin (k + 1) → Space d ↦
          (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y)
          (Measure.pi (fun _ ↦ volume)) := by
        have hcomp : IsCompact (Ωk k) := isCompact_univ_pi fun _ ↦ hK
        have hloc := (hcorr_lim.locallyIntegrable (k + 1)).integrableOn_isCompact hcomp
        have hloc_prod : IntegrableOn (fun Y : Fin (k + 1) → Space d ↦
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y)
            (Ωk k) (Measure.pi (fun _ ↦ volume)) :=
          hloc.bdd_mul (hprod_cont k).aestronglyMeasurable
            (ae_of_all _ fun Y ↦ by
              simpa only [Real.norm_eq_abs] using hprod_bound k Y)
        refine (IntegrableOn.integrable_indicator hloc_prod (hΩk_meas k)).congr
          (ae_of_all _ fun Y ↦ ?_)
        by_cases hY : Y ∈ Ωk k
        · simp [hY]
        · simp [hY, hvanish k hY]
      rw [← integral_sub hint1 hint2, ← integral_indicator (hΩk_meas k)]
      have hsub_ae : (fun Y : Fin (k + 1) → Space d ↦
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y -
              (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R (k + 1) Y) =
          (Ωk k).indicator fun Y ↦
            (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) *
              (R_seq n (k + 1) Y - R (k + 1) Y) := by
        ext Y
        by_cases hY : Y ∈ Ωk k
        · simp [hY, mul_sub]
        · simp [hY, hvanish k hY]
      rw [hsub_ae]
      have hint_dom : Integrable ((Ωk k).indicator fun Y : Fin (k + 1) → Space d ↦
          |R_seq n (k + 1) Y - R (k + 1) Y|) (Measure.pi (fun _ ↦ volume)) := by
        have hcomp : IsCompact (Ωk k) := isCompact_univ_pi fun _ ↦ hK
        have hloc := (((hcorr_seq n).locallyIntegrable (k + 1)).integrableOn_isCompact hcomp).sub
          ((hcorr_lim.locallyIntegrable (k + 1)).integrableOn_isCompact hcomp)
        exact IntegrableOn.integrable_indicator hloc.norm (hΩk_meas k)
      refine norm_integral_le_of_norm_le hint_dom (ae_of_all _ fun Y ↦ ?_)
      by_cases hY : Y ∈ Ωk k
      · simp only [Set.indicator_of_mem hY, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hprod_bound k Y)
      · simp [hY]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
    exact hL1_loc K (k + 1) hK
  have hterm_bound (n k : ℕ) : |Φ n k| ≤ a k := by
    dsimp only [Φ]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ha_bound n k)
    have hcomp : IsCompact (Ωk k) := isCompact_univ_pi fun _ ↦ hK
    have hloc := ((hcorr_seq n).locallyIntegrable (k + 1)).integrableOn_isCompact hcomp
    have heq : (∫ Y : Fin (k + 1) → Space d,
        (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y
          ∂Measure.pi (fun _ ↦ volume)) =
        ∫ Y : Fin (k + 1) → Space d in Ωk k,
          (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) * R_seq n (k + 1) Y
            ∂Measure.pi (fun _ ↦ volume) := by
      rw [← integral_indicator (hΩk_meas k)]
      congr 1 with Y
      by_cases hY : Y ∈ Ωk k
      · simp [hY]
      · simp [hY, hvanish k hY]
    rw [heq, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hloc (ae_of_all _ fun Y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hcorr_seq n).nonneg (k + 1) Y)]
    exact mul_le_of_le_one_left ((hcorr_seq n).nonneg (k + 1) Y) (hprod_bound k Y)
  exact tendsto_tsum_of_dominated ha_sum hterm_tendsto hterm_bound

end WeakConvergence

end Papers.arxiv_2405_02625
