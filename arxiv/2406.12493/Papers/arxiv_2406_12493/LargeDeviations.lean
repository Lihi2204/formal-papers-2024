module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.InverseContraction
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2406_12493.PdmpTightness
public import Papers.arxiv_2406_12493.PdmpTimeRescale
public import Papers.arxiv_2406_12493.TimeRescaling

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Exponential Tightness and Main Large Deviation Principle

Unconditional formalization of Section 4 of
Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`):

1. **Poisson Chernoff bounds and `Lemma Exponential Tightness` (Section 4)**:
   - Exact Poisson moment generating function and exponential Chernoff tail decay
     (`mgf_poissonMeasure`, `poissonMeasure_ge_le_chernoff`, `poisson_tail_exp_decay`), compact
     exhaustion $\mathcal{K}_L$ in `PdmpTrajectory sys` (`pdmpCompactExhaustion`,
     `isCompact_pdmpCompactExhaustion`), and unconditional exponential tightness of the constructed
     PDMP path laws `pdmpLaw sys` (`lemma_exponential_tightness`,
     `lemma_exponential_tightness_exists_compact`).
2. **Rate-functional time change and `Theorem Main LDP` (Section 4)**:
   - Algebraic and Lebesgue change-of-variables identities transforming `pdmpRate sys ω` into
     `poissonRate y` along the time-rescaling map (`pdmpRate_integrand_timeChange`,
     `pdmpRate_eq_poissonRate_of_timeRescale`, `poissonRate_timeRescaleMap_eq_pdmpRate`), together
     with the unconditional `lemma_main_ldp`, `theorem_main_ldp`, global uniformly-positive-rate
     corollary `hasLDP_pdmpLaw_of_posRate_unconditional`, and non-vacuity witness
     `exists_nonvacuous_theorem_main_ldp`.

## Main declarations

- `mgf_poissonMeasure`, `poissonMeasure_ge_le_chernoff`, `poisson_tail_exp_decay`,
  `isExponentiallyTight_of_compact_exhaustion`, `pdmpCompactExhaustion`,
  `isCompact_pdmpCompactExhaustion`, `lemma_exponential_tightness`,
  `lemma_exponential_tightness_exists_compact`
- `pdmpRate_integrand_timeChange`, `pdmpRate_eq_poissonRate_of_timeRescale`,
  `poissonRate_timeRescaleMap_eq_pdmpRate`, `hasLDP_pdmpLaw_of_posRate_unconditional`,
  `lemma_main_ldp`, `theorem_main_ldp`, `exists_nonvacuous_theorem_main_ldp`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 1 and Section 4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Poisson Chernoff Bounds and Exponential Tightness -/

section ExponentialTightness

/-- Exact moment generating function of `ProbabilityTheory.poissonMeasure r`:
$\mathbb{E}_{Y \sim \mathrm{Po}(r)}[e^{\theta Y}] = \exp(r(e^\theta - 1))$. -/
theorem mgf_poissonMeasure (r : ℝ≥0) (θ : ℝ) :
    ∫ n : ℕ, Real.exp (θ * (n : ℝ)) ∂(ProbabilityTheory.poissonMeasure r) =
      Real.exp ((r : ℝ) * (Real.exp θ - 1)) := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  have hterm : ∀ n : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • Real.exp (θ * (n : ℝ)) =
        Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp θ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [smul_eq_mul, mul_comm θ (n : ℝ), Real.exp_nat_mul, mul_pow]
    ring
  have hsum :
      (∑' n : ℕ,
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • Real.exp (θ * (n : ℝ))) =
      ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp θ) ^ n / (n.factorial : ℝ)) :=
    tsum_congr hterm
  rw [hsum, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp θ)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

/-- **Poisson Chernoff upper bound** (`Large-Deviations-Calcium-Channels-Final--3.tex:1092-1094`):
for any rate $r \ge 0$, threshold $p \in \mathbb{N}$, and tilt $\theta \ge 0$,
$\mathrm{Po}(r)\{n \mid p \le n\} \le \mathrm{ENNReal.ofReal}(\exp(r(e^\theta - 1) - \theta p))$. -/
theorem poissonMeasure_ge_le_chernoff (r : ℝ≥0) (p : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ProbabilityTheory.poissonMeasure r { n : ℕ | p ≤ n } ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1) - θ * (p : ℝ))) := by
  have hint : Integrable (fun n : ℕ ↦ Real.exp (θ * (n : ℝ)))
      (ProbabilityTheory.poissonMeasure r) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    have hterm : ∀ n : ℕ,
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * ‖Real.exp (θ * (n : ℝ))‖ =
          Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp θ) ^ n / (n.factorial : ℝ)) := by
      intro n
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm θ (n : ℝ), Real.exp_nat_mul, mul_pow]
      ring
    simp_rw [hterm]
    exact ((NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp θ)).summable).mul_left _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    hint (Real.exp (θ * (p : ℝ)))
  have hset : { n : ℕ | p ≤ n } ⊆ { n : ℕ | Real.exp (θ * (p : ℝ)) ≤ Real.exp (θ * (n : ℝ)) } := by
    intro n hn
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp] at hn ⊢
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hθ
  have hle1 : Real.exp (θ * (p : ℝ)) *
      (ProbabilityTheory.poissonMeasure r).real { n : ℕ | p ≤ n } ≤
      Real.exp ((r : ℝ) * (Real.exp θ - 1)) := by
    calc Real.exp (θ * (p : ℝ)) * (ProbabilityTheory.poissonMeasure r).real { n : ℕ | p ≤ n }
        ≤ Real.exp (θ * (p : ℝ)) *
            (ProbabilityTheory.poissonMeasure r).real
              { n : ℕ | Real.exp (θ * (p : ℝ)) ≤ Real.exp (θ * (n : ℝ)) } :=
          mul_le_mul_of_nonneg_left
            (measureReal_mono hset (measure_ne_top _ _)) (Real.exp_nonneg _)
      _ ≤ ∫ n : ℕ, Real.exp (θ * (n : ℝ)) ∂(ProbabilityTheory.poissonMeasure r) := hmarkov
      _ = Real.exp ((r : ℝ) * (Real.exp θ - 1)) := mgf_poissonMeasure r θ
  have hle2 : (ProbabilityTheory.poissonMeasure r).real { n : ℕ | p ≤ n } ≤
      Real.exp ((r : ℝ) * (Real.exp θ - 1) - θ * (p : ℝ)) := by
    have hmul : (ProbabilityTheory.poissonMeasure r).real { n : ℕ | p ≤ n } ≤
        Real.exp ((r : ℝ) * (Real.exp θ - 1)) * (Real.exp (θ * (p : ℝ)))⁻¹ := by
      rw [le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
      exact hle1
    calc (ProbabilityTheory.poissonMeasure r).real { n : ℕ | p ≤ n }
        ≤ Real.exp ((r : ℝ) * (Real.exp θ - 1)) * (Real.exp (θ * (p : ℝ)))⁻¹ := hmul
      _ = Real.exp ((r : ℝ) * (Real.exp θ - 1)) * Real.exp (-(θ * (p : ℝ))) := by
          rw [Real.exp_neg]
      _ = Real.exp ((r : ℝ) * (Real.exp θ - 1) - θ * (p : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.poissonMeasure r) _)]
  exact ENNReal.ofReal_le_ofReal hle2

/-- **Exponential Poisson tail decay (Lemma 4.4 proof, exponential Chernoff bound)**:
for any $L > 0$ and $R \ge 0$, there exists $p \in \mathbb{N}$ such that for all $N \ge 1$,
$\mathrm{Po}(N R)\{n \mid N p \le n\} \le \mathrm{ENNReal.ofReal}(\exp(-L N))$. -/
theorem poisson_tail_exp_decay (L R : ℝ) (hR : 0 ≤ R) :
    ∃ p : ℕ, ∀ N : ℕ,
      ProbabilityTheory.poissonMeasure (Real.toNNReal ((N : ℝ) * R)) { n : ℕ | N * p ≤ n } ≤
        ENNReal.ofReal (Real.exp (-L * (N : ℝ))) := by
  obtain ⟨p, hp⟩ := exists_nat_ge (R * (Real.exp 1 - 1) + L)
  refine ⟨p, fun N ↦ ?_⟩
  have hch := poissonMeasure_ge_le_chernoff (Real.toNNReal ((N : ℝ) * R)) (N * p) zero_le_one
  have hcoe : (Real.toNNReal ((N : ℝ) * R) : ℝ) = (N : ℝ) * R :=
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) hR)
  rw [hcoe, one_mul, Nat.cast_mul] at hch
  refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- **Exponential tightness criterion**: if for every
$L > 0$ there exists a compact set $\mathcal{K}_L \subseteq \Upsilon$ such that
$\limsup_{N \to \infty} N^{-1} \log P_N(\mathcal{K}_L^c) \le -L$, then $(P_N)$ is
exponentially tight in the sense of `TauCeti.Probability.IsExponentiallyTight`. -/
theorem isExponentiallyTight_of_compact_exhaustion
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X)
    (htight : ∀ L : ℝ, 0 < L → ∃ K : Set X, IsCompact K ∧
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P N Kᶜ)) atTop ≤
        ((-L : ℝ) : EReal)) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) P := by
  rw [isExponentiallyTight_def]
  intro L
  obtain ⟨K, hK_comp, hK_lim⟩ := htight ((L : ℝ) + 1) (by positivity)
  refine ⟨K, hK_comp, hK_lim.trans_lt ?_⟩
  rw [← EReal.coe_neg]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Compact exhaustion candidate $\mathcal{K}_L = \iota^{-1}(K_z \times K_x \times K_u) \subseteq
\Upsilon$ constructed from compact subsets of the flux, concentration, and slow-state spaces. -/
@[expose]
def pdmpCompactExhaustion {M d m : ℕ} (sys : PdmpSystem M d m)
    (Kz : Set (Fin M → MonotoneCadlagHalfLine))
    (Kx : Set (ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)))
    (Ku : Set C(ℝ≥0, Fin m → ℝ)) : Set (PdmpTrajectory sys) :=
  (PdmpTrajectory.embed (sys := sys)) ⁻¹' (Kz ×ˢ Kx ×ˢ Ku)

/-- **Compactness of $\mathcal{K}_L \subseteq \Upsilon$**:
since `PdmpTrajectory.embed` is a topological embedding with closed range
(`isClosed_range_pdmpTrajectory_embed`), the preimage of any product of compact sets
$K_z \times K_x \times K_u$ is compact in `PdmpTrajectory sys`. -/
theorem isCompact_pdmpCompactExhaustion {M d m : ℕ} (sys : PdmpSystem M d m)
    {Kz : Set (Fin M → MonotoneCadlagHalfLine)}
    {Kx : Set (ProbabilityTheory.SkorokhodSpace (Fin d → ℝ))}
    {Ku : Set C(ℝ≥0, Fin m → ℝ)}
    (hKz : IsCompact Kz) (hKx : IsCompact Kx) (hKu : IsCompact Ku) :
    IsCompact (pdmpCompactExhaustion sys Kz Kx Ku) :=
  (PdmpTrajectory.isInducing_embed (sys := sys)).isCompact_preimage
    (isClosed_range_pdmpTrajectory_embed sys) (hKz.prod (hKx.prod hKu))

/-- **`Lemma Exponential Tightness`**: for any coupled
PDMP system `sys`, the sequence of path laws `pdmpLaw sys` on `PdmpTrajectory sys` is
exponentially tight at speed $N^{-1}$ (`invSpeedReal (N : ℝ)`). -/
theorem lemma_exponential_tightness {M d m : ℕ} (sys : PdmpSystem M d m) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys) :=
  isExponentiallyTight_pdmpLaw sys

/-- Explicit compact-exhaustion statement of `Lemma Exponential Tightness`: for every $L > 0$,
there exists a compact set $\mathcal{K}_L \subseteq \Upsilon$ such that
$\limsup_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \notin \mathcal{K}_L) \le -L$. -/
theorem lemma_exponential_tightness_exists_compact {M d m : ℕ} (sys : PdmpSystem M d m)
    {L : ℝ} (hL : 0 < L) :
    ∃ K : Set (PdmpTrajectory sys), IsCompact K ∧
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (pdmpLaw sys N Kᶜ)) atTop ≤ ((-L : ℝ) : EReal) := by
  have htight := isExponentiallyTight_pdmpLaw sys
  rw [isExponentiallyTight_def] at htight
  obtain ⟨K, hK, hlim⟩ := htight ⟨L, hL.le⟩
  refine ⟨K, hK, hlim.le.trans_eq ?_⟩
  rw [← EReal.coe_neg]; rfl

end ExponentialTightness

/-! ### 2. Rate-Functional Time Change and Main LDP -/

section MainLDP

variable {M d m : ℕ} (sys : PdmpSystem M d m)

/-- **Algebraic rate-functional time-change identity**: when $\lambda > 0$, substituting
$\dot{z} = \dot{w} \lambda$ transforms the PDMP rate integrand into the Poisson entropy integrand
weighted by $\lambda$:
$\ell(\dot{z} / \lambda) \lambda = \ell(\dot{w}) \lambda$. -/
theorem pdmpRate_integrand_timeChange {lam wdot : ℝ} (hlam : 0 < lam) :
    reactionCost lam (wdot * lam) = poissonEntropy wdot * lam := by
  rw [reactionCost_of_pos hlam, mul_div_cancel_right₀ wdot hlam.ne', mul_comm]

private lemma measurable_poissonEntropy' : Measurable poissonEntropy := by
  have heq : poissonEntropy =
      fun a : ℝ ↦ if a ≤ 0 then (if a = 0 then 1 else 0) else a * Real.log a - a + 1 :=
    funext poissonEntropy_def
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const)
    (((measurable_id.mul Real.measurable_log).sub measurable_id).add measurable_const)

private lemma ae_nonneg_of_monotone_hasLocallyIntegrableDeriv {F : ℝ≥0 → ℝ} {f : ℝ → ℝ}
    (hmono : Monotone F) (hf : HasLocallyIntegrableDeriv F f) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ f x := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.2.1] with x hx hx_pos
  have hderiv := hx 0
  rw [hasDerivAt_iff_tendsto_slope_left_right] at hderiv
  refine ge_of_tendsto hderiv.2 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_gt : x < y := hy
  have hy_pos : 0 < y := lt_trans hx_pos hy_gt
  have hle : Real.toNNReal x ≤ Real.toNNReal y := Real.toNNReal_mono hy_gt.le
  have hFx : F (Real.toNNReal x) = F 0 + ∫ s in (0 : ℝ)..x, f s := by
    have h1 := hf.2.2 (Real.toNNReal x)
    rwa [Real.coe_toNNReal x hx_pos.le] at h1
  have hFy : F (Real.toNNReal y) = F 0 + ∫ s in (0 : ℝ)..y, f s := by
    have h1 := hf.2.2 (Real.toNNReal y)
    rwa [Real.coe_toNNReal y hy_pos.le] at h1
  have hdiff_nn : 0 ≤ (∫ s in (0 : ℝ)..y, f s) - (∫ s in (0 : ℝ)..x, f s) := by
    have hmono_xy := hmono hle
    linarith
  simp only [slope_def_field]
  exact div_nonneg hdiff_nn (sub_nonneg.mpr hy_gt.le)

private lemma locallyIntegrable_of_integrableOn_neg_pos {f : ℝ → ℝ}
    (hneg : ∀ N : ℕ, IntegrableOn f (Set.Icc (-(N : ℝ)) 0) volume)
    (hpos : ∀ N : ℕ, IntegrableOn f (Set.Ioc (0 : ℝ) (N : ℝ)) volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  by_cases hne : K.Nonempty
  · obtain ⟨M_K, hM_K⟩ := IsCompact.bddAbove (hK.image continuous_abs)
    obtain ⟨N, hN⟩ := exists_nat_ge (max M_K 0)
    have hK_sub : K ⊆ Set.Icc (-(N : ℝ)) (N : ℝ) := by
      intro t ht
      have habs : |t| ≤ (N : ℝ) :=
        (hM_K ⟨t, ht, rfl⟩).trans ((le_max_left M_K 0).trans hN)
      exact abs_le.mp habs
    have hunion : Set.Icc (-(N : ℝ)) (N : ℝ) = Set.Icc (-(N : ℝ)) 0 ∪ Set.Ioc (0 : ℝ) (N : ℝ) :=
      (Set.Icc_union_Ioc_eq_Icc (neg_nonpos.mpr (Nat.cast_nonneg N)) (Nat.cast_nonneg N)).symm
    exact (hunion ▸ (hneg N).union (hpos N)).mono_set hK_sub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact integrableOn_empty

/-- **Lebesgue change-of-variables formula along $\Lambda_\alpha(\omega, \cdot)$**: when
$\lambda_\alpha(x(s), u(s)) \ge \epsilon > 0$ for all $s \ge 0$, integrating any measurable
$g : \mathbb{R} \to \mathbb{R}_{\ge 0}\infty$ over $(0, \Lambda_\alpha(\omega, T)]$ equals
integrating $\lambda_\alpha(t) g(\Lambda_\alpha(\omega, t))$ over $(0, T]$. -/
theorem cumulIntensity_lintegral_change (ω : PdmpTrajectory sys) (α : Fin M) {eps : ℝ}
    (heps : 0 < eps)
    (hrate : ∀ s : ℝ≥0, eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    (T : ℝ≥0) {g : ℝ → ℝ≥0∞} :
    ∫⁻ r in Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T), g r =
      ∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ),
        ENNReal.ofReal (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
          g (cumulIntensity sys ω α (Real.toNNReal t)) := by
  let f : ℝ → ℝ := fun t ↦ cumulIntensity sys ω α (Real.toNNReal t)
  let f' : ℝ → ℝ := fun t ↦ sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))
  let D : Set ℝ := { t : ℝ | 0 < t ∧ t ≤ (T : ℝ) ∧ ¬ ContinuousAt ω.conc (Real.toNNReal t) }
  let s : Set ℝ := Set.Ioc (0 : ℝ) (T : ℝ) \ D
  have hD_count : D.Countable := by
    have hinj : Set.InjOn Real.toNNReal D := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      rw [← Real.coe_toNNReal t₁ ht₁.1.le, ← Real.coe_toNNReal t₂ ht₂.1.le, heq]
    have hmaps : Set.MapsTo Real.toNNReal D { r : ℝ≥0 | ¬ ContinuousAt ω.conc r } := fun _ ht ↦
      ht.2.2
    exact hmaps.countable_of_injOn hinj (countable_not_continuousAt_of_isCadlag ω.conc.isCadlag)
  have hD_meas : MeasurableSet D := hD_count.measurableSet
  have hs_meas : MeasurableSet s := measurableSet_Ioc.diff hD_meas
  have hf_mono : Monotone f := fun t₁ t₂ h ↦ cumulIntensity_mono sys ω α (Real.toNNReal_mono h)
  have hf_inj : Set.InjOn f (Set.Icc 0 (T : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ heq.symm (le_of_not_ge h12)).symm
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun r _ ↦ hrate r)
        (Real.toNNReal_mono h12) (by rw [Real.coe_toNNReal t₂ ht₂.1])
      rw [Real.coe_toNNReal t₁ ht₁.1, Real.coe_toNNReal t₂ ht₂.1] at hstep
      have hpos : 0 < eps * (t₂ - t₁) := mul_pos heps (sub_pos.mpr hlt)
      dsimp only [f] at heq
      linarith
  have hf_img_Ioc : f '' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
      have hpos : 0 < f t := by
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate u)
          zero_le (by rw [Real.coe_toNNReal t ht0.le])
        rw [Real.coe_toNNReal t ht0.le] at hstep
        simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero] at hstep
        linarith [mul_pos heps ht0]
      exact ⟨hpos, cumulIntensity_mono sys ω α (Real.toNNReal_le_iff_le_coe.mpr htT)⟩
    · rintro ⟨hr0, hrT⟩
      let u : ℝ≥0 := invCumulIntensity sys ω α r
      have hrT' : r ≤ cumulIntensity sys ω α (Real.toNNReal (T : ℝ)) := by
        simpa [Real.toNNReal_coe] using hrT
      refine ⟨(u : ℝ), ⟨?_, ?_⟩, ?_⟩
      · by_contra hu0
        push Not at hu0
        have heq0 : u = 0 := nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp hu0)
        have hval := cumulIntensity_invCumulIntensity sys ω α hr0.le hrT'
        change cumulIntensity sys ω α u = r at hval
        rw [heq0, cumulIntensity_zero] at hval
        linarith
      · have hmem : (T : ℝ) ∈ { t : ℝ | 0 ≤ t ∧ r ≤ cumulIntensity sys ω α (Real.toNNReal t) } :=
          ⟨NNReal.coe_nonneg T, by simpa [Real.toNNReal_coe] using hrT⟩
        have hle :
            sInf { t : ℝ | 0 ≤ t ∧ r ≤ cumulIntensity sys ω α (Real.toNNReal t) } ≤ (T : ℝ) :=
          csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem
        exact (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hle))
      · dsimp only [f]
        rw [Real.toNNReal_coe]
        exact cumulIntensity_invCumulIntensity sys ω α hr0.le hrT'
  have hf_img_s : f '' s = Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T) \ f '' D := by
    ext r
    simp only [s, Set.mem_image, Set.mem_sdiff, Set.mem_Ioc]
    constructor
    · rintro ⟨t, ⟨⟨ht0, htT⟩, htD⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hmem : f t ∈ f '' Set.Ioc (0 : ℝ) (T : ℝ) := ⟨t, ⟨ht0, htT⟩, rfl⟩
        rw [hf_img_Ioc] at hmem
        exact hmem
      · rintro ⟨t', ht'D, heq⟩
        exact htD ((hf_inj ⟨ht'D.1.le, ht'D.2.1⟩ ⟨ht0.le, htT⟩ heq) ▸ ht'D)
    · rintro ⟨hr, hrD⟩
      have hmem : r ∈ f '' Set.Ioc (0 : ℝ) (T : ℝ) := by
        rw [hf_img_Ioc]; exact hr
      obtain ⟨t, ⟨ht0, htT⟩, rfl⟩ := hmem
      exact ⟨t, ⟨⟨ht0, htT⟩, fun htD ↦ hrD ⟨t, htD, rfl⟩⟩, rfl⟩
  have hf'_deriv : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t := by
    intro t ht
    have ht0 : 0 < t := ht.1.1
    have hcont_conc : ContinuousAt ω.conc (Real.toNNReal t) := by
      by_contra hdisc
      exact ht.2 ⟨ht0, ht.1.2, hdisc⟩
    have hcont_f' : ContinuousAt f' t := by
      have h1 : ContinuousAt (fun r : ℝ ↦ ω.conc (Real.toNNReal r)) t :=
        hcont_conc.comp continuous_real_toNNReal.continuousAt
      have h2 : ContinuousAt (fun r : ℝ ↦ ω.slow (Real.toNNReal r)) t :=
        (ω.slow.continuous.comp continuous_real_toNNReal).continuousAt
      exact (continuous_rate_prod sys α).continuousAt.comp (h1.prodMk h2)
    have hmeas : StronglyMeasurableAtFilter f' (𝓝 t) := by
      have hsm : StronglyMeasurable f' :=
        (continuous_rate_prod sys α).comp_stronglyMeasurable
          (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
            ω.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable).prodMk
            (ω.slow.continuous.stronglyMeasurable.comp_measurable
              continuous_real_toNNReal.measurable))
      exact hsm.stronglyMeasurableAtFilter
    have hd := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_rate_along sys ω α 0 t) hmeas hcont_f'
    have hev : (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, f' r) =ᶠ[𝓝 t] f := by
      filter_upwards [eventually_gt_nhds ht0] with u hu
      dsimp only [f]
      rw [cumulIntensity_def, Real.coe_toNNReal u hu.le]
    exact (hd.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    hs_meas hf'_deriv (hf_mono.monotoneOn s) g
  have hae_img : f '' s =ᵐ[volume] Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T) := by
    rw [hf_img_s, ae_eq_set]
    refine ⟨?_, ?_⟩
    · simp
    · refine measure_mono_null (fun r hr ↦ ?_) ((hD_count.image f).measure_zero volume)
      simp only [Set.mem_sdiff, not_and, Classical.not_not] at hr
      exact hr.2 hr.1
  have hae_s : s =ᵐ[volume] Set.Ioc (0 : ℝ) (T : ℝ) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · simp [s]
    · refine measure_mono_null (fun t ht ↦ ?_) (hD_count.measure_zero volume)
      simp only [s, Set.mem_sdiff, not_and, Classical.not_not] at ht
      exact ht.2 ht.1
  rw [← Measure.restrict_congr_set hae_img, hchg, Measure.restrict_congr_set hae_s]

/-- **Global Lebesgue change-of-variables formula on $(0, \infty)$ along
$\Lambda_\alpha(\omega, \cdot)$**. -/
theorem cumulIntensity_lintegral_change_Ioi (ω : PdmpTrajectory sys) (α : Fin M) {eps : ℝ}
    (heps : 0 < eps)
    (hrate : ∀ s : ℝ≥0, eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in Set.Ioi (0 : ℝ), g r =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
          g (cumulIntensity sys ω α (Real.toNNReal t)) := by
  let g_t : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
      g (cumulIntensity sys ω α (Real.toNNReal t))
  have hg_t : Measurable g_t := by
    have hrate_m : Measurable
        (fun t : ℝ ↦ sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) :=
      (continuous_rate_prod sys α).measurable.comp
        (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
          ω.conc.isRightContinuous).measurable.comp continuous_real_toNNReal.measurable).prodMk
          (ω.slow.continuous.measurable.comp continuous_real_toNNReal.measurable))
    exact (ENNReal.measurable_ofReal.comp hrate_m).mul
      (hg.comp (continuous_cumulIntensity_toNNReal sys ω α).measurable)
  let G_r : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioc (0 : ℝ) (cumulIntensity sys ω α n)).indicator g
  let G_t : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioc (0 : ℝ) (n : ℝ)).indicator g_t
  have hGr_mono : Monotone G_r := fun a b hab r ↦
    Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (cumulIntensity_mono sys ω α (Nat.cast_le.mpr hab)))
      (fun _ ↦ bot_le) r
  have hGt_mono : Monotone G_t := fun a b hab t ↦
    Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hab))
      (fun _ ↦ bot_le) t
  have hGr_sup : (⨆ n, G_r n) = (Set.Ioi (0 : ℝ)).indicator g := by
    ext r
    rw [iSup_apply]
    by_cases hr0 : 0 < r
    · rw [Set.indicator_of_mem hr0]
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_apply_le fun _ ↦ le_rfl) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (r / eps)
      have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate u)
        (zero_le (a := (n : ℝ≥0))) le_rfl
      simp only [NNReal.coe_zero, NNReal.coe_natCast, cumulIntensity_zero, sub_zero] at hstep
      have hle : r ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hn
      have hmem : r ∈ Set.Ioc (0 : ℝ) (cumulIntensity sys ω α n) := ⟨hr0, by linarith⟩
      exact le_iSup_of_le n (by simp [G_r, Set.indicator_of_mem hmem])
    · rw [Set.indicator_of_notMem hr0]
      have h0 : ∀ n, G_r n r = 0 := fun n ↦
        Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc (0 : ℝ) _) ↦ hr0 h.1) _
      simp [h0]
  have hGt_sup : (⨆ n, G_t n) = (Set.Ioi (0 : ℝ)).indicator g_t := by
    ext t
    rw [iSup_apply]
    by_cases ht0 : 0 < t
    · rw [Set.indicator_of_mem ht0]
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_apply_le fun _ ↦ le_rfl) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have hmem : t ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨ht0, hn⟩
      exact le_iSup_of_le n (by simp [G_t, Set.indicator_of_mem hmem])
    · rw [Set.indicator_of_notMem ht0]
      have h0 : ∀ n, G_t n t = 0 := fun n ↦
        Set.indicator_of_notMem (fun (h : t ∈ Set.Ioc (0 : ℝ) _) ↦ ht0 h.1) _
      simp [h0]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi, ← hGr_sup,
    ← MeasureTheory.lintegral_indicator measurableSet_Ioi, ← hGt_sup]
  simp_rw [iSup_apply]
  rw [MeasureTheory.lintegral_iSup (fun n ↦ hg.indicator measurableSet_Ioc) hGr_mono,
    MeasureTheory.lintegral_iSup (fun n ↦ hg_t.indicator measurableSet_Ioc) hGt_mono]
  refine iSup_congr fun n ↦ ?_
  dsimp only [G_r, G_t, g_t]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioc,
    MeasureTheory.lintegral_indicator measurableSet_Ioc]
  exact cumulIntensity_lintegral_change sys ω α heps hrate n

/-- **Rate-functional time-change equality**:
for any trajectory $\omega \in \Upsilon$ with uniformly positive intensities
$\lambda_\alpha(x(s), u(s)) \ge \epsilon > 0$ on $[0, \infty)$ and time-rescaled trajectory
$y = \Psi(\omega) \in \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$ satisfying
$z_\alpha(t) = y_\alpha(\mathrm{toNNReal}(\Lambda_\alpha(\omega, t)))$, the PDMP rate functional
equals the Poisson rate functional evaluated at $y$:
$\mathcal{J}(\omega) = \mathcal{I}(y)$. -/
theorem pdmpRate_eq_poissonRate_of_timeRescale (ω : PdmpTrajectory sys)
    (y : Fin M → MonotoneCadlagHalfLine) {eps : ℝ} (heps : 0 < eps)
    (hrate : ∀ (α : Fin M) (s : ℝ≥0), eps ≤ sys.rate α (ω.conc s) (ω.slow s))
    (hy : ∀ (α : Fin M) (t : ℝ≥0),
      ω.flux α t = y α (Real.toNNReal (cumulIntensity sys ω α t))) :
    pdmpRate sys ω = poissonRate y := by
  have hy_inv : ∀ (α : Fin M) (r : ℝ≥0),
      y α r = timeRescaleFlux sys ω α (r : ℝ) := by
    intro α r
    obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / eps)
    have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate α u)
      (zero_le (a := (n : ℝ≥0))) le_rfl
    simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
    have hrT : (r : ℝ) ≤ cumulIntensity sys ω α (Real.toNNReal (n : ℝ)) := by
      rw [Real.toNNReal_natCast]
      have hle : (r : ℝ) ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hn
      linarith
    rw [timeRescaleFlux_def, hy α (invCumulIntensity sys ω α (r : ℝ)),
      cumulIntensity_invCumulIntensity sys ω α (NNReal.coe_nonneg r) hrT, Real.toNNReal_coe]
  refine le_antisymm ?_ ?_
  · rw [poissonRate_def, le_iInf_iff]
    intro ydot
    rw [le_iInf_iff]
    intro hydot
    let ydot' : Fin M → ℝ → ℝ := fun α r ↦ max (ydot α r) 0
    have hydot'_nonneg : ∀ α r, 0 ≤ ydot' α r := fun _ _ ↦ le_max_right _ _
    have hydot'_ae : ∀ α, ydot' α =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ydot α := fun α ↦ by
      filter_upwards [ae_nonneg_of_monotone_hasLocallyIntegrableDeriv (y α).monotone' (hydot α)]
        with r hr
      exact max_eq_left hr
    have hydot'_meas : ∀ α, Measurable (ydot' α) := fun α ↦
      (hydot α).1.max measurable_const
    let zdot : Fin M → ℝ → ℝ := fun α t ↦
      ydot' α (cumulIntensity sys ω α (Real.toNNReal t)) *
        sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))
    have hzdot_meas : ∀ α, Measurable (zdot α) := by
      intro α
      have hlam_m : Measurable fun t : ℝ ↦
          sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) :=
        (continuous_rate_prod sys α).measurable.comp
          (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
            ω.conc.isRightContinuous).measurable.comp continuous_real_toNNReal.measurable).prodMk
            (ω.slow.continuous.measurable.comp continuous_real_toNNReal.measurable))
      exact ((hydot'_meas α).comp (continuous_cumulIntensity_toNNReal sys ω α).measurable).mul
        hlam_m
    have hzdot_loc : ∀ α, HasLocallyIntegrableDeriv (ω.flux α) (zdot α) := by
      intro α
      have hy_fin_bound : ∀ T : ℝ≥0,
          (∫⁻ r in Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T), ENNReal.ofReal (ydot' α r)) < ⊤ := by
        intro T
        have hint_on : IntegrableOn (ydot' α)
            (Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T)) volume := by
          have h1 : IntegrableOn (ydot α)
              (Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T)) volume :=
            ((hydot α).2.1.integrableOn_isCompact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self
          refine h1.congr_fun_ae ?_
          have hsub : Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T) ⊆ Set.Ioi (0 : ℝ) :=
            Set.Ioc_subset_Ioi_self
          exact Filter.EventuallyEq.symm
            (ae_mono (Measure.restrict_mono hsub le_rfl) (hydot'_ae α))
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦ hydot'_nonneg α r)).mp
          hint_on.hasFiniteIntegral
      have hzdot_int : ∀ T : ℝ≥0,
          (∫ t in (0 : ℝ)..(T : ℝ), zdot α t) = ω.flux α T - ω.flux α 0 := by
        intro T
        have hpos_int : (∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (zdot α t)) =
            ∫⁻ r in Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T), ENNReal.ofReal (ydot' α r) := by
          have hchg := cumulIntensity_lintegral_change sys ω α heps (hrate α) T
            (g := fun r ↦ ENNReal.ofReal (ydot' α r))
          rw [hchg]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          dsimp only [zdot]
          rw [ENNReal.ofReal_mul (hydot'_nonneg α _), mul_comm]
        have hy_T := (hydot α).2.2 (Real.toNNReal (cumulIntensity sys ω α T))
        rw [Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω α T)] at hy_T
        have hy_int_eq : (∫ r in (0 : ℝ)..(cumulIntensity sys ω α T), ydot' α r) =
            ∫ r in (0 : ℝ)..(cumulIntensity sys ω α T), ydot α r := by
          rw [intervalIntegral.integral_of_le (cumulIntensity_nonneg sys ω α T),
            intervalIntegral.integral_of_le (cumulIntensity_nonneg sys ω α T)]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          rw [← ae_restrict_iff' measurableSet_Ioc]
          have hsub : Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T) ⊆ Set.Ioi (0 : ℝ) :=
            Set.Ioc_subset_Ioi_self
          exact ae_mono (Measure.restrict_mono hsub le_rfl) (hydot'_ae α)
        have hz_fin : (∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (zdot α t)) < ⊤ := by
          rw [hpos_int]; exact hy_fin_bound T
        have hz_int_on : IntegrableOn (zdot α) (Set.Ioc (0 : ℝ) (T : ℝ)) volume :=
          ⟨(hzdot_meas α).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦
              mul_nonneg (hydot'_nonneg α _) (sys.rate_nonneg α _ _))).mpr hz_fin⟩
        have hy'_int_on : IntegrableOn (ydot' α)
            (Set.Ioc (0 : ℝ) (cumulIntensity sys ω α T)) volume :=
          ⟨(hydot'_meas α).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦ hydot'_nonneg α r)).mpr
              (hy_fin_bound T)⟩
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
          integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun t ↦ mul_nonneg (hydot'_nonneg α _) (sys.rate_nonneg α _ _))
            hz_int_on.1,
          hpos_int,
          ← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun r ↦ hydot'_nonneg α r) hy'_int_on.1,
          ← intervalIntegral.integral_of_le (cumulIntensity_nonneg sys ω α T), hy_int_eq]
        rw [hy α T, hy α 0, cumulIntensity_zero, Real.toNNReal_zero]
        linarith
      refine ⟨hzdot_meas α, locallyIntegrable_of_integrableOn_neg_pos
        (fun N ↦ ?_) (fun N ↦ ?_), fun T ↦ by linarith [hzdot_int T]⟩
      · have hae : (fun _ : ℝ ↦ ydot' α 0 * sys.rate α (ω.conc 0) (ω.slow 0)) =ᵐ[
            volume.restrict (Set.Icc (-(N : ℝ)) 0)] zdot α :=
          MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
            simp [zdot, Real.toNNReal_of_nonpos ht.2]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun_ae hae
      · have hpos_l : (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (zdot α t)) < ⊤ := by
          have hchg := cumulIntensity_lintegral_change sys ω α heps (hrate α) (N : ℝ≥0)
            (g := fun r ↦ ENNReal.ofReal (ydot' α r))
          have heq_l : (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (zdot α t)) =
              ∫⁻ r in Set.Ioc (0 : ℝ) (cumulIntensity sys ω α (N : ℝ≥0)),
                ENNReal.ofReal (ydot' α r) := by
            rw [hchg]
            refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            dsimp only [zdot]
            rw [ENNReal.ofReal_mul (hydot'_nonneg α _), mul_comm]
          rw [heq_l]
          exact hy_fin_bound (N : ℝ≥0)
        exact ⟨(hzdot_meas α).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦
            mul_nonneg (hydot'_nonneg α _) (sys.rate_nonneg α _ _))).mpr hpos_l⟩
    refine iInf₂_le_of_le zdot hzdot_loc ?_
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hlam_pos : ∀ t : ℝ,
        0 < sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) := fun t ↦
      lt_of_lt_of_le heps (hrate α (Real.toNNReal t))
    have hcost_eq : ∀ t : ℝ,
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)))
          (zdot α t) =
        ENNReal.ofReal (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
          ENNReal.ofReal (poissonEntropy (ydot' α (cumulIntensity sys ω α (Real.toNNReal t)))) := by
      intro t
      have hq_nn : 0 ≤ zdot α t := by
        dsimp only [zdot, ydot']
        exact mul_nonneg (le_max_right _ _) (hlam_pos t).le
      rw [reactionCostENN_of_pos_of_nonneg (hlam_pos t) hq_nn,
        pdmpRate_integrand_timeChange (hlam_pos t),
        ENNReal.ofReal_mul (poissonEntropy_nonneg (hydot'_nonneg α _)), mul_comm]
    simp_rw [hcost_eq]
    rw [← cumulIntensity_lintegral_change_Ioi sys ω α heps (hrate α)
      (g := fun r ↦ ENNReal.ofReal (poissonEntropy (ydot' α r)))
      (ENNReal.measurable_ofReal.comp (measurable_poissonEntropy'.comp (hydot'_meas α)))]
    refine le_of_eq (MeasureTheory.lintegral_congr_ae ?_)
    filter_upwards [hydot'_ae α] with r hr
    rw [hr]
  · rw [pdmpRate_def, le_iInf_iff]
    intro zdot
    rw [le_iInf_iff]
    intro hzdot
    let zdot' : Fin M → ℝ → ℝ := fun α t ↦ max (zdot α t) 0
    have hzdot'_nonneg : ∀ α t, 0 ≤ zdot' α t := fun _ _ ↦ le_max_right _ _
    have hzdot'_ae : ∀ α, zdot' α =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] zdot α := fun α ↦ by
      filter_upwards
        [ae_nonneg_of_monotone_hasLocallyIntegrableDeriv (ω.flux α).monotone' (hzdot α)]
        with t ht
      exact max_eq_left ht
    have hzdot'_meas : ∀ α, Measurable (zdot' α) := fun α ↦ (hzdot α).1.max measurable_const
    let invReal : Fin M → ℝ → ℝ := fun α r ↦ (invCumulIntensity sys ω α r : ℝ)
    have hinv_mono : ∀ α, Monotone (invReal α) := by
      intro α r₁ r₂ hr
      dsimp only [invReal]
      rw [NNReal.coe_le_coe]
      rcases le_total r₂ 0 with hr₂ | hr₂
      · have hr₁ : r₁ ≤ 0 := hr.trans hr₂
        have h0 : ∀ r ≤ 0, invCumulIntensity sys ω α r = 0 := fun r hr0 ↦ by
          apply le_antisymm _ (OrderBot.bot_le _)
          refine Real.toNNReal_le_iff_le_coe.mpr (csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_)
          exact ⟨le_rfl, by simpa using hr0.trans (cumulIntensity_nonneg sys ω α 0)⟩
        rw [h0 r₁ hr₁, h0 r₂ hr₂]
      · obtain ⟨n, hn⟩ := exists_nat_ge (r₂ / eps)
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate α u)
          (zero_le (a := (n : ℝ≥0))) le_rfl
        simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
        have hr₂_le : r₂ ≤ cumulIntensity sys ω α (Real.toNNReal (n : ℝ)) := by
          rw [Real.toNNReal_natCast]
          have hle : r₂ ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hn
          linarith
        have hS₂_ne : { s : ℝ | 0 ≤ s ∧ r₂ ≤ cumulIntensity sys ω α (Real.toNNReal s) }.Nonempty :=
          ⟨(n : ℝ), Nat.cast_nonneg n, hr₂_le⟩
        exact Real.toNNReal_mono (csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hS₂_ne
          fun s hs ↦ ⟨hs.1, hr.trans hs.2⟩)
    have hinv_meas : ∀ α, Measurable (invReal α) := fun α ↦ (hinv_mono α).measurable
    let ydot : Fin M → ℝ → ℝ := fun α r ↦
      zdot' α (invReal α r) /
        sys.rate α (ω.conc (Real.toNNReal (invReal α r))) (ω.slow (Real.toNNReal (invReal α r)))
    have hydot_meas : ∀ α, Measurable (ydot α) := by
      intro α
      have hlam_m : Measurable fun r : ℝ ↦
          sys.rate α (ω.conc (Real.toNNReal (invReal α r)))
            (ω.slow (Real.toNNReal (invReal α r))) :=
        (continuous_rate_prod sys α).measurable.comp
          (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
            ω.conc.isRightContinuous).measurable.comp
              (continuous_real_toNNReal.measurable.comp (hinv_meas α))).prodMk
            (ω.slow.continuous.measurable.comp
              (continuous_real_toNNReal.measurable.comp (hinv_meas α))))
      exact ((hzdot'_meas α).comp (hinv_meas α)).div hlam_m
    have hydot_nn : ∀ α r, 0 ≤ ydot α r := fun α r ↦
      div_nonneg (hzdot'_nonneg α _) (sys.rate_nonneg α _ _)
    have hydot_loc : ∀ α, HasLocallyIntegrableDeriv (y α) (ydot α) := by
      intro α
      have hz_fin_bound : ∀ T : ℝ≥0,
          (∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (zdot' α t)) < ⊤ := by
        intro T
        have h1 : IntegrableOn (zdot' α) (Set.Ioc (0 : ℝ) (T : ℝ)) volume :=
          (((hzdot α).2.1.integrableOn_isCompact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self).congr_fun_ae
            (Filter.EventuallyEq.symm
              (ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) (hzdot'_ae α)))
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ hzdot'_nonneg α t)).mp
          h1.hasFiniteIntegral
      have hydot_int : ∀ R : ℝ≥0, (∫ r in (0 : ℝ)..(R : ℝ), ydot α r) = y α R - y α 0 := by
        intro R
        let T : ℝ≥0 := invCumulIntensity sys ω α (R : ℝ)
        obtain ⟨n, hn⟩ := exists_nat_ge ((R : ℝ) / eps)
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate α u)
          (zero_le (a := (n : ℝ≥0))) le_rfl
        simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
        have hR_le : (R : ℝ) ≤ cumulIntensity sys ω α (Real.toNNReal (n : ℝ)) := by
          rw [Real.toNNReal_natCast]
          have hle : (R : ℝ) ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hn
          linarith
        have hcum_T : cumulIntensity sys ω α T = (R : ℝ) :=
          cumulIntensity_invCumulIntensity sys ω α (NNReal.coe_nonneg R) hR_le
        have hpos_int : (∫⁻ r in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (ydot α r)) =
            ∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (zdot' α t) := by
          have hchg := cumulIntensity_lintegral_change sys ω α heps (hrate α) T
            (g := fun r ↦ ENNReal.ofReal (ydot α r))
          rw [← hcum_T, hchg]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          have ht0 : 0 ≤ t := ht.1.le
          have hinv_t : invReal α (cumulIntensity sys ω α (Real.toNNReal t)) = t := by
            dsimp only [invReal]
            rw [invCumulIntensity_cumulIntensity sys ω α heps (fun u _ ↦ hrate α u) le_rfl,
              Real.coe_toNNReal t ht0]
          have hlam_pos : 0 < sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) :=
            lt_of_lt_of_le heps (hrate α (Real.toNNReal t))
          dsimp only [ydot]
          rw [hinv_t, ← ENNReal.ofReal_mul hlam_pos.le, mul_div_cancel₀ _ hlam_pos.ne']
        have hz_T := (hzdot α).2.2 T
        have hz_int_eq :
            (∫ t in (0 : ℝ)..(T : ℝ), zdot' α t) = ∫ t in (0 : ℝ)..(T : ℝ), zdot α t := by
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
            intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          rw [← ae_restrict_iff' measurableSet_Ioc]
          exact ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) (hzdot'_ae α)
        have hy_fin : (∫⁻ r in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (ydot α r)) < ⊤ := by
          rw [hpos_int]; exact hz_fin_bound T
        have hy_int_on : IntegrableOn (ydot α) (Set.Ioc (0 : ℝ) (R : ℝ)) volume :=
          ⟨(hydot_meas α).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦ hydot_nn α r)).mpr hy_fin⟩
        have hz'_int_on : IntegrableOn (zdot' α) (Set.Ioc (0 : ℝ) (T : ℝ)) volume :=
          ⟨(hzdot'_meas α).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ hzdot'_nonneg α t)).mpr
              (hz_fin_bound T)⟩
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg R),
          integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun r ↦ hydot_nn α r) hy_int_on.1,
          hpos_int,
          ← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun t ↦ hzdot'_nonneg α t) hz'_int_on.1,
          ← intervalIntegral.integral_of_le (NNReal.coe_nonneg T), hz_int_eq,
          hy_inv α R, hy_inv α 0, timeRescaleFlux_def, timeRescaleFlux_def]
        have hinv0 : invCumulIntensity sys ω α 0 = 0 := by
          have := invCumulIntensity_cumulIntensity sys ω α heps (fun u _ ↦ hrate α u)
            (t := 0) le_rfl
          simpa using this
        rw [NNReal.coe_zero, hinv0]
        dsimp only [T]
        linarith [hz_T]
      refine ⟨hydot_meas α, locallyIntegrable_of_integrableOn_neg_pos
        (fun N ↦ ?_) (fun N ↦ ?_), fun R ↦ by linarith [hydot_int R]⟩
      · have hae : (fun _ : ℝ ↦ ydot α 0) =ᵐ[volume.restrict (Set.Icc (-(N : ℝ)) 0)] ydot α :=
          MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ by
            have hinv_r : invCumulIntensity sys ω α r = 0 := by
              apply le_antisymm _ (OrderBot.bot_le _)
              refine Real.toNNReal_le_iff_le_coe.mpr (csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_)
              exact ⟨le_rfl, by simpa using hr.2.trans (cumulIntensity_nonneg sys ω α 0)⟩
            have hinv_0 : invCumulIntensity sys ω α 0 = 0 := by
              apply le_antisymm _ (OrderBot.bot_le _)
              refine Real.toNNReal_le_iff_le_coe.mpr (csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_)
              exact ⟨le_rfl, by simp⟩
            simp [ydot, invReal, hinv_r, hinv_0]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun_ae hae
      · let T : ℝ≥0 := invCumulIntensity sys ω α (N : ℝ)
        obtain ⟨k, hk⟩ := exists_nat_ge ((N : ℝ) / eps)
        have hstep := cumulIntensity_sub_ge_of_rate_ge sys ω α (fun u _ ↦ hrate α u)
          (zero_le (a := (k : ℝ≥0))) le_rfl
        simp only [cumulIntensity_zero, sub_zero, NNReal.coe_zero, NNReal.coe_natCast] at hstep
        have hN_le : (N : ℝ) ≤ cumulIntensity sys ω α (Real.toNNReal (k : ℝ)) := by
          rw [Real.toNNReal_natCast]
          have hle : (N : ℝ) ≤ (k : ℝ) * eps := (div_le_iff₀ heps).mp hk
          linarith
        have hcum_T : cumulIntensity sys ω α T = (N : ℝ) :=
          cumulIntensity_invCumulIntensity sys ω α (Nat.cast_nonneg N) hN_le
        have hpos_l : (∫⁻ r in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (ydot α r)) < ⊤ := by
          have hchg := cumulIntensity_lintegral_change sys ω α heps (hrate α) T
            (g := fun r ↦ ENNReal.ofReal (ydot α r))
          rw [← hcum_T, hchg]
          have heq_l : (∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ),
              ENNReal.ofReal (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
                ENNReal.ofReal (ydot α (cumulIntensity sys ω α (Real.toNNReal t)))) =
              ∫⁻ t in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (zdot' α t) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            have ht0 : 0 ≤ t := ht.1.le
            have hinv_t : invReal α (cumulIntensity sys ω α (Real.toNNReal t)) = t := by
              dsimp only [invReal]
              rw [invCumulIntensity_cumulIntensity sys ω α heps (fun u _ ↦ hrate α u) le_rfl,
                Real.coe_toNNReal t ht0]
            have hlam_pos : 0 < sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) :=
              lt_of_lt_of_le heps (hrate α (Real.toNNReal t))
            dsimp only [ydot]
            rw [hinv_t, ← ENNReal.ofReal_mul hlam_pos.le, mul_div_cancel₀ _ hlam_pos.ne']
          rw [heq_l]
          exact hz_fin_bound T
        exact ⟨(hydot_meas α).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦ hydot_nn α r)).mpr hpos_l⟩
    refine iInf₂_le_of_le ydot hydot_loc ?_
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [cumulIntensity_lintegral_change_Ioi sys ω α heps (hrate α)
      (g := fun r ↦ ENNReal.ofReal (poissonEntropy (ydot α r)))
      (ENNReal.measurable_ofReal.comp (measurable_poissonEntropy'.comp (hydot_meas α)))]
    have hcost_ae :
        (fun t : ℝ ↦ ENNReal.ofReal
            (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) *
          ENNReal.ofReal (poissonEntropy (ydot α (cumulIntensity sys ω α (Real.toNNReal t))))) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))]
        (fun t : ℝ ↦ reactionCostENN
          (sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t))) (zdot α t)) := by
      filter_upwards [hzdot'_ae α, ae_restrict_mem measurableSet_Ioi] with t ht_ae ht_pos
      have hinv_t : invReal α (cumulIntensity sys ω α (Real.toNNReal t)) = t := by
        dsimp only [invReal]
        rw [invCumulIntensity_cumulIntensity sys ω α heps (fun u _ ↦ hrate α u) le_rfl,
          Real.coe_toNNReal t ht_pos.le]
      have hlam_pos : 0 < sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) :=
        lt_of_lt_of_le heps (hrate α (Real.toNNReal t))
      have hq_nn : 0 ≤ zdot α t := ht_ae ▸ hzdot'_nonneg α t
      dsimp only [ydot]
      rw [hinv_t, ht_ae,
        ← ENNReal.ofReal_mul hlam_pos.le,
        reactionCostENN_of_pos_of_nonneg hlam_pos hq_nn,
        reactionCost_of_pos hlam_pos]
    exact le_of_eq (MeasureTheory.lintegral_congr_ae hcost_ae)

/-- For any uniformly positive-rate PDMP system, `poissonRate (timeRescaleMap sys hε hpos ω)`
agrees pointwise with `pdmpRate sys ω`. -/
theorem poissonRate_timeRescaleMap_eq_pdmpRate {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ α x u, ε ≤ sys.rate α x u) (ω : PdmpTrajectory sys) :
    poissonRate (timeRescaleMap sys hε hpos ω) = pdmpRate sys ω := by
  refine (pdmpRate_eq_poissonRate_of_timeRescale sys ω (timeRescaleMap sys hε hpos ω)
    hε (fun α s ↦ hpos α (ω.conc s) (ω.slow s)) fun α t ↦ ?_).symm
  rw [timeRescaleMap_apply, timeRescaleFlux_def,
    Real.coe_toNNReal _ (cumulIntensity_nonneg sys ω α t),
    invCumulIntensity_cumulIntensity sys ω α hε (fun s _ ↦ hpos α _ _) le_rfl]

/-- Unconditional global Large Deviation Principle for `pdmpLaw sys` with explicit rate
`pdmpRate sys` whenever every reaction rate is uniformly bounded below by $\varepsilon > 0$. -/
theorem hasLDP_pdmpLaw_of_posRate_unconditional {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ α x u, ε ≤ sys.rate α x u) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys) (pdmpRate sys) := by
  have hldp := hasLDP_pdmpLaw_of_posRate sys hε hpos (isExponentiallyTight_pdmpLaw sys)
  have hfun : poissonRate ∘ timeRescaleMap sys hε hpos = pdmpRate sys :=
    funext (poissonRate_timeRescaleMap_eq_pdmpRate sys hε hpos)
  rwa [hfun] at hldp

/-- **`Lemma Main LDP`**: for any coupled PDMP system `sys` and any
closed set $\mathcal{A} \subseteq \Upsilon$ and open set $\mathcal{O} \subseteq \Upsilon$ on which
all reaction rates remain uniformly positive over every finite horizon $[0, T]$, the path laws
`pdmpLaw sys` satisfy the closed-set upper bound and open-set lower bound with good rate function
`pdmpRate sys`. -/
theorem lemma_main_ldp
    {A O : Set (PdmpTrajectory sys)} (hA : IsClosed A) (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ A ∪ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) :
    IsGoodRateFunction (pdmpRate sys) ∧
      (limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N A)) atTop ≤
        -((⨅ ω ∈ A, pdmpRate sys ω : ℝ≥0∞) : EReal)) ∧
      (-((⨅ ω ∈ O, pdmpRate sys ω : ℝ≥0∞) : EReal) ≤
        liminf (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N O)) atTop) := by
  have hposA : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ A, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s) := by
    intro T; obtain ⟨ε, hε, h⟩ := hpos T; exact ⟨ε, hε, fun ω hω ↦ h ω (Or.inl hω)⟩
  have hposO : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s) := by
    intro T; obtain ⟨ε, hε, h⟩ := hpos T; exact ⟨ε, hε, fun ω hω ↦ h ω (Or.inr hω)⟩
  refine ⟨isGoodRateFunction_pdmpRate sys, ?_, ?_⟩
  · exact pdmpLaw_upper_bound_of_posRate_on sys (fun sys' ↦ isExponentiallyTight_pdmpLaw sys')
      (fun sys' _ hε hpos' ω ↦ poissonRate_timeRescaleMap_eq_pdmpRate sys' hε hpos' ω) hA hposA
  · exact pdmpLaw_lower_bound_of_posRate_on sys (fun sys' ↦ isExponentiallyTight_pdmpLaw sys')
      (fun sys' _ hε hpos' ω ↦ poissonRate_timeRescaleMap_eq_pdmpRate sys' hε hpos' ω) hO hposO

/-- **`Theorem Main LDP`**: for any coupled PDMP system `sys` and any
closed set $\mathcal{A} \subseteq \Upsilon$ and open set $\mathcal{O} \subseteq \Upsilon$ such
that for every $T > 0$,
$\inf_{(z, x, u) \in \mathcal{A} \cup \mathcal{O}} \inf_{\alpha \in \mathscr{R}} \inf_{s \in [0, T]}
\lambda_\alpha(x(s), u(s)) > 0$, the rate functional $\mathcal{J} = \mathrm{pdmpRate}\;\mathrm{sys}$
is a good rate function (lower semicontinuous with compact level sets) on $\Upsilon$, and the
sequence of path laws `pdmpLaw sys` satisfies:
- $\limsup_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \in \mathcal{A}) \le
  -\inf_{\omega \in \mathcal{A}} \mathcal{J}(\omega)$,
- $\liminf_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \in \mathcal{O}) \ge
  -\inf_{\omega \in \mathcal{O}} \mathcal{J}(\omega)$. -/
theorem theorem_main_ldp
    {A O : Set (PdmpTrajectory sys)} (hA : IsClosed A) (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ ω ∈ A ∪ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) :
    IsGoodRateFunction (pdmpRate sys) ∧
      (limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N A)) atTop ≤
        -((⨅ ω ∈ A, pdmpRate sys ω : ℝ≥0∞) : EReal)) ∧
      (-((⨅ ω ∈ O, pdmpRate sys ω : ℝ≥0∞) : EReal) ≤
        liminf (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N O)) atTop) :=
  lemma_main_ldp sys hA hO hpos

/-- Non-degenerate non-vacuity witness for `theorem_main_ldp`: a concrete $2$-reaction,
$2$-species, $2$-slow-variable PDMP system with nonzero stoichiometry, state-dependent slow
drift, unit reaction rate, and proper nonempty closed/open sets satisfying all hypotheses of
`theorem_main_ldp`. -/
theorem exists_nonvacuous_theorem_main_ldp :
    ∃ (sys : PdmpSystem 2 2 2) (A O : Set (PdmpTrajectory sys)),
      A.Nonempty ∧ O.Nonempty ∧ A ≠ Set.univ ∧ O ≠ Set.univ ∧ IsClosed A ∧ IsOpen O ∧
      (∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
        ∀ ω ∈ A ∪ O, ∀ α : Fin 2, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (ω.conc s) (ω.slow s)) := by
  let sys : PdmpSystem 2 2 2 :=
    { stoich := fun _ _ ↦ 1
      rate := fun _ _ _ ↦ 1
      drift := fun _ x _ ↦ x 0
      initConc := fun _ ↦ 1
      initSlow := fun _ ↦ 0
      rateBound := 1
      growthBound := 1
      lipschitzConst := 1
      rateBound_pos := zero_lt_one
      growthBound_pos := zero_lt_one
      lipschitzConst_nonneg := zero_le_one
      rate_nonneg := fun _ _ _ ↦ zero_le_one
      rate_le := fun _ _ _ ↦ le_rfl
      drift_growth := fun u x ↦ by
        have h1 : ‖(fun _ : Fin 2 ↦ x 0)‖ ≤ ‖x‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ ↦ norm_le_pi_norm x 0
        linarith [norm_nonneg u]
      drift_lipschitz := fun u₁ x₁ u₂ x₂ ↦ by
        have h1 : ‖(fun _ : Fin 2 ↦ x₁ 0) - (fun _ : Fin 2 ↦ x₂ 0)‖ ≤ ‖x₁ - x₂‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg (x₁ - x₂))).mpr fun _ ↦
            norm_le_pi_norm (x₁ - x₂) 0
        linarith [norm_nonneg (u₁ - u₂)]
      rate_lipschitz := fun _ _ _ _ _ ↦ by
        simp only [sub_self, abs_zero]
        exact mul_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))
      initConc_nonneg := fun _ ↦ zero_le_one }
  let ω₀ : PdmpTrajectory sys :=
    { flux := 0
      conc := ProbabilityTheory.SkorokhodSpace.const sys.initConc
      slow := ⟨fun t _ ↦ (t : ℝ), continuous_pi fun _ ↦ NNReal.continuous_coe⟩
      conc_eq := fun t i ↦ by simp
      slow_eq := fun t j ↦ by
        have hconc : ∀ s : ℝ,
            sys.drift (fun _ : Fin 2 ↦ ((Real.toNNReal s : ℝ≥0) : ℝ))
              (ProbabilityTheory.SkorokhodSpace.const sys.initConc (Real.toNNReal s)) j = 1 :=
          fun _ ↦ by simp [sys]
        change (t : ℝ) = sys.initSlow j + ∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift (fun _ : Fin 2 ↦ ((Real.toNNReal s : ℝ≥0) : ℝ))
            (ProbabilityTheory.SkorokhodSpace.const sys.initConc (Real.toNNReal s)) j
        simp_rw [hconc]
        simp [sys] }
  have hω₀_slow : ω₀.slow 1 0 = 1 := by
    change ((1 : ℝ≥0) : ℝ) = 1
    norm_num
  let linSk : ProbabilityTheory.SkorokhodSpace ℝ :=
    ProbabilityTheory.SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩
  let linFlux : MonotoneCadlagHalfLine :=
    { toSkorokhod := linSk
      map_zero' := by
        simp [linSk]
      monotone' := fun _ _ h ↦ NNReal.coe_le_coe.mpr h }
  let ω₁ : PdmpTrajectory sys :=
    { flux := fun _ ↦ linFlux
      conc := ProbabilityTheory.SkorokhodSpace.ofContinuous
        ⟨fun t : ℝ≥0 ↦ fun _ : Fin 2 ↦ 1 + 2 * (t : ℝ),
          continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul NNReal.continuous_coe)⟩
      slow := ⟨fun t : ℝ≥0 ↦ fun _ : Fin 2 ↦ (t : ℝ) + (t : ℝ) ^ 2,
        continuous_pi fun _ ↦ NNReal.continuous_coe.add (NNReal.continuous_coe.pow 2)⟩
      conc_eq := fun t i ↦ by
        have hlin : linFlux t = (t : ℝ) := by
          change ProbabilityTheory.SkorokhodSpace.ofContinuous
            ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩ t = (t : ℝ)
          rw [ProbabilityTheory.SkorokhodSpace.ofContinuous_apply]
          rfl
        change 1 + 2 * (t : ℝ) = sys.initConc i + ∑ _ : Fin 2, linFlux t * sys.stoich _ i
        simp [sys, hlin]
      slow_eq := fun t j ↦ by
        have hint : (∫ s in (0 : ℝ)..(t : ℝ), (1 + 2 * (Real.toNNReal s : ℝ))) =
            (t : ℝ) + (t : ℝ) ^ 2 := by
          have hcongr : Set.EqOn (fun s : ℝ ↦ 1 + 2 * (Real.toNNReal s : ℝ))
              (fun s : ℝ ↦ 1 + 2 * s) (Set.uIcc 0 (t : ℝ)) := fun s hs ↦ by
            rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
            dsimp only
            rw [Real.coe_toNNReal s hs.1]
          rw [intervalIntegral.integral_congr hcongr]
          have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
              HasDerivAt (fun r : ℝ ↦ r + r ^ 2) (1 + 2 * s) s := fun s _ ↦
            ((hasDerivAt_id s).add ((hasDerivAt_id s).pow 2)).congr_deriv (by
              simp only [id_eq]
              ring)
          have hcont : ContinuousOn (fun s : ℝ ↦ 1 + 2 * s) (Set.uIcc 0 (t : ℝ)) :=
            (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
          ring
        have hdrift : ∀ s : ℝ,
            sys.drift (fun _ : Fin 2 ↦ (s.toNNReal : ℝ) + (s.toNNReal : ℝ) ^ 2)
              ((ProbabilityTheory.SkorokhodSpace.ofContinuous
                ⟨fun t : ℝ≥0 ↦ fun _ : Fin 2 ↦ 1 + 2 * (t : ℝ),
                  continuous_pi fun _ ↦
                    continuous_const.add (continuous_const.mul NNReal.continuous_coe)⟩)
                s.toNNReal) j = 1 + 2 * (s.toNNReal : ℝ) := by
          intro s
          simp [sys]
        change (t : ℝ) + (t : ℝ) ^ 2 =
          sys.initSlow j + ∫ s in (0 : ℝ)..(t : ℝ),
            sys.drift (fun _ : Fin 2 ↦ (s.toNNReal : ℝ) + (s.toNNReal : ℝ) ^ 2)
              ((ProbabilityTheory.SkorokhodSpace.ofContinuous
                ⟨fun t : ℝ≥0 ↦ fun _ : Fin 2 ↦ 1 + 2 * (t : ℝ),
                  continuous_pi fun _ ↦
                    continuous_const.add (continuous_const.mul NNReal.continuous_coe)⟩)
                s.toNNReal) j
        simp_rw [hdrift]
        rw [hint]
        simp [sys] }
  have hω₁_slow : ω₁.slow 1 0 = 2 := by
    change (1 : ℝ) + (1 : ℝ) ^ 2 = 2
    norm_num
  let evalSlow : PdmpTrajectory sys → ℝ := fun ω ↦ ω.slow 1 0
  have heval_cont : Continuous evalSlow :=
    ((continuous_apply 0).comp (continuous_eval_const 1)).comp
      (continuous_snd.comp (continuous_snd.comp PdmpTrajectory.isInducing_embed.continuous))
  let A : Set (PdmpTrajectory sys) := {ω | evalSlow ω ≤ (3 / 2 : ℝ)}
  let O : Set (PdmpTrajectory sys) := {ω | evalSlow ω < (3 / 2 : ℝ)}
  refine ⟨sys, A, O, ⟨ω₀, ?_⟩, ⟨ω₀, ?_⟩, ?_, ?_,
    isClosed_Iic.preimage heval_cont, isOpen_Iio.preimage heval_cont,
    fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ le_rfl⟩⟩
  · change evalSlow ω₀ ≤ 3 / 2; simp only [evalSlow, hω₀_slow]; norm_num
  · change evalSlow ω₀ < 3 / 2; simp only [evalSlow, hω₀_slow]; norm_num
  · intro hA
    have hmem : ω₁ ∈ A := hA ▸ Set.mem_univ ω₁
    change evalSlow ω₁ ≤ 3 / 2 at hmem
    simp only [evalSlow, hω₁_slow] at hmem
    norm_num at hmem
  · intro hO
    have hmem : ω₁ ∈ O := hO ▸ Set.mem_univ ω₁
    change evalSlow ω₁ < 3 / 2 at hmem
    simp only [evalSlow, hω₁_slow] at hmem
    norm_num at hmem

end MainLDP

end Papers.arxiv_2406_12493
