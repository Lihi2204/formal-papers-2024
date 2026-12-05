module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Papers.arxiv_2406_17390.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Cast

/-!
# MGF Concentration, Edge LDP Rate Function, and Edge-Tilting Asymptotics

Formalizes the concentration and large-deviation infrastructure for `arxiv-2406.17390`
(*Tame sparse exponential random graphs*) under standard Lean axioms:

1. **MGF concentration (`tendstoInProb_of_tendsto_log_mgf` and
   `tendstoInProb_of_tendsto_log_mgf_twiceDeriv`)**: Markov/Chernoff concentration in probability
   from scaled log-MGF convergence, covering Lemma `lemma:tuedec20434pm`.
2. **Repaired edge LDP rate function and Gärtner–Ellis bridge (`edgeLimCGF`, `edgeLDPRate`,
   `gartnerEllisRate_edgeLimCGF`, `hasLDP_of_tendsto_log_mgf_scaled`)**: explicit Legendre–Fenchel
   evaluation of the limiting scaled cumulant-generating function
   $t \mapsto \frac{1}{2}\lambda(e^t - 1) + a t$ and a pushforward wrapper for the one-dimensional
   Gärtner–Ellis theorem.
3. **Edge-tilting parameter asymptotics (`tendsto_tiltedEdgePhi_pow_choose_two`,
   `tendsto_mul_tiltedEdgeProb`, `tendsto_log_tiltedEdgeProb_div_sparseERProb`)**: asymptotic
   behavior of the edge-tilting normalizer $\phi(p_n, t)^{\binom{n}{2}}$ and tilted edge
   probability $p_n(t)$ for $p_n = \lambda / n$.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Concentration in Probability from Log-MGF Convergence -/

section MGFConcentration

private lemma integral_exp_pos_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    0 < ∫ ω, Real.exp (f ω) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun ω ↦ Real.exp (f ω)) = Set.univ := by
    ext ω
    simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma tendsto_upper_tail_of_tendsto_log_mgf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hint : ∀ t : ℝ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (t * X n ω)) (μ n))
    {φ : ℝ → ℝ} {c : ℝ} (hφ0 : φ 0 = 0) (hφ_deriv : HasDerivAt φ c 0)
    (hmgf : ∀ t : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)))
      atTop (𝓝 (φ t)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)}) atTop (𝓝 0) := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 c) := by
    simpa [slope_def_field, smul_eq_mul, zero_add] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht))
  have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) < c + ε :=
    hslope.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t, ht_lt, ht_pos⟩ := (hlt_ev.and self_mem_nhdsWithin).exists
  rw [hφ0, sub_zero, inv_mul_eq_div, div_lt_iff₀ ht_pos] at ht_lt
  set δ : ℝ := (c + ε) * t - φ t with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr ht_lt
  have hshift : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)) - t * (c + ε))
      atTop (𝓝 (-δ)) := by
    have h1 := (hmgf t).sub_const (t * (c + ε))
    have h2 : φ t - t * (c + ε) = -δ := by rw [hδ_def]; ring
    rwa [h2] at h1
  have hshift_le : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)) - t * (c + ε) ≤ -(δ / 2) :=
    hshift.eventually (ge_mem_nhds (by linarith))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)} ≤ Real.exp (-(δ / 2) * (n : ℝ)) := by
    filter_upwards [hint t, hshift_le, eventually_ge_atTop (1 : ℕ)] with n hint_n hle_n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hmeas_set : MeasurableSet {ω | c + ε ≤ X n ω / (n : ℝ)} :=
      measurableSet_le measurable_const ((hX_meas n).div_const (n : ℝ))
    have hmarkov : Real.exp (t * (n : ℝ) * (c + ε)) *
          (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)} ≤
        ∫ ω, Real.exp (t * X n ω) ∂(μ n) := by
      calc Real.exp (t * (n : ℝ) * (c + ε)) * (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)}
          = ∫ _ in {ω | c + ε ≤ X n ω / (n : ℝ)}, Real.exp (t * (n : ℝ) * (c + ε)) ∂(μ n) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | c + ε ≤ X n ω / (n : ℝ)}, Real.exp (t * X n ω) ∂(μ n) := by
              refine setIntegral_mono_on integrableOn_const hint_n.integrableOn hmeas_set
                fun ω hω ↦ ?_
              refine Real.exp_le_exp.mpr ?_
              have hmul : (c + ε) * (n : ℝ) ≤ X n ω := (le_div_iff₀ hn_pos).mp hω
              nlinarith
        _ ≤ ∫ ω, Real.exp (t * X n ω) ∂(μ n) :=
              setIntegral_le_integral hint_n (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    have hI_pos : 0 < ∫ ω, Real.exp (t * X n ω) ∂(μ n) :=
      integral_exp_pos_of_isProbabilityMeasure hint_n
    have hprob_le : (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)} ≤
        Real.exp (-(t * (n : ℝ) * (c + ε))) * ∫ ω, Real.exp (t * X n ω) ∂(μ n) := by
      have h2 := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(t * (n : ℝ) * (c + ε)))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    refine hprob_le.trans ?_
    have hrew : Real.exp (-(t * (n : ℝ) * (c + ε))) * ∫ ω, Real.exp (t * X n ω) ∂(μ n) =
        Real.exp ((n : ℝ) *
          ((n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)) - t * (c + ε))) := by
      conv_lhs => rw [← Real.exp_log hI_pos]
      rw [← Real.exp_add]
      congr 1
      field_simp [hn_pos.ne']
      ring
    rw [hrew]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hle_n hn_pos.le
    linarith
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(δ / 2) * (n : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(δ / 2) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- **Concentration in probability from scaled log-MGF convergence**: if
`n⁻¹ * log E[exp (t * X n)] → φ t` for every `t : ℝ`, where `φ 0 = 0` and `HasDerivAt φ c 0`,
then `X n / n → c` in probability. -/
theorem tendstoInProb_of_tendsto_log_mgf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hint : ∀ t : ℝ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (t * X n ω)) (μ n))
    {φ : ℝ → ℝ} {c : ℝ} (hφ0 : φ 0 = 0) (hφ_deriv : HasDerivAt φ c 0)
    (hmgf : ∀ t : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)))
      atTop (𝓝 (φ t))) :
    TendstoInProb μ (fun n ω ↦ X n ω / (n : ℝ)) c := by
  intro ε hε
  have hupper : Tendsto (fun n ↦ (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)}) atTop (𝓝 0) :=
    tendsto_upper_tail_of_tendsto_log_mgf hX_meas hint hφ0 hφ_deriv hmgf hε
  have hlower : Tendsto (fun n ↦ (μ n).real {ω | X n ω / (n : ℝ) ≤ c - ε}) atTop (𝓝 0) := by
    have hneg_meas : ∀ n, Measurable (fun ω ↦ -X n ω) := fun n ↦ (hX_meas n).neg
    have hneg_int : ∀ t : ℝ, ∀ᶠ n in atTop,
        Integrable (fun ω ↦ Real.exp (t * -X n ω)) (μ n) := fun t ↦ by
      simpa [mul_neg, neg_mul] using hint (-t)
    have hneg_deriv : HasDerivAt (fun t : ℝ ↦ φ (-t)) (-c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have h2 := (by simpa using hφ_deriv : HasDerivAt φ c (-0)).comp 0 h1
      simpa [Function.comp_def] using h2
    have hneg_mgf : ∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * -X n ω) ∂(μ n)))
        atTop (𝓝 (φ (-t))) := fun t ↦ by
      simpa [mul_neg, neg_mul] using hmgf (-t)
    have hlow' := tendsto_upper_tail_of_tendsto_log_mgf hneg_meas hneg_int
      (by simpa using hφ0) hneg_deriv hneg_mgf hε
    have heq : ∀ n, {ω | -c + ε ≤ -X n ω / (n : ℝ)} = {ω | X n ω / (n : ℝ) ≤ c - ε} := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, neg_div]
      constructor <;> intro h <;> linarith
    simpa only [heq] using hlow'
  have hsub : ∀ n, {ω | ε ≤ |X n ω / (n : ℝ) - c|} ⊆
      {ω | c + ε ≤ X n ω / (n : ℝ)} ∪ {ω | X n ω / (n : ℝ) ≤ c - ε} := by
    intro n ω hω
    rw [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hle : ∀ n, (μ n).real {ω | ε ≤ |X n ω / (n : ℝ) - c|} ≤
      (μ n).real {ω | c + ε ≤ X n ω / (n : ℝ)} + (μ n).real {ω | X n ω / (n : ℝ) ≤ c - ε} :=
    fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hupper.add hlower) (fun _ ↦ measureReal_nonneg) hle

/-- Literal paper-statement corollary (Lemma `lemma:tuedec20434pm`): concentration in probability
under twice differentiability at `0` and bounded second derivative on `[0, δ]`. -/
theorem tendstoInProb_of_tendsto_log_mgf_twiceDeriv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hint : ∀ t : ℝ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (t * X n ω)) (μ n))
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ_diff : DifferentiableAt ℝ φ 0)
    (_hφ_diff2 : DifferentiableAt ℝ (deriv φ) 0)
    (_hφ_bound : ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 δ, |deriv (deriv φ) t| ≤ C)
    (hmgf : ∀ t : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)))
      atTop (𝓝 (φ t))) :
    TendstoInProb μ (fun n ω ↦ X n ω / (n : ℝ)) (deriv φ 0) :=
  tendstoInProb_of_tendsto_log_mgf hX_meas hint hφ0 hφ_diff.hasDerivAt hmgf

end MGFConcentration

/-! ### 2. Repaired Edge LDP Rate Function and Gärtner–Ellis Bridge -/

section EdgeLDPRate

/-- Limiting scaled cumulant-generating function
$\Lambda_{\lambda, a}(t) = \frac{1}{2}\lambda(e^t - 1) + a t$ for edge counts conditioned on
$V_T(G_n) = a n$. -/
noncomputable def edgeLimCGF (lam a t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t

/-- Definitional expansion of `edgeLimCGF`. -/
theorem edgeLimCGF_def (lam a : ℝ) :
    edgeLimCGF lam a = fun t ↦ (1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t := by
  rfl

/-- Pointwise evaluation of `edgeLimCGF`. -/
@[simp]
theorem edgeLimCGF_apply (lam a t : ℝ) :
    edgeLimCGF lam a t = (1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t := by
  rfl

/-- Derivative of `edgeLimCGF lam a` at `t`. -/
theorem hasDerivAt_edgeLimCGF (lam a t : ℝ) :
    HasDerivAt (edgeLimCGF lam a) ((1 / 2 : ℝ) * lam * Real.exp t + a) t := by
  rw [edgeLimCGF_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * lam * (Real.exp s - 1))
      ((1 / 2 : ℝ) * lam * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul ((1 / 2 : ℝ) * lam)
  have h2 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact h1.add h2

/-- Global differentiability of `edgeLimCGF lam a`. -/
theorem differentiable_edgeLimCGF (lam a : ℝ) :
    Differentiable ℝ (edgeLimCGF lam a) :=
  fun t ↦ (hasDerivAt_edgeLimCGF lam a t).differentiableAt

/-- Repaired good rate function for edge counts conditioned on $V_T(G_n) = a n$:
$\infty$ for $x < a$, $\lambda / 2$ for $x = a$, and
$(x - a)\log\frac{x - a}{\lambda / 2} - (x - a) + \frac{\lambda}{2}$ for $x > a$. -/
noncomputable def edgeLDPRate (lam a x : ℝ) : ℝ≥0∞ :=
  if x < a then ∞
  else if x = a then ENNReal.ofReal (lam / 2)
  else ENNReal.ofReal ((x - a) * Real.log ((x - a) / (lam / 2)) - (x - a) + lam / 2)

/-- Definitional expansion of `edgeLDPRate`. -/
theorem edgeLDPRate_def (lam a : ℝ) :
    edgeLDPRate lam a = fun x ↦
      if x < a then ∞
      else if x = a then ENNReal.ofReal (lam / 2)
      else ENNReal.ofReal ((x - a) * Real.log ((x - a) / (lam / 2)) - (x - a) + lam / 2) := by
  rfl

/-- Evaluation of `edgeLDPRate` for `x < a`. -/
@[simp]
theorem edgeLDPRate_of_lt {lam a x : ℝ} (hx : x < a) :
    edgeLDPRate lam a x = ∞ := by
  rw [edgeLDPRate_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `edgeLDPRate` at `x = a`. -/
@[simp]
theorem edgeLDPRate_self (lam a : ℝ) :
    edgeLDPRate lam a a = ENNReal.ofReal (lam / 2) := by
  rw [edgeLDPRate_def]
  dsimp only
  split_ifs with h1 h2
  · exact absurd h1 (lt_irrefl a)
  · rfl
  · exact absurd rfl h2

/-- Evaluation of `edgeLDPRate` for `a < x`. -/
@[simp]
theorem edgeLDPRate_of_gt {lam a x : ℝ} (hx : a < x) :
    edgeLDPRate lam a x =
      ENNReal.ofReal ((x - a) * Real.log ((x - a) / (lam / 2)) - (x - a) + lam / 2) := by
  rw [edgeLDPRate_def]
  dsimp only
  split_ifs with h1 h2
  · exact absurd hx (not_lt.mpr h1.le)
  · exact absurd h2 hx.ne'
  · rfl

/-- Exact Legendre–Fenchel identification
`gartnerEllisRate (edgeLimCGF lam a) x = edgeLDPRate lam a x` for `lam > 0`, `a : ℝ`, and
`x : ℝ`. -/
theorem gartnerEllisRate_edgeLimCGF {lam : ℝ} (hlam : 0 < lam) (a x : ℝ) :
    gartnerEllisRate (edgeLimCGF lam a) x = edgeLDPRate lam a x := by
  have hc : 0 < lam / 2 := half_pos hlam
  rcases lt_trichotomy x a with hx | hxa | hx
  · rw [edgeLDPRate_of_lt hx]
    refine ENNReal.eq_top_of_forall_nnreal_le fun α ↦ ?_
    have hu : x - a < 0 := sub_neg.mpr hx
    let t : ℝ := (α : ℝ) / (x - a)
    have ht_nonpos : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos α.coe_nonneg hu.le
    have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht_nonpos
    have hval : (α : ℝ) ≤ t * x - edgeLimCGF lam a t := by
      rw [edgeLimCGF_apply]
      have htx : t * (x - a) = (α : ℝ) := div_mul_cancel₀ (α : ℝ) hu.ne
      have hterm : (1 / 2 : ℝ) * lam * (Real.exp t - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    calc (α : ℝ≥0∞) = ENNReal.ofReal (α : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (t * x - edgeLimCGF lam a t) := ENNReal.ofReal_le_ofReal hval
      _ ≤ gartnerEllisRate (edgeLimCGF lam a) x := le_gartnerEllisRate (edgeLimCGF lam a) t x
  · subst hxa
    rw [edgeLDPRate_self]
    refine le_antisymm ?_ ?_
    · rw [gartnerEllisRate_le_iff]
      intro t
      refine ENNReal.ofReal_le_ofReal ?_
      rw [edgeLimCGF_apply]
      have hexp : 0 < (1 / 2 : ℝ) * lam * Real.exp t := by positivity
      linarith
    · have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t * x - edgeLimCGF lam x t))
          atBot (𝓝 (ENNReal.ofReal (lam / 2))) := by
        have hreal : Tendsto (fun t : ℝ ↦ t * x - edgeLimCGF lam x t) atBot (𝓝 (lam / 2)) := by
          have heq : (fun t : ℝ ↦ t * x - edgeLimCGF lam x t) =
              fun t ↦ lam / 2 - (lam / 2) * Real.exp t := by
            ext t; rw [edgeLimCGF_apply]; ring
          rw [heq]
          simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.const_mul (lam / 2))
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      exact le_of_tendsto htend
        (Eventually.of_forall fun t ↦ le_gartnerEllisRate (edgeLimCGF lam x) t x)
  · rw [edgeLDPRate_of_gt hx]
    set u : ℝ := x - a with hu_def
    have hu : 0 < u := sub_pos.mpr hx
    set t₀ : ℝ := Real.log (u / (lam / 2)) with ht₀_def
    have hexp_t₀ : Real.exp t₀ = u / (lam / 2) := Real.exp_log (div_pos hu hc)
    refine le_antisymm ?_ ?_
    · rw [gartnerEllisRate_le_iff]
      intro t
      refine ENNReal.ofReal_le_ofReal ?_
      rw [edgeLimCGF_apply]
      set s : ℝ := t - t₀
      have hts : t = t₀ + s := by ring
      have hexp_t : Real.exp t = (u / (lam / 2)) * Real.exp s := by
        rw [hts, Real.exp_add, hexp_t₀]
      have hge : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
      have hdiff : (u * t₀ - u + lam / 2) -
            (t * x - ((1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t)) =
          u * (Real.exp s - 1 - s) := by
        rw [hexp_t, hts, hu_def]
        field_simp [hc.ne']
        ring
      have hnonneg : 0 ≤ u * (Real.exp s - 1 - s) := mul_nonneg hu.le (by linarith)
      linarith
    · refine (le_of_eq ?_).trans (le_gartnerEllisRate (edgeLimCGF lam a) t₀ x)
      congr 1
      rw [edgeLimCGF_apply, hexp_t₀, ht₀_def, hu_def]
      field_simp [hc.ne']
      ring

/-- `edgeLDPRate lam a` is a good rate function on `ℝ` for every `lam > 0` and `a : ℝ`. -/
theorem isGoodRateFunction_edgeLDPRate {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IsGoodRateFunction (edgeLDPRate lam a) := by
  have heq : edgeLDPRate lam a = gartnerEllisRate (edgeLimCGF lam a) :=
    funext fun x ↦ (gartnerEllisRate_edgeLimCGF hlam a x).symm
  rw [heq]
  exact isGoodRateFunction_gartnerEllisRate (edgeLimCGF lam a)

/-- Pushforward Gärtner–Ellis bridge: if `X n` has scaled log-MGF converging to a differentiable
function `Λ : ℝ → ℝ`, then the laws of `X n / n` satisfy an LDP at speed `n` with rate
`gartnerEllisRate Λ`. -/
theorem hasLDP_of_tendsto_log_mgf_scaled {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n))
    {Λ : ℝ → ℝ} (hΛ_diff : Differentiable ℝ Λ)
    (hint : ∀ t : ℝ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (t * X n ω)) (μ n))
    (hmgf : ∀ t : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * X n ω) ∂(μ n)))
      atTop (𝓝 (Λ t))) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ (μ n).map (fun ω ↦ X n ω / (n : ℝ))) (gartnerEllisRate Λ) := by
  let ν : ℕ → Measure ℝ := fun n ↦ (μ n).map (fun ω ↦ X n ω / (n : ℝ))
  have : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    ⟨by
      dsimp only [ν]
      rw [Measure.map_apply ((hX_meas n).div_const (n : ℝ)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < invSpeed (fun k : ℕ ↦ (k : ℝ)) n :=
    eventually_invSpeed_pos tendsto_natCast_atTop_atTop
  have hε_tendsto : Tendsto (invSpeed (fun k : ℕ ↦ (k : ℝ))) atTop (𝓝 0) :=
    tendsto_invSpeed_zero tendsto_natCast_atTop_atTop
  have hint_ν : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun x : ℝ ↦ Real.exp ((t / (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ)) * x))
        (ν n) := by
    intro t
    filter_upwards [hint t, eventually_ge_atTop (1 : ℕ)] with n hint_n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hε_eq : (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) = (n : ℝ)⁻¹ :=
      coe_invSpeed_of_nonneg (Nat.cast_nonneg n)
    have hcont : Continuous
        (fun x : ℝ ↦ Real.exp ((t / (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ)) * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [integrable_map_measure hcont.aestronglyMeasurable
      ((hX_meas n).div_const (n : ℝ)).aemeasurable]
    refine hint_n.congr (ae_of_all _ fun ω ↦ ?_)
    change Real.exp (t * X n ω) =
      Real.exp ((t / (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ)) * (X n ω / (n : ℝ)))
    rw [hε_eq]
    congr 1
    field_simp [hn_pos.ne']
  have hcgf_ν : ∀ t : ℝ, Tendsto
      (fun n : ℕ ↦ (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) *
        cgf id (ν n) (t / (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ)))
      atTop (𝓝 (Λ t)) := by
    intro t
    refine (hmgf t).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hε_eq : (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) = (n : ℝ)⁻¹ :=
      coe_invSpeed_of_nonneg (Nat.cast_nonneg n)
    rw [hε_eq]
    congr 1
    rw [cgf, mgf]
    congr 1
    have hcont : Continuous (fun x : ℝ ↦ Real.exp ((t / (n : ℝ)⁻¹) * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    dsimp only [ν, id]
    rw [integral_map ((hX_meas n).div_const (n : ℝ)).aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    field_simp [hn_pos.ne']
  exact hasLDP_of_tendsto_cgf hε_pos hε_tendsto hΛ_diff hint_ν hcgf_ν

end EdgeLDPRate

/-! ### 3. Edge-Tilting Parameter Asymptotics -/

section EdgeTiltingAsymptotics

/-- Eventually the tilted edge probability `tiltedEdgeProb (sparseERProb lam n) t` lies strictly
in `(0, 1)`. -/
theorem eventually_tiltedEdgeProb_pos_lt_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      0 < (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ∧
        (tiltedEdgeProb (sparseERProb lam n) t : ℝ) < 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop lam] with n hn
  have hp := sparseERProb_pos_lt_one hlam hn
  exact tiltedEdgeProb_pos_lt_one hp.1 hp.2 t

/-- The edge-tilting normalizer `tiltedEdgePhi (sparseERProb lam n) t` converges to `1`. -/
theorem tendsto_tiltedEdgePhi_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ tiltedEdgePhi (sparseERProb lam n) t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (Real.exp t - 1) * (lam / (n : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ lam / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (hinv.const_mul (Real.exp t - 1))
  refine h1.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop lam] with n hn
  rw [tiltedEdgePhi_def, coe_sparseERProb_of_le hlam.le hn]
  ring

/-- Asymptotic of the scaled log-normalizer
`n⁻¹ * log (tiltedEdgePhi (sparseERProb lam n) t ^ n.choose 2) → (1 / 2) * lam * (exp t - 1)`. -/
theorem tendsto_tiltedEdgePhi_pow_choose_two {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2)))
      atTop (𝓝 ((1 / 2 : ℝ) * lam * (Real.exp t - 1))) := by
  set c : ℝ := (Real.exp t - 1) * lam with hc_def
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + c * h)) c 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ 1 + c * h) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
    have hlog : HasDerivAt Real.log 1 (1 + c * 0) := by
      simpa using Real.hasDerivAt_log one_ne_zero
    simpa [Function.comp_def] using hlog.comp 0 hlin
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * Real.log (1 + c * h)) (𝓝[≠] 0) (𝓝 c) := by
    simpa [slope_def_field, smul_eq_mul, zero_add] using
      hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hinv_nhds : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    exact inv_ne_zero (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)).ne'
  have hlog_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + c * (n : ℝ)⁻¹)) atTop (𝓝 c) := by
    simpa [Function.comp_def, inv_inv] using hslope.comp hinv_nhds
  have hcoeff_lim : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hsub.div_const 2
  have hprod : Tendsto
      (fun n : ℕ ↦ ((1 - (n : ℝ)⁻¹) / 2) * ((n : ℝ) * Real.log (1 + c * (n : ℝ)⁻¹)))
      atTop (𝓝 ((1 / 2 : ℝ) * lam * (Real.exp t - 1))) := by
    have h := hcoeff_lim.mul hlog_lim
    have heq : (1 / 2 : ℝ) * c = (1 / 2 : ℝ) * lam * (Real.exp t - 1) := by rw [hc_def]; ring
    rwa [heq] at h
  refine hprod.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop lam,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  rw [Real.log_pow, Nat.cast_choose_two, tiltedEdgePhi_def, coe_sparseERProb_of_le hlam.le hn]
  have harg : 1 + c * (n : ℝ)⁻¹ = 1 - lam / (n : ℝ) + Real.exp t * (lam / (n : ℝ)) := by
    rw [hc_def]; ring
  rw [harg]
  field_simp [hn_pos.ne']

/-- Asymptotic `n * tiltedEdgeProb (sparseERProb lam n) t → lam * exp t`. -/
theorem tendsto_mul_tiltedEdgeProb {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ))
      atTop (𝓝 (lam * Real.exp t)) := by
  have hdiv : Tendsto
      (fun n : ℕ ↦ (lam * Real.exp t) / tiltedEdgePhi (sparseERProb lam n) t)
      atTop (𝓝 (lam * Real.exp t)) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := lam * Real.exp t)).div (tendsto_tiltedEdgePhi_one hlam t)
        one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop lam,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  rw [tiltedEdgeProb_def, coe_sparseERProb_of_le hlam.le hn]
  field_simp [hn_pos.ne']

/-- Asymptotic `log (tiltedEdgeProb (sparseERProb lam n) t / sparseERProb lam n) → t`. -/
theorem tendsto_log_tiltedEdgeProb_div_sparseERProb {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ)))
      atTop (𝓝 t) := by
  have hratio : Tendsto
      (fun n : ℕ ↦ (tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ))
      atTop (𝓝 (Real.exp t)) := by
    have hdiv : Tendsto
        (fun n : ℕ ↦ Real.exp t / tiltedEdgePhi (sparseERProb lam n) t)
        atTop (𝓝 (Real.exp t)) := by
      simpa [Pi.div_def] using
        (tendsto_const_nhds (x := Real.exp t)).div (tendsto_tiltedEdgePhi_one hlam t) one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop lam] with n hn
    have hp_pos : 0 < (sparseERProb lam n : ℝ) := (sparseERProb_pos_lt_one hlam hn).1
    rw [tiltedEdgeProb_def]
    field_simp [hp_pos.ne']
  simpa [Function.comp_def, Real.log_exp] using
    (Real.continuousAt_log (Real.exp_pos t).ne').tendsto.comp hratio

/-- Eventually `|n * tiltedEdgeProb (sparseERProb lam n) t - lam * exp t| ≤ ε` for any `ε > 0`. -/
theorem eventually_abs_mul_tiltedEdgeProb_sub_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ) - lam * Real.exp t| ≤ ε := by
  have hball := (Metric.tendsto_atTop.mp (tendsto_mul_tiltedEdgeProb hlam t)) ε hε
  filter_upwards [eventually_atTop.mpr hball] with n hn
  exact le_of_lt (by simpa [Real.dist_eq] using hn)

end EdgeTiltingAsymptotics

end Papers.arxiv_2406_17390
