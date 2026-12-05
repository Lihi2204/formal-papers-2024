module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Michel Théra, "Explicit
   Convergence Rate of The Proximal Point Algorithm under R-Continuity", arXiv:2408.09139,
   https://arxiv.org/abs/2408.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_09139.Defs

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import PaperLib.Optimization.MonotoneOperator.Yosida
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Explicit Convergence Rates of the Proximal Point Algorithm under $R$-Continuity

Formalization of Section 4 of Ba Khiet Le and Michel Théra,
*Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity*
(`arXiv:2408.09139`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib.Optimization` carriers:

1. **Proximal Point Algorithm (PPA) iterates**: `ppaSeq A γ x₀ n = (resolvent A γ)^[n] x₀`
   together with its defining equations `ppaSeq_def`, `ppaSeq_zero`, and `ppaSeq_succ`.
2. **Global linear convergence (`Theorem 18`)**:
   `ppaSeq_linear_rate_of_isGloballyRLipschitzAt_opInv` establishes one-step contraction
   $\mathrm{d}(x_{n+1}, S) \le (2L/\gamma)\,\mathrm{d}(x_n, S)$, geometric decay
   $\mathrm{d}(x_n, S) \le (2L/\gamma)^n\,\mathrm{d}(x_0, S)$, and convergence to `0` when
   $A^{-1}$ is globally $R$-Lipschitz continuous at `0` with modulus $L > 0$ and $\gamma > 2L$.
3. **Asymptotic $o(1/t)$ and $o(1/n)$ decay lemmas (`Lemmas 19–20`, `Remark 21`)**:
   `tendsto_mul_self_of_antitoneOn_integrableOn` proves $t f(t) \to 0$ for nonnegative antitone
   integrable functions on $[t_0, \infty)$, `tendsto_nat_mul_of_antitone_summable` proves
   $n a_n \to 0$ for nonnegative antitone summable sequences, and
   `exists_summable_nonneg_not_tendsto_nat_mul` constructs the sparse square-supported summable
   sequence showing that monotonicity cannot be dropped.
4. **Explicit sublinear and linear PPA rates for convex potentials (`Theorem 22`)**:
   `ppaSeq_subdifferential_rate` establishes (a) $n \|x_{n+1} - x_n\|^2 \to 0$, (b) explicit
   modulus bounds and convergence to `0` for both $\mathrm{d}(x_{n+1}, S)$ and
   $f(x_{n+1}) - f^*$, and (c) linear convergence of both iterates and objective values when
   $\rho(r) = L r$ with $\gamma > 2L$, together with a joint non-vacuity instantiation on
   nontrivial Hilbert spaces and $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2408_09139.ppaSeq`, `Papers.arxiv_2408_09139.ppaSeq_def`,
  `Papers.arxiv_2408_09139.ppaSeq_zero`, `Papers.arxiv_2408_09139.ppaSeq_succ`
- `Papers.arxiv_2408_09139.ppaSeq_linear_rate_of_isGloballyRLipschitzAt_opInv`
- `Papers.arxiv_2408_09139.tendsto_mul_self_of_antitoneOn_integrableOn`,
  `Papers.arxiv_2408_09139.tendsto_nat_mul_of_antitone_summable`,
  `Papers.arxiv_2408_09139.exists_summable_nonneg_not_tendsto_nat_mul`
- `Papers.arxiv_2408_09139.ppaSeq_subdifferential_rate`,
  `Papers.arxiv_2408_09139.ppaSeq_subdifferential_rate_nonvacuous`,
  `Papers.arxiv_2408_09139.ppaSeq_subdifferential_rate_euclidean2_witness`

## Source correspondence

- `LT.tex`, Section 4 (`\label{s4}`, lines 697–817):
  - PPA iteration (`\eqref{ppa}`, lines 701–704): `ppaSeq`, `ppaSeq_def`, `ppaSeq_zero`,
    `ppaSeq_succ`.
  - Theorem 18 (`\label{general}`, lines 706–723):
    `ppaSeq_linear_rate_of_isGloballyRLipschitzAt_opInv`.
  - Lemma 19 (`\label{fzero}`, lines 725–738):
    `tendsto_mul_self_of_antitoneOn_integrableOn`.
  - Lemma 20 (`\label{ratea}`, lines 739–750):
    `tendsto_nat_mul_of_antitone_summable`.
  - Remark 21 (lines 751–757): `exists_summable_nonneg_not_tendsto_nat_mul`.
  - Theorem 22 (`\label{rate}`, lines 758–813): `ppaSeq_subdifferential_rate`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Proposition 7(a).
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2408_09139

open MonotoneOperator

section PPAIterates

/-- The proximal point algorithm (PPA) sequence $x_{n+1} = J_{\gamma A}(x_n)$ starting at `x₀`
with step size `γ`. -/
@[expose] noncomputable def ppaSeq {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  (resolvent A γ)^[n] x₀

/-- Definitional unfolding of `ppaSeq`. -/
theorem ppaSeq_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (x₀ : H) :
    ppaSeq A γ x₀ = fun n ↦ (resolvent A γ)^[n] x₀ := rfl

/-- The initial iterate of `ppaSeq` is `x₀`. -/
@[simp, grind =]
theorem ppaSeq_zero {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (x₀ : H) :
    ppaSeq A γ x₀ 0 = x₀ := rfl

/-- Each step of `ppaSeq` applies `resolvent A γ` to the previous iterate. -/
@[simp, grind =]
theorem ppaSeq_succ {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (x₀ : H) (n : ℕ) :
    ppaSeq A γ x₀ (n + 1) = resolvent A γ (ppaSeq A γ x₀ n) :=
  Function.iterate_succ_apply' (resolvent A γ) n x₀

end PPAIterates

section HilbertHelpers

private theorem norm_sub_nearestPointProj_zeroSet_eq_infDist
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) (x : H) :
    ‖x - Metric.nearestPointProj (zeroSet A) x‖ = Metric.infDist x (zeroSet A) := by
  have hunp : x ∈ Metric.unpSet (zeroSet A) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hzer hA.isClosed_zeroSet hA.convex_zeroSet]
    trivial
  have hproj := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  simpa [dist_eq_norm] using (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hproj).2

private theorem norm_ppaSeq_succ_sub_le_two_mul_infDist
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : H) (n : ℕ) :
    ‖ppaSeq A γ x₀ (n + 1) - ppaSeq A γ x₀ n‖ ≤
      2 * Metric.infDist (ppaSeq A γ x₀ n) (zeroSet A) := by
  set x := ppaSeq A γ x₀
  have hx_succ : x (n + 1) = resolvent A γ (x n) := ppaSeq_succ A γ x₀ n
  set xBar := Metric.nearestPointProj (zeroSet A) (x n)
  have hxBar : xBar ∈ zeroSet A := hA.nearestPointProj_zeroSet_mem hzer (x n)
  have hfix : resolvent A γ xBar = xBar := (hA.isFixedPt_resolvent_iff hγ).mpr hxBar
  have hlip := (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have hnonexp : ‖x (n + 1) - xBar‖ ≤ ‖x n - xBar‖ := by
    have hd := hlip.dist_le_mul (x n) xBar
    rw [dist_eq_norm, dist_eq_norm, ← hx_succ, hfix, NNReal.coe_one, one_mul] at hd
    exact hd
  have hdist : ‖x n - xBar‖ = Metric.infDist (x n) (zeroSet A) :=
    norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer (x n)
  calc ‖x (n + 1) - x n‖
      = ‖(x (n + 1) - xBar) - (x n - xBar)‖ := by congr 1; abel
    _ ≤ ‖x (n + 1) - xBar‖ + ‖x n - xBar‖ := norm_sub_le _ _
    _ ≤ ‖x n - xBar‖ + ‖x n - xBar‖ := by gcongr
    _ = 2 * Metric.infDist (x n) (zeroSet A) := by rw [hdist]; ring

end HilbertHelpers

section LinearRateGlobal

/-- **Theorem 18** (`LT.tex`): if $A : H \rightrightarrows H$ is maximally
monotone on a real Hilbert space $H$, $A^{-1}$ is globally $R$-Lipschitz continuous at `0` with
modulus $L > 0$, and $\gamma > 2L$, then the proximal point sequence $x_{n+1} = J_{\gamma A}(x_n)$
converges linearly to $\mathrm{zer}(A)$ with contraction factor $2L / \gamma < 1$. -/
theorem ppaSeq_linear_rate_of_isGloballyRLipschitzAt_opInv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {L γ : ℝ} (hL : 0 < L) (hγ : 2 * L < γ)
    (hinv : ∀ y : H, ∀ x ∈ opInv A y, ∃ z ∈ zeroSet A, ‖x - z‖ ≤ L * ‖y‖) (x₀ : H) :
    (∀ n : ℕ, Metric.infDist (ppaSeq A γ x₀ (n + 1)) (zeroSet A) ≤
      (2 * L / γ) * Metric.infDist (ppaSeq A γ x₀ n) (zeroSet A)) ∧
    (∀ n : ℕ, Metric.infDist (ppaSeq A γ x₀ n) (zeroSet A) ≤
      (2 * L / γ) ^ n * Metric.infDist x₀ (zeroSet A)) ∧
    Tendsto (fun n : ℕ ↦ Metric.infDist (ppaSeq A γ x₀ n) (zeroSet A)) atTop (𝓝 0) := by
  have hγ_pos : 0 < γ := by linarith
  set x := ppaSeq A γ x₀
  have hx_succ : ∀ k : ℕ, x (k + 1) = resolvent A γ (x k) := fun k ↦ ppaSeq_succ A γ x₀ k
  have hsub_mem : ∀ k : ℕ, γ⁻¹ • (x k - x (k + 1)) ∈ A (x (k + 1)) := by
    intro k
    rw [hx_succ k]
    exact hA.sub_resolvent_mem hγ_pos (x k)
  have hstep_raw : ∀ n : ℕ,
      Metric.infDist (x (n + 1)) (zeroSet A) ≤ L * (‖x (n + 1) - x n‖ / γ) := by
    intro n
    obtain ⟨z, hz, hle⟩ := hinv (γ⁻¹ • (x n - x (n + 1))) (x (n + 1)) (hsub_mem n)
    have hnorm_u : ‖γ⁻¹ • (x n - x (n + 1))‖ = ‖x (n + 1) - x n‖ / γ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), norm_sub_rev,
        div_eq_inv_mul]
    calc Metric.infDist (x (n + 1)) (zeroSet A)
        ≤ dist (x (n + 1)) z := Metric.infDist_le_dist_of_mem hz
      _ = ‖x (n + 1) - z‖ := dist_eq_norm _ _
      _ ≤ L * ‖γ⁻¹ • (x n - x (n + 1))‖ := hle
      _ = L * (‖x (n + 1) - x n‖ / γ) := by rw [hnorm_u]
  have hzer : (zeroSet A).Nonempty := by
    obtain ⟨z, hz, _⟩ := hinv (γ⁻¹ • (x 0 - x 1)) (x 1) (hsub_mem 0)
    exact ⟨z, hz⟩
  have hstep : ∀ n : ℕ,
      Metric.infDist (x (n + 1)) (zeroSet A) ≤
        (2 * L / γ) * Metric.infDist (x n) (zeroSet A) := by
    intro n
    have hdiff := norm_ppaSeq_succ_sub_le_two_mul_infDist hA hzer hγ_pos x₀ n
    calc Metric.infDist (x (n + 1)) (zeroSet A)
        ≤ L * (‖x (n + 1) - x n‖ / γ) := hstep_raw n
      _ ≤ L * ((2 * Metric.infDist (x n) (zeroSet A)) / γ) := by gcongr
      _ = (2 * L / γ) * Metric.infDist (x n) (zeroSet A) := by ring
  have hpow : ∀ n : ℕ,
      Metric.infDist (x n) (zeroSet A) ≤
        (2 * L / γ) ^ n * Metric.infDist x₀ (zeroSet A) := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      calc Metric.infDist (x (n + 1)) (zeroSet A)
          ≤ (2 * L / γ) * Metric.infDist (x n) (zeroSet A) := hstep n
        _ ≤ (2 * L / γ) * ((2 * L / γ) ^ n * Metric.infDist x₀ (zeroSet A)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 * L / γ) ^ (n + 1) * Metric.infDist x₀ (zeroSet A) := by rw [pow_succ']; ring
  refine ⟨hstep, hpow, ?_⟩
  have hκ_nonneg : 0 ≤ 2 * L / γ := by positivity
  have hκ_lt_one : 2 * L / γ < 1 := (div_lt_one hγ_pos).mpr hγ
  have hlim_pow : Tendsto (fun n : ℕ ↦ (2 * L / γ) ^ n * Metric.infDist x₀ (zeroSet A))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt_one).mul_const
      (Metric.infDist x₀ (zeroSet A))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
    (fun _ ↦ Metric.infDist_nonneg) hpow

end LinearRateGlobal

section AsymptoticDecayLemmas

/-- **Lemma 19** (`LT.tex`): if $f : \mathbb{R} \to \mathbb{R}$ is nonnegative,
antitone, and integrable on $[t_0, \infty)$, then $\lim_{t \to \infty} t f(t) = 0$. -/
theorem tendsto_mul_self_of_antitoneOn_integrableOn {t₀ : ℝ} {f : ℝ → ℝ}
    (hnonneg : ∀ t ∈ Ici t₀, 0 ≤ f t) (hantitone : AntitoneOn f (Ici t₀))
    (hint : MeasureTheory.IntegrableOn f (Ici t₀)) :
    Tendsto (fun t : ℝ ↦ t * f t) atTop (𝓝 0) := by
  have htail_lim : Tendsto (fun t : ℝ ↦ ∫ s in Ici (t / 2), f s) atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦ ∫ s in Ici t₀, (Ici (t / 2)).indicator f s)
        atTop (𝓝 (∫ _ in Ici t₀, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
        ?_ ?_ hint.norm ?_
      · exact Eventually.of_forall fun _ ↦
          hint.aestronglyMeasurable.indicator measurableSet_Ici
      · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦
          norm_indicator_le_norm_self f s
      · exact Eventually.of_forall fun s ↦ by
          refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [eventually_gt_atTop (2 * s)] with t ht
          have hs_not_mem : s ∉ Ici (t / 2) := by
            simp only [mem_Ici, not_le]
            linarith
          exact indicator_of_notMem hs_not_mem f
    rw [MeasureTheory.integral_zero] at hdom
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * t₀)] with t ht
    have hsub : Ici (t / 2) ⊆ Ici t₀ := Ici_subset_Ici.mpr (by linarith)
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr hsub]
  have hbound : ∀ᶠ t : ℝ in atTop, t * f t ≤ 2 * ∫ s in Ici (t / 2), f s := by
    filter_upwards [eventually_ge_atTop (max (2 * t₀) 1)] with t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht2 : 2 * t₀ ≤ t := (le_max_left _ _).trans ht
    have hsub_t0 : Ici (t / 2) ⊆ Ici t₀ := Ici_subset_Ici.mpr (by linarith)
    have hsub_ioc : Ioc (t / 2) t ⊆ Ici (t / 2) := fun _ hx ↦ mem_Ici.mpr hx.1.le
    have hsub_ioc_t0 : Ioc (t / 2) t ⊆ Ici t₀ := hsub_ioc.trans hsub_t0
    have ht_mem : t ∈ Ici t₀ := mem_Ici.mpr (by linarith)
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ f t) (Ioc (t / 2) t) :=
      MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono_int : ∫ _ in Ioc (t / 2) t, f t ≤ ∫ s in Ioc (t / 2) t, f s := by
      refine MeasureTheory.setIntegral_mono_on hconst_int (hint.mono_set hsub_ioc_t0)
        measurableSet_Ioc fun s hs ↦ ?_
      exact hantitone (hsub_ioc_t0 hs) ht_mem hs.2
    have hset_int : ∫ s in Ioc (t / 2) t, f s ≤ ∫ s in Ici (t / 2), f s := by
      refine MeasureTheory.setIntegral_mono_set (hint.mono_set hsub_t0) ?_
        (Eventually.of_forall fun _ hx ↦ hsub_ioc hx)
      change ∀ᵐ s ∂MeasureTheory.volume.restrict (Ici (t / 2)), 0 ≤ f s
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici]
      exact Eventually.of_forall fun s hs ↦ hnonneg s (hsub_t0 hs)
    have hval_const : ∫ _ in Ioc (t / 2) t, f t = (t / 2) * f t := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    linarith
  have hnonneg_ev : ∀ᶠ t : ℝ in atTop, 0 ≤ t * f t := by
    filter_upwards [eventually_ge_atTop (max t₀ 0)] with t ht
    exact mul_nonneg ((le_max_right _ _).trans ht) (hnonneg t ((le_max_left _ _).trans ht))
  have htwo_lim : Tendsto (fun t : ℝ ↦ 2 * ∫ s in Ici (t / 2), f s) atTop (𝓝 0) := by
    simpa using htail_lim.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_lim hnonneg_ev hbound

/-- **Lemma 20** (`LT.tex`): if $(a_n)_{n \in \mathbb{N}}$ is nonnegative,
antitone, and summable, then $\lim_{n \to \infty} n a_n = 0$. -/
theorem tendsto_nat_mul_of_antitone_summable {a : ℕ → ℝ}
    (hnonneg : ∀ n : ℕ, 0 ≤ a n) (hantitone : Antitone a) (hsum : Summable a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0) := by
  have hhalf_atTop : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have htail_sum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (n / 2) n, a k) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range (n / 2), a k)) atTop (𝓝 0) := by
      simpa using hsum.hasSum.tendsto_sum_nat.sub (hsum.hasSum.tendsto_sum_nat.comp hhalf_atTop)
    refine hdiff.congr fun n ↦ ?_
    rw [Finset.sum_Ico_eq_sub _ (Nat.div_le_self n 2)]
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ 2 * (∑ k ∈ Finset.Ico (n / 2) n, a k) + a n) atTop (𝓝 0) := by
    simpa using (htail_sum.const_mul 2).add hsum.tendsto_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hnonneg n)) (fun n ↦ ?_)
  have hsum_ge : ((n - n / 2 : ℕ) : ℝ) * a n ≤ ∑ k ∈ Finset.Ico (n / 2) n, a k := by
    calc ((n - n / 2 : ℕ) : ℝ) * a n
        = ∑ _ ∈ Finset.Ico (n / 2) n, a n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (n / 2) n, a k :=
          Finset.sum_le_sum fun k hk ↦ hantitone (Finset.mem_Ico.mp hk).2.le
  have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) + 1 by omega)
  calc (n : ℝ) * a n
      ≤ (2 * ((n - n / 2 : ℕ) : ℝ) + 1) * a n :=
        mul_le_mul_of_nonneg_right hn_le (hnonneg n)
    _ = 2 * (((n - n / 2 : ℕ) : ℝ) * a n) + a n := by ring
    _ ≤ 2 * (∑ k ∈ Finset.Ico (n / 2) n, a k) + a n := by linarith

/-- **Remark 21** (`LT.tex`, lines 751–757): monotonicity cannot be omitted from Lemma 20; the
sequence supported on positive squares $x_{k^2} = 1 / k^2$ (and $0$ otherwise) is nonnegative
and summable, yet $(n x_n)_{n \in \mathbb{N}}$ does not converge to `0`. -/
theorem exists_summable_nonneg_not_tendsto_nat_mul :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 0 ≤ x n) ∧ Summable x ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 0) := by
  classical
  let x : ℕ → ℝ := fun n ↦ if ∃ k : ℕ, 1 ≤ k ∧ n = k ^ 2 then (n : ℝ)⁻¹ else 0
  refine ⟨x, fun n ↦ ?_, ?_, ?_⟩
  · dsimp [x]
    split_ifs <;> positivity
  · let φ : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      have hsq : a + 1 = b + 1 := Nat.pow_left_injective two_ne_zero hab
      omega
    have hsum_comp : Summable (x ∘ φ) := by
      have hbase : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
        have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
        simpa [one_div, Nat.cast_add, Nat.cast_one] using h1
      refine hbase.congr fun k ↦ ?_
      have hex : ∃ m : ℕ, 1 ≤ m ∧ φ k = m ^ 2 := ⟨k + 1, by omega, rfl⟩
      simp [x, φ, Nat.cast_add, Nat.cast_one]
    refine (hφ_inj.summable_iff fun n hn ↦ ?_).mp hsum_comp
    have hnot : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = k ^ 2 := by
      rintro ⟨k, hk, rfl⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact hn ⟨m, rfl⟩
    simp [x, hnot]
  · intro htend
    let φ : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
    have hφ_mono : StrictMono φ := fun a b hab ↦ by
      dsimp [φ]
      gcongr
    have hcomp : Tendsto (fun k : ℕ ↦ (φ k : ℝ) * x (φ k)) atTop (𝓝 0) :=
      htend.comp hφ_mono.tendsto_atTop
    have hconst : (fun k : ℕ ↦ (φ k : ℝ) * x (φ k)) = fun _ ↦ (1 : ℝ) := by
      ext k
      have hex : ∃ m : ℕ, 1 ≤ m ∧ φ k = m ^ 2 := ⟨k + 1, by omega, rfl⟩
      have hne : (φ k : ℝ) ≠ 0 := by
        dsimp [φ]
        positivity
      simp [x, hex, mul_inv_cancel₀ hne]
    rw [hconst] at hcomp
    have hone_zero : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp
    norm_num at hone_zero

end AsymptoticDecayLemmas

section ConvexPotentialRate

/-- **Theorem 22** (`LT.tex`): explicit sublinear and linear convergence rates of
the proximal point algorithm $x_{n+1} = J_{\gamma \partial f}(x_n)$ for a proper, epigraph-convex,
lower-semicontinuous potential $f : H \to \overline{\mathbb{R}}$ on a real Hilbert space $H$ whose
inverse subdifferential $(\partial f)^{-1}$ is $R$-continuous at `0` with modulus $\rho$ and
radius $\sigma > 0$. -/
theorem ppaSeq_subdifferential_rate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hφ : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hlsc : LowerSemicontinuous f)
    {σ : ℝ} {ρ : ℝ → ℝ} (hσ : 0 < σ) (hmono : MonotoneOn ρ (Ici 0))
    (hρ0 : ρ 0 = 0) (hρlim : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (hRcont : (0 : H) ∈ effectiveDomain (opInv (TauCeti.subdifferential (innerₗ H) f)) ∧
      ∀ y ∈ Metric.closedBall (0 : H) σ,
        ∀ u ∈ opInv (TauCeti.subdifferential (innerₗ H) f) y,
          ∃ z ∈ opInv (TauCeti.subdifferential (innerₗ H) f) 0, ‖u - z‖ ≤ ρ ‖y - 0‖)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : H) :
    let df := TauCeti.subdifferential (innerₗ H) f
    let S := zeroSet df
    let x := ppaSeq df γ x₀
    let xStar := Metric.nearestPointProj S x₀
    let fStar := (f xStar).toReal
    (∀ z : H, (fStar : EReal) ≤ f z) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) ∧
    (∃ n₀ : ℕ, ‖x (n₀ + 1) - x n₀‖ / γ ≤ σ) ∧
    (∀ n₀ : ℕ, ‖x (n₀ + 1) - x n₀‖ / γ ≤ σ →
      (∀ n : ℕ, n₀ ≤ n →
        Metric.infDist (x (n + 1)) S ≤ ρ (‖x (n + 1) - x n‖ / γ) ∧
        (f (x (n + 1))).toReal - fStar ≤
          (‖x (n + 1) - x n‖ / γ) * Metric.infDist (x (n + 1)) S ∧
        (f (x (n + 1))).toReal - fStar ≤
          ρ (‖x (n + 1) - x n‖ / γ) * (‖x (n + 1) - x n‖ / γ)) ∧
      Tendsto (fun n : ℕ ↦ ρ (‖x (n + 1) - x n‖ / γ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (f (x (n + 1))).toReal - fStar) atTop (𝓝 0) ∧
      ((∃ L : ℝ, 0 < L ∧ (∀ r ∈ Ici (0 : ℝ), ρ r = L * r) ∧ 2 * L < γ) →
        ∀ L : ℝ, 0 < L → (∀ r ∈ Ici (0 : ℝ), ρ r = L * r) → 2 * L < γ →
          ∀ n : ℕ, n₀ ≤ n →
            Metric.infDist (x (n + 1)) S ≤ (2 * L / γ) * Metric.infDist (x n) S ∧
            Metric.infDist (x (n₀ + (n - n₀))) S ≤
              (2 * L / γ) ^ (n - n₀) * Metric.infDist (x n₀) S ∧
            (f (x (n + 1))).toReal - fStar ≤
              (2 / γ) * (2 * L / γ) ^ (2 * (n - n₀)) * Metric.infDist (x n₀) S ^ 2)) := by
  intro df S x xStar fStar
  have hx_succ : ∀ k : ℕ, x (k + 1) = resolvent df γ (x k) := fun k ↦ ppaSeq_succ df γ x₀ k
  have hA : IsMaximalMonotone df := isMaximalMonotone_subdifferential hφ hconv hlsc
  have hS_ne : S.Nonempty := hRcont.1
  have hxStar_mem : xStar ∈ S := hA.nearestPointProj_zeroSet_mem hS_ne x₀
  have hmin_xStar : IsMinOn f Set.univ xStar :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hφ).mp hxStar_mem
  have hxStar_ne_top : f xStar ≠ ⊤ := by
    intro htop
    have hemp : df xStar = ∅ := TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) htop
    have hxStar_mem' : (0 : H) ∈ df xStar := hxStar_mem
    rw [hemp] at hxStar_mem'
    exact Set.notMem_empty (0 : H) hxStar_mem'
  have hfStar_coe : (fStar : EReal) = f xStar :=
    EReal.coe_toReal hxStar_ne_top (hφ.ne_bot xStar)
  have hfStar_le : ∀ z : H, (fStar : EReal) ≤ f z := by
    intro z
    rw [hfStar_coe]
    exact hmin_xStar trivial
  set τ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hτ : 0 < τ := hγ
  have hres_eq : ∀ y : H, resolvent df γ y = VariationalAnalysis.proximalOp f τ y :=
    resolvent_subdifferential_eq_proximalOp_of_pos hφ hconv hlsc hγ
  have hx_succ_ne_top : ∀ n : ℕ, f (x (n + 1)) ≠ ⊤ := by
    intro n
    rw [hx_succ n, hres_eq]
    exact VariationalAnalysis.apply_proximalOp_ne_top hφ hconv hlsc hτ (x n)
  have hx_succ_coe : ∀ n : ℕ, ((f (x (n + 1))).toReal : EReal) = f (x (n + 1)) :=
    fun n ↦ EReal.coe_toReal (hx_succ_ne_top n) (hφ.ne_bot _)
  have hfStar_le_succ : ∀ n : ℕ, fStar ≤ (f (x (n + 1))).toReal := by
    intro n
    exact EReal.coe_le_coe_iff.mp ((hfStar_le (x (n + 1))).trans_eq (hx_succ_coe n).symm)
  have hsub_mem : ∀ n : ℕ, γ⁻¹ • (x n - x (n + 1)) ∈ df (x (n + 1)) := by
    intro n
    rw [hx_succ n]
    exact hA.sub_resolvent_mem hγ (x n)
  have hstep_sq : ∀ k : ℕ,
      ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
        γ * ((f (x (k + 1))).toReal - (f (x (k + 2))).toReal) := by
    intro k
    have hmem := (TauCeti.mem_subdifferential_iff (innerₗ H)).mp (hsub_mem (k + 1))
    have hsub := hmem.2.2 (x (k + 1))
    rw [← hx_succ_coe (k + 1), ← hx_succ_coe k, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hinner : innerₗ H (x (k + 1) - x (k + 2)) (γ⁻¹ • (x (k + 1) - x (k + 2))) =
        γ⁻¹ * ‖x (k + 2) - x (k + 1)‖ ^ 2 := by
      simp only [innerₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_sub_rev]
    rw [hinner] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hγ.le
    have hcancel : γ * ((f (x (k + 2))).toReal + γ⁻¹ * ‖x (k + 2) - x (k + 1)‖ ^ 2) =
        γ * (f (x (k + 2))).toReal + ‖x (k + 2) - x (k + 1)‖ ^ 2 := by
      field_simp [hγ.ne']
    linarith
  have hsum_sq : Summable (fun n : ℕ ↦ ‖x (n + 1) - x n‖ ^ 2) := by
    have hsum_shift : Summable (fun k : ℕ ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
      refine summable_of_sum_range_le (c := γ * ((f (x 1)).toReal - fStar))
        (fun k ↦ sq_nonneg _) (fun N ↦ ?_)
      have htele : ∑ k ∈ Finset.range N, ((f (x (k + 1))).toReal - (f (x (k + 2))).toReal) =
          (f (x 1)).toReal - (f (x (N + 1))).toReal := by
        simpa using Finset.sum_range_sub' (fun k ↦ (f (x (k + 1))).toReal) N
      calc ∑ k ∈ Finset.range N, ‖x (k + 2) - x (k + 1)‖ ^ 2
          ≤ ∑ k ∈ Finset.range N, γ * ((f (x (k + 1))).toReal - (f (x (k + 2))).toReal) :=
            Finset.sum_le_sum fun k _ ↦ hstep_sq k
        _ = γ * ∑ k ∈ Finset.range N, ((f (x (k + 1))).toReal - (f (x (k + 2))).toReal) :=
            (Finset.mul_sum _ _ _).symm
        _ = γ * ((f (x 1)).toReal - (f (x (N + 1))).toReal) := by rw [htele]
        _ ≤ γ * ((f (x 1)).toReal - fStar) := by
            have hleN := hfStar_le_succ N
            exact mul_le_mul_of_nonneg_left (by linarith) hγ.le
    exact (summable_nat_add_iff 1).mp hsum_shift
  have hantitone_diff : Antitone (fun n : ℕ ↦ ‖x (n + 1) - x n‖) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hlip := (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
    have hd := hlip.dist_le_mul (x (n + 1)) (x n)
    rw [dist_eq_norm, dist_eq_norm, ← hx_succ (n + 1), ← hx_succ n, NNReal.coe_one, one_mul] at hd
    exact hd
  have hantitone_sq : Antitone (fun n : ℕ ↦ ‖x (n + 1) - x n‖ ^ 2) :=
    fun m n hmn ↦ pow_le_pow_left₀ (norm_nonneg _) (hantitone_diff hmn) 2
  have hpart_a : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_nat_mul_of_antitone_summable (fun _ ↦ sq_nonneg _) hantitone_sq hsum_sq
  have hstep_lim_zero : Tendsto (fun n : ℕ ↦ ‖x (n + 1) - x n‖ / γ) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun n : ℕ ↦ ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) :=
      hsum_sq.tendsto_atTop_zero
    have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt
    simpa using hnorm_zero.div_const γ
  have hex_threshold : ∃ n₀ : ℕ, ‖x (n₀ + 1) - x n₀‖ / γ ≤ σ := by
    obtain ⟨n₀, hn₀_lt⟩ := (hstep_lim_zero.eventually (gt_mem_nhds hσ)).exists
    exact ⟨n₀, hn₀_lt.le⟩
  refine ⟨hfStar_le, hpart_a, hex_threshold, ?_⟩
  intro n₀ hn₀
  have hρ_nonneg : ∀ n : ℕ, 0 ≤ ρ (‖x (n + 1) - x n‖ / γ) := by
    intro n
    rw [← hρ0]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity)) (by positivity)
  have hdist_le : ∀ n : ℕ, n₀ ≤ n →
      Metric.infDist (x (n + 1)) S ≤ ρ (‖x (n + 1) - x n‖ / γ) := by
    intro n hn
    have hnorm_u : ‖γ⁻¹ • (x n - x (n + 1))‖ = ‖x (n + 1) - x n‖ / γ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), norm_sub_rev, div_eq_inv_mul]
    have huball : γ⁻¹ • (x n - x (n + 1)) ∈ Metric.closedBall (0 : H) σ := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_u]
      exact (div_le_div_of_nonneg_right (hantitone_diff hn) hγ.le).trans hn₀
    obtain ⟨z, hz, hle⟩ := hRcont.2 _ huball (x (n + 1)) (hsub_mem n)
    rw [sub_zero, hnorm_u] at hle
    exact (Metric.infDist_le_dist_of_mem hz).trans ((dist_eq_norm _ _).trans_le hle)
  have hf_le_dist : ∀ n : ℕ, n₀ ≤ n →
      (f (x (n + 1))).toReal - fStar ≤
        (‖x (n + 1) - x n‖ / γ) * Metric.infDist (x (n + 1)) S := by
    intro n _
    set xProj := Metric.nearestPointProj S (x (n + 1))
    have hxProj_mem : xProj ∈ S := hA.nearestPointProj_zeroSet_mem hS_ne (x (n + 1))
    have hmin_xProj : IsMinOn f Set.univ xProj :=
      (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hφ).mp hxProj_mem
    have hf_xProj : f xProj = (fStar : EReal) :=
      le_antisymm ((hmin_xProj trivial).trans_eq hfStar_coe.symm) (hfStar_le xProj)
    have hmem := (TauCeti.mem_subdifferential_iff (innerₗ H)).mp (hsub_mem n)
    have hsub := hmem.2.2 xProj
    rw [hf_xProj, ← hx_succ_coe n, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hinner_eq : -innerₗ H (xProj - x (n + 1)) (γ⁻¹ • (x n - x (n + 1))) =
        ⟪x (n + 1) - xProj, γ⁻¹ • (x n - x (n + 1))⟫_ℝ := by
      rw [innerₗ_apply_apply, ← inner_neg_left, neg_sub]
    have hnorm_u : ‖γ⁻¹ • (x n - x (n + 1))‖ = ‖x (n + 1) - x n‖ / γ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), norm_sub_rev, div_eq_inv_mul]
    have hdist_proj : ‖x (n + 1) - xProj‖ = Metric.infDist (x (n + 1)) S :=
      norm_sub_nearestPointProj_zeroSet_eq_infDist hA hS_ne (x (n + 1))
    calc (f (x (n + 1))).toReal - fStar
        ≤ -innerₗ H (xProj - x (n + 1)) (γ⁻¹ • (x n - x (n + 1))) := by linarith
      _ = ⟪x (n + 1) - xProj, γ⁻¹ • (x n - x (n + 1))⟫_ℝ := hinner_eq
      _ ≤ ‖x (n + 1) - xProj‖ * ‖γ⁻¹ • (x n - x (n + 1))‖ := real_inner_le_norm _ _
      _ = (‖x (n + 1) - x n‖ / γ) * Metric.infDist (x (n + 1)) S := by
          rw [hdist_proj, hnorm_u, mul_comm]
  have hf_le_rho : ∀ n : ℕ, n₀ ≤ n →
      (f (x (n + 1))).toReal - fStar ≤
        ρ (‖x (n + 1) - x n‖ / γ) * (‖x (n + 1) - x n‖ / γ) := by
    intro n hn
    calc (f (x (n + 1))).toReal - fStar
        ≤ (‖x (n + 1) - x n‖ / γ) * Metric.infDist (x (n + 1)) S := hf_le_dist n hn
      _ ≤ (‖x (n + 1) - x n‖ / γ) * ρ (‖x (n + 1) - x n‖ / γ) :=
          mul_le_mul_of_nonneg_left (hdist_le n hn) (by positivity)
      _ = ρ (‖x (n + 1) - x n‖ / γ) * (‖x (n + 1) - x n‖ / γ) := mul_comm _ _
  have hρ_tendsto : Tendsto (fun n : ℕ ↦ ρ (‖x (n + 1) - x n‖ / γ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hρlim ε hε
    filter_upwards [hstep_lim_zero.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_nonneg n)]
    rcases eq_or_lt_of_le (show 0 ≤ ‖x (n + 1) - x n‖ / γ by positivity) with hzero | hpos
    · rw [← hzero, hρ0]; exact hε
    · have hdist := hδ_bound (mem_Ioi.mpr hpos)
        (by rwa [Real.dist_eq, sub_zero, abs_of_pos hpos])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_nonneg n)] at hdist
  have hf_tendsto : Tendsto (fun n : ℕ ↦ (f (x (n + 1))).toReal - fStar) atTop (𝓝 0) := by
    have hprod_lim :
        Tendsto (fun n : ℕ ↦ ρ (‖x (n + 1) - x n‖ / γ) * (‖x (n + 1) - x n‖ / γ))
          atTop (𝓝 0) := by
      simpa using hρ_tendsto.mul hstep_lim_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim ?_ ?_
    · exact Eventually.of_forall fun n ↦ sub_nonneg.mpr (hfStar_le_succ n)
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      exact hf_le_rho n hn
  refine ⟨fun n hn ↦ ⟨hdist_le n hn, hf_le_dist n hn, hf_le_rho n hn⟩, hρ_tendsto, hf_tendsto, ?_⟩
  intro _ L hL hρL hγL
  have hlin_step : ∀ n : ℕ, n₀ ≤ n →
      Metric.infDist (x (n + 1)) S ≤ (2 * L / γ) * Metric.infDist (x n) S := by
    intro n hn
    have hρ_eq : ρ (‖x (n + 1) - x n‖ / γ) = L * (‖x (n + 1) - x n‖ / γ) :=
      hρL (‖x (n + 1) - x n‖ / γ) (mem_Ici.mpr (by positivity))
    have hdiff := norm_ppaSeq_succ_sub_le_two_mul_infDist hA hS_ne hγ x₀ n
    calc Metric.infDist (x (n + 1)) S
        ≤ ρ (‖x (n + 1) - x n‖ / γ) := hdist_le n hn
      _ = L * (‖x (n + 1) - x n‖ / γ) := hρ_eq
      _ ≤ L * ((2 * Metric.infDist (x n) S) / γ) := by gcongr
      _ = (2 * L / γ) * Metric.infDist (x n) S := by ring
  have hlin_pow : ∀ k : ℕ,
      Metric.infDist (x (n₀ + k)) S ≤ (2 * L / γ) ^ k * Metric.infDist (x n₀) S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_ge : n₀ ≤ n₀ + k := Nat.le_add_right n₀ k
      calc Metric.infDist (x (n₀ + (k + 1))) S
          = Metric.infDist (x ((n₀ + k) + 1)) S := by ring_nf
        _ ≤ (2 * L / γ) * Metric.infDist (x (n₀ + k)) S := hlin_step (n₀ + k) hk_ge
        _ ≤ (2 * L / γ) * ((2 * L / γ) ^ k * Metric.infDist (x n₀) S) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 * L / γ) ^ (k + 1) * Metric.infDist (x n₀) S := by rw [pow_succ']; ring
  intro n hn
  refine ⟨hlin_step n hn, hlin_pow (n - n₀), ?_⟩
  have hρ_eq : ρ (‖x (n + 1) - x n‖ / γ) = L * (‖x (n + 1) - x n‖ / γ) :=
    hρL (‖x (n + 1) - x n‖ / γ) (mem_Ici.mpr (by positivity))
  have hdiff := norm_ppaSeq_succ_sub_le_two_mul_infDist hA hS_ne hγ x₀ n
  have hr_le : ‖x (n + 1) - x n‖ / γ ≤ (2 * Metric.infDist (x n) S) / γ :=
    div_le_div_of_nonneg_right hdiff hγ.le
  have hκ_le_one : 2 * L / γ ≤ 1 := (div_le_one hγ).mpr hγL.le
  have hdist_n : Metric.infDist (x n) S ≤ (2 * L / γ) ^ (n - n₀) * Metric.infDist (x n₀) S := by
    simpa [Nat.add_sub_of_le hn] using hlin_pow (n - n₀)
  have hdist_sq :
      Metric.infDist (x n) S ^ 2 ≤
        (2 * L / γ) ^ (2 * (n - n₀)) * Metric.infDist (x n₀) S ^ 2 := by
    calc Metric.infDist (x n) S ^ 2
        ≤ ((2 * L / γ) ^ (n - n₀) * Metric.infDist (x n₀) S) ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg hdist_n 2
      _ = (2 * L / γ) ^ (2 * (n - n₀)) * Metric.infDist (x n₀) S ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (n - n₀) 2]
  calc (f (x (n + 1))).toReal - fStar
      ≤ ρ (‖x (n + 1) - x n‖ / γ) * (‖x (n + 1) - x n‖ / γ) := hf_le_rho n hn
    _ = L * (‖x (n + 1) - x n‖ / γ) ^ 2 := by rw [hρ_eq]; ring
    _ ≤ L * ((2 * Metric.infDist (x n) S) / γ) ^ 2 := by gcongr
    _ = (2 / γ) * (2 * L / γ) * Metric.infDist (x n) S ^ 2 := by ring
    _ ≤ (2 / γ) * 1 * Metric.infDist (x n) S ^ 2 := by
        have hsq_nn : 0 ≤ Metric.infDist (x n) S ^ 2 := sq_nonneg _
        gcongr
    _ = (2 / γ) * Metric.infDist (x n) S ^ 2 := by ring
    _ ≤ (2 / γ) * ((2 * L / γ) ^ (2 * (n - n₀)) * Metric.infDist (x n₀) S ^ 2) :=
        mul_le_mul_of_nonneg_left hdist_sq (by positivity)
    _ = (2 / γ) * (2 * L / γ) ^ (2 * (n - n₀)) * Metric.infDist (x n₀) S ^ 2 := by ring

end ConvexPotentialRate

section NonVacuityWitness

private noncomputable def halfNormSqEReal {H : Type*} [NormedAddCommGroup H] (z : H) : EReal :=
  (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)

private theorem isProperPotential_halfNormSqEReal
    {H : Type*} [NormedAddCommGroup H] :
    VariationalAnalysis.IsProperPotential (halfNormSqEReal (H := H)) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

private theorem convex_epigraph_halfNormSqEReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Convex ℝ {q : H × ℝ | halfNormSqEReal q.1 ≤ q.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, halfNormSqEReal, EReal.coe_le_coe_iff, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hquad : ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    have hnonneg : 0 ≤ (a * b) * ‖p.1 - q.1‖ ^ 2 := by positivity
    have hident :
        a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - ‖a • p.1 + b • q.1‖ ^ 2 =
          (a * b) * ‖p.1 - q.1‖ ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q.1 p.1]
      ring
    linarith
  nlinarith

private theorem lowerSemicontinuous_halfNormSqEReal
    {H : Type*} [NormedAddCommGroup H] :
    LowerSemicontinuous (halfNormSqEReal (H := H)) := by
  have hcont : Continuous (halfNormSqEReal (H := H)) :=
    EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2))
  exact hcont.lowerSemicontinuous

private theorem subdifferential_halfNormSqEReal_eq_ofFun_id
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H)) = ofFun id := by
  ext x y
  change y ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔ y ∈ ({x} : Set H)
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  simp only [innerₗ_apply_apply]
  constructor
  · intro h
    have h1 := h y
    have hsq : ‖y - x‖ ^ 2 ≤ 0 := by
      have hident :
          (1 / 2 : ℝ) * ‖y‖ ^ 2 - ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪y - x, y⟫_ℝ) =
            -((1 / 2 : ℝ) * ‖y - x‖ ^ 2) := by
        simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          real_inner_comm x y]
        ring
      linarith
    have hnorm0 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro hy x'
    subst hy
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x' - y‖ ^ 2 := by positivity
    have hident :
        (1 / 2 : ℝ) * ‖x'‖ ^ 2 - ((1 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪x' - y, y⟫_ℝ) =
          (1 / 2 : ℝ) * ‖x' - y‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_comm x' y]
      ring
    linarith

/-- **Intended-domain joint non-vacuity witness** on an arbitrary nontrivial real Hilbert space
`H`: for $f(z) = \frac{1}{2}\|z\|^2$, all hypotheses of Theorem 18 and Theorem 22(a)(b)(c) hold
jointly with $\partial f = \mathrm{id}$, $(\partial f)^{-1} = \mathrm{id}$, modulus $\rho(r) = r$
($L = 1$), step size $\gamma = 3 > 2L$, and nonzero initial point $x_0 \ne 0$. -/
theorem ppaSeq_subdifferential_rate_nonvacuous
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → EReal) (σ γ L : ℝ) (ρ : ℝ → ℝ) (x₀ : H) (n₀ : ℕ),
      VariationalAnalysis.IsProperPotential f ∧
      Convex ℝ {q : H × ℝ | f q.1 ≤ q.2} ∧
      LowerSemicontinuous f ∧
      0 < σ ∧ 0 < γ ∧ 0 < L ∧ 2 * L < γ ∧
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Ici (0 : ℝ), ρ r = L * r) ∧
      x₀ ≠ 0 ∧
      zeroSet (TauCeti.subdifferential (innerₗ H) f) = ({0} : Set H) ∧
      IsGloballyRLipschitzAt (opInv (TauCeti.subdifferential (innerₗ H) f)) 0 ∧
      ‖ppaSeq (TauCeti.subdifferential (innerₗ H) f) γ x₀ (n₀ + 1) -
        ppaSeq (TauCeti.subdifferential (innerₗ H) f) γ x₀ n₀‖ / γ ≤ σ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  refine ⟨halfNormSqEReal, ‖x₀‖ + 1, 3, 1, fun r ↦ 1 * r, x₀, 0,
    isProperPotential_halfNormSqEReal, convex_epigraph_halfNormSqEReal,
    lowerSemicontinuous_halfNormSqEReal, by positivity, by norm_num, by norm_num, by norm_num,
    fun r₁ _ r₂ _ hle ↦ by linarith, by simp, ?_, fun _ _ ↦ rfl, hx₀, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ (1 : ℝ) * r) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · ext z
    simp [subdifferential_halfNormSqEReal_eq_ofFun_id]
  · rw [subdifferential_halfNormSqEReal_eq_ofFun_id]
    refine ⟨⟨0, by simp⟩, 1, zero_lt_one, fun y u hu ↦ ?_⟩
    rw [mem_opInv_iff] at hu
    change y ∈ ({u} : Set H) at hu
    rw [Set.mem_singleton_iff] at hu
    refine ⟨0, by simp, ?_⟩
    rw [sub_zero, one_mul, hu, sub_zero]
  · have hA : IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) :=
      isMaximalMonotone_subdifferential isProperPotential_halfNormSqEReal
        convex_epigraph_halfNormSqEReal lowerSemicontinuous_halfNormSqEReal
    have hzer :
        (zeroSet (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H)))).Nonempty :=
      ⟨0, by simp [subdifferential_halfNormSqEReal_eq_ofFun_id]⟩
    have hdiff := norm_ppaSeq_succ_sub_le_two_mul_infDist hA hzer (by norm_num : (0 : ℝ) < 3) x₀ 0
    have hinf : Metric.infDist x₀ (zeroSet (TauCeti.subdifferential (innerₗ H)
        (halfNormSqEReal (H := H)))) ≤ ‖x₀‖ := by
      have h0mem : (0 : H) ∈ zeroSet (TauCeti.subdifferential (innerₗ H)
          (halfNormSqEReal (H := H))) := by
        simp [subdifferential_halfNormSqEReal_eq_ofFun_id]
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem h0mem
    have hdiv : ‖ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 1 -
        ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 0‖ / 3 ≤
        (2 * ‖x₀‖) / 3 := by
      have hdiff' :
          ‖ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 1 -
            ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 0‖ ≤
          2 * Metric.infDist x₀ (zeroSet (TauCeti.subdifferential (innerₗ H)
            (halfNormSqEReal (H := H)))) := by
        simpa [ppaSeq_zero] using hdiff
      have hle : ‖ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 1 -
          ppaSeq (TauCeti.subdifferential (innerₗ H) (halfNormSqEReal (H := H))) 3 x₀ 0‖ ≤
          2 * ‖x₀‖ :=
        hdiff'.trans (mul_le_mul_of_nonneg_left hinf zero_le_two)
      exact div_le_div_of_nonneg_right hle (by norm_num)
    have hnn := norm_nonneg x₀
    linarith

/-- Concrete instantiation on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
theorem ppaSeq_subdifferential_rate_euclidean2_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (σ γ L : ℝ) (ρ : ℝ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (n₀ : ℕ),
      VariationalAnalysis.IsProperPotential f ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | f q.1 ≤ q.2} ∧
      LowerSemicontinuous f ∧
      0 < σ ∧ 0 < γ ∧ 0 < L ∧ 2 * L < γ ∧
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Ici (0 : ℝ), ρ r = L * r) ∧
      x₀ ≠ 0 ∧
      zeroSet (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) =
        ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsGloballyRLipschitzAt
        (opInv (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f)) 0 ∧
      ‖ppaSeq (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ x₀ (n₀ + 1) -
        ppaSeq (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ x₀ n₀‖ / γ ≤
        σ :=
  ppaSeq_subdifferential_rate_nonvacuous (EuclideanSpace ℝ (Fin 2))

end NonVacuityWitness

end Papers.arxiv_2408_09139
