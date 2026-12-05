module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.CMultiQueue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Concentration of Rank Errors in the 2-MultiQueue (`cor:rank-error-concentration`)

This module formalizes Janson's upper tail bound for sums of independent geometric random variables
(Janson 2018, Theorem 2.1, proved unconditionally under standard Lean axioms) and applies it to
prove Theorem `cor:rank-error-concentration` (`arXiv:2410.08714`, `main.tex`, lines 533–552):

* `janson_geometric_sum_tail`: for independent `X_i ~ Geom₁(p_i)` with `p_* ≤ p_i` and
  `μ = ∑ 1 / p_i`, `Pr[∑ X_i ≥ k · μ] ≤ exp(-p_* · μ · (k - 1 - log k))` for every `k ≥ 1`.
* `stationaryTrajectoryPMF`: the genuine `M`-step stationary Markov chain trajectory of
  `(gapState, deletionChoice)` pairs for the `σ`-MultiQueue.
* `thm_rank_error_concentration` (`cor:rank-error-concentration`): in the stationary
  `2`-MultiQueue, for any polynomial horizon `n^d` and target error exponent `α`, there is an
  explicit constant `K` such that the probability that any rank error over `n^d` deletions reaches
  `K · n · log n` is at most `n^{-α}` for all `n ≥ 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Generalized Bernoulli inequality and product `tsum` helper -/

/-- Generalized Bernoulli inequality: for `a ∈ (0, 1)` and `r ∈ [0, 1]`, `(1 - a)^r ≤ 1 - r * a`. -/
private theorem one_sub_rpow_le_one_sub_mul {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - a) ^ r ≤ 1 - r * a := by
  let h : ℝ → ℝ := fun u => (1 - u) ^ r - (1 - r * u)
  have hderiv : ∀ u ∈ Set.Icc 0 a,
      HasDerivAt h (r * (1 - (1 - u) ^ (r - 1))) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ r) (-1 * r * (1 - u) ^ (r - 1)) u :=
      h1.rpow_const (Or.inl h1u.ne')
    have h3 : HasDerivAt (fun t : ℝ => 1 - r * t) (-r) u := by
      simpa using ((hasDerivAt_id u).const_mul r).const_sub (1 : ℝ)
    convert h2.sub h3 using 1
    ring
  have hanti : AntitoneOn h (Set.Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huIcc : u ∈ Set.Icc 0 a := Set.Ioo_subset_Icc_self hu
      rw [(hderiv u huIcc).deriv]
      have h1u_pos : 0 < 1 - u := by linarith [huIcc.2]
      have h1u_le1 : 1 - u ≤ 1 := by linarith [huIcc.1]
      have hpow_ge1 : 1 ≤ (1 - u) ^ (r - 1) := by
        have hneg : 0 ≤ 1 - r := by linarith
        have hle : (1 - u) ^ (1 - r) ≤ 1 := Real.rpow_le_one h1u_pos.le h1u_le1 hneg
        have hinv : (1 - u) ^ (r - 1) = ((1 - u) ^ (1 - r))⁻¹ := by
          rw [← Real.rpow_neg h1u_pos.le]; congr 1; ring
        rw [hinv]
        exact one_le_inv₀ (Real.rpow_pos_of_pos h1u_pos _) |>.mpr hle
      nlinarith
  have hle : h a ≤ h 0 := hanti ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le
  dsimp only [h] at hle
  simp only [sub_zero, Real.one_rpow, mul_zero, sub_self] at hle
  linarith

/-- Factorization of a `tsum` of a product over `Fin m → ℕ` in `ℝ≥0∞`. -/
private theorem tsum_fin_prod_ennreal : ∀ (m : ℕ) (g : Fin m → ℕ → ℝ≥0∞),
    ∑' d : Fin m → ℕ, (∏ i : Fin m, g i (d i)) = ∏ i : Fin m, ∑' x : ℕ, g i x
  | 0, g => by
    rw [tsum_fintype, Finset.univ_unique]
    simp
  | m + 1, g => by
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    rw [← e.tsum_eq]
    have hbody : ∀ p : ℕ × (Fin m → ℕ),
        (∏ i : Fin (m + 1), g i (e p i)) = g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hbody]
    rw [tsum_prod', Fin.prod_univ_succ]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_fin_prod_ennreal m]

/-! ### Janson Theorem 2.1 (upper tail bound for sums of independent geometric RVs) -/

/-- **Janson (2018), Theorem 2.1** (`main.tex`, line 540):
Let `X_i ~ Geom₁(p_i)` (`i : Fin m`) be independent geometric random variables with success
probabilities `p_i ≥ p_* > 0`, and let `μ = ∑ i, 1 / p_i`. Then for every `k ≥ 1`,
`Pr[∑ i, X_i ≥ k · μ] ≤ exp(-p_* · μ · (k - 1 - log k))`. -/
theorem janson_geometric_sum_tail {m : ℕ} (p : Fin m → unitInterval) (hp : ∀ i, p i ≠ 0)
    {pStar : ℝ} (hpStar_pos : 0 < pStar) (hpStar_le : ∀ i, pStar ≤ (p i : ℝ))
    {k : ℝ} (hk : 1 ≤ k) :
    (Measure.pi fun i : Fin m => geometricMeasure (p i)).real
        {d : Fin m → ℕ | k * (∑ i : Fin m, ((p i : ℝ))⁻¹) ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)} ≤
      Real.exp (-(pStar * (∑ i : Fin m, ((p i : ℝ))⁻¹) * (k - 1 - Real.log k))) := by
  let ν : Measure (Fin m → ℕ) := Measure.pi fun i => geometricMeasure (p i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let μ : ℝ := ∑ i : Fin m, ((p i : ℝ))⁻¹
  have hreal_le_one : ∀ s : Set (Fin m → ℕ), ν.real s ≤ 1 := fun s => by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul, neg_zero, Real.exp_zero]
    exact hreal_le_one _
  by_cases hk1 : k = 1
  · subst hk1
    simp only [sub_self, Real.log_one, mul_zero, neg_zero, Real.exp_zero]
    exact hreal_le_one _
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hk_gt1 : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
  have hpStar_le1 : pStar ≤ 1 := (hpStar_le ⟨0, hm_pos⟩).trans (p ⟨0, hm_pos⟩).2.2
  have hp_pos : ∀ i : Fin m, 0 < (p i : ℝ) := fun i => lt_of_lt_of_le hpStar_pos (hpStar_le i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp_pos i).le
  let a : ℝ := 1 - 1 / k
  have ha0 : 0 < a := by
    dsimp only [a]
    have : 1 / k < 1 := (div_lt_one (by linarith)).mpr hk_gt1
    linarith
  have ha1 : a < 1 := by
    dsimp only [a]
    have : 0 < 1 / k := by positivity
    linarith
  have hap_pos : 0 < a * pStar := mul_pos ha0 hpStar_pos
  have hap_lt1 : a * pStar < 1 := by nlinarith
  have h1ap_pos : 0 < 1 - a * pStar := by linarith
  let t : ℝ := -Real.log (1 - a * pStar)
  have ht_pos : 0 < t := by
    dsimp only [t]
    have : Real.log (1 - a * pStar) < 0 := Real.log_neg h1ap_pos (by linarith)
    linarith
  have hexp_neg_t : Real.exp (-t) = 1 - a * pStar := by
    dsimp only [t]; rw [neg_neg, Real.exp_log h1ap_pos]
  have hexp_t : Real.exp t = (1 - a * pStar)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg, hexp_neg_t]
  -- Markov's inequality on `ℝ≥0∞`
  let F : (Fin m → ℕ) → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (Real.exp (t * ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)))
  have hmarkov :
      ENNReal.ofReal (Real.exp (t * (k * μ))) *
          ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)} ≤
        ∫⁻ d, F d ∂ν := by
    calc
      ENNReal.ofReal (Real.exp (t * (k * μ))) *
          ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)}
        ≤ ENNReal.ofReal (Real.exp (t * (k * μ))) *
            ν {d : Fin m → ℕ | ENNReal.ofReal (Real.exp (t * (k * μ))) ≤ F d} := by
            refine mul_le_mul' le_rfl (measure_mono fun d hd => ?_)
            simp only [Set.mem_ofPred_eq, F] at hd ⊢
            exact ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ht_pos.le))
      _ ≤ ∫⁻ d, F d ∂ν := mul_meas_ge_le_lintegral (measurable_of_countable F) _
  -- Compute `∫⁻ d, F d ∂ν` by factoring over coordinates
  have hmgf_coord : ∀ i : Fin m,
      (∑' x : ℕ, ENNReal.ofReal (Real.exp (t * ((x + 1 : ℕ) : ℝ))) * geometricMeasure (p i) {x}) ≤
        ENNReal.ofReal (Real.exp (pStar * ((p i : ℝ))⁻¹ * Real.log k)) := by
    intro i
    have hq_lt1 : (1 - (p i : ℝ)) * Real.exp t < 1 := by
      rw [hexp_t, mul_inv_lt_iff₀ h1ap_pos, one_mul]
      have : a * pStar < (p i : ℝ) := lt_of_lt_of_le (by nlinarith) (hpStar_le i)
      linarith
    have hq_nn : 0 ≤ (1 - (p i : ℝ)) * Real.exp t :=
      mul_nonneg (sub_nonneg.mpr (p i).2.2) (Real.exp_pos t).le
    have hpe_nn : 0 ≤ (p i : ℝ) * Real.exp t := mul_nonneg (hp_pos i).le (Real.exp_pos t).le
    have hterm : ∀ x : ℕ,
        ENNReal.ofReal (Real.exp (t * ((x + 1 : ℕ) : ℝ))) * geometricMeasure (p i) {x} =
          ENNReal.ofReal ((p i : ℝ) * Real.exp t) *
            (ENNReal.ofReal ((1 - (p i : ℝ)) * Real.exp t)) ^ x := by
      intro x
      rw [geometricMeasure_singleton (hp i) x, ← ENNReal.ofReal_pow hq_nn,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hpe_nn]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_split : Real.exp (t * ((x + 1 : ℕ) : ℝ)) = Real.exp t * Real.exp ((x : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_nn,
      ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul hpe_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden_pos : 0 < 1 - a * (pStar / (p i : ℝ)) := by
      have hratio_le : pStar / (p i : ℝ) ≤ 1 := (div_le_one (hp_pos i)).mpr (hpStar_le i)
      nlinarith
    have hval : (p i : ℝ) * Real.exp t * (1 - (1 - (p i : ℝ)) * Real.exp t)⁻¹ =
        (1 - a * (pStar / (p i : ℝ)))⁻¹ := by
      rw [hexp_t]
      have h1 : 1 - (1 - (p i : ℝ)) * (1 - a * pStar)⁻¹ =
          ((p i : ℝ) - a * pStar) * (1 - a * pStar)⁻¹ := by
        field_simp [h1ap_pos.ne']
        ring
      rw [h1, mul_inv, inv_inv]
      have hsub_pos : 0 < (p i : ℝ) - a * pStar := by
        have : a * pStar < (p i : ℝ) := lt_of_lt_of_le (by nlinarith) (hpStar_le i)
        linarith
      field_simp [h1ap_pos.ne', (hp_pos i).ne', hsub_pos.ne']
    rw [hval]
    have hbern : (1 - a) ^ (pStar / (p i : ℝ)) ≤ 1 - (pStar / (p i : ℝ)) * a :=
      one_sub_rpow_le_one_sub_mul ha0 ha1 (div_nonneg hpStar_pos.le (hp_pos i).le)
        ((div_le_one (hp_pos i)).mpr (hpStar_le i))
    have h1a_eq : 1 - a = k⁻¹ := by dsimp only [a]; field_simp [hk_gt1.ne']; ring
    have hbern' : (k⁻¹) ^ (pStar / (p i : ℝ)) ≤ 1 - a * (pStar / (p i : ℝ)) := by
      rw [← h1a_eq, mul_comm a]; exact hbern
    have hrpow_pos : 0 < (k⁻¹) ^ (pStar / (p i : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hinv_le : (1 - a * (pStar / (p i : ℝ)))⁻¹ ≤ ((k⁻¹) ^ (pStar / (p i : ℝ)))⁻¹ :=
      inv_anti₀ hrpow_pos hbern'
    refine hinv_le.trans (le_of_eq ?_)
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ k⁻¹), Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv, Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  have hlint_le : ∫⁻ d, F d ∂ν ≤ ENNReal.ofReal (Real.exp (pStar * μ * Real.log k)) := by
    rw [lintegral_countable']
    have hterm_d : ∀ d : Fin m → ℕ,
        F d * ν {d} = ∏ i : Fin m,
          (ENNReal.ofReal (Real.exp (t * ((d i + 1 : ℕ) : ℝ))) * geometricMeasure (p i) {d i}) := by
      intro d
      have hpi : ν {d} = ∏ i : Fin m, geometricMeasure (p i) {d i} := by
        unfold ν; exact Measure.pi_singleton _ d
      have hF : F d = ∏ i : Fin m, ENNReal.ofReal (Real.exp (t * ((d i + 1 : ℕ) : ℝ))) := by
        dsimp only [F]
        rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
      rw [hF, hpi, Finset.prod_mul_distrib]
    simp_rw [hterm_d]
    rw [tsum_fin_prod_ennreal m
      (fun i x => ENNReal.ofReal (Real.exp (t * ((x + 1 : ℕ) : ℝ))) * geometricMeasure (p i) {x})]
    calc
      ∏ i : Fin m, ∑' x : ℕ,
          ENNReal.ofReal (Real.exp (t * ((x + 1 : ℕ) : ℝ))) * geometricMeasure (p i) {x}
        ≤ ∏ i : Fin m, ENNReal.ofReal (Real.exp (pStar * ((p i : ℝ))⁻¹ * Real.log k)) :=
          Finset.prod_le_prod fun i _ => hmgf_coord i
      _ = ENNReal.ofReal (Real.exp (pStar * μ * Real.log k)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2
          dsimp only [μ]
          rw [Finset.mul_sum, Finset.sum_mul]
  -- Combine Markov + MGF bound and simplify exponent
  have hcomb :
      ENNReal.ofReal (Real.exp (t * (k * μ))) *
          ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)} ≤
        ENNReal.ofReal (Real.exp (pStar * μ * Real.log k)) :=
    hmarkov.trans hlint_le
  have hmeas_le_enn :
      ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)} ≤
        ENNReal.ofReal (Real.exp (pStar * μ * Real.log k - t * (k * μ))) := by
    have hexp_pos : 0 < Real.exp (t * (k * μ)) := Real.exp_pos _
    calc
      ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)}
        = (ENNReal.ofReal (Real.exp (t * (k * μ))))⁻¹ *
            (ENNReal.ofReal (Real.exp (t * (k * μ))) *
              ν {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)}) := by
            rw [← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hexp_pos).ne' ENNReal.ofReal_ne_top,
              one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp (t * (k * μ))))⁻¹ *
            ENNReal.ofReal (Real.exp (pStar * μ * Real.log k)) := mul_le_mul' le_rfl hcomb
      _ = ENNReal.ofReal (Real.exp (pStar * μ * Real.log k - t * (k * μ))) := by
            rw [Real.exp_sub, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.ofReal_inv_of_pos hexp_pos, mul_comm]
  have hmeas_real :
      ν.real {d : Fin m → ℕ | k * μ ≤ ((∑ i : Fin m, (d i + 1) : ℕ) : ℝ)} ≤
        Real.exp (pStar * μ * Real.log k - t * (k * μ)) := by
    rw [Measure.real]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le_enn
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  refine hmeas_real.trans (Real.exp_le_exp.mpr ?_)
  -- Use `1 - a * pStar ≤ exp (-a * pStar)` so `t ≥ a * pStar = (1 - 1/k) * pStar`
  have ht_ge : a * pStar ≤ t := by
    have h1 : 1 - a * pStar ≤ Real.exp (-(a * pStar)) := by
      have := Real.add_one_le_exp (-(a * pStar))
      linarith
    have h2 : Real.log (1 - a * pStar) ≤ -(a * pStar) := by
      have := Real.log_le_log h1ap_pos h1
      rwa [Real.log_exp] at this
    dsimp only [t]
    linarith
  have htk : pStar * μ * (k - 1) ≤ t * (k * μ) := by
    have hak : a * k = k - 1 := by dsimp only [a]; field_simp [hk_gt1.ne']
    have hmul : (a * pStar) * (k * μ) ≤ t * (k * μ) :=
      mul_le_mul_of_nonneg_right ht_ge (by positivity)
    have heq : (a * pStar) * (k * μ) = pStar * μ * (k - 1) := by
      calc (a * pStar) * (k * μ) = pStar * μ * (a * k) := by ring
        _ = pStar * μ * (k - 1) := by rw [hak]
    linarith
  linarith

/-! ### Stationary Markov-chain trajectory and `cor:rank-error-concentration` -/

/-- `M`-step Markov-chain trajectory of `(gapState, deletionChoice)` pairs starting from `d`. -/
def stationaryTrajFromPMF {n : ℕ} (σ : PMF (Fin n)) :
    (M : ℕ) → State n → PMF (Fin M → State n × Fin n)
  | 0, _ => PMF.pure Fin.elim0
  | M + 1, d =>
    σ.bind fun i =>
      (multiQueueStepFrom n d i).bind fun d' =>
        (stationaryTrajFromPMF σ M d').map fun tail => Fin.cons (d, i) tail

/-- Stationary `M`-step trajectory of `(gapState, deletionChoice)` pairs for the `σ`-MultiQueue:
starts at `d₀ ~ stationaryPMF σ hσ` and evolves according to `multiQueueStepFrom` with i.i.d.
choices `i_s ~ σ`. -/
def stationaryTrajectoryPMF {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) (M : ℕ) :
    PMF (Fin M → State n × Fin n) :=
  (stationaryPMF σ hσ).bind (stationaryTrajFromPMF σ M)

/-- At every step `s : Fin M`, the marginal distribution of the rank error
`ranksOfState (ω s).1 (ω s).2 - 1` along `stationaryTrajectoryPMF σ hσ M` equals
`stationaryRankErrorMeasure σ hσ`. -/
theorem map_rankError_stationaryTrajectoryPMF {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    ∀ (M : ℕ) (s : Fin M),
      (stationaryTrajectoryPMF σ hσ M).toMeasure.map
          (fun ω => ranksOfState (ω s).1 (ω s).2 - 1) =
        stationaryRankErrorMeasure σ hσ := by
  -- First prove the `(d, i)` marginal equals `stationaryPMF × σ`
  have hpair : ∀ (M : ℕ) (s : Fin M),
      (stationaryTrajectoryPMF σ hσ M).map (fun ω => ω s) =
        (stationaryPMF σ hσ).bind fun d => σ.map fun i => (d, i) := by
    intro M
    induction M with
    | zero => intro s; exact s.elim0
    | succ M ih =>
      intro s
      refine Fin.cases ?_ ?_ s
      · rw [stationaryTrajectoryPMF, PMF.map_bind]
        congr 1; funext d
        simp only [stationaryTrajFromPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
          Fin.cons_zero]
        rw [PMF.map]
        congr 1; funext i
        have hconst : ∀ a, (stationaryTrajFromPMF σ M a).map (fun _ => (d, i)) = PMF.pure (d, i) :=
          fun a => PMF.map_const _ (d, i)
        simp_rw [hconst, PMF.bind_const]
        rfl
      · intro j
        have hstep :
            (stationaryTrajectoryPMF σ hσ (M + 1)).map (fun ω => ω j.succ) =
              (stationaryTrajectoryPMF σ hσ M).map (fun ω => ω j) := by
          rw [stationaryTrajectoryPMF, stationaryTrajectoryPMF, PMF.map_bind, PMF.map_bind]
          simp only [stationaryTrajFromPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
            Fin.cons_succ]
          have hassoc :
              ((stationaryPMF σ hσ).bind fun d =>
                σ.bind fun i =>
                  (multiQueueStepFrom n d i).bind fun d' =>
                    (stationaryTrajFromPMF σ M d').map fun tail => tail j) =
              ((stationaryPMF σ hσ).bind (multiQueueStep σ)).bind fun d' =>
                (stationaryTrajFromPMF σ M d').map fun tail => tail j := by
            rw [PMF.bind_bind]
            congr 1; funext d
            rw [multiQueueStep_eq_bind, PMF.bind_bind]
          rw [hassoc, stationaryPMF_bind_multiQueueStep σ hσ]
        rw [hstep, ih j]
  intro M s
  have hprod : ((stationaryPMF σ hσ).bind fun d => σ.map fun i => (d, i)).toMeasure =
      (stationaryMeasure σ hσ).prod σ.toMeasure := by
    ext A _
    rw [← Set.biUnion_of_singleton A,
      measure_biUnion (Set.to_countable A) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun _ _ => MeasurableSet.of_discrete),
      measure_biUnion (Set.to_countable A) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun _ _ => MeasurableSet.of_discrete)]
    refine tsum_congr fun ⟨⟨d, i⟩, _⟩ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (d, i)),
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
      PMF.bind_apply, tsum_eq_single d]
    · rw [stationaryPMF_apply, PMF.map_apply, tsum_eq_single i]
      · simp
      · intro j hj; simp [hj.symm]
    · intro d' hd'
      have h0 : (σ.map fun j => (d', j)) (d, i) = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun j => by simp [hd'.symm]
      rw [h0, mul_zero]
  have hmap_eval : (stationaryTrajectoryPMF σ hσ M).toMeasure.map (fun ω => ω s) =
      (stationaryMeasure σ hσ).prod σ.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _), hpair M s, hprod]
  rw [stationaryRankErrorMeasure_eq_map, ← hmap_eval,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Helper: `Real.log k < k / 2` for every `k > 0`. -/
private theorem log_lt_half_self {k : ℝ} (hk : 0 < k) : Real.log k < k / 2 := by
  have hexp : k < Real.exp (k / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ k / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    nlinarith [sq_nonneg (k - 2)]
  have := Real.log_lt_log hk hexp
  rwa [Real.log_exp] at this

/-- Single-step stationary tail bound for the `2`-MultiQueue (`main.tex`, line 549):
for all `n ≥ 2` and `K ≥ 20`,
`Pr[E ≥ K · n · log n] ≤ exp(-(K / 6) · log n)`. -/
theorem stationaryRankError_two_tail (n : ℕ) (hn : 2 ≤ n) {K : ℝ} (hK : 20 ≤ K) :
    have : NeZero n := ⟨by omega⟩
    (stationaryRankErrorMeasure (bestOfCPMF n 2 (by norm_num))
        (lem_best_of_c_satisfies_star n 2 (by norm_num)).2).real
        {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)} ≤
      Real.exp (-(K / 6) * Real.log (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  let σ := bestOfCPMF n 2 (by norm_num)
  have hstar : SatisfiesStar σ := (lem_best_of_c_satisfies_star n 2 (by norm_num)).2
  have hcdf := (lem_best_of_c_satisfies_star n 2 (by norm_num)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hlog_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) hn_ge2)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Exact success probabilities `p_i = (n - (i + 1)) / (2n - (i + 1))`
  let p : Fin (n - 1) → unitInterval := stationaryParam σ hstar
  have hp_formula : ∀ i : Fin (n - 1),
      (p i : ℝ) = ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) := by
    intro i
    dsimp only [p]
    rw [stationaryParam_coe, hcdf ⟨i.1, by omega⟩]
    dsimp only
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl]
    set a : ℝ := ((i.1 + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos _)
    have ha_lt : a < (n : ℝ) := by
      dsimp only [a]; exact_mod_cast (by omega : i.1 + 1 < n)
    have hden2 : 2 * (n : ℝ) - a ≠ 0 := by linarith
    have hden2' : (n : ℝ) * 2 - a ≠ 0 := by linarith
    have h1 : 1 - (1 - a / (n : ℝ)) ^ 2 * (1 - (2 - (2 : ℝ)) * (a / (n : ℝ))) =
        a * (2 * (n : ℝ) - a) / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    have hden3 : a * (2 * (n : ℝ) - a) / (n : ℝ) ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero ha_pos.ne' hden2) (pow_ne_zero 2 hn_pos.ne')
    rw [Nat.cast_ofNat, h1]
    field_simp [hn_pos.ne', ha_pos.ne', hden2, hden2', hden3]
    ring
  -- Minimum success probability `pStar = 1 / (n + 1)`
  let pStar : ℝ := 1 / ((n : ℝ) + 1)
  have hpStar_pos : 0 < pStar := by positivity
  have hpStar_le : ∀ i : Fin (n - 1), pStar ≤ (p i : ℝ) := by
    intro i
    rw [hp_formula i]
    dsimp only [pStar]
    have ha_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have : i.1 + 1 ≤ n - 1 := by omega
      have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
    have hden_pos : 0 < 2 * (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  -- Compute `μ = (n - 1) + n * harmonic (n - 1)` and bound `n * log n ≤ μ ≤ 5 * n * log n`
  let μ : ℝ := ∑ i : Fin (n - 1), ((p i : ℝ))⁻¹
  have hμ_eq : μ = ((n - 1 : ℕ) : ℝ) + (n : ℝ) * (harmonic (n - 1) : ℝ) := by
    dsimp only [μ]
    let rev : Fin (n - 1) ≃ Fin (n - 1) :=
      { toFun := fun i => ⟨n - 2 - i.1, by omega⟩
        invFun := fun i => ⟨n - 2 - i.1, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp only; omega)
        right_inv := fun i => Fin.ext (by dsimp only; omega) }
    rw [← Equiv.sum_comp rev]
    have hterm : ∀ j : Fin (n - 1),
        ((p (rev j) : ℝ))⁻¹ = 1 + (n : ℝ) * (((j.1 + 1 : ℕ) : ℝ))⁻¹ := by
      intro j
      rw [hp_formula (rev j), inv_div]
      have hval : ((rev j).1 + 1 : ℕ) = n - (j.1 + 1) := by
        change (n - 2 - j.1) + 1 = n - (j.1 + 1); omega
      rw [hval, Nat.cast_sub (by omega : j.1 + 1 ≤ n)]
      have hj_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
      field_simp [hj_pos.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    congr 2
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    rw [Fin.sum_univ_eq_sum_range (fun j => (((j + 1 : ℕ) : ℝ))⁻¹)]
    symm
    have hbij : (Finset.range (n - 1)).image (fun j : ℕ => j + 1) = Finset.Icc 1 (n - 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  have hμ_ge : (n : ℝ) * Real.log (n : ℝ) ≤ μ := by
    rw [hμ_eq]
    have hlog_le : Real.log (n : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
      have h := log_add_one_le_harmonic (n - 1)
      have hcast : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rwa [hcast] at h
    have h1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hμ_le : μ ≤ 5 * (n : ℝ) * Real.log (n : ℝ) := by
    rw [hμ_eq]
    have hharm_le : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have h1 := harmonic_le_one_add_log (n - 1)
      have h2 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n - 1 ≤ n))
      linarith
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    nlinarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hn_pos hlog_pos) hμ_ge
  -- Compare `E ≤ r_n - 1 = ∑ (d_i + 1)` and invoke `janson_geometric_sum_tail`
  let k : ℝ := (K * (n : ℝ) * Real.log (n : ℝ)) / μ
  have hk_ge4 : 4 ≤ k := by
    dsimp only [k]
    rw [le_div_iff₀ hμ_pos]
    nlinarith
  have hE_le :
      (stationaryRankErrorMeasure σ hstar).real
          {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)} ≤
        (stationaryMeasure σ hstar).real
          {d : State n | k * μ ≤ ((∑ i : Fin (n - 1), (d i + 1) : ℕ) : ℝ)} := by
    have hkμ : k * μ = K * (n : ℝ) * Real.log (n : ℝ) := div_mul_cancel₀ _ hμ_pos.ne'
    rw [hkμ]
    rw [stationaryRankErrorMeasure_eq_map, Measure.real, Measure.real]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have hsub : (fun q : State n × Fin n => ranksOfState q.1 q.2 - 1) ⁻¹'
        {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)} ⊆
        {d : State n | K * (n : ℝ) * Real.log (n : ℝ) ≤
          ((∑ i : Fin (n - 1), (d i + 1) : ℕ) : ℝ)} ×ˢ Set.univ := by
      rintro ⟨d, j⟩ hdj
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true] at hdj ⊢
      have hle_nat : ranksOfState d j - 1 ≤ ∑ i : Fin (n - 1), (d i + 1) := by
        rw [ranksOfState_eq, Nat.add_sub_cancel_left]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      exact hdj.trans (by exact_mod_cast hle_nat)
    calc
      ((stationaryMeasure σ hstar).prod σ.toMeasure)
          ((fun q : State n × Fin n => ranksOfState q.1 q.2 - 1) ⁻¹'
            {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)})
        ≤ ((stationaryMeasure σ hstar).prod σ.toMeasure)
            ({d : State n | K * (n : ℝ) * Real.log (n : ℝ) ≤
              ((∑ i : Fin (n - 1), (d i + 1) : ℕ) : ℝ)} ×ˢ Set.univ) := measure_mono hsub
      _ = stationaryMeasure σ hstar
            {d : State n | K * (n : ℝ) * Real.log (n : ℝ) ≤
              ((∑ i : Fin (n - 1), (d i + 1) : ℕ) : ℝ)} := by
            rw [Measure.prod_prod, measure_univ, mul_one]
  have hjanson := janson_geometric_sum_tail p (fun i => stationaryParam_ne_zero σ hstar i)
    hpStar_pos hpStar_le (by linarith : 1 ≤ k)
  rw [stationaryMeasure_eq_pi] at hE_le
  refine hE_le.trans (hjanson.trans (Real.exp_le_exp.mpr ?_))
  -- Lower bound `pStar * μ * (k - 1 - log k) ≥ (K / 6) * log n`
  have hlogk : Real.log k < k / 2 := log_lt_half_self (by linarith)
  have hk_term : k / 4 ≤ k - 1 - Real.log k := by linarith
  have hkμ : k * μ = K * (n : ℝ) * Real.log (n : ℝ) := div_mul_cancel₀ _ hμ_pos.ne'
  have hratio : (2 / 3 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hprod1 : pStar * μ * (k / 4) ≤ pStar * μ * (k - 1 - Real.log k) :=
    mul_le_mul_of_nonneg_left hk_term (mul_nonneg hpStar_pos.le hμ_pos.le)
  have hprod2 : (K / 6) * Real.log (n : ℝ) ≤ pStar * μ * (k / 4) := by
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
    have heq : pStar * μ * (k / 4) = ((n : ℝ) / ((n : ℝ) + 1)) * (K / 4) * Real.log (n : ℝ) := by
      dsimp only [pStar]
      calc (1 / ((n : ℝ) + 1)) * μ * (k / 4)
          = (k * μ) / (4 * ((n : ℝ) + 1)) := by field_simp [hn1_ne]
        _ = (K * (n : ℝ) * Real.log (n : ℝ)) / (4 * ((n : ℝ) + 1)) := by rw [hkμ]
        _ = ((n : ℝ) / ((n : ℝ) + 1)) * (K / 4) * Real.log (n : ℝ) := by field_simp [hn1_ne]
    rw [heq]
    have h1 : K / 6 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (K / 4) := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hlog_pos.le
  linarith

/-- **Theorem `cor:rank-error-concentration`** (`main.tex`, lines 533–552):
In the stationary `2`-MultiQueue, for any polynomial number `n^d` of deletions and any desired
high-probability exponent `α`, there exists a constant `K` (namely `K = 6 * (d + α) + 24`) such
that for every `n ≥ 2`, the probability that the maximum rank error observed over `n^d` deletions
is at least `K · n · log n` is at most `n^{-α}`. -/
theorem thm_rank_error_concentration (d α : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      have : NeZero n := ⟨by omega⟩
      (stationaryTrajectoryPMF (bestOfCPMF n 2 (by norm_num))
          (lem_best_of_c_satisfies_star n 2 (by norm_num)).2 (n ^ d)).toMeasure.real
          {ω | ∃ s : Fin (n ^ d),
            K * (n : ℝ) * Real.log (n : ℝ) ≤ ((ranksOfState (ω s).1 (ω s).2 - 1 : ℕ) : ℝ)} ≤
        ((n : ℝ) ^ α)⁻¹ := by
  refine ⟨6 * ((d + α : ℕ) : ℝ) + 24, by positivity, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  let σ := bestOfCPMF n 2 (by norm_num)
  have hstar : SatisfiesStar σ := (lem_best_of_c_satisfies_star n 2 (by norm_num)).2
  let K : ℝ := 6 * ((d + α : ℕ) : ℝ) + 24
  have hK : 20 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) (d + α)]
  let μT := (stationaryTrajectoryPMF σ hstar (n ^ d)).toMeasure
  have hunion :
      {ω : Fin (n ^ d) → State n × Fin n | ∃ s : Fin (n ^ d),
          K * (n : ℝ) * Real.log (n : ℝ) ≤ ((ranksOfState (ω s).1 (ω s).2 - 1 : ℕ) : ℝ)} =
        ⋃ s ∈ (Finset.univ : Finset (Fin (n ^ d))),
          (fun ω : Fin (n ^ d) → State n × Fin n => ranksOfState (ω s).1 (ω s).2 - 1) ⁻¹'
            {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)} := by
    ext ω; simp
  have hle_sum :
      μT.real {ω | ∃ s : Fin (n ^ d),
          K * (n : ℝ) * Real.log (n : ℝ) ≤ ((ranksOfState (ω s).1 (ω s).2 - 1 : ℕ) : ℝ)} ≤
        ∑ s : Fin (n ^ d),
          (stationaryRankErrorMeasure σ hstar).real
            {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)} := by
    rw [hunion]
    have hsub := measureReal_biUnion_finset_le (μ := μT) (s := Finset.univ)
      (f := fun s : Fin (n ^ d) =>
        (fun ω : Fin (n ^ d) → State n × Fin n => ranksOfState (ω s).1 (ω s).2 - 1) ⁻¹'
          {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)})
    refine hsub.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [Measure.real, Measure.real, ← map_rankError_stationaryTrajectoryPMF σ hstar (n ^ d) s,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have htail := stationaryRankError_two_tail n hn hK
  have hbound :
      (∑ _s : Fin (n ^ d),
          (stationaryRankErrorMeasure σ hstar).real
            {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)}) ≤
        ((n : ℝ) ^ d) * Real.exp (-(K / 6) * Real.log (n : ℝ)) := by
    calc
      ∑ _s : Fin (n ^ d),
          (stationaryRankErrorMeasure σ hstar).real
            {e : ℕ | K * (n : ℝ) * Real.log (n : ℝ) ≤ (e : ℝ)}
        ≤ ∑ _s : Fin (n ^ d), Real.exp (-(K / 6) * Real.log (n : ℝ)) :=
            Finset.sum_le_sum fun _ _ => htail
      _ = ((n : ℝ) ^ d) * Real.exp (-(K / 6) * Real.log (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  refine hle_sum.trans (hbound.trans ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_d : (n : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hn_pos]
  have hpow_a : ((n : ℝ) ^ α)⁻¹ = Real.exp (-((α : ℝ) * Real.log (n : ℝ))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  rw [hpow_d, hpow_a, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hK6 : K / 6 = (d : ℝ) + (α : ℝ) + 4 := by
    dsimp only [K]; push_cast; ring
  rw [hK6]
  nlinarith

end Papers.arxiv_2410_08714
